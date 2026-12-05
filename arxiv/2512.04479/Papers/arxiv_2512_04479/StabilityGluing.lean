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

public import Papers.arxiv_2512_04479.GlobalRegularity

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.Wkp.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Piecewise `H²` Gluing, Good-Set Components, and Poincaré Estimate

Reusable `H²(0, λ)` piecewise gluing, single-interval restriction, good-set connected components,
fundamental theorem of calculus, almost-everywhere curvature vanishing on closed zero-strain sets,
and `H² ∩ H¹₀` Poincaré inequality under standard Lean axioms, supporting Section 4.2–4.3
stability proofs.

## Main declarations

* `Papers.arxiv_2512_04479.exists_barH2_piecewise_glue`,
  `Papers.arxiv_2512_04479.exists_barH2_restrict_open_interval`.
* `Papers.arxiv_2512_04479.open_good_component`.
* `Papers.arxiv_2512_04479.integral_invDefCurv_eq_sub`,
  `Papers.arxiv_2512_04479.ae_hasDerivAt_invDefStrain`,
  `Papers.arxiv_2512_04479.ae_eq_zero_invDefCurv_of_eq_zero_on_closed`,
  `Papers.arxiv_2512_04479.poincare_barH2_test`.

## Source correspondence

* `1D_Dissipation.tex`:
  * Section 4.2–4.3: analytic Sobolev gluing,
    good-component decomposition, and Poincaré bounds used in the proofs of Theorem 4.1,
    Theorem 4.2, and Corollary 4.1.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2512_04479

section StabilityGluing

variable {lam : ℝ}

private local instance instIsFiniteMeasureIooGluing : IsFiniteMeasure (volume.restrict
    ((⟨Ioo 0 lam, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

/-- General piecewise `H²(0, lam)` gluing across finitely many pairwise disjoint open subintervals
`Ioo (a i) (b i) ⊆ Ioo 0 lam`: if `(v i, v' i, v'' i)` satisfies `v i ∈ C¹([a i, b i])`,
`v'' i = ∂(v' i)` weakly on `(a i, b i)` with `v'' i ∈ L²(a i, b i)`, and boundary terms telescope
against every smooth test function `θ` with `θ 0 = θ lam = 0`, then extending by `0` outside
`⋃ i, Ioo (a i) (b i)` produces an element `φ ∈ BarH2 lam`. -/
theorem exists_barH2_piecewise_glue (hlam : 0 < lam) {m : ℕ} (a b : Fin m → ℝ)
    (hab : ∀ i, a i < b i) (hsub : ∀ i, Ioo (a i) (b i) ⊆ Ioo 0 lam)
    (hdisj : Pairwise fun i j ↦ Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)))
    (v v' v'' : Fin m → ℝ → ℝ)
    (hv_cont : ∀ i, ContinuousOn (v i) (Icc (a i) (b i)))
    (hv'_cont : ∀ i, ContinuousOn (v' i) (Icc (a i) (b i)))
    (hv_deriv : ∀ i, ∀ y ∈ Ioo (a i) (b i), HasDerivAt (v i) (v' i y) y)
    (hv''_memLp : ∀ i, MemLp (v'' i) 2 (volume.restrict (Ioo (a i) (b i))))
    (hv'_weak : ∀ i,
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo (a i) (b i), isOpen_Ioo⟩ (v' i) (v'' i) 1)
    (hbdy_v : ∀ θ : ℝ → ℝ, θ 0 = 0 → θ lam = 0 →
      (∑ i : Fin m, (v i (b i) * θ (b i) - v i (a i) * θ (a i))) = 0)
    (hbdy_v' : ∀ θ : ℝ → ℝ, θ 0 = 0 → θ lam = 0 →
      (∑ i : Fin m, (v' i (b i) * θ (b i) - v' i (a i) * θ (a i))) = 0) :
    ∃ φ : BarH2 lam,
      (∀ i, ∀ y ∈ Icc (a i) (b i),
        invDefVal hlam φ y = v i y ∧ invDefStrain hlam φ y = v' i y) ∧
      (∀ y ∈ Icc 0 lam, (∀ i, y ∉ Icc (a i) (b i)) →
        invDefVal hlam φ y = 0 ∧ invDefStrain hlam φ y = 0) ∧
      invDefCurv φ =ᵐ[volume.restrict (Ioo 0 lam)]
        fun y ↦ ∑ i : Fin m, if y ∈ Ioo (a i) (b i) then v'' i y else 0 := by
  classical
  let V : ℝ → ℝ := fun y ↦ ∑ i : Fin m, if y ∈ Ioo (a i) (b i) then v i y else 0
  let V' : ℝ → ℝ := fun y ↦ ∑ i : Fin m, if y ∈ Ioo (a i) (b i) then v' i y else 0
  let V'' : ℝ → ℝ := fun y ↦ ∑ i : Fin m, if y ∈ Ioo (a i) (b i) then v'' i y else 0
  have hmemLp_piece : ∀ (f : Fin m → ℝ → ℝ),
      (∀ i, MemLp (f i) 2 (volume.restrict (Ioo (a i) (b i)))) →
      MemLp (fun y ↦ ∑ i : Fin m, if y ∈ Ioo (a i) (b i) then f i y else 0) 2
        (volume.restrict (Ioo 0 lam)) := fun f hf ↦ by
    have hmem_i : ∀ i : Fin m,
        MemLp (fun y ↦ if y ∈ Ioo (a i) (b i) then f i y else 0) 2
          (volume.restrict (Ioo 0 lam)) := fun i ↦ by
      have hind : (fun y ↦ if y ∈ Ioo (a i) (b i) then f i y else 0) =
          (Ioo (a i) (b i)).indicator (f i) := by ext y; simp [Set.indicator]
      rw [hind]
      have hm : AEStronglyMeasurable ((Ioo (a i) (b i)).indicator (f i))
          (volume.restrict (Ioo 0 lam)) :=
        (((integrable_indicator_iff measurableSet_Ioo).2
          ((hf i).integrable one_le_two)).mono_measure
            Measure.restrict_le_self).aestronglyMeasurable
      refine (memLp_two_iff_integrable_sq hm).2 ?_
      have hsq : (fun y ↦ ((Ioo (a i) (b i)).indicator (f i) y) ^ 2) =
          (Ioo (a i) (b i)).indicator (fun y ↦ f i y ^ 2) := by
        ext y; by_cases hy : y ∈ Ioo (a i) (b i) <;> simp [hy]
      rw [hsq]
      exact ((integrable_indicator_iff measurableSet_Ioo).2
        ((memLp_two_iff_integrable_sq (hf i).aestronglyMeasurable).1
          (hf i))).mono_measure Measure.restrict_le_self
    let P : Finset (Fin m) → Prop := fun s ↦
      MemLp (fun y ↦ ∑ i ∈ s, if y ∈ Ioo (a i) (b i) then f i y else 0) 2
        (volume.restrict (Ioo 0 lam))
    change P Finset.univ
    refine Finset.univ.induction_on ?_ fun i s hi ih ↦ ?_
    · simp [P]
    · have heq : (fun y ↦ ∑ j ∈ insert i s, if y ∈ Ioo (a j) (b j) then f j y else 0) =
          (fun y ↦ if y ∈ Ioo (a i) (b i) then f i y else 0) +
            (fun y ↦ ∑ j ∈ s, if y ∈ Ioo (a j) (b j) then f j y else 0) := by
        ext y; simp [Finset.sum_insert hi]
      dsimp only [P]; rw [heq]; exact (hmem_i i).add ih
  have hmemLp_cont : ∀ (g : Fin m → ℝ → ℝ), (∀ i, ContinuousOn (g i) (Icc (a i) (b i))) →
      MemLp (fun y ↦ ∑ i : Fin m, if y ∈ Ioo (a i) (b i) then g i y else 0) 2
        (volume.restrict (Ioo 0 lam)) := fun g hg ↦ hmemLp_piece g fun i ↦ by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg i)
    have : IsFiniteMeasure (volume.restrict (Ioo (a i) (b i))) := ⟨by simp [Real.volume_Ioo]⟩
    refine MemLp.of_bound ((hg i).aestronglyMeasurable measurableSet_Icc |>.mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)) C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact hC y (Ioo_subset_Icc_self hy)
  have hint_piece : ∀ (w : Fin m → ℝ → ℝ) (φ₀ : ℝ → ℝ), (∀ y ∉ Ioo 0 lam, φ₀ y = 0) →
      (∀ i, IntegrableOn (fun y ↦ w i y * φ₀ y) (Ioo (a i) (b i)) volume) →
      (∫ y, φ₀ y • (∑ i : Fin m, if y ∈ Ioo (a i) (b i) then w i y else 0)) =
        ∑ i : Fin m, ∫ y in a i..b i, w i y * φ₀ y := fun w φ₀ hφ₀_out hw_int ↦ by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 lam)
      (fun y hy ↦ by simp [hφ₀_out y hy])]
    have heq : (fun y ↦ φ₀ y • (∑ i : Fin m, if y ∈ Ioo (a i) (b i) then w i y else 0)) =
        fun y ↦ ∑ i : Fin m, (Ioo (a i) (b i)).indicator (fun y ↦ w i y * φ₀ y) y := by
      ext y; simp only [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hy : y ∈ Ioo (a i) (b i) <;> simp [hy, mul_comm]
    rw [heq, integral_finsetSum _ fun i _ ↦
      ((integrable_indicator_iff measurableSet_Ioo).2
        (hw_int i)).mono_measure Measure.restrict_le_self]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 (hsub i),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hab i).le]
  have hV_memLp : MemLp V 2 (volume.restrict (Ioo 0 lam)) := hmemLp_cont v hv_cont
  have hV'_memLp : MemLp V' 2 (volume.restrict (Ioo 0 lam)) := hmemLp_cont v' hv'_cont
  have hV''_memLp : MemLp V'' 2 (volume.restrict (Ioo 0 lam)) := hmemLp_piece v'' hv''_memLp
  have hθ_props : ∀ (θ : TestFunction ⟨Ioo 0 lam, isOpen_Ioo⟩ ℝ ⊤),
      (θ : ℝ → ℝ) 0 = 0 ∧ (θ : ℝ → ℝ) lam = 0 ∧ Continuous (deriv (θ : ℝ → ℝ)) ∧
      (∀ y, lineDeriv ℝ (θ : ℝ → ℝ) y 1 = deriv (θ : ℝ → ℝ) y) ∧
      (∀ y ∉ Ioo 0 lam, (θ : ℝ → ℝ) y = 0 ∧ deriv (θ : ℝ → ℝ) y = 0) := fun θ ↦ by
    have hs := θ.contDiff; have hts := θ.tsupport_subset
    have hc1 : ContDiff ℝ 1 (θ : ℝ → ℝ) := hs.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    exact ⟨image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl 0 (hts hm).1,
      image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl lam (hts hm).2,
      hc1.continuous_deriv le_rfl,
      fun y ↦ (hc1.differentiable one_ne_zero y).lineDeriv_eq_fderiv,
      fun y hy ↦ ⟨image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hts hm),
        Function.notMem_support.1 fun hm ↦ hy (hts (support_deriv_subset hm))⟩⟩
  have hweak1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 lam, isOpen_Ioo⟩ V V' 1 := by
    refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2
      ⟨inferInstance, IntegrableOn.locallyIntegrableOn (hV_memLp.integrable one_le_two),
        IntegrableOn.locallyIntegrableOn (hV'_memLp.integrable one_le_two), fun θ ↦ ?_⟩
    obtain ⟨hθ0, hθl, hdθ_cont, hld_eq, hθ_out⟩ := hθ_props θ
    have hθ_c1 : ContDiff ℝ 1 (θ : ℝ → ℝ) := θ.contDiff.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    have hint_lhs := hint_piece v (fun y ↦ lineDeriv ℝ (θ : ℝ → ℝ) y 1)
      (fun y hy ↦ by rw [hld_eq]; exact (hθ_out y hy).2)
      fun i ↦ by
        simp only [hld_eq]
        exact ((hv_cont i).mul hdθ_cont.continuousOn).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint_rhs := hint_piece v' (θ : ℝ → ℝ) (fun y hy ↦ (hθ_out y hy).1)
      fun i ↦
        ((hv'_cont i).mul hθ_c1.continuous.continuousOn).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
    have hibp : ∀ i : Fin m, (∫ y in a i..b i, v i y * lineDeriv ℝ (θ : ℝ → ℝ) y 1) =
        (v i (b i) * (θ : ℝ → ℝ) (b i) - v i (a i) * (θ : ℝ → ℝ) (a i)) -
          ∫ y in a i..b i, v' i y * (θ : ℝ → ℝ) y := fun i ↦ by
      simp only [hld_eq]
      have hi1 : IntervalIntegrable (fun y ↦ v' i y * (θ : ℝ → ℝ) y) volume (a i) (b i) :=
        ((hv'_cont i).mul hθ_c1.continuous.continuousOn).intervalIntegrable_of_Icc (hab i).le
      have hi2 : IntervalIntegrable (fun y ↦ v i y * deriv (θ : ℝ → ℝ) y) volume (a i) (b i) :=
        ((hv_cont i).mul hdθ_cont.continuousOn).intervalIntegrable_of_Icc (hab i).le
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hab i).le
        ((hv_cont i).mul hθ_c1.continuous.continuousOn)
        (fun y hy ↦ (hv_deriv i y hy).mul (hθ_c1.differentiable one_ne_zero y).hasDerivAt)
        (hi1.add hi2)
      simp only [Pi.mul_apply] at hftc; linarith [hftc, intervalIntegral.integral_add hi1 hi2]
    rw [hint_lhs, hint_rhs]
    simp only [hibp, Finset.sum_sub_distrib, hbdy_v (θ : ℝ → ℝ) hθ0 hθl, zero_sub]
  have hweak2 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 lam, isOpen_Ioo⟩ V' V'' 1 := by
    refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2
      ⟨inferInstance, IntegrableOn.locallyIntegrableOn (hV'_memLp.integrable one_le_two),
        IntegrableOn.locallyIntegrableOn (hV''_memLp.integrable one_le_two), fun θ ↦ ?_⟩
    obtain ⟨hθ0, hθl, hdθ_cont, hld_eq, hθ_out⟩ := hθ_props θ
    have hθ_c1 : ContDiff ℝ 1 (θ : ℝ → ℝ) := θ.contDiff.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    have hint_lhs := hint_piece v' (fun y ↦ lineDeriv ℝ (θ : ℝ → ℝ) y 1)
      (fun y hy ↦ by rw [hld_eq]; exact (hθ_out y hy).2)
      fun i ↦ by
        simp only [hld_eq]
        exact ((hv'_cont i).mul hdθ_cont.continuousOn).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    obtain ⟨Cθ, hCθ⟩ := isCompact_Icc.exists_bound_of_continuousOn hθ_c1.continuous.continuousOn
    have hint_rhs := hint_piece v'' (θ : ℝ → ℝ) (fun y hy ↦ (hθ_out y hy).1) fun i ↦ by
      refine (((hv''_memLp i).integrable one_le_two).norm.const_mul Cθ).mono'
        (((hv''_memLp i).aestronglyMeasurable).mul hθ_c1.continuous.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hCθ y (Ioo_subset_Icc_self (hsub i hy))) (norm_nonneg _)
    have hibp : ∀ i : Fin m, (∫ y in a i..b i, v' i y * lineDeriv ℝ (θ : ℝ → ℝ) y 1) =
        (v' i (b i) * (θ : ℝ → ℝ) (b i) - v' i (a i) * (θ : ℝ → ℝ) (a i)) -
          ∫ y in a i..b i, v'' i y * (θ : ℝ → ℝ) y := fun i ↦ by
      simp only [hld_eq]
      have h1 := (hv'_weak i).integral_deriv_smul_eq_sub
        ((hv''_memLp i).integrable one_le_two) (hv'_cont i) EventuallyEq.rfl (hab i).le hθ_c1
      simp only [smul_eq_mul] at h1
      have hc1 : ∫ t in a i..b i, deriv (θ : ℝ → ℝ) t * v' i t =
          ∫ y in a i..b i, v' i y * deriv (θ : ℝ → ℝ) y :=
        intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
      have hc2 : ∫ t in a i..b i, (θ : ℝ → ℝ) t * v'' i t =
          ∫ y in a i..b i, v'' i y * (θ : ℝ → ℝ) y :=
        intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
      linarith [h1, hc1, hc2, mul_comm ((θ : ℝ → ℝ) (b i)) (v' i (b i)),
        mul_comm ((θ : ℝ → ℝ) (a i)) (v' i (a i))]
    rw [hint_lhs, hint_rhs]
    simp only [hibp, Finset.sum_sub_distrib, hbdy_v' (θ : ℝ → ℝ) hθ0 hθl, zero_sub]
  obtain ⟨φ, hφ_val, hφ_grad, hφ_curv⟩ :=
    TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn hV_memLp hV'_memLp hV''_memLp hweak1 hweak2
  have hval_ae := (value_ae_eq_invDefVal hlam φ).symm.trans hφ_val
  have hstr_ae := (gradient_lowerOrder_ae_eq_invDefStrain hlam φ).symm.trans hφ_grad
  have h_in_aux : ∀ (F : ℝ → ℝ) (f : Fin m → ℝ → ℝ), Continuous F →
      (∀ i, ContinuousOn (f i) (Icc (a i) (b i))) →
      (F =ᵐ[volume.restrict (Ioo 0 lam)]
        fun y ↦ ∑ i : Fin m, if y ∈ Ioo (a i) (b i) then f i y else 0) →
      ∀ i, ∀ y ∈ Icc (a i) (b i), F y = f i y := fun F f hF hf hae i y hy ↦ by
    have hae_i : F =ᵐ[volume.restrict (Ioo (a i) (b i))] f i := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub i) hae,
        ae_restrict_mem measurableSet_Ioo] with t ht htI
      rw [ht, Finset.sum_eq_single i]
      · simp [htI]
      · intro j _ hji; simp [Set.disjoint_left.1 (hdisj hji.symm) htI]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    have heq_Ioo : EqOn F (f i) (Ioo (a i) (b i)) := fun t ht ↦
      Measure.eqOn_open_of_ae_eq hae_i isOpen_Ioo
        hF.continuousOn ((hf i).mono Ioo_subset_Icc_self) ht
    have hne_bot : (𝓝[Ioo (a i) (b i)] y).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (closure_Ioo (hab i).ne ▸ hy)
    have h1 : Tendsto F (𝓝[Ioo (a i) (b i)] y) (𝓝 (F y)) :=
      hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (f i) (𝓝[Ioo (a i) (b i)] y) (𝓝 (f i y)) :=
      ((hf i y hy).mono Ioo_subset_Icc_self).tendsto
    exact tendsto_nhds_unique (h1.congr' (eventually_nhdsWithin_of_forall heq_Ioo)) h2
  let Uout : Set ℝ := Ioo 0 lam \ ⋃ i : Fin m, Icc (a i) (b i)
  have hUout_open : IsOpen Uout :=
    isOpen_Ioo.sdiff (isClosed_iUnion_of_finite fun _ ↦ isClosed_Icc)
  have hout_Ioo : ∀ y ∈ Uout, invDefVal hlam φ y = 0 ∧ invDefStrain hlam φ y = 0 := fun y hyU ↦ by
    have hout_aux : ∀ (F : ℝ → ℝ) (f : Fin m → ℝ → ℝ), Continuous F →
        (F =ᵐ[volume.restrict (Ioo 0 lam)]
          fun t ↦ ∑ i : Fin m, if t ∈ Ioo (a i) (b i) then f i t else 0) → F y = 0 :=
      fun F f hF hae ↦ Measure.eqOn_open_of_ae_eq (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset hae,
          ae_restrict_mem hUout_open.measurableSet] with t ht htU
        rw [ht]; exact Finset.sum_eq_zero fun i _ ↦ by
          simp [show t ∉ Ioo (a i) (b i) from
            fun hm ↦ htU.2 (mem_iUnion.2 ⟨i, Ioo_subset_Icc_self hm⟩)])
        hUout_open hF.continuousOn continuousOn_const hyU
    exact ⟨hout_aux _ v (continuous_invDefVal hlam φ) hval_ae,
      hout_aux _ v' (continuous_invDefStrain hlam φ) hstr_ae⟩
  refine ⟨φ, fun i y hy ↦ ⟨h_in_aux _ v (continuous_invDefVal hlam φ) hv_cont hval_ae i y hy,
      h_in_aux _ v' (continuous_invDefStrain hlam φ) hv'_cont hstr_ae i y hy⟩,
    fun y hyIcc hy_not ↦ ?_, (funext (invDefCurv_def φ)) ▸ hφ_curv⟩
  have hy_notU : y ∉ ⋃ i : Fin m, Icc (a i) (b i) := by
    simpa only [mem_iUnion, not_exists] using hy_not
  by_cases hyIoo : y ∈ Ioo 0 lam
  · exact hout_Ioo y ⟨hyIoo, hy_notU⟩
  · have hy_cl : y ∈ closure Uout := by
      rw [mem_closure_iff_nhds]; intro N hN
      obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.1 hN
      have hopen2 : IsOpen (Metric.ball y r₀ \ ⋃ i : Fin m, Icc (a i) (b i)) :=
        Metric.isOpen_ball.sdiff (isClosed_iUnion_of_finite fun _ ↦ isClosed_Icc)
      obtain ⟨r₁, hr₁, hball1⟩ := Metric.isOpen_iff.1 hopen2 y ⟨Metric.mem_ball_self hr₀, hy_notU⟩
      let d := min (lam / 2) (r₁ / 2)
      have hd : 0 < d := lt_min (half_pos hlam) (half_pos hr₁)
      have hd_l : d ≤ lam / 2 := min_le_left _ _; have hd_r : d ≤ r₁ / 2 := min_le_right _ _
      rcases eq_or_lt_of_le hyIcc.1 with rfl | hy0
      · have hd_mem : d ∈ Metric.ball (0 : ℝ) r₁ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hd]; linarith
        have h1 := hball1 hd_mem
        exact ⟨d, hball h1.1, ⟨⟨hd, by linarith⟩, h1.2⟩⟩
      · have hylam : y = lam := eq_or_lt_of_le hyIcc.2 |>.resolve_right fun hlt ↦ hyIoo ⟨hy0, hlt⟩
        have hd_mem : lam - d ∈ Metric.ball y r₁ := by
          rw [hylam, Metric.mem_ball, Real.dist_eq, show lam - d - lam = -d by ring, abs_neg,
            abs_of_pos hd]
          linarith
        have h1 := hball1 hd_mem
        exact ⟨lam - d, hball h1.1, ⟨⟨by linarith, by linarith⟩, h1.2⟩⟩
    have heq_U : EqOn (fun t ↦ (invDefVal hlam φ t, invDefStrain hlam φ t))
        (fun _ ↦ (0, 0)) Uout := fun t ht ↦
      Prod.ext (hout_Ioo t ht).1 (hout_Ioo t ht).2
    have heq_on : EqOn (fun t ↦ (invDefVal hlam φ t, invDefStrain hlam φ t)) (fun _ ↦ (0, 0))
        (closure Uout) :=
      heq_U.closure ((continuous_invDefVal hlam φ).prodMk (continuous_invDefStrain hlam φ))
        continuous_const
    exact Prod.ext_iff.1 (heq_on hy_cl)

/-- Single-interval restriction of `η ∈ BarH2 lam` to an open subinterval `(r, s) ⊆ (0, lam)` when
`η(r) = η(s) = 0` and at each endpoint either it is a bar boundary (`r = 0` / `s = lam`) or `η'`
vanishes there: extending by `0` outside `(r, s)` produces an element `φ ∈ BarH2 lam`. -/
theorem exists_barH2_restrict_open_interval (hlam : 0 < lam) {r s : ℝ} (hrs : r < s)
    (hsub : Ioo r s ⊆ Ioo 0 lam) (η : BarH2 lam)
    (hvr : invDefVal hlam η r = 0) (hvs : invDefVal hlam η s = 0)
    (hsr : r = 0 ∨ invDefStrain hlam η r = 0) (hss : s = lam ∨ invDefStrain hlam η s = 0) :
    ∃ φ : BarH2 lam,
      (∀ y ∈ Icc r s, invDefVal hlam φ y = invDefVal hlam η y ∧
        invDefStrain hlam φ y = invDefStrain hlam η y) ∧
      (∀ y ∈ Icc 0 lam, y ∉ Ioo r s → invDefVal hlam φ y = 0) ∧
      (∀ y ∈ Icc 0 lam, y ∉ Icc r s → invDefStrain hlam φ y = 0) ∧
      invDefCurv φ =ᵐ[volume.restrict (Ioo 0 lam)]
        fun y ↦ if y ∈ Ioo r s then invDefCurv η y else 0 := by
  have hcurv_memLp : MemLp (invDefCurv η) 2 (volume.restrict (Ioo r s)) :=
    (memLp_invDefCurv η).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hweak_η : TauCeti.HasWeakLineDerivOn volume ⟨Ioo r s, isOpen_Ioo⟩
      (invDefStrain hlam η) (invDefCurv η) 1 := by
    have h0 := (TauCeti.Wkp.hasWeakLineDerivOn_gradient_lowerOrder η).mono
      (show (⟨Ioo r s, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo 0 lam, isOpen_Ioo⟩ from hsub)
    exact (h0.congr_ae (ae_restrict_of_ae_restrict_of_subset hsub
      (gradient_lowerOrder_ae_eq_invDefStrain hlam η))).congr_ae_deriv
        (Eventually.of_forall fun y ↦ (invDefCurv_def η y).symm)
  obtain ⟨φ, hIcc_eq, hout, hcurv⟩ := exists_barH2_piecewise_glue hlam (m := 1)
    (fun _ ↦ r) (fun _ ↦ s) (fun _ ↦ hrs) (fun _ ↦ hsub)
    (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
    (fun _ ↦ invDefVal hlam η) (fun _ ↦ invDefStrain hlam η) (fun _ ↦ invDefCurv η)
    (fun _ ↦ (continuous_invDefVal hlam η).continuousOn)
    (fun _ ↦ (continuous_invDefStrain hlam η).continuousOn)
    (fun _ y hy ↦ hasDerivAt_invDefVal hlam η (hsub hy))
    (fun _ ↦ hcurv_memLp) (fun _ ↦ hweak_η)
    (fun θ _ _ ↦ by simp [hvr, hvs])
    (fun θ hθ0 hθl ↦ by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have h1 : invDefStrain hlam η r * θ r = 0 :=
        hsr.elim (fun hr0 ↦ by rw [hr0, hθ0, mul_zero]) (fun h0 ↦ by rw [h0, zero_mul])
      have h2 : invDefStrain hlam η s * θ s = 0 :=
        hss.elim (fun hsl ↦ by rw [hsl, hθl, mul_zero]) (fun h0 ↦ by rw [h0, zero_mul])
      linarith)
  refine ⟨φ, hIcc_eq 0, fun y hyIcc hy_not_Ioo ↦ ?_,
    fun y hyIcc hy_not_Icc ↦ (hout y hyIcc fun _ ↦ hy_not_Icc).2,
    hcurv.trans (Eventually.of_forall fun y ↦ by simp)⟩
  by_cases hy_rs : y ∈ Icc r s
  · rcases eq_or_lt_of_le hy_rs.1 with hyr | hgt
    · rw [← hyr, (hIcc_eq 0 r ⟨le_rfl, hrs.le⟩).1, hvr]
    · have hys : y = s := eq_or_lt_of_le hy_rs.2 |>.resolve_right fun hlt ↦ hy_not_Ioo ⟨hgt, hlt⟩
      rw [hys, (hIcc_eq 0 s ⟨hrs.le, le_rfl⟩).1, hvs]
  · exact (hout y hyIcc fun _ ↦ hy_rs).1

/-- Maximal open component of `Ioo 0 lam \ brokenSet hlam h` around `y₀ ∈ Ioo 0 lam \ brokenSet`. -/
theorem open_good_component (hlam : 0 < lam) (h : BarH2 lam) {y₀ : ℝ}
    (hy₀ : y₀ ∈ Ioo 0 lam \ brokenSet hlam h) :
    ∃ a b : ℝ, a < y₀ ∧ y₀ < b ∧ Ioo a b ⊆ Ioo 0 lam \ brokenSet hlam h ∧
      (a = 0 ∨ a ∈ brokenSet hlam h) ∧ (b = lam ∨ b ∈ brokenSet hlam h) ∧
      ∀ a' b' : ℝ, Ioo a' b' ⊆ Ioo 0 lam \ brokenSet hlam h →
      ¬ Disjoint (Ioo a b) (Ioo a' b') → Ioo a' b' ⊆ Ioo a b := by
  let U : Set ℝ := Ioo 0 lam \ brokenSet hlam h
  have hU_open : IsOpen U := isOpen_Ioo.sdiff (isClosed_brokenSet hlam h)
  let L : Set ℝ := {l ∈ Icc 0 y₀ | Ioo l y₀ ⊆ U}
  let R : Set ℝ := {r ∈ Icc y₀ lam | Ioo y₀ r ⊆ U}
  have hy₀L : y₀ ∈ L := ⟨⟨hy₀.1.1.le, le_rfl⟩, by simp⟩
  have hy₀R : y₀ ∈ R := ⟨⟨le_rfl, hy₀.1.2.le⟩, by simp⟩
  have hbddL : BddBelow L := ⟨0, fun _ hl ↦ hl.1.1⟩
  have hbddR : BddAbove R := ⟨lam, fun _ hr ↦ hr.1.2⟩
  let a := sInf L; let b := sSup R
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU_open y₀ hy₀
  let d := min (min y₀ (lam - y₀)) (δ / 2)
  have hd : 0 < d := lt_min (lt_min hy₀.1.1 (sub_pos.2 hy₀.1.2)) (half_pos hδ)
  have hd_le1 : d ≤ y₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hd_le2 : d ≤ lam - y₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hd_le3 : d ≤ δ / 2 := min_le_right _ _
  have hball_d : Ioo (y₀ - d) (y₀ + d) ⊆ U := fun z hz ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  have ha_lt : a < y₀ := lt_of_le_of_lt
    (csInf_le hbddL ⟨⟨by linarith, by linarith⟩, fun z hz ↦ hball_d ⟨hz.1, by linarith [hz.2]⟩⟩)
    (by linarith)
  have hb_gt : y₀ < b := lt_of_lt_of_le (by linarith : y₀ < y₀ + d)
    (le_csSup hbddR ⟨⟨by linarith, by linarith⟩, fun z hz ↦ hball_d ⟨by linarith [hz.1], hz.2⟩⟩)
  have ha_ge : 0 ≤ a := le_csInf ⟨y₀, hy₀L⟩ fun _ hl ↦ hl.1.1
  have hb_le : b ≤ lam := csSup_le ⟨y₀, hy₀R⟩ fun _ hr ↦ hr.1.2
  have hIoo_sub : Ioo a b ⊆ U := fun z hz ↦ by
    rcases lt_trichotomy z y₀ with hlt | rfl | hgt
    · obtain ⟨l, hlL, hlz⟩ := (csInf_lt_iff hbddL ⟨y₀, hy₀L⟩).1 hz.1; exact hlL.2 ⟨hlz, hlt⟩
    · exact hy₀
    · obtain ⟨r, hrR, hzr⟩ := (lt_csSup_iff hbddR ⟨y₀, hy₀R⟩).1 hz.2; exact hrR.2 ⟨hgt, hzr⟩
  have ha_end : a = 0 ∨ a ∈ brokenSet hlam h := by
    rcases eq_or_lt_of_le ha_ge with heq | hgt
    · exact Or.inl heq.symm
    · refine Or.inr (by_contra fun hnotB ↦ ?_)
      have haU : a ∈ U := ⟨⟨hgt, ha_lt.trans hy₀.1.2⟩, hnotB⟩
      obtain ⟨r₀, hr₀, hball_a⟩ := Metric.isOpen_iff.1 hU_open a haU
      let d₀ := min a (r₀ / 2)
      have hd₀ : 0 < d₀ := lt_min hgt (half_pos hr₀)
      have hd₀_a : d₀ ≤ a := min_le_left _ _; have hd₀_r : d₀ ≤ r₀ / 2 := min_le_right _ _
      linarith [csInf_le hbddL (⟨⟨by linarith, by linarith⟩, fun z hz ↦ by
        rcases lt_or_ge z a with hza | hza
        · exact hball_a (by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            exact ⟨by linarith [hz.1], by linarith⟩)
        · rcases eq_or_lt_of_le hza with rfl | hgt_za
          · exact haU
          · exact hIoo_sub ⟨hgt_za, hz.2.trans hb_gt⟩⟩ : a - d₀ ∈ L)]
  have hb_end : b = lam ∨ b ∈ brokenSet hlam h := by
    rcases eq_or_lt_of_le hb_le with heq | hlt
    · exact Or.inl heq
    · refine Or.inr (by_contra fun hnotB ↦ ?_)
      have hbU : b ∈ U := ⟨⟨hy₀.1.1.trans hb_gt, hlt⟩, hnotB⟩
      obtain ⟨r₀, hr₀, hball_b⟩ := Metric.isOpen_iff.1 hU_open b hbU
      let d₀ := min (lam - b) (r₀ / 2)
      have hd₀ : 0 < d₀ := lt_min (sub_pos.2 hlt) (half_pos hr₀)
      have hd₀_l : d₀ ≤ lam - b := min_le_left _ _; have hd₀_r : d₀ ≤ r₀ / 2 := min_le_right _ _
      linarith [le_csSup hbddR (⟨⟨by linarith, by linarith⟩, fun z hz ↦ by
        rcases le_or_gt z b with hzb | hzb
        · rcases eq_or_lt_of_le hzb with rfl | hlt_zb
          · exact hbU
          · exact hIoo_sub ⟨ha_lt.trans hz.1, hlt_zb⟩
        · exact hball_b (by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            exact ⟨by linarith, by linarith [hz.2]⟩)⟩ :
        b + d₀ ∈ R)]
  refine ⟨a, b, ha_lt, hb_gt, hIoo_sub, ha_end, hb_end, fun a' b' hsub' hnotd z hz ↦ ?_⟩
  obtain ⟨w, hw1, hw2⟩ := Set.not_disjoint_iff.1 hnotd
  have h0_le_a' : 0 ≤ a' := le_of_not_gt fun hneg ↦ by
    let c₀ : ℝ := min 0 b'
    have hm : a' < c₀ := lt_min hneg (hw2.1.trans hw2.2)
    have hc₀_0 : c₀ ≤ 0 := min_le_left 0 b'; have hc₀_b : c₀ ≤ b' := min_le_right 0 b'
    linarith [(hsub' (⟨by linarith, by linarith⟩ : (a' + c₀) / 2 ∈ Ioo a' b')).1.1]
  have hb'_le_lam : b' ≤ lam := le_of_not_gt fun hgt ↦ by
    let c₁ : ℝ := max lam a'
    have hm : c₁ < b' := max_lt hgt (hw2.1.trans hw2.2)
    have hl_c₁ : lam ≤ c₁ := le_max_left lam a'; have ha_c₁ : a' ≤ c₁ := le_max_right lam a'
    linarith [(hsub' (⟨by linarith, by linarith⟩ : (c₁ + b') / 2 ∈ Ioo a' b')).1.2]
  have ha_le : a ≤ min a a' := csInf_le hbddL ⟨⟨le_min ha_ge h0_le_a',
    (min_le_left a a').trans ha_lt.le⟩, fun t ht ↦ by
    by_cases hta : a < t
    · exact hIoo_sub ⟨hta, ht.2.trans hb_gt⟩
    · rcases le_or_gt a a' with hle | hgt
      · exact absurd (min_eq_left hle ▸ ht.1) hta
      · exact hsub' ⟨min_eq_right hgt.le ▸ ht.1, by linarith [hw1.1, hw2.2]⟩⟩
  have hb_ge : max b b' ≤ b := le_csSup hbddR ⟨⟨hb_gt.le.trans (le_max_left b b'),
    max_le hb_le hb'_le_lam⟩, fun t ht ↦ by
    by_cases htb : t < b
    · exact hIoo_sub ⟨ha_lt.trans ht.1, htb⟩
    · rcases le_or_gt b' b with hle | hgt
      · exact absurd (max_eq_left hle ▸ ht.2) htb
      · exact hsub' ⟨by linarith [hw1.2, hw2.1], max_eq_right hgt.le ▸ ht.2⟩⟩
  exact ⟨lt_of_le_of_lt (ha_le.trans (min_le_right a a')) hz.1,
    lt_of_lt_of_le hz.2 ((le_max_right b b').trans hb_ge)⟩

/-- Fundamental theorem of calculus for `invDefStrain` and `invDefCurv` on `[0, lam]`. -/
theorem integral_invDefCurv_eq_sub (hlam : 0 < lam) (v : BarH2 lam) {a b : ℝ}
    (ha : a ∈ Icc 0 lam) (hb : b ∈ Icc 0 lam) :
    ∫ t in a..b, invDefCurv v t = invDefStrain hlam v b - invDefStrain hlam v a := by
  let dv := TauCeti.Wkp.derivW1pL 0 lam 2 v
  have hw : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 lam, isOpen_Ioo⟩
      (TauCeti.W1p.value dv) (TauCeti.W1p.gradient dv) 1 := by
    simpa using (TauCeti.W1p.hasWeakFDerivOn dv).hasWeakLineDerivOn (1 : ℝ)
  have hrep : (TauCeti.W1p.value dv : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)]
      invDefStrain hlam v := by
    dsimp only [dv]; rw [TauCeti.Wkp.value_derivW1pL]
    exact gradient_lowerOrder_ae_eq_invDefStrain hlam v
  have hsub := hw.integral_eq_sub ((Lp.memLp (TauCeti.W1p.gradient dv)).integrable one_le_two)
    (continuous_invDefStrain hlam v).continuousOn hrep ha hb
  have hint : ∫ t in a..b, TauCeti.W1p.gradient dv t = ∫ t in a..b, invDefCurv v t := by
    refine intervalIntegral.integral_congr_ae ?_
    have hgrad_curv : (TauCeti.W1p.gradient dv : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)]
        invDefCurv v := by
      rw [funext (invDefCurv_def v)]; exact TauCeti.Wkp.gradient_derivW1pL_ae v
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hgrad_curv,
      Measure.ae_ne volume (0 : ℝ), Measure.ae_ne volume lam] with t ht hne0 hnel htIoc
    have htIcc : t ∈ Icc 0 lam :=
      uIoc_subset_uIcc htIoc |> Icc_subset_Icc (le_min ha.1 hb.1) (max_le ha.2 hb.2)
    exact ht ⟨lt_of_le_of_ne htIcc.1 hne0.symm, lt_of_le_of_ne htIcc.2 hnel⟩
  linarith

/-- Almost-everywhere classical differentiability of `invDefStrain hlam η` on `(0, lam)`. -/
theorem ae_hasDerivAt_invDefStrain (hlam : 0 < lam) (η : BarH2 lam) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 lam),
      HasDerivAt (invDefStrain hlam η) (invDefCurv η t) t := by
  let dη := TauCeti.Wkp.derivW1pL 0 lam 2 η
  have hd1 := TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL (p := 2) hlam dη
  have hgrad := (ae_restrict_iff' measurableSet_Ioo).1 (TauCeti.Wkp.gradient_derivW1pL_ae η)
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hd1, hgrad, Measure.ae_ne volume lam] with t ht1 hgt _ htIoo
  have hder := ht1 (uIoc_of_le hlam.le ▸ ⟨htIoo.1, htIoo.2.le⟩)
  have heq : (fun s ↦ TauCeti.W1p.intervalRepresentativeL (p := 2) hlam dη
      (projIcc 0 lam hlam.le s)) = invDefStrain hlam η := funext fun s ↦ by
    rw [invDefStrain_def, TauCeti.Wkp.derivIntervalRepresentativeL_def]
  rw [heq, hgt htIoo, ← invDefCurv_def] at hder
  exact hder

/-- If `invDefStrain hlam η` vanishes identically on a closed set `B`, then `invDefCurv η = 0`
almost everywhere on `(0, lam) ∩ B`. -/
theorem ae_eq_zero_invDefCurv_of_eq_zero_on_closed (hlam : 0 < lam) (η : BarH2 lam)
    {B : Set ℝ} (hB : IsClosed B) (hη0 : ∀ y ∈ B, invDefStrain hlam η y = 0) :
    invDefCurv η =ᵐ[volume.restrict (Ioo 0 lam ∩ B)] 0 := by
  let B_iso : Set ℝ := {y ∈ B | ∃ r > 0, Metric.ball y r ∩ B = {y}}
  have hiso_count : B_iso.Countable := by
    have hex : ∀ y : B_iso, ∃ q : ℚ, (q : ℝ) ∈ Metric.ball y.1
        ((Classical.choose y.2.2) / 2) := fun y ↦ by
      have hr : 0 < Classical.choose y.2.2 := (Classical.choose_spec y.2.2).1
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : y.1 < y.1 + Classical.choose y.2.2 / 2)
      refine ⟨q, ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
    choose q hq using hex
    exact Function.Injective.countable (f := q) fun x y hxy ↦ Subtype.ext (by
      have hq_eq : (q x : ℝ) = (q y : ℝ) := congrArg Rat.cast hxy
      let rx := Classical.choose x.2.2; let ry := Classical.choose y.2.2
      have hrx : 0 < rx := (Classical.choose_spec x.2.2).1
      have hry : 0 < ry := (Classical.choose_spec y.2.2).1
      have hbx : Metric.ball x.1 rx ∩ B = {x.1} := (Classical.choose_spec x.2.2).2
      have hby : Metric.ball y.1 ry ∩ B = {y.1} := (Classical.choose_spec y.2.2).2
      have hdist_xy : dist x.1 y.1 < rx / 2 + ry / 2 := by
        calc dist x.1 y.1 ≤ dist x.1 (q x : ℝ) + dist (q y : ℝ) y.1 := by
              rw [← hq_eq]; exact dist_triangle _ _ _
          _ < rx / 2 + ry / 2 := add_lt_add (by simpa [dist_comm] using hq x) (hq y)
      rcases le_total rx ry with hle | hle
      · have hx_in : x.1 ∈ Metric.ball y.1 ry ∩ B := ⟨Metric.mem_ball.2 (by linarith), x.2.1⟩
        rw [hby] at hx_in
        exact mem_singleton_iff.1 hx_in
      · have hy_in : y.1 ∈ Metric.ball x.1 rx ∩ B :=
          ⟨Metric.mem_ball.2 (by rw [dist_comm]; linarith), y.2.1⟩
        rw [hbx] at hy_in
        exact (mem_singleton_iff.1 hy_in).symm)
  have hiso_null : volume.restrict (Ioo 0 lam ∩ B) B_iso = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (hiso_count.measure_zero volume)) zero_le
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left
      (ae_hasDerivAt_invDefStrain hlam η),
    ae_restrict_mem (measurableSet_Ioo.inter hB.measurableSet),
    compl_mem_ae_iff.2 hiso_null] with y hd hyI hy_not_iso
  have hseq : ∀ n : ℕ, ∃ z ∈ B, z ≠ y ∧ dist z y < 1 / (n + 1 : ℝ) := fun n ↦ by
    by_contra hno; push Not at hno
    refine hy_not_iso ⟨hyI.2, 1 / (n + 1 : ℝ), by positivity, Subset.antisymm (fun z hz ↦ ?_)
      (singleton_subset_iff.2 ⟨Metric.mem_ball_self (by positivity), hyI.2⟩)⟩
    by_contra hne; exact (hno z hz.2 hne).not_gt (Metric.mem_ball.1 hz.1)
  choose zs hzsB hzs_ne hzs_dist using hseq
  have hzs_lim : Tendsto zs atTop (𝓝 y) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ (hzs_dist n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hlim0 :
      Tendsto (fun n ↦ (zs n - y)⁻¹ • (invDefStrain hlam η (zs n) - invDefStrain hlam η y))
        atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n ↦ by rw [hη0 (zs n) (hzsB n), hη0 y hyI.2, sub_self, smul_zero]
  exact tendsto_nhds_unique
    ((hasDerivAt_iff_tendsto_slope.1 hd).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within zs hzs_lim
        (Eventually.of_forall fun n ↦ mem_compl_singleton_iff.2 (hzs_ne n)))) hlim0

/-- Poincaré inequality for `u ∈ testSubmodule hlam` (`u(0) = u(lam) = 0`): bounds `‖u‖` in
`BarH2 lam` by `(2 * lam + 2 * lam ^ 2 + 1) * ‖invDefCurv u‖_{L²(0, lam)}`. -/
theorem poincare_barH2_test (hlam : 0 < lam) {u : BarH2 lam} (hu : u ∈ testSubmodule hlam) :
    ‖u‖ ≤ (2 * lam + 2 * lam ^ 2 + 1) * Real.sqrt (∫ y in Ioo 0 lam, invDefCurv u y ^ 2) := by
  have hp := TauCeti.Wkp.norm_lowerOrder_le_of_mem_w1p0Submodule hlam u
    ((mem_testSubmodule_iff_lowerOrder_mem_w1p0Submodule hlam u).1 hu)
  simp only [sub_zero] at hp
  have hsq := TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 u
  have hig : ‖TauCeti.Wkp.iteratedGradient 1 u‖ ^ 2 = ∫ y in Ioo 0 lam, invDefCurv u y ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have heq : ‖TauCeti.Wkp.iteratedGradient 1 u y‖ = |TauCeti.Wkp.iteratedGradient 1 u y 1| := by
      refine le_antisymm ?_
        (by simpa using (TauCeti.Wkp.iteratedGradient 1 u y).le_opNorm (1 : ℝ))
      refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun x ↦ ?_
      conv_lhs => rw [show x = x • (1 : ℝ) by simp, map_smul, smul_eq_mul]
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
    dsimp only
    rw [invDefCurv_def, heq, sq_abs]
  have hnn : 0 ≤ ∫ y in Ioo 0 lam, invDefCurv u y ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  have hig_le : ‖TauCeti.Wkp.iteratedGradient 1 u‖ ≤
      Real.sqrt (∫ y in Ioo 0 lam, invDefCurv u y ^ 2) := by
    have : ‖TauCeti.Wkp.iteratedGradient 1 u‖ ^ 2 ≤
        Real.sqrt (∫ y in Ioo 0 lam, invDefCurv u y ^ 2) ^ 2 := by rw [Real.sq_sqrt hnn, hig]
    nlinarith [norm_nonneg (TauCeti.Wkp.iteratedGradient 1 u),
      Real.sqrt_nonneg (∫ y in Ioo 0 lam, invDefCurv u y ^ 2)]
  have hu_le : ‖u‖ ≤ (2 * lam + 2 * lam ^ 2 + 1) * ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
    nlinarith [norm_nonneg u, norm_nonneg (TauCeti.Wkp.lowerOrder 1 u),
      norm_nonneg (TauCeti.Wkp.iteratedGradient 1 u),
      show (0 : ℝ) ≤ 2 * lam + 2 * lam ^ 2 by positivity]
  exact hu_le.trans (mul_le_mul_of_nonneg_left hig_le (by positivity))

end StabilityGluing

end Papers.arxiv_2512_04479

end
