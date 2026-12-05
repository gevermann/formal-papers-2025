module

public import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
public import Papers.arxiv_2504_10628.DuhamelFixedPoint
public import Papers.arxiv_2504_10628.PDEEquivalence

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Space-Time Duhamel Bochner Identity, Duhamel Operator $t_{a,b}$, and Strip IVP

This module transfers the frequency-space Bochner identity `duhamelUHat_eq_add_intervalIntegral`
to physical space (`duhamelUSlice_eq_add_intervalIntegral`), proves the weak time-derivative
identity `weak_dt_duhamelU`, constructs the Duhamel operator
`duhamelOp` ($t_{a,b} : W^{1,(6,2)}(\mathbb{R} \times [0, T]) \to
W^{1,(6,2)}(\mathbb{R} \times [0, T])$), defines strip solutions
`IsSolutionOnStrip`, and establishes slicewise lifting/uniqueness and
frequency-space weak derivative identities for `W162 T`.

## Main declarations

* `intervalIntegrable_duhamelUtSlice`, `duhamelUSlice_eq_add_intervalIntegral` — physical-space
  Bochner time-integral representation $u(\cdot, t) = u_0 + \int_0^t \partial_s u(\cdot, s)\,ds$.
* `weak_dt_duhamelU`, `isWeakSpaceTimeDeriv6AndTime_duhamel` — weak time derivative and full
  $W^{1,(6,2)}(\mathbb{R} \times [0, T])$ weak derivative compatibility for the Duhamel lift.
* `duhamelOp`, `val_duhamelOp`, `dx6_duhamelOp`, `dt_duhamelOp` — the Duhamel operator
  $t_{a,b} : W^{1,(6,2)}(\mathbb{R} \times [0, T]) \to W^{1,(6,2)}(\mathbb{R} \times [0, T])$.
* `IsSolutionOnStrip`, `isSolutionOnStrip_iff` — IVP solution predicate.
* `stripSliceLp_liftSliceLp_ae`, `eq_of_stripSliceLp_ae_eq`, `ae_fourier1DRealLp_dx6_eq` —
  slice extraction of `liftSliceLp` and frequency-space
  $\widehat{\partial_x^6 w} = -p^6 \widehat{w}$.

## Source correspondence

* Compiled source `main.tex` (`arXiv:2504.10628`), Sections 1–2:
  * `\label{h}`, `\label{ic}`: `IsSolutionOnStrip`.
  * `\label{duh}`, `\label{aux}`: `duhamelOp`.
  * `\label{dudtl2}`: `weak_dt_duhamelU`, `isWeakSpaceTimeDeriv6AndTime_duhamel`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_10628

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

/-! ### 1. Physical-Space Bochner Time-Derivative Identity -/

private lemma fourier1DRealLp_injective : Function.Injective fourier1DRealLp := by
  intro f g h
  have hcomp : Complex.ofRealCLM.compLp (f - g) =
      Complex.ofRealCLM.compLp f - Complex.ofRealCLM.compLp g := by
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (f - g),
      Lp.coeFn_sub (Complex.ofRealCLM.compLp f) (Complex.ofRealCLM.compLp g),
      Complex.ofRealCLM.coeFn_compLp f, Complex.ofRealCLM.coeFn_compLp g,
      Lp.coeFn_sub f g] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.sub_apply, h3, h4, h5]
    simp
  have hsub : fourier1DRealLp (f - g) = 0 := by
    rw [fourier1DRealLp_def, fourier1DRealLp_def] at h
    rw [fourier1DRealLp_def, hcomp, map_sub, h, sub_self]
  have hnorm : ‖f - g‖ = 0 := by
    rw [← norm_fourier1DRealLp (f - g), hsub, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

private def invFourierRealCLM :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  (Complex.reCLM.compLpL 2 (volume : Measure ℝ)).comp
    (fourier1DLp.symm.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ)

private lemma invFourierRealSlice_u0Hat (u₀ : SpaceH6) :
    invFourierRealSlice (u0Hat u₀) = h6Value u₀ := by
  apply fourier1DRealLp_injective
  rw [fourier1DRealLp_invFourierRealSlice_of_hermitian (isHermitianLp_u0Hat u₀)]
  rfl

/-- Bochner interval integrability of the physical-space time-derivative slice
`duhamelUtSlice` on `[0, t]`. -/
theorem intervalIntegrable_duhamelUtSlice {a T t : ℝ} (ha : 0 ≤ a) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6) (v : W162 T) :
    IntervalIntegrable
      (fun s : ℝ ↦ duhamelUtSlice a b ha G G6 hG_int hG6 hG6_int hF T u₀ v s) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0]
  exact invFourierRealCLM.integrable_comp
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mp
      (intervalIntegrable_duhamelUtHat ha ht0 htT b G G6 hG_int hG6 hG6_int hF u₀ v))

/-- Physical-space Bochner fundamental theorem of calculus identity on `[0, t]`:
$u(\cdot, t) = u_0 + \int_0^t \partial_s u(\cdot, s)\,ds$ in $L^2(\mathbb{R})$. -/
theorem duhamelUSlice_eq_add_intervalIntegral {a T t : ℝ} (ha : 0 ≤ a) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6) (v : W162 T) :
    duhamelUSlice a b ha G hG_int hF T u₀ v t =
      h6Value u₀ +
        ∫ s in (0 : ℝ)..t, duhamelUtSlice a b ha G G6 hG_int hG6 hG6_int hF T u₀ v s := by
  have h1 := congrArg invFourierRealCLM
    (duhamelUHat_eq_add_intervalIntegral ha ht0 htT b G G6 hG_int hG6 hG6_int hF u₀ v)
  rw [map_add, ← invFourierRealCLM.intervalIntegral_comp_comm
    (intervalIntegrable_duhamelUtHat ha ht0 htT b G G6 hG_int hG6 hG6_int hF u₀ v)] at h1
  change invFourierRealSlice (duhamelUHat a b ha G hG_int hF T u₀ v t) =
    invFourierRealSlice (u0Hat u₀) +
      ∫ s in (0 : ℝ)..t,
        invFourierRealSlice (duhamelUtHat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v s)
    at h1
  rwa [invFourierRealSlice_u0Hat] at h1

/-! ### 2. Weak Time Derivative and Duhamel Operator $t_{a,b}$ -/

private lemma exists_bound_of_continuous_hasCompactSupport {α : Type*} [TopologicalSpace α]
    {f : α → ℝ} (hc : Continuous f) (hs : HasCompactSupport f) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : α, |f x| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := hs.isCompact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M₀ 1, by positivity, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport f
  · simpa [Real.norm_eq_abs] using (hM₀ x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
    positivity

private lemma continuous_deriv_snd_loc {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun t : ℝ ↦ φ (p.1, t)) p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun t : ℝ ↦ φ (p.1, t)) p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ φ p (0, 1) := by
    ext ⟨x, t⟩
    have hf := ((hφ.differentiable (by simp)) (x, t)).hasFDerivAt
    have hg : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    exact (hf.comp_hasDerivAt t hg).deriv
  rw [heq]
  exact ((hφ.fderiv_right (m := (↑(⊤ : ℕ∞))) (by simp)).clm_apply contDiff_const).continuous

private lemma hasCompactSupport_deriv_snd_loc {φ : ℝ × ℝ → ℝ}
    (hsupp : HasCompactSupport φ) :
    HasCompactSupport (fun p : ℝ × ℝ ↦ deriv (fun t : ℝ ↦ φ (p.1, t)) p.2) := by
  refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun ⟨x, t⟩ hx ↦ ?_
  rw [Function.mem_support] at hx
  by_contra hnot
  have hzero : (fun s : ℝ ↦ φ (x, s)) =ᶠ[𝓝 t] 0 := by
    have hopen : IsOpen ((tsupport φ)ᶜ) := (isClosed_tsupport (f := φ)).isOpen_compl
    have hnhds : (fun s : ℝ ↦ (x, s)) ⁻¹' (tsupport φ)ᶜ ∈ 𝓝 t :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hopen.mem_nhds hnot)
    filter_upwards [hnhds] with s hs
    exact image_eq_zero_of_notMem_tsupport hs
  have hd0 : deriv (fun s : ℝ ↦ φ (x, s)) t = 0 := by
    rw [hzero.deriv_eq]; simp
  exact hx hd0

private lemma integral_slice_mul_deriv_snd_eq {T s : ℝ} (hsT : s ≤ T)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hsupp : HasCompactSupport φ)
    (htsupp : tsupport φ ⊆ Set.univ ×ˢ Set.Ioo 0 T) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (∫ t in s..T, ∫ x : ℝ, f x * deriv (fun r : ℝ ↦ φ (x, r)) t) =
      -∫ x : ℝ, f x * φ (x, s) := by
  let μ_s : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc s T)
  have hfin : IsFiniteMeasure μ_s := ⟨by simp [μ_s]⟩
  obtain ⟨R, hR_pos, hR⟩ : ∃ R : ℝ, 0 < R ∧ tsupport φ ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-R) R := by
    obtain ⟨B, hB⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
    refine ⟨max B 1, by positivity, fun p hp ↦ ?_⟩
    have hpB := hB hp
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hpB
    have h1 : |p.1| ≤ max B 1 := (le_max_left _ _).trans (hpB.trans (le_max_left _ _))
    have h2 : |p.2| ≤ max B 1 := (le_max_right _ _).trans (hpB.trans (le_max_left _ _))
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  let dφ : ℝ × ℝ → ℝ := fun p ↦ deriv (fun r : ℝ ↦ φ (p.1, r)) p.2
  have hdφ_cont : Continuous dφ := continuous_deriv_snd_loc hφ
  have hdφ_supp : HasCompactSupport dφ := hasCompactSupport_deriv_snd_loc hsupp
  obtain ⟨M, _, hM⟩ := exists_bound_of_continuous_hasCompactSupport hdφ_cont hdφ_supp
  have hint_prod : Integrable (fun q : ℝ × ℝ ↦ f q.1 * dφ (q.1, q.2)) (volume.prod μ_s) := by
    have hasm : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ f q.1 * dφ (q.1, q.2)) (volume.prod μ_s) :=
      ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul hdφ_cont.aestronglyMeasurable
    have hdom : Integrable (fun q : ℝ × ℝ ↦
        (‖f q.1‖ * (Set.Icc (-R) R).indicator (fun _ ↦ M) q.1) *
          (1 : ℝ)) (volume.prod μ_s) := by
      have h1 :
          Integrable (fun x : ℝ ↦ ‖f x‖ * (Set.Icc (-R) R).indicator (fun _ ↦ M) x) volume := by
        have hmem_ind : MemLp ((Set.Icc (-R) R).indicator (fun _ ↦ M)) 2 volume := by
          rw [memLp_two_iff_integrable_sq_norm
            (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable]
          have heq_sq : (fun x : ℝ ↦ ‖(Set.Icc (-R) R).indicator (fun _ ↦ M) x‖ ^ 2) =
              (Set.Icc (-R) R).indicator (fun _ ↦ M ^ 2) := by
            ext x; by_cases hx : x ∈ Set.Icc (-R) R <;> simp [hx]
          rw [heq_sq]
          exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
            measurableSet_Icc
        exact (Lp.memLp f).norm.integrable_mul hmem_ind
      exact h1.mul_prod (integrable_const (1 : ℝ))
    refine hdom.mono' hasm ?_
    refine .of_forall fun ⟨x, t⟩ ↦ ?_
    rw [norm_mul, Real.norm_eq_abs, mul_one]
    by_cases hx : x ∈ Set.Icc (-R) R
    · simp only [hx, Set.indicator_of_mem]
      exact mul_le_mul_of_nonneg_left (hM (x, t)) (abs_nonneg _)
    · have hnot : (x, t) ∉ tsupport φ := fun hm ↦ hx (hR hm).1
      have hzero : (fun r : ℝ ↦ φ (x, r)) =ᶠ[𝓝 t] 0 := by
        filter_upwards
          [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
            ((isClosed_tsupport (f := φ)).isOpen_compl.mem_nhds hnot)] with r hr
        exact image_eq_zero_of_notMem_tsupport hr
      have h0 : dφ (x, t) = 0 := by dsimp only [dφ]; rw [hzero.deriv_eq]; simp
      simp [hx, h0]
  rw [intervalIntegral.integral_of_le hsT]
  change ∫ t : ℝ, ∫ x : ℝ, f x * dφ (x, t) ∂volume ∂μ_s = -∫ x : ℝ, f x * φ (x, s)
  rw [← MeasureTheory.integral_prod_symm (fun q : ℝ × ℝ ↦ f q.1 * dφ (q.1, q.2)) hint_prod,
    MeasureTheory.integral_prod (fun q : ℝ × ℝ ↦ f q.1 * dφ (q.1, q.2)) hint_prod,
    ← integral_neg]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hsT]
  have hftc : (∫ t in s..T, dφ (x, t)) = φ (x, T) - φ (x, s) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ φ (x, t)) (f' := fun t : ℝ ↦ dφ (x, t)) (fun t _ ↦ ?_) ?_
    · have hf := ((hφ.differentiable (by simp)) (x, t)).hasFDerivAt
      have hg : HasDerivAt (fun r : ℝ ↦ (x, r)) (0, 1) t :=
        (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
      have hcomp := hf.comp_hasDerivAt t hg
      convert hcomp using 1
      · rfl
      · exact hcomp.deriv
    · exact (hdφ_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable s T
  have hφT : φ (x, T) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    exact lt_irrefl T (htsupp hmem).2.2
  rw [hftc, hφT, zero_sub, mul_neg]

/-- Weak time-derivative identity for the physical-space Duhamel lift:
$\int_{\mathbb{R}\times(0,T)} u(x,t)\,\partial_t\varphi(x,t)\,dx\,dt =
  -\int_{\mathbb{R}\times(0,T)} (\partial_t u)(x,t)\,\varphi(x,t)\,dx\,dt$
for all $\varphi \in C_c^\infty(\mathbb{R} \times (0, T))$. -/
theorem weak_dt_duhamelU {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6) (v : W162 T) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hsupp : HasCompactSupport φ)
    (htsupp : tsupport φ ⊆ Set.univ ×ˢ Set.Ioo 0 T) :
    ∫ p : ℝ × ℝ, (duhamelU ha b G hG_int hF u₀ v) p *
      deriv (fun t : ℝ ↦ φ (p.1, t)) p.2 ∂(μStrip T) =
    -∫ p : ℝ × ℝ, (duhamelUt ha b G G6 hG_int hG6 hG6_int hF u₀ v) p * φ p ∂(μStrip T) := by
  let dφ : ℝ × ℝ → ℝ := fun p ↦ deriv (fun t : ℝ ↦ φ (p.1, t)) p.2
  have hdφ_cont : Continuous dφ := continuous_deriv_snd_loc hφ
  have hdφ_supp : HasCompactSupport dφ := hasCompactSupport_deriv_snd_loc hsupp
  rw [duhamelU_def, duhamelUt_def]
  rw [integral_liftSliceLp_mul hT _ _ hdφ_cont hdφ_supp,
    integral_liftSliceLp_mul hT _ _ hφ.continuous hsupp]
  let u_t : ℝ → Lp ℝ 2 (volume : Measure ℝ) :=
    duhamelUtSlice a b ha G G6 hG_int hG6 hG6_int hF T u₀ v
  let μ_T : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 T)
  have hfin_T : IsFiniteMeasure μ_T := ⟨by simp [μ_T]⟩
  have hut_mem : MemLp u_t 2 μ_T :=
    memLp_duhamelUtSlice ha b G G6 hG_int hG6 hG6_int hF u₀ v
  let Ψ : Lp (Lp ℝ 2 (volume : Measure ℝ)) 2 μ_T :=
    (memLp_testSliceLp T hdφ_cont hdφ_supp).toLp (testSliceLp hdφ_cont hdφ_supp)
  have hΨ_ae : Ψ =ᵐ[μ_T] testSliceLp hdφ_cont hdφ_supp :=
    (memLp_testSliceLp T hdφ_cont hdφ_supp).coeFn_toLp
  have hpair_test : ∀ (t : ℝ) (g : Lp ℝ 2 (volume : Measure ℝ)),
      (∫ x : ℝ, g x * dφ (x, t)) = ⟪testSliceLp hdφ_cont hdφ_supp t, g⟫_ℝ := by
    intro t g
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_slice_fst hdφ_cont hdφ_supp t).coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  let T_tri : Set (ℝ × ℝ) := { q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 ≤ T }
  have hT_tri : MeasurableSet T_tri :=
    (measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_snd measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const))
  let K2 : ℝ × ℝ → ℝ := fun q ↦ T_tri.indicator (fun p : ℝ × ℝ ↦ ⟪Ψ p.1, u_t p.2⟫_ℝ) q
  have hK2_int : Integrable K2 (μ_T.prod μ_T) := by
    have hasm_K2 : AEStronglyMeasurable K2 (μ_T.prod μ_T) := by
      have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ⟪Ψ p.1, u_t p.2⟫_ℝ) (μ_T.prod μ_T) :=
        continuous_inner.comp_aestronglyMeasurable
          (((Lp.aestronglyMeasurable Ψ).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst).prodMk
            (hut_mem.aestronglyMeasurable.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_snd))
      exact h1.indicator hT_tri
    have hdom_K2 : Integrable (fun q : ℝ × ℝ ↦ ‖Ψ q.1‖ * ‖u_t q.2‖) (μ_T.prod μ_T) :=
      ((Lp.memLp Ψ).norm.integrable one_le_two).mul_prod (hut_mem.norm.integrable one_le_two)
    refine hdom_K2.mono' hasm_K2 (.of_forall fun ⟨t, s⟩ ↦ ?_)
    dsimp only [K2]
    by_cases hq : (t, s) ∈ T_tri
    · simp only [hq, Set.indicator_of_mem]
      exact norm_inner_le_norm (Ψ t) (u_t s)
    · simp only [hq, not_false_eq_true, Set.indicator_of_notMem, norm_zero]
      positivity
  have hsplit : (∫ t in (0 : ℝ)..T, ∫ x : ℝ,
        (duhamelUSlice a b ha G hG_int hF T u₀ v t) x * dφ (x, t)) =
      (∫ t in (0 : ℝ)..T, ∫ x : ℝ, (h6Value u₀) x * dφ (x, t)) +
        ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, ∫ x : ℝ, (u_t s) x * dφ (x, t) := by
    have hpt : ∀ t ∈ Set.Ioc 0 T,
        (∫ x : ℝ, (duhamelUSlice a b ha G hG_int hF T u₀ v t) x * dφ (x, t)) =
          (∫ x : ℝ, (h6Value u₀) x * dφ (x, t)) +
            ∫ s in (0 : ℝ)..t, ∫ x : ℝ, (u_t s) x * dφ (x, t) := by
      intro t ht
      rw [hpair_test, duhamelUSlice_eq_add_intervalIntegral ha ht.1.le ht.2 b G G6 hG_int hG6
        hG6_int hF u₀ v, inner_add_right, ← hpair_test t (h6Value u₀)]
      congr 1
      let L_ψ : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] ℝ :=
        innerSL ℝ (testSliceLp hdφ_cont hdφ_supp t)
      change L_ψ (∫ s in (0 : ℝ)..t, u_t s) = _
      rw [← L_ψ.intervalIntegral_comp_comm
        (intervalIntegrable_duhamelUtSlice ha ht.1.le ht.2 b G G6 hG_int hG6 hG6_int hF u₀ v)]
      refine intervalIntegral.integral_congr_ae (.of_forall fun s _ ↦ ?_)
      exact (hpair_test t (u_t s)).symm
    obtain ⟨R, _, hR⟩ : ∃ R : ℝ, 0 < R ∧ tsupport dφ ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-R) R := by
      obtain ⟨B, hB⟩ := hdφ_supp.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
      refine ⟨max B 1, by positivity, fun p hp ↦ ?_⟩
      have hpB := hB hp
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hpB
      exact ⟨abs_le.mp ((le_max_left _ _).trans (hpB.trans (le_max_left _ _))),
        abs_le.mp ((le_max_right _ _).trans (hpB.trans (le_max_left _ _)))⟩
    obtain ⟨M, _, hM⟩ := exists_bound_of_continuous_hasCompactSupport hdφ_cont hdφ_supp
    have hint1 : IntervalIntegrable
        (fun t : ℝ ↦ ∫ x : ℝ, (h6Value u₀) x * dφ (x, t)) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      have hcont : Continuous (fun t : ℝ ↦ ∫ x : ℝ, (h6Value u₀) x * dφ (x, t)) := by
        refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
        refine continuousAt_of_dominated (bound := fun x : ℝ ↦
            ‖(h6Value u₀) x‖ * (Set.Icc (-R) R).indicator (fun _ ↦ M) x)
          (.of_forall fun t ↦ ((Lp.aestronglyMeasurable (h6Value u₀)).mul
            (hdφ_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable))
          (.of_forall fun t ↦ .of_forall fun x ↦ ?_) ?_ (.of_forall fun x ↦ ?_)
        · rw [Real.norm_eq_abs, abs_mul]
          by_cases hx : x ∈ Set.Icc (-R) R
          · simp only [hx, Set.indicator_of_mem]
            exact mul_le_mul_of_nonneg_left (hM (x, t)) (abs_nonneg _)
          · have h0 : dφ (x, t) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hR hm).1
            simp [hx, h0]
        · have hmem_ind : MemLp ((Set.Icc (-R) R).indicator (fun _ ↦ M)) 2 volume := by
            rw [memLp_two_iff_integrable_sq_norm
              (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable]
            have heq_sq : (fun x : ℝ ↦ ‖(Set.Icc (-R) R).indicator (fun _ ↦ M) x‖ ^ 2) =
                (Set.Icc (-R) R).indicator (fun _ ↦ M ^ 2) := by
              ext x; by_cases hx : x ∈ Set.Icc (-R) R <;> simp [hx]
            rw [heq_sq]
            exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
              measurableSet_Icc
          exact (Lp.memLp (h6Value u₀)).norm.integrable_mul hmem_ind
        · exact (continuous_const.mul
            (hdφ_cont.comp (continuous_const.prodMk continuous_id))).continuousAt
      exact hcont.integrableOn_Ioc
    have hint2 : IntervalIntegrable
        (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, ∫ x : ℝ, (u_t s) x * dφ (x, t)) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      refine hK2_int.integral_prod_left.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hΨ_ae] with t ht hΨt
      rw [intervalIntegral.integral_of_le ht.1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hsub : Set.Ioo 0 t ⊆ Set.Ioo 0 T := Set.Ioo_subset_Ioo_right ht.2
      have heq_s : (fun s : ℝ ↦ K2 (t, s)) =
          (Set.Ioo 0 t).indicator (fun s ↦ ∫ x : ℝ, (u_t s) x * dφ (x, t)) := by
        ext s
        by_cases hs : s ∈ Set.Ioo 0 t
        · have hq : (t, s) ∈ T_tri := ⟨hs.1, hs.2, ht.2⟩
          simp [hs, K2, hq, hΨt, hpair_test]
        · have hq : (t, s) ∉ T_tri := fun h ↦ hs ⟨h.1, h.2.1⟩
          simp [hs, K2, hq]
      rw [heq_s, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [← intervalIntegral.integral_add hint1 hint2]
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le (a := (0 : ℝ)) (b := T) hT]
    exact Eventually.of_forall hpt
  rw [hsplit]
  have hterm1 : (∫ t in (0 : ℝ)..T, ∫ x : ℝ, (h6Value u₀) x * dφ (x, t)) = 0 := by
    rw [integral_slice_mul_deriv_snd_eq hT hφ hsupp htsupp (h6Value u₀)]
    have hφ0 : ∀ x : ℝ, φ (x, 0) = 0 := by
      intro x
      refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_
      exact lt_irrefl 0 (htsupp hm).2.1
    simp [hφ0]
  have hterm2 : (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, ∫ x : ℝ, (u_t s) x * dφ (x, t)) =
      -∫ s in (0 : ℝ)..T, ∫ x : ℝ, (u_t s) x * φ (x, s) := by
    have hLHS : (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, ∫ x : ℝ, (u_t s) x * dφ (x, t)) =
        ∫ q : ℝ × ℝ, K2 q ∂(μ_T.prod μ_T) := by
      rw [intervalIntegral.integral_of_le hT, MeasureTheory.integral_prod K2 hK2_int]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hΨ_ae] with t ht hΨt
      rw [intervalIntegral.integral_of_le ht.1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hsub : Set.Ioo 0 t ⊆ Set.Ioc 0 T :=
        Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right ht.2)
      have heq_s : (fun s : ℝ ↦ K2 (t, s)) =
          (Set.Ioo 0 t).indicator (fun s ↦ ∫ x : ℝ, (u_t s) x * dφ (x, t)) := by
        ext s
        by_cases hs : s ∈ Set.Ioo 0 t
        · have hq : (t, s) ∈ T_tri := ⟨hs.1, hs.2, ht.2⟩
          simp [hs, K2, hq, hΨt, hpair_test]
        · have hq : (t, s) ∉ T_tri := fun h ↦ hs ⟨h.1, h.2.1⟩
          simp [hs, K2, hq]
      dsimp only [μ_T]
      rw [heq_s, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [hLHS, MeasureTheory.integral_prod_symm K2 hK2_int, intervalIntegral.integral_of_le hT,
      ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hsub_s : Set.Ioc s T ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc_left hs.1.le
    have heq_t : (fun t : ℝ ↦ K2 (t, s)) =ᵐ[μ_T]
        (Set.Ioc s T).indicator (fun t ↦ ∫ x : ℝ, (u_t s) x * dφ (x, t)) := by
      filter_upwards [hΨ_ae] with t hΨt
      by_cases ht : t ∈ Set.Ioc s T
      · have hq : (t, s) ∈ T_tri := ⟨hs.1, ht.1, ht.2⟩
        simp [ht, K2, hq, hΨt, hpair_test]
      · have hq : (t, s) ∉ T_tri := fun h ↦ ht ⟨h.2.1, h.2.2⟩
        simp [ht, K2, hq]
    dsimp only [μ_T]
    rw [integral_congr_ae heq_t, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict_of_subset hsub_s, ← intervalIntegral.integral_of_le hs.2,
      integral_slice_mul_deriv_snd_eq hs.2 hφ hsupp htsupp (u_t s)]
  rw [hterm1, zero_add, hterm2]

/-- Full $W^{1,(6,2)}(\mathbb{R} \times [0, T])$ weak space-time derivative compatibility for the
physical-space Duhamel lifts `(duhamelU, duhamelU6, duhamelUt)`. -/
theorem isWeakSpaceTimeDeriv6AndTime_duhamel {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6) (v : W162 T) :
    IsWeakSpaceTimeDeriv6AndTime T
      (duhamelU ha b G hG_int hF u₀ v)
      (duhamelU6 ha b G G6 hG_int hG6 hG6_int hF u₀ v)
      (duhamelUt ha b G G6 hG_int hG6 hG6_int hF u₀ v) :=
  fun _ hφ hsupp htsupp ↦
    ⟨weak_dx6_duhamelU ha hT b G G6 hG_int hG6 hG6_int hF u₀ v hφ hsupp,
     weak_dt_duhamelU ha hT b G G6 hG_int hG6 hG6_int hF u₀ v hφ hsupp htsupp⟩

/-- The Duhamel operator $t_{a,b} : W^{1,(6,2)}(\mathbb{R} \times [0, T]) \to
W^{1,(6,2)}(\mathbb{R} \times [0, T])$. -/
@[expose] def duhamelOp {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6) (v : W162 T) : W162 T :=
  W162.mk'
    (duhamelU ha b G hG_int hF u₀ v)
    (duhamelU6 ha b G G6 hG_int hG6 hG6_int hF u₀ v)
    (duhamelUt ha b G G6 hG_int hG6 hG6_int hF u₀ v)
    (isWeakSpaceTimeDeriv6AndTime_duhamel ha hT b G G6 hG_int hG6 hG6_int hF u₀ v)

@[simp] lemma val_duhamelOp {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6) (v : W162 T) :
    W162.val (duhamelOp ha hT b G G6 hG_int hG6 hG6_int hF u₀ v) =
      duhamelU ha b G hG_int hF u₀ v := rfl

@[simp] lemma dx6_duhamelOp {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6) (v : W162 T) :
    W162.dx6 (duhamelOp ha hT b G G6 hG_int hG6 hG6_int hF u₀ v) =
      duhamelU6 ha b G G6 hG_int hG6 hG6_int hF u₀ v := rfl

@[simp] lemma dt_duhamelOp {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6) (v : W162 T) :
    W162.dt (duhamelOp ha hT b G G6 hG_int hG6 hG6_int hF u₀ v) =
      duhamelUt ha b G G6 hG_int hG6 hG6_int hF u₀ v := rfl

/-! ### 3. Initial-Value Problem and Fixed-Point Equivalence -/

/-- A function $w \in W^{1,(6,2)}(\mathbb{R} \times [0, T])$ is a solution of the nonlocal
reaction-diffusion initial-value problem with initial datum
$u_0 \in H^6(\mathbb{R})$ if for almost every time slice $t \in (0, T]$ in $L^2(\mathbb{R})$:
1. $\partial_t w(\cdot, t) = \partial_x^6 w(\cdot, t) + b\,\partial_x w(\cdot, t) + a\,w(\cdot, t) +
   \int_{-\infty}^\infty G(x - y) F(w(y, t), y)\,dy$, and
2. $w(\cdot, t) = u_0 + \int_0^t \partial_s w(\cdot, s)\,ds$. -/
@[expose] def IsSolutionOnStrip {a T : ℝ} (b : ℝ) (G : ℝ → ℝ) (hG_int : Integrable G volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (u₀ : SpaceH6) (w : W162 T) : Prop :=
  (∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioc 0 T)),
    stripSliceLp T (W162.dt w) t =
      stripSliceLp T (W162.dx6 w) t +
        b • invFourierRealSlice
          (freqFirstOfPair
            (fourier1DRealLp (stripSliceLp T (W162.val w) t))
            (fourier1DRealLp (stripSliceLp T (W162.dx6 w) t))) +
        a • stripSliceLp T (W162.val w) t +
        realConvLp hG_int
          (nemytskiiSliceLp hF (Lp.memLp (stripSliceLp T (W162.val w) t)))) ∧
  (∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioc 0 T)),
    stripSliceLp T (W162.val w) t =
      h6Value u₀ + ∫ s in (0 : ℝ)..t, stripSliceLp T (W162.dt w) s)

/-- Definitional unfolding of `IsSolutionOnStrip`. -/
theorem isSolutionOnStrip_iff {a T : ℝ} (b : ℝ) (G : ℝ → ℝ) (hG_int : Integrable G volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (u₀ : SpaceH6) (w : W162 T) :
    IsSolutionOnStrip (a := a) b G hG_int hF u₀ w ↔
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioc 0 T)),
        stripSliceLp T (W162.dt w) t =
          stripSliceLp T (W162.dx6 w) t +
            b • invFourierRealSlice
              (freqFirstOfPair
                (fourier1DRealLp (stripSliceLp T (W162.val w) t))
                (fourier1DRealLp (stripSliceLp T (W162.dx6 w) t))) +
            a • stripSliceLp T (W162.val w) t +
            realConvLp hG_int
              (nemytskiiSliceLp hF (Lp.memLp (stripSliceLp T (W162.val w) t)))) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioc 0 T)),
        stripSliceLp T (W162.val w) t =
          h6Value u₀ + ∫ s in (0 : ℝ)..t, stripSliceLp T (W162.dt w) s) :=
  Iff.rfl

private lemma ae_eq_zero_Ioc_of_integral_mul_eq_zero {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioc 0 T) volume)
    (h : ∀ η : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) η → HasCompactSupport η →
      tsupport η ⊆ Set.Ioo 0 T → ∫ t in (0 : ℝ)..T, η t * g t = 0) :
    g =ᵐ[(volume : Measure ℝ).restrict (Set.Ioc 0 T)] 0 := by
  let Ω : Opens ℝ := ⟨Set.Ioo 0 T, isOpen_Ioo⟩
  have hg_loc : LocallyIntegrableOn g Ω volume :=
    (hg.mono_set Ioo_subset_Ioc_self).locallyIntegrableOn
  have hw : TauCeti.HasWeakLineDerivOn volume Ω (fun _ : ℝ ↦ (0 : ℝ)) g 1 := by
    rw [TauCeti.hasWeakLineDerivOn_iff (locallyIntegrableOn_const (0 : ℝ)) hg_loc]
    intro η hη hsupp htsupp
    have heq : (∫ t : ℝ, η t • g t) = ∫ t in (0 : ℝ)..T, η t * g t := by
      rw [intervalIntegral.integral_of_le hT, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      by_cases ht : t ∈ Set.Ioc 0 T
      · simp [ht]
      · have h0 : η t = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
          ht (Ioo_subset_Ioc_self (htsupp hm))
        simp [ht, h0]
    rw [heq, h η hη hsupp htsupp]
    simp
  have hae_ioo := hw.ae_eq (TauCeti.hasWeakLineDerivOn_zero (μ := volume) (Ω := Ω) (v := (1 : ℝ)))
  change g =ᵐ[volume.restrict (Set.Ioo 0 T)] 0 at hae_ioo
  rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hae_ioo

private lemma contDiff_iteratedDeriv_1d :
    ∀ (n : ℕ) {ψ : ℝ → ℝ}, ContDiff ℝ (↑(⊤ : ℕ∞)) ψ → ContDiff ℝ (↑(⊤ : ℕ∞)) (iteratedDeriv n ψ)
  | 0, _, hψ => by simpa [iteratedDeriv_zero] using hψ
  | n + 1, ψ, hψ => by
      simpa [iteratedDeriv_succ'] using
        contDiff_iteratedDeriv_1d n (contDiff_infty_iff_deriv.mp hψ).2

private lemma hasCompactSupport_iteratedDeriv_1d {ψ : ℝ → ℝ}
    (hψ_supp : HasCompactSupport ψ) (n : ℕ) :
    HasCompactSupport (iteratedDeriv n ψ) := by
  refine HasCompactSupport.of_support_subset_isCompact hψ_supp.isCompact fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  by_contra hnot
  have hzero : ψ =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport (f := ψ)).isOpen_compl.mem_nhds hnot] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hd0 : iteratedDeriv n ψ x = 0 := by rw [hzero.iteratedDeriv_eq]; simp
  exact hx hd0

private lemma continuous_realConv_left {φ : ℝ → ℝ} (hφ_c : Continuous φ)
    (hφ_s : HasCompactSupport φ) (u : Lp ℝ 2 (volume : Measure ℝ)) :
    Continuous (realConv φ u) := by
  obtain ⟨R, _, hR⟩ : ∃ R : ℝ, 0 < R ∧ tsupport φ ⊆ Set.Icc (-R) R := by
    obtain ⟨B, hB⟩ := hφ_s.isCompact.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max B 1, by positivity, fun x hx ↦ ?_⟩
    have hxB := hB hx
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hxB
    exact abs_le.mp (hxB.trans (le_max_left _ _))
  obtain ⟨M, _, hM⟩ := exists_bound_of_continuous_hasCompactSupport hφ_c hφ_s
  refine continuous_iff_continuousAt.mpr fun y₀ ↦ ?_
  let K : Set ℝ := Set.Icc (y₀ - 1 - R) (y₀ + 1 + R)
  have hdom_mem : MemLp (K.indicator (fun _ : ℝ ↦ M)) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm
      (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable]
    have heq_sq : (fun x : ℝ ↦ ‖K.indicator (fun _ : ℝ ↦ M) x‖ ^ 2) =
        K.indicator (fun _ : ℝ ↦ M ^ 2) := by
      ext x; by_cases hx : x ∈ K <;> simp [hx]
    rw [heq_sq]
    exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  refine continuousAt_of_dominated (bound := fun x : ℝ ↦
      K.indicator (fun _ : ℝ ↦ M) x * ‖u x‖)
    (.of_forall fun y ↦ ((hφ_c.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable u)))
    (Filter.eventually_of_mem (Metric.ball_mem_nhds y₀ zero_lt_one) fun y hy ↦
      .of_forall fun x ↦ ?_)
    (hdom_mem.integrable_mul (Lp.memLp u).norm)
    (.of_forall fun x ↦ ((hφ_c.comp (continuous_id.sub continuous_const)).mul
      continuous_const).continuousAt)
  rw [Real.norm_eq_abs, abs_mul]
  rw [Metric.mem_ball, Real.dist_eq] at hy
  by_cases hx : x ∈ K
  · simp only [hx, Set.indicator_of_mem]
    exact mul_le_mul_of_nonneg_right (hM (y - x)) (abs_nonneg _)
  · have hyx : y - x ∉ Set.Icc (-R) R := by
      intro hmem
      apply hx
      obtain ⟨hy1, hy2⟩ := abs_lt.mp hy
      exact ⟨by linarith [hmem.1, hmem.2], by linarith [hmem.1, hmem.2]⟩
    have h0 : φ (y - x) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hyx (hR hm)
    simp [hx, h0]

private def stdBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def stdMollifier (x : ℝ) : ℝ :=
  (∫ z : ℝ, stdBump z)⁻¹ * stdBump x

private lemma stdMollifier_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) stdMollifier :=
  contDiff_const.mul stdBump.contDiff

private lemma stdMollifier_hasCompactSupport : HasCompactSupport stdMollifier :=
  stdBump.hasCompactSupport.comp_left (by simp)

private lemma stdMollifier_integrable : Integrable stdMollifier volume :=
  (stdBump.continuous.integrable_of_hasCompactSupport stdBump.hasCompactSupport).const_mul _

private lemma integral_stdMollifier_eq_one : ∫ x : ℝ, stdMollifier x = 1 := by
  have hb_int : Integrable stdBump volume :=
    stdBump.continuous.integrable_of_hasCompactSupport stdBump.hasCompactSupport
  have hb_pos : 0 < ∫ z : ℝ, stdBump z := by
    have hle : ∫ z in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), stdBump z ≤ ∫ z : ℝ, stdBump z :=
      setIntegral_le_integral hb_int (.of_forall fun _ ↦ stdBump.nonneg)
    have heq_one : ∫ z in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), stdBump z = 1 := by
      have hcongr : Set.EqOn stdBump (fun _ ↦ (1 : ℝ)) (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
        intro z hz
        refine stdBump.one_of_mem_closedBall ?_
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        exact abs_le.mpr hz
      rw [setIntegral_congr_fun measurableSet_Icc hcongr, setIntegral_const, Measure.real,
        Real.volume_Icc, sub_neg_eq_add]
      norm_num
    linarith
  dsimp only [stdMollifier]
  rw [integral_const_mul, inv_mul_cancel₀ hb_pos.ne']

private lemma hasWeakIterDeriv1D_six_of_mollifier_rat {u u6 : Lp ℝ 2 (volume : Measure ℝ)}
    (h : ∀ (q : ℚ) (n : ℕ),
      (∫ x : ℝ, u x *
        iteratedDeriv 6 (fun z : ℝ ↦ (n + 1 : ℝ) * stdMollifier ((n + 1 : ℝ) * ((q : ℝ) - z))) x) =
        ∫ x : ℝ, u6 x * ((n + 1 : ℝ) * stdMollifier ((n + 1 : ℝ) * ((q : ℝ) - x)))) :
    (⇑(fourier1DRealLp u6) : ℝ → ℂ) =ᵐ[volume]
      fun p : ℝ ↦ ((-p ^ 6 : ℝ) : ℂ) * fourier1DRealLp u p := by
  have hρ_hat_zero : fourier1DReal stdMollifier 0 ≠ 0 := by
    rw [fourier1DReal_apply]
    have hint0 : (∫ x : ℝ, Complex.exp (-(x * 0 : ℝ) * Complex.I) • (stdMollifier x : ℂ)) = 1 := by
      simp only [mul_zero, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_smul]
      rw [integral_complex_ofReal, integral_stdMollifier_eq_one, Complex.ofReal_one]
    rw [fourier1D_apply, hint0, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    simp
  obtain ⟨δ, hδ_pos, hδ_ne⟩ :
      ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℝ, |p| ≤ δ → fourier1DReal stdMollifier p ≠ 0 := by
    have hcont : Continuous (fourier1DReal stdMollifier) :=
      continuous_fourier1DReal_of_integrable stdMollifier_integrable
    obtain ⟨δ', hδ', hball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0))
      ‖fourier1DReal stdMollifier 0‖ (norm_pos_iff.mpr hρ_hat_zero)
    refine ⟨δ' / 2, half_pos hδ', fun p hp hzero ↦ ?_⟩
    have hdist : dist p 0 < δ' := by rw [Real.dist_eq, sub_zero]; linarith
    have hlt := hball hdist
    rw [hzero, dist_zero_left] at hlt
    exact lt_irrefl _ hlt
  have h_n : ∀ n : ℕ, (⇑(fourier1DRealLp u6) : ℝ → ℂ) =ᵐ[volume]
      fun p : ℝ ↦ if |p| ≤ (n + 1 : ℝ) * δ then
        ((-p ^ 6 : ℝ) : ℂ) * fourier1DRealLp u p else fourier1DRealLp u6 p := by
    intro n
    let scale : ℝ := (n + 1 : ℝ)
    have hscale_pos : 0 < scale := by positivity
    let ρn : ℝ → ℝ := fun x ↦ scale * stdMollifier (scale * x)
    have hρn_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) ρn :=
      contDiff_const.mul (stdMollifier_smooth.comp (contDiff_const.mul contDiff_id))
    have hρn_supp : HasCompactSupport ρn := by
      have heq : ρn = fun x ↦ scale * (stdMollifier ∘ fun x ↦ scale * x) x := rfl
      rw [heq]
      exact (stdMollifier_hasCompactSupport.comp_homeomorph
        (Homeomorph.mulLeft₀ scale hscale_pos.ne')).comp_left (by simp)
    have hρn_int : Integrable ρn volume :=
      ((integrable_comp_mul_left_iff stdMollifier hscale_pos.ne').mpr
        stdMollifier_integrable).const_mul scale
    let ρn6 : ℝ → ℝ := iteratedDeriv 6 ρn
    have hρn6_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) ρn6 := contDiff_iteratedDeriv_1d 6 hρn_smooth
    have hρn6_supp : HasCompactSupport ρn6 := hasCompactSupport_iteratedDeriv_1d hρn_supp 6
    have hρn6_int : Integrable ρn6 volume :=
      hρn6_smooth.continuous.integrable_of_hasCompactSupport hρn6_supp
    have hconv_rat : ∀ q : ℚ, realConv ρn6 u (q : ℝ) = realConv ρn u6 (q : ℝ) := by
      intro q
      have hd6_shift : iteratedDeriv 6 (fun z : ℝ ↦ ρn ((q : ℝ) - z)) =
          fun z : ℝ ↦ ρn6 ((q : ℝ) - z) := by
        have hgen : ∀ (k : ℕ) (f : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f →
            iteratedDeriv k (fun z : ℝ ↦ f ((q : ℝ) - z)) =
              fun z : ℝ ↦ (-1 : ℝ) ^ k * iteratedDeriv k f ((q : ℝ) - z) := by
          intro k
          induction k with
          | zero => intro f _; ext z; simp [iteratedDeriv_zero]
          | succ k ih =>
              intro f hf
              have hder : deriv (fun z : ℝ ↦ f ((q : ℝ) - z)) =
                  fun z : ℝ ↦ -deriv f ((q : ℝ) - z) := by
                ext z
                have hd1 := ((hf.differentiable (by simp)) ((q : ℝ) - z)).hasDerivAt
                have hd2 : HasDerivAt (fun w : ℝ ↦ (q : ℝ) - w) (-1) z := by
                  simpa using (hasDerivAt_id z).const_sub (q : ℝ)
                have hcomp : HasDerivAt (fun w : ℝ ↦ f ((q : ℝ) - w))
                    (deriv f ((q : ℝ) - z) * (-1)) z := hd1.comp z hd2
                rw [hcomp.deriv]
                ring
              ext z
              rw [iteratedDeriv_succ', hder, iteratedDeriv_succ']
              have hneg : iteratedDeriv k (fun w : ℝ ↦ -deriv f ((q : ℝ) - w)) z =
                  -iteratedDeriv k (fun w : ℝ ↦ deriv f ((q : ℝ) - w)) z := by
                have heq' : (fun w : ℝ ↦ -deriv f ((q : ℝ) - w)) =
                    (-1 : ℝ) • fun w : ℝ ↦ deriv f ((q : ℝ) - w) := by ext w; simp
                rw [heq', iteratedDeriv_const_smul_field]
                ring
              rw [hneg, congrFun (ih (deriv f) (contDiff_infty_iff_deriv.mp hf).2) z]
              ring
        rw [hgen 6 ρn hρn_smooth]
        ext z
        norm_num [ρn6]
      have hq := h q n
      change (∫ x : ℝ, u x * iteratedDeriv 6 (fun z : ℝ ↦ ρn ((q : ℝ) - z)) x) =
        ∫ x : ℝ, u6 x * ρn ((q : ℝ) - x) at hq
      rw [hd6_shift] at hq
      simp_rw [mul_comm (u _), mul_comm (u6 _)] at hq
      simpa only [realConv_def] using hq
    have hconv_all : ∀ y : ℝ, realConv ρn6 u y = realConv ρn u6 y := fun y ↦
      DenseRange.induction_on Rat.denseRange_cast y
        (isClosed_eq (continuous_realConv_left hρn6_smooth.continuous hρn6_supp u)
          (continuous_realConv_left hρn_smooth.continuous hρn_supp u6)) hconv_rat
    have hconv_lp_eq : realConvLp hρn6_int u = realConvLp hρn_int u6 := by
      apply Lp.ext
      filter_upwards [coeFn_realConvLp hρn6_int u, coeFn_realConvLp hρn_int u6] with y h1 h2
      rw [h1, h2, hconv_all y]
    have hfour_ae := Lp.ext_iff.mp (congrArg fourier1DRealLp hconv_lp_eq)
    have hρn6_hat : ∀ p : ℝ, fourier1DReal ρn6 p = ((-p ^ 6 : ℝ) : ℂ) * fourier1DReal ρn p := by
      intro p
      rw [fourier1DReal_of_hasWeakIterDeriv1D hρn_int hρn6_int
        (ContDiff.hasWeakIterDeriv1D (hρn_smooth.of_le (by simp))) p]
      have hpow : (Complex.I * (p : ℂ)) ^ 6 = ((-p ^ 6 : ℝ) : ℂ) := by
        calc (Complex.I * (p : ℂ)) ^ 6 = (Complex.I ^ 2) ^ 3 * (p : ℂ) ^ 6 := by ring
          _ = (-1 : ℂ) ^ 3 * (p : ℂ) ^ 6 := by rw [Complex.I_sq]
          _ = ((-p ^ 6 : ℝ) : ℂ) := by push_cast; ring
      rw [hpow]
    filter_upwards [hfour_ae, coeFn_fourier1DRealLp_realConv_ae hρn6_int u,
      coeFn_fourier1DRealLp_realConv_ae hρn_int u6] with p hp h1 h2
    split_ifs with hp_le
    · rw [h1, h2, hρn6_hat p] at hp
      have hρn_hat_p : fourier1DReal ρn p = fourier1DReal stdMollifier (p / scale) := by
        rw [fourier1DReal_apply, fourier1DReal_apply, fourier1D_apply, fourier1D_apply]
        congr 1
        let g_sub : ℝ → ℂ := fun y : ℝ ↦
          Complex.exp (-↑(y * (p / scale)) * Complex.I) • (stdMollifier y : ℂ)
        have hsub : (scale : ℂ) * ∫ x : ℝ, g_sub (scale * x) = ∫ y : ℝ, g_sub y := by
          rw [Measure.integral_comp_mul_left g_sub scale,
            abs_of_pos (inv_pos.mpr hscale_pos), Complex.real_smul,
            Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀
              (by exact_mod_cast hscale_pos.ne' : (scale : ℂ) ≠ 0), one_mul]
        rw [← hsub, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only [ρn, g_sub]
        rw [smul_eq_mul, smul_eq_mul]
        push_cast
        have hexp_eq : -((x : ℂ) * (p : ℂ)) * Complex.I =
            -((scale : ℂ) * (x : ℂ) * ((p : ℂ) / (scale : ℂ))) * Complex.I := by
          have hne : (scale : ℂ) ≠ 0 := by exact_mod_cast hscale_pos.ne'
          field_simp [hne]
        rw [hexp_eq]
        ring
      have hne_hat : fourier1DReal ρn p ≠ 0 := by
        rw [hρn_hat_p]
        refine hδ_ne (p / scale) ?_
        rw [abs_div, abs_of_pos hscale_pos, div_le_iff₀ hscale_pos]
        linarith
      have hne_pre : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * fourier1DReal ρn p ≠ 0 := by
        refine mul_ne_zero ?_ hne_hat
        exact_mod_cast Real.sqrt_ne_zero'.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)
      have hmul : (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * fourier1DReal ρn p) *
            (fourier1DRealLp u6 p) =
          (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * fourier1DReal ρn p) *
            (((-p ^ 6 : ℝ) : ℂ) * fourier1DRealLp u p) := by
        calc (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * fourier1DReal ρn p) * (fourier1DRealLp u6 p)
            = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * fourier1DReal ρn p * fourier1DRealLp u6 p := by
                ring
          _ = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
                (((-p ^ 6 : ℝ) : ℂ) * fourier1DReal ρn p) * fourier1DRealLp u p := hp.symm
          _ = (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * fourier1DReal ρn p) *
                (((-p ^ 6 : ℝ) : ℂ) * fourier1DRealLp u p) := by ring
      exact mul_left_cancel₀ hne_pre hmul
    · rfl
  filter_upwards [ae_all_iff.mpr h_n] with p hp
  obtain ⟨n, hn⟩ := exists_nat_ge (|p| / δ)
  have hle : |p| ≤ (n + 1 : ℝ) * δ := by
    have h2 : |p| ≤ (n : ℝ) * δ := (div_le_iff₀ hδ_pos).mp hn
    nlinarith
  have hpn := hp n
  simp only [hle, ↓reduceIte] at hpn
  exact hpn

private lemma eq_zero_of_integral_mollifier_rat_eq_zero {u : Lp ℝ 2 (volume : Measure ℝ)}
    (h : ∀ (q : ℚ) (n : ℕ),
      (∫ x : ℝ, u x * ((n + 1 : ℝ) * stdMollifier ((n + 1 : ℝ) * ((q : ℝ) - x)))) = 0) :
    u = 0 := by
  have h6 := hasWeakIterDeriv1D_six_of_mollifier_rat (u := 0) (u6 := u) fun q n ↦ by
    have h0 : (∫ x : ℝ, (0 : Lp ℝ 2 (volume : Measure ℝ)) x *
        iteratedDeriv 6 (fun z : ℝ ↦ (n + 1 : ℝ) *
          stdMollifier ((n + 1 : ℝ) * ((q : ℝ) - z))) x) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx
      simp only [hx, Pi.zero_apply, zero_mul]
    rw [h0, h q n]
  have h0_ae : (⇑(fourier1DRealLp (0 : Lp ℝ 2 (volume : Measure ℝ))) : ℝ → ℂ) =ᵐ[volume] 0 := by
    have hmap0 : fourier1DRealLp (0 : Lp ℝ 2 (volume : Measure ℝ)) = 0 := map_zero _
    rw [hmap0]
    exact Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)
  have hfour : fourier1DRealLp u = 0 := by
    apply Lp.ext
    filter_upwards [h6, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ), h0_ae] with p hp hp0 h0p
    simp only [Pi.zero_apply] at hp hp0 h0p ⊢
    rw [hp, h0p, mul_zero, ← hp0]
  exact fourier1DRealLp_injective (hfour.trans (map_zero _).symm)

/-- Almost every spatial slice of `liftSliceLp T F hF` agrees with `F t`. -/
theorem stripSliceLp_liftSliceLp_ae {T : ℝ}
    (F : ℝ → Lp ℝ 2 (volume : Measure ℝ))
    (hF : MemLp F 2 ((volume : Measure ℝ).restrict (Set.Ioc 0 T))) :
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioc 0 T)),
      stripSliceLp T (liftSliceLp T F hF) t = F t := by
  by_cases hT : 0 ≤ T
  · let u_lift : Lp ℝ 2 (μStrip T) := liftSliceLp T F hF
    let μ_t : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 T)
    have hfin : IsFiniteMeasure μ_t := ⟨by simp [μ_t]⟩
    have h_qn : ∀ qn : ℚ × ℕ, ∀ᵐ t ∂μ_t,
        (∫ x : ℝ, (stripSliceLp T u_lift t - F t) x *
          ((qn.2 + 1 : ℝ) * stdMollifier ((qn.2 + 1 : ℝ) * ((qn.1 : ℝ) - x)))) = 0 := by
      intro ⟨q, n⟩
      let ψ : ℝ → ℝ := fun z ↦ (n + 1 : ℝ) * stdMollifier ((n + 1 : ℝ) * ((q : ℝ) - z))
      have hψ_s : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ :=
        contDiff_const.mul
          (stdMollifier_smooth.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))
      have hψ_c : HasCompactSupport ψ := by
        have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        have heq : ψ = ((fun y : ℝ ↦ (n + 1 : ℝ) * y) ∘
            (stdMollifier ∘ (((Homeomorph.neg ℝ).trans (Homeomorph.addRight (q : ℝ))).trans
              (Homeomorph.mulLeft₀ _ hpos.ne')))) := by
          ext z; simp [ψ, sub_eq_neg_add]
        rw [heq]
        exact (stdMollifier_hasCompactSupport.comp_homeomorph _).comp_left
          (g := fun y : ℝ ↦ (n + 1 : ℝ) * y) (mul_zero _)
      have hψ_m2 : MemLp ψ 2 volume := by
        rw [memLp_two_iff_integrable_sq_norm hψ_s.continuous.aestronglyMeasurable]
        have hsupp_sq : HasCompactSupport (fun x : ℝ ↦ ‖ψ x‖ ^ 2) :=
          hψ_c.comp_left (g := fun r : ℝ ↦ ‖r‖ ^ 2) (by simp)
        exact (hψ_s.continuous.norm.pow 2).integrable_of_hasCompactSupport hsupp_sq
      let ψLp : Lp ℝ 2 (volume : Measure ℝ) := hψ_m2.toLp ψ
      have hpair : ∀ g : Lp ℝ 2 (volume : Measure ℝ), (∫ x : ℝ, g x * ψ x) = ⟪ψLp, g⟫_ℝ := by
        intro g
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hψ_m2.coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
      let g_diff : ℝ → ℝ := fun t ↦ ∫ x : ℝ, (stripSliceLp T u_lift t - F t) x * ψ x
      have hg_eq : g_diff = fun t ↦ ⟪ψLp, stripSliceLp T u_lift t⟫_ℝ - ⟪ψLp, F t⟫_ℝ := by
        ext t
        dsimp only [g_diff]
        rw [hpair, inner_sub_right]
      have hg_int : IntegrableOn g_diff (Set.Ioc 0 T) volume := by
        have h1 : Integrable (fun t : ℝ ↦ ⟪ψLp, stripSliceLp T u_lift t⟫_ℝ) μ_t := by
          have hsm : AEStronglyMeasurable (fun t : ℝ ↦ ⟪ψLp, stripSliceLp T u_lift t⟫_ℝ) μ_t := by
            have heq1 : (fun t : ℝ ↦ ⟪ψLp, stripSliceLp T u_lift t⟫_ℝ) =ᵐ[μ_t]
                fun t : ℝ ↦ ∫ x : ℝ, u_lift (x, t) * ψ x := by
              filter_upwards [ae_coeFn_stripSliceLp T u_lift] with t ht
              rw [← hpair]
              refine integral_congr_ae ?_
              filter_upwards [ht] with x hx
              rw [hx, stripSlice_def]
            exact (((Lp.stronglyMeasurable u_lift).mul
              (hψ_s.continuous.stronglyMeasurable.comp_measurable
                measurable_fst)).integral_prod_left').aestronglyMeasurable.congr heq1.symm
          have hdom : Integrable (fun t : ℝ ↦ ‖ψLp‖ * ‖stripSliceLp T u_lift t‖) μ_t :=
            (intervalIntegrable_norm_stripSliceLp hT u_lift).1.const_mul _
          exact hdom.mono' hsm (.of_forall fun t ↦ norm_inner_le_norm _ _)
        have h2 : Integrable (fun t : ℝ ↦ ⟪ψLp, F t⟫_ℝ) μ_t :=
          (innerSL ℝ ψLp).integrable_comp (hF.integrable one_le_two)
        change Integrable g_diff μ_t
        rw [hg_eq]
        exact h1.sub h2
      refine ae_eq_zero_Ioc_of_integral_mul_eq_zero hT hg_int fun η hη hη_supp _ ↦ ?_
      let φ : ℝ × ℝ → ℝ := fun p ↦ ψ p.1 * η p.2
      have hφ_c : Continuous φ :=
        (hψ_s.continuous.comp continuous_fst).mul (hη.continuous.comp continuous_snd)
      have hφ_supp : HasCompactSupport φ := by
        refine HasCompactSupport.of_support_subset_isCompact
          (hψ_c.isCompact.prod hη_supp.isCompact) fun ⟨x, t⟩ hx ↦ ?_
        rw [Function.mem_support] at hx
        exact ⟨subset_tsupport ψ (Function.mem_support.mpr (left_ne_zero_of_mul hx)),
          subset_tsupport η (Function.mem_support.mpr (right_ne_zero_of_mul hx))⟩
      have hL := integral_liftSliceLp_mul hT F hF hφ_c hφ_supp
      have hR : ∫ p : ℝ × ℝ, u_lift p * φ p ∂(μStrip T) =
          ∫ t in (0 : ℝ)..T, η t * ∫ x : ℝ, (stripSliceLp T u_lift t) x * ψ x := by
        have hint_p : Integrable (fun p : ℝ × ℝ ↦ u_lift p * φ p) (μStrip T) := by
          have hmem2 : MemLp φ 2 (μStrip T) := by
            rw [memLp_two_iff_integrable_sq_norm hφ_c.aestronglyMeasurable]
            have hsupp_sq : HasCompactSupport (fun p : ℝ × ℝ ↦ ‖φ p‖ ^ 2) :=
              hφ_supp.comp_left (g := fun r : ℝ ↦ ‖r‖ ^ 2) (by simp)
            exact (hφ_c.norm.pow 2).integrable_of_hasCompactSupport hsupp_sq
          exact (Lp.memLp u_lift).integrable_mul hmem2
        have hprod_eq : (∫ p : ℝ × ℝ, u_lift p * φ p ∂(μStrip T)) =
            ∫ t : ℝ, ∫ x : ℝ, u_lift (x, t) * φ (x, t) ∂volume ∂μ_t :=
          integral_prod_symm (fun p : ℝ × ℝ ↦ u_lift p * φ p) hint_p
        rw [hprod_eq, intervalIntegral.integral_of_le hT]
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        rw [← ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [ae_coeFn_stripSliceLp T u_lift] with t ht
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [ht] with x hx
        dsimp only [φ]
        rw [hx, stripSlice_def]
        ring
      have hF_side : (∫ t in (0 : ℝ)..T, ∫ x : ℝ, (F t) x * φ (x, t)) =
          ∫ t in (0 : ℝ)..T, η t * ∫ x : ℝ, (F t) x * ψ x := by
        refine intervalIntegral.integral_congr_ae (.of_forall fun t _ ↦ ?_)
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only [φ]
        ring
      rw [hR, hF_side] at hL
      rw [intervalIntegral.integral_of_le hT]
      have h1 : Integrable (fun t : ℝ ↦ η t * ⟪ψLp, stripSliceLp T u_lift t⟫_ℝ) μ_t := by
        obtain ⟨M_η, _, hM_η⟩ := exists_bound_of_continuous_hasCompactSupport hη.continuous hη_supp
        have hdom : Integrable (fun t : ℝ ↦ M_η * (‖ψLp‖ * ‖stripSliceLp T u_lift t‖)) μ_t :=
          ((intervalIntegrable_norm_stripSliceLp hT u_lift).1.const_mul _).const_mul _
        have hsm :
            AEStronglyMeasurable (fun t : ℝ ↦ η t * ⟪ψLp, stripSliceLp T u_lift t⟫_ℝ) μ_t := by
          have heq1 : (fun t : ℝ ↦ ⟪ψLp, stripSliceLp T u_lift t⟫_ℝ) =ᵐ[μ_t]
              fun t : ℝ ↦ ∫ x : ℝ, u_lift (x, t) * ψ x := by
            filter_upwards [ae_coeFn_stripSliceLp T u_lift] with t ht
            rw [← hpair]
            refine integral_congr_ae ?_
            filter_upwards [ht] with x hx
            rw [hx, stripSlice_def]
          exact hη.continuous.aestronglyMeasurable.mul
            ((((Lp.stronglyMeasurable u_lift).mul
              (hψ_s.continuous.stronglyMeasurable.comp_measurable
                measurable_fst)).integral_prod_left').aestronglyMeasurable.congr heq1.symm)
        refine hdom.mono' hsm (.of_forall fun t ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hM_η t) ((Real.norm_eq_abs _).symm.trans_le (norm_inner_le_norm _ _))
          (abs_nonneg _) ((abs_nonneg _).trans (hM_η t))
      have h2 : Integrable (fun t : ℝ ↦ η t * ⟪ψLp, F t⟫_ℝ) μ_t := by
        obtain ⟨M_η, _, hM_η⟩ := exists_bound_of_continuous_hasCompactSupport hη.continuous hη_supp
        have hdom : Integrable (fun t : ℝ ↦ M_η * (‖ψLp‖ * ‖F t‖)) μ_t :=
          ((hF.norm.integrable one_le_two).const_mul _).const_mul _
        refine hdom.mono' (hη.continuous.aestronglyMeasurable.mul
          ((innerSL ℝ ψLp).integrable_comp (hF.integrable one_le_two)).aestronglyMeasurable)
          (.of_forall fun t ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hM_η t) ((Real.norm_eq_abs _).symm.trans_le (norm_inner_le_norm _ _))
          (abs_nonneg _) ((abs_nonneg _).trans (hM_η t))
      have heq_sub : (∫ t in Set.Ioc 0 T, η t * g_diff t) =
          (∫ t in (0 : ℝ)..T, η t * ∫ x : ℝ, (stripSliceLp T u_lift t) x * ψ x) -
          ∫ t in (0 : ℝ)..T, η t * ∫ x : ℝ, (F t) x * ψ x := by
        have h1' : Integrable (fun t : ℝ ↦ η t * ∫ x : ℝ, (stripSliceLp T u_lift t) x * ψ x) μ_t :=
          h1.congr (.of_forall fun t ↦ by dsimp only; rw [hpair])
        have h2' : Integrable (fun t : ℝ ↦ η t * ∫ x : ℝ, (F t) x * ψ x) μ_t :=
          h2.congr (.of_forall fun t ↦ by dsimp only; rw [hpair])
        rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
          ← integral_sub h1' h2']
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        rw [hg_eq]
        dsimp only
        rw [← hpair, ← hpair]
        ring
      rw [heq_sub, hL, sub_self]
    filter_upwards [ae_all_iff.mpr h_qn] with t ht
    exact sub_eq_zero.mp (eq_zero_of_integral_mollifier_rat_eq_zero fun q n ↦ ht (q, n))
  · push Not at hT
    have hemp : Set.Ioc 0 T = ∅ := Set.Ioc_eq_empty (by linarith)
    simp [hemp]

/-- Two elements of `L²(ℝ × (0, T])` whose spatial slices agree for a.e. `t ∈ (0, T]` are equal. -/
theorem eq_of_stripSliceLp_ae_eq {T : ℝ} (hT : 0 ≤ T) (f g : Lp ℝ 2 (μStrip T))
    (h : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioc 0 T)),
      stripSliceLp T f t = stripSliceLp T g t) : f = g := by
  have hsub_prod : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioc 0 T)),
      (fun x : ℝ ↦ (f - g) (x, t)) =ᵐ[volume] fun x : ℝ ↦ f (x, t) - g (x, t) :=
    Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_sub f g))
  have hsub_norm : ‖f - g‖ ^ 2 = 0 := by
    rw [norm_sq_lp_strip_eq_intervalIntegral hT (f - g), intervalIntegral.integral_of_le hT]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    rw [← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_coeFn_stripSliceLp T f, ae_coeFn_stripSliceLp T g,
      hsub_prod, h] with t htf htg hsub_t hslice
    have hpt : (fun x : ℝ ↦ |(f - g) (x, t)| ^ 2) =ᵐ[volume] 0 := by
      have hslice_ae := Lp.ext_iff.mp hslice
      filter_upwards [htf, htg, hsub_t, hslice_ae] with x hx1 hx2 hx3 hx4
      simp only [Pi.zero_apply]
      rw [hx3]
      have hfg : f (x, t) = g (x, t) := by
        calc f (x, t) = (stripSliceLp T f t) x := hx1.symm
          _ = (stripSliceLp T g t) x := hx4
          _ = g (x, t) := hx2
      simp [hfg]
    rw [integral_congr_ae hpt]
    simp
  have hzero : f - g = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsub_norm)
  exact sub_eq_zero.mp hzero

private lemma weak_slice_eq_ae_of_w162 {T : ℝ} (hT : 0 ≤ T) (w : W162 T)
    {ψ : ℝ → ℝ} (hψ_s : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hψ_c : HasCompactSupport ψ) :
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioc 0 T)),
      (∫ x : ℝ, (stripSliceLp T (W162.val w) t) x * iteratedDeriv 6 ψ x) =
        ∫ x : ℝ, (stripSliceLp T (W162.dx6 w) t) x * ψ x := by
  let g_diff : ℝ → ℝ := fun t ↦
    (∫ x : ℝ, (stripSliceLp T (W162.val w) t) x * iteratedDeriv 6 ψ x) -
      ∫ x : ℝ, (stripSliceLp T (W162.dx6 w) t) x * ψ x
  have hd6_s := contDiff_iteratedDeriv_1d 6 hψ_s
  have hd6_c := hasCompactSupport_iteratedDeriv_1d hψ_c 6
  have hψ_m2 : MemLp ψ 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hψ_s.continuous.aestronglyMeasurable]
    have hsupp_sq : HasCompactSupport (fun x : ℝ ↦ ‖ψ x‖ ^ 2) :=
      hψ_c.comp_left (g := fun r : ℝ ↦ ‖r‖ ^ 2) (by simp)
    exact (hψ_s.continuous.norm.pow 2).integrable_of_hasCompactSupport hsupp_sq
  have hd6_m2 : MemLp (iteratedDeriv 6 ψ) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hd6_s.continuous.aestronglyMeasurable]
    have hsupp_sq : HasCompactSupport (fun x : ℝ ↦ ‖iteratedDeriv 6 ψ x‖ ^ 2) :=
      hd6_c.comp_left (g := fun r : ℝ ↦ ‖r‖ ^ 2) (by simp)
    exact (hd6_s.continuous.norm.pow 2).integrable_of_hasCompactSupport hsupp_sq
  let μ_t : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 T)
  have hfin : IsFiniteMeasure μ_t := ⟨by simp [μ_t]⟩
  have hdom_g : Integrable (fun t : ℝ ↦
      ‖stripSliceLp T (W162.val w) t‖ * ‖hd6_m2.toLp (iteratedDeriv 6 ψ)‖ +
        ‖stripSliceLp T (W162.dx6 w) t‖ * ‖hψ_m2.toLp ψ‖) μ_t := by
    have h1 : Integrable (fun t : ℝ ↦ ‖stripSliceLp T (W162.val w) t‖) μ_t :=
      (intervalIntegrable_norm_stripSliceLp hT (W162.val w)).1
    have h2 : Integrable (fun t : ℝ ↦ ‖stripSliceLp T (W162.dx6 w) t‖) μ_t :=
      (intervalIntegrable_norm_stripSliceLp hT (W162.dx6 w)).1
    exact (h1.mul_const _).add (h2.mul_const _)
  have hg_int : IntegrableOn g_diff (Set.Ioc 0 T) volume := by
    have hmeas_g : AEStronglyMeasurable g_diff μ_t := by
      have hm1 : AEStronglyMeasurable
          (fun t : ℝ ↦ ∫ x : ℝ, (stripSliceLp T (W162.val w) t) x * iteratedDeriv 6 ψ x) μ_t := by
        have heq1 :
            (fun t : ℝ ↦ ∫ x : ℝ, (stripSliceLp T (W162.val w) t) x * iteratedDeriv 6 ψ x) =ᵐ[μ_t]
            fun t : ℝ ↦ ∫ x : ℝ, (W162.val w) (x, t) * iteratedDeriv 6 ψ x := by
          filter_upwards [ae_coeFn_stripSliceLp T (W162.val w)] with t ht
          refine integral_congr_ae ?_
          filter_upwards [ht] with x hx
          rw [hx, stripSlice_def]
        refine (((Lp.stronglyMeasurable (W162.val w)).mul
          (hd6_s.continuous.stronglyMeasurable.comp_measurable
            measurable_fst)).integral_prod_left').aestronglyMeasurable.congr heq1.symm
      have hm2 : AEStronglyMeasurable
          (fun t : ℝ ↦ ∫ x : ℝ, (stripSliceLp T (W162.dx6 w) t) x * ψ x) μ_t := by
        have heq2 : (fun t : ℝ ↦ ∫ x : ℝ, (stripSliceLp T (W162.dx6 w) t) x * ψ x) =ᵐ[μ_t]
            fun t : ℝ ↦ ∫ x : ℝ, (W162.dx6 w) (x, t) * ψ x := by
          filter_upwards [ae_coeFn_stripSliceLp T (W162.dx6 w)] with t ht
          refine integral_congr_ae ?_
          filter_upwards [ht] with x hx
          rw [hx, stripSlice_def]
        refine (((Lp.stronglyMeasurable (W162.dx6 w)).mul
          (hψ_s.continuous.stronglyMeasurable.comp_measurable
            measurable_fst)).integral_prod_left').aestronglyMeasurable.congr heq2.symm
      exact hm1.sub hm2
    refine hdom_g.mono' hmeas_g (.of_forall fun t ↦ ?_)
    dsimp only [g_diff]
    have hcs1 : |∫ x : ℝ, (stripSliceLp T (W162.val w) t) x * iteratedDeriv 6 ψ x| ≤
        ‖stripSliceLp T (W162.val w) t‖ * ‖hd6_m2.toLp (iteratedDeriv 6 ψ)‖ := by
      have heq_in : (∫ x : ℝ, (stripSliceLp T (W162.val w) t) x * iteratedDeriv 6 ψ x) =
          ⟪stripSliceLp T (W162.val w) t, hd6_m2.toLp (iteratedDeriv 6 ψ)⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hd6_m2.coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [heq_in, ← Real.norm_eq_abs]
      exact norm_inner_le_norm _ _
    have hcs2 : |∫ x : ℝ, (stripSliceLp T (W162.dx6 w) t) x * ψ x| ≤
        ‖stripSliceLp T (W162.dx6 w) t‖ * ‖hψ_m2.toLp ψ‖ := by
      have heq_in : (∫ x : ℝ, (stripSliceLp T (W162.dx6 w) t) x * ψ x) =
          ⟪stripSliceLp T (W162.dx6 w) t, hψ_m2.toLp ψ⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hψ_m2.coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [heq_in, ← Real.norm_eq_abs]
      exact norm_inner_le_norm _ _
    exact calc ‖(∫ x : ℝ, (stripSliceLp T (W162.val w) t) x * iteratedDeriv 6 ψ x) -
            ∫ x : ℝ, (stripSliceLp T (W162.dx6 w) t) x * ψ x‖
        ≤ ‖∫ x : ℝ, (stripSliceLp T (W162.val w) t) x * iteratedDeriv 6 ψ x‖ +
            ‖∫ x : ℝ, (stripSliceLp T (W162.dx6 w) t) x * ψ x‖ := norm_sub_le _ _
      _ ≤ ‖stripSliceLp T (W162.val w) t‖ * ‖hd6_m2.toLp (iteratedDeriv 6 ψ)‖ +
            ‖stripSliceLp T (W162.dx6 w) t‖ * ‖hψ_m2.toLp ψ‖ := add_le_add hcs1 hcs2
  have hae0 : g_diff =ᵐ[μ_t] 0 := by
    refine ae_eq_zero_Ioc_of_integral_mul_eq_zero hT hg_int fun η hη hη_supp hη_tsupp ↦ ?_
    let φ : ℝ × ℝ → ℝ := fun p ↦ ψ p.1 * η p.2
    have hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ :=
      (hψ_s.comp contDiff_fst).mul (hη.comp contDiff_snd)
    have hφ_supp : HasCompactSupport φ := by
      refine HasCompactSupport.of_support_subset_isCompact
        (hψ_c.isCompact.prod hη_supp.isCompact) fun ⟨x, t⟩ hx ↦ ?_
      rw [Function.mem_support] at hx
      exact ⟨subset_tsupport ψ (Function.mem_support.mpr (left_ne_zero_of_mul hx)),
        subset_tsupport η (Function.mem_support.mpr (right_ne_zero_of_mul hx))⟩
    have hφ_tsupp : tsupport φ ⊆ Set.univ ×ˢ Set.Ioo 0 T := by
      refine (hψ_c.isCompact.prod hη_supp.isCompact).isClosed.closure_subset_iff.mpr
        (fun ⟨x, t⟩ hx ↦ ?_) |>.trans (fun ⟨x, t⟩ hxt ↦ ⟨trivial, hη_tsupp hxt.2⟩)
      rw [Function.mem_support] at hx
      exact ⟨subset_tsupport ψ (Function.mem_support.mpr (left_ne_zero_of_mul hx)),
        subset_tsupport η (Function.mem_support.mpr (right_ne_zero_of_mul hx))⟩
    have hw6 := (W162.weakDeriv w φ hφ hφ_supp hφ_tsupp).1
    have hd6_φ : ∀ p : ℝ × ℝ, iteratedDeriv 6 (fun x : ℝ ↦ φ (x, p.2)) p.1 =
        iteratedDeriv 6 ψ p.1 * η p.2 := by
      intro ⟨x, t⟩
      have heq_f : (fun y : ℝ ↦ φ (y, t)) = η t • ψ := by
        ext y; dsimp only [φ, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq_f, iteratedDeriv_const_smul_field]
      ring
    have hL_fub : ∫ p : ℝ × ℝ, (W162.val w) p *
          iteratedDeriv 6 (fun x : ℝ ↦ φ (x, p.2)) p.1 ∂(μStrip T) =
        ∫ t in (0 : ℝ)..T, η t *
          ∫ x : ℝ, (stripSliceLp T (W162.val w) t) x * iteratedDeriv 6 ψ x := by
      have hint_p : Integrable (fun p : ℝ × ℝ ↦ (W162.val w) p *
          iteratedDeriv 6 (fun x : ℝ ↦ φ (x, p.2)) p.1) (μStrip T) := by
        let g6 : ℝ × ℝ → ℝ := fun p ↦ iteratedDeriv 6 ψ p.1 * η p.2
        have hg6_c : Continuous g6 :=
          (hd6_s.continuous.comp continuous_fst).mul (hη.continuous.comp continuous_snd)
        have hmem2 : MemLp g6 2 (μStrip T) := by
          rw [memLp_two_iff_integrable_sq_norm hg6_c.aestronglyMeasurable]
          have hcomp_s : HasCompactSupport g6 := by
            refine HasCompactSupport.of_support_subset_isCompact
              (hd6_c.isCompact.prod hη_supp.isCompact) fun ⟨x, t⟩ hx ↦ ?_
            rw [Function.mem_support] at hx
            exact ⟨subset_tsupport _ (Function.mem_support.mpr (left_ne_zero_of_mul hx)),
              subset_tsupport _ (Function.mem_support.mpr (right_ne_zero_of_mul hx))⟩
          have hsupp_sq : HasCompactSupport (fun p : ℝ × ℝ ↦ ‖g6 p‖ ^ 2) :=
            hcomp_s.comp_left (g := fun r : ℝ ↦ ‖r‖ ^ 2) (by simp)
          exact (hg6_c.norm.pow 2).integrable_of_hasCompactSupport hsupp_sq
        refine ((Lp.memLp (W162.val w)).integrable_mul hmem2).congr (.of_forall fun p ↦ ?_)
        simp only [Pi.mul_apply, g6, hd6_φ p]
      have hprod_eq : (∫ p : ℝ × ℝ, (W162.val w) p *
            iteratedDeriv 6 (fun x : ℝ ↦ φ (x, p.2)) p.1 ∂(μStrip T)) =
          ∫ t : ℝ, ∫ x : ℝ, (W162.val w) (x, t) *
            iteratedDeriv 6 (fun x : ℝ ↦ φ (x, t)) x ∂volume ∂μ_t :=
        integral_prod_symm (fun p : ℝ × ℝ ↦ (W162.val w) p *
          iteratedDeriv 6 (fun x : ℝ ↦ φ (x, p.2)) p.1) hint_p
      rw [hprod_eq, intervalIntegral.integral_of_le hT]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      rw [← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_coeFn_stripSliceLp T (W162.val w)] with t ht
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ht] with x hx
      rw [hd6_φ (x, t), hx, stripSlice_def]
      ac_rfl
    have hR_fub : ∫ p : ℝ × ℝ, (W162.dx6 w) p * φ p ∂(μStrip T) =
        ∫ t in (0 : ℝ)..T, η t *
          ∫ x : ℝ, (stripSliceLp T (W162.dx6 w) t) x * ψ x := by
      have hint_p : Integrable (fun p : ℝ × ℝ ↦ (W162.dx6 w) p * φ p) (μStrip T) := by
        have hmem2 : MemLp φ 2 (μStrip T) := by
          rw [memLp_two_iff_integrable_sq_norm hφ.continuous.aestronglyMeasurable]
          have hsupp_sq : HasCompactSupport (fun p : ℝ × ℝ ↦ ‖φ p‖ ^ 2) :=
            hφ_supp.comp_left (g := fun r : ℝ ↦ ‖r‖ ^ 2) (by simp)
          exact (hφ.continuous.norm.pow 2).integrable_of_hasCompactSupport hsupp_sq
        exact (Lp.memLp (W162.dx6 w)).integrable_mul hmem2
      have hprod_eq : (∫ p : ℝ × ℝ, (W162.dx6 w) p * φ p ∂(μStrip T)) =
          ∫ t : ℝ, ∫ x : ℝ, (W162.dx6 w) (x, t) * φ (x, t) ∂volume ∂μ_t :=
        integral_prod_symm (fun p : ℝ × ℝ ↦ (W162.dx6 w) p * φ p) hint_p
      rw [hprod_eq, intervalIntegral.integral_of_le hT]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      rw [← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_coeFn_stripSliceLp T (W162.dx6 w)] with t ht
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ht] with x hx
      dsimp only [φ]
      rw [hx, stripSlice_def]
      ac_rfl
    rw [hL_fub, hR_fub] at hw6
    obtain ⟨M_η, _, hM_η⟩ := exists_bound_of_continuous_hasCompactSupport hη.continuous hη_supp
    have hint_mul : Integrable (fun t : ℝ ↦ η t * g_diff t) μ_t :=
      (hg_int.norm.const_mul M_η).mono'
        (hη.continuous.aestronglyMeasurable.mul hg_int.aestronglyMeasurable)
        (.of_forall fun t ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hM_η t) (abs_nonneg _))
    rw [intervalIntegral.integral_of_le hT]
    have heq_sub : (∫ t in Set.Ioc 0 T, η t * g_diff t) =
        (∫ t in (0 : ℝ)..T, η t *
          ∫ x : ℝ, (stripSliceLp T (W162.val w) t) x * iteratedDeriv 6 ψ x) -
        ∫ t in (0 : ℝ)..T, η t *
          ∫ x : ℝ, (stripSliceLp T (W162.dx6 w) t) x * ψ x := by
      rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
      have h1 : Integrable (fun t : ℝ ↦ η t *
          ∫ x : ℝ, (stripSliceLp T (W162.val w) t) x * iteratedDeriv 6 ψ x) μ_t := by
        refine ((hdom_g.const_mul M_η)).mono' ?_ (.of_forall fun t ↦ ?_)
        · have hm1 : AEStronglyMeasurable
              (fun t : ℝ ↦
                ∫ x : ℝ, (stripSliceLp T (W162.val w) t) x * iteratedDeriv 6 ψ x) μ_t := by
            have heq1 :
                (fun t : ℝ ↦
                  ∫ x : ℝ, (stripSliceLp T (W162.val w) t) x * iteratedDeriv 6 ψ x) =ᵐ[μ_t]
                fun t : ℝ ↦ ∫ x : ℝ, (W162.val w) (x, t) * iteratedDeriv 6 ψ x := by
              filter_upwards [ae_coeFn_stripSliceLp T (W162.val w)] with t ht
              refine integral_congr_ae ?_
              filter_upwards [ht] with x hx
              rw [hx, stripSlice_def]
            refine (((Lp.stronglyMeasurable (W162.val w)).mul
              (hd6_s.continuous.stronglyMeasurable.comp_measurable
                measurable_fst)).integral_prod_left').aestronglyMeasurable.congr heq1.symm
          exact hη.continuous.aestronglyMeasurable.mul hm1
        · rw [Real.norm_eq_abs, abs_mul]
          have hcs1 : |∫ x : ℝ, (stripSliceLp T (W162.val w) t) x * iteratedDeriv 6 ψ x| ≤
              ‖stripSliceLp T (W162.val w) t‖ * ‖hd6_m2.toLp (iteratedDeriv 6 ψ)‖ := by
            have heq_in : (∫ x : ℝ, (stripSliceLp T (W162.val w) t) x * iteratedDeriv 6 ψ x) =
                ⟪stripSliceLp T (W162.val w) t, hd6_m2.toLp (iteratedDeriv 6 ψ)⟫_ℝ := by
              rw [L2.inner_def]
              refine integral_congr_ae ?_
              filter_upwards [hd6_m2.coeFn_toLp] with x hx
              rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
            rw [heq_in, ← Real.norm_eq_abs]
            exact norm_inner_le_norm _ _
          have hnn : 0 ≤ ‖stripSliceLp T (W162.dx6 w) t‖ * ‖hψ_m2.toLp ψ‖ := by positivity
          exact calc |η t| * |∫ x : ℝ, (stripSliceLp T (W162.val w) t) x * iteratedDeriv 6 ψ x|
              ≤ M_η * (‖stripSliceLp T (W162.val w) t‖ * ‖hd6_m2.toLp (iteratedDeriv 6 ψ)‖) :=
                mul_le_mul (hM_η t) hcs1 (abs_nonneg _) ((abs_nonneg _).trans (hM_η t))
            _ ≤ M_η * (‖stripSliceLp T (W162.val w) t‖ * ‖hd6_m2.toLp (iteratedDeriv 6 ψ)‖ +
                  ‖stripSliceLp T (W162.dx6 w) t‖ * ‖hψ_m2.toLp ψ‖) :=
                mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnn)
                  ((abs_nonneg _).trans (hM_η t))
      have h2 : Integrable (fun t : ℝ ↦ η t *
          ∫ x : ℝ, (stripSliceLp T (W162.dx6 w) t) x * ψ x) μ_t := by
        refine ((hdom_g.const_mul M_η)).mono' ?_ (.of_forall fun t ↦ ?_)
        · have hm2 : AEStronglyMeasurable
              (fun t : ℝ ↦ ∫ x : ℝ, (stripSliceLp T (W162.dx6 w) t) x * ψ x) μ_t := by
            have heq2 : (fun t : ℝ ↦ ∫ x : ℝ, (stripSliceLp T (W162.dx6 w) t) x * ψ x) =ᵐ[μ_t]
                fun t : ℝ ↦ ∫ x : ℝ, (W162.dx6 w) (x, t) * ψ x := by
              filter_upwards [ae_coeFn_stripSliceLp T (W162.dx6 w)] with t ht
              refine integral_congr_ae ?_
              filter_upwards [ht] with x hx
              rw [hx, stripSlice_def]
            refine (((Lp.stronglyMeasurable (W162.dx6 w)).mul
              (hψ_s.continuous.stronglyMeasurable.comp_measurable
                measurable_fst)).integral_prod_left').aestronglyMeasurable.congr heq2.symm
          exact hη.continuous.aestronglyMeasurable.mul hm2
        · rw [Real.norm_eq_abs, abs_mul]
          have hcs2 : |∫ x : ℝ, (stripSliceLp T (W162.dx6 w) t) x * ψ x| ≤
              ‖stripSliceLp T (W162.dx6 w) t‖ * ‖hψ_m2.toLp ψ‖ := by
            have heq_in : (∫ x : ℝ, (stripSliceLp T (W162.dx6 w) t) x * ψ x) =
                ⟪stripSliceLp T (W162.dx6 w) t, hψ_m2.toLp ψ⟫_ℝ := by
              rw [L2.inner_def]
              refine integral_congr_ae ?_
              filter_upwards [hψ_m2.coeFn_toLp] with x hx
              rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
            rw [heq_in, ← Real.norm_eq_abs]
            exact norm_inner_le_norm _ _
          have hnn : 0 ≤ ‖stripSliceLp T (W162.val w) t‖ * ‖hd6_m2.toLp (iteratedDeriv 6 ψ)‖ := by
            positivity
          exact calc |η t| * |∫ x : ℝ, (stripSliceLp T (W162.dx6 w) t) x * ψ x|
              ≤ M_η * (‖stripSliceLp T (W162.dx6 w) t‖ * ‖hψ_m2.toLp ψ‖) :=
                mul_le_mul (hM_η t) hcs2 (abs_nonneg _) ((abs_nonneg _).trans (hM_η t))
            _ ≤ M_η * (‖stripSliceLp T (W162.val w) t‖ * ‖hd6_m2.toLp (iteratedDeriv 6 ψ)‖ +
                  ‖stripSliceLp T (W162.dx6 w) t‖ * ‖hψ_m2.toLp ψ‖) :=
                mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hnn)
                  ((abs_nonneg _).trans (hM_η t))
      rw [← integral_sub h1 h2]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only [g_diff]; ring
    rw [heq_sub, hw6, sub_self]
  filter_upwards [hae0] with t ht
  exact sub_eq_zero.mp ht

/-- For almost every `t ∈ (0, T]`, the Fourier transform of `∂_x⁶ w(·, t)` equals
`(-p⁶) · ℱ(w(·, t))(p)` for almost every `p ∈ ℝ`. -/
theorem ae_fourier1DRealLp_dx6_eq {T : ℝ} (hT : 0 ≤ T) (w : W162 T) :
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioc 0 T)),
      (⇑(fourier1DRealLp (stripSliceLp T (W162.dx6 w) t)) : ℝ → ℂ) =ᵐ[volume]
        fun p : ℝ ↦ ((-p ^ 6 : ℝ) : ℂ) * fourier1DRealLp (stripSliceLp T (W162.val w) t) p := by
  have h_qn : ∀ qn : ℚ × ℕ, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioc 0 T)),
      (∫ x : ℝ, (stripSliceLp T (W162.val w) t) x *
        iteratedDeriv 6 (fun z : ℝ ↦ (qn.2 + 1 : ℝ) *
          stdMollifier ((qn.2 + 1 : ℝ) * ((qn.1 : ℝ) - z))) x) =
        ∫ x : ℝ, (stripSliceLp T (W162.dx6 w) t) x *
          ((qn.2 + 1 : ℝ) * stdMollifier ((qn.2 + 1 : ℝ) * ((qn.1 : ℝ) - x))) := by
    intro ⟨q, n⟩
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    let ψ : ℝ → ℝ := fun z ↦ (n + 1 : ℝ) * stdMollifier ((n + 1 : ℝ) * ((q : ℝ) - z))
    have hψ_s : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ :=
      contDiff_const.mul
        (stdMollifier_smooth.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))
    have hψ_c : HasCompactSupport ψ := by
      have heq : ψ = ((fun y : ℝ ↦ (n + 1 : ℝ) * y) ∘
          (stdMollifier ∘ (((Homeomorph.neg ℝ).trans (Homeomorph.addRight (q : ℝ))).trans
            (Homeomorph.mulLeft₀ _ hpos.ne')))) := by
        ext z; simp [ψ, sub_eq_neg_add]
      rw [heq]
      exact (stdMollifier_hasCompactSupport.comp_homeomorph _).comp_left
        (g := fun y : ℝ ↦ (n + 1 : ℝ) * y) (mul_zero _)
    exact weak_slice_eq_ae_of_w162 hT w hψ_s hψ_c
  filter_upwards [ae_all_iff.mpr h_qn] with t ht
  exact hasWeakIterDeriv1D_six_of_mollifier_rat fun q n ↦ ht (q, n)

end Papers.arxiv_2504_10628

end
