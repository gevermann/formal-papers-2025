module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nour G. Al Hassanieh, Alex H. Barnett,
   Leslie Greengard, "Truncated kernel windowed Fourier projection: a fast algorithm for the 3D
   free-space wave equation", arXiv:2511.20824 (v1), https://arxiv.org/abs/2511.20824. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Papers.arxiv_2511_20824.HistoryDiscretization

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Pointwise Spectral Convergence and Smooth-Window Decay for the History Potential

This module formalizes pointwise and uniform convergence on the computational cube
$B = [-1, 1]^3$ of the ball-truncated 3D trapezoidal Fourier series under $\ell^1(\mathbb{Z}^3)$
coefficient summability, the $O(\|k\|^{-4})$ spectral decay of `historyFourierCoeff` via three
integrations by parts for $C^3$ blending windows and $C^3$ source signatures, unconditional 3D
lattice summability and pointwise trapezoidal exactness for $C^3$ windows, and a concrete
$C^\infty$ monotone blending ramp witness, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_20824.hasSum_historyFourierSeries_of_summable`,
  `Papers.arxiv_2511_20824.tsum_historyFourierSeries_eq_of_summable`,
  `Papers.arxiv_2511_20824.tendsto_truncatedHistorySum_of_summable`,
  `Papers.arxiv_2511_20824.tendstoUniformlyOn_truncatedHistorySum_of_summable`: pointwise and
  uniform exactness on $B = [-1, 1]^3$ under $\ell^1(\mathbb{Z}^3)$ coefficient summability.
* `Papers.arxiv_2511_20824.norm_historyFourierCoeff_le_inv_fourth_of_contDiff_three`,
  `Papers.arxiv_2511_20824.summable_inv_norm_pow_four_freqGridPoint`,
  `Papers.arxiv_2511_20824.summable_norm_historyFourierCoeff_of_contDiff_three`,
  `Papers.arxiv_2511_20824.summable_historyFourierSeries_of_contDiff_three`,
  `Papers.arxiv_2511_20824.hasSum_historyFourierSeries_of_contDiff_three`,
  `Papers.arxiv_2511_20824.tsum_historyFourierSeries_eq_of_contDiff_three`,
  `Papers.arxiv_2511_20824.tendsto_truncatedHistorySum_of_contDiff_three`: $O(\|k\|^{-4})$
  spectral decay for $C^3$ blending windows and source signatures, unconditional 3D lattice
  summability, and pointwise trapezoidal exactness.
* `Papers.arxiv_2511_20824.smoothBlendingWindow`,
  `Papers.arxiv_2511_20824.contDiff_smoothBlendingWindow`,
  `Papers.arxiv_2511_20824.smoothBlendingWindow_of_nonpos`,
  `Papers.arxiv_2511_20824.smoothBlendingWindow_of_ge`,
  `Papers.arxiv_2511_20824.exists_smoothWindow_pointwise_tsum_witness`: concrete $C^\infty$
  monotone blending ramp and non-vacuity witness for smooth-window 3D trapezoidal exactness.

## Source correspondence

* `main.tex` (`arXiv:2511.20824v1`):
  - Section 3.1 Proposition 3.1: `hasSum_historyFourierSeries_of_summable`,
    `tsum_historyFourierSeries_eq_of_summable`, `tendsto_truncatedHistorySum_of_summable`,
    `tendstoUniformlyOn_truncatedHistorySum_of_summable`.
  - Section 3.2 Remark 3.1: `norm_historyFourierCoeff_le_inv_fourth_of_contDiff_three`,
    `summable_inv_norm_pow_four_freqGridPoint`,
    `summable_norm_historyFourierCoeff_of_contDiff_three`,
    `summable_historyFourierSeries_of_contDiff_three`,
    `hasSum_historyFourierSeries_of_contDiff_three`,
    `tsum_historyFourierSeries_eq_of_contDiff_three`,
    `tendsto_truncatedHistorySum_of_contDiff_three`, `smoothBlendingWindow`,
    `exists_smoothWindow_pointwise_tsum_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set UnitAddTorus
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace Interval Pointwise Topology

namespace Papers.arxiv_2511_20824

private lemma integrable_sum_finset {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
    {μ : Measure X} {ι : Type*} (s : Finset ι) {f : ι → X → Y}
    (hf : ∀ j ∈ s, Integrable (f j) μ) : Integrable (fun x ↦ ∑ j ∈ s, f j x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun x ↦ ∑ j ∈ insert a s, f j x) = f a + fun x ↦ ∑ j ∈ s, f j x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_sum_finset {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ι : Type*} (s : Finset ι) {a b : ℝ} {f : ι → ℝ → Y}
    (hf : ∀ j ∈ s, IntervalIntegrable (f j) volume a b) :
    ∫ x in a..b, (∑ j ∈ s, f j x) = ∑ j ∈ s, ∫ x in a..b, f j x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert c s hc ih =>
    have hfs : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) volume a b :=
      ⟨integrable_sum_finset s fun j hj ↦ (hf j (Finset.mem_insert_of_mem hj)).1,
        integrable_sum_finset s fun j hj ↦ (hf j (Finset.mem_insert_of_mem hj)).2⟩
    rw [show (fun x ↦ ∑ j ∈ insert c s, f j x) = fun x ↦ f c x + ∑ j ∈ s, f j x from
      funext fun _ ↦ Finset.sum_insert hc,
      intervalIntegral.integral_add (hf c (Finset.mem_insert_self c s)) hfs,
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)), Finset.sum_insert hc]

private lemma mFourier_scale_eq_cexp_inner {dk : ℝ} (hdk : dk ≠ 0) (n : Fin 3 → ℤ)
    (z : Fin 3 → ℝ) :
    mFourier n (fun i ↦ (z i : UnitAddCircle)) =
      Complex.exp (Complex.I *
        (⟪freqGridPoint dk n,
          (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦ (2 * Real.pi / dk) * z i⟫_ℝ : ℂ)) := by
  rw [TauCeti.UnitAddTorus.mFourier_coe_apply]
  congr 1
  rw [PiLp.inner_apply, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdkC : (dk : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdk
  have h1 : (freqGridPoint dk n).ofLp i = dk * (n i : ℝ) := freqGridPoint_apply dk n i
  have h2 : ((EuclideanSpace.equiv (Fin 3) ℝ).symm fun j ↦ (2 * Real.pi / dk) * z j).ofLp i =
      (2 * Real.pi / dk) * z i := rfl
  rw [h1, h2, RCLike.inner_apply, conj_trivial]
  push_cast; field_simp [hdkC]

private lemma mFourier_neg_coord_eq_cexp_neg_inner {dk : ℝ} (hdk : dk ≠ 0) (n : Fin 3 → ℤ)
    (x : Space3) :
    mFourier (-n) (fun i : Fin 3 ↦ (((dk / (2 * Real.pi)) * x i : ℝ) : UnitAddCircle)) =
      Complex.exp (-Complex.I * (⟪freqGridPoint dk n, x⟫_ℝ : ℂ)) := by
  have h := mFourier_scale_eq_cexp_inner hdk (-n) (fun i ↦ (dk / (2 * Real.pi)) * x i)
  have hx : ((EuclideanSpace.equiv (Fin 3) ℝ).symm fun i : Fin 3 ↦
      (2 * Real.pi / dk) * ((dk / (2 * Real.pi)) * x i)) = x := by
    ext i; change (2 * Real.pi / dk) * ((dk / (2 * Real.pi)) * x i) = x i
    field_simp [hdk, Real.pi_ne_zero]
  rw [h, hx, freqGridPoint_neg, inner_neg_left, Complex.ofReal_neg, mul_neg, neg_mul]

/-! ### Pointwise exactness under $\ell^1(\mathbb{Z}^3)$ summability and $C^3$ smooth windows -/

/-- **Pointwise `HasSum` exactness of the 3D trapezoidal Fourier series on `compBox`** when the
lattice history Fourier coefficients are absolutely summable. -/
theorem hasSum_historyFourierSeries_of_summable {φ : ℝ → ℝ} {A dk : ℝ} (hA : 0 < A)
    (hdk_pos : 0 < dk) (hdk : dk ≤ 2 * Real.pi / (A + 2)) (hφ_cont : Continuous φ)
    (hφ0 : ∀ s ≤ 0, φ s = 0)
    (hφ_deriv : HasDerivWithinAt φ (derivWithin φ (Set.Ici 0) 0) (Set.Ici 0) 0)
    {M : ℕ} {y : Fin M → Space3} (hy : ∀ j : Fin M, y j ∈ compBox) {σ : Fin M → ℝ → ℝ}
    (hσ : ∀ j : Fin M, Continuous (σ j)) {t : ℝ}
    (hsum : Summable fun n : Fin 3 → ℤ ↦
      ‖historyFourierCoeff φ A M y σ (freqGridPoint dk n) t‖)
    {x : Space3} (hx : x ∈ compBox) :
    HasSum
      (fun n : Fin 3 → ℤ ↦ ((dk / (2 * Real.pi) : ℝ) : ℂ) ^ 3 *
        historyFourierCoeff φ A M y σ (freqGridPoint dk n) t *
        Complex.exp (-Complex.I * (⟪freqGridPoint dk n, x⟫_ℝ : ℂ)))
      (historyPotential φ A M y σ x t : ℂ) := by
  let f_cont : C(UnitAddTorus (Fin 3), ℂ) :=
    ⟨historyTorusLift φ A dk M y σ t,
      continuous_historyTorusLift hA hdk_pos hφ_cont hφ0 hφ_deriv hy hσ t⟩
  have hsum_torus : Summable (mFourierCoeff f_cont) := by
    rw [← (Equiv.neg (Fin 3 → ℤ)).summable_iff]
    refine Summable.of_norm ((hsum.mul_left ((dk / (2 * Real.pi)) ^ 3)).congr fun n ↦ ?_)
    change _ = ‖mFourierCoeff (historyTorusLift φ A dk M y σ t) (-n)‖
    rw [mFourierCoeff_historyTorusLift_neg hA hdk_pos hφ_cont hφ0 hφ_deriv hy hσ n t,
      norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hdk_pos.le Real.two_pi_pos.le)]
  let w : UnitAddTorus (Fin 3) := fun i ↦ (((dk / (2 * Real.pi)) * x i : ℝ) : UnitAddCircle)
  have hpt := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum_torus w
  rw [← (Equiv.neg (Fin 3 → ℤ)).hasSum_iff] at hpt
  have hw_eq : f_cont w = (historyPotential φ A M y σ x t : ℂ) := by
    change historyTorusLift φ A dk M y σ t w = _
    rw [historyTorusLift_coe]
    have hx_id : ((EuclideanSpace.equiv (Fin 3) ℝ).symm fun i : Fin 3 ↦
        (2 * Real.pi / dk) * ((dk / (2 * Real.pi)) * x i)) = x := by
      ext i; change (2 * Real.pi / dk) * ((dk / (2 * Real.pi)) * x i) = x i
      field_simp [hdk_pos.ne', Real.pi_ne_zero]
    rw [hx_id, historyPeriodization_eq_historyPotential_on_compBox hA hdk_pos hdk hφ0 hy σ hx t]
  rw [hw_eq] at hpt
  refine hpt.congr_fun fun n ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply, smul_eq_mul]
  change _ = mFourierCoeff (historyTorusLift φ A dk M y σ t) (-n) * mFourier (-n) w
  rw [mFourierCoeff_historyTorusLift_neg hA hdk_pos hφ_cont hφ0 hφ_deriv hy hσ n t,
    mFourier_neg_coord_eq_cexp_neg_inner hdk_pos.ne' n x]

/-- **Pointwise `tsum` exactness of the 3D infinite trapezoidal rule on `compBox`** when the
lattice history Fourier coefficients are absolutely summable. -/
theorem tsum_historyFourierSeries_eq_of_summable {φ : ℝ → ℝ} {A dk : ℝ} (hA : 0 < A)
    (hdk_pos : 0 < dk) (hdk : dk ≤ 2 * Real.pi / (A + 2)) (hφ_cont : Continuous φ)
    (hφ0 : ∀ s ≤ 0, φ s = 0)
    (hφ_deriv : HasDerivWithinAt φ (derivWithin φ (Set.Ici 0) 0) (Set.Ici 0) 0)
    {M : ℕ} {y : Fin M → Space3} (hy : ∀ j : Fin M, y j ∈ compBox) {σ : Fin M → ℝ → ℝ}
    (hσ : ∀ j : Fin M, Continuous (σ j)) {t : ℝ}
    (hsum : Summable fun n : Fin 3 → ℤ ↦
      ‖historyFourierCoeff φ A M y σ (freqGridPoint dk n) t‖)
    {x : Space3} (hx : x ∈ compBox) :
    ((dk / (2 * Real.pi) : ℝ) : ℂ) ^ 3 *
        (∑' n : Fin 3 → ℤ, historyFourierCoeff φ A M y σ (freqGridPoint dk n) t *
          Complex.exp (-Complex.I * (⟪freqGridPoint dk n, x⟫_ℝ : ℂ))) =
      (historyPotential φ A M y σ x t : ℂ) := by
  have hhs := hasSum_historyFourierSeries_of_summable hA hdk_pos hdk hφ_cont hφ0 hφ_deriv
    hy hσ hsum hx
  rw [← tsum_mul_left, ← hhs.tsum_eq]; congr 1 with n; ring

/-- **Pointwise convergence of `truncatedHistorySum` as $K \to \infty$ on `compBox`** under
$\ell^1(\mathbb{Z}^3)$ summability of the lattice Fourier coefficients. -/
theorem tendsto_truncatedHistorySum_of_summable {φ : ℝ → ℝ} {A dk : ℝ} (hA : 0 < A)
    (hdk_pos : 0 < dk) (hdk : dk ≤ 2 * Real.pi / (A + 2)) (hφ_cont : Continuous φ)
    (hφ0 : ∀ s ≤ 0, φ s = 0)
    (hφ_deriv : HasDerivWithinAt φ (derivWithin φ (Set.Ici 0) 0) (Set.Ici 0) 0)
    {M : ℕ} {y : Fin M → Space3} (hy : ∀ j : Fin M, y j ∈ compBox) {σ : Fin M → ℝ → ℝ}
    (hσ : ∀ j : Fin M, Continuous (σ j)) {t : ℝ}
    (hsum : Summable fun n : Fin 3 → ℤ ↦
      ‖historyFourierCoeff φ A M y σ (freqGridPoint dk n) t‖)
    {x : Space3} (hx : x ∈ compBox) :
    Filter.Tendsto (fun K : ℝ ↦ truncatedHistorySum φ A dk K M y σ x t)
      Filter.atTop (𝓝 (historyPotential φ A M y σ x t : ℂ)) := by
  have ht := (hasSum_historyFourierSeries_of_summable hA hdk_pos hdk hφ_cont hφ0 hφ_deriv
    hy hσ hsum hx).comp (tendsto_freqBallFinset_atTop hdk_pos)
  refine ht.congr fun K ↦ ?_
  rw [truncatedHistorySum_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Uniform convergence on `compBox` of `truncatedHistorySum` as $K \to \infty$** under
$\ell^1(\mathbb{Z}^3)$ summability of the lattice Fourier coefficients. -/
theorem tendstoUniformlyOn_truncatedHistorySum_of_summable {φ : ℝ → ℝ} {A dk : ℝ} (hA : 0 < A)
    (hdk_pos : 0 < dk) (hdk : dk ≤ 2 * Real.pi / (A + 2)) (hφ_cont : Continuous φ)
    (hφ0 : ∀ s ≤ 0, φ s = 0)
    (hφ_deriv : HasDerivWithinAt φ (derivWithin φ (Set.Ici 0) 0) (Set.Ici 0) 0)
    {M : ℕ} {y : Fin M → Space3} (hy : ∀ j : Fin M, y j ∈ compBox) {σ : Fin M → ℝ → ℝ}
    (hσ : ∀ j : Fin M, Continuous (σ j)) {t : ℝ}
    (hsum : Summable fun n : Fin 3 → ℤ ↦
      ‖historyFourierCoeff φ A M y σ (freqGridPoint dk n) t‖) :
    TendstoUniformlyOn
      (fun (K : ℝ) (x : Space3) ↦ truncatedHistorySum φ A dk K M y σ x t)
      (fun x : Space3 ↦ (historyPotential φ A M y σ x t : ℂ)) Filter.atTop compBox := by
  let term : (Fin 3 → ℤ) → Space3 → ℂ := fun n x ↦
    ((dk / (2 * Real.pi) : ℝ) : ℂ) ^ 3 *
      historyFourierCoeff φ A M y σ (freqGridPoint dk n) t *
      Complex.exp (-Complex.I * (⟪freqGridPoint dk n, x⟫_ℝ : ℂ))
  let maj : (Fin 3 → ℤ) → ℝ := fun n ↦
    (dk / (2 * Real.pi)) ^ 3 * ‖historyFourierCoeff φ A M y σ (freqGridPoint dk n) t‖
  have hbound : ∀ (n : Fin 3 → ℤ) (x : Space3), ‖term n x‖ ≤ maj n := fun n x ↦ by
    have hexp : ‖Complex.exp (-Complex.I * (⟪freqGridPoint dk n, x⟫_ℝ : ℂ))‖ = 1 := by
      rw [show -Complex.I * (⟪freqGridPoint dk n, x⟫_ℝ : ℂ) =
          ((-⟪freqGridPoint dk n, x⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    simp only [term, maj, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hdk_pos.le Real.two_pi_pos.le), hexp, mul_one, le_rfl]
  have hunif := tendstoUniformly_tsum (hsum.mul_left ((dk / (2 * Real.pi)) ^ 3)) hbound
  have hunif_K : TendstoUniformly
      (fun (K : ℝ) (x : Space3) ↦ truncatedHistorySum φ A dk K M y σ x t)
      (fun x : Space3 ↦ ∑' n, term n x) Filter.atTop := by
    rw [Metric.tendstoUniformly_iff] at hunif ⊢
    intro ε hε
    filter_upwards [(tendsto_freqBallFinset_atTop hdk_pos).eventually (hunif ε hε)] with K hK x
    have hsum_eq : ∑ n ∈ freqBallFinset dk K, term n x =
        truncatedHistorySum φ A dk K M y σ x t := by
      simp only [term, truncatedHistorySum_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simpa [hsum_eq] using hK x
  exact hunif_K.tendstoUniformlyOn.congr_right fun x hx ↦
    (hasSum_historyFourierSeries_of_summable hA hdk_pos hdk hφ_cont hφ0 hφ_deriv
      hy hσ hsum hx).tsum_eq

/-! ### Smooth $C^3$ windows: $O(\|k\|^{-4})$ spectral decay, 3D summability, and witness -/

private lemma iteratedDeriv_eq_zero_of_vanish_outside_Ioo {A : ℝ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ 3 g) (hg0 : ∀ r ≤ 0, g r = 0) (hgA : ∀ r ≥ A, g r = 0) :
    ∀ m ≤ 2, iteratedDeriv m g 0 = 0 ∧ iteratedDeriv m g A = 0 := by
  have hleft : ∀ m : ℕ, ∀ r < (0 : ℝ), iteratedDeriv m g r = 0 := by
    intro m; induction m with
    | zero => exact fun r hr ↦ hg0 r hr.le
    | succ m ih =>
      intro r hr; rw [iteratedDeriv_succ]
      have hev : iteratedDeriv m g =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hr] with s hs; exact ih s hs
      rw [hev.deriv_eq, deriv_const]
  have hright : ∀ m : ℕ, ∀ r > A, iteratedDeriv m g r = 0 := by
    intro m; induction m with
    | zero => exact fun r hr ↦ hgA r hr.le
    | succ m ih =>
      intro r hr; rw [iteratedDeriv_succ]
      have hev : iteratedDeriv m g =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hr] with s hs; exact ih s hs
      rw [hev.deriv_eq, deriv_const]
  intro m hm
  have hcont : Continuous (iteratedDeriv m g) := hg.continuous_iteratedDeriv m (by norm_cast; omega)
  have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨tendsto_nhds_unique (hcont.continuousAt.tendsto.comp (by simpa using hinv.neg)) ?_,
    tendsto_nhds_unique (hcont.continuousAt.tendsto.comp
      (by simpa using tendsto_const_nhds.add hinv)) ?_⟩
  · exact tendsto_const_nhds.congr fun _ ↦ (hleft m _ (neg_neg_of_pos (by positivity))).symm
  · exact tendsto_const_nhds.congr fun _ ↦
      (hright m _ (lt_add_of_pos_right A (by positivity))).symm

private lemma integral_mul_deriv_zero_bdry {A : ℝ} {u u' v v' : ℝ → ℝ}
    (hu : ∀ r, HasDerivAt u (u' r) r) (hv : ∀ r, HasDerivAt v (v' r) r)
    (hu' : Continuous u') (hv' : Continuous v') (hu0 : u 0 = 0) (huA : u A = 0) :
    ∫ r in (0 : ℝ)..A, u r * v' r = -∫ r in (0 : ℝ)..A, u' r * v r := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun r _ ↦ hu r) (fun r _ ↦ hv r)
    (hu'.intervalIntegrable 0 A) (hv'.intervalIntegrable 0 A), hu0, huA]
  ring

private lemma integral_waveSinKernel_mul_eq_fourth_ibp {A κ : ℝ} (hκ : κ ≠ 0) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 3 g) (hg0 : ∀ r ≤ 0, g r = 0) (hgA : ∀ r ≥ A, g r = 0) :
    ∫ r in (0 : ℝ)..A, waveSinKernel κ r * g r =
      -(1 / κ ^ 4) * ∫ r in (0 : ℝ)..A, Real.cos (κ * r) * iteratedDeriv 3 g r := by
  have hb0 := iteratedDeriv_eq_zero_of_vanish_outside_Ioo hg hg0 hgA 0 (by omega)
  have hb1 := iteratedDeriv_eq_zero_of_vanish_outside_Ioo hg hg0 hgA 1 (by omega)
  have hb2 := iteratedDeriv_eq_zero_of_vanish_outside_Ioo hg hg0 hgA 2 (by omega)
  simp only [iteratedDeriv_zero] at hb0
  let g₁ := iteratedDeriv 1 g; let g₂ := iteratedDeriv 2 g; let g₃ := iteratedDeriv 3 g
  have hg₁_cont : Continuous g₁ := hg.continuous_iteratedDeriv 1 (by norm_num)
  have hg₂_cont : Continuous g₂ := hg.continuous_iteratedDeriv 2 (by norm_num)
  have hg₃_cont : Continuous g₃ := hg.continuous_iteratedDeriv 3 (by norm_num)
  have hg_diff : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hg₁_diff : Differentiable ℝ g₁ := by
    have hc : ContDiff ℝ 2 g₁ := by
      simpa [g₁, iteratedDeriv_one] using (contDiff_succ_iff_deriv.mp hg).2.2
    exact hc.differentiable (by norm_num)
  have hg₂_diff : Differentiable ℝ g₂ := by
    have hc1 : ContDiff ℝ 2 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
    have hc2 : ContDiff ℝ 1 g₂ := by
      simpa [g₂, iteratedDeriv_succ, iteratedDeriv_one] using (contDiff_succ_iff_deriv.mp hc1).2.2
    exact hc2.differentiable (by norm_num)
  have hdg : ∀ r, HasDerivAt g (g₁ r) r := fun r ↦ by
    simpa [g₁, iteratedDeriv_one] using (hg_diff r).hasDerivAt
  have hdg₁ : ∀ r, HasDerivAt g₁ (g₂ r) r := fun r ↦ by
    simpa [g₁, g₂, iteratedDeriv_succ] using (hg₁_diff r).hasDerivAt
  have hdg₂ : ∀ r, HasDerivAt g₂ (g₃ r) r := fun r ↦ by
    simpa [g₂, g₃, iteratedDeriv_succ] using (hg₂_diff r).hasDerivAt
  have hu_sin : ∀ r, HasDerivAt (fun s ↦ -Real.cos (κ * s) / κ) (Real.sin (κ * r)) r := fun r ↦
    ((((Real.hasDerivAt_cos (κ * r)).comp r
      (((hasDerivAt_id r).const_mul κ).congr_deriv (mul_one κ))).neg).div_const κ).congr_deriv
      (by field_simp [hκ])
  have hu_cos : ∀ r, HasDerivAt (fun s ↦ Real.sin (κ * s) / κ) (Real.cos (κ * r)) r := fun r ↦
    (((Real.hasDerivAt_sin (κ * r)).comp r
      (((hasDerivAt_id r).const_mul κ).congr_deriv (mul_one κ))).div_const κ).congr_deriv
      (by field_simp [hκ])
  have hsin_c : Continuous fun r ↦ Real.sin (κ * r) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hcos_c : Continuous fun r ↦ Real.cos (κ * r) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hstep1 : ∫ r in (0 : ℝ)..A, g r * Real.sin (κ * r) =
      (1 / κ) * ∫ r in (0 : ℝ)..A, g₁ r * Real.cos (κ * r) := by
    rw [integral_mul_deriv_zero_bdry hdg hu_sin hg₁_cont hsin_c hb0.1 hb0.2,
      show (fun r ↦ g₁ r * (-Real.cos (κ * r) / κ)) = fun r ↦ -(1 / κ) * (g₁ r * Real.cos (κ * r))
        from funext fun _ ↦ by ring, intervalIntegral.integral_const_mul]; ring
  have hstep2 : ∫ r in (0 : ℝ)..A, g₁ r * Real.cos (κ * r) =
      -(1 / κ) * ∫ r in (0 : ℝ)..A, g₂ r * Real.sin (κ * r) := by
    rw [integral_mul_deriv_zero_bdry hdg₁ hu_cos hg₂_cont hcos_c hb1.1 hb1.2,
      show (fun r ↦ g₂ r * (Real.sin (κ * r) / κ)) = fun r ↦ (1 / κ) * (g₂ r * Real.sin (κ * r))
        from funext fun _ ↦ by ring, intervalIntegral.integral_const_mul]; ring
  have hstep3 : ∫ r in (0 : ℝ)..A, g₂ r * Real.sin (κ * r) =
      (1 / κ) * ∫ r in (0 : ℝ)..A, Real.cos (κ * r) * g₃ r := by
    rw [integral_mul_deriv_zero_bdry hdg₂ hu_sin hg₃_cont hsin_c hb2.1 hb2.2,
      show (fun r ↦ g₃ r * (-Real.cos (κ * r) / κ)) = fun r ↦ -(1 / κ) * (Real.cos (κ * r) * g₃ r)
        from funext fun _ ↦ by ring, intervalIntegral.integral_const_mul]; ring
  have hkern : ∫ r in (0 : ℝ)..A, waveSinKernel κ r * g r =
      (1 / κ) * ∫ r in (0 : ℝ)..A, g r * Real.sin (κ * r) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun r _ ↦ by rw [waveSinKernel_of_ne_zero hκ r]; ring
  rw [hkern, hstep1, hstep2, hstep3]; dsimp only [g₃]; field_simp [hκ]

/-- **$O(\|k\|^{-4})$ decay of `historyFourierCoeff` for $C^3$ blending windows and $C^3$ source
signatures.** -/
theorem norm_historyFourierCoeff_le_inv_fourth_of_contDiff_three {φ : ℝ → ℝ} {A : ℝ} (hA : 0 < A)
    (hφ_smooth : ContDiff ℝ 3 φ) (hφ0 : ∀ s ≤ 0, φ s = 0) {M : ℕ} (y : Fin M → Space3)
    {σ : Fin M → ℝ → ℝ} (hσ_smooth : ∀ j : Fin M, ContDiff ℝ 3 (σ j)) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Space3, k ≠ 0 →
      ‖historyFourierCoeff φ A M y σ k t‖ ≤ C / ‖k‖ ^ 4 := by
  let g : Fin M → ℝ → ℝ := fun j r ↦ σ j (t - r) * φ r * φ (A - r)
  have hg_smooth : ∀ j : Fin M, ContDiff ℝ 3 (g j) := fun j ↦
    (((hσ_smooth j).comp (contDiff_const.sub contDiff_id)).mul hφ_smooth).mul
      (hφ_smooth.comp (contDiff_const.sub contDiff_id))
  have hg0 : ∀ (j : Fin M) (r : ℝ), r ≤ 0 → g j r = 0 := fun j r hr ↦ by simp [g, hφ0 r hr]
  have hgA : ∀ (j : Fin M) (r : ℝ), r ≥ A → g j r = 0 := fun j r hr ↦ by
    simp [g, hφ0 (A - r) (by linarith)]
  let C : ℝ := ∑ j : Fin M, ∫ r in (0 : ℝ)..A, |iteratedDeriv 3 (g j) r|
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun j _ ↦
    intervalIntegral.integral_nonneg hA.le fun _ _ ↦ abs_nonneg _
  refine ⟨C, hC_nonneg, fun k hk ↦ ?_⟩
  have hκ_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hdecomp : historyFourierCoeff φ A M y σ k t =
      ∑ j : Fin M, Complex.exp (Complex.I * (⟪k, y j⟫_ℝ : ℂ)) *
        ((∫ r in (0 : ℝ)..A, waveSinKernel ‖k‖ r * g j r : ℝ) : ℂ) := by
    rw [historyFourierCoeff_eq_integral_zero_to_A]
    have hfn : (fun r : ℝ ↦
          (waveSinKernel ‖k‖ r : ℂ) * sourceSpatialFT M y σ k (t - r) *
            (φ r : ℂ) * (φ (A - r) : ℂ)) =
        fun r : ℝ ↦ ∑ j : Fin M, Complex.exp (Complex.I * (⟪k, y j⟫_ℝ : ℂ)) *
          ((waveSinKernel ‖k‖ r * g j r : ℝ) : ℂ) := funext fun r ↦ by
      rw [sourceSpatialFT_def]
      simp only [g, Finset.mul_sum, Finset.sum_mul, Complex.ofReal_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hint : ∀ j ∈ (Finset.univ : Finset (Fin M)),
        IntervalIntegrable
          (fun r : ℝ ↦ Complex.exp (Complex.I * (⟪k, y j⟫_ℝ : ℂ)) *
            ((waveSinKernel ‖k‖ r * g j r : ℝ) : ℂ)) volume 0 A := fun j _ ↦
      (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_waveSinKernel_right ‖k‖).mul (hg_smooth j).continuous))).intervalIntegrable 0 A
    rw [hfn, intervalIntegral_sum_finset Finset.univ hint]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  rw [hdecomp]
  calc ‖∑ j : Fin M, Complex.exp (Complex.I * (⟪k, y j⟫_ℝ : ℂ)) *
          ((∫ r in (0 : ℝ)..A, waveSinKernel ‖k‖ r * g j r : ℝ) : ℂ)‖
      ≤ ∑ j : Fin M, ‖Complex.exp (Complex.I * (⟪k, y j⟫_ℝ : ℂ)) *
          ((∫ r in (0 : ℝ)..A, waveSinKernel ‖k‖ r * g j r : ℝ) : ℂ)‖ := norm_sum_le Finset.univ _
    _ = ∑ j : Fin M, |∫ r in (0 : ℝ)..A, waveSinKernel ‖k‖ r * g j r| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hexp : ‖Complex.exp (Complex.I * (⟪k, y j⟫_ℝ : ℂ))‖ = 1 := by
          rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I _
        rw [norm_mul, hexp, one_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ j : Fin M, (1 / ‖k‖ ^ 4) * ∫ r in (0 : ℝ)..A, |iteratedDeriv 3 (g j) r| := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [integral_waveSinKernel_mul_eq_fourth_ibp hκ_pos.ne' (hg_smooth j) (hg0 j) (hgA j),
          abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / ‖k‖ ^ 4)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hcont3 : Continuous (iteratedDeriv 3 (g j)) :=
          (hg_smooth j).continuous_iteratedDeriv 3 le_rfl
        have hcos_c : Continuous fun r ↦ Real.cos (‖k‖ * r) :=
          Real.continuous_cos.comp (continuous_const.mul continuous_id)
        exact (intervalIntegral.abs_integral_le_integral_abs hA.le).trans
          (intervalIntegral.integral_mono_on hA.le
            ((hcos_c.mul hcont3).abs.intervalIntegrable 0 A)
            (hcont3.abs.intervalIntegrable 0 A) fun r _ ↦ by
              rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))
    _ = C / ‖k‖ ^ 4 := by rw [← Finset.mul_sum]; dsimp only [C]; ring

/-- **Three-dimensional lattice summability of $\|n \Delta k\|^{-4}$ for $\Delta k > 0$.** -/
theorem summable_inv_norm_pow_four_freqGridPoint {dk : ℝ} (hdk_pos : 0 < dk) :
    Summable fun n : Fin 3 → ℤ ↦ 1 / ‖freqGridPoint dk n‖ ^ 4 := by
  have hmaj : Summable fun n : Fin 3 → ℤ ↦ (1 / dk ^ 4) * ‖n‖ ^ (-4 : ℝ) :=
    (TauCeti.summable_pi_int_norm_rpow (d := Fin 3) (-4) (by simp; norm_num)).mul_left (1 / dk ^ 4)
  refine Summable.of_norm_bounded_eventually hmaj ?_
  filter_upwards [(Set.finite_singleton (0 : Fin 3 → ℤ)).compl_mem_cofinite] with n hn
  have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn
  have hsup_le : ‖n‖ ≤ ‖freqGridPoint dk n‖ / dk := by
    refine (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) hdk_pos.le)).mpr fun i ↦ ?_
    rw [Int.norm_eq_abs, le_div_iff₀' hdk_pos]
    exact mul_abs_le_norm_freqGridPoint hdk_pos.le n i
  have hdk_sup : dk * ‖n‖ ≤ ‖freqGridPoint dk n‖ := (le_div_iff₀' hdk_pos).mp hsup_le
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg hn_pos.le, Real.rpow_ofNat,
    ← one_div (‖n‖ ^ 4), one_div_mul_one_div]
  have hpow : dk ^ 4 * ‖n‖ ^ 4 ≤ ‖freqGridPoint dk n‖ ^ 4 := by
    simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hdk_sup 4
  exact one_div_le_one_div_of_le (by positivity) hpow

/-- **Unconditional $\ell^1(\mathbb{Z}^3)$ summability of `historyFourierCoeff` for $C^3$ blending
windows and $C^3$ source signatures.** -/
theorem summable_norm_historyFourierCoeff_of_contDiff_three {φ : ℝ → ℝ} {A dk : ℝ} (hA : 0 < A)
    (hdk_pos : 0 < dk) (hφ_smooth : ContDiff ℝ 3 φ) (hφ0 : ∀ s ≤ 0, φ s = 0)
    {M : ℕ} (y : Fin M → Space3) {σ : Fin M → ℝ → ℝ}
    (hσ_smooth : ∀ j : Fin M, ContDiff ℝ 3 (σ j)) (t : ℝ) :
    Summable fun n : Fin 3 → ℤ ↦ ‖historyFourierCoeff φ A M y σ (freqGridPoint dk n) t‖ := by
  obtain ⟨C, _, hC⟩ := norm_historyFourierCoeff_le_inv_fourth_of_contDiff_three hA hφ_smooth
    hφ0 y hσ_smooth t
  refine Summable.of_norm_bounded_eventually
    ((summable_inv_norm_pow_four_freqGridPoint hdk_pos).mul_left C) ?_
  filter_upwards [(Set.finite_singleton (0 : Fin 3 → ℤ)).compl_mem_cofinite] with n hn
  rw [norm_norm]
  simpa [div_eq_mul_inv] using
    hC (freqGridPoint dk n) ((freqGridPoint_eq_zero_iff hdk_pos.ne').not.mpr hn)

/-- **Unconditional 3D Fourier series summability for $C^3$ blending windows.** -/
theorem summable_historyFourierSeries_of_contDiff_three {φ : ℝ → ℝ} {A dk : ℝ} (hA : 0 < A)
    (hdk_pos : 0 < dk) (hφ_smooth : ContDiff ℝ 3 φ) (hφ0 : ∀ s ≤ 0, φ s = 0)
    {M : ℕ} (y : Fin M → Space3) {σ : Fin M → ℝ → ℝ}
    (hσ_smooth : ∀ j : Fin M, ContDiff ℝ 3 (σ j)) (x : Space3) (t : ℝ) :
    Summable fun n : Fin 3 → ℤ ↦ historyFourierCoeff φ A M y σ (freqGridPoint dk n) t *
      Complex.exp (-Complex.I * (⟪freqGridPoint dk n, x⟫_ℝ : ℂ)) := by
  refine Summable.of_norm ((summable_norm_historyFourierCoeff_of_contDiff_three hA hdk_pos
    hφ_smooth hφ0 y hσ_smooth t).congr fun n ↦ ?_)
  have hexp : ‖Complex.exp (-Complex.I * (⟪freqGridPoint dk n, x⟫_ℝ : ℂ))‖ = 1 := by
    rw [show -Complex.I * (⟪freqGridPoint dk n, x⟫_ℝ : ℂ) =
        ((-⟪freqGridPoint dk n, x⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, hexp, mul_one]

/-- **Unconditional pointwise `HasSum` exactness on `compBox` for $C^3$ blending windows.** -/
theorem hasSum_historyFourierSeries_of_contDiff_three {φ : ℝ → ℝ} {A dk : ℝ} (hA : 0 < A)
    (hdk_pos : 0 < dk) (hdk : dk ≤ 2 * Real.pi / (A + 2)) (hφ_smooth : ContDiff ℝ 3 φ)
    (hφ0 : ∀ s ≤ 0, φ s = 0) {M : ℕ} {y : Fin M → Space3} (hy : ∀ j : Fin M, y j ∈ compBox)
    {σ : Fin M → ℝ → ℝ} (hσ_smooth : ∀ j : Fin M, ContDiff ℝ 3 (σ j))
    {x : Space3} (hx : x ∈ compBox) (t : ℝ) :
    HasSum
      (fun n : Fin 3 → ℤ ↦ ((dk / (2 * Real.pi) : ℝ) : ℂ) ^ 3 *
        historyFourierCoeff φ A M y σ (freqGridPoint dk n) t *
        Complex.exp (-Complex.I * (⟪freqGridPoint dk n, x⟫_ℝ : ℂ)))
      (historyPotential φ A M y σ x t : ℂ) := by
  have hw := (hφ_smooth.differentiable (by norm_num) 0).hasDerivAt.hasDerivWithinAt (s := Set.Ici 0)
  exact hasSum_historyFourierSeries_of_summable hA hdk_pos hdk hφ_smooth.continuous hφ0
    (hw.derivWithin (uniqueDiffWithinAt_Ici 0) ▸ hw) hy (fun j ↦ (hσ_smooth j).continuous)
    (summable_norm_historyFourierCoeff_of_contDiff_three hA hdk_pos hφ_smooth hφ0 y hσ_smooth t) hx

/-- **Unconditional pointwise `tsum` exactness of the 3D trapezoidal rule on `compBox` for $C^3$
blending windows and $C^3$ source signatures.** -/
theorem tsum_historyFourierSeries_eq_of_contDiff_three {φ : ℝ → ℝ} {A dk : ℝ} (hA : 0 < A)
    (hdk_pos : 0 < dk) (hdk : dk ≤ 2 * Real.pi / (A + 2)) (hφ_smooth : ContDiff ℝ 3 φ)
    (hφ0 : ∀ s ≤ 0, φ s = 0) {M : ℕ} {y : Fin M → Space3} (hy : ∀ j : Fin M, y j ∈ compBox)
    {σ : Fin M → ℝ → ℝ} (hσ_smooth : ∀ j : Fin M, ContDiff ℝ 3 (σ j))
    {x : Space3} (hx : x ∈ compBox) (t : ℝ) :
    ((dk / (2 * Real.pi) : ℝ) : ℂ) ^ 3 *
        (∑' n : Fin 3 → ℤ, historyFourierCoeff φ A M y σ (freqGridPoint dk n) t *
          Complex.exp (-Complex.I * (⟪freqGridPoint dk n, x⟫_ℝ : ℂ))) =
      (historyPotential φ A M y σ x t : ℂ) := by
  have hhs := hasSum_historyFourierSeries_of_contDiff_three hA hdk_pos hdk hφ_smooth hφ0 hy
    hσ_smooth hx t
  rw [← tsum_mul_left, ← hhs.tsum_eq]; congr 1 with n; ring

/-- **Unconditional pointwise convergence of `truncatedHistorySum` on `compBox` as $K \to \infty$
for $C^3$ blending windows.** -/
theorem tendsto_truncatedHistorySum_of_contDiff_three {φ : ℝ → ℝ} {A dk : ℝ} (hA : 0 < A)
    (hdk_pos : 0 < dk) (hdk : dk ≤ 2 * Real.pi / (A + 2)) (hφ_smooth : ContDiff ℝ 3 φ)
    (hφ0 : ∀ s ≤ 0, φ s = 0) {M : ℕ} {y : Fin M → Space3} (hy : ∀ j : Fin M, y j ∈ compBox)
    {σ : Fin M → ℝ → ℝ} (hσ_smooth : ∀ j : Fin M, ContDiff ℝ 3 (σ j))
    {x : Space3} (hx : x ∈ compBox) (t : ℝ) :
    Filter.Tendsto (fun K : ℝ ↦ truncatedHistorySum φ A dk K M y σ x t)
      Filter.atTop (𝓝 (historyPotential φ A M y σ x t : ℂ)) := by
  have ht := (hasSum_historyFourierSeries_of_contDiff_three hA hdk_pos hdk hφ_smooth hφ0 hy
    hσ_smooth hx t).comp (tendsto_freqBallFinset_atTop hdk_pos)
  refine ht.congr fun K ↦ ?_
  rw [truncatedHistorySum_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### Concrete $C^\infty$ blending ramp and non-vacuity witness -/

/-- Canonical $C^\infty$ monotone blending ramp supported in $(0, \infty)$ with transition on
$(0, \delta)$, constructed for $\delta > 0$ by integrating a normalized `ContDiffBump (δ / 2)`. -/
def smoothBlendingWindow (δ s : ℝ) : ℝ :=
  if hδ : 0 < δ then
    let b : ContDiffBump (δ / 2 : ℝ) :=
      { rIn := δ / 4, rOut := δ / 2, rIn_pos := by linarith, rIn_lt_rOut := by linarith }
    (∫ τ in (0 : ℝ)..δ, b τ)⁻¹ * ∫ τ in (0 : ℝ)..s, b τ
  else 0

/-- Definitional unfolding of `smoothBlendingWindow`. -/
theorem smoothBlendingWindow_def (δ s : ℝ) :
    smoothBlendingWindow δ s =
      if hδ : 0 < δ then
        let b : ContDiffBump (δ / 2 : ℝ) :=
          { rIn := δ / 4, rOut := δ / 2, rIn_pos := by linarith, rIn_lt_rOut := by linarith }
        (∫ τ in (0 : ℝ)..δ, b τ)⁻¹ * ∫ τ in (0 : ℝ)..s, b τ
      else 0 := by rfl

/-- Global $C^\infty$ smoothness of `smoothBlendingWindow δ` on $\mathbb{R}$. -/
theorem contDiff_smoothBlendingWindow (δ : ℝ) : ContDiff ℝ ∞ (smoothBlendingWindow δ) := by
  by_cases hδ : 0 < δ
  · let b : ContDiffBump (δ / 2 : ℝ) :=
      { rIn := δ / 4, rOut := δ / 2, rIn_pos := by linarith, rIn_lt_rOut := by linarith }
    have hfn : smoothBlendingWindow δ =
        fun s ↦ (∫ τ in (0 : ℝ)..δ, b τ)⁻¹ * ∫ τ in (0 : ℝ)..s, b τ :=
      funext fun s ↦ by rw [smoothBlendingWindow_def]; split_ifs; rfl
    rw [hfn]
    have hF_deriv : ∀ s : ℝ, HasDerivAt (fun x ↦ ∫ τ in (0 : ℝ)..x, b τ) (b s) s := fun s ↦
      intervalIntegral.integral_hasDerivAt_right (b.continuous.intervalIntegrable 0 s)
        b.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter b.continuous.continuousAt
    have hF_smooth : ContDiff ℝ ∞ fun s ↦ ∫ τ in (0 : ℝ)..s, b τ := by
      rw [contDiff_infty_iff_deriv]
      refine ⟨fun s ↦ (hF_deriv s).differentiableAt, ?_⟩
      rw [show deriv (fun s ↦ ∫ τ in (0 : ℝ)..s, b τ) = b from funext fun s ↦ (hF_deriv s).deriv]
      exact b.contDiff
    exact contDiff_const.mul hF_smooth
  · have hfn : smoothBlendingWindow δ = fun _ ↦ 0 :=
      funext fun s ↦ by rw [smoothBlendingWindow_def]; split_ifs; rfl
    rw [hfn]; exact contDiff_const

/-- `smoothBlendingWindow δ` vanishes identically on $(-\infty, 0]$. -/
theorem smoothBlendingWindow_of_nonpos (δ : ℝ) {s : ℝ} (hs : s ≤ 0) :
    smoothBlendingWindow δ s = 0 := by
  rw [smoothBlendingWindow_def]; split_ifs with hδ
  · let b : ContDiffBump (δ / 2 : ℝ) :=
      { rIn := δ / 4, rOut := δ / 2, rIn_pos := by linarith, rIn_lt_rOut := by linarith }
    have hz : ∫ τ in (0 : ℝ)..s, b τ = 0 := by
      rw [intervalIntegral.integral_symm, neg_eq_zero,
        show ∫ τ in s..(0 : ℝ), (b τ : ℝ) = ∫ _ in s..(0 : ℝ), (0 : ℝ) from
          intervalIntegral.integral_congr fun τ hτ ↦ by
            rw [Set.uIcc_of_le hs] at hτ; refine b.zero_of_le_dist ?_
            rw [Real.dist_eq]; change δ / 2 ≤ |τ - δ / 2|
            rw [abs_of_neg (by linarith [hτ.2])]; linarith [hτ.2],
        intervalIntegral.integral_zero]
    change (∫ τ in (0 : ℝ)..δ, b τ)⁻¹ * ∫ τ in (0 : ℝ)..s, b τ = 0; rw [hz, mul_zero]
  · rfl

/-- For $\delta > 0$, `smoothBlendingWindow δ` equals $1$ identically on $[\delta, \infty)$. -/
theorem smoothBlendingWindow_of_ge {δ : ℝ} (hδ : 0 < δ) {s : ℝ} (hs : δ ≤ s) :
    smoothBlendingWindow δ s = 1 := by
  let b : ContDiffBump (δ / 2 : ℝ) :=
    { rIn := δ / 4, rOut := δ / 2, rIn_pos := by linarith, rIn_lt_rOut := by linarith }
  have hpos : 0 < ∫ τ in (0 : ℝ)..δ, b τ := by
    have hsub := intervalIntegral.integral_mono_interval (a := δ / 4) (b := 3 * δ / 4) (c := 0)
      (d := δ) (by linarith) (by linarith) (by linarith) (ae_of_all _ fun τ ↦ b.nonneg' τ)
      (b.continuous.intervalIntegrable (μ := volume) 0 δ)
    have hone : ∫ τ in (δ / 4)..(3 * δ / 4), (b τ : ℝ) = δ / 2 := by
      rw [show ∫ τ in (δ / 4)..(3 * δ / 4), (b τ : ℝ) = ∫ _ in (δ / 4)..(3 * δ / 4), (1 : ℝ) from
        intervalIntegral.integral_congr fun τ hτ ↦ by
          rw [Set.uIcc_of_le (by linarith : δ / 4 ≤ 3 * δ / 4)] at hτ
          refine b.one_of_mem_closedBall ?_
          rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
          change -(δ / 4) ≤ τ - δ / 2 ∧ τ - δ / 2 ≤ δ / 4
          exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩,
        intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
    linarith
  have htail : ∫ τ in δ..s, (b τ : ℝ) = 0 := by
    rw [show ∫ τ in δ..s, (b τ : ℝ) = ∫ _ in δ..s, (0 : ℝ) from
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [Set.uIcc_of_le hs] at hτ; refine b.zero_of_le_dist ?_
        rw [Real.dist_eq]; change δ / 2 ≤ |τ - δ / 2|
        rw [abs_of_nonneg (by linarith [hτ.1])]; linarith [hτ.1],
      intervalIntegral.integral_zero]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (b.continuous.intervalIntegrable 0 δ) (b.continuous.intervalIntegrable δ s)
  have heq : ∫ τ in (0 : ℝ)..s, (b τ : ℝ) = ∫ τ in (0 : ℝ)..δ, b τ := by linarith
  rw [smoothBlendingWindow_def]; split_ifs
  change (∫ τ in (0 : ℝ)..δ, b τ)⁻¹ * ∫ τ in (0 : ℝ)..s, b τ = 1
  rw [heq, inv_mul_cancel₀ hpos.ne']

/-- **Non-vacuity witness for smooth-window 3D trapezoidal exactness.** -/
theorem exists_smoothWindow_pointwise_tsum_witness :
    ∃ (δ A dk : ℝ) (φ_smooth : ℝ → ℝ) (σ : Fin 1 → ℝ → ℝ),
      0 < δ ∧ 0 < A ∧ truncationHorizon δ ≤ A ∧ 0 < dk ∧ dk ≤ 2 * Real.pi / (A + 2) ∧
      ContDiff ℝ ∞ φ_smooth ∧ (∀ s ≤ 0, φ_smooth s = 0) ∧ (∀ s ≥ δ, φ_smooth s = 1) ∧
      (∀ j : Fin 1, ContDiff ℝ ∞ (σ j)) ∧ (∀ j : Fin 1, ∀ s ≤ 0, σ j s = 0) ∧
      (∀ x ∈ compBox,
        ((dk / (2 * Real.pi) : ℝ) : ℂ) ^ 3 *
          (∑' n : Fin 3 → ℤ,
            historyFourierCoeff φ_smooth A 1 (fun _ ↦ (0 : Space3)) σ (freqGridPoint dk n) 3 *
              Complex.exp (-Complex.I * (⟪freqGridPoint dk n, x⟫_ℝ : ℂ))) =
          (historyPotential φ_smooth A 1 (fun _ ↦ (0 : Space3)) σ x 3 : ℂ)) ∧
      (∃ x ∈ compBox,
        historyPotential φ_smooth A 1 (fun _ ↦ (0 : Space3)) σ x 3 = 1 / (4 * Real.pi)) := by
  let δ : ℝ := 1 / 2
  have hδ : 0 < δ := by norm_num [δ]
  let A : ℝ := truncationHorizon δ
  have hA : 0 < A := by
    dsimp only [A]; rw [truncationHorizon_def]
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  let dk : ℝ := 2 * Real.pi / (A + 2)
  have hdk_pos : 0 < dk := div_pos Real.two_pi_pos (by linarith)
  let φ_smooth : ℝ → ℝ := smoothBlendingWindow δ
  let sbump : ContDiffBump (2 : ℝ) :=
    { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let σ : Fin 1 → ℝ → ℝ := fun _ ↦ sbump
  have hσ_causal : ∀ j : Fin 1, ∀ s ≤ 0, σ j s = 0 := fun _ s hs ↦ by
    refine sbump.zero_of_le_dist ?_
    rw [Real.dist_eq]; change (1 : ℝ) ≤ |s - 2|; rw [abs_of_neg (by linarith)]; linarith
  let x₁ : Space3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦ if i = 0 then 1 else 0
  have hx₁_box : x₁ ∈ compBox := by
    rw [mem_compBox_iff]; intro i
    change (if i = 0 then (1 : ℝ) else 0) ∈ Set.Icc (-1 : ℝ) 1
    split_ifs <;> constructor <;> norm_num
  have hx₁_norm : ‖x₁‖ = 1 := by
    have hsq : ‖x₁‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      change (if (0 : Fin 3) = 0 then (1 : ℝ) else 0) ^ 2 +
        (if (1 : Fin 3) = 0 then (1 : ℝ) else 0) ^ 2 +
        (if (2 : Fin 3) = 0 then (1 : ℝ) else 0) ^ 2 = 1 ^ 2
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg x₁) zero_le_one).mp hsq
  have hx₁_val : historyPotential φ_smooth A 1 (fun _ ↦ (0 : Space3)) σ x₁ 3 =
      1 / (4 * Real.pi) := by
    rw [historyPotential_def, Fin.sum_univ_one]; simp only [sub_zero, hx₁_norm]
    have hσ2 : σ 0 (3 - 1) = 1 := by
      refine sbump.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, Real.dist_eq]; change |(3 - 1 : ℝ) - 2| ≤ 1 / 2; norm_num
    have hφ1 : φ_smooth 1 = 1 := smoothBlendingWindow_of_ge hδ (by norm_num [δ])
    have hφA : φ_smooth (A - 1) = 1 := by
      refine smoothBlendingWindow_of_ge hδ ?_
      dsimp only [A]; rw [truncationHorizon_def]
      have hsqrt : 1 ≤ Real.sqrt 3 := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num)
      linarith [show δ = 1 / 2 from rfl]
    rw [hσ2, historyKernelRatio_of_ne_zero φ_smooth A one_ne_zero, hφ1, hφA]; ring
  have hle3 : (3 : ℕ∞ω) ≤ WithTop.some (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤)
  refine ⟨δ, A, dk, φ_smooth, σ, hδ, hA, le_rfl, hdk_pos, le_rfl,
    contDiff_smoothBlendingWindow δ,
    fun _ hs ↦ smoothBlendingWindow_of_nonpos δ hs,
    fun _ hs ↦ smoothBlendingWindow_of_ge hδ hs,
    fun _ ↦ sbump.contDiff,
    hσ_causal,
    fun x hx ↦ tsum_historyFourierSeries_eq_of_contDiff_three hA hdk_pos le_rfl
      ((contDiff_smoothBlendingWindow δ).of_le hle3)
      (fun _ hs ↦ smoothBlendingWindow_of_nonpos δ hs) (fun _ ↦ zero_mem_compBox)
      (fun _ ↦ sbump.contDiff.of_le hle3) hx 3,
    ⟨x₁, hx₁_box, hx₁_val⟩⟩

end Papers.arxiv_2511_20824
