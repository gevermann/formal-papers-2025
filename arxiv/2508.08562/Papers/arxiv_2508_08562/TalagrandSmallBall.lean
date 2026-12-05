module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carfagnini, "A note on small
   probabilities for spherical random fields at a critical regime", arXiv:2508.08562 (v1),
   https://arxiv.org/abs/2508.08562. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.AndersonSidak
public import PaperLib.Probability.Concentration.GaussianSmallBall
public import PaperLib.Probability.EmpiricalProcess.Chaining
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Talagrand's Small-Ball and Diameter Bounds for Centered Gaussian Processes

Formalizes Section 2.1 Lemma 2.1 (`\label{lemma.talagrand}`, `Final_Paper.tex:144-158`) with
uniform $k(a_1, a_2)$ and Talagrand's diameter tail bound (`\eqref{lemma.talagrand.diameter}`).

## Main declarations

* `Papers.arxiv_2508_08562.lemma_talagrand_smallBall`: Talagrand's small-ball lower bound.
* `Papers.arxiv_2508_08562.lemma_talagrand_diameter`: Talagrand--Dudley diameter tail bound.

## Source correspondence

* `Final_Paper.tex:144-158`: `\label{lemma.talagrand}`
  (`lemma_talagrand_smallBall`), `\eqref{lemma.talagrand.diameter}` (`lemma_talagrand_diameter`).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal Pointwise RealInnerProductSpace
open scoped Topology

namespace Papers.arxiv_2508_08562

private lemma gaussianReal_Icc_real_eq_integral {μ a b : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hab : a ≤ b) :
    (gaussianReal μ v).real (Set.Icc a b) = ∫ x in a..b, gaussianPDFReal μ v x := by
  rw [Measure.real, gaussianReal_apply_eq_integral μ hv,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
      fun x _ ↦ gaussianPDFReal_nonneg μ v x),
    ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hab]

private lemma small_ball_gaussianReal_zero_one_lower {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (2 / √(2 * π)) * Real.exp (-1 / 2) * t ≤ (gaussianReal 0 1).real {x : ℝ | |x| ≤ t} := by
  rw [show {x : ℝ | |x| ≤ t} = Set.Icc (-t) t by ext x; simp [abs_le],
    gaussianReal_Icc_real_eq_integral one_ne_zero (by linarith),
    show (2 / √(2 * π)) * Real.exp (-1 / 2) * t =
      ∫ _ in (-t)..t, (√(2 * π))⁻¹ * Real.exp (-1 / 2) by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
  refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
    (integrable_gaussianPDFReal 0 1).intervalIntegrable fun x hx ↦ ?_
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2, ht1]))
    (by positivity)

private lemma large_ball_gaussianReal_zero_one_lower {t : ℝ} (ht : 0 ≤ t) :
    1 - 2 * Real.exp (-t ^ 2 / 2) ≤ (gaussianReal 0 1).real {x : ℝ | |x| ≤ t} := by
  have hsubg : HasSubgaussianMGF (id : ℝ → ℝ) 1 (gaussianReal 0 1) :=
    ⟨fun s ↦ integrable_exp_mul_gaussianReal s, fun s ↦ by rw [mgf_id_gaussianReal]; simp⟩
  have h1 : (gaussianReal 0 1).real {x : ℝ | t ≤ id x} ≤ Real.exp (-t ^ 2 / 2) := by
    simpa using hsubg.measure_ge_le ht
  have h2 : (gaussianReal 0 1).real {x : ℝ | t ≤ (-id) x} ≤ Real.exp (-t ^ 2 / 2) := by
    simpa using hsubg.neg.measure_ge_le ht
  have htail : (gaussianReal 0 1).real {x : ℝ | t < |x|} ≤ 2 * Real.exp (-t ^ 2 / 2) :=
    (measureReal_mono (s₁ := {x : ℝ | t < |x|})
      (s₂ := {x : ℝ | t ≤ id x} ∪ {x : ℝ | t ≤ (-id) x})
      fun x (hx : t < |x|) ↦ (lt_abs.mp hx).imp (fun h : t < x ↦ h.le)
        fun h : t < -x ↦ by change t ≤ -x; linarith).trans
      ((measureReal_union_le _ _).trans (by linarith))
  have hsum := measureReal_add_measureReal_compl (μ := gaussianReal 0 1)
    (s := {x : ℝ | |x| ≤ t}) (measurableSet_le continuous_abs.measurable measurable_const)
  rw [probReal_univ, show {x : ℝ | |x| ≤ t}ᶜ = {x : ℝ | t < |x|} by ext x; simp [not_le]] at hsum
  linarith

private lemma neg_log_one_sub_le_two_mul {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ 2 * x := by
  have hpos : 0 < 1 - x := by linarith
  have hinv : (1 - x)⁻¹ ≤ 1 + 2 * x := by rw [inv_eq_one_div, div_le_iff₀ hpos]; nlinarith
  rw [neg_le]
  exact ((by linarith : -(2 * x) ≤ 1 - (1 - x)⁻¹)).trans (Real.one_sub_inv_le_log_of_pos hpos)

private lemma gaussianReal_abs_le_of_var_le {v : ℝ≥0} {σ c : ℝ} (hσ : 0 < σ)
    (hv : (v : ℝ) ≤ σ ^ 2) (hc : 0 ≤ c) :
    (gaussianReal 0 1).real {x : ℝ | |x| ≤ c / σ} ≤
      (gaussianReal 0 v).real {x : ℝ | |x| ≤ c} := by
  by_cases hv0 : v = 0
  · subst hv0; rw [gaussianReal_zero_var]; simp only [Measure.real_def]
    rw [Measure.dirac_apply' 0 (measurableSet_le continuous_abs.measurable measurable_const)]
    simp only [Set.mem_ofPred_eq, abs_zero, hc, Set.indicator_of_mem, Pi.one_apply,
      ENNReal.toReal_one]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  · let s := √(v : ℝ)
    have hsp : 0 < s := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv0))
    have hmp : (gaussianReal 0 1).map (fun x ↦ s * x) = gaussianReal 0 v := by
      simpa [s, Real.sq_sqrt (NNReal.coe_nonneg v)] using
        gaussianReal_map_const_mul (μ := 0) (v := 1) s
    rw [← hmp]; simp only [Measure.real_def]
    rw [Measure.map_apply (measurable_const_mul s)
      (measurableSet_le continuous_abs.measurable measurable_const)]
    refine measureReal_mono fun x (hx : |x| ≤ c / σ) ↦ ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, abs_mul, abs_of_pos hsp]
    exact (le_div_iff₀' hsp).mp (hx.trans
      (div_le_div_of_nonneg_left hc hsp (Real.sqrt_le_iff.mpr ⟨hσ.le, hv⟩)))

private lemma coveringNumber_ne_top_of_totallyBounded {K : Type*} [PseudoMetricSpace K]
    {S : Set K} (hStb : TotallyBounded S) {r : ℝ≥0} (hr : 0 < r) :
    Metric.coveringNumber r S ≠ ⊤ := by
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.mp hStb ((r / 2 : ℝ≥0) : ℝ) (by positivity)
  have hcov : Metric.IsCover (r / 2) S t := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht_cov hx)
    refine ⟨y, hy, ?_⟩; change edist x y ≤ ((r / 2 : ℝ≥0) : ℝ≥0∞)
    rw [edist_dist, ENNReal.ofReal_le_coe]; exact (Metric.mem_ball.mp hxy).le
  rw [show r = 2 * (r / 2) by ring]
  exact ne_top_of_lt (((Metric.coveringNumber_two_mul_le_externalCoveringNumber (r / 2) S).trans
    hcov.externalCoveringNumber_le_encard).trans_lt ht_fin.encard_lt_top)

private lemma coveringNumber_toNat_pos {K : Type*} [PseudoMetricSpace K] {S : Set K}
    (hStb : TotallyBounded S) (hSne : S.Nonempty) {r : ℝ} (hr : 0 < r) :
    1 ≤ (Metric.coveringNumber (Real.toNNReal r) S).toNat := by
  rcases eq_or_ne (Metric.coveringNumber (Real.toNNReal r) S) 0 with h0 | hne
  · exact absurd h0 (Metric.coveringNumber_pos_iff.mpr hSne).ne'
  · exact Nat.one_le_iff_ne_zero.mpr fun hto ↦ hne ((ENat.toNat_eq_zero.mp hto).resolve_right
      (coveringNumber_ne_top_of_totallyBounded hStb (Real.toNNReal_pos.mpr hr)))

private lemma measurable_toLp_pi {ι Ω : Type*} [MeasurableSpace Ω] {f : ι → Ω → ℝ}
    (hf : ∀ i, Measurable (f i)) : Measurable (fun ω ↦ WithLp.toLp 2 (fun i : ι ↦ f i ω)) :=
  (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr hf)

private lemma multivariateGaussian_linear_increments {K Ω : Type*} [PseudoMetricSpace K]
    [MeasurableSpace Ω] {P : Measure Ω}
    {X : K → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t))
    (hX_gauss : ∀ (F : Finset K) [DecidableEq F], ∃ S : Matrix F F ℝ,
      P.map (fun ω ↦ WithLp.toLp 2 (fun i : F ↦ X i.1 ω)) = multivariateGaussian 0 S)
    (hX_dist : ∀ s t : K, ∫ ω, (X s ω - X t ω) ^ 2 ∂P ≤ dist s t ^ 2)
    {m : ℕ} (a b : Fin m → K) :
    ∃ S : Matrix (Fin m) (Fin m) ℝ, S.PosSemidef ∧
      P.map (fun ω ↦ WithLp.toLp 2 (fun i : Fin m ↦ X (a i) ω - X (b i) ω)) =
      multivariateGaussian 0 S ∧ ∀ i : Fin m, (S i i : ℝ) ≤ dist (a i) (b i) ^ 2 := by
  classical
  let V := Finset.univ.image a ∪ Finset.univ.image b; obtain ⟨SV, hSV⟩ := hX_gauss V
  let L : Matrix (Fin m) V ℝ := fun i v ↦
    (if v.1 = a i then (1 : ℝ) else 0) - (if v.1 = b i then (1 : ℝ) else 0)
  have hcomp : (fun ω ↦ WithLp.toLp 2 (fun i : Fin m ↦ X (a i) ω - X (b i) ω)) =
      L.toEuclideanLin ∘ (fun ω ↦ WithLp.toLp 2 (fun v : V ↦ X v.1 ω)) := by
    funext ω; ext i; change X (a i) ω - X (b i) ω = (L *ᵥ (fun v : V ↦ X v.1 ω)) i
    simp only [L, Matrix.mulVec, dotProduct, sub_mul, ite_mul, zero_mul, one_mul,
      Finset.sum_sub_distrib]
    have hsum (z : K) (hz : z ∈ V) :
        (∑ x : V, if (x : K) = z then X x.1 ω else 0) = X z ω := by
      simpa [Subtype.ext_iff] using
        Finset.sum_ite_eq' Finset.univ (⟨z, hz⟩ : V) (fun x : V ↦ X x.1 ω)
    rw [hsum (a i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))),
      hsum (b i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))]
  have hL_meas : Measurable L.toEuclideanLin :=
    (LinearMap.continuous_of_finiteDimensional L.toEuclideanLin).measurable
  have hV_meas : Measurable (fun ω ↦ WithLp.toLp 2 (fun v : V ↦ X v.1 ω)) :=
    measurable_toLp_pi fun v ↦ hX_meas v.1
  by_cases hSV_psd : SV.PosSemidef; swap
  · refine ⟨0, Matrix.PosSemidef.zero, ?_, fun _ ↦ by simp⟩
    rw [multivariateGaussian_of_not_posSemidef 0 hSV_psd] at hSV
    rw [show multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) 0 = Measure.dirac 0 by
      simp [multivariateGaussian], hcomp, ← Measure.map_map hL_meas hV_meas, hSV]
    ext s hs; rw [Measure.map_apply hL_meas hs, Measure.dirac_apply' _ (hL_meas hs),
      Measure.dirac_apply' _ hs, Set.indicator_apply, Set.indicator_apply, Set.mem_preimage,
      map_zero]; rfl
  · let Se := L * SV * L.transpose
    have hSe_psd : Se.PosSemidef := by
      simpa [Se, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hSV_psd.mul_mul_conjTranspose_same L
    have hmap_e : P.map (fun ω ↦ WithLp.toLp 2 (fun j : Fin m ↦ X (a j) ω - X (b j) ω)) =
        multivariateGaussian 0 Se := by
      have haff := TauCeti.Probability.map_affine_multivariateGaussian 0 hSV_psd L 0
      simp only [add_zero, map_zero] at haff
      rw [hcomp, ← Measure.map_map hL_meas hV_meas, hSV, haff]
    refine ⟨Se, hSe_psd, hmap_e, fun i ↦ ?_⟩
    have heval_i :
        P.map (fun ω ↦ X (a i) ω - X (b i) ω) = gaussianReal 0 (Se i i).toNNReal := by
      have hmp := (measurePreserving_eval_multivariateGaussian (μ := 0) hSe_psd (i := i)).map_eq
      change Measure.map (fun x : EuclideanSpace ℝ (Fin m) ↦ x i)
        (multivariateGaussian 0 Se) = _ at hmp
      simp only [PiLp.zero_apply] at hmp
      rw [← hmp, ← hmap_e, Measure.map_map
        (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).measurable
        (measurable_toLp_pi (f := fun j ω ↦ X (a j) ω - X (b j) ω)
          fun j ↦ (hX_meas (a j)).sub (hX_meas (b j)))]; rfl
    have hvar_g : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (Se i i).toNNReal = (Se i i).toNNReal := by
      have hv := variance_id_gaussianReal (μ := 0) (v := (Se i i).toNNReal)
      rw [variance_eq_integral aemeasurable_id] at hv; simpa [integral_id_gaussianReal] using hv
    rw [← Real.coe_toNNReal (Se i i) hSe_psd.diag_nonneg, ← hvar_g, ← heval_i]
    exact (integral_map (μ := P) ((hX_meas (a i)).sub (hX_meas (b i))).aemeasurable
      (f := fun y : ℝ ↦ y ^ 2)
      (by fun_prop : Continuous fun y : ℝ ↦ y ^ 2).aestronglyMeasurable).le.trans
      (hX_dist (a i) (b i))

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, r ^ j ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [geom_sum_eq hr1.ne, show (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) by
    rw [← neg_div_neg_eq]; ring, inv_eq_one_div, div_le_div_iff_of_pos_right h1r]
  linarith [pow_nonneg hr0 N]

private lemma arith_geom_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, (j : ℝ) * r ^ j ≤ r * ((1 - r)⁻¹) ^ 2 := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hdiff_eq : (1 - r) * (∑ j ∈ Finset.range N, (j : ℝ) * r ^ j) =
      r * (∑ j ∈ Finset.range N, r ^ j) - (N : ℝ) * r ^ N := by
    induction N with | zero => simp | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ, mul_add, mul_add, ih,
      pow_succ]; ring
  rw [show r * ((1 - r)⁻¹) ^ 2 = (1 - r)⁻¹ * (r * (1 - r)⁻¹) by ring,
    ← div_eq_inv_mul, le_div_iff₀ h1r, mul_comm]
  exact (by linarith [mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hr0 N)] :
    (1 - r) * ∑ j ∈ Finset.range N, (j : ℝ) * r ^ j ≤ r * ∑ j ∈ Finset.range N, r ^ j).trans
    (mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hr0 hr1 N) hr0)

private lemma down_tail_log_le {a₂ : ℝ} (ha₂ : 1 < a₂) {K₁ k : ℕ}
    (hK₁_20 : 20 ≤ K₁) (hK₁_log : 4000 * max 0 (Real.log (2 * a₂)) ≤ (K₁ : ℝ))
    (hk : K₁ ≤ k) {t : ℝ} (ht : (3 / 80 : ℝ) * (3 / 2 : ℝ) ^ k ≤ t) :
    -Real.log ((gaussianReal 0 1).real {x : ℝ | |x| ≤ t}) ≤ ((2 * a₂) ^ k)⁻¹ := by
  have hpow_ge : (4 : ℝ) * k ≤ (3 / 2 : ℝ) ^ k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 10 ≤ k by omega)
    have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 2) m; norm_num at h1
    rw [pow_add, Nat.cast_add, Nat.cast_ofNat]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) m,
      (by norm_num : (57 : ℝ) ≤ (3 / 2 : ℝ) ^ 10)]
  have htsq : 2 + (k : ℝ) * max 0 (Real.log (2 * a₂)) ≤ t ^ 2 / 2 := by
    have hk_real : (20 : ℝ) ≤ k := by exact_mod_cast (hK₁_20.trans hk)
    have hK_real : (K₁ : ℝ) ≤ k := by exact_mod_cast hk
    have hK20_real : (20 : ℝ) ≤ K₁ := by exact_mod_cast hK₁_20
    have hsq1 : ((3 / 20 : ℝ) * k) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith [le_max_left (0 : ℝ) (Real.log (2 * a₂))]
  let x_k := 2 * Real.exp (-t ^ 2 / 2)
  have hexp2 : 2 * Real.exp (-2) ≤ 1 / 2 := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hexp_t : Real.exp (-t ^ 2 / 2) ≤
      Real.exp (-(2 + (k : ℝ) * max 0 (Real.log (2 * a₂)))) := Real.exp_le_exp.mpr (by linarith)
  have hx_le_pow : x_k ≤ (1 / 2) * ((2 * a₂) ^ k)⁻¹ := by
    rw [← Real.exp_log (by linarith : 0 < 2 * a₂), ← Real.exp_nat_mul, ← Real.exp_neg]
    refine (mul_le_mul_of_nonneg_left hexp_t zero_le_two).trans ?_
    rw [show -(2 + (k : ℝ) * max 0 (Real.log (2 * a₂))) =
      -2 + -((k : ℝ) * max 0 (Real.log (2 * a₂))) by ring, Real.exp_add, ← mul_assoc]
    exact mul_le_mul hexp2
      (Real.exp_le_exp.mpr (by nlinarith [le_max_right (0 : ℝ) (Real.log (2 * a₂))]))
      (Real.exp_nonneg _) (by norm_num)
  have hx_le_half : x_k ≤ 1 / 2 := hx_le_pow.trans (mul_le_of_le_one_right (by norm_num)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))))
  have hp_ge := large_ball_gaussianReal_zero_one_lower
    ((by positivity : (0 : ℝ) ≤ (3 / 80) * (3 / 2) ^ k).trans ht)
  exact (neg_le_neg (Real.log_le_log (by linarith) hp_ge)).trans
    ((neg_log_one_sub_le_two_mul (by dsimp [x_k]; positivity) hx_le_half).trans (by linarith))

private lemma leaf_edge_neg_log_le {n : ℕ} (hn : 1 ≤ n) {M : ℕ}
    (hM : 32 * (n : ℝ) * √(2 * Real.log (4 * (n : ℝ) + 4)) ≤ (2 : ℝ) ^ M)
    {r_term p : ℝ} (hratio : r_term = (2 : ℝ) ^ M / (16 * (n : ℝ)))
    (hp_std : (gaussianReal 0 1).real {x | |x| ≤ r_term} ≤ p) :
    -Real.log p ≤ (n : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h4_pos : 0 < 4 * (n : ℝ) + 4 := by linarith
  have ht_ge : 2 * √(2 * Real.log (4 * (n : ℝ) + 4)) ≤ r_term := by
    rw [hratio, le_div_iff₀ (by positivity)]; linarith
  have htsq : Real.log (4 * (n : ℝ) + 4) ≤ r_term ^ 2 / 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) ht_ge 2
    rw [mul_pow, Real.sq_sqrt (mul_pos zero_lt_two (Real.log_pos (by linarith))).le] at hsq
    nlinarith [show 8 * Real.log (4 * (n : ℝ) + 4) ≤ r_term ^ 2 by linarith,
      Real.log_pos (by linarith : (1 : ℝ) < 4 * (n : ℝ) + 4)]
  let x_term := 2 * Real.exp (-r_term ^ 2 / 2)
  have hexp_r : Real.exp (-r_term ^ 2 / 2) ≤ Real.exp (-Real.log (4 * (n : ℝ) + 4)) :=
    Real.exp_le_exp.mpr (by linarith [htsq])
  have hx_le : x_term ≤ (2 * (n : ℝ))⁻¹ := by
    refine (mul_le_mul_of_nonneg_left hexp_r zero_le_two).trans ?_
    rw [Real.exp_neg, Real.exp_log h4_pos, ← div_eq_mul_inv, ← one_div,
      div_le_div_iff₀ h4_pos (mul_pos zero_lt_two hn_pos)]; linarith
  have hx_half : x_term ≤ 1 / 2 := hx_le.trans (by
    rw [← one_div, one_div_le_one_div (mul_pos zero_lt_two hn_pos) zero_lt_two]; linarith)
  have hp_ge := (large_ball_gaussianReal_zero_one_lower (t := r_term)
    (by rw [hratio]; positivity)).trans hp_std
  have h2eq : 2 * (2 * (n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by field_simp
  exact (neg_le_neg (Real.log_le_log (by linarith) hp_ge)).trans
    ((neg_log_one_sub_le_two_mul (by dsimp [x_term]; positivity) hx_half).trans (by linarith))

private lemma talagrand_chain_reach {K Ω : Type*} {X : K → Ω → ℝ} {u : ℝ} (hu0 : 0 < u)
    {F₀ : Finset K} (hF₀_ne : F₀.Nonempty) (J M : ℕ) (net : ℝ → Finset K)
    (v₀ : net (2 ^ J * u))
    (π_up : ∀ j : Fin J, net (2 ^ (j : ℕ) * u) → K)
    (hπ_up : ∀ (j : Fin J) (v : net (2 ^ (j : ℕ) * u)),
      π_up j v ∈ net (2 ^ ((j : ℕ) + 1) * u))
    (π_dn : ∀ k : Fin M, net (u / 2 ^ ((k : ℕ) + 1)) → K)
    (hπ_dn : ∀ (k : Fin M) (v : net (u / 2 ^ ((k : ℕ) + 1))),
      π_dn k v ∈ net (u / 2 ^ (k : ℕ)))
    (q : F₀ → K) (hq : ∀ s : F₀, q s ∈ net (u / 2 ^ M)) {ω : Ω}
    (hω_up : ∀ (j : Fin J) (v : net (2 ^ (j : ℕ) * u)),
      |X v.1 ω - X (π_up j v) ω| ≤ (1 / 20) * (3 / 4 : ℝ) ^ (j : ℕ) * u)
    (hω_rt : ∀ v : net (2 ^ J * u), |X v.1 ω - X v₀.1 ω| ≤ (1 / 20) * (3 / 4 : ℝ) ^ J * u)
    (hω_dn : ∀ (k : Fin M) (v : net (u / 2 ^ ((k : ℕ) + 1))),
      |X v.1 ω - X (π_dn k v) ω| ≤ (1 / 20) * (3 / 4 : ℝ) ^ ((k : ℕ) + 1) * u)
    (hω_tm : ∀ s : F₀, |X s.1 ω - X (q s) ω| ≤ u / (16 * (F₀.card : ℝ)))
    (s : K) (hs : s ∈ F₀) : |X s ω - X v₀.1 ω| ≤ u / 2 := by
  let w_dn : ∀ d : ℕ, {x : K // d ≤ M → x ∈ net (u / 2 ^ (M - d))} := Nat.rec
    ⟨q ⟨s, hs⟩, fun _ ↦ by rw [Nat.sub_zero]; exact hq ⟨s, hs⟩⟩
    fun d prev ↦ if h : d < M then ⟨π_dn ⟨M - (d + 1), by omega⟩ ⟨prev.1, by
      rw [show (M - (d + 1)) + 1 = M - d by omega]; exact prev.2 h.le⟩,
      fun _ ↦ hπ_dn ⟨M - (d + 1), by omega⟩ _⟩
    else ⟨prev.1, fun hd ↦ absurd hd (not_le.mpr (lt_of_not_ge h))⟩
  let w_up : ∀ j : ℕ, {x : K // j ≤ J → x ∈ net (2 ^ j * u)} := Nat.rec
    ⟨(w_dn M).1, fun _ ↦ by simpa using (w_dn M).2 le_rfl⟩
    fun j prev ↦ if h : j < J then ⟨π_up ⟨j, h⟩ ⟨prev.1, prev.2 h.le⟩, fun _ ↦ hπ_up ⟨j, h⟩ _⟩
    else ⟨prev.1, fun hj ↦ absurd hj (not_le.mpr (lt_of_not_ge h))⟩
  have hdn_chain (d : ℕ) (hd : d ≤ M) : |X (w_dn 0).1 ω - X (w_dn d).1 ω| ≤
      ∑ i ∈ Finset.range d, (1 / 20) * (3 / 4 : ℝ) ^ ((M - (i + 1)) + 1) * u := by
    induction d with | zero => simp | succ m ihm =>
    have hm : m ≤ M := Nat.le_of_succ_le hd; have hlt : m < M := Nat.lt_of_succ_le hd
    let v_prev : net (u / 2 ^ ((M - (m + 1)) + 1)) := ⟨(w_dn m).1, by
      have hpow : M - m = (M - (m + 1)) + 1 := by omega
      exact hpow ▸ (w_dn m).2 hm⟩
    have hedge := hω_dn ⟨M - (m + 1), by omega⟩ v_prev
    rw [show (w_dn (m + 1)).1 = π_dn ⟨M - (m + 1), by omega⟩ v_prev by
      simp only [w_dn, dite_eq_left hlt, v_prev], Finset.sum_range_succ]
    exact (abs_sub_le _ (X (w_dn m).1 ω) _).trans (add_le_add (ihm hm) hedge)
  have hup_chain (j : ℕ) (hj : j ≤ J) : |X (w_up j).1 ω - X (w_up 0).1 ω| ≤
      ∑ i ∈ Finset.range j, (1 / 20) * (3 / 4 : ℝ) ^ i * u := by
    induction j with | zero => simp | succ m ihm =>
    have hm : m ≤ J := Nat.le_of_succ_le hj; have hlt : m < J := Nat.lt_of_succ_le hj
    let v_prev : net (2 ^ m * u) := ⟨(w_up m).1, (w_up m).2 hm⟩
    have hedge := hω_up ⟨m, hlt⟩ v_prev
    rw [abs_sub_comm (X (w_up m).1 ω) (X (π_up ⟨m, hlt⟩ v_prev) ω)] at hedge
    rw [show (w_up (m + 1)).1 = π_up ⟨m, hlt⟩ v_prev by
      simp only [w_up, dite_eq_left hlt, v_prev], Finset.sum_range_succ]
    exact (abs_sub_le _ (X (w_up m).1 ω) _).trans
      ((add_le_add hedge (ihm hm)).trans_eq (add_comm _ _))
  have hsum_dn :
      ∑ i ∈ Finset.range M, (1 / 20) * (3 / 4 : ℝ) ^ ((M - (i + 1)) + 1) * u ≤ 3 / 20 * u := by
    rw [show (∑ i ∈ Finset.range M, (1 / 20) * (3 / 4 : ℝ) ^ ((M - (i + 1)) + 1) * u) =
      (3 / 80 * u) * ∑ i ∈ Finset.range M, (3 / 4 : ℝ) ^ i by
        rw [Finset.mul_sum]; exact Finset.sum_bij (fun i _ ↦ M - (i + 1))
          (fun _ hi ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
          (fun _ hi₁ _ hi₂ _ ↦ by
            have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega)
          (fun j hj ↦ ⟨M - (j + 1), Finset.mem_range.mpr (by
            have := Finset.mem_range.mp hj; omega), by have := Finset.mem_range.mp hj; omega⟩)
          (fun i hi ↦ by have := Finset.mem_range.mp hi; rw [pow_succ]; ring)]
    have hg := geom_sum_le_inv_one_sub (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num) M
    norm_num at hg; nlinarith
  have hsum_up : ∑ i ∈ Finset.range J, (1 / 20) * (3 / 4 : ℝ) ^ i * u ≤ 4 / 20 * u := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hg := geom_sum_le_inv_one_sub (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num) J
    norm_num at hg; nlinarith
  have hterm : |X s ω - X (w_dn 0).1 ω| ≤ 1 / 16 * u :=
    (hω_tm ⟨s, hs⟩).trans ((div_le_iff₀ (by positivity)).mpr (by
      have : (1 : ℝ) ≤ F₀.card := Nat.one_le_cast.mpr hF₀_ne.card_pos; nlinarith))
  have hroot : |X (w_up J).1 ω - X v₀.1 ω| ≤ 1 / 20 * u := by
    have h0 := hω_rt ⟨(w_up J).1, (w_up J).2 le_rfl⟩
    nlinarith [pow_le_one₀ (n := J) (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)]
  have htri1 := abs_sub_le (X s ω) (X (w_dn 0).1 ω) (X v₀.1 ω)
  have htri2 := abs_sub_le (X (w_dn 0).1 ω) (X (w_dn M).1 ω) (X v₀.1 ω)
  have htri3 := abs_sub_le (X (w_up 0).1 ω) (X (w_up J).1 ω) (X v₀.1 ω)
  rw [show (w_up 0).1 = (w_dn M).1 from rfl, abs_sub_comm (X (w_dn M).1 ω) (X (w_up J).1 ω)]
    at htri3
  have hdn_le := (hdn_chain M le_rfl).trans hsum_dn
  have hup_le := (hup_chain J le_rfl).trans hsum_up
  rw [show (w_up 0).1 = (w_dn M).1 from rfl] at hup_le; linarith

private lemma forall_finset_le_of_countable
    {T Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : T → Ω → ℝ} (hZ_meas : ∀ t, Measurable (Z t))
    {D₀ : Set T} (hD₀ : D₀.Countable) (u : ℝ) {c : ℝ}
    (hfin : ∀ F : Finset T, (F : Set T) ⊆ D₀ →
      c ≤ P.real {ω | ∀ s ∈ F, ∀ t ∈ F, |Z t ω - Z s ω| ≤ u}) :
    c ≤ P.real {ω | ∀ s ∈ D₀, ∀ t ∈ D₀, |Z t ω - Z s ω| ≤ u} := by
  classical
  rcases D₀.eq_empty_or_nonempty with rfl | hD₀_ne
  · simpa using hfin ∅ (by simp)
  obtain ⟨f, hf_eq⟩ := hD₀.exists_eq_range hD₀_ne
  let F : ℕ → Finset T := fun n ↦ (Finset.range (n + 1)).image f
  let A : ℕ → Set Ω := fun n ↦ {ω | ∀ s ∈ F n, ∀ t ∈ F n, |Z t ω - Z s ω| ≤ u}
  have hA_meas (n : ℕ) : MeasurableSet (A n) := by
    rw [show A n = ⋂ s ∈ F n, ⋂ t ∈ F n, {ω | |Z t ω - Z s ω| ≤ u} by ext ω; simp [A]]
    exact MeasurableSet.biInter (F n).countable_toSet fun s _ ↦
      MeasurableSet.biInter (F n).countable_toSet fun t _ ↦
      measurableSet_le ((hZ_meas t).sub (hZ_meas s)).norm measurable_const
  have hA_iInter : ⋂ n, A n = {ω | ∀ s ∈ D₀, ∀ t ∈ D₀, |Z t ω - Z s ω| ≤ u} := by
    ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq, hf_eq, Set.mem_range,
      forall_exists_index, forall_apply_eq_imp_iff, A, F]
    exact ⟨fun h i j ↦ h (max i j) _
      (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left i j)), rfl⟩)
      _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right i j)),
        rfl⟩),
      fun h n s hs t ht ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
        exact h i j⟩
  have htend : Tendsto (fun n ↦ P.real (A n)) atTop (𝓝 (P.real (⋂ n, A n))) :=
    (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp
    (MeasureTheory.tendsto_measure_iInter_atTop (μ := P) (fun n ↦ (hA_meas n).nullMeasurableSet)
    (fun m n hmn ω hω s hs t ht ↦ hω s
      (Finset.image_mono (f := f) (Finset.range_mono (Nat.add_le_add_right hmn 1)) hs) t
      (Finset.image_mono (f := f) (Finset.range_mono (Nat.add_le_add_right hmn 1)) ht))
    ⟨0, measure_ne_top P _⟩)
  rw [hA_iInter] at htend; exact ge_of_tendsto htend (.of_forall fun n ↦ hfin (F n) fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; rw [hf_eq]; exact Set.mem_range_self i)

/-- **Talagrand's small-ball lower bound** (Lemma 2.1): for $1 < a_1 \le a_2$, there exists
$k = k(a_1, a_2) > 0$ such that any centered Gaussian process on a compact nonempty metric space
with $d_X \le d$, diameter $\le \delta$, and doubling $a_1 \Psi \le \Psi(\cdot/2) \le a_2 \Psi$
obeys $\mathbb{P}(\sup_{s, t \in D_0} |X_s - X_t| \le u) \ge \exp(-k \Psi(u))$ on $(0, \delta)$. -/
theorem lemma_talagrand_smallBall {a₁ a₂ : ℝ} (ha₁ : 1 < a₁) (ha₂ : a₁ ≤ a₂) :
    ∃ k > 0, ∀ {K Ω : Type*} [MetricSpace K] [CompactSpace K] [Nonempty K]
      [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X : K → Ω → ℝ} (_hX_meas : ∀ t, Measurable (X t))
      (_hX_gauss : ∀ (F : Finset K) [DecidableEq F], ∃ S : Matrix F F ℝ,
        P.map (fun ω ↦ WithLp.toLp 2 (fun i : F ↦ X i.1 ω)) =
          ProbabilityTheory.multivariateGaussian 0 S)
      (_hX_dist : ∀ s t : K, ∫ ω, (X s ω - X t ω) ^ 2 ∂P ≤ dist s t ^ 2)
      {δ : ℝ} (_hδ : 0 < δ) (_hdiam : ∀ s t : K, dist s t ≤ δ)
      {D₀ : Set K} (_hD₀ : D₀.Countable)
      {Ψ : ℝ → ℝ}
      (_hΨ_cov : ∀ ε ∈ Set.Ioo 0 δ,
        ((Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set K)).toNat : ℝ) ≤ Ψ ε)
      (_hΨ_scale : ∀ ε ∈ Set.Ioo 0 δ, a₁ * Ψ ε ≤ Ψ (ε / 2) ∧ Ψ (ε / 2) ≤ a₂ * Ψ ε)
      {u : ℝ} (_hu : u ∈ Set.Ioo 0 δ),
      Real.exp (-k * Ψ u) ≤
        P.real {ω | ∀ s ∈ D₀, ∀ t ∈ D₀, |X s ω - X t ω| ≤ u} := by
  have ha₂_pos : 0 < a₂ := by linarith
  let c₀ := (2 / √(2 * π)) * Real.exp (-1 / 2)
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  let C_up1 := max 1 (Real.log (40 / c₀)); let C_up2 := max 1 (Real.log (8 / 3))
  let r₁ := a₁⁻¹; have hr₁0 : 0 ≤ r₁ := inv_nonneg.mpr (by linarith)
  have hr₁1 : r₁ < 1 := inv_lt_one_of_one_lt₀ ha₁
  let K₁ := max 20 ⌈4000 * max 0 (Real.log (2 * a₂))⌉₊
  let C_sm := max 1 (Real.log (80 / (3 * c₀)))
  let k_const := (C_up1 * (1 - r₁)⁻¹ + C_up2 * r₁ * ((1 - r₁)⁻¹) ^ 2) +
    ((K₁ : ℝ) * a₂ ^ K₁ * C_sm + 2 * a₂ + 1)
  refine ⟨k_const, by dsimp [k_const, C_up1, C_up2, C_sm]; positivity, ?_⟩
  intro K Ω _ _ _ _ P _ X hX_meas hX_gauss hX_dist δ _hδ hdiam D₀ hD₀ Ψ hΨ_cov hΨ_scale u hu
  classical
  have hu0 : 0 < u := hu.1; have huδ : u < δ := hu.2
  have hΨu_ge_one : 1 ≤ Ψ u := (Nat.one_le_cast.mpr (coveringNumber_toNat_pos
    (isCompact_univ : IsCompact (Set.univ : Set K)).totallyBounded Set.univ_nonempty hu0)).trans
    (hΨ_cov u hu)
  refine (forall_finset_le_of_countable hX_meas hD₀ u fun F₀ _ ↦ ?_).trans
    (measureReal_mono fun ω hω s hs t ht ↦ by simpa [abs_sub_comm] using hω s hs t ht)
  rcases F₀.eq_empty_or_nonempty with rfl | hF₀_ne
  · simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ofPred_true, probReal_univ]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (by dsimp [k_const, C_up1, C_up2, C_sm]; positivity)) (by linarith))
  have hexJ : ∃ n : ℕ, δ ≤ 2 ^ (n + 1) * u := ⟨⌈δ / u⌉₊,
    (by have := Nat.le_ceil (δ / u); rw [div_le_iff₀ hu0] at this; linarith :
      δ ≤ ((⌈δ / u⌉₊ : ℝ) + 2) * u).trans (mul_le_mul_of_nonneg_right (by
      exact_mod_cast (show ⌈δ / u⌉₊ + 2 ≤ 2 ^ (⌈δ / u⌉₊ + 1) by
        induction ⌈δ / u⌉₊ with | zero => norm_num | succ m ihm => rw [pow_succ]; omega)) hu0.le)⟩
  let J := Nat.find hexJ; have hJ_upper : δ ≤ 2 ^ (J + 1) * u := Nat.find_spec hexJ
  have hJ_lower (j : ℕ) (hj : j ≤ J) : 2 ^ j * u < δ := by
    have hJ_lt : 2 ^ J * u < δ := by
      cases hJ0 : J with
      | zero => simpa [hJ0] using huδ
      | succ m => have hm := Nat.find_min hexJ (show m < J by omega); push Not at hm; exact hm
    rcases eq_or_lt_of_le hj with rfl | hlt; · exact hJ_lt
    · exact (mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by norm_num) hlt) hu0).trans hJ_lt
  have hΨ_up_le (j : ℕ) (hj : j ≤ J) : Ψ (2 ^ j * u) ≤ r₁ ^ j * Ψ u := by
    induction j with | zero => simp | succ m ihm =>
    have hsc := (hΨ_scale (2 ^ (m + 1) * u) ⟨by positivity, hJ_lower (m + 1) hj⟩).1
    rw [show 2 ^ (m + 1) * u / 2 = 2 ^ m * u by rw [pow_succ]; ring] at hsc
    have hstep : Ψ (2 ^ (m + 1) * u) ≤ r₁ * Ψ (2 ^ m * u) := by
      dsimp [r₁]; rw [inv_mul_eq_div, le_div_iff₀ (by linarith)]; linarith
    exact hstep.trans ((mul_le_mul_of_nonneg_left (ihm (Nat.le_of_succ_le hj)) hr₁0).trans_eq
      (by rw [pow_succ']; ring))
  have hΨ_dn_le (k : ℕ) : Ψ (u / 2 ^ k) ≤ a₂ ^ k * Ψ u := by
    induction k with | zero => simp | succ m ihm =>
    have hsc := (hΨ_scale (u / 2 ^ m) ⟨by positivity,
      (div_le_self hu0.le (one_le_pow₀ (by norm_num))).trans_lt huδ⟩).2
    rw [show u / 2 ^ m / 2 = u / 2 ^ (m + 1) by rw [pow_succ]; ring] at hsc
    exact hsc.trans
      ((mul_le_mul_of_nonneg_left ihm ha₂_pos.le).trans_eq (by rw [pow_succ']; ring))
  obtain ⟨M, hM_bound⟩ :
      ∃ M : ℕ, 32 * (F₀.card : ℝ) * √(2 * Real.log (4 * (F₀.card : ℝ) + 4)) ≤ (2 : ℝ) ^ M :=
    ⟨⌈32 * (F₀.card : ℝ) * √(2 * Real.log (4 * (F₀.card : ℝ) + 4))⌉₊,
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.lt_two_pow_self).le)⟩
  let net (r : ℝ) : Finset K :=
    (Metric.finite_minimalCover (ε := Real.toNNReal r) (A := (univ : Set K))).toFinset
  have hnet_cover {r : ℝ} (hr : 0 < r) (x : K) : ∃ y ∈ net r, dist x y ≤ r := by
    have hcov : Metric.IsCover (Real.toNNReal r) (univ : Set K) (net r : Set K) := by
      rw [Set.Finite.coe_toFinset]; exact Metric.isCover_minimalCover
        (coveringNumber_ne_top_of_totallyBounded
          (isCompact_univ : IsCompact (univ : Set K)).totallyBounded (Real.toNNReal_pos.mpr hr))
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcov.subset_iUnion_closedBall (Set.mem_univ x))
    exact ⟨y, Finset.mem_coe.mp hy,
      by have hd := Metric.mem_closedBall.mp hxy; rwa [Real.coe_toNNReal r hr.le] at hd⟩
  have hnet_card {r : ℝ} (hr : r ∈ Set.Ioo 0 δ) : ((net r).card : ℝ) ≤ Ψ r := by
    have henc := Metric.encard_minimalCover (coveringNumber_ne_top_of_totallyBounded
      (isCompact_univ : IsCompact (univ : Set K)).totallyBounded (Real.toNNReal_pos.mpr hr.1))
    rw [← Set.Finite.coe_toFinset (Metric.finite_minimalCover),
      Set.encard_coe_eq_coe_finsetCard] at henc
    rw [show (net r).card = (Metric.coveringNumber (Real.toNNReal r) (univ : Set K)).toNat from
      (ENat.toNat_natCast _).symm.trans (congrArg ENat.toNat henc)]; exact hΨ_cov r hr
  let V_up : Fin (J + 1) → Finset K := fun j ↦ net (2 ^ (j : ℕ) * u)
  let V_dn : Fin (M + 1) → Finset K := fun k ↦ net (u / 2 ^ (k : ℕ))
  obtain ⟨v₀_raw, hv₀_mem, _⟩ := hnet_cover (show (0 : ℝ) < 2 ^ J * u by positivity)
    (Classical.arbitrary K); let v₀ : V_up ⟨J, Nat.lt_succ_self J⟩ := ⟨v₀_raw, hv₀_mem⟩
  choose π_up hπ_up using fun (j : Fin J) (v : V_up j.castSucc) ↦
    hnet_cover (show (0 : ℝ) < 2 ^ ((j : ℕ) + 1) * u by positivity) v.1
  choose π_dn hπ_dn using fun (k : Fin M) (v : V_dn k.succ) ↦
    hnet_cover (show (0 : ℝ) < u / 2 ^ (k : ℕ) by positivity) v.1
  choose q hq using fun (s : F₀) ↦ hnet_cover (show (0 : ℝ) < u / 2 ^ M by positivity) s.1
  let Edge := (Σ j : Fin J, V_up j.castSucc) ⊕ V_up ⟨J, Nat.lt_succ_self J⟩ ⊕
    (Σ k : Fin M, V_dn k.succ) ⊕ F₀
  let src : Edge → K
    | Sum.inl ⟨_, v⟩ | Sum.inr (Sum.inl v) | Sum.inr (Sum.inr (Sum.inl ⟨_, v⟩)) => v.1
    | Sum.inr (Sum.inr (Sum.inr s)) => s.1
  let dst : Edge → K
    | Sum.inl ⟨j, v⟩ => π_up j v | Sum.inr (Sum.inl _) => v₀.1
    | Sum.inr (Sum.inr (Sum.inl ⟨k, v⟩)) => π_dn k v | Sum.inr (Sum.inr (Sum.inr s)) => q s
  let thresh : Edge → ℝ
    | Sum.inl ⟨j, _⟩ => (1 / 20) * (3 / 4 : ℝ) ^ (j : ℕ) * u
    | Sum.inr (Sum.inl _) => (1 / 20) * (3 / 4 : ℝ) ^ J * u
    | Sum.inr (Sum.inr (Sum.inl ⟨k, _⟩)) => (1 / 20) * (3 / 4 : ℝ) ^ ((k : ℕ) + 1) * u
    | Sum.inr (Sum.inr (Sum.inr _)) => u / (16 * (F₀.card : ℝ))
  let bound : Edge → ℝ
    | Sum.inl ⟨j, _⟩ => 2 ^ ((j : ℕ) + 1) * u
    | Sum.inr (Sum.inl _) => 2 ^ (J + 1) * u
    | Sum.inr (Sum.inr (Sum.inl ⟨k, _⟩)) => u / 2 ^ (k : ℕ)
    | Sum.inr (Sum.inr (Sum.inr _)) => u / 2 ^ M
  have hbound_pos (e : Edge) : 0 < bound e := by
    rcases e with ⟨j, _⟩ | _ | ⟨k, _⟩ | _ <;> dsimp [bound] <;> positivity
  have hthresh_nn (e : Edge) : 0 ≤ thresh e := by
    rcases e with ⟨j, _⟩ | _ | ⟨k, _⟩ | _ <;> dsimp [thresh] <;> positivity
  have hdist_le_bound (e : Edge) : dist (src e) (dst e) ≤ bound e := by
    rcases e with ⟨j, v⟩ | v | ⟨k, v⟩ | s
    exacts [(hπ_up j v).2, (hdiam v.1 v₀.1).trans hJ_upper, (hπ_dn k v).2, (hq s).2]
  have hinc_subset : {ω | ∀ e : Edge, |X (src e) ω - X (dst e) ω| ≤ thresh e} ⊆
      {ω | ∀ s ∈ F₀, ∀ t ∈ F₀, |X t ω - X s ω| ≤ u} := fun ω hω s hs t ht ↦ by
    have hreach := talagrand_chain_reach (X := X) (ω := ω) hu0 hF₀_ne J M net v₀ π_up
      (fun j v ↦ (hπ_up j v).1) π_dn (fun k v ↦ (hπ_dn k v).1) q (fun r ↦ (hq r).1)
      (fun j v ↦ hω (Sum.inl ⟨j, v⟩)) (fun v ↦ hω (Sum.inr (Sum.inl v)))
      (fun k v ↦ hω (Sum.inr (Sum.inr (Sum.inl ⟨k, v⟩))))
      (fun r ↦ hω (Sum.inr (Sum.inr (Sum.inr r))))
    exact (abs_sub_le (X t ω) (X v₀.1 ω) (X s ω)).trans
      (by rw [abs_sub_comm (X v₀.1 ω)]; linarith [hreach t ht, hreach s hs])
  obtain ⟨nEdge, hnEdge⟩ : ∃ n : ℕ, n = Fintype.card Edge := ⟨_, rfl⟩
  have : NeZero nEdge := ⟨hnEdge ▸ (Fintype.card_pos_iff.mpr ⟨Sum.inr (Sum.inl v₀)⟩).ne'⟩
  let e_enum : Fin nEdge ≃ Edge :=
    (Fin.castOrderIso hnEdge).toEquiv.trans (Fintype.equivFin Edge).symm
  obtain ⟨S_e, hSe_psd, hSe_map, hSe_diag⟩ := multivariateGaussian_linear_increments
    hX_meas hX_gauss hX_dist (fun i ↦ src (e_enum i)) (fun i ↦ dst (e_enum i))
  let p_edge : Edge → ℝ := fun e ↦
    (gaussianReal 0 (S_e (e_enum.symm e) (e_enum.symm e)).toNNReal).real {x : ℝ | |x| ≤ thresh e}
  have hp_std (e : Edge) :
      (gaussianReal 0 1).real {x : ℝ | |x| ≤ thresh e / bound e} ≤ p_edge e :=
    gaussianReal_abs_le_of_var_le (hbound_pos e)
      ((Real.coe_toNNReal _ hSe_psd.diag_nonneg).le.trans
        ((by simpa using hSe_diag (e_enum.symm e) :
          (S_e (e_enum.symm e) (e_enum.symm e) : ℝ) ≤ dist (src e) (dst e) ^ 2).trans
          (pow_le_pow_left₀ dist_nonneg (hdist_le_bound e) 2))) (hthresh_nn e)
  have hp_pos (e : Edge) : 0 < p_edge e := by
    have htr : 0 < thresh e / bound e := div_pos (by
      have hcard_pos : (0 : ℝ) < F₀.card := Nat.cast_pos.mpr hF₀_ne.card_pos
      rcases e with ⟨j, _⟩ | _ | ⟨k, _⟩ | _ <;> dsimp only [thresh] <;> positivity) (hbound_pos e)
    have hmin_pos : 0 < min 1 (thresh e / bound e) := lt_min zero_lt_one htr
    exact (mul_pos hc₀ hmin_pos).trans_le ((small_ball_gaussianReal_zero_one_lower hmin_pos.le
      (min_le_left _ _)).trans ((measureReal_mono
        (s₁ := {x : ℝ | |x| ≤ min 1 (thresh e / bound e)})
        fun _ (hx : |_| ≤ min 1 (thresh e / bound e)) ↦ hx.trans (min_le_right _ _)).trans
        (hp_std e)))
  have hprod_le : ∏ e : Edge, p_edge e ≤
      P.real {ω | ∀ e : Edge, |X (src e) ω - X (dst e) ω| ≤ thresh e} := by
    have hsidak := sidak_multivariateGaussian S_e hSe_psd (fun i ↦ thresh (e_enum i))
      (fun i ↦ hthresh_nn (e_enum i))
    rw [Fintype.prod_equiv e_enum (fun i ↦ (gaussianReal 0 (S_e i i).toNNReal).real
      {x : ℝ | |x| ≤ thresh (e_enum i)}) p_edge fun i ↦ by simp [p_edge]] at hsidak
    refine hsidak.trans_eq ?_
    let B_e : Set (EuclideanSpace ℝ (Fin nEdge)) := {x | ∀ i, |x i| ≤ thresh (e_enum i)}
    have hB_meas : MeasurableSet B_e := by
      rw [show B_e = ⋂ i : Fin nEdge, {x | |x i| ≤ thresh (e_enum i)} by ext x; simp [B_e]]
      exact MeasurableSet.iInter fun i ↦ measurableSet_le
        (PiLp.continuous_apply 2 (fun _ : Fin nEdge ↦ ℝ) i).measurable.norm measurable_const
    let f_e : Ω → EuclideanSpace ℝ (Fin nEdge) := fun ω ↦
      WithLp.toLp 2 (fun i : Fin nEdge ↦ X (src (e_enum i)) ω - X (dst (e_enum i)) ω)
    have hpre : f_e ⁻¹' B_e = {ω | ∀ e : Edge, |X (src e) ω - X (dst e) ω| ≤ thresh e} := by
      ext ω; dsimp only [Set.mem_preimage, Set.mem_ofPred_eq, B_e, f_e]
      exact ⟨fun h e ↦ by simpa using h (e_enum.symm e), fun h i ↦ h (e_enum i)⟩
    rw [← hpre]; change (multivariateGaussian 0 S_e).real B_e = P.real (f_e ⁻¹' B_e)
    have hf_meas : Measurable f_e :=
      measurable_toLp_pi fun i ↦ (hX_meas (src (e_enum i))).sub (hX_meas (dst (e_enum i)))
    rw [Measure.real, Measure.real, ← hSe_map, Measure.map_apply (μ := P) hf_meas hB_meas]
  have hlog_up : ∀ (j : ℕ) (hj : j ≤ J) (v : V_up ⟨j, Nat.lt_succ_of_le hj⟩),
      -Real.log (p_edge (if hlt : j < J then Sum.inl ⟨⟨j, hlt⟩, v⟩ else
        Sum.inr (Sum.inl ⟨v.1, (le_antisymm hj (not_lt.mp hlt)) ▸ v.2⟩))) ≤
      C_up1 + (j : ℝ) * C_up2 := fun j hj v ↦ by
    set e : Edge := if hlt : j < J then Sum.inl ⟨⟨j, hlt⟩, v⟩ else
      Sum.inr (Sum.inl ⟨v.1, (le_antisymm hj (not_lt.mp hlt)) ▸ v.2⟩)
    have hratio : thresh e / bound e = (1 / 40 : ℝ) * (3 / 8 : ℝ) ^ j := by
      have h2j : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero; have hu_ne : u ≠ 0 := hu0.ne'
      have h38 : (3 / 8 : ℝ) ^ j = (3 / 4 : ℝ) ^ j / (2 : ℝ) ^ j := by rw [← div_pow]; norm_num
      dsimp only [e]; split_ifs with hlt
      · dsimp only [thresh, bound]; rw [pow_succ 2 j, h38]; field_simp [h2j, hu_ne]; norm_num
      · have hjJ : j = J := le_antisymm hj (not_lt.mp hlt); subst hjJ
        dsimp only [thresh, bound]; rw [pow_succ 2 J, h38]; field_simp [h2j, hu_ne]; norm_num
    have hp_lo : (c₀ / 40) * (3 / 8 : ℝ) ^ j ≤ p_edge e := by
      have h1 := small_ball_gaussianReal_zero_one_lower (t := thresh e / bound e)
        (by rw [hratio]; positivity) (by
          rw [hratio]; have : (3 / 8 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith)
      rw [hratio, show 2 / √(2 * π) * Real.exp (-1 / 2) * ((1 / 40 : ℝ) * (3 / 8 : ℝ) ^ j) =
        (c₀ / 40) * (3 / 8 : ℝ) ^ j by dsimp [c₀]; ring, ← hratio] at h1
      exact h1.trans (hp_std e)
    have hlog_le := Real.log_le_log (by positivity) hp_lo
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      show c₀ / 40 = (40 / c₀)⁻¹ by field_simp,
      show (3 / 8 : ℝ) = (8 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv, Real.log_inv] at hlog_le
    nlinarith [le_max_right (1 : ℝ) (Real.log (40 / c₀)), le_max_right (1 : ℝ) (Real.log (8 / 3)),
      (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hC1_nn : 0 ≤ C_up1 := zero_le_one.trans (le_max_left _ _)
  have hC2_nn : 0 ≤ C_up2 := zero_le_one.trans (le_max_left _ _)
  have hCsm_nn : 0 ≤ C_sm := zero_le_one.trans (le_max_left _ _)
  have hsum_up_root : (∑ p : Σ j : Fin J, V_up j.castSucc, -Real.log (p_edge (Sum.inl p))) +
      (∑ v : V_up ⟨J, Nat.lt_succ_self J⟩, -Real.log (p_edge (Sum.inr (Sum.inl v)))) ≤
      (C_up1 * (1 - r₁)⁻¹ + C_up2 * r₁ * ((1 - r₁)⁻¹) ^ 2) * Ψ u := by
    have hterm_j (j : ℕ) (hj : j ≤ J) :
        (∑ v : V_up ⟨j, Nat.lt_succ_of_le hj⟩, -Real.log (p_edge (if hlt : j < J then
          Sum.inl ⟨⟨j, hlt⟩, v⟩ else
          Sum.inr (Sum.inl ⟨v.1, (le_antisymm hj (not_lt.mp hlt)) ▸ v.2⟩)))) ≤
        (r₁ ^ j * (C_up1 + (j : ℝ) * C_up2)) * Ψ u := by
      have hsum_le := Finset.sum_le_sum
        (s := (Finset.univ : Finset (V_up ⟨j, Nat.lt_succ_of_le hj⟩))) fun v _ ↦ hlog_up j hj v
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe (V_up _), nsmul_eq_mul] at hsum_le
      have hcard_j :=
        (hnet_card (r := 2 ^ j * u) ⟨by positivity, hJ_lower j hj⟩).trans (hΨ_up_le j hj)
      exact hsum_le.trans ((mul_le_mul_of_nonneg_right hcard_j
        (add_nonneg hC1_nn (mul_nonneg (Nat.cast_nonneg j) hC2_nn))).trans_eq (by ring))
    rw [Fintype.sum_sigma]
    have hfinJ := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin J))) fun j _ ↦ by
      simpa only [dite_eq_left j.isLt] using hterm_j j j.isLt.le
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (r₁ ^ j * (C_up1 + (j : ℝ) * C_up2)) * Ψ u)] at hfinJ
    have hcomb : (∑ j ∈ Finset.range J, (r₁ ^ j * (C_up1 + (j : ℝ) * C_up2)) * Ψ u) +
        (r₁ ^ J * (C_up1 + (J : ℝ) * C_up2)) * Ψ u = (C_up1 * ∑ j ∈ Finset.range (J + 1), r₁ ^ j +
        C_up2 * ∑ j ∈ Finset.range (J + 1), (j : ℝ) * r₁ ^ j) * Ψ u := by
      rw [← Finset.sum_range_succ (fun j ↦ r₁ ^ j * (C_up1 + (j : ℝ) * C_up2) * Ψ u) J,
        ← Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    refine ((add_le_add hfinJ
      (by simpa only [dite_eq_right (lt_irrefl J)] using hterm_j J le_rfl)).trans_eq
      hcomb).trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    exact (add_le_add
      (mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hr₁0 hr₁1 (J + 1)) hC1_nn)
      (mul_le_mul_of_nonneg_left (arith_geom_sum_le hr₁0 hr₁1 (J + 1)) hC2_nn)).trans_eq (by ring)
  have hdn_ratio (k : Fin M) (v : V_dn k.succ) : thresh (Sum.inr (Sum.inr (Sum.inl ⟨k, v⟩))) /
      bound (Sum.inr (Sum.inr (Sum.inl ⟨k, v⟩))) = (3 / 80 : ℝ) * (3 / 2 : ℝ) ^ (k : ℕ) := by
    have h2k : (2 : ℝ) ^ (k : ℕ) ≠ 0 := pow_ne_zero (k : ℕ) two_ne_zero
    have hu_ne : u ≠ 0 := hu0.ne'; dsimp only [thresh, bound]; rw [pow_succ]; field_simp
    rw [← mul_pow, show (3 / 4 : ℝ) * 2 = 3 / 2 by norm_num]; ring
  have hdn_p_lo (k : Fin M) (v : V_dn k.succ) :
      (3 * c₀) / 80 ≤ p_edge (Sum.inr (Sum.inr (Sum.inl ⟨k, v⟩))) := by
    set e : Edge := Sum.inr (Sum.inr (Sum.inl ⟨k, v⟩))
    have hge_380 : (3 / 80 : ℝ) ≤ thresh e / bound e := by
      rw [hdn_ratio k v]; nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (n := (k : ℕ))]
    exact ((by dsimp only [c₀]; ring : (3 * c₀) / 80 =
      2 / √(2 * π) * Real.exp (-1 / 2) * (3 / 80)).le.trans
      ((small_ball_gaussianReal_zero_one_lower (t := 3 / 80) (by norm_num) (by norm_num)).trans
      (measureReal_mono (s₁ := {x : ℝ | |x| ≤ (3 / 80 : ℝ)})
      fun _ (hx : |_| ≤ (3 / 80 : ℝ)) ↦ hx.trans hge_380))).trans (hp_std e)
  have hsum_dn : (∑ p : Σ k : Fin M, V_dn k.succ,
      -Real.log (p_edge (Sum.inr (Sum.inr (Sum.inl p))))) ≤
      ((K₁ : ℝ) * a₂ ^ K₁ * C_sm + 2 * a₂) * Ψ u := by
    rw [Fintype.sum_sigma,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin M ↦ (k : ℕ) < K₁)]
    have hsmall_k (k : Fin M) (hk : (k : ℕ) < K₁) :
        (∑ v : V_dn k.succ, -Real.log (p_edge (Sum.inr (Sum.inr (Sum.inl ⟨k, v⟩))))) ≤
        a₂ ^ K₁ * C_sm * Ψ u := by
      have hsum_v := Finset.sum_le_sum (s := (Finset.univ : Finset (V_dn k.succ))) fun v _ ↦
        show -Real.log (p_edge (Sum.inr (Sum.inr (Sum.inl ⟨k, v⟩)))) ≤ C_sm by
          have h1 := Real.log_le_log (by positivity) (hdn_p_lo k v)
          rw [show (3 * c₀) / 80 = (80 / (3 * c₀))⁻¹ by field_simp, Real.log_inv] at h1
          exact ((neg_le_neg h1).trans_eq (neg_neg _)).trans (le_max_right 1 _)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe (V_dn k.succ), nsmul_eq_mul]
        at hsum_v
      have hcard_le := ((hnet_card (r := u / 2 ^ ((k : ℕ) + 1)) ⟨by positivity,
        (div_le_self hu0.le (one_le_pow₀ (by norm_num))).trans_lt huδ⟩).trans
        (hΨ_dn_le (k + 1))).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (Nat.succ_le_of_lt hk))
        (by linarith))
      exact hsum_v.trans ((mul_le_mul_of_nonneg_right hcard_le hCsm_nn).trans_eq (by ring))
    have hlarge_k (k : Fin M) (hk_not : ¬ (k : ℕ) < K₁) :
        (∑ v : V_dn k.succ, -Real.log (p_edge (Sum.inr (Sum.inr (Sum.inl ⟨k, v⟩))))) ≤
        a₂ * (1 / 2 : ℝ) ^ (k : ℕ) * Ψ u := by
      have hsum_v := Finset.sum_le_sum (s := (Finset.univ : Finset (V_dn k.succ))) fun v _ ↦
        show -Real.log (p_edge (Sum.inr (Sum.inr (Sum.inl ⟨k, v⟩)))) ≤ ((2 * a₂) ^ (k : ℕ))⁻¹ by
          set e : Edge := Sum.inr (Sum.inr (Sum.inl ⟨k, v⟩))
          have hge380 : (3 / 80 : ℝ) ≤ thresh e / bound e := by
            rw [hdn_ratio k v]
            nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (n := (k : ℕ))]
          have hpos_e : 0 < (gaussianReal 0 1).real {x : ℝ | |x| ≤ thresh e / bound e} :=
            lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 / √(2 * π) * Real.exp (-1 / 2) * (3 / 80))
              ((small_ball_gaussianReal_zero_one_lower (t := 3 / 80) (by norm_num)
                (by norm_num)).trans (measureReal_mono (s₁ := {x : ℝ | |x| ≤ (3 / 80 : ℝ)})
                fun _ (hx : |_| ≤ (3 / 80 : ℝ)) ↦ hx.trans hge380))
          exact (neg_le_neg (Real.log_le_log hpos_e (hp_std e))).trans
            (down_tail_log_le (ha₁.trans_le ha₂) (le_max_left 20 _)
            ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 20 _)))
            (not_lt.mp hk_not) (hdn_ratio k v).ge)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe (V_dn k.succ), nsmul_eq_mul]
        at hsum_v
      have hcard_le := (hnet_card (r := u / 2 ^ ((k : ℕ) + 1)) ⟨by positivity,
        (div_le_self hu0.le (one_le_pow₀ (by norm_num))).trans_lt huδ⟩).trans (hΨ_dn_le (k + 1))
      refine hsum_v.trans ((mul_le_mul_of_nonneg_right hcard_le
        (inv_nonneg.mpr (pow_nonneg (by linarith) _))).trans_eq ?_)
      have ha₂_ne : a₂ ≠ 0 := by linarith
      rw [pow_succ a₂, mul_pow, mul_inv, one_div, ← inv_pow]
      field_simp [pow_ne_zero (k : ℕ) ha₂_ne]
    let filt := Finset.univ.filter (fun k : Fin M ↦ (k : ℕ) < K₁)
    have hpart1 : (∑ k ∈ filt, ∑ v : V_dn k.succ,
        -Real.log (p_edge (Sum.inr (Sum.inr (Sum.inl ⟨k, v⟩))))) ≤
        (K₁ : ℝ) * a₂ ^ K₁ * C_sm * Ψ u := by
      have hcard_f : (filt.card : ℝ) ≤ K₁ := by
        have hsub : filt.image Fin.val ⊆ Finset.range K₁ := Finset.image_subset_iff.mpr
          fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
        exact_mod_cast (Finset.card_image_of_injective filt Fin.val_injective).symm.trans_le
          ((Finset.card_le_card hsub).trans_eq (Finset.card_range K₁))
      exact ((Finset.sum_le_sum fun k hk ↦ hsmall_k k (Finset.mem_filter.mp hk).2).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])).trans
        ((mul_le_mul_of_nonneg_right hcard_f (by positivity)).trans_eq (by ring))
    have hpart2 : (∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ ¬ (k : ℕ) < K₁),
        ∑ v : V_dn k.succ, -Real.log (p_edge (Sum.inr (Sum.inr (Sum.inl ⟨k, v⟩))))) ≤
        2 * a₂ * Ψ u := by
      refine (((Finset.sum_le_sum fun k hk ↦ hlarge_k k (Finset.mem_filter.mp hk).2).trans
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity)).trans_eq (by
          rw [Fin.sum_univ_eq_sum_range (fun k ↦ a₂ * (1 / 2 : ℝ) ^ k * Ψ u),
            ← Finset.sum_mul, ← Finset.mul_sum])).trans ?_
      have hg := geom_sum_le_inv_one_sub (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) M
      norm_num at hg; nlinarith [mul_nonneg ha₂_pos.le (by linarith : 0 ≤ Ψ u)]
    exact (add_le_add hpart1 hpart2).trans_eq (by ring)
  have hsum_term : (∑ s : F₀, -Real.log (p_edge (Sum.inr (Sum.inr (Sum.inr s))))) ≤ Ψ u := by
    have hsum_s := Finset.sum_le_sum (s := (Finset.univ : Finset F₀)) fun s _ ↦
      leaf_edge_neg_log_le hF₀_ne.card_pos hM_bound (by
        dsimp only [thresh, bound]
        rw [div_div_div_eq, mul_comm u, mul_div_mul_right _ _ hu0.ne'])
        (hp_std (Sum.inr (Sum.inr (Sum.inr s))))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_pos.mpr hF₀_ne.card_pos).ne'] at hsum_s
    exact hsum_s.trans hΨu_ge_one
  have htotal_log : -Real.log (∏ e : Edge, p_edge e) ≤ k_const * Ψ u := by
    rw [Real.log_prod fun e _ ↦ (hp_pos e).ne', ← Finset.sum_neg_distrib,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    dsimp only [k_const]; linarith [hsum_up_root, hsum_dn, hsum_term]
  have hexp_le : Real.exp (-k_const * Ψ u) ≤ ∏ e : Edge, p_edge e := by
    have h1 := Real.exp_le_exp.mpr (neg_le.mp htotal_log)
    rwa [Real.exp_log (Finset.prod_pos fun e _ ↦ hp_pos e), ← neg_mul] at h1
  exact hexp_le.trans (hprod_le.trans (measureReal_mono hinc_subset))

/-- **Talagrand--Dudley diameter upper tail bound** (`\eqref{lemma.talagrand.diameter}`):
there exists a positive universal constant $c_1$ (specifically $c_1 = 96$) controlling the
deviation of $\sup_{s, t \in D_0} |X_s - X_t|$ above $c_1 (u + D_{\mathrm{ent}})$. -/
theorem lemma_talagrand_diameter :
    ∃ c₁ > (0 : ℝ), ∀ {K Ω : Type*} [PseudoMetricSpace K]
      [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X : K → Ω → ℝ} (_hX_meas : ∀ t, Measurable (X t))
      (_hX_gauss : ∀ (F : Finset K) [DecidableEq F], ∃ S_F : Matrix F F ℝ,
        P.map (fun ω ↦ WithLp.toLp 2 (fun i : F ↦ X i.1 ω)) =
          ProbabilityTheory.multivariateGaussian 0 S_F)
      (_hX_dist : ∀ s t : K, ∫ ω, (X s ω - X t ω) ^ 2 ∂P ≤ dist s t ^ 2)
      {S : Set K} (_hS_tb : TotallyBounded S) {D : ℝ} (_hD : 0 < D)
      (_hdiam : ∀ s ∈ S, ∀ t ∈ S, dist s t ≤ D)
      (_h_int : IntegrableOn
        (fun ε ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ)))
        (Set.Ioc 0 D))
      {D₀ : Set K} (_hD₀ : D₀.Countable) (_hD₀S : D₀ ⊆ S) {u : ℝ} (_hu : 0 < u),
      P.real {ω | c₁ * (u + ProbabilityTheory.dudleyEntropyIntegral D S) ≤
        ⨆ s : D₀, ⨆ t : D₀, |X s.1 ω - X t.1 ω|} ≤ Real.exp (-(u ^ 2 : ℝ) / D ^ 2) := by
  refine ⟨96, by norm_num, ?_⟩
  intro K Ω _ _ P _ X hX_meas hX_gauss hX_dist S hS_tb D hD hdiam h_int D₀ hD₀ hD₀S u hu
  exact ProbabilityTheory.talagrand_gaussian_sup_ge_le hX_meas hX_gauss hX_dist hS_tb hD hdiam
    h_int hD₀ hD₀S hu

end Papers.arxiv_2508_08562
