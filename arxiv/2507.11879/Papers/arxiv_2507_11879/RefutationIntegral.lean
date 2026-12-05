module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Ding, Xiang Wei, Shuai Ma, "Asymptotic
   Critical Radii in Random Geometric Graphs over Higher-dimensional Regions", arXiv:2507.11879,
   https://arxiv.org/abs/2507.11879. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11879.CounterexampleGeometry
public import Papers.arxiv_2507_11879.Defs
public import Papers.arxiv_2507_11879.SphericalSegmentAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2507_11879.CounterexamplePacking
import Papers.arxiv_2507_11879.SphericalSegmentIntegral

/-!
# Integral Asymptotic Divergence and Refutation of Higher-Dimensional Edge Claims

This module proves the divergence to $+\infty$ of the scaled Poisson degree-probability integral
$n \int_\Omega \psi^k_{n, r_n}(x) \, \mathrm{d}x$ along the $(d-2)$-dimensional sharp edges of
`prismRegion d` ($d \ge 3$) and `unitCubeRegion d` ($d \ge 4$), and derives the corresponding
refutations of the higher-dimensional integral claims in Jie Ding, Xiang Wei, and Shuai Ma,
*Asymptotic Critical Radii in Random Geometric Graphs over Higher-dimensional Regions*
(`arXiv:2507.11879v1`):

- `tendsto_criticalRadiusSeq_zero`, `eventually_mul_ballVolume_criticalRadiusSeq`, and
  `integrableOn_psiNodeDegree`: shared asymptotic scaling and integrability lemmas.
- `tendsto_mul_integral_psiNodeDegree_prismRegion_atTop` ($d \ge 3$) and
  `tendsto_mul_integral_psiNodeDegree_unitCubeRegion_atTop` ($d \ge 4$): divergence of the scaled
  Poisson integral to $+\infty$ via lower bounds on the edge tubes `prismEdgeTube` and
  `cubeEdgeTube`.
- `refute_proposition_explicit_form`, `refute_proposition_explicit_form_literal`,
  `refute_proposition_explicit_form_unitCube`, and `refute_theorem2_eq4`: disproofs of the claimed
  finite $e^{-c}$ limit for $d \ge 3$ (and on the unit hypercube for $d \ge 4$) under all standing
  and local hypotheses.
- `refute_sec33_squeezing_inequality`: counterexample to the claimed monotonicity of the scaled
  $k = 0$ integral under domain inclusion $\Omega_1 \subseteq \Omega_2$ using concentric balls.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_11879

open MeasureTheory Metric Filter Topology Real
open scoped ENNReal NNReal Nat Topology

/-! ### Shared Asymptotic Scaling and Integrability Lemmas -/

/-- The critical radius sequence $r_n = \mathrm{criticalRadiusSeq}(d, k, \xi, n)$ tends to $0$ as
$n \to \infty$ for every dimension $d \ge 2$. -/
theorem tendsto_criticalRadiusSeq_zero {d : ℕ} (hd : 2 ≤ d) (k : ℕ) (ξ : ℝ) :
    Tendsto (criticalRadiusSeq d k ξ) atTop (𝓝 0) := by
  have hratio := tendsto_criticalRadiusLogNum_div_log d k ξ
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact h1.comp tendsto_natCast_atTop_atTop
  have hinner :
      Tendsto (fun n : ℕ ↦
        criticalRadiusLogNum d k ξ n / (criticalRadiusDenomCoeff d * (n : ℝ))) atTop (𝓝 0) := by
    have hprod :
        Tendsto (fun n : ℕ ↦
          (criticalRadiusLogNum d k ξ n / Real.log (n : ℝ)) *
            ((Real.log (n : ℝ) / (n : ℝ)) / criticalRadiusDenomCoeff d)) atTop (𝓝 0) := by
      simpa using hratio.mul (hlog_div.div_const (criticalRadiusDenomCoeff d))
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlog_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos hn_gt).ne'
    have hn_ne : (n : ℝ) ≠ 0 := by linarith
    have hc_ne : criticalRadiusDenomCoeff d ≠ 0 := (criticalRadiusDenomCoeff_pos hd).ne'
    field_simp [hlog_ne, hn_ne, hc_ne]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hexp_pos : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  have hcont : Continuous (fun t : ℝ ↦ t ^ (1 / (d : ℝ))) :=
    Real.continuous_rpow_const hexp_pos.le
  have hzero : (0 : ℝ) ^ (1 / (d : ℝ)) = 0 := Real.zero_rpow hexp_pos.ne'
  have hcomp :
      Tendsto (fun n : ℕ ↦
        (criticalRadiusLogNum d k ξ n / (criticalRadiusDenomCoeff d * (n : ℝ))) ^
          (1 / (d : ℝ))) atTop (𝓝 0) :=
    hzero ▸ (hcont.tendsto 0).comp hinner
  refine hcomp.congr fun n ↦ ?_
  rw [criticalRadiusSeq_def, criticalRadiusLogNum_def]

/-- Eventually as $n \to \infty$, the scaled full-ball volume $n V_d(r_n)$ equals
$\frac{2(d - 1)}{d} L_n$, where $L_n = \mathrm{criticalRadiusLogNum}(d, k, \xi, n)$. -/
theorem eventually_mul_ballVolume_criticalRadiusSeq {d : ℕ} (hd : 2 ≤ d) (k : ℕ) (ξ : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * ballVolume d (criticalRadiusSeq d k ξ n) =
        2 * ((d : ℝ) - 1) / (d : ℝ) * criticalRadiusLogNum d k ξ n := by
  have hL_pos : ∀ᶠ n : ℕ in atTop, 0 < criticalRadiusLogNum d k ξ n :=
    (tendsto_criticalRadiusLogNum_atTop d k ξ).eventually (eventually_gt_atTop 0)
  filter_upwards [eventually_gt_atTop 0, hL_pos] with n hn hL
  rw [ballVolume_eq_unitBallVolume_mul_pow, criticalRadiusSeq_pow_d hd hn hL,
    criticalRadiusDenomCoeff_def]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hdm1_ne : (d : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    linarith
  have hV_ne : unitBallVolume d ≠ 0 := unitBallVolume_ne_zero d
  field_simp [hn_ne, hd_ne, hdm1_ne, hV_ne]

private lemma isProbabilityMeasure_uniformRegionMeasure {d : ℕ}
    {Ω : Set (EuclideanSpaceDim d)} (hΩ : IsUnitVolumeCompactRegion d Ω) :
    IsProbabilityMeasure (uniformRegionMeasure d Ω) := by
  refine ⟨?_⟩
  rw [uniformRegionMeasure_def, Measure.restrict_apply_univ]
  have hlt : (volume : Measure (EuclideanSpaceDim d)) Ω ≠ ∞ := hΩ.isCompact.measure_lt_top.ne
  have hreal : ((volume : Measure (EuclideanSpaceDim d)) Ω).toReal = 1 := hΩ.volume_eq_one
  rw [← ENNReal.ofReal_toReal hlt, hreal, ENNReal.ofReal_one]

private lemma psiNodeDegree_le_one (d : ℕ) (Ω : Set (EuclideanSpaceDim d))
    (k n : ℕ) (r : ℝ) (x : EuclideanSpaceDim d) :
    psiNodeDegree d Ω k n r x ≤ 1 := by
  rw [psiNodeDegree_def]
  set t : ℝ := (n : ℝ) * ballRegionVolume d Ω x r
  have ht : 0 ≤ t := mul_nonneg (Nat.cast_nonneg n) (ballRegionVolume_nonneg d Ω x r)
  have hpow : t ^ k / (k ! : ℝ) ≤ Real.exp t := Real.pow_div_factorial_le_exp t ht k
  calc t ^ k * Real.exp (-t) / (k ! : ℝ)
      = (t ^ k / (k ! : ℝ)) * Real.exp (-t) := by ring
    _ ≤ Real.exp t * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-t)).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- On a unit-volume compact region $\Omega \subset \mathbb{R}^d$ ($d \ge 1$), the Poisson
degree-probability integrand $\psi^k_{n, r}$ is integrable on $\Omega$ for every $r \ge 0$. -/
theorem integrableOn_psiNodeDegree {d : ℕ} (hd : 1 ≤ d) {Ω : Set (EuclideanSpaceDim d)}
    (hΩ : IsUnitVolumeCompactRegion d Ω) (k n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (psiNodeDegree d Ω k n r) Ω volume := by
  have : IsProbabilityMeasure (uniformRegionMeasure d Ω) :=
    isProbabilityMeasure_uniformRegionMeasure hΩ
  have hvol_eq :
      (fun x : EuclideanSpaceDim d ↦ ballRegionVolume d Ω x r) =
        fun x : EuclideanSpaceDim d ↦
          (ProbabilityTheory.closedBallProb (uniformRegionMeasure d Ω) r x : ℝ) := by
    ext x
    rw [ProbabilityTheory.coe_closedBallProb, Measure.real, uniformRegionMeasure_def,
      Measure.restrict_apply measurableSet_closedBall, ← Measure.real,
      volume_real_closedBall_inter_eq_ball_inter (by omega) Ω x hr, ballRegionVolume_def]
  have hmeas_vol : Measurable (fun x : EuclideanSpaceDim d ↦ ballRegionVolume d Ω x r) := by
    rw [hvol_eq]
    exact ProbabilityTheory.measurable_coe_closedBallProb (uniformRegionMeasure d Ω) r
  have hmeas_psi : Measurable (psiNodeDegree d Ω k n r) := by
    have hfun :
        psiNodeDegree d Ω k n r = fun x ↦
          ((n : ℝ) * ballRegionVolume d Ω x r) ^ k *
            Real.exp (-((n : ℝ) * ballRegionVolume d Ω x r)) / (k ! : ℝ) := by
      ext x
      exact psiNodeDegree_def d Ω k n r x
    rw [hfun]
    have hprod : Measurable (fun x ↦ (n : ℝ) * ballRegionVolume d Ω x r) :=
      measurable_const.mul hmeas_vol
    exact ((hprod.pow_const k).mul (Real.continuous_exp.measurable.comp hprod.neg)).div_const _
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpaceDim d)).restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.isCompact.measure_lt_top⟩
  refine Integrable.of_bound hmeas_psi.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (psiNodeDegree_nonneg d Ω k n r x)]
  exact psiNodeDegree_le_one d Ω k n r x

/-! ### Edge-Tube Divergence Criterion and Applications -/

/-- Shared edge-tube divergence criterion: if a compact unit-volume region $\Omega \subset
\mathbb{R}^d$ ($d \ge 3$) satisfies Assumption I and admits measurable edge tubes $T(r) \subseteq
\Omega$ of volume at least $c_{\mathrm{vol}} r^2$ on which $|B(x, r) \cap \Omega| \le \alpha
V_d(r)$ with $\beta = \alpha \frac{2(d - 1)}{d} < 1 - \frac{2}{d}$, then the scaled Poisson
integral diverges to $+\infty$. -/
private lemma tendsto_mul_integral_psiNodeDegree_of_edgeTube {d : ℕ} (hd : 3 ≤ d)
    {Ω : Set (EuclideanSpaceDim d)} (hΩ : IsUnitVolumeCompactRegion d Ω)
    (hAssump : SatisfiesAssumptionI d Ω) (k : ℕ) (ξ : ℝ)
    (T : ℝ → Set (EuclideanSpaceDim d)) {r₁ c_vol α : ℝ}
    (hr₁ : 0 < r₁) (hc_vol : 0 < c_vol) (hα : 0 < α)
    (hβ : α * (2 * ((d : ℝ) - 1) / (d : ℝ)) < 1 - 2 / (d : ℝ))
    (hsub : ∀ ⦃r : ℝ⦄, 0 < r → r < r₁ → T r ⊆ Ω)
    (hmeas : ∀ ⦃r : ℝ⦄, 0 < r → r < r₁ → MeasurableSet (T r))
    (hvol : ∀ ⦃r : ℝ⦄, 0 < r → r < r₁ →
      c_vol * r ^ 2 ≤ (volume : Measure (EuclideanSpaceDim d)).real (T r))
    (hball : ∀ ⦃r : ℝ⦄, 0 < r → r < r₁ → ∀ x ∈ T r,
      ballRegionVolume d Ω x r ≤ α * ballVolume d r) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) * ∫ x in Ω, psiNodeDegree d Ω k n (criticalRadiusSeq d k ξ n) x)
      atTop atTop := by
  rcases (satisfiesAssumptionI_iff d Ω).mp hAssump with ⟨C, hC, r₀, hr₀, hAssump_bd⟩
  set β : ℝ := α * (2 * ((d : ℝ) - 1) / (d : ℝ))
  set γ : ℝ := 1 - 2 / (d : ℝ) - β
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hβ_pos : 0 < β := mul_pos hα (div_pos (by linarith) hd_pos)
  have hγ_pos : 0 < γ := sub_pos.mpr hβ
  have hr_zero := tendsto_criticalRadiusSeq_zero (by omega : 2 ≤ d) k ξ
  have hL_atTop := tendsto_criticalRadiusLogNum_atTop d k ξ
  have hL_ratio := tendsto_criticalRadiusLogNum_div_log d k ξ
  have hmul_ball := eventually_mul_ballVolume_criticalRadiusSeq (by omega : 2 ≤ d) k ξ
  have hev_r_lt : ∀ᶠ n : ℕ in atTop, criticalRadiusSeq d k ξ n < min r₀ r₁ :=
    hr_zero.eventually (gt_mem_nhds (lt_min hr₀ hr₁))
  have hev_L_ge :
      ∀ᶠ n : ℕ in atTop, max 1 ((d : ℝ) / (C * (2 * ((d : ℝ) - 1)))) ≤
        criticalRadiusLogNum d k ξ n :=
    hL_atTop.eventually (eventually_ge_atTop _)
  have hev_L_le :
      ∀ᶠ n : ℕ in atTop,
        criticalRadiusLogNum d k ξ n / Real.log (n : ℝ) ≤ 1 + γ / (2 * β) :=
    hL_ratio.eventually (ge_mem_nhds (by linarith [div_pos hγ_pos (mul_pos two_pos hβ_pos)]))
  set A : ℝ :=
    c_vol * (criticalRadiusDenomCoeff d) ^ (-(2 / (d : ℝ))) / (k ! : ℝ)
  have hA_pos : 0 < A := by
    refine div_pos (mul_pos hc_vol (Real.rpow_pos_of_pos (criticalRadiusDenomCoeff_pos (by omega))
      _)) (Nat.cast_pos.mpr (Nat.factorial_pos k))
  have hlower_atTop : Tendsto (fun n : ℕ ↦ A * (n : ℝ) ^ (γ / 2)) atTop atTop :=
    Tendsto.const_mul_atTop hA_pos
      ((tendsto_rpow_atTop (by positivity : 0 < γ / 2)).comp tendsto_natCast_atTop_atTop)
  refine tendsto_atTop_mono' atTop ?_ hlower_atTop
  filter_upwards [eventually_gt_atTop 1, hev_r_lt, hev_L_ge, hev_L_le, hmul_ball] with
    n hn hr_lt hL_ge hL_le hball_eq
  set r : ℝ := criticalRadiusSeq d k ξ n
  set L : ℝ := criticalRadiusLogNum d k ξ n
  have hn_pos : 0 < n := by omega
  have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt
  have hL_ge_one : 1 ≤ L := le_trans (le_max_left _ _) hL_ge
  have hL_pos : 0 < L := by linarith
  have hr_pos : 0 < r := criticalRadiusSeq_pos (by omega) hn_pos hL_pos
  have hr_lt0 : r < r₀ := lt_of_lt_of_le hr_lt (min_le_left _ _)
  have hr_lt1 : r < r₁ := lt_of_lt_of_le hr_lt (min_le_right _ _)
  have hC_lower : 1 ≤ C * ((n : ℝ) * ballVolume d r) := by
    rw [hball_eq]
    have hL_bound : (d : ℝ) / (C * (2 * ((d : ℝ) - 1))) ≤ L :=
      le_trans (le_max_right _ _) hL_ge
    have hdenom_pos : 0 < C * (2 * ((d : ℝ) - 1)) := mul_pos hC (by linarith)
    have h1 : (d : ℝ) ≤ C * (2 * ((d : ℝ) - 1)) * L := by
      have h1' := (div_le_iff₀ hdenom_pos).mp hL_bound
      linarith
    have h2 : (d : ℝ) / (d : ℝ) ≤ C * (2 * ((d : ℝ) - 1) / (d : ℝ) * L) := by
      have : C * (2 * ((d : ℝ) - 1) / (d : ℝ) * L) = C * (2 * ((d : ℝ) - 1)) * L / (d : ℝ) := by
        ring
      rw [this]
      exact div_le_div_of_nonneg_right h1 hd_pos.le
    simpa [div_self hd_pos.ne'] using h2
  have hpointwise :
      ∀ x ∈ T r, Real.exp (-(β * L)) / (k ! : ℝ) ≤ psiNodeDegree d Ω k n r x := by
    intro x hx
    have hxΩ : x ∈ Ω := hsub hr_pos hr_lt1 hx
    rw [psiNodeDegree_def]
    set t : ℝ := (n : ℝ) * ballRegionVolume d Ω x r
    have ht_ge : 1 ≤ t := by
      calc (1 : ℝ) ≤ C * ((n : ℝ) * ballVolume d r) := hC_lower
        _ = (n : ℝ) * (C * ballVolume d r) := by ring
        _ ≤ (n : ℝ) * ballRegionVolume d Ω x r :=
            mul_le_mul_of_nonneg_left (hAssump_bd hr_pos hr_lt0 x hxΩ) hn_rpos.le
    have ht_le : t ≤ β * L := by
      calc t ≤ (n : ℝ) * (α * ballVolume d r) :=
            mul_le_mul_of_nonneg_left (hball hr_pos hr_lt1 x hx) hn_rpos.le
        _ = α * ((n : ℝ) * ballVolume d r) := by ring
        _ = β * L := by rw [hball_eq]; ring
    have hpow_ge : (1 : ℝ) ≤ t ^ k := one_le_pow₀ ht_ge
    have hexp_ge : Real.exp (-(β * L)) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (neg_le_neg ht_le)
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    calc Real.exp (-(β * L))
        = 1 * Real.exp (-(β * L)) := (one_mul _).symm
      _ ≤ t ^ k * Real.exp (-t) :=
          mul_le_mul hpow_ge hexp_ge (Real.exp_pos _).le (le_trans zero_le_one hpow_ge)
  have hintΩ : IntegrableOn (psiNodeDegree d Ω k n r) Ω volume :=
    integrableOn_psiNodeDegree (by omega) hΩ k n hr_pos.le
  have hintT : IntegrableOn (psiNodeDegree d Ω k n r) (T r) volume :=
    hintΩ.mono_set (hsub hr_pos hr_lt1)
  have hfinT : (volume : Measure (EuclideanSpaceDim d)) (T r) < ∞ :=
    (measure_mono (hsub hr_pos hr_lt1)).trans_lt hΩ.isCompact.measure_lt_top
  have hconst_int :
      IntegrableOn (fun _ : EuclideanSpaceDim d ↦ Real.exp (-(β * L)) / (k ! : ℝ)) (T r) volume :=
    integrableOn_const hfinT.ne
  have hint_lower :
      (volume : Measure (EuclideanSpaceDim d)).real (T r) * (Real.exp (-(β * L)) / (k ! : ℝ)) ≤
        ∫ x in Ω, psiNodeDegree d Ω k n r x := by
    calc (volume : Measure (EuclideanSpaceDim d)).real (T r) * (Real.exp (-(β * L)) / (k ! : ℝ))
        = ∫ _ in T r, (Real.exp (-(β * L)) / (k ! : ℝ)) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in T r, psiNodeDegree d Ω k n r x :=
          setIntegral_mono_on hconst_int hintT (hmeas hr_pos hr_lt1) hpointwise
      _ ≤ ∫ x in Ω, psiNodeDegree d Ω k n r x :=
          setIntegral_mono_set hintΩ
            (Filter.Eventually.of_forall fun x ↦ psiNodeDegree_nonneg d Ω k n r x)
            (Eventually.of_forall fun x hx ↦ hsub hr_pos hr_lt1 hx)
  have hr2_ge :
      (criticalRadiusDenomCoeff d) ^ (-(2 / (d : ℝ))) * (n : ℝ) ^ (-(2 / (d : ℝ))) ≤ r ^ 2 := by
    have hrd : r ^ d = L / (criticalRadiusDenomCoeff d * (n : ℝ)) :=
      criticalRadiusSeq_pow_d (by omega) hn_pos hL_pos
    have hc_pos : 0 < criticalRadiusDenomCoeff d := criticalRadiusDenomCoeff_pos (by omega)
    have hbase : 1 / (criticalRadiusDenomCoeff d * (n : ℝ)) ≤ r ^ d := by
      rw [hrd]
      exact div_le_div_of_nonneg_right hL_ge_one (mul_pos hc_pos hn_rpos).le
    have hrpow : (1 / (criticalRadiusDenomCoeff d * (n : ℝ))) ^ (2 / (d : ℝ)) ≤
        (r ^ d) ^ (2 / (d : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hbase (by positivity)
    have hr_lhs : (r ^ d) ^ (2 / (d : ℝ)) = r ^ 2 := by
      rw [← Real.rpow_natCast r d, ← Real.rpow_mul hr_pos.le]
      have hmul : (d : ℝ) * (2 / (d : ℝ)) = (2 : ℕ) := by field_simp [hd_pos.ne']; norm_num
      rw [hmul, Real.rpow_natCast]
    have hr_rhs :
        (1 / (criticalRadiusDenomCoeff d * (n : ℝ))) ^ (2 / (d : ℝ)) =
          (criticalRadiusDenomCoeff d) ^ (-(2 / (d : ℝ))) * (n : ℝ) ^ (-(2 / (d : ℝ))) := by
      rw [one_div, Real.inv_rpow (mul_pos hc_pos hn_rpos).le, ← Real.rpow_neg
        (mul_pos hc_pos hn_rpos).le, Real.mul_rpow hc_pos.le hn_rpos.le]
    linarith
  have hexp_ge : (n : ℝ) ^ (-(β + γ / 2)) ≤ Real.exp (-(β * L)) := by
    have hL_mul : L ≤ (1 + γ / (2 * β)) * Real.log (n : ℝ) := (div_le_iff₀ hlog_pos).mp hL_le
    have hβL : β * L ≤ (β + γ / 2) * Real.log (n : ℝ) := by
      calc β * L ≤ β * ((1 + γ / (2 * β)) * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hL_mul hβ_pos.le
        _ = (β + γ / 2) * Real.log (n : ℝ) := by field_simp [hβ_pos.ne']
    rw [Real.rpow_def_of_pos hn_rpos]
    exact Real.exp_le_exp.mpr (by linarith)
  have hpow_comb :
      (n : ℝ) * (n : ℝ) ^ (-(2 / (d : ℝ))) * (n : ℝ) ^ (-(β + γ / 2)) = (n : ℝ) ^ (γ / 2) := by
    calc (n : ℝ) * (n : ℝ) ^ (-(2 / (d : ℝ))) * (n : ℝ) ^ (-(β + γ / 2))
        = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(2 / (d : ℝ))) * (n : ℝ) ^ (-(β + γ / 2)) := by
          rw [Real.rpow_one]
      _ = (n : ℝ) ^ (1 + -(2 / (d : ℝ)) + -(β + γ / 2)) := by
          rw [← Real.rpow_add hn_rpos, ← Real.rpow_add hn_rpos]
      _ = (n : ℝ) ^ (γ / 2) := by congr 1; dsimp only [γ]; ring
  calc A * (n : ℝ) ^ (γ / 2)
      = (c_vol * ((criticalRadiusDenomCoeff d) ^ (-(2 / (d : ℝ))) * (n : ℝ) ^ (-(2 / (d : ℝ))))) *
          ((n : ℝ) * ((n : ℝ) ^ (-(β + γ / 2)) / (k ! : ℝ))) := by
        dsimp only [A]
        rw [← hpow_comb]
        ring
    _ ≤ (c_vol * r ^ 2) * ((n : ℝ) * (Real.exp (-(β * L)) / (k ! : ℝ))) := by
        have hfac : 0 < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
        refine mul_le_mul
          (mul_le_mul_of_nonneg_left hr2_ge hc_vol.le)
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hexp_ge hfac.le) hn_rpos.le)
          (by positivity) (by positivity)
    _ ≤ (volume : Measure (EuclideanSpaceDim d)).real (T r) *
          ((n : ℝ) * (Real.exp (-(β * L)) / (k ! : ℝ))) := by
        exact mul_le_mul_of_nonneg_right (hvol hr_pos hr_lt1) (by positivity)
    _ = (n : ℝ) * ((volume : Measure (EuclideanSpaceDim d)).real (T r) *
          (Real.exp (-(β * L)) / (k ! : ℝ))) := by ring
    _ ≤ (n : ℝ) * ∫ x in Ω, psiNodeDegree d Ω k n r x :=
        mul_le_mul_of_nonneg_left hint_lower hn_rpos.le

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul]
    have h1 : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
    rw [h1]
    have hexp := Real.exp_one_lt_d9
    linarith
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hsq

private lemma exp_one_eighth_le_seven_sixths : Real.exp (1 / 8 : ℝ) ≤ 7 / 6 := by
  have hpow : Real.exp (1 / 8 : ℝ) ^ 8 ≤ (7 / 6 : ℝ) ^ 8 := by
    rw [← Real.exp_nat_mul]
    have h1 : (8 : ℕ) * (1 / 8 : ℝ) = 1 := by norm_num
    rw [h1]
    have hexp := Real.exp_one_lt_d9
    norm_num at hexp ⊢
    linarith
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow

/-- For every dimension $d \ge 3$, degree $k \ge 0$, and shift $\xi \in \mathbb{R}$, the scaled
Poisson degree-$k$ integral over the right-triangular prism `prismRegion d` diverges to $+\infty$
along the critical radius sequence `criticalRadiusSeq d k ξ`. -/
theorem tendsto_mul_integral_psiNodeDegree_prismRegion_atTop {d : ℕ} (hd : 3 ≤ d) (k : ℕ)
    (ξ : ℝ) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) * ∫ x in prismRegion d,
        psiNodeDegree d (prismRegion d) k n (criticalRadiusSeq d k ξ n) x)
      atTop atTop := by
  set ε : ℝ := 1 / (4 * (d : ℝ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hε_pos : 0 < ε := by positivity
  have hpow_le : (1 + 2 * ε) ^ d ≤ 2 := by
    have h1 : 1 + 2 * ε ≤ Real.exp (2 * ε) := by linarith [Real.add_one_le_exp (2 * ε)]
    calc (1 + 2 * ε) ^ d
        ≤ Real.exp (2 * ε) ^ d := pow_le_pow_left₀ (by positivity) h1 d
      _ = Real.exp ((d : ℝ) * (2 * ε)) := (Real.exp_nat_mul (2 * ε) d).symm
      _ = Real.exp (1 / 2 : ℝ) := by
          congr 1
          dsimp only [ε]
          field_simp [hd_pos.ne']
          norm_num
      _ ≤ 2 := exp_half_le_two
  have hβ_lt :
      ((1 + 2 * ε) ^ d / 12) * (2 * ((d : ℝ) - 1) / (d : ℝ)) < 1 - 2 / (d : ℝ) := by
    have hfac_pos : 0 < 2 * ((d : ℝ) - 1) / (d : ℝ) := div_pos (by linarith) hd_pos
    calc ((1 + 2 * ε) ^ d / 12) * (2 * ((d : ℝ) - 1) / (d : ℝ))
        ≤ (2 / 12 : ℝ) * (2 * ((d : ℝ) - 1) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow_le (by norm_num))
            hfac_pos.le
      _ < 1 - 2 / (d : ℝ) := by
          have hdiff :
              (1 - 2 / (d : ℝ)) - (2 / 12 : ℝ) * (2 * ((d : ℝ) - 1) / (d : ℝ)) =
                (2 * (d : ℝ) - 5) / (3 * (d : ℝ)) := by
            field_simp [hd_pos.ne']
            ring
          have hpos : 0 < (2 * (d : ℝ) - 5) / (3 * (d : ℝ)) := div_pos (by linarith) (by linarith)
          linarith
  refine tendsto_mul_integral_psiNodeDegree_of_edgeTube hd
    (isUnitVolumeCompactRegion_prismRegion hd) (satisfiesAssumptionI_prismRegion hd) k ξ
    (fun r ↦ prismEdgeTube d ε r) (r₁ := 1 / 8)
    (c_vol := ε ^ 2 / 16 * (1 / 2 : ℝ) ^ (d - 2)) (α := (1 + 2 * ε) ^ d / 12)
    (by norm_num) (by positivity) (by positivity) hβ_lt
    (fun r hr0 hr1 ↦ prismEdgeTube_subset (by
      have hε_le : ε ≤ 1 := by
        dsimp only [ε]
        rw [div_le_one (by linarith)]
        linarith
      nlinarith) hr0.le)
    (fun r _ _ ↦ measurableSet_prismEdgeTube d ε r)
    (fun r hr0 hr1 ↦ by
      rw [volume_real_prismEdgeTube hd hε_pos hr0 (by linarith)]
      have hpow : (1 / 2 : ℝ) ^ (d - 2) ≤ (1 - 4 * r) ^ (d - 2) :=
        pow_le_pow_left₀ (by norm_num) (by linarith) (d - 2)
      calc ε ^ 2 / 16 * (1 / 2 : ℝ) ^ (d - 2) * r ^ 2
          = ((ε * r) ^ 2 / 16) * (1 / 2 : ℝ) ^ (d - 2) := by ring
        _ ≤ ((ε * r) ^ 2 / 16) * (1 - 4 * r) ^ (d - 2) :=
            mul_le_mul_of_nonneg_left hpow (by positivity))
    (fun r hr0 _ x hx ↦ by
      rw [div_mul_eq_mul_div]
      exact ballRegionVolume_prismRegion_le_on_edgeTube hd hε_pos hr0 hx)

/-- For every dimension $d \ge 4$, degree $k \ge 0$, and shift $\xi \in \mathbb{R}$, the scaled
Poisson degree-$k$ integral over the unit hypercube `unitCubeRegion d` diverges to $+\infty$ along
the critical radius sequence `criticalRadiusSeq d k ξ`. -/
theorem tendsto_mul_integral_psiNodeDegree_unitCubeRegion_atTop {d : ℕ} (hd : 4 ≤ d) (k : ℕ)
    (ξ : ℝ) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) * ∫ x in unitCubeRegion d,
        psiNodeDegree d (unitCubeRegion d) k n (criticalRadiusSeq d k ξ n) x)
      atTop atTop := by
  set ε : ℝ := 1 / (16 * (d : ℝ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hε_pos : 0 < ε := by positivity
  have hpow_le : (1 + 2 * ε) ^ d ≤ 7 / 6 := by
    have h1 : 1 + 2 * ε ≤ Real.exp (2 * ε) := by linarith [Real.add_one_le_exp (2 * ε)]
    calc (1 + 2 * ε) ^ d
        ≤ Real.exp (2 * ε) ^ d := pow_le_pow_left₀ (by positivity) h1 d
      _ = Real.exp ((d : ℝ) * (2 * ε)) := (Real.exp_nat_mul (2 * ε) d).symm
      _ = Real.exp (1 / 8 : ℝ) := by
          congr 1
          dsimp only [ε]
          field_simp [hd_pos.ne']
          norm_num
      _ ≤ 7 / 6 := exp_one_eighth_le_seven_sixths
  have hβ_lt :
      ((1 + 2 * ε) ^ d / 4) * (2 * ((d : ℝ) - 1) / (d : ℝ)) < 1 - 2 / (d : ℝ) := by
    have hfac_pos : 0 < 2 * ((d : ℝ) - 1) / (d : ℝ) := div_pos (by linarith) hd_pos
    calc ((1 + 2 * ε) ^ d / 4) * (2 * ((d : ℝ) - 1) / (d : ℝ))
        ≤ ((7 / 6 : ℝ) / 4) * (2 * ((d : ℝ) - 1) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow_le (by norm_num))
            hfac_pos.le
      _ < 1 - 2 / (d : ℝ) := by
          have hdiff :
              (1 - 2 / (d : ℝ)) - ((7 / 6 : ℝ) / 4) * (2 * ((d : ℝ) - 1) / (d : ℝ)) =
                (5 * (d : ℝ) - 17) / (12 * (d : ℝ)) := by
            field_simp [hd_pos.ne']
            ring
          have hpos : 0 < (5 * (d : ℝ) - 17) / (12 * (d : ℝ)) :=
            div_pos (by linarith) (by linarith)
          linarith
  refine tendsto_mul_integral_psiNodeDegree_of_edgeTube (by omega)
    (isUnitVolumeCompactRegion_unitCubeRegion (by omega))
    (satisfiesAssumptionI_unitCubeRegion (by omega)) k ξ
    (fun r ↦ cubeEdgeTube d ε r) (r₁ := 1 / 8)
    (c_vol := ε ^ 2 * (1 / 2 : ℝ) ^ (d - 2)) (α := (1 + 2 * ε) ^ d / 4)
    (by norm_num) (by positivity) (by positivity) hβ_lt
    (fun r hr0 hr1 ↦ cubeEdgeTube_subset (by
      have hε_le : ε ≤ 1 := by
        dsimp only [ε]
        rw [div_le_one (by linarith)]
        linarith
      nlinarith) hr0.le)
    (fun r _ _ ↦ measurableSet_cubeEdgeTube d ε r)
    (fun r hr0 hr1 ↦ by
      rw [volume_real_cubeEdgeTube (by omega) hε_pos hr0 (by linarith)]
      have hpow : (1 / 2 : ℝ) ^ (d - 2) ≤ (1 - 4 * r) ^ (d - 2) :=
        pow_le_pow_left₀ (by norm_num) (by linarith) (d - 2)
      calc ε ^ 2 * (1 / 2 : ℝ) ^ (d - 2) * r ^ 2
          = (ε * r) ^ 2 * (1 / 2 : ℝ) ^ (d - 2) := by ring
        _ ≤ (ε * r) ^ 2 * (1 - 4 * r) ^ (d - 2) :=
            mul_le_mul_of_nonneg_left hpow (by positivity))
    (fun r hr0 _ x hx ↦ by
      rw [div_mul_eq_mul_div]
      exact ballRegionVolume_unitCubeRegion_le_on_edgeTube (by omega) hε_pos hr0 hx)

/-! ### Refutations of the Higher-Dimensional Integral Claims -/

/-- Refutation of the higher-dimensional explicit integral limit claim for all $d \ge 3$,
$k \ge 0$, and $c \in \mathbb{R}$ (in particular every $c > 0$), retaining every standing and
local hypothesis (compactness, unit volume, positive finite boundary area, convexity, simple
connectivity, Assumption I, and the exact scaling equation). -/
theorem refute_proposition_explicit_form {d : ℕ} (hd : 3 ≤ d) (k : ℕ) (c : ℝ) :
    ¬ (∀ (Ω : Set (EuclideanSpaceDim d)) (ξ : ℝ),
        IsUnitVolumeCompactRegion d Ω →
        Convex ℝ Ω →
        IsSimplyConnected Ω →
        SatisfiesAssumptionI d Ω →
        IsScalingSolution d (boundaryArea d Ω) k c ξ →
        Tendsto (fun n : ℕ ↦
          (n : ℝ) * ∫ x in Ω, psiNodeDegree d Ω k n (criticalRadiusSeq d k ξ n) x)
          atTop (𝓝 (Real.exp (-c)))) := by
  intro h
  set ξ : ℝ := scalingParam d (boundaryArea d (prismRegion d)) k c
  have hconv :
      Tendsto (fun n : ℕ ↦
        (n : ℝ) * ∫ x in prismRegion d,
          psiNodeDegree d (prismRegion d) k n (criticalRadiusSeq d k ξ n) x)
        atTop (𝓝 (Real.exp (-c))) :=
    h (prismRegion d) ξ (isUnitVolumeCompactRegion_prismRegion hd) (convex_prismRegion d)
      (isSimplyConnected_prismRegion d) (satisfiesAssumptionI_prismRegion hd)
      (isScalingSolution_scalingParam (by omega)
        (isUnitVolumeCompactRegion_prismRegion hd).boundaryArea_pos k c)
  have hdiv := tendsto_mul_integral_psiNodeDegree_prismRegion_atTop hd k ξ
  exact not_tendsto_nhds_of_tendsto_atTop hdiv (Real.exp (-c)) hconv

/-- Refutation of the literal statement of the higher-dimensional integral limit claim (without
extra convexity, simple connectivity, or Assumption I hypotheses) for all $d \ge 3$, $k \ge 0$,
and $c \in \mathbb{R}$. -/
theorem refute_proposition_explicit_form_literal {d : ℕ} (hd : 3 ≤ d) (k : ℕ) (c : ℝ) :
    ¬ (∀ (Ω : Set (EuclideanSpaceDim d)) (ξ : ℝ),
        IsUnitVolumeCompactRegion d Ω →
        IsScalingSolution d (boundaryArea d Ω) k c ξ →
        Tendsto (fun n : ℕ ↦
          (n : ℝ) * ∫ x in Ω, psiNodeDegree d Ω k n (criticalRadiusSeq d k ξ n) x)
          atTop (𝓝 (Real.exp (-c)))) := by
  intro h
  exact refute_proposition_explicit_form hd k c fun Ω ξ hΩ _ _ _ hξ ↦ h Ω ξ hΩ hξ

/-- Refutation of the higher-dimensional integral limit claim on the canonical unit hypercube
$[0, 1]^d$ for all $d \ge 4$, $k \ge 0$, and $c \in \mathbb{R}$. -/
theorem refute_proposition_explicit_form_unitCube {d : ℕ} (hd : 4 ≤ d) (k : ℕ) (c : ℝ) :
    ¬ Tendsto (fun n : ℕ ↦
        (n : ℝ) * ∫ x in unitCubeRegion d,
          psiNodeDegree d (unitCubeRegion d) k n
            (criticalRadiusSeq d k (scalingParam d (boundaryArea d (unitCubeRegion d)) k c) n) x)
        atTop (𝓝 (Real.exp (-c))) := by
  intro hconv
  exact not_tendsto_nhds_of_tendsto_atTop
    (tendsto_mul_integral_psiNodeDegree_unitCubeRegion_atTop hd k _) (Real.exp (-c)) hconv

/-- Refutation of the 3-dimensional integral limit claim for every $k \ge 0$ and $c \in \mathbb{R}$,
retaining compactness, unit volume, positive finite boundary area, convexity, simple connectivity,
Assumption I, and the 3-dimensional scaling equation. -/
theorem refute_theorem2_eq4 (k : ℕ) (c : ℝ) :
    ¬ (∀ (Ω : Set (EuclideanSpaceDim 3)) (ξ : ℝ),
        IsUnitVolumeCompactRegion 3 Ω →
        Convex ℝ Ω →
        IsSimplyConnected Ω →
        SatisfiesAssumptionI 3 Ω →
        IsScalingSolution3D (boundaryArea 3 Ω) k c ξ →
        Tendsto (fun n : ℕ ↦
          (n : ℝ) * ∫ x in Ω, psiNodeDegree 3 Ω k n (criticalRadiusSeq3D k ξ n) x)
          atTop (𝓝 (Real.exp (-c)))) := by
  intro h
  refine refute_proposition_explicit_form (d := 3) le_rfl k c fun Ω ξ hΩ hcvx hsc hAI hξ ↦ ?_
  have h3 := h Ω ξ hΩ hcvx hsc hAI ((isScalingSolution_three_iff _ k c ξ).mp hξ)
  refine h3.congr fun n ↦ ?_
  simp only [criticalRadiusSeq_three_eq]

/-- Counterexample to the monotonicity inequality claimed in the squeezing argument: for every
$d \ge 3$, there exist compact convex regions $\Omega_1 \subseteq \Omega_2 \subset \mathbb{R}^d$,
an integer $n$, and a radius $r > 0$ such that
$n \int_{\Omega_2} \psi^0_{n, r}(x) \, \mathrm{d}x <
n \int_{\Omega_1} \psi^0_{n, r}(x) \, \mathrm{d}x$. -/
theorem refute_sec33_squeezing_inequality {d : ℕ} (hd : 3 ≤ d) :
    ∃ (Ω₁ Ω₂ : Set (EuclideanSpaceDim d)) (n : ℕ) (r : ℝ),
      IsCompact Ω₁ ∧ IsCompact Ω₂ ∧ Convex ℝ Ω₁ ∧ Convex ℝ Ω₂ ∧ Ω₁ ⊆ Ω₂ ∧ 0 < r ∧
      (n : ℝ) * ∫ x in Ω₂, psiNodeDegree d Ω₂ 0 n r x <
        (n : ℝ) * ∫ x in Ω₁, psiNodeDegree d Ω₁ 0 n r x := by
  set Ω₁ : Set (EuclideanSpaceDim d) := Metric.closedBall 0 1
  set Ω₂ : Set (EuclideanSpaceDim d) := Metric.closedBall 0 2
  have hv₁_pos : 0 < unitBallVolume d := unitBallVolume_pos d
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / unitBallVolume d)
  have ht₁_ge : 1 ≤ (n : ℝ) * unitBallVolume d := by
    have hlt : 1 < (n : ℝ) * unitBallVolume d := (div_lt_iff₀ hv₁_pos).mp hn
    exact hlt.le
  refine ⟨Ω₁, Ω₂, n, 5, isCompact_closedBall 0 1, isCompact_closedBall 0 2,
    convex_closedBall 0 1, convex_closedBall 0 2,
    Metric.closedBall_subset_closedBall (by norm_num), by norm_num, ?_⟩
  have hvol₁ : (volume : Measure (EuclideanSpaceDim d)).real Ω₁ = unitBallVolume d := by
    rw [volume_real_closedBall_eq_ballVolume (by omega) 0 (by norm_num), ballVolume_one]
  have hvol₂ :
      (volume : Measure (EuclideanSpaceDim d)).real Ω₂ = (2 : ℝ) ^ d * unitBallVolume d := by
    rw [volume_real_closedBall_eq_ballVolume (by omega) 0 (by norm_num),
      ballVolume_eq_unitBallVolume_mul_pow, mul_comm]
  have hpsi₁ :
      ∀ x ∈ Ω₁, psiNodeDegree d Ω₁ 0 n 5 x = Real.exp (-((n : ℝ) * unitBallVolume d)) := by
    intro x hx
    have hsub : Ω₁ ⊆ Metric.ball x 5 := fun y hy ↦ by
      rw [Metric.mem_ball]
      have hx' : dist x 0 ≤ 1 := Metric.mem_closedBall.mp hx
      have hy' : dist y 0 ≤ 1 := Metric.mem_closedBall.mp hy
      calc dist y x ≤ dist y 0 + dist 0 x := dist_triangle y 0 x
        _ = dist y 0 + dist x 0 := by rw [dist_comm 0 x]
        _ ≤ 1 + 1 := add_le_add hy' hx'
        _ < 5 := by norm_num
    rw [psiNodeDegree_def, ballRegionVolume_def, Set.inter_eq_right.mpr hsub, hvol₁]
    simp
  have hpsi₂ :
      ∀ x ∈ Ω₂,
        psiNodeDegree d Ω₂ 0 n 5 x =
          Real.exp (-((n : ℝ) * ((2 : ℝ) ^ d * unitBallVolume d))) := by
    intro x hx
    have hsub : Ω₂ ⊆ Metric.ball x 5 := fun y hy ↦ by
      rw [Metric.mem_ball]
      have hx' : dist x 0 ≤ 2 := Metric.mem_closedBall.mp hx
      have hy' : dist y 0 ≤ 2 := Metric.mem_closedBall.mp hy
      calc dist y x ≤ dist y 0 + dist 0 x := dist_triangle y 0 x
        _ = dist y 0 + dist x 0 := by rw [dist_comm 0 x]
        _ ≤ 2 + 2 := add_le_add hy' hx'
        _ < 5 := by norm_num
    rw [psiNodeDegree_def, ballRegionVolume_def, Set.inter_eq_right.mpr hsub, hvol₂]
    simp
  have hint₁ :
      ∫ x in Ω₁, psiNodeDegree d Ω₁ 0 n 5 x =
        unitBallVolume d * Real.exp (-((n : ℝ) * unitBallVolume d)) := by
    rw [setIntegral_congr_fun measurableSet_closedBall hpsi₁, setIntegral_const, smul_eq_mul,
      hvol₁]
  have hint₂ :
      ∫ x in Ω₂, psiNodeDegree d Ω₂ 0 n 5 x =
        (2 : ℝ) ^ d * unitBallVolume d *
          Real.exp (-((n : ℝ) * ((2 : ℝ) ^ d * unitBallVolume d))) := by
    rw [setIntegral_congr_fun measurableSet_closedBall hpsi₂, setIntegral_const, smul_eq_mul,
      hvol₂]
  rw [hint₁, hint₂]
  set t₁ : ℝ := (n : ℝ) * unitBallVolume d
  have ht₁_pos : 0 < t₁ := by linarith
  have h2d_ge : (8 : ℝ) ≤ (2 : ℝ) ^ d := by
    have : (2 : ℝ) ^ (3 : ℕ) ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
    norm_num at this
    exact this
  set u : ℝ := ((2 : ℝ) ^ d - 1) * t₁
  have hu_pos : 0 < u := mul_pos (by linarith) ht₁_pos
  have h2d_lt_exp : (2 : ℝ) ^ d < Real.exp u := by
    have hle : (2 : ℝ) ^ d ≤ u + 1 := by
      dsimp only [u]
      nlinarith
    exact lt_of_le_of_lt hle (Real.add_one_lt_exp hu_pos.ne')
  have hmain :
      (2 : ℝ) ^ d * (t₁ * Real.exp (-((2 : ℝ) ^ d * t₁))) <
        Real.exp u * (t₁ * Real.exp (-((2 : ℝ) ^ d * t₁))) :=
    mul_lt_mul_of_pos_right h2d_lt_exp (mul_pos ht₁_pos (Real.exp_pos _))
  have hrhs :
      Real.exp u * (t₁ * Real.exp (-((2 : ℝ) ^ d * t₁))) = t₁ * Real.exp (-t₁) := by
    calc Real.exp u * (t₁ * Real.exp (-((2 : ℝ) ^ d * t₁)))
        = t₁ * (Real.exp u * Real.exp (-((2 : ℝ) ^ d * t₁))) := by ring
      _ = t₁ * Real.exp (u + -((2 : ℝ) ^ d * t₁)) := by rw [← Real.exp_add]
      _ = t₁ * Real.exp (-t₁) := by
          congr 2
          dsimp only [u]
          ring
  have hlhs :
      (n : ℝ) * ((2 : ℝ) ^ d * unitBallVolume d *
        Real.exp (-((n : ℝ) * ((2 : ℝ) ^ d * unitBallVolume d)))) =
        (2 : ℝ) ^ d * (t₁ * Real.exp (-((2 : ℝ) ^ d * t₁))) := by
    dsimp only [t₁]
    ring_nf
  have hrhs' :
      (n : ℝ) * (unitBallVolume d * Real.exp (-((n : ℝ) * unitBallVolume d))) =
        t₁ * Real.exp (-t₁) := by
    dsimp only [t₁]
    ring
  rw [hlhs, hrhs', ← hrhs]
  exact hmain

end Papers.arxiv_2507_11879
