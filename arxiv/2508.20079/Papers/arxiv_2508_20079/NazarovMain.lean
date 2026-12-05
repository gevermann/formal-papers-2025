module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivam Nadimpalli, Caleb Pascale, "On the
   Maximal Gaussian Perimeter of Convex Sets, Revisited", arXiv:2508.20079v1,
   https://arxiv.org/abs/2508.20079v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20079.BallBound
public import Papers.arxiv_2508_20079.ConvexInfluence
public import Papers.arxiv_2508_20079.GaussianTails
public import Papers.arxiv_2508_20079.NazarovAsymptotics
public import Papers.arxiv_2508_20079.NazarovConstruction
public import Papers.arxiv_2508_20079.NazarovSharpAsymptotics

import PaperLib.Probability.Distributions.ChiSquaredLimit
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Main Theorems: Ball's Upper Bound and Nazarov's Lower Bound

This module collects the unconditional capstone theorems of Nadimpalli and Pascale
(*On the Maximal Gaussian Perimeter of Convex Sets, Revisited*, `arXiv:2508.20079`), combining
the results proved in `BallBound`, `NazarovConstruction`, and `NazarovSharpAsymptotics` under
standard Lean axioms:

* `Papers.arxiv_2508_20079.ball_theorem`: Keith Ball's upper bound
  $\Gamma(n) \le 4 n^{1/4}$ (`thm:ball`).
* `Papers.arxiv_2508_20079.exists_nazarovPolytope_sharp_ge`: eventual existence of convex sets
  with Gaussian surface area at least $e^{-5/4} n^{1/4}$.
* `Papers.arxiv_2508_20079.nazarov_theorem_ereal` and
  `Papers.arxiv_2508_20079.nazarov_theorem`: Nazarov's asymptotic lower bound
  $\liminf_{n \to \infty} \Gamma(n) / n^{1/4} \ge e^{-5/4}$ (`thm:naz`) in both `EReal` and
  real-valued forms.
* `Papers.arxiv_2508_20079.liminf_maxConvexGSA_div_le_four`: upper bound
  $\liminf_{n \to \infty} \Gamma(n) / n^{1/4} \le 4$.
* `Papers.arxiv_2508_20079.abs_totalConvexInfluence_le_sqrt_two_mul_dim`: symmetric bound
  $|\mathbf{TInf}[K]| \le \sqrt{2n}$ for all measurable $K \subseteq \mathbb{R}^n$.
* `Papers.arxiv_2508_20079.gaussianPolytope_integral_good_bad_le`,
  `Papers.arxiv_2508_20079.gaussianPolytope_expected_influence_ge`,
  `Papers.arxiv_2508_20079.gaussianPolytope_bad_event_exp_decay`,
  `Papers.arxiv_2508_20079.gaussianPolytope_good_event_gsa_bound`, and
  `Papers.arxiv_2508_20079.exists_good_gaussianPolytope_gaussianSurfaceArea_ge`: complete
  Gaussian polytope warmup (`subsec:warmup`, `eq:ortlieb`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2508_20079

private lemma maxConvexGSA_div_isCoboundedUnder :
    Filter.atTop.IsCoboundedUnder (· ≥ ·)
      (fun n : ℕ ↦ maxConvexGSA n / (n : ℝ) ^ ((1 : ℝ) / 4)) := by
  refine ⟨4, fun a ha ↦ ?_⟩
  obtain ⟨n, hn, ha_n⟩ := (Filter.Eventually.and (eventually_ge_atTop (1 : ℕ)) ha).exists
  have hq : 0 < (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  exact ha_n.trans ((div_le_iff₀ hq).mpr (maxConvexGSA_le_four_mul n))

/-- **Ball's theorem**: for every dimension `n : ℕ`, $\Gamma(n) \le 4 n^{1/4}$. -/
theorem ball_theorem (n : ℕ) : maxConvexGSA n ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) :=
  maxConvexGSA_le_four_mul n

/-- Sharp eventual existence of convex sets from Nazarov's construction: for all sufficiently large
`n`, there exists a convex polytope $K \subseteq \mathbb{R}^n$ with
$\mathrm{GSA}(K) \ge e^{-5/4} n^{1/4}$. -/
theorem exists_nazarovPolytope_sharp_ge :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ K : Set (EuclideanSpace ℝ (Fin n)),
        Convex ℝ K ∧
          Real.exp (-(5 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) ≤ gaussianSurfaceArea n K := by
  filter_upwards [eventually_ge_atTop (4 : ℕ), eventually_nazarovSharpS_pos,
    eventually_nazarovExpectedInfluenceRHS_sharp_ge] with n hn4 hs hRHS
  exact exists_nazarovPolytope_gaussianSurfaceArea_ge_of_expectation_ge hn4 hs hRHS

/-- Eventually, $\Gamma(n) \ge e^{-5/4} n^{1/4}$. -/
theorem eventually_nazarov_lower_bound :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp (-(5 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) ≤ maxConvexGSA n := by
  filter_upwards [exists_nazarovPolytope_sharp_ge] with n ⟨K, hKc, hK⟩
  exact hK.trans (gaussianSurfaceArea_le_maxConvexGSA hKc)

/-- **Nazarov's theorem** (extended-real `liminf` form):
$\liminf_{n \to \infty} \Gamma(n) / n^{1/4} \ge e^{-5/4}$ in `EReal`. -/
theorem nazarov_theorem_ereal :
    (Real.exp (-(5 : ℝ) / 4) : EReal) ≤
      Filter.liminf (fun n : ℕ ↦ ((maxConvexGSA n / (n : ℝ) ^ ((1 : ℝ) / 4) : ℝ) : EReal))
        Filter.atTop := by
  refine Filter.le_liminf_of_le (h := ?_)
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_nazarov_lower_bound] with n hn hle
  have hq : 0 < (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hq).mpr hle)

/-- **Nazarov's theorem**: $\liminf_{n \to \infty} \Gamma(n) / n^{1/4} \ge e^{-5/4}$. -/
theorem nazarov_theorem :
    Real.exp (-(5 : ℝ) / 4) ≤
      Filter.liminf (fun n : ℕ ↦ maxConvexGSA n / (n : ℝ) ^ ((1 : ℝ) / 4)) Filter.atTop := by
  refine Filter.le_liminf_of_le maxConvexGSA_div_isCoboundedUnder ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_nazarov_lower_bound] with n hn hle
  have hq : 0 < (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  exact (le_div_iff₀ hq).mpr hle

/-- Constant-factor real-valued `liminf` lower bound from the thin-shell analysis: there exists
`c > 0` with $c \le \liminf_{n \to \infty} \Gamma(n) / n^{1/4}$. -/
theorem maxConvexGSA_pos_const_liminf :
    ∃ c : ℝ, 0 < c ∧
      c ≤ Filter.liminf (fun n : ℕ ↦ maxConvexGSA n / (n : ℝ) ^ ((1 : ℝ) / 4)) Filter.atTop := by
  obtain ⟨c, hc_pos, hc_ev⟩ := eventually_pos_const_le_maxConvexGSA
  refine ⟨c, hc_pos, Filter.le_liminf_of_le maxConvexGSA_div_isCoboundedUnder ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hc_ev] with n hn hle
  have hq : 0 < (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  exact (le_div_iff₀ hq).mpr hle

/-- Upper `liminf` bound from Ball's theorem:
$\liminf_{n \to \infty} \Gamma(n) / n^{1/4} \le 4$. -/
theorem liminf_maxConvexGSA_div_le_four :
    Filter.liminf (fun n : ℕ ↦ maxConvexGSA n / (n : ℝ) ^ ((1 : ℝ) / 4)) Filter.atTop ≤ 4 := by
  have hbdd : Filter.atTop.IsBoundedUnder (· ≥ ·)
      (fun n : ℕ ↦ maxConvexGSA n / (n : ℝ) ^ ((1 : ℝ) / 4)) := by
    refine ⟨0, eventually_ge_atTop (1 : ℕ) |>.mono fun n hn ↦ ?_⟩
    have hq : 0 < (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    exact div_nonneg (maxConvexGSA_nonneg n) hq.le
  refine Filter.liminf_le_of_le hbdd fun b hb ↦ ?_
  obtain ⟨n, hn, hbn, hn4⟩ :=
    (Filter.Eventually.and (eventually_ge_atTop (1 : ℕ))
      (Filter.Eventually.and hb (eventually_ge_atTop (1 : ℕ)))).exists
  have hq : 0 < (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  exact hbn.trans ((div_le_iff₀ hq).mpr (maxConvexGSA_le_four_mul n))

private lemma totalConvexInfluence_univ (n : ℕ) : totalConvexInfluence n Set.univ = 0 := by
  rw [totalConvexInfluence_apply]
  have hev :
      (fun t : ℝ ↦
        gaussianVol n ((1 + t) • (Set.univ : Set (EuclideanSpace ℝ (Fin n))))) =ᶠ[𝓝 (0 : ℝ)]
      fun _ : ℝ ↦ (1 : ℝ) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at ht
    have ht0 : (1 + t) ≠ 0 := by linarith
    rw [Set.smul_set_univ₀ ht0, gaussianVol_apply, probReal_univ]
  exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hev).deriv

/-- Two-sided dimension bound on total convex influence: $|\mathbf{TInf}[K]| \le \sqrt{2n}$ for
every measurable set $K \subseteq \mathbb{R}^n$. -/
theorem abs_totalConvexInfluence_le_sqrt_two_mul_dim {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : MeasurableSet K) :
    |totalConvexInfluence n K| ≤ Real.sqrt (2 * (n : ℝ)) := by
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))
  have hint_sub : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (n : ℝ) - ‖x‖ ^ 2) γ :=
    (integrable_const (n : ℝ)).sub <| by
      simpa using (IsGaussian.memLp_two_id (μ := γ)).integrable_norm_rpow
        (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  have hsum_zero : totalConvexInfluence n K + totalConvexInfluence n Kᶜ = 0 := by
    rw [totalConvexInfluence_eq_setIntegral hK, totalConvexInfluence_eq_setIntegral hK.compl,
      integral_add_compl hK hint_sub, ← setIntegral_univ,
      ← totalConvexInfluence_eq_setIntegral MeasurableSet.univ, totalConvexInfluence_univ]
  have h1 := totalConvexInfluence_le_sqrt_two_mul_dim hK
  have h2 := totalConvexInfluence_le_sqrt_two_mul_dim hK.compl
  rw [abs_le]
  exact ⟨by linarith, h1⟩

private lemma integrable_totalConvexInfluence_gaussianPolytope {n s : ℕ} (w : ℝ) :
    Integrable (fun g ↦ totalConvexInfluence n (gaussianPolytope w g))
      (gaussianPolytopeMeasure n s) := by
  let μ := gaussianPolytopeMeasure n s
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))
  let S : Set ((Fin s → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)) :=
    {p | p.2 ∈ gaussianPolytope w p.1}
  have hS_meas : MeasurableSet S := by
    rw [show S = ⋂ i : Fin s, {p : (Fin s → EuclideanSpace ℝ (Fin n)) ×
        EuclideanSpace ℝ (Fin n) | inner ℝ p.2 (p.1 i) ≤ w} by ext p; simp [S]]
    exact MeasurableSet.iInter fun i ↦
      (isClosed_le (continuous_snd.inner ((continuous_apply i).comp continuous_fst))
        continuous_const).measurableSet
  have hfn_eq : (fun g ↦ totalConvexInfluence n (gaussianPolytope w g)) =
      fun g ↦ ∫ x, S.indicator (fun p ↦ (n : ℝ) - ‖p.2‖ ^ 2) (g, x) ∂γ := by
    ext g
    rw [totalConvexInfluence_eq_setIntegral (measurableSet_gaussianPolytope w g),
      ← integral_indicator (measurableSet_gaussianPolytope w g)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hmem : (g, x) ∈ S ↔ x ∈ gaussianPolytope w g := Iff.rfl
    dsimp only
    by_cases hx : x ∈ gaussianPolytope w g
    · rw [indicator_of_mem hx, indicator_of_mem (hmem.mpr hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (fun h ↦ hx (hmem.mp h))]
  rw [hfn_eq]
  have haesm : AEStronglyMeasurable
      (fun g ↦ ∫ x, S.indicator (fun p ↦ (n : ℝ) - ‖p.2‖ ^ 2) (g, x) ∂γ) μ :=
    ((continuous_const.sub ((continuous_norm.comp continuous_snd).pow 2)).stronglyMeasurable
      |>.indicator hS_meas).integral_prod_right'.aestronglyMeasurable
  refine Integrable.of_bound haesm (Real.sqrt (2 * (n : ℝ)))
    (Filter.Eventually.of_forall fun g ↦ ?_)
  have hsub : ∫ x, S.indicator (fun p ↦ (n : ℝ) - ‖p.2‖ ^ 2) (g, x) ∂γ =
      totalConvexInfluence n (gaussianPolytope w g) := (congrFun hfn_eq g).symm
  rw [hsub, Real.norm_eq_abs]
  exact abs_totalConvexInfluence_le_sqrt_two_mul_dim (measurableSet_gaussianPolytope w g)

/-- Good/bad norm-event expectation bound for the Gaussian polytope $\mathrm{Naz}'(w, s)$: for
`1 ≤ n`, `1 < c'`, and any `w : ℝ`, letting `good = {g | ∀ i, ‖g i‖ ≤ c' √n}`,
$\mathbb{E}[\mathbf{TInf}[\mathrm{Naz}'(w, s)]] \le
\int_{\mathrm{good}} \mathbf{TInf}[\mathrm{Naz}'(w, s)] + 2 s e^{-(c'-1)^2 n / 8} \sqrt{2n}$. -/
theorem gaussianPolytope_integral_good_bad_le {n s : ℕ} (hn : 1 ≤ n) {c' : ℝ} (hc' : 1 < c')
    (w : ℝ) :
    ∫ g, totalConvexInfluence n (gaussianPolytope w g) ∂gaussianPolytopeMeasure n s ≤
      (∫ g in {g : Fin s → EuclideanSpace ℝ (Fin n) |
          ∀ i : Fin s, ‖g i‖ ≤ c' * Real.sqrt (n : ℝ)},
        totalConvexInfluence n (gaussianPolytope w g) ∂gaussianPolytopeMeasure n s) +
        2 * (s : ℝ) * Real.exp (-(1 / 8 : ℝ) * (c' - 1) ^ 2 * (n : ℝ)) *
          Real.sqrt (2 * (n : ℝ)) := by
  let μ := gaussianPolytopeMeasure n s
  let good : Set (Fin s → EuclideanSpace ℝ (Fin n)) :=
    {g | ∀ i : Fin s, ‖g i‖ ≤ c' * Real.sqrt (n : ℝ)}
  have hgood_meas : MeasurableSet good := by
    rw [show good = ⋂ i : Fin s, {g : Fin s → EuclideanSpace ℝ (Fin n) |
        ‖g i‖ ≤ c' * Real.sqrt (n : ℝ)} by ext g; simp [good]]
    exact MeasurableSet.iInter fun i ↦
      (isClosed_le (continuous_norm.comp (continuous_apply i)) continuous_const).measurableSet
  have hint_fn := integrable_totalConvexInfluence_gaussianPolytope (n := n) (s := s) w
  have hbad_le :
      ∫ g in goodᶜ, totalConvexInfluence n (gaussianPolytope w g) ∂μ ≤
        2 * (s : ℝ) * Real.exp (-(1 / 8 : ℝ) * (c' - 1) ^ 2 * (n : ℝ)) *
          Real.sqrt (2 * (n : ℝ)) := by
    have h1 :
        ∫ g in goodᶜ, totalConvexInfluence n (gaussianPolytope w g) ∂μ ≤
          ∫ _ in goodᶜ, Real.sqrt (2 * (n : ℝ)) ∂μ :=
      setIntegral_mono_on hint_fn.integrableOn (integrableOn_const (hs := measure_ne_top _ _))
        hgood_meas.compl fun g _ ↦
          totalConvexInfluence_le_sqrt_two_mul_dim (measurableSet_gaussianPolytope w g)
    rw [setIntegral_const, smul_eq_mul] at h1
    have hprob : μ.real goodᶜ ≤
        2 * (s : ℝ) * Real.exp (-(1 / 8 : ℝ) * (c' - 1) ^ 2 * (n : ℝ)) := by
      have hg := gaussianPolytope_good_event_ge (s := s) hn hc'
      rw [probReal_compl_eq_one_sub (μ := μ) hgood_meas]
      linarith
    have h2 : μ.real goodᶜ * Real.sqrt (2 * (n : ℝ)) ≤
        2 * (s : ℝ) * Real.exp (-(1 / 8 : ℝ) * (c' - 1) ^ 2 * (n : ℝ)) *
          Real.sqrt (2 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hprob (Real.sqrt_nonneg _)
    exact h1.trans h2
  have hsplit := integral_add_compl hgood_meas hint_fn
  change ∫ g, totalConvexInfluence n (gaussianPolytope w g) ∂μ ≤
    (∫ g in good, totalConvexInfluence n (gaussianPolytope w g) ∂μ) + _
  linarith [hsplit, hbad_le]

/-- Width parameter $w_n = n^{3/4}$ for the Gaussian polytope $\mathrm{Naz}'(w_n, s_n)$. -/
def gaussianPolytopeWidth (n : ℕ) : ℝ := (n : ℝ) ^ ((3 : ℝ) / 4)

/-- Definitional unfolding lemma for `gaussianPolytopeWidth`. -/
theorem gaussianPolytopeWidth_def :
    gaussianPolytopeWidth = fun n : ℕ ↦ (n : ℝ) ^ ((3 : ℝ) / 4) := by
  delta gaussianPolytopeWidth; rfl

/-- Evaluation formula for `gaussianPolytopeWidth`. -/
@[simp]
theorem gaussianPolytopeWidth_apply (n : ℕ) :
    gaussianPolytopeWidth n = (n : ℝ) ^ ((3 : ℝ) / 4) := by
  delta gaussianPolytopeWidth; rfl

/-- Halfspace count parameter $s_n = \lfloor \sqrt{2\pi} \, n^{1/4} e^{\sqrt{n}/2} \rfloor$ for
the Gaussian polytope $\mathrm{Naz}'(w_n, s_n)$. -/
def gaussianPolytopeNumHalfspaces (n : ℕ) : ℕ :=
  Nat.floor
    (Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((1 : ℝ) / 4) * Real.exp (Real.sqrt (n : ℝ) / 2))

/-- Definitional unfolding lemma for `gaussianPolytopeNumHalfspaces`. -/
theorem gaussianPolytopeNumHalfspaces_def :
    gaussianPolytopeNumHalfspaces = fun n : ℕ ↦
      Nat.floor
        (Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((1 : ℝ) / 4) * Real.exp (Real.sqrt (n : ℝ) / 2)) := by
  delta gaussianPolytopeNumHalfspaces; rfl

/-- Evaluation formula for `gaussianPolytopeNumHalfspaces`. -/
@[simp]
theorem gaussianPolytopeNumHalfspaces_apply (n : ℕ) :
    gaussianPolytopeNumHalfspaces n =
      Nat.floor
        (Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((1 : ℝ) / 4) * Real.exp (Real.sqrt (n : ℝ) / 2)) := by
  delta gaussianPolytopeNumHalfspaces; rfl

private lemma one_sub_cdf_gaussianReal_eq_tail (t : ℝ) :
    1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t =
      (ProbabilityTheory.gaussianReal 0 1).real (Set.Ici t) := by
  rw [ProbabilityTheory.cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic,
    Set.compl_Iic, ← gaussianTail1D_Ici_eq_Ioi]

private lemma ae_ne_zero_stdGaussian_main {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n)
      ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)), x ≠ 0 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [ae_iff, show {x : EuclideanSpace ℝ (Fin n) | ¬x ≠ 0} = {0} by ext x; simp,
    stdGaussian_eq_withDensity, withDensity_apply _ (measurableSet_singleton 0)]
  simp

private def ortliebPsi (z : ℝ) : ℝ := max 0 (min 1 (4 * min (z + 3) (-z - 2)))

private lemma continuous_ortliebPsi : Continuous ortliebPsi := by
  unfold ortliebPsi; fun_prop

private lemma ortliebPsi_nonneg (z : ℝ) : 0 ≤ ortliebPsi z := le_max_left _ _

private lemma ortliebPsi_le_one (z : ℝ) : ortliebPsi z ≤ 1 := max_le zero_le_one (min_le_left _ _)

private lemma ortliebPsi_norm_le (z : ℝ) : ‖ortliebPsi z‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (ortliebPsi_nonneg z)]; exact ortliebPsi_le_one z

private lemma ortliebPsi_mem_Icc_of_ne_zero {z : ℝ} (hz : ortliebPsi z ≠ 0) :
    -3 ≤ z ∧ z ≤ -2 := by
  by_contra hnot
  have hmin : min (z + 3) (-z - 2) ≤ 0 := by
    by_cases h1 : -3 ≤ z
    · have h2 : -2 < z := lt_of_not_ge fun hle ↦ hnot ⟨h1, hle⟩
      exact (min_le_right _ _).trans (by linarith)
    · exact (min_le_left _ _).trans (by linarith)
  have h0 : ortliebPsi z = 0 := by
    have h4 : min 1 (4 * min (z + 3) (-z - 2)) ≤ 0 := (min_le_right _ _).trans (by linarith)
    exact max_eq_left h4
  exact hz h0

private lemma ortliebPsi_eq_one_of_mem_Ioc {z : ℝ} (hz : z ∈ Set.Ioc (-11 / 4 : ℝ) (-9 / 4)) :
    ortliebPsi z = 1 := by
  have h1 : 1 ≤ 4 * min (z + 3) (-z - 2) := by
    have ha : (1 / 4 : ℝ) ≤ z + 3 := by linarith [hz.1]
    have hb : (1 / 4 : ℝ) ≤ -z - 2 := by linarith [hz.2]
    have hm : (1 / 4 : ℝ) ≤ min (z + 3) (-z - 2) := le_min ha hb
    linarith
  simp only [ortliebPsi, min_eq_left h1, max_eq_right zero_le_one]

private def ortliebPsiBCF : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup ortliebPsi continuous_ortliebPsi 1
    ortliebPsi_norm_le

private lemma integral_ortliebPsiBCF_pos :
    0 < ∫ z : ℝ, ortliebPsiBCF z ∂ProbabilityTheory.gaussianReal 0 1 := by
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, ortliebPsiBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  have hint : Integrable (fun z : ℝ ↦ gaussianPDFReal 0 1 z * ortliebPsi z) volume := by
    refine (integrable_gaussianPDFReal 0 1).mono' ?_ ?_
    · exact ((measurable_gaussianPDFReal 0 1).mul
        continuous_ortliebPsi.measurable).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun z ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 1 z) (ortliebPsi_nonneg z))]
      exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 z) (ortliebPsi_le_one z)
  have hset_le :
      ∫ z in Set.Ioc (-11 / 4 : ℝ) (-9 / 4), gaussianPDFReal 0 1 z * ortliebPsi z ≤
        ∫ z : ℝ, gaussianPDFReal 0 1 z * ortliebPsi z :=
    setIntegral_le_integral hint
      (Filter.Eventually.of_forall fun z ↦
        mul_nonneg (gaussianPDFReal_nonneg 0 1 z) (ortliebPsi_nonneg z))
  let m : ℝ := gaussianPDFReal 0 1 (-11 / 4 : ℝ)
  have hm_pos : 0 < m := by
    dsimp [m]; rw [gaussianPDFReal]; positivity
  have hlow_on : ∀ z ∈ Set.Ioc (-11 / 4 : ℝ) (-9 / 4),
      m ≤ gaussianPDFReal 0 1 z * ortliebPsi z := by
    intro z hz
    rw [ortliebPsi_eq_one_of_mem_Ioc hz, mul_one]
    dsimp [m]; rw [gaussianPDFReal, gaussianPDFReal]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hsq : z ^ 2 ≤ (-11 / 4 : ℝ) ^ 2 := by
      have hz1 : (-11 / 4 : ℝ) ≤ z := hz.1.le
      have hz2 : z ≤ (11 / 4 : ℝ) := hz.2.trans (by norm_num)
      nlinarith
    linarith
  have hconst_le :
      (1 / 2 : ℝ) * m ≤
        ∫ z in Set.Ioc (-11 / 4 : ℝ) (-9 / 4), gaussianPDFReal 0 1 z * ortliebPsi z := by
    have hI :
        ∫ _ in Set.Ioc (-11 / 4 : ℝ) (-9 / 4), m = (1 / 2 : ℝ) * m := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    rw [← hI]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hint.integrableOn measurableSet_Ioc hlow_on
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) * m := by positivity
  exact hpos.trans_le (hconst_le.trans hset_le)

private lemma map_norm_sq_stdGaussian_eq_chiSquared_main (n : ℕ) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun x ↦ ‖x‖ ^ 2) =
      TauCeti.Probability.chiSquaredMeasure n := by
  have hpi : (Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)).map (WithLp.toLp 2) =
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    ProbabilityTheory.map_pi_eq_stdGaussian
  have hcont_toLp : Continuous (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)
  have hmeas_norm_sq : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) := by fun_prop
  rw [← hpi, Measure.map_map hmeas_norm_sq hcont_toLp.measurable]
  have hcomp :
      ((fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) ∘ (WithLp.toLp 2)) =
        fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i ^ 2 := by
    ext y; simp [EuclideanSpace.real_norm_sq_eq]
  rw [hcomp]
  have hchi := TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin n) (1 : ℝ≥0)
  simpa [Fintype.card_fin] using hchi

private lemma tendsto_integral_ortliebPsiBCF :
    Tendsto
      (fun n : ℕ ↦
        ∫ x : EuclideanSpace ℝ (Fin n),
          ortliebPsiBCF ((‖x‖ ^ 2 - (n : ℝ)) / Real.sqrt (2 * (n : ℝ)))
          ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))
      atTop (𝓝 (∫ z : ℝ, ortliebPsiBCF z ∂ProbabilityTheory.gaussianReal 0 1)) := by
  let k : ℕ → ℝ := fun n ↦ ((max 1 n : ℕ) : ℝ)
  have hk_pos : ∀ n, 0 < k n := fun n ↦ by dsimp [k]; exact_mod_cast (by omega : 0 < max 1 n)
  have hk_top : Tendsto k atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n ↦ le_max_right 1 n) tendsto_id)
  have hclt := ProbabilityTheory.tendsto_chiSquaredMeasure_standardized hk_pos hk_top
  have hint_lim :=
    (MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hclt) ortliebPsiBCF
  have heq : ∀ᶠ n : ℕ in Filter.atTop,
      ∫ x : EuclideanSpace ℝ (Fin n),
          ortliebPsiBCF ((‖x‖ ^ 2 - (n : ℝ)) / Real.sqrt (2 * (n : ℝ)))
          ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) =
        ∫ z : ℝ, ortliebPsiBCF z
          ∂((@Measure.toProbabilityMeasure ℝ _
            ((TauCeti.Probability.chiSquaredMeasure (k n)).map
              (fun s : ℝ ↦ (s - k n) / Real.sqrt (2 * k n)))
            (ProbabilityTheory.isProbabilityMeasure_chiSquaredMeasure_standardized
              (hk_pos n).le)) : Measure ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hk_eq : k n = (n : ℝ) := by dsimp [k]; simp [max_eq_right hn]
    rw [Measure.coe_toProbabilityMeasure, hk_eq,
      ← map_norm_sq_stdGaussian_eq_chiSquared_main n]
    rw [Measure.map_map
      (by fun_prop : Measurable fun s : ℝ ↦ (s - (n : ℝ)) / Real.sqrt (2 * (n : ℝ)))
      (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)]
    exact (MeasureTheory.integral_map
      (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦
        (‖x‖ ^ 2 - (n : ℝ)) / Real.sqrt (2 * (n : ℝ))).aemeasurable
      ortliebPsiBCF.continuous.aestronglyMeasurable).symm
  exact Tendsto.congr' (EventuallyEq.symm heq) (by simpa using hint_lim)

private lemma exp_seven_fifths_ge_three : (3 : ℝ) ≤ Real.exp (7 / 5 : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 5) 3
  have hval : ∑ i ∈ Finset.range 3, (7 / 5 : ℝ) ^ i / (i.factorial : ℝ) = 169 / 50 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  linarith

private lemma exp_three_fourths_gt_two : (2 : ℝ) < Real.exp (3 / 4 : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 3
  have hval : ∑ i ∈ Finset.range 3, (3 / 4 : ℝ) ^ i / (i.factorial : ℝ) = 65 / 32 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  linarith

/-- Expected total convex influence lower bound for the Gaussian polytope
$\mathrm{Naz}'(w_n, s_n)$: with $w_n = n^{3/4}$ and
$s_n = \lfloor \sqrt{2\pi}\, n^{1/4} e^{\sqrt{n}/2} \rfloor$, there exists `c > 0` such that
eventually $c \sqrt{n} \le \mathbb{E}[\mathbf{TInf}[\mathrm{Naz}'(w_n, s_n)]]$. -/
theorem gaussianPolytope_expected_influence_ge :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        c * Real.sqrt (n : ℝ) ≤
          ∫ g, totalConvexInfluence n (gaussianPolytope (gaussianPolytopeWidth n) g)
            ∂gaussianPolytopeMeasure n (gaussianPolytopeNumHalfspaces n) := by
  let L : ℝ := ∫ z : ℝ, ortliebPsiBCF z ∂ProbabilityTheory.gaussianReal 0 1
  have hL_pos : 0 < L := integral_ortliebPsiBCF_pos
  let c : ℝ := (Real.sqrt 2 / 3) * (L / 2)
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, ?_⟩
  have hlim_ev : ∀ᶠ n : ℕ in Filter.atTop,
      L / 2 ≤ ∫ x : EuclideanSpace ℝ (Fin n),
        ortliebPsiBCF ((‖x‖ ^ 2 - (n : ℝ)) / Real.sqrt (2 * (n : ℝ)))
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    tendsto_integral_ortliebPsiBCF.eventually (le_mem_nhds (by linarith))
  filter_upwards [eventually_ge_atTop (64 : ℕ), hlim_ev] with n hn hpsi_int
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hw_pos : 0 < gaussianPolytopeWidth n := Real.rpow_pos_of_pos hn_pos _
  set w : ℝ := gaussianPolytopeWidth n
  set s : ℕ := gaussianPolytopeNumHalfspaces n
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))
  let Φ := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
  rw [integral_totalConvexInfluence_gaussianPolytope hn1 hw_pos]
  have hint_sub : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (n : ℝ) - ‖x‖ ^ 2) γ :=
    (integrable_const (n : ℝ)).sub <| by
      simpa using (IsGaussian.memLp_two_id (μ := γ)).integrable_norm_rpow
        (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  have hint_zero : ∫ x : EuclideanSpace ℝ (Fin n), ((n : ℝ) - ‖x‖ ^ 2) ∂γ = 0 := by
    rw [← setIntegral_univ, ← totalConvexInfluence_eq_setIntegral MeasurableSet.univ,
      totalConvexInfluence_univ]
  have hmeas_cdf : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ Φ (w / ‖x‖)) :=
    (ProbabilityTheory.monotone_cdf _).measurable.comp
      (measurable_const.div continuous_norm.measurable)
  have hint_lhs : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      Φ (w / ‖x‖) ^ s * ((n : ℝ) - ‖x‖ ^ 2)) γ := by
    refine hint_sub.norm.mono'
      (((hmeas_cdf.pow_const s).mul
        (measurable_const.sub (continuous_norm.measurable.pow_const 2))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    have h01 : |Φ (w / ‖x‖) ^ s| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg (ProbabilityTheory.cdf_nonneg _ _) _)]
      exact pow_le_one₀ (ProbabilityTheory.cdf_nonneg _ _) (ProbabilityTheory.cdf_le_one _ _)
    exact mul_le_of_le_one_left (abs_nonneg _) h01
  let a : ℝ := Φ (w / Real.sqrt (n : ℝ)) ^ s
  let G : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ (Φ (w / ‖x‖) ^ s - a) * ((n : ℝ) - ‖x‖ ^ 2)
  have hG_eq :
      (fun x : EuclideanSpace ℝ (Fin n) ↦
          Φ (w / ‖x‖) ^ s * ((n : ℝ) - ‖x‖ ^ 2) - a * ((n : ℝ) - ‖x‖ ^ 2)) = G := by
    ext x; dsimp [G]; ring
  have hint_G : Integrable G γ := by
    rw [← hG_eq]; exact hint_lhs.sub (hint_sub.const_mul a)
  have hsub_eq :
      ∫ x : EuclideanSpace ℝ (Fin n), Φ (w / ‖x‖) ^ s * ((n : ℝ) - ‖x‖ ^ 2) ∂γ =
        ∫ x : EuclideanSpace ℝ (Fin n), G x ∂γ := by
    have hs_eq := integral_sub hint_lhs (hint_sub.const_mul a)
    rw [integral_const_mul, hint_zero, mul_zero, sub_zero, hG_eq] at hs_eq
    exact hs_eq.symm
  rw [hsub_eq]
  have hG_nonneg_ae : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂γ, 0 ≤ G x := by
    filter_upwards [ae_ne_zero_stdGaussian_main hn1] with x hx0
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    dsimp [G, a]
    rcases le_or_gt ‖x‖ (Real.sqrt (n : ℝ)) with hle | hgt
    · have hw_le : w / Real.sqrt (n : ℝ) ≤ w / ‖x‖ :=
        div_le_div_of_nonneg_left hw_pos.le hnx hle
      have hcdf : Φ (w / Real.sqrt (n : ℝ)) ^ s ≤ Φ (w / ‖x‖) ^ s :=
        pow_le_pow_left₀ (ProbabilityTheory.cdf_nonneg _ _)
          (ProbabilityTheory.monotone_cdf _ hw_le) s
      have hnorm_sq : ‖x‖ ^ 2 ≤ (n : ℝ) := by
        simpa [Real.sq_sqrt hn_pos.le] using pow_le_pow_left₀ hnx.le hle 2
      exact mul_nonneg (sub_nonneg.mpr hcdf) (sub_nonneg.mpr hnorm_sq)
    · have hw_le : w / ‖x‖ ≤ w / Real.sqrt (n : ℝ) :=
        div_le_div_of_nonneg_left hw_pos.le hsn_pos hgt.le
      have hcdf : Φ (w / ‖x‖) ^ s ≤ Φ (w / Real.sqrt (n : ℝ)) ^ s :=
        pow_le_pow_left₀ (ProbabilityTheory.cdf_nonneg _ _)
          (ProbabilityTheory.monotone_cdf _ hw_le) s
      have hnorm_sq : (n : ℝ) ≤ ‖x‖ ^ 2 := by
        simpa [Real.sq_sqrt hn_pos.le] using pow_le_pow_left₀ hsn_pos.le hgt.le 2
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hcdf) (sub_nonpos.mpr hnorm_sq)
  have h_a_le : a ≤ 1 / 2 := by
    let t0 : ℝ := w / Real.sqrt (n : ℝ)
    have ht0_eq : t0 = (n : ℝ) ^ ((1 : ℝ) / 4) := by
      dsimp [t0, w]; rw [gaussianPolytopeWidth_apply, Real.sqrt_eq_rpow, ← Real.rpow_sub hn_pos]
      norm_num
    have ht0_pos : 0 < t0 := by rw [ht0_eq]; exact Real.rpow_pos_of_pos hn_pos _
    have ht0_sq : t0 ^ 2 = Real.sqrt (n : ℝ) := by
      rw [ht0_eq, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      norm_num
    have hsqrt8 : (8 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hn_pos.le]; exact_mod_cast hn
    have htail_ge := gaussianTail1D_ge ht0_pos
    rw [← one_sub_cdf_gaussianReal_eq_tail] at htail_ge
    have hpow_t0 : 7 / 8 * (1 / t0) ≤ 1 / t0 - 1 / t0 ^ 3 := by
      have ht0_sq_ge : (8 : ℝ) ≤ t0 ^ 2 := by rw [ht0_sq]; exact hsqrt8
      have hinv_le : 1 / t0 ^ 2 ≤ 1 / 8 :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) ht0_sq_ge
      have hid : 1 / t0 - 1 / t0 ^ 3 = (1 / t0) * (1 - 1 / t0 ^ 2) := by
        field_simp [ht0_pos.ne']
      rw [hid]
      nlinarith [one_div_pos.mpr ht0_pos]
    have htail_clean :
        (7 / 8 : ℝ) * (1 / t0) * (1 / Real.sqrt (2 * Real.pi)) *
            Real.exp (-Real.sqrt (n : ℝ) / 2) ≤
          1 - Φ t0 := by
      have h1 : (7 / 8 : ℝ) * (1 / t0) * (1 / Real.sqrt (2 * Real.pi)) *
            Real.exp (-t0 ^ 2 / 2) ≤
          (1 / t0 - 1 / t0 ^ 3) * (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-t0 ^ 2 / 2) := by
        gcongr
      rw [ht0_sq] at h1 htail_ge
      exact h1.trans htail_ge
    let M : ℝ :=
      Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((1 : ℝ) / 4) * Real.exp (Real.sqrt (n : ℝ) / 2)
    have hM_ge : (8 : ℝ) ≤ M := by
      have hpi2 : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        nlinarith [Real.pi_gt_three]
      have hn14 : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
        have hp : (16 : ℝ) ≤ ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
          norm_num; exact_mod_cast (by omega : 16 ≤ n)
        exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg hn_pos.le _)
          ((by norm_num : (2 : ℝ) ^ 4 ≤ 16).trans hp)
      have hexp4 : (5 : ℝ) ≤ Real.exp (Real.sqrt (n : ℝ) / 2) := by
        have h1 : (4 : ℝ) ≤ Real.sqrt (n : ℝ) / 2 := by linarith
        exact (by linarith : (5 : ℝ) ≤ Real.sqrt (n : ℝ) / 2 + 1).trans (Real.add_one_le_exp _)
      dsimp [M]
      have h24 : (4 : ℝ) ≤ Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((1 : ℝ) / 4) := by nlinarith
      exact (by norm_num : (8 : ℝ) ≤ 4 * 5).trans
        (mul_le_mul h24 hexp4 (by norm_num) (by positivity))
    have hs_ge : (7 / 8 : ℝ) * M ≤ (s : ℝ) := by
      have hs_gt : M - 1 < (s : ℝ) := by
        have hlt := Nat.lt_floor_add_one M
        have hs_eq : (Nat.floor M : ℝ) = (s : ℝ) := rfl
        linarith
      linarith
    have hs_tail : (3 / 4 : ℝ) ≤ (s : ℝ) * (1 - Φ t0) := by
      have h01 : 0 ≤ 1 - Φ t0 := sub_nonneg.mpr (ProbabilityTheory.cdf_le_one _ _)
      have h1 : (7 / 8 : ℝ) * M *
            ((7 / 8 : ℝ) * (1 / t0) * (1 / Real.sqrt (2 * Real.pi)) *
              Real.exp (-Real.sqrt (n : ℝ) / 2)) ≤
          (s : ℝ) * (1 - Φ t0) :=
        mul_le_mul hs_ge htail_clean (by positivity) (by positivity)
      have hprod :
          (7 / 8 : ℝ) * M *
              ((7 / 8 : ℝ) * (1 / t0) * (1 / Real.sqrt (2 * Real.pi)) *
                Real.exp (-Real.sqrt (n : ℝ) / 2)) =
            49 / 64 := by
        dsimp [M]
        rw [ht0_eq]
        have hexp_inv :
            Real.exp (-Real.sqrt (n : ℝ) / 2) = (Real.exp (Real.sqrt (n : ℝ) / 2))⁻¹ := by
          rw [neg_div, Real.exp_neg]
        have hs2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hn14_ne : (n : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
        have hexp_ne : Real.exp (Real.sqrt (n : ℝ) / 2) ≠ 0 := (Real.exp_pos _).ne'
        rw [hexp_inv]
        field_simp [hs2pi, hn14_ne, hexp_ne]
        norm_num
      linarith
    have hΦ_exp : Φ t0 ≤ Real.exp (-(1 - Φ t0)) := by
      have h := Real.add_one_le_exp (-(1 - Φ t0))
      linarith
    have ha_exp : a ≤ Real.exp (-((s : ℝ) * (1 - Φ t0))) := by
      dsimp [a]
      calc Φ t0 ^ s
          ≤ Real.exp (-(1 - Φ t0)) ^ s :=
            pow_le_pow_left₀ (ProbabilityTheory.cdf_nonneg _ _) hΦ_exp s
        _ = Real.exp ((s : ℝ) * -(1 - Φ t0)) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (-((s : ℝ) * (1 - Φ t0))) := by congr 1; ring
    have hexp34 : Real.exp (-(3 / 4 : ℝ)) ≤ 1 / 2 := by
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) zero_lt_two]
      linarith [exp_three_fourths_gt_two]
    exact ha_exp.trans ((Real.exp_le_exp.mpr (by linarith)).trans hexp34)
  have hpt_ae :
      ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂γ,
        (Real.sqrt 2 / 3 * Real.sqrt (n : ℝ)) *
            ortliebPsiBCF ((‖x‖ ^ 2 - (n : ℝ)) / Real.sqrt (2 * (n : ℝ))) ≤
          G x := by
    filter_upwards [hG_nonneg_ae] with x hxG
    set z : ℝ := (‖x‖ ^ 2 - (n : ℝ)) / Real.sqrt (2 * (n : ℝ))
    by_cases hpsi0 : ortliebPsi z = 0
    · simpa [ortliebPsiBCF, hpsi0] using hxG
    · obtain ⟨hz_lo, hz_hi⟩ := ortliebPsi_mem_Icc_of_ne_zero hpsi0
      have hs2n_pos : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
      have hz_eq : ‖x‖ ^ 2 - (n : ℝ) = z * Real.sqrt (2 * (n : ℝ)) := by
        dsimp [z]; field_simp [hs2n_pos.ne']
      have hdiff_ge : 2 * Real.sqrt (2 * (n : ℝ)) ≤ (n : ℝ) - ‖x‖ ^ 2 := by
        have : z * Real.sqrt (2 * (n : ℝ)) ≤ -2 * Real.sqrt (2 * (n : ℝ)) := by
          gcongr
        linarith
      have hdiff_sqrt : 2 * Real.sqrt 2 * Real.sqrt (n : ℝ) ≤ (n : ℝ) - ‖x‖ ^ 2 := by
        simpa [Real.sqrt_mul zero_le_two, mul_assoc] using hdiff_ge
      have hx2_pos : 0 < ‖x‖ ^ 2 := by
        have hlo : (n : ℝ) - 3 * Real.sqrt (2 * (n : ℝ)) ≤ ‖x‖ ^ 2 := by
          have : -3 * Real.sqrt (2 * (n : ℝ)) ≤ z * Real.sqrt (2 * (n : ℝ)) := by
            gcongr
          linarith
        have hlt : 3 * Real.sqrt (2 * (n : ℝ)) < (n : ℝ) := by
          have hsq : (3 * Real.sqrt (2 * (n : ℝ))) ^ 2 < (n : ℝ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            have hn64 : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            nlinarith
          exact lt_of_pow_lt_pow_left₀ 2 hn_pos.le hsq
        linarith
      have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm (sq_pos_iff.mp hx2_pos))
      have hx2_le : ‖x‖ ^ 2 ≤ (n : ℝ) - 2 * Real.sqrt (2 * (n : ℝ)) := by linarith
      let t : ℝ := w / ‖x‖
      have ht_pos : 0 < t := div_pos hw_pos hx_pos
      have hw_sq : w ^ 2 = (n : ℝ) * Real.sqrt (n : ℝ) := by
        dsimp [w]
        rw [gaussianPolytopeWidth_apply, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
          ← Real.rpow_mul hn_pos.le, ← Real.rpow_one_add' hn_pos.le (by norm_num)]
        norm_num
      have ht2_ge : Real.sqrt (n : ℝ) + 2 * Real.sqrt 2 ≤ t ^ 2 := by
        dsimp [t]; rw [div_pow, hw_sq, le_div_iff₀ hx2_pos]
        have hs_mul : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt (n : ℝ) :=
          Real.sqrt_mul zero_le_two (n : ℝ)
        have hcalc :
            (Real.sqrt (n : ℝ) + 2 * Real.sqrt 2) * ((n : ℝ) - 2 * Real.sqrt (2 * (n : ℝ))) =
              (n : ℝ) * Real.sqrt (n : ℝ) - 8 * Real.sqrt (n : ℝ) := by
          rw [hs_mul]
          have h1 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
          have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
          calc (Real.sqrt (n : ℝ) + 2 * Real.sqrt 2) *
                  ((n : ℝ) - 2 * (Real.sqrt 2 * Real.sqrt (n : ℝ)))
              = Real.sqrt (n : ℝ) * (n : ℝ) -
                  2 * Real.sqrt 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) +
                  2 * Real.sqrt 2 * (n : ℝ) -
                  4 * (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt (n : ℝ) := by ring
            _ = (n : ℝ) * Real.sqrt (n : ℝ) - 8 * Real.sqrt (n : ℝ) := by
                  rw [h1, h2]; ring
        have hpos_f : 0 ≤ Real.sqrt (n : ℝ) + 2 * Real.sqrt 2 := by positivity
        calc (Real.sqrt (n : ℝ) + 2 * Real.sqrt 2) * ‖x‖ ^ 2
            ≤ (Real.sqrt (n : ℝ) + 2 * Real.sqrt 2) * ((n : ℝ) - 2 * Real.sqrt (2 * (n : ℝ))) :=
              mul_le_mul_of_nonneg_left hx2_le hpos_f
          _ = (n : ℝ) * Real.sqrt (n : ℝ) - 8 * Real.sqrt (n : ℝ) := hcalc
          _ ≤ (n : ℝ) * Real.sqrt (n : ℝ) := by linarith
      have ht_ge_n14 : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ t := by
        have h14_sq : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (n : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        have hsq : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 ≤ t ^ 2 := by linarith [Real.sqrt_nonneg 2]
        exact le_of_pow_le_pow_left₀ (by norm_num) ht_pos.le hsq
      have htail_le := gaussianTail1D_le ht_pos
      rw [← one_sub_cdf_gaussianReal_eq_tail] at htail_le
      have hexp_t :
          Real.exp (-t ^ 2 / 2) ≤ Real.exp (-Real.sqrt (n : ℝ) / 2) * Real.exp (-Real.sqrt 2) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      have hinv_t : 1 / t ≤ 1 / (n : ℝ) ^ ((1 : ℝ) / 4) :=
        div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos hn_pos _) ht_ge_n14
      have hs_ub : (s : ℝ) ≤
          Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((1 : ℝ) / 4) * Real.exp (Real.sqrt (n : ℝ) / 2) :=
        Nat.floor_le (by positivity)
      have hs_prod : (s : ℝ) * (1 - Φ t) ≤ Real.exp (-Real.sqrt 2) := by
        have h1 : 1 - Φ t ≤ (1 / (n : ℝ) ^ ((1 : ℝ) / 4)) * (1 / Real.sqrt (2 * Real.pi)) *
            (Real.exp (-Real.sqrt (n : ℝ) / 2) * Real.exp (-Real.sqrt 2)) := by
          refine htail_le.trans ?_
          have ha : (1 / t) * (1 / Real.sqrt (2 * Real.pi)) ≤
              (1 / (n : ℝ) ^ ((1 : ℝ) / 4)) * (1 / Real.sqrt (2 * Real.pi)) := by gcongr
          exact mul_le_mul ha hexp_t (Real.exp_pos _).le (by positivity)
        have h2 : (s : ℝ) * (1 - Φ t) ≤
            (Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((1 : ℝ) / 4) * Real.exp (Real.sqrt (n : ℝ) / 2)) *
              ((1 / (n : ℝ) ^ ((1 : ℝ) / 4)) * (1 / Real.sqrt (2 * Real.pi)) *
                (Real.exp (-Real.sqrt (n : ℝ) / 2) * Real.exp (-Real.sqrt 2))) :=
          mul_le_mul hs_ub h1 (sub_nonneg.mpr (ProbabilityTheory.cdf_le_one _ _)) (by positivity)
        refine h2.trans_eq ?_
        have hs2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hn14_ne : (n : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
        have hexp_cancel :
            Real.exp (Real.sqrt (n : ℝ) / 2) * Real.exp (-Real.sqrt (n : ℝ) / 2) = 1 := by
          rw [← Real.exp_add, show Real.sqrt (n : ℝ) / 2 + -Real.sqrt (n : ℝ) / 2 = 0 by ring,
            Real.exp_zero]
        calc (Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((1 : ℝ) / 4) *
                Real.exp (Real.sqrt (n : ℝ) / 2)) *
              ((1 / (n : ℝ) ^ ((1 : ℝ) / 4)) * (1 / Real.sqrt (2 * Real.pi)) *
                (Real.exp (-Real.sqrt (n : ℝ) / 2) * Real.exp (-Real.sqrt 2)))
            = (Real.sqrt (2 * Real.pi) * (1 / Real.sqrt (2 * Real.pi))) *
                ((n : ℝ) ^ ((1 : ℝ) / 4) * (1 / (n : ℝ) ^ ((1 : ℝ) / 4))) *
                (Real.exp (Real.sqrt (n : ℝ) / 2) * Real.exp (-Real.sqrt (n : ℝ) / 2)) *
                Real.exp (-Real.sqrt 2) := by ring
          _ = Real.exp (-Real.sqrt 2) := by
                rw [hexp_cancel]; field_simp [hs2pi, hn14_ne]
      have hbern : 1 - (s : ℝ) * (1 - Φ t) ≤ Φ t ^ s := by
        have hp_neg2 : (-2 : ℝ) ≤ -(1 - Φ t) := by
          linarith [ProbabilityTheory.cdf_nonneg (ProbabilityTheory.gaussianReal 0 1) t]
        have hb := one_add_mul_le_pow hp_neg2 s
        rw [show 1 + -(1 - Φ t) = Φ t by ring] at hb
        linarith
      have hexp_rt2 : Real.exp (-Real.sqrt 2) ≤ 1 / 3 := by
        have h75 : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
          rw [Real.le_sqrt (by norm_num) zero_le_two]; norm_num
        have h3 : (3 : ℝ) ≤ Real.exp (Real.sqrt 2) :=
          exp_seven_fifths_ge_three.trans (Real.exp_le_exp.mpr h75)
        rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
        linarith
      have hΦ_t_ge : 2 / 3 ≤ Φ t ^ s := by linarith
      have hG_ge : (Real.sqrt 2 / 3) * Real.sqrt (n : ℝ) ≤ G x := by
        dsimp [G]
        have hsub_ge : 1 / 6 ≤ Φ t ^ s - a := by linarith
        calc (Real.sqrt 2 / 3) * Real.sqrt (n : ℝ)
            = (1 / 6) * (2 * Real.sqrt 2 * Real.sqrt (n : ℝ)) := by ring
          _ ≤ (Φ t ^ s - a) * ((n : ℝ) - ‖x‖ ^ 2) :=
              mul_le_mul hsub_ge hdiff_sqrt (by positivity) (by positivity)
      have hpsi_le1 : ortliebPsiBCF z ≤ 1 := by
        simpa [ortliebPsiBCF] using ortliebPsi_le_one z
      exact (mul_le_of_le_one_right (by positivity) hpsi_le1).trans hG_ge
  have hint_psi :
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        (Real.sqrt 2 / 3 * Real.sqrt (n : ℝ)) *
          ortliebPsiBCF ((‖x‖ ^ 2 - (n : ℝ)) / Real.sqrt (2 * (n : ℝ)))) γ := by
    refine Integrable.of_bound ?_ (Real.sqrt 2 / 3 * Real.sqrt (n : ℝ)) ?_
    · exact (continuous_const.mul (ortliebPsiBCF.continuous.comp
        (((continuous_norm.pow 2).sub continuous_const).div_const _))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      have hnn : 0 ≤ ortliebPsiBCF ((‖x‖ ^ 2 - (n : ℝ)) / Real.sqrt (2 * (n : ℝ))) :=
        ortliebPsi_nonneg _
      have hle : ortliebPsiBCF ((‖x‖ ^ 2 - (n : ℝ)) / Real.sqrt (2 * (n : ℝ))) ≤ 1 :=
        ortliebPsi_le_one _
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hnn)]
      exact mul_le_of_le_one_right (by positivity) hle
  have hmono := integral_mono_ae hint_psi hint_G hpt_ae
  rw [integral_const_mul] at hmono
  have hfin : c * Real.sqrt (n : ℝ) ≤
      (Real.sqrt 2 / 3 * Real.sqrt (n : ℝ)) *
        ∫ x : EuclideanSpace ℝ (Fin n),
          ortliebPsiBCF ((‖x‖ ^ 2 - (n : ℝ)) / Real.sqrt (2 * (n : ℝ))) ∂γ := by
    calc c * Real.sqrt (n : ℝ)
        = (Real.sqrt 2 / 3 * Real.sqrt (n : ℝ)) * (L / 2) := by dsimp [c]; ring
      _ ≤ (Real.sqrt 2 / 3 * Real.sqrt (n : ℝ)) *
            ∫ x : EuclideanSpace ℝ (Fin n),
              ortliebPsiBCF ((‖x‖ ^ 2 - (n : ℝ)) / Real.sqrt (2 * (n : ℝ))) ∂γ :=
          mul_le_mul_of_nonneg_left hpsi_int (by positivity)
  exact hfin.trans hmono

private lemma eventually_polytope_subexp_le_exp (A c_exp : ℝ) (hA : 0 ≤ A) (hc : 0 < c_exp) :
    ∀ᶠ n : ℕ in Filter.atTop,
      A * (gaussianPolytopeNumHalfspaces n : ℝ) * Real.sqrt (2 * (n : ℝ)) ≤
        Real.exp (c_exp * (n : ℝ)) := by
  let M : ℝ := A * Real.sqrt (2 * Real.pi) * Real.sqrt 2
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge ((48 * M) / c_exp ^ 3)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (1 / c_exp ^ 2)
  filter_upwards [eventually_ge_atTop (max 1 (max N₁ N₂))] with n hn
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnN₁ : (N₁ : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnN₂ : (N₂ : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hM_nn : 0 ≤ M := by positivity
  have hs_ub : (gaussianPolytopeNumHalfspaces n : ℝ) ≤
      Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((1 : ℝ) / 4) * Real.exp (Real.sqrt (n : ℝ) / 2) := by
    rw [gaussianPolytopeNumHalfspaces_apply]; exact Nat.floor_le (by positivity)
  have h14_le : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) := by
    simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num : (1 : ℝ) / 4 ≤ 1)
  have hrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨hn_pos.le, by nlinarith⟩
  have hrt2n : Real.sqrt (2 * (n : ℝ)) ≤ Real.sqrt 2 * (n : ℝ) := by
    rw [Real.sqrt_mul zero_le_two]; exact mul_le_mul_of_nonneg_left hrt_le (Real.sqrt_nonneg 2)
  have hprod_ub :
      A * (gaussianPolytopeNumHalfspaces n : ℝ) * Real.sqrt (2 * (n : ℝ)) ≤
        (M * (n : ℝ) ^ 2) * Real.exp (Real.sqrt (n : ℝ) / 2) := by
    have h1 : A * (gaussianPolytopeNumHalfspaces n : ℝ) ≤
        A * (Real.sqrt (2 * Real.pi) * (n : ℝ) * Real.exp (Real.sqrt (n : ℝ) / 2)) := by
      refine mul_le_mul_of_nonneg_left (hs_ub.trans ?_) hA
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h14_le (Real.sqrt_nonneg _)) (Real.exp_pos _).le
    calc A * (gaussianPolytopeNumHalfspaces n : ℝ) * Real.sqrt (2 * (n : ℝ))
        ≤ (A * (Real.sqrt (2 * Real.pi) * (n : ℝ) * Real.exp (Real.sqrt (n : ℝ) / 2))) *
            (Real.sqrt 2 * (n : ℝ)) :=
          mul_le_mul h1 hrt2n (Real.sqrt_nonneg _) (by positivity)
      _ = (M * (n : ℝ) ^ 2) * Real.exp (Real.sqrt (n : ℝ) / 2) := by dsimp [M]; ring
  have hrt_exp : Real.sqrt (n : ℝ) / 2 ≤ (c_exp / 2) * (n : ℝ) := by
    have h1 : 1 ≤ c_exp ^ 2 * (n : ℝ) := by
      linarith [(div_le_iff₀ (sq_pos_of_pos hc)).mp (hN₂.trans hnN₂)]
    have h2 : (n : ℝ) ≤ (c_exp * (n : ℝ)) ^ 2 := by rw [mul_pow]; nlinarith
    have h3 : Real.sqrt (n : ℝ) ≤ c_exp * (n : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, h2⟩
    linarith
  have hexp_half : Real.exp (Real.sqrt (n : ℝ) / 2) ≤ Real.exp ((c_exp / 2) * (n : ℝ)) :=
    Real.exp_le_exp.mpr hrt_exp
  have hpoly_half : M * (n : ℝ) ^ 2 ≤ Real.exp ((c_exp / 2) * (n : ℝ)) := by
    let x : ℝ := (c_exp / 2) * (n : ℝ)
    have hx_nn : 0 ≤ x := by positivity
    have hterm : x ^ 3 / (Nat.factorial 3 : ℝ) ≤ Real.exp x :=
      (Finset.single_le_sum (f := fun i : ℕ ↦ x ^ i / (i.factorial : ℝ))
        (fun i _ ↦ by positivity) (Finset.mem_range.mpr (by decide : 3 < 4))).trans
        (Real.sum_le_exp_of_nonneg hx_nn 4)
    have hM_le : 48 * M ≤ c_exp ^ 3 * (n : ℝ) := by
      linarith [(div_le_iff₀ (pow_pos hc 3)).mp (hN₁.trans hnN₁)]
    have hx3_eq : x ^ 3 / (Nat.factorial 3 : ℝ) = (c_exp ^ 3 * (n : ℝ) / 48) * (n : ℝ) ^ 2 := by
      dsimp [x]; simp [Nat.factorial]; ring
    have hn2_nn : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
    have hMn2 : M * (n : ℝ) ^ 2 ≤ (c_exp ^ 3 * (n : ℝ) / 48) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hn2_nn
    exact hMn2.trans (hx3_eq ▸ hterm)
  calc A * (gaussianPolytopeNumHalfspaces n : ℝ) * Real.sqrt (2 * (n : ℝ))
      ≤ (M * (n : ℝ) ^ 2) * Real.exp (Real.sqrt (n : ℝ) / 2) := hprod_ub
    _ ≤ Real.exp ((c_exp / 2) * (n : ℝ)) * Real.exp ((c_exp / 2) * (n : ℝ)) :=
        mul_le_mul hpoly_half hexp_half (Real.exp_pos _).le (by positivity)
    _ = Real.exp (c_exp * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring

private lemma variationMeasure_gaussianPolytope_level_eq {n s : ℕ} (w : ℝ)
    (g : Fin s → EuclideanSpace ℝ (Fin n)) (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin n)))
        ((gaussianPolytope w g).indicator 1) ((↑) ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin n)))) =
      TauCeti.perimeter volume Ω (gaussianPolytope w g) := by
  let K := gaussianPolytope w g
  have hli : LocallyIntegrableOn (K.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ))
      (⊤ : Opens (EuclideanSpace ℝ (Fin n))) volume :=
    ((locallyIntegrable_const (μ := volume) (1 : ℝ)).indicator
      (measurableSet_gaussianPolytope w g)).locallyIntegrableOn _
  have hfin : ∀ C : Set (EuclideanSpace ℝ (Fin n)), IsCompact C →
      C ⊆ (⊤ : Opens (EuclideanSpace ℝ (Fin n))) →
      ∃ U : Opens (EuclideanSpace ℝ (Fin n)), C ⊆ (U : Set (EuclideanSpace ℝ (Fin n))) ∧
        TauCeti.totalVariationOn volume U (K.indicator 1) ≠ ∞ := by
    intro C hC _
    obtain ⟨r, _, hCr⟩ := hC.isBounded.subset_ball_lt 0 0
    let U : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
    refine ⟨U, hCr, ?_⟩; rw [← TauCeti.perimeter_def]
    rw [TauCeti.perimeter_congr_of_inter_eq
      (show K ∩ (U : Set (EuclideanSpace ℝ (Fin n))) =
        (K ∩ Metric.ball 0 r) ∩ (U : Set (EuclideanSpace ℝ (Fin n))) by ext x; simp [U])]
    exact ne_of_lt ((TauCeti.perimeter_mono le_top).trans_lt
      (((convex_gaussianPolytope w g).inter (convex_ball 0 r)).perimeter_lt_top
        (Metric.isBounded_ball.subset inter_subset_right)))
  rw [TauCeti.variationMeasure_preimage_coe hli hfin le_top, TauCeti.perimeter_def]

private lemma aestronglyMeasurable_gaussianSurfaceArea_gaussianPolytope {n s : ℕ} (w : ℝ) :
    AEStronglyMeasurable
      (fun g : Fin s → EuclideanSpace ℝ (Fin n) ↦ gaussianSurfaceArea n (gaussianPolytope w g))
      (gaussianPolytopeMeasure n s) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (Fin s → EuclideanSpace ℝ (Fin 0)) := inferInstance
    have hconst :
        (fun g : Fin s → EuclideanSpace ℝ (Fin 0) ↦
          gaussianSurfaceArea 0 (gaussianPolytope w g)) =
        fun _ ↦ gaussianSurfaceArea 0 (gaussianPolytope w default) :=
      funext fun g ↦ by rw [Subsingleton.elim g default]
    rw [hconst]; exact aestronglyMeasurable_const
  · let E := EuclideanSpace ℝ (Fin n)
    let V := Fin s → E
    let μ := gaussianPolytopeMeasure n s
    let U : Set V := {g : V | ∀ i : Fin s, g i ≠ 0}
    have hU_open : IsOpen U := by
      rw [show U = ⋂ i : Fin s, (fun g : V ↦ g i) ⁻¹' ({(0 : E)}ᶜ) by ext g; simp [U]]
      exact isOpen_iInter_of_finite fun i ↦
        isClosed_singleton.isOpen_compl.preimage (continuous_apply i)
    have hU_ae : ∀ᵐ g : V ∂μ, g ∈ U := by
      rw [ae_iff, show {g : V | ¬g ∈ U} = ⋃ i : Fin s, (fun g : V ↦ g i) ⁻¹' {(0 : E)} by
        ext g; simp [U]]
      refine measure_iUnion_null fun i ↦ ?_
      have h0E : ProbabilityTheory.stdGaussian E {(0 : E)} = 0 := by
        simpa using ae_iff.mp (ae_ne_zero_stdGaussian_main hn)
      rw [show μ ((fun g : V ↦ g i) ⁻¹' {(0 : E)}) = ProbabilityTheory.stdGaussian E {(0 : E)} by
        dsimp [μ]; rw [gaussianPolytopeMeasure_def]
        exact (measurePreserving_eval (fun _ : Fin s ↦ ProbabilityTheory.stdGaussian E) i
          ).measure_preimage (measurableSet_singleton 0).nullMeasurableSet, h0E]
    let F : U → ℝ≥0∞ := fun g ↦
      ∫⁻ y : (⊤ : Opens E), ENNReal.ofReal (stdGaussianDensity n y)
        ∂TauCeti.variationMeasure volume (⊤ : Opens E) ((gaussianPolytope w g.1).indicator 1)
    have hF_eq : ∀ g : U, gaussianSurfaceArea n (gaussianPolytope w g.1) = (F g).toReal := by
      intro g
      rw [gaussianSurfaceArea_apply]
      have hint := integrable_norm_pow_mul_stdGaussianDensity_variationMeasure
        (convex_gaussianPolytope w g.1) 0
      simp only [pow_zero, one_mul] at hint
      exact integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun y : (⊤ : Opens E) ↦ stdGaussianDensity_nonneg n y)
        hint.aestronglyMeasurable
    have hS_closed : ∀ y : ℝ≥0∞, IsClosed {g : U | F g ≤ y} := by
      intro y
      let S : Set U := {g | F g ≤ y}
      change IsClosed S
      rw [← closure_eq_iff_isClosed]
      refine subset_antisymm (fun g₀ hg₀ ↦ ?_) subset_closure
      obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hg₀
      have hseq_tendsto : ∀ i : Fin s, Tendsto (fun k ↦ (seq k).1 i) atTop (𝓝 (g₀.1 i)) :=
        fun i ↦ (continuous_apply i).continuousAt.tendsto.comp
          (continuous_subtype_val.continuousAt.tendsto.comp hseq_lim)
      have hnull : ∀ i : Fin s, volume {x : E | inner ℝ x (g₀.1 i) = w} = 0 := fun i ↦ by
        let u := g₀.1 i
        have hu : u ≠ 0 := g₀.2 i
        let W : Submodule ℝ E := LinearMap.ker (innerSL ℝ u).toLinearMap
        have hW_ne : W ≠ ⊤ := fun htop ↦ by
          have huW : u ∈ W := htop ▸ Submodule.mem_top
          simp only [W, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
            innerSL_apply_apply] at huW
          exact hu (inner_self_eq_zero.mp huW)
        have hW_zero : volume (W : Set E) = 0 := Measure.addHaar_submodule volume W hW_ne
        let x₀ : E := (w / ‖u‖ ^ 2) • u
        have hx₀ : inner ℝ x₀ u = w := by
          dsimp [x₀]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
            div_mul_cancel₀ _ (sq_pos_of_pos (norm_pos_iff.mpr hu)).ne']
        have hpre : {x : E | inner ℝ x u = w} = (fun x : E ↦ x + (-x₀)) ⁻¹' (W : Set E) := by
          ext x
          simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe, W, LinearMap.mem_ker,
            ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_add_right, inner_neg_right]
          rw [real_inner_comm x u, real_inner_comm x₀ u, hx₀, ← sub_eq_add_neg, sub_eq_zero]
        rw [hpre, measure_preimage_add_right volume (-x₀) (W : Set E), hW_zero]
      have hlevel (t : ℝ) :
          TauCeti.variationMeasure volume (⊤ : Opens E) ((gaussianPolytope w g₀.1).indicator 1)
              {z : (⊤ : Opens E) | t < stdGaussianDensity n (z : E)} ≤
            Filter.liminf (fun k : ℕ ↦
              TauCeti.variationMeasure volume (⊤ : Opens E)
                ((gaussianPolytope w (seq k).1).indicator 1)
                {z : (⊤ : Opens E) | t < stdGaussianDensity n (z : E)}) atTop := by
        let Ω : Opens E := ⟨{x : E | t < stdGaussianDensity n x},
          isOpen_lt continuous_const (by rw [stdGaussianDensity_def]; fun_prop)⟩
        have hlhs :
            TauCeti.variationMeasure volume (⊤ : Opens E) ((gaussianPolytope w g₀.1).indicator 1)
                {z : (⊤ : Opens E) | t < stdGaussianDensity n (z : E)} =
              TauCeti.perimeter volume Ω (gaussianPolytope w g₀.1) :=
          variationMeasure_gaussianPolytope_level_eq w g₀.1 Ω
        have hrhs (k : ℕ) :
            TauCeti.variationMeasure volume (⊤ : Opens E)
                ((gaussianPolytope w (seq k).1).indicator 1)
                {z : (⊤ : Opens E) | t < stdGaussianDensity n (z : E)} =
              TauCeti.perimeter volume Ω (gaussianPolytope w (seq k).1) :=
          variationMeasure_gaussianPolytope_level_eq w (seq k).1 Ω
        rw [hlhs]; simp_rw [hrhs]
        refine TauCeti.perimeter_le_liminf
          (Filter.Eventually.of_forall fun k ↦
            (measurableSet_gaussianPolytope w (seq k).1).nullMeasurableSet)
          (measurableSet_gaussianPolytope w g₀.1).nullMeasurableSet fun K hK _ ↦ ?_
        let sym := fun k ↦ symmDiff (gaussianPolytope w (seq k).1) (gaussianPolytope w g₀.1) ∩ K
        have hae_pt : ∀ᵐ x : E ∂volume,
            Tendsto (fun k : ℕ ↦ (sym k).indicator (1 : E → ℝ) x) atTop (𝓝 0) := by
          have hae_ne : ∀ᵐ x : E ∂volume, ∀ i : Fin s, inner ℝ x (g₀.1 i) ≠ w :=
            ae_all_iff.mpr fun i ↦ ae_iff.mpr (by simpa using hnull i)
          filter_upwards [hae_ne] with x hne_i
          have hev : ∀ᶠ k : ℕ in atTop, (sym k).indicator (1 : E → ℝ) x = 0 := by
            by_cases hx₀ : x ∈ gaussianPolytope w g₀.1
            · have hlt : ∀ i : Fin s, inner ℝ x (g₀.1 i) < w := fun i ↦
                lt_of_le_of_ne ((mem_gaussianPolytope_iff w g₀.1 x).mp hx₀ i) (hne_i i)
              have hev_i : ∀ i : Fin s, ∀ᶠ k : ℕ in atTop, inner ℝ x ((seq k).1 i) < w :=
                fun i ↦ ((tendsto_const_nhds.inner (hseq_tendsto i)).eventually
                  (gt_mem_nhds (hlt i)))
              filter_upwards [Filter.eventually_all.mpr hev_i] with k hk
              have hxk : x ∈ gaussianPolytope w (seq k).1 :=
                (mem_gaussianPolytope_iff w (seq k).1 x).mpr fun i ↦ (hk i).le
              exact indicator_of_notMem
                (fun hmem ↦ by simp [sym, mem_symmDiff, hxk, hx₀] at hmem) 1
            · rw [mem_gaussianPolytope_iff] at hx₀; push Not at hx₀
              obtain ⟨i₀, hi₀⟩ := hx₀
              have hev_i : ∀ᶠ k : ℕ in atTop, w < inner ℝ x ((seq k).1 i₀) :=
                (tendsto_const_nhds.inner (hseq_tendsto i₀)).eventually (lt_mem_nhds hi₀)
              filter_upwards [hev_i] with k hk
              have hxk : x ∉ gaussianPolytope w (seq k).1 := fun hmem ↦
                not_le_of_gt hk ((mem_gaussianPolytope_iff w (seq k).1 x).mp hmem i₀)
              exact indicator_of_notMem (fun hmem ↦ by
                have hx₀' : x ∉ gaussianPolytope w g₀.1 := fun hmem0 ↦
                  not_le_of_gt hi₀ ((mem_gaussianPolytope_iff w g₀.1 x).mp hmem0 i₀)
                simp [sym, mem_symmDiff, hxk, hx₀'] at hmem) 1
          exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
        have hK_int : Integrable (K.indicator (1 : E → ℝ)) volume :=
          (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
        have hint_lim :
            Tendsto (fun k : ℕ ↦ ∫ x, (sym k).indicator (1 : E → ℝ) x ∂volume) atTop (𝓝 0) := by
          have hmain :=
            tendsto_integral_of_dominated_convergence (K.indicator (1 : E → ℝ))
              (fun k ↦ (aestronglyMeasurable_const (b := (1 : ℝ))).indicator
                (((measurableSet_gaussianPolytope w (seq k).1).symmDiff
                  (measurableSet_gaussianPolytope w g₀.1)).inter hK.measurableSet))
              hK_int
              (fun k ↦ Filter.Eventually.of_forall fun x ↦ by
                by_cases hxK : x ∈ K
                · simp only [Set.indicator_of_mem hxK, Pi.one_apply]
                  by_cases hxs :
                      x ∈ symmDiff (gaussianPolytope w (seq k).1) (gaussianPolytope w g₀.1) ∩ K
                  · simp [hxs]
                  · simp [hxs]
                · have hxs :
                      x ∉ symmDiff (gaussianPolytope w (seq k).1) (gaussianPolytope w g₀.1) ∩ K :=
                    fun h ↦ hxK h.2
                  simp [hxK, hxs])
              hae_pt
          rw [integral_zero] at hmain
          exact hmain
        have hvol_eq : ∀ k : ℕ,
            ENNReal.ofReal (∫ x, (sym k).indicator (1 : E → ℝ) x ∂volume) = volume (sym k) := by
          intro k
          have hsym_meas : MeasurableSet (sym k) :=
            ((measurableSet_gaussianPolytope w (seq k).1).symmDiff
              (measurableSet_gaussianPolytope w g₀.1)).inter hK.measurableSet
          rw [integral_indicator_one hsym_meas, Measure.real,
            ENNReal.ofReal_toReal
              (measure_lt_top_of_subset inter_subset_right
                (hK.measure_lt_top (μ := volume)).ne).ne]
        have hvol_lim : Tendsto (fun k : ℕ ↦ volume (sym k)) atTop (𝓝 0) := by
          simpa only [Function.comp_def, hvol_eq, ENNReal.ofReal_zero] using
            (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hint_lim)
        exact hvol_lim
      have hev_le : F g₀ ≤ Filter.liminf (fun k : ℕ ↦ F (seq k)) atTop := by
        have hdens_meas : ∀ g : U,
            AEMeasurable (fun z : (⊤ : Opens E) ↦ stdGaussianDensity n (z : E))
              (TauCeti.variationMeasure volume (⊤ : Opens E)
                ((gaussianPolytope w g.1).indicator 1)) := fun g ↦
          ((measurable_stdGaussianDensity n).comp continuous_subtype_val.measurable).aemeasurable
        dsimp [F]
        rw [lintegral_eq_lintegral_meas_lt
          (f := fun z : (⊤ : Opens E) ↦ stdGaussianDensity n (z : E)) _
          (Filter.Eventually.of_forall fun z ↦ stdGaussianDensity_nonneg n z) (hdens_meas g₀)]
        calc (∫⁻ t in Ioi (0 : ℝ),
                TauCeti.variationMeasure volume (⊤ : Opens E)
                  ((gaussianPolytope w g₀.1).indicator 1)
                  {z : (⊤ : Opens E) | t < stdGaussianDensity n (z : E)})
            ≤ ∫⁻ t in Ioi (0 : ℝ), Filter.liminf (fun k : ℕ ↦
                TauCeti.variationMeasure volume (⊤ : Opens E)
                  ((gaussianPolytope w (seq k).1).indicator 1)
                  {z : (⊤ : Opens E) | t < stdGaussianDensity n (z : E)}) atTop :=
              setLIntegral_mono_ae' measurableSet_Ioi
                (Filter.Eventually.of_forall fun t _ ↦ hlevel t)
          _ ≤ Filter.liminf (fun k : ℕ ↦ ∫⁻ t in Ioi (0 : ℝ),
                TauCeti.variationMeasure volume (⊤ : Opens E)
                  ((gaussianPolytope w (seq k).1).indicator 1)
                  {z : (⊤ : Opens E) | t < stdGaussianDensity n (z : E)}) atTop :=
              lintegral_liminf_le fun k ↦ Antitone.measurable fun _ _ hle ↦
                measure_mono fun _ hz ↦ lt_of_le_of_lt hle hz
          _ = Filter.liminf (fun k : ℕ ↦
                ∫⁻ z : (⊤ : Opens E), ENNReal.ofReal (stdGaussianDensity n z)
                  ∂TauCeti.variationMeasure volume (⊤ : Opens E)
                    ((gaussianPolytope w (seq k).1).indicator 1)) atTop := by
              congr 1; ext k
              rw [lintegral_eq_lintegral_meas_lt
                (f := fun z : (⊤ : Opens E) ↦ stdGaussianDensity n (z : E)) _
                (Filter.Eventually.of_forall fun z ↦ stdGaussianDensity_nonneg n z)
                (hdens_meas (seq k))]
      have hlim_le : Filter.liminf (fun k : ℕ ↦ F (seq k)) atTop ≤ y :=
        (Filter.liminf_le_liminf (Filter.Eventually.of_forall hseq_mem)).trans_eq (liminf_const y)
      exact hev_le.trans hlim_le
    have hF_lsc : LowerSemicontinuous F := fun g₀ y hy ↦ by
      filter_upwards [(hS_closed y).isOpen_compl.mem_nhds
        (by simpa using not_le_of_gt hy)] with g hg
      exact not_le.mp (by simpa using hg)
    let F₀ : V → ℝ≥0∞ := fun g ↦ if hg : g ∈ U then F ⟨g, hg⟩ else 0
    have hF₀_lsc : LowerSemicontinuous F₀ := fun g₀ y hy ↦ by
      have hg₀ : g₀ ∈ U := by
        by_contra hnot
        simp only [F₀, hnot, ↓reduceDIte] at hy
        exact not_lt_zero hy
      have hsub_nhds : {g : V | ∃ hg : g ∈ U, y < F ⟨g, hg⟩} ∈ 𝓝 g₀ := by
        have hopen_im : IsOpen (Subtype.val '' {g : U | y < F g}) :=
          hU_open.isOpenMap_subtype_val _ (hF_lsc.isOpen_preimage y)
        refine Filter.mem_of_superset (hopen_im.mem_nhds ⟨⟨g₀, hg₀⟩, ?_, rfl⟩) ?_
        · simpa [F₀, hg₀] using hy
        · rintro _ ⟨⟨g, hg⟩, hgt, rfl⟩; exact ⟨hg, hgt⟩
      filter_upwards [hsub_nhds] with g ⟨hg, hgt⟩
      simpa [F₀, hg] using hgt
    have hmeas_toReal : Measurable (fun g : V ↦ (F₀ g).toReal) :=
      ENNReal.measurable_toReal.comp hF₀_lsc.measurable
    refine hmeas_toReal.aestronglyMeasurable.congr ?_
    filter_upwards [hU_ae] with g hg
    dsimp only [F₀]; simp only [hg, ↓reduceDIte, ← hF_eq ⟨g, hg⟩]

private lemma eventually_exp_neg_mul_le {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, Real.exp (-c * (n : ℝ)) ≤ ε := by
  have hlim : Tendsto (fun n : ℕ ↦ Real.exp (-c * (n : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp
      (tendsto_neg_atBot_iff.mpr (tendsto_natCast_atTop_atTop.const_mul_atTop hc))
  exact hlim.eventually (Iic_mem_nhds hε)

/-- Exponential decay of the bad norm event for $\mathrm{Naz}'(w_n, s_n)$: for every `c' > 1`,
letting $C' = \frac{1}{16}(c' - 1)^2 > 0$, eventually both
$2 s_n e^{-(c'-1)^2 n / 8} \sqrt{2n} \le e^{-C' n}$ and
$\Pr[\forall i, \|g_i\| \le c' \sqrt{n}] \ge 1 - e^{-C' n}$. -/
theorem gaussianPolytope_bad_event_exp_decay {c' : ℝ} (hc' : 1 < c') :
    ∀ᶠ n : ℕ in Filter.atTop,
      2 * (gaussianPolytopeNumHalfspaces n : ℝ) *
          Real.exp (-(1 / 8 : ℝ) * (c' - 1) ^ 2 * (n : ℝ)) * Real.sqrt (2 * (n : ℝ)) ≤
        Real.exp (-((1 / 16 : ℝ) * (c' - 1) ^ 2) * (n : ℝ)) ∧
      1 - Real.exp (-((1 / 16 : ℝ) * (c' - 1) ^ 2) * (n : ℝ)) ≤
        (gaussianPolytopeMeasure n (gaussianPolytopeNumHalfspaces n)).real
          {g : Fin (gaussianPolytopeNumHalfspaces n) → EuclideanSpace ℝ (Fin n) |
            ∀ i, ‖g i‖ ≤ c' * Real.sqrt (n : ℝ)} := by
  let C' : ℝ := (1 / 16 : ℝ) * (c' - 1) ^ 2
  have hC' : 0 < C' := by dsimp [C']; positivity
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_polytope_subexp_le_exp 2 C' zero_le_two hC'] with n hn1 hsub
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hrt2n_ge1 : 1 ≤ Real.sqrt (2 * (n : ℝ)) := by
    rw [Real.le_sqrt zero_le_one (by positivity)]; linarith
  have hexp_split :
      Real.exp (-(1 / 8 : ℝ) * (c' - 1) ^ 2 * (n : ℝ)) =
        Real.exp (-C' * (n : ℝ)) * Real.exp (-C' * (n : ℝ)) := by
    rw [← Real.exp_add]; congr 1; dsimp [C']; ring
  have hdecay :
      2 * (gaussianPolytopeNumHalfspaces n : ℝ) *
          Real.exp (-(1 / 8 : ℝ) * (c' - 1) ^ 2 * (n : ℝ)) * Real.sqrt (2 * (n : ℝ)) ≤
        Real.exp (-C' * (n : ℝ)) := by
    calc 2 * (gaussianPolytopeNumHalfspaces n : ℝ) *
            Real.exp (-(1 / 8 : ℝ) * (c' - 1) ^ 2 * (n : ℝ)) * Real.sqrt (2 * (n : ℝ))
        = (2 * (gaussianPolytopeNumHalfspaces n : ℝ) * Real.sqrt (2 * (n : ℝ))) *
            Real.exp (-C' * (n : ℝ)) * Real.exp (-C' * (n : ℝ)) := by
          rw [hexp_split]; ring
      _ ≤ Real.exp (C' * (n : ℝ)) * Real.exp (-C' * (n : ℝ)) * Real.exp (-C' * (n : ℝ)) := by
          gcongr
      _ = Real.exp (-C' * (n : ℝ)) := by
          rw [← Real.exp_add, show C' * (n : ℝ) + -C' * (n : ℝ) = 0 by ring, Real.exp_zero,
            one_mul]
  have hbad_le :
      2 * (gaussianPolytopeNumHalfspaces n : ℝ) *
          Real.exp (-(1 / 8 : ℝ) * (c' - 1) ^ 2 * (n : ℝ)) ≤
        Real.exp (-C' * (n : ℝ)) := by
    have hnn : 0 ≤ 2 * (gaussianPolytopeNumHalfspaces n : ℝ) *
        Real.exp (-(1 / 8 : ℝ) * (c' - 1) ^ 2 * (n : ℝ)) := by positivity
    calc 2 * (gaussianPolytopeNumHalfspaces n : ℝ) *
            Real.exp (-(1 / 8 : ℝ) * (c' - 1) ^ 2 * (n : ℝ))
        ≤ 2 * (gaussianPolytopeNumHalfspaces n : ℝ) *
            Real.exp (-(1 / 8 : ℝ) * (c' - 1) ^ 2 * (n : ℝ)) * Real.sqrt (2 * (n : ℝ)) :=
          le_mul_of_one_le_right hnn hrt2n_ge1
      _ ≤ Real.exp (-C' * (n : ℝ)) := hdecay
  have hgood := gaussianPolytope_good_event_ge (s := gaussianPolytopeNumHalfspaces n) hn1 hc'
  exact ⟨hdecay, by linarith⟩

/-- Good-event Gaussian surface area upper bound for $\mathrm{Naz}'(w_n, s_n)$: for every
`c' > 1`, letting $E_n = \{g \mid \forall i, \|g_i\| \le c'\sqrt{n}\}$ and
$C_{\mathrm{err}} = 1/64$, eventually both the restricted integral and conditional expectation over
$E_n$ satisfy
$\int_{E_n} \mathbf{TInf}[\mathrm{Naz}'(w_n, g)] \le
2 n^{1/4} \int_{E_n} \mathrm{GSA}(\mathrm{Naz}'(w_n, g)) + e^{-C_{\mathrm{err}} n}$ and
$\mathbb{E}[\mathbf{TInf}[\mathrm{Naz}'(w_n, g)] \mid E_n] \le
2 n^{1/4} \mathbb{E}[\mathrm{GSA}(\mathrm{Naz}'(w_n, g)) \mid E_n] + e^{-C_{\mathrm{err}} n}$. -/
theorem gaussianPolytope_good_event_gsa_bound {c' : ℝ} (hc' : 1 < c') :
    ∀ᶠ n : ℕ in Filter.atTop,
      let w := gaussianPolytopeWidth n
      let s := gaussianPolytopeNumHalfspaces n
      let μ := gaussianPolytopeMeasure n s
      let good : Set (Fin s → EuclideanSpace ℝ (Fin n)) :=
        {g | ∀ i : Fin s, ‖g i‖ ≤ c' * Real.sqrt (n : ℝ)}
      (∫ g in good, totalConvexInfluence n (gaussianPolytope w g) ∂μ ≤
        2 * (n : ℝ) ^ ((1 : ℝ) / 4) *
          (∫ g in good, gaussianSurfaceArea n (gaussianPolytope w g) ∂μ) +
          Real.exp (-(1 / 64 : ℝ) * (n : ℝ))) ∧
      (⨍ g in good, totalConvexInfluence n (gaussianPolytope w g) ∂μ ≤
        2 * (n : ℝ) ^ ((1 : ℝ) / 4) *
          (⨍ g in good, gaussianSurfaceArea n (gaussianPolytope w g) ∂μ) +
          Real.exp (-(1 / 64 : ℝ) * (n : ℝ))) := by
  let C' : ℝ := (1 / 16 : ℝ) * (c' - 1) ^ 2
  have hC' : 0 < C' := by dsimp [C']; positivity
  have hgood_half := eventually_exp_neg_mul_le hC' (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [eventually_ge_atTop (2 : ℕ), gaussianPolytope_bad_event_exp_decay hc',
    hgood_half, eventually_polytope_subexp_le_exp 4 (1 / 64 : ℝ) (by norm_num)
      (by norm_num : (0 : ℝ) < 1 / 64)] with n hn2 ⟨_, hgood_prob⟩ hC_half hsub4
  dsimp only
  let w := gaussianPolytopeWidth n
  let s := gaussianPolytopeNumHalfspaces n
  let E := EuclideanSpace ℝ (Fin n)
  let γ := ProbabilityTheory.stdGaussian E
  let μ := gaussianPolytopeMeasure n s
  let good : Set (Fin s → E) := {g | ∀ i : Fin s, ‖g i‖ ≤ c' * Real.sqrt (n : ℝ)}
  let low : Set (Fin s → E) := {g | g ∈ good ∧ ∃ i : Fin s, ‖g i‖ < Real.sqrt (n : ℝ) / 2}
  let core : Set (Fin s → E) := {g | g ∈ good ∧ ∀ i : Fin s, Real.sqrt (n : ℝ) / 2 ≤ ‖g i‖}
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hw_pos : 0 < w := Real.rpow_pos_of_pos hn_pos _
  have hα_pos : 0 < Real.sqrt (n : ℝ) / 2 := by positivity
  have hgood_meas : MeasurableSet good := by
    rw [show good = ⋂ i : Fin s, {g : Fin s → E | ‖g i‖ ≤ c' * Real.sqrt (n : ℝ)} by
      ext g; simp [good]]
    exact MeasurableSet.iInter fun i ↦
      (isClosed_le (continuous_norm.comp (continuous_apply i)) continuous_const).measurableSet
  have hlow_meas : MeasurableSet low := by
    rw [show low = good ∩ ⋃ i : Fin s, {g : Fin s → E | ‖g i‖ < Real.sqrt (n : ℝ) / 2} by
      ext g; simp [low]]
    exact hgood_meas.inter (MeasurableSet.iUnion fun i ↦
      (isOpen_lt (continuous_norm.comp (continuous_apply i)) continuous_const).measurableSet)
  have hcore_meas : MeasurableSet core := by
    rw [show core = good ∩ ⋂ i : Fin s, {g : Fin s → E | Real.sqrt (n : ℝ) / 2 ≤ ‖g i‖} by
      ext g; simp [core]]
    exact hgood_meas.inter (MeasurableSet.iInter fun i ↦
      (isClosed_le continuous_const (continuous_norm.comp (continuous_apply i))).measurableSet)
  have hdisj : Disjoint core low := Set.disjoint_left.mpr fun g hgc hgl ↦ by
    obtain ⟨i, hi⟩ := hgl.2; exact not_lt_of_ge (hgc.2 i) hi
  have hunion : core ∪ low = good := by
    ext g; simp only [mem_union, core, low, mem_ofPred_eq]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hg ↦ ?_⟩
    by_cases h : ∀ i : Fin s, Real.sqrt (n : ℝ) / 2 ≤ ‖g i‖
    · exact Or.inl ⟨hg, h⟩
    · push Not at h; exact Or.inr ⟨hg, h⟩
  have htinf_int : Integrable (fun g ↦ totalConvexInfluence n (gaussianPolytope w g)) μ :=
    integrable_totalConvexInfluence_gaussianPolytope w
  have hgsa_int : Integrable (fun g ↦ gaussianSurfaceArea n (gaussianPolytope w g)) μ :=
    Integrable.of_bound (aestronglyMeasurable_gaussianSurfaceArea_gaussianPolytope w)
      (4 * (n : ℝ) ^ ((1 : ℝ) / 4)) (Filter.Eventually.of_forall fun g ↦ by
        rw [Real.norm_of_nonneg (gaussianSurfaceArea_nonneg n _)]
        exact convex_gaussianSurfaceArea_le_four_mul (convex_gaussianPolytope w g))
  have hw_ratio : w / (Real.sqrt (n : ℝ) / 2) = 2 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    dsimp [w]; rw [gaussianPolytopeWidth_apply, Real.sqrt_eq_rpow, div_div_eq_mul_div, mul_comm _ 2,
      mul_div_assoc, ← Real.rpow_sub hn_pos]
    norm_num
  have hcore_le :
      ∫ g in core, totalConvexInfluence n (gaussianPolytope w g) ∂μ ≤
        2 * (n : ℝ) ^ ((1 : ℝ) / 4) *
          ∫ g in good, gaussianSurfaceArea n (gaussianPolytope w g) ∂μ := by
    have hpt : ∀ g ∈ core,
        totalConvexInfluence n (gaussianPolytope w g) ≤
          2 * (n : ℝ) ^ ((1 : ℝ) / 4) * gaussianSurfaceArea n (gaussianPolytope w g) := by
      intro g hg
      have hle := totalConvexInfluence_gaussianPolytope_le hn2 hw_pos hα_pos hg.2
      rwa [hw_ratio] at hle
    have h1 := setIntegral_mono_on htinf_int.integrableOn
      (hgsa_int.const_mul _).integrableOn hcore_meas hpt
    rw [integral_const_mul] at h1
    have hcore_sub : core ⊆ good := fun _ h ↦ h.1
    have h2 :
        ∫ g in core, gaussianSurfaceArea n (gaussianPolytope w g) ∂μ ≤
          ∫ g in good, gaussianSurfaceArea n (gaussianPolytope w g) ∂μ :=
      setIntegral_mono_set hgsa_int.integrableOn
        (Filter.Eventually.of_forall fun g ↦ gaussianSurfaceArea_nonneg n _)
        (Filter.Eventually.of_forall hcore_sub)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hlow_prob : μ.real low ≤ 2 * (s : ℝ) * Real.exp (-(n : ℝ) / 32) := by
    have hsub : low ⊆ ⋃ i : Fin s,
        {g : Fin s → E | Real.sqrt (n : ℝ) / 2 ≤ |‖g i‖ - Real.sqrt (n : ℝ)|} := by
      intro g hg; obtain ⟨i, hi⟩ := hg.2
      refine mem_iUnion.mpr ⟨i, ?_⟩; simp only [mem_ofPred_eq]
      exact (show Real.sqrt (n : ℝ) / 2 ≤ -(‖g i‖ - Real.sqrt (n : ℝ)) by linarith).trans
        (neg_le_abs _)
    have hcoord (i : Fin s) :
        μ.real {g : Fin s → E | Real.sqrt (n : ℝ) / 2 ≤ |‖g i‖ - Real.sqrt (n : ℝ)|} =
          γ.real {x : E | Real.sqrt (n : ℝ) / 2 ≤ |‖x‖ - Real.sqrt (n : ℝ)|} := by
      have hmeas : MeasurableSet {x : E | Real.sqrt (n : ℝ) / 2 ≤ |‖x‖ - Real.sqrt (n : ℝ)|} :=
        (isClosed_le continuous_const
          (continuous_abs.comp (continuous_norm.sub continuous_const))).measurableSet
      simpa [μ, gaussianPolytopeMeasure_def, Measure.real] using congr_arg ENNReal.toReal
        ((measurePreserving_eval (fun _ : Fin s ↦ γ) i).measure_preimage hmeas.nullMeasurableSet)
    have hsq32 : -(1 / 8 : ℝ) * (Real.sqrt (n : ℝ) / 2) ^ 2 = -(n : ℝ) / 32 := by
      rw [div_pow, Real.sq_sqrt hn_pos.le]; ring
    refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
    simp_rw [hcoord]
    refine (Finset.sum_le_sum fun _ _ ↦ stdGaussian_norm_sub_sqrt_ge_le n hα_pos).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsq32]; ring
  have hlow_le :
      ∫ g in low, totalConvexInfluence n (gaussianPolytope w g) ∂μ ≤
        2 * (s : ℝ) * Real.exp (-(n : ℝ) / 32) * Real.sqrt (2 * (n : ℝ)) := by
    have h1 :
        ∫ g in low, totalConvexInfluence n (gaussianPolytope w g) ∂μ ≤
          ∫ _ in low, Real.sqrt (2 * (n : ℝ)) ∂μ :=
      setIntegral_mono_on htinf_int.integrableOn (integrableOn_const (hs := measure_ne_top _ _))
        hlow_meas fun g _ ↦
          totalConvexInfluence_le_sqrt_two_mul_dim (measurableSet_gaussianPolytope w g)
    rw [setIntegral_const, smul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hlow_prob (Real.sqrt_nonneg _))
  have hsplit :
      ∫ g in good, totalConvexInfluence n (gaussianPolytope w g) ∂μ =
        (∫ g in core, totalConvexInfluence n (gaussianPolytope w g) ∂μ) +
          (∫ g in low, totalConvexInfluence n (gaussianPolytope w g) ∂μ) := by
    rw [← hunion]
    exact setIntegral_union hdisj hlow_meas htinf_int.integrableOn htinf_int.integrableOn
  have hexp64_split :
      Real.exp (-(n : ℝ) / 32) =
        Real.exp (-(1 / 64 : ℝ) * (n : ℝ)) * Real.exp (-(1 / 64 : ℝ) * (n : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have herr4 :
      4 * (s : ℝ) * Real.exp (-(n : ℝ) / 32) * Real.sqrt (2 * (n : ℝ)) ≤
        Real.exp (-(1 / 64 : ℝ) * (n : ℝ)) := by
    calc 4 * (s : ℝ) * Real.exp (-(n : ℝ) / 32) * Real.sqrt (2 * (n : ℝ))
        = (4 * (s : ℝ) * Real.sqrt (2 * (n : ℝ))) *
            Real.exp (-(1 / 64 : ℝ) * (n : ℝ)) * Real.exp (-(1 / 64 : ℝ) * (n : ℝ)) := by
          rw [hexp64_split]; ring
      _ ≤ Real.exp ((1 / 64 : ℝ) * (n : ℝ)) *
            Real.exp (-(1 / 64 : ℝ) * (n : ℝ)) * Real.exp (-(1 / 64 : ℝ) * (n : ℝ)) := by
          gcongr
      _ = Real.exp (-(1 / 64 : ℝ) * (n : ℝ)) := by
          rw [← Real.exp_add, show (1 / 64 : ℝ) * (n : ℝ) + -(1 / 64 : ℝ) * (n : ℝ) = 0 by ring,
            Real.exp_zero, one_mul]
  have herr2 :
      2 * (s : ℝ) * Real.exp (-(n : ℝ) / 32) * Real.sqrt (2 * (n : ℝ)) ≤
        Real.exp (-(1 / 64 : ℝ) * (n : ℝ)) := by
    have hnn : 0 ≤ (s : ℝ) * Real.exp (-(n : ℝ) / 32) * Real.sqrt (2 * (n : ℝ)) := by positivity
    linarith
  have hint_good :
      ∫ g in good, totalConvexInfluence n (gaussianPolytope w g) ∂μ ≤
        2 * (n : ℝ) ^ ((1 : ℝ) / 4) *
          (∫ g in good, gaussianSurfaceArea n (gaussianPolytope w g) ∂μ) +
          Real.exp (-(1 / 64 : ℝ) * (n : ℝ)) := by
    linarith [hsplit, hcore_le, hlow_le, herr2]
  refine ⟨hint_good, ?_⟩
  have hgood_half_ge : (1 / 2 : ℝ) ≤ μ.real good := by linarith
  have hgood_pos : 0 < μ.real good := by linarith
  have hinv_le : (μ.real good)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hgood_pos zero_lt_two]; linarith
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  have hlow_scaled :
      (μ.real good)⁻¹ * (2 * (s : ℝ) * Real.exp (-(n : ℝ) / 32) * Real.sqrt (2 * (n : ℝ))) ≤
        Real.exp (-(1 / 64 : ℝ) * (n : ℝ)) := by
    have hnn : 0 ≤ 2 * (s : ℝ) * Real.exp (-(n : ℝ) / 32) * Real.sqrt (2 * (n : ℝ)) := by positivity
    calc (μ.real good)⁻¹ * (2 * (s : ℝ) * Real.exp (-(n : ℝ) / 32) * Real.sqrt (2 * (n : ℝ)))
        ≤ 2 * (2 * (s : ℝ) * Real.exp (-(n : ℝ) / 32) * Real.sqrt (2 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hinv_le hnn
      _ = 4 * (s : ℝ) * Real.exp (-(n : ℝ) / 32) * Real.sqrt (2 * (n : ℝ)) := by ring
      _ ≤ Real.exp (-(1 / 64 : ℝ) * (n : ℝ)) := herr4
  have havg_bound :
      (μ.real good)⁻¹ * (∫ g in good, totalConvexInfluence n (gaussianPolytope w g) ∂μ) ≤
        (μ.real good)⁻¹ * (2 * (n : ℝ) ^ ((1 : ℝ) / 4) *
            (∫ g in good, gaussianSurfaceArea n (gaussianPolytope w g) ∂μ) +
          2 * (s : ℝ) * Real.exp (-(n : ℝ) / 32) * Real.sqrt (2 * (n : ℝ))) := by
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hgood_pos.le)
    linarith [hsplit, hcore_le, hlow_le]
  calc (μ.real good)⁻¹ * (∫ g in good, totalConvexInfluence n (gaussianPolytope w g) ∂μ)
      ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 4) *
          ((μ.real good)⁻¹ * (∫ g in good, gaussianSurfaceArea n (gaussianPolytope w g) ∂μ)) +
          (μ.real good)⁻¹ * (2 * (s : ℝ) * Real.exp (-(n : ℝ) / 32) * Real.sqrt (2 * (n : ℝ))) :=
        havg_bound.trans_eq (by ring)
    _ ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 4) *
          ((μ.real good)⁻¹ * (∫ g in good, gaussianSurfaceArea n (gaussianPolytope w g) ∂μ)) +
          Real.exp (-(1 / 64 : ℝ) * (n : ℝ)) := by linarith

/-- Existence of a good Gaussian polytope with $\Omega(n^{1/4})$ Gaussian surface area: for
every `c' > 1`, there exists `c_gsa > 0` such that eventually there exists a vector tuple
`g : Fin (gaussianPolytopeNumHalfspaces n) → EuclideanSpace ℝ (Fin n)` satisfying
`∀ i, ‖g i‖ ≤ c' * √n` and
`c_gsa * n ^ (1 / 4) ≤ GSA(gaussianPolytope (gaussianPolytopeWidth n) g)`. -/
theorem exists_good_gaussianPolytope_gaussianSurfaceArea_ge {c' : ℝ} (hc' : 1 < c') :
    ∃ c_gsa : ℝ, 0 < c_gsa ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ∃ g : Fin (gaussianPolytopeNumHalfspaces n) → EuclideanSpace ℝ (Fin n),
          (∀ i, ‖g i‖ ≤ c' * Real.sqrt (n : ℝ)) ∧
            c_gsa * (n : ℝ) ^ ((1 : ℝ) / 4) ≤
              gaussianSurfaceArea n (gaussianPolytope (gaussianPolytopeWidth n) g) := by
  obtain ⟨c_inf, hc_inf_pos, h_ev_inf⟩ := gaussianPolytope_expected_influence_ge
  let C' : ℝ := (1 / 16 : ℝ) * (c' - 1) ^ 2
  have hC' : 0 < C' := by dsimp [C']; positivity
  have h_err1 := eventually_exp_neg_mul_le hC' (by positivity : (0 : ℝ) < c_inf / 4 * 1)
  have h_err2 := eventually_exp_neg_mul_le (by norm_num : (0 : ℝ) < 1 / 64)
    (by positivity : (0 : ℝ) < c_inf / 4 * 1)
  have hgood_half := eventually_exp_neg_mul_le hC' (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨c_inf / 4, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), h_ev_inf, gaussianPolytope_bad_event_exp_decay hc',
    gaussianPolytope_good_event_gsa_bound hc', h_err1, h_err2, hgood_half] with
    n hn1 hinf ⟨hbad_decay, hgood_prob⟩ ⟨_, havg_gsa⟩ herr1 herr2 hChalf
  let w := gaussianPolytopeWidth n
  let s := gaussianPolytopeNumHalfspaces n
  let μ := gaussianPolytopeMeasure n s
  let good : Set (Fin s → EuclideanSpace ℝ (Fin n)) :=
    {g | ∀ i : Fin s, ‖g i‖ ≤ c' * Real.sqrt (n : ℝ)}
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hsqrt_ge1 : 1 ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt zero_le_one hn_pos.le]; exact_mod_cast hn1
  have herr1' : Real.exp (-C' * (n : ℝ)) ≤ (c_inf / 4) * Real.sqrt (n : ℝ) :=
    herr1.trans (by nlinarith)
  have herr2' : Real.exp (-(1 / 64 : ℝ) * (n : ℝ)) ≤ (c_inf / 4) * Real.sqrt (n : ℝ) :=
    herr2.trans (by nlinarith)
  have hsplit := gaussianPolytope_integral_good_bad_le (s := s) hn1 hc' w
  have hint_good_ge :
      (3 / 4 : ℝ) * c_inf * Real.sqrt (n : ℝ) ≤
        ∫ g in good, totalConvexInfluence n (gaussianPolytope w g) ∂μ := by
    linarith [hinf, hsplit, hbad_decay, herr1']
  have hgood_ge_half : (1 / 2 : ℝ) ≤ μ.real good := by linarith
  have hgood_pos : 0 < μ.real good := by linarith
  have hgood_le_one : μ.real good ≤ 1 := measureReal_le_one
  have hinv_ge1 : 1 ≤ (μ.real good)⁻¹ := (one_le_inv₀ hgood_pos).mpr hgood_le_one
  have hint_good_nn : 0 ≤ ∫ g in good, totalConvexInfluence n (gaussianPolytope w g) ∂μ :=
    (by positivity : 0 ≤ (3 / 4 : ℝ) * c_inf * Real.sqrt (n : ℝ)).trans hint_good_ge
  have havg_tinf_ge :
      (3 / 4 : ℝ) * c_inf * Real.sqrt (n : ℝ) ≤
        ⨍ g in good, totalConvexInfluence n (gaussianPolytope w g) ∂μ := by
    rw [setAverage_eq, smul_eq_mul]
    calc (3 / 4 : ℝ) * c_inf * Real.sqrt (n : ℝ)
        ≤ ∫ g in good, totalConvexInfluence n (gaussianPolytope w g) ∂μ := hint_good_ge
      _ = 1 * ∫ g in good, totalConvexInfluence n (gaussianPolytope w g) ∂μ := (one_mul _).symm
      _ ≤ (μ.real good)⁻¹ * ∫ g in good, totalConvexInfluence n (gaussianPolytope w g) ∂μ :=
          mul_le_mul_of_nonneg_right hinv_ge1 hint_good_nn
  have havg_mul_ge :
      (c_inf / 2) * Real.sqrt (n : ℝ) ≤
        2 * (n : ℝ) ^ ((1 : ℝ) / 4) *
          (⨍ g in good, gaussianSurfaceArea n (gaussianPolytope w g) ∂μ) := by
    linarith [havg_tinf_ge, havg_gsa, herr2']
  have hsqrt_split : Real.sqrt (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]; congr 1; norm_num
  have hq_pos : 0 < 2 * (n : ℝ) ^ ((1 : ℝ) / 4) := by positivity
  have havg_gsa_ge :
      (c_inf / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) ≤
        ⨍ g in good, gaussianSurfaceArea n (gaussianPolytope w g) ∂μ := by
    refine le_of_mul_le_mul_left ?_ hq_pos
    calc 2 * (n : ℝ) ^ ((1 : ℝ) / 4) * ((c_inf / 4) * (n : ℝ) ^ ((1 : ℝ) / 4))
        = (c_inf / 2) * ((n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      _ = (c_inf / 2) * Real.sqrt (n : ℝ) := by rw [← hsqrt_split]
      _ ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 4) *
            (⨍ g in good, gaussianSurfaceArea n (gaussianPolytope w g) ∂μ) := havg_mul_ge
  have hgsa_int : Integrable (fun g ↦ gaussianSurfaceArea n (gaussianPolytope w g)) μ :=
    Integrable.of_bound (aestronglyMeasurable_gaussianSurfaceArea_gaussianPolytope w)
      (4 * (n : ℝ) ^ ((1 : ℝ) / 4)) (Filter.Eventually.of_forall fun g ↦ by
        rw [Real.norm_of_nonneg (gaussianSurfaceArea_nonneg n _)]
        exact convex_gaussianSurfaceArea_le_four_mul (convex_gaussianPolytope w g))
  have hμ_ne0 : μ good ≠ 0 := fun h0 ↦ by
    have : μ.real good = 0 := by simp [Measure.real, h0]
    linarith
  obtain ⟨g, hg_mem, hg_gsa⟩ :=
    MeasureTheory.exists_setAverage_le hμ_ne0 (measure_ne_top μ good) hgsa_int.integrableOn
  exact ⟨g, hg_mem, havg_gsa_ge.trans hg_gsa⟩

end Papers.arxiv_2508_20079
