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

public import Papers.arxiv_2508_20079.ConvexInfluence
public import Papers.arxiv_2508_20079.GaussianTails
public import Papers.arxiv_2508_20079.NazarovAsymptotics
public import Papers.arxiv_2508_20079.SphericalCap
public import TauCeti.Analysis.BoundedVariation.Hyperplane
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.BlowUp

/-!
# Nazarov's Spherical Polytope Construction and Main Lower Bound Theorem

This module formalizes Subsections 3.1–3.2 and Nazarov's theorem (`thm:naz`) of Nadimpalli and
Pascale (*On the Maximal Gaussian Perimeter of Convex Sets, Revisited*, `arXiv:2508.20079`), proven
completely under standard Lean axioms.

## Main Definitions

* `Papers.arxiv_2508_20079.gaussianPolytope` and
  `Papers.arxiv_2508_20079.gaussianPolytopeMeasure`: the random Gaussian polytope
  $\mathrm{Naz}'(w, s) = \bigcap_{i=1}^s \{x \in \mathbb{R}^n : \langle x, g_i \rangle \le w\}$
  from Subsection 3.1.
* `Papers.arxiv_2508_20079.nazarovPolytope` and `Papers.arxiv_2508_20079.nazarovMeasure`:
  Nazarov's random spherical polytope
  $\mathrm{Naz}(r, s) = \bigcap_{i=1}^s \{x \in \mathbb{R}^n : \langle x, v_i \rangle \le r\}$
  from Subsection 3.2.

## Main Results

* `Papers.arxiv_2508_20079.integral_totalConvexInfluence_gaussianPolytope`,
  `Papers.arxiv_2508_20079.gaussianPolytope_good_event_ge`, and
  `Papers.arxiv_2508_20079.totalConvexInfluence_gaussianPolytope_le`: expected total influence,
  good-event concentration, and surface-area bound for $\mathrm{Naz}'(w, s)$.
* `Papers.arxiv_2508_20079.totalConvexInfluence_nazarovPolytope_eq` and
  `Papers.arxiv_2508_20079.integral_totalConvexInfluence_nazarovPolytope_eq`:
  exact identity $\mathbf{TInf}[K] = r \cdot \mathrm{GSA}(K)$ (`eq:naz-SA-inf`).
* `Papers.arxiv_2508_20079.integral_totalConvexInfluence_nazarovPolytope_eq_expectation`:
  exact expected total influence formula (`eq:inf-dilation-equality`).
* `Papers.arxiv_2508_20079.exists_nazarovPolytope_gaussianSurfaceArea_ge_of_expectation_ge`,
  `Papers.arxiv_2508_20079.exists_convex_gaussianSurfaceArea_pos_const_ge`,
  `Papers.arxiv_2508_20079.eventually_pos_const_le_maxConvexGSA`, and
  `Papers.arxiv_2508_20079.exists_pos_const_maxConvexGSA_ereal_liminf`:
  probabilistic extraction of convex sets with $\Omega(n^{1/4})$ Gaussian surface area.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set TopologicalSpace
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2508_20079

/-! ### 1. Gaussian Polytope Warmup (`subsec:warmup`) -/

/-- Random Gaussian polytope
$\mathrm{Naz}'(w, s) = \bigcap_{i=1}^s \{x \in \mathbb{R}^n : \langle x, g_i \rangle \le w\}$. -/
def gaussianPolytope {n s : ℕ} (w : ℝ) (g : Fin s → EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ⋂ i : Fin s, {x | inner ℝ x (g i) ≤ w}

/-- Definitional unfolding lemma for `gaussianPolytope`. -/
theorem gaussianPolytope_def {n s : ℕ} (w : ℝ) (g : Fin s → EuclideanSpace ℝ (Fin n)) :
    gaussianPolytope w g = ⋂ i : Fin s, {x | inner ℝ x (g i) ≤ w} := by
  delta gaussianPolytope; rfl

/-- Membership characterization for `gaussianPolytope`. -/
@[simp]
theorem mem_gaussianPolytope_iff {n s : ℕ} (w : ℝ) (g : Fin s → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ gaussianPolytope w g ↔ ∀ i : Fin s, inner ℝ x (g i) ≤ w := by
  rw [gaussianPolytope_def, mem_iInter]; rfl

/-- Product of $s$ independent copies of $N(0, I_n)$ generating `gaussianPolytope`. -/
def gaussianPolytopeMeasure (n s : ℕ) : Measure (Fin s → EuclideanSpace ℝ (Fin n)) :=
  Measure.pi fun _ : Fin s ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))

/-- Definitional unfolding lemma for `gaussianPolytopeMeasure`. -/
theorem gaussianPolytopeMeasure_def (n s : ℕ) :
    gaussianPolytopeMeasure n s =
      Measure.pi fun _ : Fin s ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  delta gaussianPolytopeMeasure; rfl

/-- `gaussianPolytopeMeasure n s` is a probability measure. -/
instance isProbabilityMeasure_gaussianPolytopeMeasure (n s : ℕ) :
    IsProbabilityMeasure (gaussianPolytopeMeasure n s) := by
  rw [gaussianPolytopeMeasure_def]; infer_instance

/-- Every `gaussianPolytope w g` is convex. -/
theorem convex_gaussianPolytope {n s : ℕ} (w : ℝ) (g : Fin s → EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (gaussianPolytope w g) := by
  rw [gaussianPolytope_def]
  refine convex_iInter fun i x hx y hy a b ha hb hab ↦ ?_
  simp only [mem_ofPred_eq, inner_add_left, inner_smul_left, RCLike.conj_to_real] at hx hy ⊢
  calc a * inner ℝ x (g i) + b * inner ℝ y (g i)
      ≤ a * w + b * w := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = (a + b) * w := by ring
    _ = w := by rw [hab, one_mul]

/-- Every `gaussianPolytope w g` is closed. -/
theorem isClosed_gaussianPolytope {n s : ℕ} (w : ℝ) (g : Fin s → EuclideanSpace ℝ (Fin n)) :
    IsClosed (gaussianPolytope w g) := by
  rw [gaussianPolytope_def]
  exact isClosed_iInter fun i ↦ isClosed_le (continuous_id.inner continuous_const) continuous_const

/-- Every `gaussianPolytope w g` is measurable. -/
theorem measurableSet_gaussianPolytope {n s : ℕ} (w : ℝ) (g : Fin s → EuclideanSpace ℝ (Fin n)) :
    MeasurableSet (gaussianPolytope w g) :=
  (isClosed_gaussianPolytope w g).measurableSet

private lemma integrable_norm_sq_stdGaussian (n : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  simpa using (IsGaussian.memLp_two_id (μ := ProbabilityTheory.stdGaussian
    (EuclideanSpace ℝ (Fin n)))).integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0)

private lemma setIntegral_stdGaussian_eq_integral_mul {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : MeasurableSet K)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ x in K, f x ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ x, K.indicator (fun y ↦ f y * stdGaussianDensity n y) x ∂volume := by
  rw [stdGaussian_eq_withDensity, ← integral_indicator hK]
  let d : EuclideanSpace ℝ (Fin n) → ℝ≥0 := fun x ↦ (stdGaussianDensity n x).toNNReal
  have hnn : (fun x ↦ ENNReal.ofReal (stdGaussianDensity n x)) = fun x ↦ (d x : ℝ≥0∞) := by
    ext x; rw [ENNReal.ofReal_eq_coe_nnreal (stdGaussianDensity_nonneg n x)]
    dsimp [d]; rw [Real.toNNReal_of_nonneg (stdGaussianDensity_nonneg n x)]
  rw [hnn, integral_withDensity_eq_integral_smul (measurable_stdGaussianDensity n).real_toNNReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ K
  · dsimp only
    rw [indicator_of_mem hx, indicator_of_mem hx, NNReal.smul_def,
      Real.coe_toNNReal _ (stdGaussianDensity_nonneg n x), smul_eq_mul, mul_comm]
  · simp [hx]

private lemma stdGaussian_real_inner_le_eq_cdf {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (w : ℝ) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {u | inner ℝ x u ≤ w} =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (w / ‖x‖) := by
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ x
  have hL_apply : ∀ u : EuclideanSpace ℝ (Fin n), L u = inner ℝ x u :=
    fun u ↦ innerSL_apply_apply ℝ x u
  have hpre : L ⁻¹' Set.Iic w = {u | inner ℝ x u ≤ w} := by ext u; simp [hL_apply]
  let v : ℝ≥0 := NNReal.mk (‖x‖ ^ 2) (sq_nonneg ‖x‖)
  have hlaw : γ.map L = ProbabilityTheory.gaussianReal 0 v := by
    rw [IsGaussian.map_eq_gaussianReal]
    have hmean : ∫ u, L u ∂γ = 0 := by
      rw [L.integral_comp_id_comm IsGaussian.integrable_fun_id, integral_id_stdGaussian, map_zero]
    have hvar : Var[L; γ] = ‖x‖ ^ 2 := by
      have hcov : cov[fun u : EuclideanSpace ℝ (Fin n) ↦ inner ℝ x u,
          fun u : EuclideanSpace ℝ (Fin n) ↦ inner ℝ x u; γ] =
          covarianceBilin γ x x :=
        (covarianceBilin_apply_eq_cov (μ := γ) IsGaussian.memLp_two_id x x).symm
      rw [← covariance_self L.continuous.aemeasurable]
      change cov[fun u : EuclideanSpace ℝ (Fin n) ↦ L u,
          fun u : EuclideanSpace ℝ (Fin n) ↦ L u; γ] = ‖x‖ ^ 2
      simp_rw [hL_apply]
      rw [hcov, covarianceBilin_stdGaussian, hL_apply, real_inner_self_eq_norm_sq]
    rw [hmean, hvar]; congr 1; ext; simp [v, Real.toNNReal_of_nonneg (sq_nonneg ‖x‖)]
  have hv_ne : v ≠ 0 := fun hv0 ↦
    hx (norm_eq_zero.mp (sq_eq_zero_iff.mp (congr_arg NNReal.toReal hv0)))
  rw [← hpre, ← map_measureReal_apply L.measurable measurableSet_Iic,
    ← cdf_eq_real, hlaw, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv_ne w,
    sub_zero, show (v : ℝ) = ‖x‖ ^ 2 from rfl, Real.sqrt_sq (norm_nonneg x)]

private lemma ae_ne_zero_stdGaussian {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n)
      ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)), x ≠ 0 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [ae_iff, show {x : EuclideanSpace ℝ (Fin n) | ¬x ≠ 0} = {0} by ext x; simp,
    stdGaussian_eq_withDensity, withDensity_apply _ (measurableSet_singleton 0)]
  simp

/-- Expected total convex influence of `gaussianPolytope w g`:
$\mathbb{E}_{g \sim N(0, I_n)^s}[\mathbf{TInf}[\mathrm{Naz}'(w, s)]] =
\mathbb{E}_{x \sim N(0, I_n)}[\Phi(w / \|x\|)^s (n - \|x\|^2)]$. -/
theorem integral_totalConvexInfluence_gaussianPolytope {n s : ℕ} (hn : 1 ≤ n)
    {w : ℝ} (_hw : 0 < w) :
    ∫ g, totalConvexInfluence n (gaussianPolytope w g) ∂gaussianPolytopeMeasure n s =
      ∫ x, (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (w / ‖x‖)) ^ s *
        ((n : ℝ) - ‖x‖ ^ 2) ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))
  let μ := gaussianPolytopeMeasure n s
  let S : Set ((Fin s → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)) :=
    {p | p.2 ∈ gaussianPolytope w p.1}
  have hS_meas : MeasurableSet S := by
    rw [show S = ⋂ i : Fin s, {p : (Fin s → EuclideanSpace ℝ (Fin n)) ×
        EuclideanSpace ℝ (Fin n) | inner ℝ p.2 (p.1 i) ≤ w} by ext p; simp [S]]
    exact MeasurableSet.iInter fun i ↦
      (isClosed_le (continuous_snd.inner ((continuous_apply i).comp continuous_fst))
        continuous_const).measurableSet
  let F : (Fin s → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) → ℝ :=
    S.indicator fun p ↦ (n : ℝ) - ‖p.2‖ ^ 2
  have hF_meas : AEStronglyMeasurable F (μ.prod γ) :=
    ((continuous_const.sub ((continuous_norm.comp continuous_snd).pow 2)).aestronglyMeasurable
      ).indicator hS_meas
  have hsub_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (n : ℝ) - ‖x‖ ^ 2) γ :=
    (integrable_const (n : ℝ)).sub (integrable_norm_sq_stdGaussian n)
  have hadd_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (n : ℝ) + ‖x‖ ^ 2) γ :=
    (integrable_const (n : ℝ)).add (integrable_norm_sq_stdGaussian n)
  have hF_row (g : Fin s → EuclideanSpace ℝ (Fin n)) :
      (fun x ↦ F (g, x)) = (gaussianPolytope w g).indicator fun x ↦ (n : ℝ) - ‖x‖ ^ 2 := by
    ext x; by_cases hx : x ∈ gaussianPolytope w g
    · have hS : (g, x) ∈ S := hx
      simp only [F, indicator_of_mem hS, indicator_of_mem hx]
    · have hS : (g, x) ∉ S := hx
      simp only [F, indicator_of_notMem hS, indicator_of_notMem hx]
  have hF_int_right : ∀ g, Integrable (fun x ↦ F (g, x)) γ := fun g ↦ by
    rw [hF_row g]; exact hsub_int.indicator (measurableSet_gaussianPolytope w g)
  have hF_int : Integrable F (μ.prod γ) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨Filter.Eventually.of_forall hF_int_right,
      (integrable_const (∫ x, ((n : ℝ) + ‖x‖ ^ 2) ∂γ)).mono'
        hF_meas.norm.integral_prod_right' (Filter.Eventually.of_forall fun g ↦ ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    refine integral_mono (hF_int_right g).norm hadd_int fun x ↦ ?_
    by_cases hx : (g, x) ∈ S
    · simp only [F, indicator_of_mem hx, Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (sq_nonneg ‖x‖)])
    · simp only [F, indicator_of_notMem hx, norm_zero]; positivity
  have hLHS : ∫ g, totalConvexInfluence n (gaussianPolytope w g) ∂μ =
      ∫ g, (∫ x, F (g, x) ∂γ) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun g ↦ by
      change totalConvexInfluence n (gaussianPolytope w g) = ∫ x, F (g, x) ∂γ
      rw [totalConvexInfluence_eq_setIntegral (measurableSet_gaussianPolytope w g),
        ← integral_indicator (measurableSet_gaussianPolytope w g), hF_row g])
  rw [hLHS, integral_integral_swap (f := fun g x ↦ F (g, x)) hF_int]
  have hinner (x : EuclideanSpace ℝ (Fin n)) :
      ∫ g, F (g, x) ∂μ = (γ.real {u | inner ℝ x u ≤ w}) ^ s * ((n : ℝ) - ‖x‖ ^ 2) := by
    let E_x : Set (Fin s → EuclideanSpace ℝ (Fin n)) :=
      Set.univ.pi fun _ ↦ {u | inner ℝ x u ≤ w}
    have hE_meas : MeasurableSet E_x := MeasurableSet.univ_pi fun _ ↦
      (isClosed_le (continuous_const.inner continuous_id) continuous_const).measurableSet
    have hF_eq : (fun g ↦ F (g, x)) =
        fun g ↦ E_x.indicator (1 : (Fin s → EuclideanSpace ℝ (Fin n)) → ℝ) g *
          ((n : ℝ) - ‖x‖ ^ 2) := by
      ext g; have hmem : (g, x) ∈ S ↔ g ∈ E_x := by simp [S, E_x, Set.mem_pi]
      by_cases hg : g ∈ E_x <;> simp [F, show (g, x) ∈ S ↔ g ∈ E_x from hmem, hg]
    rw [hF_eq, integral_mul_const, integral_indicator_one hE_meas]
    dsimp only [μ]; rw [Measure.real, gaussianPolytopeMeasure_def, Measure.pi_pi]
    simp [γ, measureReal_def, ENNReal.toReal_pow]
  simp_rw [hinner]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero_stdGaussian hn] with x hx
  rw [stdGaussian_real_inner_le_eq_cdf hx w]

/-- Concentration of the good norm event for `gaussianPolytopeMeasure n s`: for `1 ≤ n` and
`1 < c'`, $\Pr[\forall i \in [s], \|g_i\| \le c' \sqrt{n}] \ge 1 - 2 s \exp(-(c' - 1)^2 n / 8)$. -/
theorem gaussianPolytope_good_event_ge {n s : ℕ} (hn : 1 ≤ n) {c' : ℝ} (hc' : 1 < c') :
    1 - 2 * (s : ℝ) * Real.exp (-(1 / 8 : ℝ) * (c' - 1) ^ 2 * (n : ℝ)) ≤
      (gaussianPolytopeMeasure n s).real
        {g | ∀ i : Fin s, ‖g i‖ ≤ c' * Real.sqrt (n : ℝ)} := by
  let μ := gaussianPolytopeMeasure n s
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))
  let E : Set (Fin s → EuclideanSpace ℝ (Fin n)) :=
    {g | ∀ i : Fin s, ‖g i‖ ≤ c' * Real.sqrt (n : ℝ)}
  have hE_meas : MeasurableSet E := by
    rw [show E = ⋂ i : Fin s, {g : Fin s → EuclideanSpace ℝ (Fin n) |
        ‖g i‖ ≤ c' * Real.sqrt (n : ℝ)} by ext g; simp [E]]
    exact MeasurableSet.iInter fun i ↦
      (isClosed_le (continuous_norm.comp (continuous_apply i)) continuous_const).measurableSet
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let t : ℝ := (c' - 1) * Real.sqrt (n : ℝ)
  have ht : 0 < t := mul_pos (sub_pos.mpr hc') (Real.sqrt_pos.mpr hn_pos)
  have hsub : Eᶜ ⊆ ⋃ i : Fin s,
      {g : Fin s → EuclideanSpace ℝ (Fin n) | t ≤ |‖g i‖ - Real.sqrt n|} := by
    intro g hg; simp only [E, mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hg
    obtain ⟨i, hi⟩ := hg; refine mem_iUnion.mpr ⟨i, ?_⟩; simp only [mem_ofPred_eq]
    exact (show t ≤ ‖g i‖ - Real.sqrt n by dsimp [t]; linarith).trans (le_abs_self _)
  have hcoord (i : Fin s) :
      μ.real {g : Fin s → EuclideanSpace ℝ (Fin n) | t ≤ |‖g i‖ - Real.sqrt n|} =
        γ.real {x : EuclideanSpace ℝ (Fin n) | t ≤ |‖x‖ - Real.sqrt n|} := by
    have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | t ≤ |‖x‖ - Real.sqrt n|} :=
      (isClosed_le continuous_const
        (continuous_abs.comp (continuous_norm.sub continuous_const))).measurableSet
    simpa [μ, gaussianPolytopeMeasure_def, Measure.real] using congr_arg ENNReal.toReal
      ((measurePreserving_eval (fun _ : Fin s ↦ γ) i).measure_preimage hmeas.nullMeasurableSet)
  have hbad : μ.real Eᶜ ≤ 2 * (s : ℝ) * Real.exp (-(1 / 8 : ℝ) * (c' - 1) ^ 2 * (n : ℝ)) := by
    have ht2 : t ^ 2 = (c' - 1) ^ 2 * (n : ℝ) := by
      dsimp [t]; rw [mul_pow, Real.sq_sqrt hn_pos.le]
    refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
    simp_rw [hcoord]
    refine (Finset.sum_le_sum fun _ _ ↦ stdGaussian_norm_sub_sqrt_ge_le n ht).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul, ht2]; ring_nf
  linarith [probReal_compl_eq_one_sub (μ := μ) hE_meas]

/-! ### 2. Nazarov Spherical Polytope and Exact Identities (`subsec:e-5-4`) -/

/-- Nazarov's random spherical polytope
$\mathrm{Naz}(r, s) = \bigcap_{i=1}^s \{x \in \mathbb{R}^n : \langle x, v_i \rangle \le r\}$. -/
def nazarovPolytope {n s : ℕ} (r : ℝ)
    (v : Fin s → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ⋂ i : Fin s, {x | inner ℝ x (v i : EuclideanSpace ℝ (Fin n)) ≤ r}

/-- Definitional unfolding lemma for `nazarovPolytope`. -/
theorem nazarovPolytope_def {n s : ℕ} (r : ℝ)
    (v : Fin s → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    nazarovPolytope r v =
      ⋂ i : Fin s, {x | inner ℝ x (v i : EuclideanSpace ℝ (Fin n)) ≤ r} := by
  delta nazarovPolytope; rfl

/-- Membership characterization for `nazarovPolytope`. -/
@[simp]
theorem mem_nazarovPolytope_iff {n s : ℕ} (r : ℝ)
    (v : Fin s → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ nazarovPolytope r v ↔
      ∀ i : Fin s, inner ℝ x (v i : EuclideanSpace ℝ (Fin n)) ≤ r := by
  rw [nazarovPolytope_def, mem_iInter]; rfl

/-- Product of $s$ independent uniform spherical measures on $S^{n-1}$ generating
`nazarovPolytope`. -/
def nazarovMeasure (n s : ℕ) :
    Measure (Fin s → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  Measure.pi fun _ : Fin s ↦
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))

/-- Definitional unfolding lemma for `nazarovMeasure`. -/
theorem nazarovMeasure_def (n s : ℕ) :
    nazarovMeasure n s =
      Measure.pi fun _ : Fin s ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  delta nazarovMeasure; rfl

/-- Every `nazarovPolytope r v` is convex. -/
theorem convex_nazarovPolytope {n s : ℕ} (r : ℝ)
    (v : Fin s → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Convex ℝ (nazarovPolytope r v) := by
  rw [nazarovPolytope_def]
  exact convex_gaussianPolytope r (fun i ↦ (v i : EuclideanSpace ℝ (Fin n)))

/-- Every `nazarovPolytope r v` is closed. -/
theorem isClosed_nazarovPolytope {n s : ℕ} (r : ℝ)
    (v : Fin s → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    IsClosed (nazarovPolytope r v) := by
  rw [nazarovPolytope_def]
  exact isClosed_gaussianPolytope r (fun i ↦ (v i : EuclideanSpace ℝ (Fin n)))

/-- Every `nazarovPolytope r v` is measurable. -/
theorem measurableSet_nazarovPolytope {n s : ℕ} (r : ℝ)
    (v : Fin s → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    MeasurableSet (nazarovPolytope r v) :=
  (isClosed_nazarovPolytope r v).measurableSet

/-- For `n ≥ 2`, `nazarovMeasure n s` is a probability measure. -/
theorem isProbabilityMeasure_nazarovMeasure {n : ℕ} (hn : 2 ≤ n) (s : ℕ) :
    IsProbabilityMeasure (nazarovMeasure n s) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  rw [nazarovMeasure_def]; infer_instance

private lemma convex_ae_eq_closure_vol {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K) :
    K =ᵐ[volume] closure K :=
  ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 subset_closure, measure_empty],
    measure_mono_null (t := frontier K)
      (fun x (hx : x ∈ closure K \ K) ↦ ⟨hx.1, fun hxi ↦ hx.2 (interior_subset hxi)⟩)
      (hK.addHaar_frontier volume)⟩

private lemma locallyIntegrableOn_indicator_convex {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K) :
    LocallyIntegrableOn (K.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ))
      (⊤ : Opens (EuclideanSpace ℝ (Fin n))) volume := by
  intro x hx
  obtain ⟨s, hs, hInt⟩ := ((locallyIntegrable_const (μ := volume) (1 : ℝ)).indicator
    (isClosed_closure (s := K)).measurableSet).locallyIntegrableOn _ x hx
  exact ⟨s, hs, hInt.congr_fun_ae (ae_restrict_of_ae
    ((convex_ae_eq_closure_vol hK).mono fun x hx ↦ by
      by_cases h : x ∈ K
      · simp [h, hx.mp h]
      · simp [h, show x ∉ closure K from fun hc ↦ h (hx.mpr hc)]))⟩

private lemma exists_totalVariationOn_ne_top_convex {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K)
    (C : Set (EuclideanSpace ℝ (Fin n))) (hC : IsCompact C)
    (_ : C ⊆ (⊤ : Opens (EuclideanSpace ℝ (Fin n)))) :
    ∃ U : Opens (EuclideanSpace ℝ (Fin n)),
      C ⊆ (U : Set (EuclideanSpace ℝ (Fin n))) ∧
        TauCeti.totalVariationOn volume U (K.indicator 1) ≠ ∞ := by
  obtain ⟨r, _, hCr⟩ := hC.isBounded.subset_ball_lt 0 0
  let U : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
  refine ⟨U, hCr, ?_⟩; rw [← TauCeti.perimeter_def]
  rw [TauCeti.perimeter_congr_of_inter_eq
    (show K ∩ (U : Set (EuclideanSpace ℝ (Fin n))) =
      (K ∩ Metric.ball 0 r) ∩ (U : Set (EuclideanSpace ℝ (Fin n))) by ext x; simp [U])]
  exact ne_of_lt ((TauCeti.perimeter_mono le_top).trans_lt
    ((hK.inter (convex_ball 0 r)).perimeter_lt_top (isBounded_ball.subset inter_subset_right)))

private lemma outerNormal_eq_of_local_halfSpace {n : ℕ} (hn : 2 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))}
    {y u : EuclideanSpace ℝ (Fin n)} (hy : y ∈ TauCeti.reducedBoundary volume ⊤ K)
    (hu : ‖u‖ = 1) {r δ : ℝ} (hδ : 0 < δ) (hyu : inner ℝ y u = r)
    (hloc : K ∩ Metric.ball y δ = {x | inner ℝ x u ≤ r} ∩ Metric.ball y δ) :
    TauCeti.outerNormal volume ⊤ K y = u := by
  let E := EuclideanSpace ℝ (Fin n)
  let ν := TauCeti.outerNormal volume ⊤ K y
  have hν : ‖ν‖ = 1 := TauCeti.norm_outerNormal hy
  have hblow := TauCeti.tendsto_measure_preimage_add_smul_symmDiff_setOf_inner_lt_inter
    (by simpa [E] using hn) hy (isCompact_closedBall (0 : E) 1)
  have hconst : ∀ t ∈ Set.Ioo (0 : ℝ) δ,
      volume (symmDiff ((fun z : E ↦ y + t • z) ⁻¹' K) {z : E | inner ℝ z ν < 0} ∩
        Metric.closedBall (0 : E) 1) =
      volume (symmDiff {z : E | inner ℝ z u ≤ 0} {z : E | inner ℝ z ν < 0} ∩
        Metric.closedBall (0 : E) 1) := by
    intro t ht; congr 1; ext z
    simp only [mem_inter_iff, mem_closedBall, dist_zero_right, mem_symmDiff, mem_preimage,
      mem_ofPred_eq]
    refine and_congr_left fun hz ↦ ?_
    have hz_ball : y + t • z ∈ Metric.ball y δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1.le]
      linarith [mul_le_mul_of_nonneg_left hz ht.1.le, ht.2]
    have hK_iff : y + t • z ∈ K ↔ inner ℝ (y + t • z) u ≤ r := by
      simpa only [mem_inter_iff, mem_ofPred_eq, hz_ball, and_true]
        using Set.ext_iff.mp hloc (y + t • z)
    have hlin : inner ℝ (y + t • z) u ≤ r ↔ inner ℝ z u ≤ 0 := by
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hyu]
      exact ⟨fun h ↦ nonpos_of_mul_nonpos_right (by linarith) ht.1,
        fun h ↦ by linarith [mul_nonpos_of_nonneg_of_nonpos ht.1.le h]⟩
    rw [hK_iff, hlin]
  have hzero : volume (symmDiff {z : E | inner ℝ z u ≤ 0} {z : E | inner ℝ z ν < 0} ∩
      Metric.closedBall (0 : E) 1) = 0 :=
    tendsto_const_nhds_iff.mp (hblow.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) hconst))
  by_contra hne
  by_cases hneg : ν = -u
  · have huniv : symmDiff {z : E | inner ℝ z u ≤ 0} {z : E | inner ℝ z ν < 0} ∩
        Metric.closedBall (0 : E) 1 = Metric.closedBall (0 : E) 1 := by
      ext z; simp only [hneg, inner_neg_right, mem_inter_iff, mem_symmDiff, mem_ofPred_eq,
        Left.neg_neg_iff, not_le, not_lt, and_iff_right_iff_imp]
      intro _; rcases le_or_gt (inner ℝ z u) 0 with h1 | h2
      · exact Or.inl ⟨h1, h1⟩
      · exact Or.inr ⟨h2, h2⟩
    rw [huniv] at hzero
    exact (Metric.measure_closedBall_pos volume (0 : E) zero_lt_one).ne' hzero
  · let w : E := ν - u
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hinner_lt : inner ℝ ν u < 1 := by
      have : ‖w‖ ^ 2 = 2 * (1 - inner ℝ ν u) := by
        dsimp [w]; rw [norm_sub_sq_real, hν, hu]; ring
      linarith [sq_pos_of_pos hw_pos]
    let z₀ : E := (1 / (2 * ‖w‖)) • w
    have hz₀_ball : z₀ ∈ Metric.ball (0 : E) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [show (1 / (2 * ‖w‖)) * ‖w‖ = 1 / 2 by field_simp [hw_pos.ne']]; norm_num
    have hz₀_u : inner ℝ z₀ u < 0 := by
      dsimp [z₀, w]; rw [inner_smul_left, RCLike.conj_to_real, inner_sub_left,
        real_inner_self_eq_norm_sq, hu, one_pow]
      exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
    have hz₀_ν : 0 < inner ℝ z₀ ν := by
      dsimp [z₀, w]; rw [inner_smul_left, RCLike.conj_to_real, inner_sub_left,
        real_inner_self_eq_norm_sq, hν, one_pow, real_inner_comm]
      exact mul_pos (by positivity) (by linarith)
    let U : Set E := Metric.ball (0 : E) 1 ∩ {z : E | inner ℝ z u < 0} ∩ {z : E | 0 < inner ℝ z ν}
    have hU_open : IsOpen U :=
      (Metric.isOpen_ball.inter (isOpen_lt (continuous_id.inner continuous_const) continuous_const)
        ).inter (isOpen_lt continuous_const (continuous_id.inner continuous_const))
    have hU_sub : U ⊆ symmDiff {z : E | inner ℝ z u ≤ 0} {z : E | inner ℝ z ν < 0} ∩
        Metric.closedBall (0 : E) 1 := by
      rintro z ⟨⟨hzb, hzu⟩, hzν⟩
      simp only [mem_inter_iff, mem_symmDiff, mem_ofPred_eq, not_lt]
      exact ⟨Or.inl ⟨(show inner ℝ z u < 0 from hzu).le,
        (show 0 < inner ℝ z ν from hzν).le⟩, Metric.ball_subset_closedBall hzb⟩
    exact (hU_open.measure_pos volume ⟨z₀, ⟨⟨hz₀_ball, hz₀_u⟩, hz₀_ν⟩⟩).ne'
      (measure_mono_null hU_sub hzero)

private lemma volume_unitBall_euclideanSpace (n : ℕ) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
      ENNReal.ofReal (Metric.unitBallVolume n) := by
  rw [← ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  congr 1; simpa [Measure.real] using Metric.volume_real_unitBall_euclideanSpace n

private lemma variationMeasure_ridge_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n)} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (hne : u₁ ≠ u₂) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (K.indicator 1)
      ((↑) ⁻¹' {x : EuclideanSpace ℝ (Fin n) | inner ℝ x u₁ = r₁ ∧ inner ℝ x u₂ = r₂}) = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let σ := TauCeti.variationMeasure volume (⊤ : Opens E) (K.indicator 1)
  let R : Set E := {x | inner ℝ x u₁ = r₁ ∧ inner ℝ x u₂ = r₂}
  by_cases hemp : R = ∅
  · rw [show ((↑) ⁻¹' R : Set (⊤ : Opens E)) = ∅ by rw [hemp, preimage_empty], measure_empty]
  by_cases hneg : u₁ = -u₂
  · exfalso; obtain ⟨x, hx1, hx2⟩ := Set.nonempty_iff_ne_empty.mpr hemp
    rw [hneg, inner_neg_right] at hx1; linarith
  obtain ⟨x₀, hx₀1, hx₀2⟩ := Set.nonempty_iff_ne_empty.mpr hemp
  have hli : LinearIndependent ℝ ![u₁, u₂] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hc' : c 0 • u₁ + c 1 • u₂ = 0 := by simpa [Fin.sum_univ_two] using hc
    have h1 : c 0 + c 1 * inner ℝ u₁ u₂ = 0 := by
      simpa [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hu₁, real_inner_comm]
        using congr_arg (fun z : E ↦ inner ℝ z u₁) hc'
    have h2 : c 0 * inner ℝ u₁ u₂ + c 1 = 0 := by
      simpa [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hu₂]
        using congr_arg (fun z : E ↦ inner ℝ z u₂) hc'
    have hdet : 1 - inner ℝ u₁ u₂ ^ 2 ≠ 0 := fun h0 ↦ by
      rcases mul_eq_zero.mp (by linarith : (inner ℝ u₁ u₂ - 1) * (inner ℝ u₁ u₂ + 1) = 0) with h | h
      · exact hne (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
          rw [norm_sub_sq_real, hu₁, hu₂, sub_eq_zero.mp h]; ring))))
      · exact hneg (add_eq_zero_iff_eq_neg.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
          rw [norm_add_sq_real, hu₁, hu₂, add_eq_zero_iff_eq_neg.mp h]; ring))))
    have hc0 : c 0 * (1 - inner ℝ u₁ u₂ ^ 2) = 0 := by linear_combination h1 - inner ℝ u₁ u₂ * h2
    have hc1 : c 1 * (1 - inner ℝ u₁ u₂ ^ 2) = 0 := by linear_combination h2 - inner ℝ u₁ u₂ * h1
    intro i; fin_cases i
    · exact (mul_eq_zero.mp hc0).resolve_right hdet
    · exact (mul_eq_zero.mp hc1).resolve_right hdet
  let W : Submodule ℝ E := Submodule.span ℝ ({u₁, u₂} : Set E)
  have hW_dim : Module.finrank ℝ W = 2 := by
    rw [show W = Submodule.span ℝ (Set.range (![u₁, u₂])) by
      dsimp [W]; rw [show Set.range (![u₁, u₂]) = ({u₁, u₂} : Set E) by ext z; simp [or_comm]],
      finrank_span_eq_card hli, Fintype.card_fin]
  have hW_orth_dim : Module.finrank ℝ Wᗮ = n - 2 := by
    have := Submodule.finrank_add_finrank_orthogonal W
    have hE : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
    omega
  have hR_sub : ∀ x ∈ R, x - x₀ ∈ Wᗮ := fun x ⟨hx1, hx2⟩ ↦ by
    rw [Submodule.mem_orthogonal]; intro w hw
    rw [Submodule.mem_span_pair] at hw; obtain ⟨a, b, rfl⟩ := hw
    rw [inner_add_left, inner_smul_left, inner_smul_left, inner_sub_right, inner_sub_right,
      RCLike.conj_to_real, RCLike.conj_to_real, real_inner_comm x u₁, real_inner_comm x₀ u₁,
      real_inner_comm x u₂, real_inner_comm x₀ u₂, hx1, hx₀1, hx2, hx₀2]; ring
  have hball_bound (c : E) {ε : ℝ} (hε : 0 < ε) :
      σ ((↑) ⁻¹' Metric.ball c ε) ≤
        ENNReal.ofReal ((n : ℝ) * ε ^ (n - 1) * Metric.unitBallVolume n) := by
    let U : Opens E := ⟨Metric.ball c ε, Metric.isOpen_ball⟩
    change σ ((↑) ⁻¹' (U : Set E)) ≤ _
    rw [TauCeti.variationMeasure_preimage_coe (locallyIntegrableOn_indicator_convex hK)
      (exists_totalVariationOn_ne_top_convex hK) le_top, ← TauCeti.perimeter_def,
      TauCeti.perimeter_congr_of_inter_eq
        (show K ∩ (U : Set E) = (K ∩ Metric.ball c ε) ∩ (U : Set E) by ext x; simp [U])]
    refine ((TauCeti.perimeter_mono le_top).trans
      ((hK.inter (convex_ball c ε)).perimeter_le_of_subset inter_subset_right
        measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne)).trans_eq ?_
    rw [TauCeti.perimeter_ball hε, finrank_euclideanSpace_fin, volume_unitBall_euclideanSpace n,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
      ← ENNReal.ofReal_mul (by positivity)]
  have hshell_zero (M : ℕ) : σ ((↑) ⁻¹' (R ∩ Metric.closedBall (0 : E) (M : ℝ))) = 0 := by
    let R₀ : ℝ := (M : ℝ) + ‖x₀‖ + 1
    have hR₀ : 0 < R₀ := by positivity
    let e : Wᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n - 2)) :=
      ((stdOrthonormalBasis ℝ Wᗮ).reindex (finCongr hW_orth_dim)).repr
    have hN_bound : ∀ N : ℕ, 1 ≤ N →
        σ ((↑) ⁻¹' (R ∩ Metric.closedBall (0 : E) (M : ℝ))) ≤
          ENNReal.ofReal (((n : ℝ) * ((Real.sqrt ((n - 2 : ℕ)) + 1) * R₀) ^ (n - 1) *
            Metric.unitBallVolume n) / (N : ℝ)) := by
      intro N hN; have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      let step : ℝ := 2 * R₀ / (N : ℝ)
      let ε : ℝ := (Real.sqrt ((n - 2 : ℕ)) + 1) * R₀ / (N : ℝ)
      have hε : 0 < ε := by positivity
      let grid : (Fin (n - 2) → Fin N) → EuclideanSpace ℝ (Fin (n - 2)) :=
        fun k ↦ WithLp.toLp 2 fun j ↦ -R₀ + ((k j : ℝ) + 1 / 2) * step
      let center : (Fin (n - 2) → Fin N) → E := fun k ↦ x₀ + (e.symm (grid k) : E)
      have hcover : R ∩ Metric.closedBall (0 : E) (M : ℝ) ⊆
          ⋃ k : Fin (n - 2) → Fin N, Metric.ball (center k) ε := by
        intro x ⟨hxR, hxM⟩; rw [Metric.mem_closedBall, dist_zero_right] at hxM
        let z : Wᗮ := ⟨x - x₀, hR_sub x hxR⟩
        have hz_norm : ‖e z‖ ≤ R₀ := by
          rw [e.norm_map]; change ‖x - x₀‖ ≤ R₀; linarith [norm_sub_le x x₀]
        let k : Fin (n - 2) → Fin N := fun j ↦
          ⟨min (Nat.floor ((e z j + R₀) / step)) (N - 1),
            Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN zero_lt_one)⟩
        refine mem_iUnion.mpr ⟨k, ?_⟩
        rw [Metric.mem_ball, dist_eq_norm, show x - center k = ((z - e.symm (grid k) : Wᗮ) : E) by
          dsimp [center, z]; abel]
        change ‖z - e.symm (grid k)‖ < ε; rw [← e.norm_map, map_sub, e.apply_symm_apply]
        have hcoord_le : ∀ j : Fin (n - 2), |(e z - grid k) j| ≤ R₀ / (N : ℝ) := by
          intro j; have hj_abs := abs_le.mp ((PiLp.norm_apply_le (e z) j).trans hz_norm)
          have hstep : 0 < step := by positivity
          let q : ℝ := ((e z) j + R₀) / step
          have hq0 : 0 ≤ q := div_nonneg (by linarith [hj_abs.1]) hstep.le
          have hqN : q ≤ (N : ℝ) := by
            dsimp [q, step]; rw [div_le_iff₀ hstep]
            have : (N : ℝ) * (2 * R₀ / (N : ℝ)) = 2 * R₀ := by field_simp [hN_pos.ne']
            linarith [hj_abs.2]
          let m : ℕ := min (Nat.floor q) (N - 1)
          have hm_le : (m : ℝ) ≤ q := (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hq0)
          have hq_le : q ≤ (m : ℝ) + 1 := by
            rcases le_or_gt (Nat.floor q) (N - 1) with hle | hgt
            · rw [show m = Nat.floor q from min_eq_left hle]; exact (Nat.lt_floor_add_one q).le
            · have hm_eq : m = N - 1 := min_eq_right hgt.le
              have : (m : ℝ) + 1 = (N : ℝ) := by rw [hm_eq, Nat.cast_sub hN, Nat.cast_one]; ring
              linarith
          have hmul1 : (m : ℝ) * step ≤ (e z) j + R₀ := (le_div_iff₀ hstep).mp hm_le
          have hmul2 : (e z) j + R₀ ≤ ((m : ℝ) + 1) * step := (div_le_iff₀ hstep).mp hq_le
          change |(e z) j - (-R₀ + ((m : ℝ) + 1 / 2) * step)| ≤ R₀ / (N : ℝ)
          rw [abs_le]; have hhalf : step / 2 = R₀ / (N : ℝ) := by dsimp [step]; ring
          constructor <;> linarith
        have hnorm_le : ‖e z - grid k‖ ≤ Real.sqrt ((n - 2 : ℕ)) * (R₀ / (N : ℝ)) := by
          rw [EuclideanSpace.norm_eq]
          have hsum_le : ∑ j : Fin (n - 2), ‖(e z - grid k) j‖ ^ 2 ≤
              ((n - 2 : ℕ) : ℝ) * (R₀ / (N : ℝ)) ^ 2 := by
            refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
              (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
            rw [Real.norm_eq_abs, sq_abs]
            exact sq_le_sq.mpr (by
              rw [abs_of_nonneg (div_nonneg hR₀.le hN_pos.le)]; exact hcoord_le j)
          exact (Real.sqrt_le_sqrt hsum_le).trans_eq (by
            rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (div_nonneg hR₀.le hN_pos.le)])
        have hlt : Real.sqrt ((n - 2 : ℕ)) * (R₀ / (N : ℝ)) < ε := by
          dsimp [ε]; rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hN_pos]; nlinarith
        linarith
      calc σ ((↑) ⁻¹' (R ∩ Metric.closedBall (0 : E) (M : ℝ)))
          ≤ σ (⋃ k : Fin (n - 2) → Fin N, (↑) ⁻¹' Metric.ball (center k) ε) :=
            measure_mono fun y hy ↦ by
              obtain ⟨k, hk⟩ := mem_iUnion.mp (hcover hy); exact mem_iUnion.mpr ⟨k, hk⟩
        _ ≤ ∑ k : Fin (n - 2) → Fin N, σ ((↑) ⁻¹' Metric.ball (center k) ε) :=
            measure_iUnion_fintype_le (μ := σ) _
        _ ≤ ∑ _ : Fin (n - 2) → Fin N,
              ENNReal.ofReal ((n : ℝ) * ε ^ (n - 1) * Metric.unitBallVolume n) :=
            Finset.sum_le_sum fun k _ ↦ hball_bound (center k) hε
        _ = ENNReal.ofReal (((N : ℝ) ^ (n - 2)) *
              ((n : ℝ) * ε ^ (n - 1) * Metric.unitBallVolume n)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, Nat.cast_pow,
              ← ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg N) _)]
        _ = ENNReal.ofReal (((n : ℝ) * ((Real.sqrt ((n - 2 : ℕ)) + 1) * R₀) ^ (n - 1) *
              Metric.unitBallVolume n) / (N : ℝ)) := by
            congr 1; have hNpow : (N : ℝ) ^ (n - 1) = (N : ℝ) ^ (n - 2) * (N : ℝ) := by
              rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
            dsimp [ε]; rw [div_pow, hNpow]; field_simp [hN_pos.ne']
    have hlim : Tendsto (fun N : ℕ ↦
        ENNReal.ofReal (((n : ℝ) * ((Real.sqrt ((n - 2 : ℕ)) + 1) * R₀) ^ (n - 1) *
          Metric.unitBallVolume n) / (N : ℝ))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    exact nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      ((eventually_ge_atTop 1).mono fun N hN ↦ hN_bound N hN))
  have hunion : ((↑) ⁻¹' R : Set (⊤ : Opens E)) =
      ⋃ M : ℕ, ((↑) ⁻¹' (R ∩ Metric.closedBall (0 : E) (M : ℝ))) := by
    ext y; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_closedBall, dist_zero_right]
    exact ⟨fun hy ↦ ⟨⌊‖(y : E)‖⌋₊ + 1, hy, by
      rw [Nat.cast_add, Nat.cast_one]; exact (Nat.lt_floor_add_one _).le⟩, fun ⟨_, hy, _⟩ ↦ hy⟩
  rw [hunion]; exact measure_iUnion_null hshell_zero

private lemma ae_outerNormal_polytope_mem {n s : ℕ} (hn : 2 ≤ n)
    (u : Fin s → EuclideanSpace ℝ (Fin n)) (hu : ∀ i : Fin s, ‖u i‖ = 1)
    (r : Fin s → ℝ) (hr : ∀ i : Fin s, 0 < r i) :
    ∀ᵐ y : (⊤ : Opens (EuclideanSpace ℝ (Fin n)))
      ∂TauCeti.variationMeasure volume ⊤
        ((⋂ i : Fin s, {x : EuclideanSpace ℝ (Fin n) | inner ℝ x (u i) ≤ r i}).indicator 1),
      ∃ i : Fin s,
        inner ℝ (y : EuclideanSpace ℝ (Fin n)) (u i) = r i ∧
          TauCeti.outerNormal volume ⊤
            (⋂ i : Fin s, {x : EuclideanSpace ℝ (Fin n) | inner ℝ x (u i) ≤ r i})
            (y : EuclideanSpace ℝ (Fin n)) = u i := by
  let E := EuclideanSpace ℝ (Fin n)
  let K : Set E := ⋂ i : Fin s, {x : E | inner ℝ x (u i) ≤ r i}
  let σ := TauCeti.variationMeasure volume (⊤ : Opens E) (K.indicator 1)
  have hK_conv : Convex ℝ K := by
    refine convex_iInter fun i x hx y hy a b ha hb hab ↦ ?_
    simp only [mem_ofPred_eq, inner_add_left, inner_smul_left, RCLike.conj_to_real] at hx hy ⊢
    calc a * inner ℝ x (u i) + b * inner ℝ y (u i) ≤ a * r i + b * r i := by gcongr
      _ = r i := by linear_combination r i * hab
  have hK_closed : IsClosed K :=
    isClosed_iInter fun i ↦ isClosed_le (continuous_id.inner continuous_const) continuous_const
  let ridges : Set (⊤ : Opens E) :=
    ⋃ (i : Fin s) (j : Fin s) (_ : u i ≠ u j),
      ((↑) ⁻¹' {x : E | inner ℝ x (u i) = r i ∧ inner ℝ x (u j) = r j})
  have hridges_null : σ ridges = 0 :=
    measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ measure_iUnion_null fun hij ↦
      variationMeasure_ridge_eq_zero hn hK_conv (hu i) (hu j) hij (hr i) (hr j)
  filter_upwards [TauCeti.ae_mem_reducedBoundary,
    compl_mem_ae_iff.mpr (by simpa using hridges_null)] with y hy_rb hy_nr
  have hy_fr : (y : E) ∈ frontier K := TauCeti.reducedBoundary_subset_frontier hy_rb
  have hy_K : (y : E) ∈ K := by
    rw [← hK_closed.closure_eq]; exact frontier_subset_closure hy_fr
  have hex_active : ∃ i : Fin s, inner ℝ (y : E) (u i) = r i := by
    by_contra hno; push Not at hno
    let O : Set E := ⋂ i : Fin s, {x : E | inner ℝ x (u i) < r i}
    have hO_open : IsOpen O := isOpen_iInter_of_finite fun i ↦
      isOpen_lt (continuous_id.inner continuous_const) continuous_const
    exact hy_fr.2 (interior_maximal
      (fun x hx ↦ mem_iInter.mpr fun i ↦
        le_of_lt (show inner ℝ x (u i) < r i from mem_iInter.mp hx i))
      hO_open (mem_iInter.mpr fun i ↦
        lt_of_le_of_ne ((mem_iInter.mp hy_K i : inner ℝ (y : E) (u i) ≤ r i)) (hno i)))
  obtain ⟨i₀, hi₀⟩ := hex_active
  let J : Finset (Fin s) := Finset.univ.filter fun j ↦ inner ℝ (y : E) (u j) < r j
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧
      ∀ j ∈ J, ∀ x ∈ Metric.ball (y : E) δ, inner ℝ x (u j) ≤ r j := by
    by_cases hJ : J.Nonempty
    · have hex_j : ∀ j ∈ J, ∃ δ : ℝ, 0 < δ ∧
          ∀ x ∈ Metric.ball (y : E) δ, inner ℝ x (u j) ≤ r j := fun j hj ↦ by
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
          (isOpen_lt (continuous_id.inner continuous_const) continuous_const) (y : E)
          (show (y : E) ∈ {x : E | inner ℝ x (u j) < r j} from (Finset.mem_filter.mp hj).2)
        exact ⟨δ, hδ, fun x hx ↦ (hball hx).le⟩
      choose δ_fn hδ_pos hδ_le using hex_j
      let δ₀ : ℝ := J.inf' hJ (fun j ↦ if hj : j ∈ J then δ_fn j hj else 1)
      refine ⟨δ₀, (Finset.lt_inf'_iff _).mpr fun j hj ↦ by simp [hj, hδ_pos j hj], fun j hj x hx ↦
        hδ_le j hj x (Metric.ball_subset_ball (by
          simpa only [hj, ↓reduceDIte] using Finset.inf'_le
            (f := fun k ↦ if hk : k ∈ J then δ_fn k hk else 1) hj) hx)⟩
    · exact ⟨1, zero_lt_one, fun j hj ↦ (hJ ⟨j, hj⟩).elim⟩
  obtain ⟨δ, hδ, hball_le⟩ := hex_δ
  have hloc : K ∩ Metric.ball (y : E) δ =
      {x : E | inner ℝ x (u i₀) ≤ r i₀} ∩ Metric.ball (y : E) δ := by
    ext x; simp only [mem_inter_iff]
    refine ⟨fun ⟨hxK, hxb⟩ ↦ ⟨mem_iInter.mp hxK i₀, hxb⟩, ?_⟩
    rintro ⟨hxi, hxb⟩; refine ⟨mem_iInter.mpr fun j ↦ ?_, hxb⟩
    by_cases hj : j ∈ J
    · exact hball_le j hj x hxb
    · have hyj : inner ℝ (y : E) (u j) = r j :=
        le_antisymm (mem_iInter.mp hy_K j)
          (not_lt.mp fun hlt ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩))
      have huj : u j = u i₀ := by
        by_contra hne
        exact hy_nr (mem_iUnion.mpr ⟨i₀, mem_iUnion.mpr
          ⟨j, mem_iUnion.mpr ⟨fun h ↦ hne h.symm, ⟨hi₀, hyj⟩⟩⟩⟩)
      have hrj : r j = r i₀ := by rw [← hyj, huj, hi₀]
      exact show inner ℝ x (u j) ≤ r j from by rw [huj, hrj]; exact hxi
  exact ⟨i₀, hi₀, outerNormal_eq_of_local_halfSpace hn hy_rb (hu i₀) hδ hi₀ hloc⟩

/-- Pointwise surface-area/influence identity: for `n ≥ 2` and `r > 0`, every
`nazarovPolytope r v` satisfies
$\mathbf{TInf}[\mathrm{Naz}(r, v)] = r \cdot \mathrm{GSA}(\mathrm{Naz}(r, v))$. -/
theorem totalConvexInfluence_nazarovPolytope_eq {n s : ℕ} (hn : 2 ≤ n)
    {r : ℝ} (hr : 0 < r) (v : Fin s → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    totalConvexInfluence n (nazarovPolytope r v) =
      r * gaussianSurfaceArea n (nazarovPolytope r v) := by
  let E := EuclideanSpace ℝ (Fin n)
  rw [totalConvexInfluence_eq_surfaceIntegral (convex_nazarovPolytope r v),
    gaussianSurfaceArea_apply, ← integral_const_mul]
  refine integral_congr_ae ?_
  have hae := ae_outerNormal_polytope_mem hn (fun i ↦ (v i : E)) (fun _ ↦ by simp)
    (fun _ ↦ r) (fun _ ↦ hr)
  rw [← nazarovPolytope_def r v] at hae
  filter_upwards [hae] with y ⟨i, hyi, hν⟩
  rw [hν, hyi, mul_comm r]

/-- Surface-area upper bound for `gaussianPolytope w g` when every normal has norm at least `α`:
$\mathbf{TInf}[\mathrm{Naz}'(w, g)] \le (w / \alpha) \cdot \mathrm{GSA}(\mathrm{Naz}'(w, g))$. -/
theorem totalConvexInfluence_gaussianPolytope_le {n s : ℕ} (hn : 2 ≤ n)
    {w α : ℝ} (hw : 0 < w) (hα : 0 < α) {g : Fin s → EuclideanSpace ℝ (Fin n)}
    (hg : ∀ i : Fin s, α ≤ ‖g i‖) :
    totalConvexInfluence n (gaussianPolytope w g) ≤
      (w / α) * gaussianSurfaceArea n (gaussianPolytope w g) := by
  let E := EuclideanSpace ℝ (Fin n)
  let K := gaussianPolytope w g
  let σ := TauCeti.variationMeasure volume (⊤ : Opens E) (K.indicator 1)
  have hg_pos : ∀ i : Fin s, 0 < ‖g i‖ := fun i ↦ hα.trans_le (hg i)
  let u : Fin s → E := fun i ↦ ‖g i‖⁻¹ • g i
  let r : Fin s → ℝ := fun i ↦ w / ‖g i‖
  have hu : ∀ i, ‖u i‖ = 1 := fun i ↦ by
    dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (hg_pos i).ne']
  have hr : ∀ i, 0 < r i := fun i ↦ div_pos hw (hg_pos i)
  have hK_eq : K = ⋂ i : Fin s, {x : E | inner ℝ x (u i) ≤ r i} := by
    ext x; simp only [K, mem_gaussianPolytope_iff, mem_iInter]
    refine forall_congr' fun i ↦ ?_
    change inner ℝ x (g i) ≤ w ↔ inner ℝ x (‖g i‖⁻¹ • g i) ≤ w / ‖g i‖
    rw [real_inner_smul_right, div_eq_inv_mul]
    exact (mul_le_mul_iff_right₀ (inv_pos.mpr (hg_pos i))).symm
  have hae := ae_outerNormal_polytope_mem hn u hu r hr
  rw [← hK_eq] at hae
  have hr_le : ∀ i, r i ≤ w / α := fun i ↦ div_le_div_of_nonneg_left hw.le hα (hg i)
  have hnorm_meas :
      AEMeasurable (fun y : (⊤ : Opens E) ↦ TauCeti.outerNormal volume ⊤ K (y : E)) σ :=
    (Measurable.neg (TauCeti.measurable_polarDensity (μ := volume) (Ω := ⊤)
      (u := K.indicator 1))).aemeasurable.congr (TauCeti.ae_outerNormal_eq.mono fun _ h ↦ h.symm)
  have hL_meas : AEStronglyMeasurable
      (fun y : (⊤ : Opens E) ↦
        inner ℝ (y : E) (TauCeti.outerNormal volume ⊤ K (y : E)) * stdGaussianDensity n (y : E))
      σ :=
    ((continuous_inner.measurable.comp_aemeasurable
      (continuous_subtype_val.measurable.aemeasurable.prodMk hnorm_meas)).mul
      ((measurable_stdGaussianDensity n).comp
        continuous_subtype_val.measurable).aemeasurable).aestronglyMeasurable
  have h0_int : Integrable (fun y : (⊤ : Opens E) ↦ stdGaussianDensity n (y : E)) σ := by
    simpa [pow_zero, one_mul] using
      integrable_norm_pow_mul_stdGaussianDensity_variationMeasure (convex_gaussianPolytope w g) 0
  have hR_int := h0_int.const_mul (w / α)
  have hL_le : ∀ᵐ y : (⊤ : Opens E) ∂σ,
      inner ℝ (y : E) (TauCeti.outerNormal volume ⊤ K (y : E)) * stdGaussianDensity n (y : E) ≤
        (w / α) * stdGaussianDensity n (y : E) := by
    filter_upwards [hae] with y ⟨i, hyu, hν⟩
    rw [hν, hyu]; exact mul_le_mul_of_nonneg_right (hr_le i) (stdGaussianDensity_nonneg n _)
  have hL_int : Integrable
      (fun y : (⊤ : Opens E) ↦
        inner ℝ (y : E) (TauCeti.outerNormal volume ⊤ K (y : E)) * stdGaussianDensity n (y : E))
      σ := by
    refine hR_int.mono' hL_meas ?_
    filter_upwards [hae] with y ⟨i, hyu, hν⟩
    rw [hν, hyu, Real.norm_of_nonneg (mul_nonneg (hr i).le (stdGaussianDensity_nonneg n _))]
    exact mul_le_mul_of_nonneg_right (hr_le i) (stdGaussianDensity_nonneg n _)
  rw [totalConvexInfluence_eq_surfaceIntegral (convex_gaussianPolytope w g),
    gaussianSurfaceArea_apply, ← integral_const_mul]
  exact integral_mono_ae hL_int hR_int hL_le

/-- Expectation surface-area/influence identity: for `n ≥ 2` and `r > 0`,
$\mathbb{E}_{K \sim \mathrm{Naz}(r, s)}[\mathbf{TInf}[K]] =
r \cdot \mathbb{E}_{K \sim \mathrm{Naz}(r, s)}[\mathrm{GSA}(K)]$. -/
theorem integral_totalConvexInfluence_nazarovPolytope_eq {n s : ℕ} (hn : 2 ≤ n)
    {r : ℝ} (hr : 0 < r) :
    ∫ v, totalConvexInfluence n (nazarovPolytope r v) ∂nazarovMeasure n s =
      r * ∫ v, gaussianSurfaceArea n (nazarovPolytope r v) ∂nazarovMeasure n s := by
  simp_rw [totalConvexInfluence_nazarovPolytope_eq hn hr]; rw [MeasureTheory.integral_const_mul]

private lemma integrable_exp_neg_div_sixteen_vol (n : ℕ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-‖y‖ ^ 2 / 16)) volume := by
  let c : ℝ := 1 / (2 * Real.sqrt 2)
  have hc : 0 < c := by positivity
  rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-‖y‖ ^ 2 / 16)) =
      fun y : EuclideanSpace ℝ (Fin n) ↦
        (2 * Real.pi) ^ ((n : ℝ) / 2) * stdGaussianDensity n (c • y) by
    ext y; rw [stdGaussianDensity_apply, norm_smul, Real.norm_of_nonneg hc.le]
    have hsq : (c * ‖y‖) ^ 2 / 2 = ‖y‖ ^ 2 / 16 := by
      dsimp [c]; rw [mul_pow, one_div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    rw [neg_div, ← hsq, ← mul_assoc, ← Real.rpow_add (by positivity),
      show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]; ring_nf]
  exact ((integrable_stdGaussianDensity n).comp_smul hc.ne').const_mul _

private lemma integrable_poly_mul_exp_neg_div_eight_vol (n : ℕ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Integrable
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (A + B * ‖y‖ ^ 2) * Real.exp (-‖y‖ ^ 2 / 8))
      volume := by
  refine ((integrable_exp_neg_div_sixteen_vol n).const_mul (A + 16 * B)).mono'
    (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦
      (A + B * ‖y‖ ^ 2) * Real.exp (-‖y‖ ^ 2 / 8)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hexp2 : (‖y‖ ^ 2 / 16) * Real.exp (-(‖y‖ ^ 2 / 16)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (‖y‖ ^ 2 / 16)]
  have hexp_split : Real.exp (-‖y‖ ^ 2 / 8) =
      Real.exp (-(‖y‖ ^ 2 / 16)) * Real.exp (-(‖y‖ ^ 2 / 16)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_le : Real.exp (-‖y‖ ^ 2 / 8) ≤ Real.exp (-(‖y‖ ^ 2 / 16)) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖y‖])
  calc (A + B * ‖y‖ ^ 2) * Real.exp (-‖y‖ ^ 2 / 8)
      = A * Real.exp (-‖y‖ ^ 2 / 8) +
          16 * B * ((‖y‖ ^ 2 / 16) * Real.exp (-(‖y‖ ^ 2 / 16))) *
            Real.exp (-(‖y‖ ^ 2 / 16)) := by rw [hexp_split]; ring
    _ ≤ A * Real.exp (-(‖y‖ ^ 2 / 16)) + 16 * B * 1 * Real.exp (-(‖y‖ ^ 2 / 16)) := by gcongr
    _ = (A + 16 * B) * Real.exp (-‖y‖ ^ 2 / 16) := by rw [neg_div]; ring

private lemma gaussianVol_smul_eq_setIntegral_vol {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : MeasurableSet K) {c : ℝ} (hc : 0 < c) :
    gaussianVol n (c • K) = ∫ y in K, c ^ n * stdGaussianDensity n (c • y) := by
  rw [gaussianVol_eq_integral, ← integral_indicator (hK.const_smul₀ c)]
  let g : EuclideanSpace ℝ (Fin n) → ℝ := K.indicator fun y ↦ stdGaussianDensity n (c • y)
  have hind : (c • K).indicator (stdGaussianDensity n) = fun x ↦ g (c⁻¹ • x) := by
    ext x; by_cases hx : x ∈ c • K
    · obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx; simp [g, hx, hy, inv_smul_smul₀ hc.ne']
    · have hy' : c⁻¹ • x ∉ K :=
        fun hmem ↦ hx (Set.mem_smul_set.mpr ⟨c⁻¹ • x, hmem, smul_inv_smul₀ hc.ne' x⟩)
      simp [g, hx, hy']
  rw [hind, volume.integral_comp_inv_smul_of_nonneg g hc.le, finrank_euclideanSpace_fin,
    smul_eq_mul, ← integral_const_mul, show (fun y ↦ c ^ n * g y) =
      K.indicator (fun y ↦ c ^ n * stdGaussianDensity n (c • y)) by
    ext y; by_cases hy : y ∈ K <;> simp [g, hy], integral_indicator hK]

private lemma hasDerivAt_gaussianVol_one_add_smul {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : MeasurableSet K) :
    ∃ d : ℝ → ℝ,
      (∀ t ∈ Metric.ball (0 : ℝ) (1 / 2),
        HasDerivAt (fun s : ℝ ↦ gaussianVol n ((1 + s) • K)) (d t) t ∧
          ‖d t‖ ≤
            ∫ y : EuclideanSpace ℝ (Fin n),
              ((2 * Real.pi) ^ (-(n : ℝ) / 2) * ((n : ℝ) * (3 / 2 : ℝ) ^ (n - 1)) +
                (2 * Real.pi) ^ (-(n : ℝ) / 2) * ((3 / 2 : ℝ) ^ (n + 1)) * ‖y‖ ^ 2) *
                Real.exp (-‖y‖ ^ 2 / 8) ∂volume) ∧
      d 0 = ∫ y in K, ((n : ℝ) - ‖y‖ ^ 2) * stdGaussianDensity n y := by
  let μ := volume.restrict K
  let F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun t y ↦ (1 + t) ^ n * stdGaussianDensity n ((1 + t) • y)
  let F' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun t y ↦ ((n : ℝ) * (1 + t) ^ (n - 1) - (1 + t) ^ (n + 1) * ‖y‖ ^ 2) *
      stdGaussianDensity n ((1 + t) • y)
  let C : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2)
  let bound : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ (C * ((n : ℝ) * (3 / 2 : ℝ) ^ (n - 1)) +
      C * ((3 / 2 : ℝ) ^ (n + 1)) * ‖y‖ ^ 2) * Real.exp (-‖y‖ ^ 2 / 8)
  have hdiff : ∀ (y : EuclideanSpace ℝ (Fin n)) (t : ℝ), HasDerivAt (fun s ↦ F s y) (F' t y) t := by
    intro y t
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have h3 : HasDerivAt (fun s : ℝ ↦ -(1 + s) ^ 2 * ‖y‖ ^ 2 / 2) (-(1 + t) * ‖y‖ ^ 2) t := by
      convert ((by simpa using h1.fun_pow 2 :
        HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 2) (2 * (1 + t) ^ 1) t).neg.mul_const
        (‖y‖ ^ 2)).div_const 2 using 1; ring
    have h4 : HasDerivAt (fun s : ℝ ↦ stdGaussianDensity n ((1 + s) • y))
        (-(1 + t) * ‖y‖ ^ 2 * stdGaussianDensity n ((1 + t) • y)) t := by
      rw [show (fun s : ℝ ↦ stdGaussianDensity n ((1 + s) • y)) =
          fun s : ℝ ↦ C * Real.exp (-(1 + s) ^ 2 * ‖y‖ ^ 2 / 2) by
        ext s; rw [stdGaussianDensity_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        dsimp [C]; ring_nf]
      convert (h3.exp.const_mul C) using 1
      rw [stdGaussianDensity_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      dsimp [C]; ring_nf
    convert (by simpa using h1.fun_pow n :
      HasDerivAt (fun s : ℝ ↦ (1 + s) ^ n) ((n : ℝ) * (1 + t) ^ (n - 1)) t).mul h4 using 1
    dsimp [F']; rcases Nat.eq_zero_or_pos n with rfl | _
    · simp; ring
    · rw [← (show (1 + t) ^ n * (1 + t) = (1 + t) ^ (n + 1) by ring)]; ring
  have hbound_pt : ∀ (y : EuclideanSpace ℝ (Fin n)) {t : ℝ},
      t ∈ Metric.ball (0 : ℝ) (1 / 2) → ‖F' t y‖ ≤ bound y := by
    intro y t ht; rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at ht
    have ht1 : (1 / 2 : ℝ) < 1 + t := by linarith
    have ht2 : 1 + t < (3 / 2 : ℝ) := by linarith
    rw [Real.norm_eq_abs]; dsimp [F', bound]
    rw [stdGaussianDensity_apply, norm_smul, Real.norm_of_nonneg (by positivity), abs_mul,
      abs_of_pos (mul_pos (by positivity) (Real.exp_pos _))]
    have hsq1 : (1 / 4 : ℝ) * ‖y‖ ^ 2 ≤ ((1 + t) * ‖y‖) ^ 2 := by
      have : (1 / 4 : ℝ) ≤ (1 + t) ^ 2 := by nlinarith
      rw [mul_pow]; nlinarith [sq_nonneg ‖y‖]
    have hexp : Real.exp (-((1 + t) * ‖y‖) ^ 2 / 2) ≤ Real.exp (-‖y‖ ^ 2 / 8) :=
      Real.exp_le_exp.mpr (by linarith)
    have habs : |(n : ℝ) * (1 + t) ^ (n - 1) - (1 + t) ^ (n + 1) * ‖y‖ ^ 2| ≤
        (n : ℝ) * (3 / 2 : ℝ) ^ (n - 1) + (3 / 2 : ℝ) ^ (n + 1) * ‖y‖ ^ 2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; gcongr
    calc |(n : ℝ) * (1 + t) ^ (n - 1) - (1 + t) ^ (n + 1) * ‖y‖ ^ 2| *
          (C * Real.exp (-((1 + t) * ‖y‖) ^ 2 / 2))
        ≤ ((n : ℝ) * (3 / 2 : ℝ) ^ (n - 1) + (3 / 2 : ℝ) ^ (n + 1) * ‖y‖ ^ 2) *
            (C * Real.exp (-‖y‖ ^ 2 / 8)) := by gcongr
      _ = (C * ((n : ℝ) * (3 / 2 : ℝ) ^ (n - 1)) +
            C * ((3 / 2 : ℝ) ^ (n + 1)) * ‖y‖ ^ 2) * Real.exp (-‖y‖ ^ 2 / 8) := by ring
  have hbound_int : Integrable bound volume :=
    integrable_poly_mul_exp_neg_div_eight_vol n
      (C * ((n : ℝ) * (3 / 2 : ℝ) ^ (n - 1))) (C * ((3 / 2 : ℝ) ^ (n + 1)))
      (by positivity) (by positivity)
  have hF_meas : ∀ s : ℝ, AEStronglyMeasurable (F s) μ := fun s ↦
    (by dsimp [F]; rw [stdGaussianDensity_def]; fun_prop : Continuous (F s)).aestronglyMeasurable
  refine ⟨fun t ↦ ∫ y in K, F' t y ∂volume, fun t ht ↦ ?_, ?_⟩
  · have ht_nhds : Metric.ball (0 : ℝ) (1 / 2) ∈ 𝓝 t := Metric.isOpen_ball.mem_nhds ht
    have ht_abs := ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at ht_abs
    have hFt_int : Integrable (F t) μ :=
      (((integrable_stdGaussianDensity n).comp_smul (by linarith : 1 + t ≠ 0)).const_mul
        ((1 + t) ^ n)).restrict
    have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Metric.ball (0 : ℝ) (1 / 2)) (x₀ := t) (μ := μ) (F := F) (F' := F') (bound := bound)
      ht_nhds (Filter.Eventually.of_forall hF_meas) hFt_int
      (by dsimp [F']; rw [stdGaussianDensity_def]
          fun_prop : Continuous (F' t)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y s hs ↦ hbound_pt y hs)
      hbound_int.restrict (Filter.Eventually.of_forall fun y s _ ↦ hdiff y s)
    have hev : (fun s : ℝ ↦ gaussianVol n ((1 + s) • K)) =ᶠ[𝓝 t] fun s : ℝ ↦ ∫ y, F s y ∂μ :=
      Filter.eventually_of_mem ht_nhds fun s hs ↦ by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hs
        exact gaussianVol_smul_eq_setIntegral_vol hK (by linarith)
    refine ⟨hmain.2.congr_of_eventuallyEq hev, ?_⟩
    calc ‖∫ y in K, F' t y ∂volume‖
        ≤ ∫ y in K, ‖F' t y‖ ∂volume := norm_integral_le_integral_norm _
      _ ≤ ∫ y in K, bound y ∂volume :=
          setIntegral_mono_on hmain.1.norm hbound_int.integrableOn hK fun y _ ↦ hbound_pt y ht
      _ ≤ ∫ y, bound y ∂volume :=
          setIntegral_le_integral hbound_int (Filter.Eventually.of_forall fun _ ↦ by positivity)
  · simp_rw [show F' 0 = fun y ↦ ((n : ℝ) - ‖y‖ ^ 2) * stdGaussianDensity n y by
      ext y; dsimp [F']; rcases Nat.eq_zero_or_pos n with rfl | _ <;> simp]

private lemma integrable_inv_norm_stdGaussian {n : ℕ} (hn : 2 ≤ n) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖⁻¹)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let γ := ProbabilityTheory.stdGaussian E
  refine ⟨measurable_norm.inv.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun _ ↦ inv_nonneg.mpr (norm_nonneg _)),
    stdGaussian_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul (g := fun x : E ↦ ENNReal.ofReal ‖x‖⁻¹) volume
      (measurable_stdGaussianDensity n).ennreal_ofReal (by fun_prop)]
  let B : Set E := Metric.ball (0 : E) 1
  have hcompl :
      (∫⁻ x in Bᶜ, ENNReal.ofReal (stdGaussianDensity n x) * ENNReal.ofReal ‖x‖⁻¹) ≤ 1 := by
    have huniv : (∫⁻ x : E, ENNReal.ofReal (stdGaussianDensity n x)) = 1 := by
      have h1 : γ Set.univ = 1 := measure_univ; dsimp [γ] at h1
      rwa [stdGaussian_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ] at h1
    refine ((setLIntegral_mono' measurableSet_ball.compl fun x hx ↦ ?_).trans
      (setLIntegral_le_lintegral _ _)).trans_eq huniv
    simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
    exact (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ hx))
      zero_le).trans_eq (mul_one _)
  let C : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2); have hC_pos : 0 < C := by positivity
  let S : ℕ → Set E := fun k ↦ {x : E | (1 / 2 : ℝ) ^ (k + 1) ≤ ‖x‖ ∧ ‖x‖ < (1 / 2 : ℝ) ^ k}
  have hB_cover : B ⊆ ({(0 : E)} : Set E) ∪ ⋃ k : ℕ, S k := by
    intro x hx; rw [Metric.mem_ball, dist_zero_right] at hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · right
      have hlim : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨k₀, hk₀⟩ := (hlim.eventually (gt_mem_nhds (norm_pos_iff.mpr hx0))).exists
      let P : ℕ → Prop := fun m ↦ (1 / 2 : ℝ) ^ m ≤ ‖x‖
      have hdec : DecidablePred P := Classical.decPred P
      have hex : ∃ m : ℕ, P m := ⟨k₀, hk₀.le⟩; let m := Nat.find hex
      have hm_spec : (1 / 2 : ℝ) ^ m ≤ ‖x‖ := Nat.find_spec hex
      have hm_ne : m ≠ 0 := fun hm0 ↦ by rw [hm0, pow_zero] at hm_spec; linarith
      refine mem_iUnion.mpr ⟨m - 1, ⟨by rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hm_ne)], ?_⟩⟩
      by_contra hge; push Not at hge
      exact Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hm_ne) zero_lt_one) hge
  have hV_nonneg : 0 ≤ Metric.unitBallVolume n := by
    rw [← Metric.volume_real_unitBall_euclideanSpace n]; exact measureReal_nonneg
  have hshell (k : ℕ) :
      (∫⁻ x in S k, ENNReal.ofReal (stdGaussianDensity n x) * ENNReal.ofReal ‖x‖⁻¹) ≤
        ENNReal.ofReal (2 * C * Metric.unitBallVolume n * ((1 / 2 : ℝ) ^ (n - 1)) ^ k) := by
    have hpt : ∀ x ∈ S k,
        ENNReal.ofReal (stdGaussianDensity n x) * ENNReal.ofReal ‖x‖⁻¹ ≤
          ENNReal.ofReal (C * (2 : ℝ) ^ (k + 1)) := fun x hx ↦ by
      rw [← ENNReal.ofReal_mul (stdGaussianDensity_nonneg n x)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_
        (by simpa [one_div] using inv_anti₀ (by positivity) hx.1)
        (inv_nonneg.mpr (norm_nonneg x)) hC_pos.le)
      rw [stdGaussianDensity_apply]
      exact (mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])) hC_pos.le).trans_eq (mul_one _)
    have hvol :
        volume (S k) ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ n * Metric.unitBallVolume n) := by
      refine (measure_mono fun x hx ↦
        by rw [Metric.mem_ball, dist_zero_right]; exact hx.2).trans_eq ?_
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
      rw [Measure.addHaar_ball_of_pos volume (0 : E) hpos, finrank_euclideanSpace_fin,
        volume_unitBall_euclideanSpace n, ← ENNReal.ofReal_mul (pow_nonneg hpos.le n)]
    have hS_meas : MeasurableSet (S k) :=
      (isClosed_le continuous_const continuous_norm).measurableSet.inter
        (isOpen_lt continuous_norm continuous_const).measurableSet
    calc (∫⁻ x in S k, ENNReal.ofReal (stdGaussianDensity n x) * ENNReal.ofReal ‖x‖⁻¹)
        ≤ ∫⁻ _ in S k, ENNReal.ofReal (C * (2 : ℝ) ^ (k + 1)) := setLIntegral_mono' hS_meas hpt
      _ = ENNReal.ofReal (C * (2 : ℝ) ^ (k + 1)) * volume (S k) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (k + 1)) *
            ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ n * Metric.unitBallVolume n) := by gcongr
      _ = ENNReal.ofReal (2 * C * Metric.unitBallVolume n * ((1 / 2 : ℝ) ^ (n - 1)) ^ k) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
          have hhalf : (2 : ℝ) ^ (k + 1) * ((1 / 2 : ℝ) ^ k) ^ n =
              2 * ((1 / 2 : ℝ) ^ (n - 1)) ^ k := by
            rw [pow_succ, ← pow_mul, mul_comm k n, pow_mul,
              show n = (n - 1) + 1 by omega, pow_succ, mul_pow]
            have hcancel : (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k) = 1 := by rw [← mul_pow]; norm_num
            calc (2 : ℝ) ^ k * 2 * (((1 / 2 : ℝ) ^ (n - 1)) ^ k * (1 / 2 : ℝ) ^ k)
                = 2 * ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) * ((1 / 2 : ℝ) ^ (n - 1)) ^ k := by ring
              _ = 2 * ((1 / 2 : ℝ) ^ (n - 1)) ^ k := by rw [hcancel, mul_one]
          calc C * (2 : ℝ) ^ (k + 1) * (((1 / 2 : ℝ) ^ k) ^ n * Metric.unitBallVolume n)
              = C * Metric.unitBallVolume n * ((2 : ℝ) ^ (k + 1) * ((1 / 2 : ℝ) ^ k) ^ n) := by ring
            _ = 2 * C * Metric.unitBallVolume n * ((1 / 2 : ℝ) ^ (n - 1)) ^ k := by rw [hhalf]; ring
  have hzero : volume ({(0 : E)} : Set E) = 0 := by
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega); exact measure_singleton 0
  have hball :
      (∫⁻ x in B, ENNReal.ofReal (stdGaussianDensity n x) * ENNReal.ofReal ‖x‖⁻¹) < ∞ := by
    have h1 : (∫⁻ x in B, ENNReal.ofReal (stdGaussianDensity n x) * ENNReal.ofReal ‖x‖⁻¹) ≤
        ∑' k : ℕ, ENNReal.ofReal (2 * C * Metric.unitBallVolume n * ((1 / 2 : ℝ) ^ (n - 1)) ^ k) :=
      (lintegral_mono_set hB_cover).trans ((lintegral_union_le _ _ _).trans (by
        rw [setLIntegral_measure_zero _ _ hzero, zero_add]
        exact (lintegral_iUnion_le _ _).trans (tsum_le_tsum hshell)))
    have hsum :
        Summable fun k : ℕ ↦ 2 * C * Metric.unitBallVolume n * ((1 / 2 : ℝ) ^ (n - 1)) ^ k :=
      (summable_geometric_of_lt_one (by positivity)
        (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum] at h1
    exact h1.trans_lt ENNReal.ofReal_lt_top
  rw [← lintegral_add_compl _ measurableSet_ball]
  exact ENNReal.add_lt_top.mpr ⟨hball, hcompl.trans_lt ENNReal.one_lt_top⟩

private lemma lipschitzOnWith_sphereCapReal_pow {n : ℕ} (hn : 4 ≤ n) (s : ℕ)
    {r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    LipschitzOnWith (Real.nnabs ((s : ℝ) * sphereCapNormConst n * (r / ‖x‖)))
      (fun t : ℝ ↦
        ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
          {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            inner ℝ x (v : EuclideanSpace ℝ (Fin n)) ≤ (1 + t) * r}) ^ s)
      (Metric.ball (0 : ℝ) (1 / 2)) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have htau_pos : 0 < sphereCapNormConst n := sphereCapNormConst_pos (by omega)
  have hconst_nn : 0 ≤ (s : ℝ) * sphereCapNormConst n * (r / ‖x‖) := by positivity
  rw [lipschitzOnWith_iff_dist_le_mul]; intro t₁ ht₁ t₂ ht₂
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at ht₁ ht₂
  have ht₁_pos : 0 < 1 + t₁ := by linarith
  have ht₂_pos : 0 < 1 + t₂ := by linarith
  rw [Real.coe_nnabs, abs_of_nonneg hconst_nn, Real.dist_eq, Real.dist_eq]
  let p₁ : ℝ := σ.real {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
    inner ℝ x (v : EuclideanSpace ℝ (Fin n)) ≤ (1 + t₁) * r}
  let p₂ : ℝ := σ.real {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
    inner ℝ x (v : EuclideanSpace ℝ (Fin n)) ≤ (1 + t₂) * r}
  have hpow_lip : ∀ m : ℕ, |p₁ ^ m - p₂ ^ m| ≤ (m : ℝ) * |p₁ - p₂| := by
    intro m; induction m with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [show p₁ ^ (k + 1) - p₂ ^ (k + 1) = p₁ * (p₁ ^ k - p₂ ^ k) + (p₁ - p₂) * p₂ ^ k by ring]
      calc |p₁ * (p₁ ^ k - p₂ ^ k) + (p₁ - p₂) * p₂ ^ k|
          ≤ p₁ * |p₁ ^ k - p₂ ^ k| + |p₁ - p₂| * p₂ ^ k := by
            refine (abs_add_le _ _).trans_eq ?_
            rw [abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg,
              abs_of_nonneg (pow_nonneg measureReal_nonneg k)]
        _ ≤ 1 * ((k : ℝ) * |p₁ - p₂|) + |p₁ - p₂| * 1 := by
            gcongr; exacts [measureReal_le_one, pow_le_one₀ measureReal_nonneg measureReal_le_one]
        _ = ((k : ℝ) + 1) * |p₁ - p₂| := by ring
  let g : ℝ → ℝ := fun z ↦ (1 - z ^ 2) ^ (((n : ℝ) - 3) / 2)
  have hp_exp : 0 ≤ ((n : ℝ) - 3) / 2 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hg_cont : Continuous g :=
    (continuous_const.sub (continuous_pow 2)).rpow_const fun _ ↦ Or.inr hp_exp
  have hg_bound : ∀ z ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ g z ∧ g z ≤ 1 := fun z hz ↦ by
    rw [Set.mem_Icc] at hz; have h1z0 : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
    exact ⟨Real.rpow_nonneg h1z0 _, Real.rpow_le_one h1z0 (by nlinarith [sq_nonneg z]) hp_exp⟩
  have hint_lip : ∀ u v : ℝ, u ∈ Set.Icc (-1 : ℝ) 1 → v ∈ Set.Icc (-1 : ℝ) 1 →
      |(∫ z in (-1 : ℝ)..v, g z) - (∫ z in (-1 : ℝ)..u, g z)| ≤ |v - u| := by
    suffices hle : ∀ u v : ℝ, u ∈ Set.Icc (-1 : ℝ) 1 → v ∈ Set.Icc (-1 : ℝ) 1 → u ≤ v →
        |(∫ z in (-1 : ℝ)..v, g z) - (∫ z in (-1 : ℝ)..u, g z)| ≤ |v - u| by
      intro u v hu hv; rcases le_or_gt u v with huv | hvu
      · exact hle u v hu hv huv
      · rw [abs_sub_comm (∫ z in (-1 : ℝ)..v, g z), abs_sub_comm v u]; exact hle v u hv hu hvu.le
    intro u v hu hv huv
    have hsub : (∫ z in (-1 : ℝ)..v, g z) - (∫ z in (-1 : ℝ)..u, g z) =
        ∫ z in Set.Ioc u v, g z := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hg_cont.intervalIntegrable (-1) u) (hg_cont.intervalIntegrable u v)
      rw [intervalIntegral.integral_of_le huv] at hadj; linarith
    rw [hsub, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun z hz ↦
      (hg_bound z ⟨hu.1.trans hz.1.le, hz.2.trans hv.2⟩).1), abs_of_nonneg (sub_nonneg.mpr huv)]
    refine (setIntegral_mono_on hg_cont.integrableOn_Ioc
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
      fun z hz ↦ (hg_bound z ⟨hu.1.trans hz.1.le, hz.2.trans hv.2⟩).2).trans_eq ?_
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr huv), smul_eq_mul, mul_one]
  let u₁ : ℝ := min ((1 + t₁) * r / ‖x‖) 1; let u₂ : ℝ := min ((1 + t₂) * r / ‖x‖) 1
  have hu₁ : u₁ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by have : 0 ≤ u₁ := le_min (by positivity) zero_le_one; linarith, min_le_right _ _⟩
  have hu₂ : u₂ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by have : 0 ≤ u₂ := le_min (by positivity) zero_le_one; linarith, min_le_right _ _⟩
  have hu_lip : |u₁ - u₂| ≤ (r / ‖x‖) * |t₁ - t₂| :=
    ((abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl (by simp))).trans_eq (by
      rw [show (1 + t₁) * r / ‖x‖ - (1 + t₂) * r / ‖x‖ = (r / ‖x‖) * (t₁ - t₂) by ring,
        abs_mul, abs_of_nonneg (by positivity)])
  have hp_lip : |p₁ - p₂| ≤ sphereCapNormConst n * (r / ‖x‖) * |t₁ - t₂| := by
    rw [show p₁ = sphereCapNormConst n * ∫ z in (-1 : ℝ)..u₁, g z from
        uniformSphereMeasure_inner_le_eq (by omega) hx (by positivity),
      show p₂ = sphereCapNormConst n * ∫ z in (-1 : ℝ)..u₂, g z from
        uniformSphereMeasure_inner_le_eq (by omega) hx (by positivity),
      ← mul_sub, abs_mul, abs_of_pos htau_pos]
    calc sphereCapNormConst n * |(∫ z in (-1 : ℝ)..u₁, g z) - (∫ z in (-1 : ℝ)..u₂, g z)|
        ≤ sphereCapNormConst n * |u₁ - u₂| :=
          mul_le_mul_of_nonneg_left (hint_lip u₂ u₁ hu₂ hu₁) htau_pos.le
      _ ≤ sphereCapNormConst n * ((r / ‖x‖) * |t₁ - t₂|) := by gcongr
      _ = sphereCapNormConst n * (r / ‖x‖) * |t₁ - t₂| := by ring
  calc |p₁ ^ s - p₂ ^ s|
      ≤ (s : ℝ) * |p₁ - p₂| := hpow_lip s
    _ ≤ (s : ℝ) * (sphereCapNormConst n * (r / ‖x‖) * |t₁ - t₂|) := by gcongr
    _ = (s : ℝ) * sphereCapNormConst n * (r / ‖x‖) * |t₁ - t₂| := by ring

private lemma measurable_sphereCapReal {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    Measurable fun x : EuclideanSpace ℝ (Fin n) ↦
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
        {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          inner ℝ x (v : EuclideanSpace ℝ (Fin n)) ≤ r} := by
  have hp_nonneg : 0 ≤ ((n : ℝ) - 3) / 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hg_cont : Continuous (fun z : ℝ ↦ (1 - z ^ 2) ^ (((n : ℝ) - 3) / 2)) :=
    (continuous_const.sub (continuous_pow 2)).rpow_const fun _ ↦ Or.inr hp_nonneg
  have hprim_cont : Continuous fun u : ℝ ↦ ∫ z in (-1 : ℝ)..u, (1 - z ^ 2) ^ (((n : ℝ) - 3) / 2) :=
    continuous_iff_continuousAt.mpr fun u ↦
      (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable (-1) u)
        hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt).continuousAt
  rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
        {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          inner ℝ x (v : EuclideanSpace ℝ (Fin n)) ≤ r}) =
      fun x : EuclideanSpace ℝ (Fin n) ↦ if x = 0 then 1 else sphereCapNormConst n *
        ∫ z in (-1 : ℝ)..min (r / ‖x‖) 1, (1 - z ^ 2) ^ (((n : ℝ) - 3) / 2) by
    ext x; split_ifs with hx0
    · subst hx0; exact uniformSphereMeasure_inner_le_zero (by omega) hr
    · exact uniformSphereMeasure_inner_le_eq (by omega) hx0 hr]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (measurable_const.mul
    (hprim_cont.measurable.comp ((measurable_const.div measurable_norm).min measurable_const)))

private lemma measurableSet_nazarovCapProd (n s : ℕ) (ρ : ℝ) :
    MeasurableSet {p : (Fin s → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ×
        EuclideanSpace ℝ (Fin n) |
        ∀ i : Fin s, inner ℝ p.2 (p.1 i : EuclideanSpace ℝ (Fin n)) ≤ ρ} := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  rw [show {p : (Fin s → S) × EuclideanSpace ℝ (Fin n) |
      ∀ i : Fin s, inner ℝ p.2 (p.1 i : EuclideanSpace ℝ (Fin n)) ≤ ρ} =
      ⋂ i : Fin s, {p : (Fin s → S) × EuclideanSpace ℝ (Fin n) |
        inner ℝ p.2 (p.1 i : EuclideanSpace ℝ (Fin n)) ≤ ρ} by ext p; simp]
  exact MeasurableSet.iInter fun i ↦ (isClosed_le (continuous_snd.inner
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)))
    continuous_const).measurableSet

private lemma aestronglyMeasurable_totalConvexInfluence_nazarovPolytope (n s : ℕ) (r : ℝ) :
    AEStronglyMeasurable (fun v : Fin s → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        totalConvexInfluence n (nazarovPolytope r v)) (nazarovMeasure n s) := by
  let E := EuclideanSpace ℝ (Fin n); let S := Metric.sphere (0 : E) 1
  let Q : Set ((Fin s → S) × E) := {p | ∀ i : Fin s, inner ℝ p.2 (p.1 i : E) ≤ r}
  have hinf_eq : (fun v : Fin s → S ↦ totalConvexInfluence n (nazarovPolytope r v)) =
      fun v : Fin s → S ↦
        ∫ x, Q.indicator (fun p : (Fin s → S) × E ↦ (n : ℝ) - ‖p.2‖ ^ 2) (v, x)
          ∂ProbabilityTheory.stdGaussian E := by
    ext v
    rw [totalConvexInfluence_eq_setIntegral (measurableSet_nazarovPolytope r v),
      ← integral_indicator (measurableSet_nazarovPolytope r v)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hmem : (v, x) ∈ Q ↔ x ∈ nazarovPolytope r v := (mem_nazarovPolytope_iff r v x).symm
    by_cases hx : x ∈ nazarovPolytope r v
    · simp [hmem.mpr hx, hx]
    · simp [show (v, x) ∉ Q from fun h ↦ hx (hmem.mp h), hx]
  rw [hinf_eq]
  exact (((continuous_const.sub ((continuous_norm.comp continuous_snd).pow 2)).stronglyMeasurable
    ).indicator (measurableSet_nazarovCapProd n s r)).integral_prod_right'.aestronglyMeasurable

/-- Dilation-expectation formula: for `n ≥ 4`, `s ≥ 1`, and `r > 0`,
$\mathbb{E}_{K \sim \mathrm{Naz}(r, s)}[\mathbf{TInf}[K]] =
\mathbb{E}_{x \sim N(0, I_n)}\!\left[s F_n(r, x) \tau_n
\Pr_{v \sim S^{n-1}}[\langle x, v \rangle \le r]^{s - 1}\right]$. -/
theorem integral_totalConvexInfluence_nazarovPolytope_eq_expectation {n s : ℕ} (hn : 4 ≤ n)
    (_hs : 1 ≤ s) {r : ℝ} (hr : 0 < r) :
    ∫ v, totalConvexInfluence n (nazarovPolytope r v) ∂nazarovMeasure n s =
      nazarovExpectedInfluenceRHS n s r := by
  let E := EuclideanSpace ℝ (Fin n); let S := Metric.sphere (0 : E) 1
  let γ := ProbabilityTheory.stdGaussian E; let μ := nazarovMeasure n s
  let σ := TauCeti.Probability.uniformSphereMeasure E
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_nazarovMeasure (by omega) s
  let cap : ℝ → E → ℝ := fun ρ x ↦ σ.real {u : S | inner ℝ x (u : E) ≤ ρ}
  have hmem_dil (t : ℝ) (ht : 0 < 1 + t) (v : Fin s → S) (x : E) :
      x ∈ (1 + t) • nazarovPolytope r v ↔ ∀ i : Fin s, inner ℝ x (v i : E) ≤ (1 + t) * r := by
    rw [Set.mem_smul_set]; refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩ i; rw [mem_nazarovPolytope_iff] at hy
      rw [inner_smul_left, RCLike.conj_to_real]; linarith [mul_le_mul_of_nonneg_left (hy i) ht.le]
    · intro hx; refine ⟨(1 + t)⁻¹ • x, (mem_nazarovPolytope_iff r v _).mpr fun i ↦ ?_,
        smul_inv_smul₀ ht.ne' x⟩
      rw [inner_smul_left, RCLike.conj_to_real]
      have h1 := mul_le_mul_of_nonneg_left (hx i) (inv_nonneg.mpr ht.le)
      rwa [inv_mul_cancel_left₀ ht.ne'] at h1
  let Q : ℝ → Set ((Fin s → S) × E) := fun ρ ↦ {p | ∀ i : Fin s, inner ℝ p.2 (p.1 i : E) ≤ ρ}
  let F₁ : ℝ → (Fin s → S) → ℝ := fun t v ↦ gaussianVol n ((1 + t) • nazarovPolytope r v)
  have hF₁_eq (t : ℝ) (ht : 0 < 1 + t) (v : Fin s → S) :
      F₁ t v = ∫ x, (Q ((1 + t) * r)).indicator (1 : (Fin s → S) × E → ℝ) (v, x) ∂γ := by
    dsimp [F₁]
    rw [gaussianVol_apply,
      ← integral_indicator_one ((measurableSet_nazarovPolytope r v).const_smul₀ (1 + t))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : (v, x) ∈ Q ((1 + t) * r)
    · simp [hx, (hmem_dil t ht v x).mpr hx]
    · simp [hx, show x ∉ (1 + t) • nazarovPolytope r v from fun h ↦ hx ((hmem_dil t ht v x).mp h)]
  have hfubini (t : ℝ) (ht : 0 < 1 + t) :
      ∫ v, F₁ t v ∂μ = ∫ x, (cap ((1 + t) * r) x) ^ s ∂γ := by
    simp_rw [hF₁_eq t ht]
    rw [integral_integral_swap (f := fun v x ↦ (Q ((1 + t) * r)).indicator 1 (v, x))
      ((integrable_const (1 : ℝ)).indicator (measurableSet_nazarovCapProd n s ((1 + t) * r)))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
    let E_x : Set (Fin s → S) := Set.univ.pi fun _ ↦ {u : S | inner ℝ x (u : E) ≤ (1 + t) * r}
    have hE_meas : MeasurableSet E_x := MeasurableSet.univ_pi fun _ ↦
      (isClosed_le (continuous_const.inner continuous_subtype_val) continuous_const).measurableSet
    have hG_eq : (fun v ↦ (Q ((1 + t) * r)).indicator (1 : (Fin s → S) × E → ℝ) (v, x)) =
        E_x.indicator (1 : (Fin s → S) → ℝ) := by
      ext v; have hmem : (v, x) ∈ Q ((1 + t) * r) ↔ v ∈ E_x := by simp [Q, E_x, Set.mem_pi]
      by_cases hv : v ∈ E_x
      · simp [hmem.mpr hv, hv]
      · simp [show (v, x) ∉ Q ((1 + t) * r) from fun h ↦ hv (hmem.mp h), hv]
    rw [hG_eq, integral_indicator_one hE_meas]; dsimp only [E, μ, cap]
    rw [Measure.real, nazarovMeasure_def, Measure.pi_pi]
    simp [E, σ, measureReal_def, ENNReal.toReal_pow]
  let F₁' : (Fin s → S) → ℝ := fun v ↦ totalConvexInfluence n (nazarovPolytope r v)
  let B₀ : ℝ := ∫ y : E,
    ((2 * Real.pi) ^ (-(n : ℝ) / 2) * ((n : ℝ) * (3 / 2 : ℝ) ^ (n - 1)) +
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * ((3 / 2 : ℝ) ^ (n + 1)) * ‖y‖ ^ 2) *
      Real.exp (-‖y‖ ^ 2 / 8) ∂volume
  have hF₁_meas : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 2), AEStronglyMeasurable (F₁ t) μ := by
    intro t ht; rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at ht
    rw [show F₁ t = fun v ↦ ∫ x, (Q ((1 + t) * r)).indicator (1 : (Fin s → S) × E → ℝ) (v, x) ∂γ
      from funext (hF₁_eq t (by linarith))]
    exact ((stronglyMeasurable_const (b := (1 : ℝ))).indicator
      (measurableSet_nazarovCapProd n s ((1 + t) * r))).integral_prod_right'.aestronglyMeasurable
  have hF₁'_val (v : Fin s → S) :
      (∫ y in nazarovPolytope r v, ((n : ℝ) - ‖y‖ ^ 2) * stdGaussianDensity n y) = F₁' v := by
    dsimp [F₁']
    rw [totalConvexInfluence_eq_setIntegral (measurableSet_nazarovPolytope r v),
      setIntegral_stdGaussian_eq_integral_mul (measurableSet_nazarovPolytope r v),
      ← integral_indicator (measurableSet_nazarovPolytope r v)]
  have hd_ex := fun v : Fin s → S ↦
    hasDerivAt_gaussianVol_one_add_smul (measurableSet_nazarovPolytope r v)
  let D : ℝ → (Fin s → S) → ℝ := fun t v ↦ if t = 0 then F₁' v else (hd_ex v).choose t
  have hD0 : D 0 = F₁' := by ext v; simp [D]
  have hD_spec : ∀ (v : Fin s → S) (t : ℝ), t ∈ Metric.ball (0 : ℝ) (1 / 2) →
      HasDerivAt (fun s ↦ F₁ s v) (D t v) t ∧ ‖D t v‖ ≤ B₀ := by
    intro v t ht; dsimp [D]; split_ifs with ht0
    · subst ht0; have h0 := (hd_ex v).choose_spec.1 0 ht
      rwa [(hd_ex v).choose_spec.2.trans (hF₁'_val v)] at h0
    · exact (hd_ex v).choose_spec.1 t ht
  have hball0 : Metric.ball (0 : ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 (by norm_num)
  have hderiv1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball (0 : ℝ) (1 / 2)) (x₀ := 0) (μ := μ) (F := F₁) (F' := D)
    (bound := fun _ ↦ B₀) hball0 (Filter.eventually_of_mem hball0 hF₁_meas)
    (Integrable.of_bound (hF₁_meas 0 (Metric.mem_ball_self (by norm_num))) 1
      (Filter.Eventually.of_forall fun v ↦ by
        rw [Real.norm_of_nonneg (gaussianVol_nonneg n _)]; exact gaussianVol_le_one n _))
    (by rw [hD0]; exact aestronglyMeasurable_totalConvexInfluence_nazarovPolytope n s r)
    (Filter.Eventually.of_forall fun v t ht ↦ (hD_spec v t ht).2) (integrable_const B₀)
    (Filter.Eventually.of_forall fun v t ht ↦ (hD_spec v t ht).1)
  let F₂ : ℝ → E → ℝ := fun t x ↦ (cap ((1 + t) * r) x) ^ s
  let bound₂ : E → ℝ := fun x ↦ (s : ℝ) * sphereCapNormConst n * (r / ‖x‖)
  have hbound₂_int : Integrable bound₂ γ := by
    rw [show bound₂ = fun x ↦ ((s : ℝ) * sphereCapNormConst n * r) * ‖x‖⁻¹ by
      ext x; dsimp [bound₂, div_eq_mul_inv]; ring]
    exact (integrable_inv_norm_stdGaussian (by omega)).const_mul _
  have hF₂_meas : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 2), AEStronglyMeasurable (F₂ t) γ := by
    intro t ht; rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at ht
    have ht1 : 0 < 1 + t := by linarith
    exact ((measurable_sphereCapReal (by omega) (by positivity)).pow_const s).aestronglyMeasurable
  have hae_sphere : ∀ᵐ x : E ∂γ, ‖x‖ ≠ r := by
    have hvol_sphere : volume (Metric.sphere (0 : E) r) = 0 := by
      rw [← frontier_closedBall (0 : E) hr.ne']
      exact (convex_closedBall (0 : E) r).addHaar_frontier volume
    rw [ae_iff, show {a : E | ¬‖a‖ ≠ r} = Metric.sphere (0 : E) r by ext a; simp]
    dsimp [γ]; rw [stdGaussian_eq_withDensity, withDensity_apply _ (isClosed_sphere.measurableSet),
      setLIntegral_measure_zero _ _ hvol_sphere]
  have hF₂_diff :
      ∀ᵐ x : E ∂γ, HasDerivAt (fun t ↦ F₂ t x) (nazarovInfluenceIntegrand n s r x) 0 := by
    filter_upwards [ae_ne_zero_stdGaussian (by omega), hae_sphere] with x hx0 hxr
    have hd := (hasDerivAt_uniformSphereMeasure_inner_le_mul hn hx0 hr hxr.symm).fun_pow s
    convert hd using 1
    simp only [nazarovInfluenceIntegrand_apply, nazarovF_apply, add_zero, one_mul]; ring
  have hderiv2 := hasDerivAt_integral_of_dominated_loc_of_lip
    (s := Metric.ball (0 : ℝ) (1 / 2)) (x₀ := 0) (μ := γ) (F := F₂)
    (F' := nazarovInfluenceIntegrand n s r) (bound := bound₂)
    hball0 (Filter.eventually_of_mem hball0 hF₂_meas)
    (Integrable.of_bound (hF₂_meas 0 (Metric.mem_ball_self (by norm_num))) 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg measureReal_nonneg s)]
        exact pow_le_one₀ measureReal_nonneg measureReal_le_one))
    (measurable_nazarovInfluenceIntegrand (by omega) s hr.le).aestronglyMeasurable
    (by filter_upwards [ae_ne_zero_stdGaussian (by omega)] with x hx0
        exact lipschitzOnWith_sphereCapReal_pow hn s hr hx0)
    hbound₂_int hF₂_diff
  have hev_eq : (fun t ↦ ∫ v, F₁ t v ∂μ) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ ∫ x, F₂ t x ∂γ :=
    Filter.eventually_of_mem hball0 fun t ht ↦ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at ht
      exact hfubini t (by linarith)
  rw [hD0] at hderiv1
  rw [(hderiv1.2.congr_of_eventuallyEq hev_eq.symm).unique hderiv2.2,
    nazarovExpectedInfluenceRHS_apply]

/-! ### 3. Probabilistic Existence and Nazarov's Main Theorem (`thm:naz`) -/

private lemma eventually_nazarovThinNumHalfspaces_pos_const :
    ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ nazarovThinNumHalfspaces n 3 := by
  have hq_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 4)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 4)).comp tendsto_natCast_atTop_atTop
  have hr_atTop : Tendsto nazarovRadius atTop atTop := by rw [nazarovRadius_def]; exact hq_atTop
  filter_upwards [eventually_ge_atTop (17 : ℕ), hr_atTop.eventually_ge_atTop 3,
    hq_atTop.eventually_ge_atTop (1 / nazarovOptConst)] with n hn hr3 hq
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_real : (17 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr_pos : 0 < nazarovRadius n := nazarovRadius_pos hn1
  let x0 : EuclideanSpace ℝ (Fin n) := Real.sqrt n • EuclideanSpace.single ⟨0, hn1⟩ 1
  have hx0_norm : ‖x0‖ = Real.sqrt n := by
    simp [x0, norm_smul, abs_of_nonneg (Real.sqrt_nonneg n)]
  have hx0_thin : x0 ∈ nazarovThinShell n 3 := by
    rw [mem_nazarovThinShell_iff, hx0_norm]; exact ⟨by linarith, by linarith⟩
  have hbdd : BddBelow (nazarovF n (nazarovRadius n) '' nazarovThinShell n 3) :=
    ⟨0, by rintro _ ⟨y, _, rfl⟩; exact nazarovF_nonneg hr_pos.le y⟩
  have hinf_pos : 0 < nazarovThinFInf n 3 := by
    have hpos := nazarovFInf_pos hn
    rw [nazarovFInf_apply] at hpos; rw [nazarovThinFInf_apply]
    refine hpos.trans_le (csInf_le_csInf
      ⟨0, by rintro _ ⟨y, _, rfl⟩; exact nazarovF_nonneg hr_pos.le y⟩
      ⟨nazarovF n (nazarovRadius n) x0, x0, hx0_thin, rfl⟩ ?_)
    rintro _ ⟨y, hy, rfl⟩; rw [mem_nazarovThinShell_iff] at hy
    exact ⟨y, by rw [mem_nazarovShell_iff]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩, rfl⟩
  have hinf_le : nazarovThinFInf n 3 ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [nazarovThinFInf_apply]
    refine (csInf_le hbdd ⟨x0, hx0_thin, rfl⟩).trans ?_
    rw [nazarovF_apply, hx0_norm, Real.sq_sqrt hn_pos.le]
    have hdiv0 : 0 ≤ nazarovRadius n ^ 2 / (n : ℝ) := by positivity
    have hrpow : max (1 - nazarovRadius n ^ 2 / (n : ℝ)) 0 ^ (((n : ℝ) - 3) / 2) ≤ 1 :=
      Real.rpow_le_one (le_max_right _ _) (max_le (by linarith) zero_le_one) (by linarith)
    have hdiv_eq : nazarovRadius n / Real.sqrt n = (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [nazarovRadius_apply, Real.sqrt_eq_rpow, div_eq_mul_inv,
        ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]; congr 1; norm_num
    exact ((mul_le_mul_of_nonneg_left hrpow (div_nonneg hr_pos.le (Real.sqrt_nonneg n))).trans_eq
      (mul_one _)).trans_eq hdiv_eq
  rw [nazarovThinNumHalfspaces_apply, Nat.one_le_floor_iff, le_div_iff₀ hinf_pos, one_mul]
  have hinv_le : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ nazarovOptConst := by
    rw [Real.rpow_neg hn_pos.le, inv_le_comm₀ (Real.rpow_pos_of_pos hn_pos _) nazarovOptConst_pos]
    simpa [one_div] using hq
  exact hinf_le.trans hinv_le

private lemma exists_nazarovPolytope_gaussianSurfaceArea_ge {n s : ℕ} (hn : 2 ≤ n)
    {r : ℝ} (hr : 0 < r) {M : ℝ}
    (hM : M ≤ ∫ v, gaussianSurfaceArea n (nazarovPolytope r v) ∂nazarovMeasure n s) :
    ∃ v : Fin s → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      M ≤ gaussianSurfaceArea n (nazarovPolytope r v) := by
  let μ := nazarovMeasure n s
  have : IsProbabilityMeasure μ := isProbabilityMeasure_nazarovMeasure hn s
  let f := fun v : Fin s → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
    gaussianSurfaceArea n (nazarovPolytope r v)
  have hf_meas : AEStronglyMeasurable f μ := by
    have hfeq : f = fun v ↦ (1 / r) * totalConvexInfluence n (nazarovPolytope r v) := by
      ext v; dsimp [f]; rw [totalConvexInfluence_nazarovPolytope_eq hn hr v, ← mul_assoc,
        one_div_mul_cancel hr.ne', one_mul]
    rw [hfeq]
    exact (aestronglyMeasurable_totalConvexInfluence_nazarovPolytope n s r).const_mul (1 / r)
  have hf_int : Integrable f μ :=
    Integrable.of_bound hf_meas (maxConvexGSA n) (Filter.Eventually.of_forall fun v ↦ by
      rw [Real.norm_of_nonneg (gaussianSurfaceArea_nonneg n _)]
      exact gaussianSurfaceArea_le_maxConvexGSA (convex_nazarovPolytope r v))
  obtain ⟨v, hv⟩ := exists_integral_le hf_int
  exact ⟨v, hM.trans hv⟩

/-- Probabilistic extraction bridge for Nazarov polytopes: if `4 ≤ n`, `1 ≤ s`, and
`c * √n ≤ nazarovExpectedInfluenceRHS n s (nazarovRadius n)`, then there exists a convex polytope
`K = nazarovPolytope (nazarovRadius n) v` satisfying `c * n ^ (1 / 4) ≤ gaussianSurfaceArea n K`. -/
theorem exists_nazarovPolytope_gaussianSurfaceArea_ge_of_expectation_ge {n s : ℕ}
    (hn : 4 ≤ n) (hs : 1 ≤ s) {c : ℝ}
    (hRHS : c * Real.sqrt (n : ℝ) ≤ nazarovExpectedInfluenceRHS n s (nazarovRadius n)) :
    ∃ K : Set (EuclideanSpace ℝ (Fin n)),
      Convex ℝ K ∧ c * (n : ℝ) ^ ((1 : ℝ) / 4) ≤ gaussianSurfaceArea n K := by
  have hr_pos : 0 < nazarovRadius n := nazarovRadius_pos (by omega)
  have hid :=
    (integral_totalConvexInfluence_nazarovPolytope_eq (by omega : 2 ≤ n) hr_pos).symm.trans
      (integral_totalConvexInfluence_nazarovPolytope_eq_expectation hn hs hr_pos)
  have hsqrt : nazarovRadius n * (c * (n : ℝ) ^ ((1 : ℝ) / 4)) = c * Real.sqrt (n : ℝ) := by
    have hsq : (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) = Real.sqrt (n : ℝ) := by
      simpa [nazarovRadius_apply, sq] using nazarovRadius_sq n
    rw [nazarovRadius_apply]; linear_combination c * hsq
  have hmul_le : nazarovRadius n * (c * (n : ℝ) ^ ((1 : ℝ) / 4)) ≤
      nazarovRadius n * ∫ v, gaussianSurfaceArea n (nazarovPolytope (nazarovRadius n) v)
        ∂nazarovMeasure n s := by rw [hsqrt]; exact hRHS.trans_eq hid.symm
  obtain ⟨v, hv⟩ := exists_nazarovPolytope_gaussianSurfaceArea_ge (by omega : 2 ≤ n) hr_pos
    (le_of_mul_le_mul_left hmul_le hr_pos)
  exact ⟨nazarovPolytope (nazarovRadius n) v, convex_nazarovPolytope _ v, hv⟩

/-- Existence of convex sets with $\Omega(n^{1/4})$ Gaussian surface area (constant-factor
form): there exists $c > 0$ such that for all sufficiently large $n$, there exists a convex set
$K \subseteq \mathbb{R}^n$ with $\mathrm{GSA}(K) \ge c \cdot n^{1/4}$. -/
theorem exists_convex_gaussianSurfaceArea_pos_const_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∃ K : Set (EuclideanSpace ℝ (Fin n)),
        Convex ℝ K ∧ c * (n : ℝ) ^ ((1 : ℝ) / 4) ≤ gaussianSurfaceArea n K := by
  obtain ⟨c, hc_pos, hc_ev⟩ := eventually_nazarovExpectedInfluenceRHS_pos_const_ge
  refine ⟨c, hc_pos, ?_⟩
  filter_upwards [eventually_ge_atTop (17 : ℕ), eventually_nazarovThinNumHalfspaces_pos_const,
    hc_ev] with n hn hs hRHS
  exact exists_nazarovPolytope_gaussianSurfaceArea_ge_of_expectation_ge (by omega) hs hRHS

/-- Eventually, $\Gamma(n) \ge c \cdot n^{1/4}$ for an explicit positive constant $c > 0$. -/
theorem eventually_pos_const_le_maxConvexGSA :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      c * (n : ℝ) ^ ((1 : ℝ) / 4) ≤ maxConvexGSA n := by
  obtain ⟨c, hc_pos, hc_ev⟩ := exists_convex_gaussianSurfaceArea_pos_const_ge
  refine ⟨c, hc_pos, hc_ev.mono fun n ⟨K, hKc, hK⟩ ↦
    hK.trans (gaussianSurfaceArea_le_maxConvexGSA hKc)⟩

/-- Extended-real `liminf` lower bound $\liminf_{n \to \infty} \Gamma(n)/n^{1/4} \ge c > 0$
(`EReal` form, unconditional). -/
theorem exists_pos_const_maxConvexGSA_ereal_liminf :
    ∃ c : ℝ, 0 < c ∧
      (c : EReal) ≤
        Filter.liminf (fun n : ℕ ↦ ((maxConvexGSA n / (n : ℝ) ^ ((1 : ℝ) / 4) : ℝ) : EReal))
          Filter.atTop := by
  obtain ⟨c, hc_pos, hc_ev⟩ := eventually_pos_const_le_maxConvexGSA
  refine ⟨c, hc_pos, Filter.le_liminf_of_le (h := ?_)⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hc_ev] with n hn hle
  have hq : 0 < (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hq).mpr hle)

end Papers.arxiv_2508_20079
