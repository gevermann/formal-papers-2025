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

public import Papers.arxiv_2508_08562.CriticalFieldWitness
public import Papers.arxiv_2508_08562.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance

/-!
# Counterexamples to Unrestricted Radius and Scale Ranges

Formalizes explicit counterexamples on the unit 2-sphere $\mathbb{S}^2 \subset \mathbb{R}^3$
for arbitrary critical-spectrum isotropic spherical Gaussian fields (satisfying
`IsotropicSphericalGaussianField` and `HasCriticalPowerSpectrum`, witnessed non-vacuously on
`(CriticalFieldOmega, criticalFieldMeasure)` via `exists_critical_isotropicSphericalGaussianField`),
illustrating two domain omissions in `Final_Paper.tex`:

1. In Proposition 3.1(i) (`\label{prop.weak.SD}`, `\eqref{eqn.small.ball.lower.bound}`), the
   quantifier `"for all \varepsilon > 0 and r > \varepsilon"` omits an upper threshold
   $\varepsilon < \varepsilon_0 < 1$ on $\varepsilon$. Even on the non-totalized scale interval
   $\varepsilon \in (0, 1)$ (where $\psi(r, \varepsilon) > 0$), for any isotropic spherical
   Gaussian field with `HasCriticalPowerSpectrum C` and any $x \in \mathbb{S}^2$,
   $\mathbb{P}(M_2(x) < 1) < 1$, whereas $\psi(2, \varepsilon) \to 0$ and
   $\exp(-A_1 \psi(2, \varepsilon)) \to 1$ as $\varepsilon \to 1^-$, refuting any uniform lower
   bound over all $\varepsilon \in (0, 1)$ and $r > \varepsilon$
   (`counterexample_prop_weak_SD_Ioo_of_critical`, witnessed existentially by
   `counterexample_prop_weak_SD_exists_critical_space_Ioo`).
2. In Theorem 2.4 (`\label{thm.main.new}`, `\eqref{eqn.small.deviations}`), the radius $r$ is
   left unrestricted ($r > 0$). Because $\mathrm{diam}(\mathbb{S}^2) = \pi$, the geodesic ball
   $B_r(x) = \mathbb{S}^2$ and hence $M_r(x) = M_{2\pi}(x)$ are constant for all $r > \pi$,
   making the limit $-\varepsilon^2 |\ln \varepsilon|^{-1} \ln \mathbb{P}(M_r(x) < \varepsilon)$
   independent of $r > \pi$ and incompatible with $r^2 p^2$ for any $p > 0$
   (`counterexample_thm_main_new_unrestricted_radius`,
   `counterexample_thm_main_new_unrestricted_radius_of_critical`).

## Main declarations

* `Papers.arxiv_2508_08562.critical_ballSup_prob_lt_one`: for any field satisfying
  `IsotropicSphericalGaussianField P T C` and `HasCriticalPowerSpectrum C`, every
  $x \in \mathbb{S}^2$, and every $r > \pi / 2$, $\mathbb{P}(M_r(x) < 1) < 1$.
* `Papers.arxiv_2508_08562.psi_pos_of_mem_Ioo`: strict positivity of $\psi(r, \varepsilon)$ on
  the non-totalized domain $r > 0$ and $\varepsilon \in (0, 1)$.
* `Papers.arxiv_2508_08562.counterexample_prop_weak_SD_Ioo_of_critical`: non-totalized disproof
  of the small-ball lower bound of Proposition 3.1(i) over all $\varepsilon \in (0, 1)$ and
  $r > \varepsilon$ for every field satisfying `IsotropicSphericalGaussianField P T C` and
  `HasCriticalPowerSpectrum C`.
* `Papers.arxiv_2508_08562.counterexample_prop_weak_SD_exists_critical_space_Ioo`: existential
  space-level witness via `exists_critical_isotropicSphericalGaussianField` on
  `(CriticalFieldOmega, criticalFieldMeasure)` witnessing both
  `IsotropicSphericalGaussianField` and `HasCriticalPowerSpectrum` together with the negation of
  Proposition 3.1(i) on $\varepsilon \in (0, 1)$.
* `Papers.arxiv_2508_08562.counterexample_thm_main_new_unrestricted_radius`,
  `Papers.arxiv_2508_08562.counterexample_thm_main_new_unrestricted_radius_of_critical`:
  disproof of the unrestricted $r > 0$ small-deviation identity of Theorem 2.4 for every center
  $x \in \mathbb{S}^2$ and every $p > 0$.

## Source correspondence

* `Final_Paper.tex`:
  - Theorem 2.4 (`\label{thm.main.new}`, `\eqref{eqn.small.deviations}`, lines 267–275):
    `counterexample_thm_main_new_unrestricted_radius`,
    `counterexample_thm_main_new_unrestricted_radius_of_critical`.
  - Proposition 3.1(i) (`\label{prop.weak.SD}`, `\eqref{eqn.small.ball.lower.bound}`,
    lines 292–299): `critical_ballSup_prob_lt_one`, `psi_pos_of_mem_Ioo`,
    `counterexample_prop_weak_SD_Ioo_of_critical`,
    `counterexample_prop_weak_SD_exists_critical_space_Ioo`.

## Formalization notes

1. **Proposition 3.1(i) (`\label{prop.weak.SD}`, `\eqref{eqn.small.ball.lower.bound}`,
   `Final_Paper.tex:295-298`)**: states $\mathbb{P}(M_r(x) < \varepsilon) \ge
   \exp(-A_1 \psi(r, \varepsilon))$ `"for all \varepsilon > 0 and r > \varepsilon"` without an
   upper bound $\varepsilon < \varepsilon_0 < 1$. Restricting to the non-totalized interval
   $\varepsilon \in (0, 1)$ where $\psi(r, \varepsilon) > 0$, for every field satisfying
   `IsotropicSphericalGaussianField P T C` and `HasCriticalPowerSpectrum C`, taking $r = 2$ and
   sending $\varepsilon \to 1^-$ drives $\psi(2, \varepsilon) \to 0$ and
   $\exp(-A_1 \psi(2, \varepsilon)) \to 1$, contradicting
   $\mathbb{P}(M_2(x) < \varepsilon) \le \mathbb{P}(M_2(x) < 1) < 1$
   (`counterexample_prop_weak_SD_Ioo_of_critical`, witnessed non-vacuously via
   `exists_critical_isotropicSphericalGaussianField` in
   `counterexample_prop_weak_SD_exists_critical_space_Ioo`). The asymptotic regime requires
   $\varepsilon \in (0, \varepsilon_0)$ for $\varepsilon_0 \in (0, 1/2)$ (and $0 < r \le \pi$).
2. **Theorem 2.4 (`\label{thm.main.new}`, `\eqref{eqn.small.deviations}`,
   `Final_Paper.tex:267-274`)**: states
   $\lim_{\varepsilon \to 0} -\varepsilon^2 |\ln \varepsilon|^{-1}
   \ln \mathbb{P}(M_r(x) < \varepsilon) = r^2 p^2$ without restricting the radius $r$. For
   $r > \pi$, $B_r(x) = \mathbb{S}^2$ makes $M_r(x)$ constant in $r$, so the left-hand side cannot
   equal $r^2 p^2$ for all $r > 0$ when $p > 0$. The sharp domain is $0 < r \le \pi$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2508_08562

open scoped Papers.arxiv_2508_08562

/-! ### 1. Orthogonal Equator Points and Dipole Supremum Tail -/

/-- Every point $x \in \mathbb{S}^2$ admits an orthogonal unit vector $e \in \mathbb{S}^2$ with
$\langle x, e\rangle = 0$. -/
private lemma exists_orthogonal_sphere2 (x : Sphere2) :
    ∃ e : Sphere2, @inner ℝ _ _ x.1 e.1 = 0 := by
  have hx1 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hnot_all : ¬ ∀ i : Fin 3, @inner ℝ _ _ x.1 (b i) = 0 := by
    intro hall
    have hnorm_sq : @inner ℝ _ _ x.1 x.1 = 0 := by
      have hrepr : @inner ℝ _ _ x.1 x.1 = @inner ℝ _ _ (∑ i, b.repr x.1 i • b i) x.1 := by
        rw [b.sum_repr]
      rw [hrepr, sum_inner]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [real_inner_smul_left, real_inner_comm, hall i, mul_zero]
    rw [real_inner_self_eq_norm_sq, hx1] at hnorm_sq
    norm_num at hnorm_sq
  push Not at hnot_all
  obtain ⟨i, hi⟩ := hnot_all
  by_cases hcol : b i - (@inner ℝ _ _ x.1 (b i)) • x.1 = 0
  · let j : Fin 3 := i + 1
    have hij : i ≠ j := by fin_cases i <;> decide
    have hinner : @inner ℝ _ _ (b i) (b j) = 0 := b.orthonormal.2 hij
    rw [sub_eq_zero.mp hcol, real_inner_smul_left] at hinner
    exact ⟨⟨b j, mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 j)⟩,
      (mul_eq_zero.mp hinner).resolve_left hi⟩
  · set v := b i - (@inner ℝ _ _ x.1 (b i)) • x.1
    have hv : 0 < ‖v‖ := norm_pos_iff.mpr hcol
    refine ⟨⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr ?_⟩, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv), inv_mul_cancel₀ hv.ne']
    · rw [real_inner_smul_right,
        show @inner ℝ _ _ x.1 v = 0 by
          simp only [v, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx1]
          ring,
        mul_zero]

/-- An orthogonal unit vector $e \perp x$ lies at geodesic distance $\pi / 2$ from $x$ and at
chordal distance $\sqrt{2}$ from $x$. -/
private lemma orthogonal_sphere2_dist_and_norm {x e : Sphere2} (horth : @inner ℝ _ _ x.1 e.1 = 0) :
    geodesicDist x e = Real.pi / 2 ∧ ‖e.1 - x.1‖ ^ 2 = 2 := by
  have hx1 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have he1 : ‖e.1‖ = 1 := mem_sphere_zero_iff_norm.mp e.2
  refine ⟨?_, ?_⟩
  · rw [geodesicDist_def, horth, Real.arccos_zero]
  · rw [norm_sub_sq_real, he1, hx1, real_inner_comm, horth]
    ring

private lemma gaussianReal_abs_lt_one_lt_one {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal 0 v).real {t : ℝ | |t| < 1} < 1 := by
  have hmeas : MeasurableSet {t : ℝ | |t| < 1} :=
    (isOpen_lt continuous_abs continuous_const).measurableSet
  have hsum : (gaussianReal 0 v).real {t : ℝ | |t| < 1} +
      (gaussianReal 0 v).real {t : ℝ | |t| < 1}ᶜ = 1 := by
    simpa [probReal_univ] using measureReal_add_measureReal_compl (μ := gaussianReal 0 v) hmeas
  have hcont : Continuous (gaussianPDFReal 0 v) := by
    rw [gaussianPDFReal_def]
    fun_prop
  have hint_pos : 0 < ∫ t in (1 : ℝ)..2, gaussianPDFReal 0 v t :=
    intervalIntegral.integral_pos (by norm_num) hcont.continuousOn
      (fun t _ ↦ gaussianPDFReal_nonneg 0 v t)
      ⟨1, ⟨le_rfl, by norm_num⟩, gaussianPDFReal_pos 0 v 1 hv⟩
  have hIoo_pos : 0 < (gaussianReal 0 v).real (Set.Ioo (1 : ℝ) 2) := by
    rw [Measure.real, gaussianReal_apply_eq_integral 0 hv,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun t _ ↦
        gaussianPDFReal_nonneg 0 v t),
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    exact hint_pos
  have hsub : Set.Ioo (1 : ℝ) 2 ⊆ {t : ℝ | |t| < 1}ᶜ := fun t ht ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    exact (le_abs_self t).trans' ht.1.le
  linarith [measureReal_mono (μ := gaussianReal 0 v) hsub]

private lemma canonicalMetric_sq_pos_of_orthogonal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C) (hC : HasCriticalPowerSpectrum C)
    {x e : Sphere2} (horth : @inner ℝ _ _ x.1 e.1 = 0) :
    0 < canonicalMetric P T e x ^ 2 := by
  obtain ⟨c, hc, hC_b⟩ := hC
  have hc_pos : 0 < c := by linarith
  have hsumm : Summable (fun ℓ : ℕ ↦
      C (ℓ + 1) * ((2 * ((ℓ + 1 : ℕ) : ℝ) + 1) / (2 * Real.pi)) *
        (1 - (Polynomial.legendre (ℓ + 1)).eval (Real.cos (geodesicDist e x)))) :=
    Polynomial.summable_legendre_crit_series hc
      (fun ℓ ↦ (hC_b (ℓ + 1) (by omega)).1) (fun ℓ ↦ (hC_b (ℓ + 1) (by omega)).2)
      (geodesicDist e x)
  have hterm_nn (ℓ : ℕ) :
      0 ≤ C (ℓ + 1) * ((2 * ((ℓ + 1 : ℕ) : ℝ) + 1) / (2 * Real.pi)) *
        (1 - (Polynomial.legendre (ℓ + 1)).eval (Real.cos (geodesicDist e x))) :=
    mul_nonneg (mul_nonneg (hT.spectrum_nonneg (ℓ + 1)) (by positivity))
      (Polynomial.one_sub_legendre_cos_nonneg (ℓ + 1) (geodesicDist e x))
  have h0_pos :
      0 < C (0 + 1) * ((2 * ((0 + 1 : ℕ) : ℝ) + 1) / (2 * Real.pi)) *
        (1 - (Polynomial.legendre (0 + 1)).eval (Real.cos (geodesicDist e x))) := by
    have hC1 : c⁻¹ ≤ C 1 := by simpa using (hC_b 1 le_rfl).1
    have hcos : Real.cos (geodesicDist e x) = 0 := by
      rw [cos_geodesicDist, real_inner_comm, horth]
    rw [zero_add, hcos, Polynomial.legendre_one, Polynomial.eval_X, sub_zero, mul_one]
    exact mul_pos (lt_of_lt_of_le (inv_pos.mpr hc_pos) hC1) (by positivity)
  rw [hT.canonicalMetric_sq_eq e x]
  exact lt_of_lt_of_le h0_pos (hsumm.le_tsum 0 fun ℓ _ ↦ hterm_nn ℓ)

/-- For any isotropic spherical Gaussian field $T$ satisfying `HasCriticalPowerSpectrum C`,
every $x \in \mathbb{S}^2$, and every radius $r > \pi / 2$, the small-ball probability at
scale $1$ satisfies $\mathbb{P}(M_r(x) < 1) < 1$. -/
theorem critical_ballSup_prob_lt_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C) (hC : HasCriticalPowerSpectrum C)
    (x : Sphere2) {r : ℝ} (hr : Real.pi / 2 < r) :
    P.real {ω | ballSup T x r ω < 1} < 1 := by
  classical
  obtain ⟨e, horth⟩ := exists_orthogonal_sphere2 x
  have he_mem : e ∈ geodesicBall x r := by
    rw [mem_geodesicBall, (orthogonal_sphere2_dist_and_norm horth).1]
    exact hr
  have hle_sup (ω : Ω) : |T e ω - T x ω| ≤ ballSup T x r ω := by
    have : CompactSpace Sphere2 := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
    have hbdd_univ : BddAbove (Set.range fun y : Sphere2 ↦ |T y ω - T x ω|) := by
      rw [← Set.image_univ]
      exact (isCompact_univ.image (((hT.continuous_paths ω).sub continuous_const).abs)).bddAbove
    have hbdd : BddAbove ((fun y : Sphere2 ↦ |T y ω - T x ω|) '' geodesicBall x r) :=
      hbdd_univ.mono (Set.image_subset_range _ _)
    rw [ballSup_def]
    exact le_csSup hbdd ⟨e, he_mem, rfl⟩
  let F : Finset Sphere2 := {e, x}
  obtain ⟨S, hS⟩ := hT.centered_gaussian F
  let Φ : Ω → EuclideanSpace ℝ F := fun ω ↦ WithLp.toLp 2 (fun i : F ↦ T i.1 ω)
  have hΦ_meas : Measurable Φ := (EuclideanSpace.equiv F ℝ).symm.continuous.measurable.comp
    (measurable_pi_iff.mpr fun i ↦ hT.measurable i.1)
  have hLaw_Φ : HasGaussianLaw Φ P := ⟨hΦ_meas.aemeasurable, hS ▸ inferInstance⟩
  let ie : F := ⟨e, Finset.mem_insert_self e {x}⟩
  let ix : F := ⟨x, Finset.mem_insert_of_mem (Finset.mem_singleton_self x)⟩
  let L : EuclideanSpace ℝ F →L[ℝ] ℝ :=
    ((ContinuousLinearMap.proj ie).comp (EuclideanSpace.equiv F ℝ).toContinuousLinearMap) -
      ((ContinuousLinearMap.proj ix).comp (EuclideanSpace.equiv F ℝ).toContinuousLinearMap)
  have hLaw_diff : HasGaussianLaw (fun ω ↦ T e ω - T x ω) P := by
    convert hLaw_Φ.map L using 1
    ext ω
    simp [L, Φ, ie, ix]
  have hint0 : ∫ ω, (T e ω - T x ω) ∂P = 0 := by
    rw [integral_sub ((hT.memLp_two e).integrable one_le_two)
        ((hT.memLp_two x).integrable one_le_two),
      hT.integral_eq_zero e, hT.integral_eq_zero x, sub_zero]
  have hdiff_meas : Measurable (fun ω ↦ T e ω - T x ω) := (hT.measurable e).sub (hT.measurable x)
  have hvar_eq : Var[fun ω ↦ T e ω - T x ω; P] = canonicalMetric P T e x ^ 2 := by
    rw [variance_eq_integral hdiff_meas.aemeasurable, hint0]
    simp [canonicalMetric_sq]
  set v : ℝ≥0 := Var[fun ω ↦ T e ω - T x ω; P].toNNReal
  have hv_ne : v ≠ 0 := by
    rw [← pos_iff_ne_zero, Real.toNNReal_pos, hvar_eq]
    exact canonicalMetric_sq_pos_of_orthogonal hT hC horth
  have hmap : P.map (fun ω ↦ T e ω - T x ω) = gaussianReal 0 v := by
    simpa [hint0] using hLaw_diff.map_eq_gaussianReal
  have hmeas_lt : MeasurableSet {t : ℝ | |t| < 1} :=
    (isOpen_lt continuous_abs continuous_const).measurableSet
  have hprob_eq : P.real {ω | |T e ω - T x ω| < 1} =
      (gaussianReal 0 v).real {t : ℝ | |t| < 1} := by
    rw [← hmap, Measure.real, Measure.real, Measure.map_apply hdiff_meas hmeas_lt]
    rfl
  have hsub : {ω | ballSup T x r ω < 1} ⊆ {ω | |T e ω - T x ω| < 1} :=
    fun ω hω ↦ lt_of_le_of_lt (hle_sup ω) hω
  exact (measureReal_mono hsub).trans_lt (hprob_eq ▸ gaussianReal_abs_lt_one_lt_one hv_ne)

/-! ### 2. Non-Totalized Counterexample to Proposition 3.1(i) on $\varepsilon \in (0, 1)$ -/

/-- On the corrected scale domain $\varepsilon \in (0, 1)$ and $r > 0$, the small-ball rate
function $\psi(r, \varepsilon) = r^2 |\ln \varepsilon| / \varepsilon^2$ is strictly positive. -/
theorem psi_pos_of_mem_Ioo {r ε : ℝ} (hr : 0 < r) (hε : ε ∈ Set.Ioo 0 1) : 0 < psi r ε := by
  rw [psi_eq_mul]
  have hlog_neg : Real.log ε < 0 := Real.log_neg hε.1 hε.2
  have habs_pos : 0 < |Real.log ε| := abs_pos.mpr hlog_neg.ne
  exact div_pos (mul_pos (sq_pos_of_pos hr) habs_pos) (sq_pos_of_pos hε.1)

/-- Non-totalized counterexample to Proposition 3.1(i) (`\label{prop.weak.SD}`,
`\eqref{eqn.small.ball.lower.bound}`): even when $\varepsilon$ is restricted to the non-totalized
interval $(0, 1)$ where $\psi(r, \varepsilon) > 0$, for every isotropic spherical Gaussian field
satisfying `IsotropicSphericalGaussianField P T C` and `HasCriticalPowerSpectrum C` and every
$x \in \mathbb{S}^2$, no constant $A_1 > 0$ satisfies
$\exp(-A_1 \psi(r, \varepsilon)) \le \mathbb{P}(M_r(x) < \varepsilon)$ uniformly over all
$\varepsilon \in (0, 1)$ and $r > \varepsilon$ (taking $r = 2$ and $\varepsilon \to 1^-$). -/
theorem counterexample_prop_weak_SD_Ioo_of_critical
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C)
    (hC : HasCriticalPowerSpectrum C) (x : Sphere2) :
    ¬ ∃ A₁ : ℝ, 0 < A₁ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ r > ε,
      Real.exp (-A₁ * psi r ε) ≤ P.real {ω | ballSup T x r ω < ε} := by
  rintro ⟨A₁, hA₁, h⟩
  let p : ℝ := P.real {ω | ballSup T x 2 ω < 1}
  have hp_nonneg : 0 ≤ p := measureReal_nonneg
  have hp_lt_one : p < 1 :=
    critical_ballSup_prob_lt_one hT hC x (by linarith [Real.pi_lt_four] : Real.pi / 2 < 2)
  let q : ℝ := (1 + p) / 2
  have hq_pos : 0 < q := by dsimp [q]; linarith
  have hp_lt_q : p < q := by dsimp [q]; linarith
  have hq_lt_one : q < 1 := by dsimp [q]; linarith
  let η : ℝ := -Real.log q
  have hη_pos : 0 < η := neg_pos.mpr (Real.log_neg hq_pos hq_lt_one)
  let δ : ℝ := min (1 / 2) (η / (32 * A₁))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hη_pos (by positivity))
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_eta : δ ≤ η / (32 * A₁) := min_le_right _ _
  let ε : ℝ := Real.exp (-δ)
  have hε_pos : 0 < ε := Real.exp_pos (-δ)
  have hε_lt_one : ε < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ_pos)
  have hexp_half_lt : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
  have hhalf_lt_exp : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (Real.exp_pos _) (by simpa using hexp_half_lt)
  have hhalf_lt_ε : (1 / 2 : ℝ) < ε :=
    lt_of_lt_of_le hhalf_lt_exp (Real.exp_le_exp.mpr (by linarith))
  have hε_mem : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε_pos, hε_lt_one⟩
  have hbound : Real.exp (-A₁ * psi 2 ε) ≤ P.real {ω | ballSup T x 2 ω < ε} :=
    h ε hε_mem 2 (by linarith)
  have hprob_le : P.real {ω | ballSup T x 2 ω < ε} ≤ p :=
    measureReal_mono fun ω hω ↦ lt_trans hω hε_lt_one
  have habs_log_ε : |Real.log ε| = δ := by
    dsimp [ε]
    rw [Real.log_exp, abs_neg, abs_of_pos hδ_pos]
  have hε_sq_gt : (1 / 4 : ℝ) < ε ^ 2 := by nlinarith
  have hpsi_le : psi 2 ε ≤ η / (2 * A₁) := by
    rw [psi_eq_mul, habs_log_ε]
    calc (2 : ℝ) ^ 2 * δ / ε ^ 2
        ≤ (2 : ℝ) ^ 2 * δ / (1 / 4 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hε_sq_gt.le
      _ = 16 * δ := by ring
      _ ≤ 16 * (η / (32 * A₁)) := mul_le_mul_of_nonneg_left hδ_le_eta (by norm_num)
      _ = η / (2 * A₁) := by field_simp [hA₁.ne']; ring
  have hexp_arg_gt : Real.log q < -A₁ * psi 2 ε := by
    have hmul : A₁ * psi 2 ε ≤ η / 2 := by
      calc A₁ * psi 2 ε ≤ A₁ * (η / (2 * A₁)) := mul_le_mul_of_nonneg_left hpsi_le hA₁.le
        _ = η / 2 := by field_simp [hA₁.ne']
    have hlog_eq : Real.log q = -η := by simp [η]
    linarith
  have hq_lt_exp : q < Real.exp (-A₁ * psi 2 ε) := by
    rw [← Real.exp_log hq_pos]
    exact Real.exp_lt_exp.mpr hexp_arg_gt
  linarith

/-- Existential space-level witness using `exists_critical_isotropicSphericalGaussianField` on
`(CriticalFieldOmega, criticalFieldMeasure)` witnessing both `IsotropicSphericalGaussianField` and
`HasCriticalPowerSpectrum` together with the non-totalized failure of Proposition 3.1(i) on
$\varepsilon \in (0, 1)$. -/
theorem counterexample_prop_weak_SD_exists_critical_space_Ioo (x : Sphere2) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (T : Sphere2 → Ω → ℝ) (C : ℕ → ℝ),
      IsotropicSphericalGaussianField P T C ∧
      HasCriticalPowerSpectrum C ∧
      ¬ ∃ A₁ : ℝ, 0 < A₁ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ r > ε,
        Real.exp (-A₁ * psi r ε) ≤ P.real {ω | ballSup T x r ω < ε} := by
  obtain ⟨Ω, _, P, _, T, C, hT, hC⟩ := exists_critical_isotropicSphericalGaussianField
  exact ⟨Ω, inferInstance, P, inferInstance, T, C, hT, hC,
    counterexample_prop_weak_SD_Ioo_of_critical hT hC x⟩

/-! ### 3. Counterexample to Theorem 2.4 for Unrestricted Radius $r > 0$ -/

/-- Counterexample to the unrestricted radius $r > 0$ in Theorem 2.4 (`\label{thm.main.new}`,
`\eqref{eqn.small.deviations}`): for any process $T : \mathbb{S}^2 \to \Omega \to \mathbb{R}$,
any center $x \in \mathbb{S}^2$, and any constant $p > 0$, the small-deviation limit
$\lim_{\varepsilon \to 0^+} -\varepsilon^2 |\ln \varepsilon|^{-1}
\ln \mathbb{P}(M_r(x) < \varepsilon)$ cannot equal $r^2 p^2$ for all $r > 0$, because
$M_{\pi + 1}(x) = M_{\pi + 2}(x)$ identically on $\mathbb{S}^2$. -/
theorem counterexample_thm_main_new_unrestricted_radius
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : Sphere2 → Ω → ℝ) (x : Sphere2) {p : ℝ} (hp : 0 < p) :
    ¬ ∀ r : ℝ, 0 < r →
      Filter.Tendsto
        (fun ε : ℝ ↦ -ε ^ 2 * |Real.log ε|⁻¹ * Real.log (P.real {ω | ballSup T x r ω < ε}))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (r ^ 2 * p ^ 2)) := by
  intro h
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hr₁_pos : 0 < Real.pi + 1 := by linarith
  have hr₂_pos : 0 < Real.pi + 2 := by linarith
  have hr₁_gt_pi : Real.pi < Real.pi + 1 := by linarith
  have hr₂_gt_pi : Real.pi < Real.pi + 2 := by linarith
  have hsup_eq : ballSup T x (Real.pi + 1) = ballSup T x (Real.pi + 2) := by
    ext ω
    rw [ballSup_eq_of_pi_lt T x hr₁_gt_pi ω, ballSup_eq_of_pi_lt T x hr₂_gt_pi ω]
  have hfun_eq :
      (fun ε : ℝ ↦
        -ε ^ 2 * |Real.log ε|⁻¹ * Real.log (P.real {ω | ballSup T x (Real.pi + 1) ω < ε})) =
      (fun ε : ℝ ↦
        -ε ^ 2 * |Real.log ε|⁻¹ * Real.log (P.real {ω | ballSup T x (Real.pi + 2) ω < ε})) := by
    rw [hsup_eq]
  have hlim₁ := h (Real.pi + 1) hr₁_pos
  have hlim₂ := h (Real.pi + 2) hr₂_pos
  rw [hfun_eq] at hlim₁
  have hlim_eq : (Real.pi + 1) ^ 2 * p ^ 2 = (Real.pi + 2) ^ 2 * p ^ 2 :=
    tendsto_nhds_unique hlim₁ hlim₂
  have hdiff : (2 * Real.pi + 3) * p ^ 2 = 0 := by linarith
  have hpos : 0 < (2 * Real.pi + 3) * p ^ 2 :=
    mul_pos (by linarith) (sq_pos_of_pos hp)
  linarith

/-- Specialization of `counterexample_thm_main_new_unrestricted_radius` under the standing
hypotheses `IsotropicSphericalGaussianField P T C` and `HasCriticalPowerSpectrum C`. -/
theorem counterexample_thm_main_new_unrestricted_radius_of_critical
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (_hT : IsotropicSphericalGaussianField P T C)
    (_hC : HasCriticalPowerSpectrum C) (x : Sphere2) {p : ℝ} (hp : 0 < p) :
    ¬ ∀ r : ℝ, 0 < r →
      Filter.Tendsto
        (fun ε : ℝ ↦ -ε ^ 2 * |Real.log ε|⁻¹ * Real.log (P.real {ω | ballSup T x r ω < ε}))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (r ^ 2 * p ^ 2)) :=
  counterexample_thm_main_new_unrestricted_radius P T x hp

end Papers.arxiv_2508_08562
