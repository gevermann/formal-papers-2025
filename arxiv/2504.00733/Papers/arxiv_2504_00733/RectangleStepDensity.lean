module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Bardina, Salim Boukfal, "Weak
   convergence of stochastic integrals", arXiv:2504.00733, https://arxiv.org/abs/2504.00733v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00733.Defs
public import Papers.arxiv_2504_00733.Tightness

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Analytic $L^p$ Bounds and Rectangle Step-Function Density on $[0, T]$

Supporting analytic estimates and density of linear combinations of half-open rectangle
indicators in $L^p([0, T])$ for Section 3 of Xavier Bardina and
Salim Boukfal, *Weak convergence of stochastic integrals* (`arXiv:2504.00733`):

1. **$L^p$ and increment integral identities**: box containment, restricted set integrals,
   rectangular increment representation
   $\Delta_s X(t) = \int_{[0, T]} \mathbf{1}_{(s, t]} g\,\theta$,
   and $L^1$ convergence of $|f_n|^p - |f|^p$ when $f_n \to f$ in $L^p([0, T])$ with $p \ge 2$
   (`rectIncrement_kernel_integral_eq`, `tendsto_integral_abs_rpow_sub_rpow`).
2. **Density of half-open rectangle step functions in $L^p([0, T])$**: the linear span
   `rectStepSubmodule` of indicators $\mathbf{1}_{(s, t]}$ ($0 \le s \le t \le T$) is dense in
   $L^p([0, T])$ for every $1 \le p < \infty$ (`dense_rectStepSubmodule`).

## Main declarations

* `Papers.arxiv_2504_00733.rectIncrement_kernel_integral_eq`:
  Rectangular increment of an indefinite kernel integral over $(s, t]$.
* `Papers.arxiv_2504_00733.tendsto_integral_abs_rpow_sub_rpow`:
  Convergence $\int_{[0, T]} ||f_n|^p - |f|^p|\, du \to 0$ from $f_n \to f$ in $L^p([0, T])$.
* `Papers.arxiv_2504_00733.rectStepSubmodule`,
  `Papers.arxiv_2504_00733.dense_rectStepSubmodule`:
  Density of half-open rectangle step functions in $L^p([0, T])$ (using `two_le_ofReal_two_mul`
  for $L^{2q} \hookrightarrow L^2$ embeddings).

## Source correspondence

* `weak_convergence_integrals.tex` (`arXiv:2504.00733`):
  * Section 3, proof of Theorem 3.1 (lines 271–314): `rectIncrement_kernel_integral_eq`,
    `tendsto_integral_abs_rpow_sub_rpow`, `rectStepSubmodule`, `dense_rectStepSubmodule`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace ContinuousMap

namespace Papers.arxiv_2504_00733

/-! ### 1. Analytic Helpers: Power Difference Bound, $L^p$ Bounds, and Box Geometry -/

section AnalyticHelpers

/-- For $q \ge 1$, $2 \le \mathrm{ENNReal.ofReal}(2q)$. -/
theorem two_le_ofReal_two_mul {q : ℝ} (hq : 1 ≤ q) :
    (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * q) := by
  rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal (by linarith)

/-- For $0 \le s$ and $t \le T$, the half-open rectangle $(s, t]$ lies in $[0, T]$. -/
theorem openClosedRect_subset_paramBox {d : ℕ} {T s t : Fin d → ℝ}
    (hs : 0 ≤ s) (htT : t ≤ T) : openClosedRect s t ⊆ paramBox T := fun _ hu ↦
  ⟨fun i ↦ (hs i).trans ((mem_openClosedRect_iff.mp hu) i).1.le,
    fun i ↦ ((mem_openClosedRect_iff.mp hu) i).2.trans (htT i)⟩

/-- Integrating the indicator of a measurable subset $s \subseteq [0, T]$ over $[0, T]$ equals
integrating over $s$. -/
theorem setIntegral_indicator_subset {d : ℕ} {T : Fin d → ℝ} {s : Set (Fin d → ℝ)}
    (hs : MeasurableSet s) (hsub : s ⊆ paramBox T) (g : (Fin d → ℝ) → ℝ) :
    ∫ u in paramBox T, s.indicator g u = ∫ u in s, g u := by
  rw [← MeasureTheory.integral_indicator (measurableSet_paramBox T),
    ← MeasureTheory.integral_indicator hs]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  by_cases huT : u ∈ paramBox T
  · rw [Set.indicator_of_mem huT]
  · rw [Set.indicator_of_notMem huT, Set.indicator_of_notMem fun h ↦ huT (hsub h)]

/-- For $p > 0$ and $g \in L^p([0, T])$, $|g|^p$ is integrable on $[0, T]$. -/
theorem integrable_abs_rpow_of_memLp {d : ℕ} {T : Fin d → ℝ} {p : ℝ} (hp : 0 < p)
    {g : (Fin d → ℝ) → ℝ} (hg : MemLp g (ENNReal.ofReal p) (boxMeasure T)) :
    Integrable (fun u ↦ |g u| ^ p) (boxMeasure T) := by
  simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using
    hg.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

/-- Uniform $L^p$ norm upper bound for a sequence converging to $f$ in $L^p$. -/
theorem eLpNorm_toReal_bddAbove_of_sub_tendsto {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} (hp1 : 1 ≤ p) {f : α → ℝ} (hf : MemLp f p μ)
    {fn : ℕ → α → ℝ} (hfn : ∀ n, MemLp (fn n) p μ)
    (hfn_tendsto : Tendsto (fun n ↦ eLpNorm (fn n - f) p μ) atTop (𝓝 0)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, (eLpNorm (fn n) p μ).toReal ≤ B := by
  obtain ⟨M₀, hM₀⟩ := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hfn_tendsto).bddAbove_range
  refine ⟨max M₀ 0 + (eLpNorm f p μ).toReal, by positivity, fun n ↦ ?_⟩
  have h_le : eLpNorm (fn n) p μ ≤ eLpNorm (fn n - f) p μ + eLpNorm f p μ := by
    simpa [sub_add_cancel] using eLpNorm_add_le (μ := μ) (f := fn n - f) (g := f) hp1
  have hto := ((ENNReal.toReal_le_toReal (hfn n).eLpNorm_ne_top
    (ENNReal.add_ne_top.mpr ⟨((hfn n).sub hf).eLpNorm_ne_top, hf.eLpNorm_ne_top⟩)).mpr
    h_le).trans_eq (ENNReal.toReal_add ((hfn n).sub hf).eLpNorm_ne_top hf.eLpNorm_ne_top)
  linarith [hto, (hM₀ ⟨n, rfl⟩ : (eLpNorm (fn n - f) p μ).toReal ≤ M₀).trans (le_max_left M₀ 0)]

/-- Rectangular increment identity $\Delta_s Y(t) = \int_{[0, T]} \mathbf{1}_{(s, t]} g\,\theta$
when $Y(x) = \int_{[0, x]} g(u)\,\theta(u)\,du$ on $[0, T]$. -/
theorem rectIncrement_kernel_integral_eq {d : ℕ} {T s t : Fin d → ℝ} (hT : 0 ≤ T)
    (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) {Y : C(paramBox T, ℝ)} {g θ : (Fin d → ℝ) → ℝ}
    (hY : ∀ x : paramBox T, Y x = ∫ u in Set.Icc (0 : Fin d → ℝ) x.1, g u * θ u)
    (hθ_int : IntegrableOn (fun u ↦ g u * θ u) (paramBox T) volume) :
    rectIncrement (extendBox hT Y) s t =
      ∫ u in paramBox T, ((openClosedRect s t).indicator g) u * θ u := by
  have hc : rectIncrement (extendBox hT Y) s t =
      rectIncrement (fun x ↦ ∫ u in Set.Icc (0 : Fin d → ℝ) x, g u * θ u) s t := by
    simp only [rectIncrement_def]; refine Finset.sum_congr rfl fun J _ ↦ ?_
    have hmem : rectCorner s t J ∈ paramBox T :=
      ⟨hs.trans (rectCorner_mem_Icc hst J).1, (rectCorner_mem_Icc hst J).2.trans htT⟩
    rw [extendBox_coe hT Y ⟨rectCorner s t J, hmem⟩]
    exact congrArg ((-1 : ℝ) ^ J.card * ·) (hY ⟨rectCorner s t J, hmem⟩)
  rw [hc, rectIncrement_integral_Icc hs hst htT hθ_int,
    show (fun u ↦ (openClosedRect s t).indicator g u * θ u) =
      (openClosedRect s t).indicator (fun u ↦ g u * θ u) by
      ext u; by_cases hu : u ∈ openClosedRect s t <;> simp [hu],
    setIntegral_indicator_subset (measurableSet_openClosedRect s t)
      (openClosedRect_subset_paramBox hs htT)]

/-- Almost-everywhere pointwise evaluation of a finite sum in $L^p$. -/
theorem coeFn_finset_sum_lp {α β : Type*} [MeasurableSpace β] {μ : Measure β}
    {p : ℝ≥0∞} (S : Finset α) (f : α → Lp ℝ p μ) :
    (⇑(∑ k ∈ S, f k)) =ᵐ[μ] fun u ↦ ∑ k ∈ S, f k u := by
  classical
  induction S using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℝ p μ] with u hu; simpa using hu
  | insert a s ha ih =>
    filter_upwards [ih, Lp.coeFn_add (f a) (∑ x ∈ s, f x)] with u hu hadd
    rw [Finset.sum_insert ha, hadd, Pi.add_apply, hu, Finset.sum_insert ha]

/-- Almost-everywhere pointwise evaluation of a finite linear combination of indicator functions in
$L^p([0, T])$. -/
theorem coeFn_finset_smul_indicatorConstLp {d : ℕ} {T : Fin d → ℝ} {p : ℝ≥0∞}
    {α : Type*} [Countable α] (S : Finset α) (c : α → ℝ) (A : α → Set (Fin d → ℝ))
    (hA : ∀ k, MeasurableSet (A k)) :
    (⇑(∑ k ∈ S, c k • indicatorConstLp p (hA k) (measure_ne_top (boxMeasure T) _) (1 : ℝ)))
      =ᵐ[boxMeasure T] fun u ↦ ∑ k ∈ S, c k * (A k).indicator (fun _ ↦ (1 : ℝ)) u := by
  have hall : ∀ᵐ u ∂(boxMeasure T), ∀ k : α,
      (c k • indicatorConstLp p (hA k) (measure_ne_top (boxMeasure T) _) (1 : ℝ)) u =
        c k * (A k).indicator (fun _ ↦ (1 : ℝ)) u := by
    rw [ae_all_iff]; intro k
    filter_upwards [Lp.coeFn_smul (c k)
        (indicatorConstLp p (hA k) (measure_ne_top (boxMeasure T) _) (1 : ℝ)),
      indicatorConstLp_coeFn (p := p) (μ := boxMeasure T)
        (hs := hA k) (hμs := measure_ne_top (boxMeasure T) _) (c := (1 : ℝ))] with u h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  filter_upwards [coeFn_finset_sum_lp S
    (fun k ↦ c k • indicatorConstLp p (hA k) (measure_ne_top (boxMeasure T) _) (1 : ℝ)), hall]
    with u hs ha; rw [hs]; exact Finset.sum_congr rfl fun k _ ↦ ha k

/-- Inclusion–exclusion identity in $L^2([0, T])$ expressing $\mathbf{1}_{(a, b]}$ as an
alternating sum of box indicators $\mathbf{1}_{[0, c(a, b, J)]}$. -/
theorem sum_rectCorner_boxIndicatorLp {d : ℕ} {T a b : Fin d → ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ∑ Jc : Finset (Fin d), ((-1 : ℝ) ^ Jc.card) • boxIndicatorLp T (rectCorner a b Jc) =
      indicatorConstLp 2 (measurableSet_openClosedRect a b) (measure_ne_top _ _) (1 : ℝ) := by
  rw [Lp.ext_iff]
  have hall : ∀ᵐ u ∂(boxMeasure T), ∀ Jc : Finset (Fin d),
      (((-1 : ℝ) ^ Jc.card) • boxIndicatorLp T (rectCorner a b Jc)) u = (-1 : ℝ) ^ Jc.card *
        (Set.Icc (0 : Fin d → ℝ) (rectCorner a b Jc)).indicator (fun _ ↦ (1 : ℝ)) u := by
    rw [ae_all_iff]; intro Jc
    filter_upwards [Lp.coeFn_smul ((-1 : ℝ) ^ Jc.card) (boxIndicatorLp T (rectCorner a b Jc)),
      coeFn_boxIndicatorLp T (rectCorner a b Jc)] with u h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  filter_upwards [coeFn_finset_sum_lp (Finset.univ : Finset (Finset (Fin d)))
      (fun Jc ↦ ((-1 : ℝ) ^ Jc.card) • boxIndicatorLp T (rectCorner a b Jc)), hall,
    indicatorConstLp_coeFn (p := 2) (μ := boxMeasure T)
      (hs := measurableSet_openClosedRect a b) (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
    ae_restrict_mem (measurableSet_paramBox T)] with u h1 h2 h3 huT
  rw [h1, h3]; simp_rw [h2]; exact sum_rectCorner_indicator_Icc ha hab huT.1

private lemma abs_rpow_sub_rpow_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    |a ^ p - b ^ p| ≤ p * (max a b) ^ (p - 1) * |a - b| := by
  have hlt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
      |x ^ p - y ^ p| ≤ p * (max x y) ^ (p - 1) * |x - y| := by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ ↦ z ^ p)
      (fun z ↦ p * z ^ (p - 1)) hxy (Real.continuous_rpow_const (by linarith)).continuousOn
      (fun c hc ↦ Real.hasDerivAt_rpow_const (Or.inl (hx.trans_lt hc.1).ne'))
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hx hxy.le (by linarith))),
      abs_sub_comm, abs_of_pos (sub_pos.mpr hxy), (div_eq_iff (sub_pos.mpr hxy).ne').mp hslope.symm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hx.trans hc.1.le) (hc.2.le.trans (le_max_right x y)) (by linarith))
      (by linarith)) (sub_pos.mpr hxy).le
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hlt ha hab
  · simp
  · rw [abs_sub_comm, max_comm, abs_sub_comm a b]; exact hlt hb hba

/-- Relation $(\int |g|^p)^{1/p} = (\mathrm{eLpNorm}\; g\; p).toReal$ on `boxMeasure T`. -/
theorem rpow_integral_toReal_eq_eLpNorm {d : ℕ} {T : Fin d → ℝ} {p : ℝ} (hp : 0 < p)
    {g : (Fin d → ℝ) → ℝ} (hg : MemLp g (ENNReal.ofReal p) (boxMeasure T)) :
    (∫ u, |g u| ^ p ∂(boxMeasure T)) ^ (1 / p) =
      (eLpNorm g (ENNReal.ofReal p) (boxMeasure T)).toReal := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
      hg.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (integrable_abs_rpow_of_memLp hp hg).aestronglyMeasurable,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hp.le]
  congr 2; refine lintegral_congr fun u ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]

/-- If $p \ge 2$ and $f_n \to f$ in $L^p([0, T])$, then
$\int_{[0, T]} ||f_n(u)|^p - |f(u)|^p|\, du \to 0$ as $n \to \infty$. -/
theorem tendsto_integral_abs_rpow_sub_rpow {d : ℕ} {T : Fin d → ℝ} {p : ℝ} (hp : 2 ≤ p)
    {f : (Fin d → ℝ) → ℝ} (hf : MemLp f (ENNReal.ofReal p) (boxMeasure T))
    {fn : ℕ → (Fin d → ℝ) → ℝ} (hfn : ∀ n, MemLp (fn n) (ENNReal.ofReal p) (boxMeasure T))
    (hfn_tendsto : Tendsto (fun n ↦ eLpNorm (fn n - f) (ENNReal.ofReal p) (boxMeasure T))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ u in paramBox T, |(|fn n u| ^ p - |f u| ^ p)|) atTop (𝓝 0) := by
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr (by linarith)
  have hconj := Real.HolderConjugate.conjExponent (show 1 < p by linarith)
  obtain ⟨B, _, hB⟩ := eLpNorm_toReal_bddAbove_of_sub_tendsto hp_enn hf hfn hfn_tendsto
  let M_maj : ℝ := p * (B + (eLpNorm f (ENNReal.ofReal p) (boxMeasure T)).toReal) ^ (p - 1)
  have hstep (n : ℕ) : ∫ u in paramBox T, |(|fn n u| ^ p - |f u| ^ p)| ≤
      M_maj * (eLpNorm (fn n - f) (ENNReal.ofReal p) (boxMeasure T)).toReal := by
    let h_max : (Fin d → ℝ) → ℝ := fun u ↦ max |fn n u| |f u|
    have hh_mem : MemLp h_max (ENNReal.ofReal p) (boxMeasure T) :=
      MemLp.mono' ((hfn n).norm.add hf.norm)
        ((hfn n).norm.aestronglyMeasurable.sup hf.norm.aestronglyMeasurable) (.of_forall fun u ↦ by
          rw [Real.norm_of_nonneg (le_max_of_le_left (abs_nonneg _)), Pi.add_apply]
          exact max_le (le_add_of_nonneg_right (abs_nonneg _))
            (le_add_of_nonneg_left (abs_nonneg _)))
    have hh_norm_le : (eLpNorm h_max (ENNReal.ofReal p) (boxMeasure T)).toReal ≤
        B + (eLpNorm f (ENNReal.ofReal p) (boxMeasure T)).toReal := by
      have h1 : eLpNorm h_max (ENNReal.ofReal p) (boxMeasure T) ≤
          eLpNorm (fn n) (ENNReal.ofReal p) (boxMeasure T) +
            eLpNorm f (ENNReal.ofReal p) (boxMeasure T) := by
        rw [← eLpNorm_norm (fn n) (hfn n).aestronglyMeasurable,
          ← eLpNorm_norm f hf.aestronglyMeasurable]
        refine (eLpNorm_mono_ae hh_mem.aestronglyMeasurable (.of_forall fun u ↦ ?_)).trans
          (eLpNorm_add_le hp_enn)
        simp only [Pi.add_apply, Real.norm_eq_abs,
          abs_of_nonneg (show 0 ≤ h_max u from le_max_of_le_left (abs_nonneg _)),
          abs_of_nonneg (add_nonneg (abs_nonneg (fn n u)) (abs_nonneg (f u)))]
        exact max_le (le_add_of_nonneg_right (abs_nonneg _))
          (le_add_of_nonneg_left (abs_nonneg _))
      linarith [((ENNReal.toReal_le_toReal hh_mem.eLpNorm_ne_top
        (ENNReal.add_ne_top.mpr ⟨(hfn n).eLpNorm_ne_top, hf.eLpNorm_ne_top⟩)).mpr h1).trans_eq
        (ENNReal.toReal_add (hfn n).eLpNorm_ne_top hf.eLpNorm_ne_top), hB n]
    have hpow_mem :
        MemLp (fun u ↦ |h_max u| ^ (p - 1)) (ENNReal.ofReal (p / (p - 1))) (boxMeasure T) := by
      have hpow_meas : AEStronglyMeasurable (fun u ↦ |h_max u| ^ (p - 1)) (boxMeasure T) :=
        ((Real.continuous_rpow_const (by linarith)).comp continuous_abs).comp_aestronglyMeasurable
          hh_mem.aestronglyMeasurable
      rw [← integrable_norm_rpow_iff hpow_meas
        (ENNReal.ofReal_pos.mpr (div_pos (by linarith) (by linarith))).ne' ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (div_nonneg (by linarith) (by linarith))]
      convert integrable_abs_rpow_of_memLp (by linarith) hh_mem using 2 with u
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _)]
      congr 1; field_simp; exact div_self (by linarith)
    have hq_eq : p.conjExponent = p / (p - 1) := rfl
    have h_holder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj
      (.of_forall fun _ ↦ abs_nonneg _) (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      ((hfn n).sub hf).norm hpow_mem
    have h_int_lhs : Integrable (fun u ↦ |(|fn n u| ^ p - |f u| ^ p)|) (boxMeasure T) :=
      ((integrable_abs_rpow_of_memLp (by linarith) (hfn n)).add
        (integrable_abs_rpow_of_memLp (by linarith) hf)).mono'
        (continuous_abs.comp_aestronglyMeasurable
          ((((Real.continuous_rpow_const (by linarith)).comp
              continuous_abs).comp_aestronglyMeasurable (hfn n).aestronglyMeasurable).sub
            (((Real.continuous_rpow_const (by linarith)).comp
              continuous_abs).comp_aestronglyMeasurable hf.aestronglyMeasurable)))
        (.of_forall fun u ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _), Pi.add_apply]
          exact (abs_sub _ _).trans_eq (by
            rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
              abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]))
    have h_int_rhs : Integrable (fun u ↦ p * (|fn n u - f u| * |h_max u| ^ (p - 1)))
        (boxMeasure T) := by
      refine ((integrable_abs_rpow_of_memLp (by linarith) ((hfn n).sub hf)).add
        ((integrable_abs_rpow_of_memLp (by linarith) hh_mem).const_mul (p - 1))).mono'
        ((((hfn n).sub hf).norm.aestronglyMeasurable.mul hpow_mem.aestronglyMeasurable).const_mul p)
        (.of_forall fun u ↦ ?_)
      have hy := Real.young_inequality_of_nonneg (abs_nonneg (fn n u - f u))
        (Real.rpow_nonneg (abs_nonneg (h_max u)) (p - 1)) hconj
      rw [hq_eq] at hy
      rw [show (|h_max u| ^ (p - 1)) ^ (p / (p - 1)) = |h_max u| ^ p by
        rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; field_simp
        exact div_self (by linarith)] at hy
      have hy' := mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ p)
      rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]; simp only [Pi.sub_apply]
      linarith [mul_div_cancel₀ (|fn n u - f u| ^ p) (by linarith : p ≠ 0),
        show p * (|h_max u| ^ p / (p / (p - 1))) = (p - 1) * |h_max u| ^ p by field_simp]
    have h_mono : ∫ u in paramBox T, |(|fn n u| ^ p - |f u| ^ p)| ≤
        p * ∫ u in paramBox T, |fn n u - f u| * |h_max u| ^ (p - 1) := by
      change ∫ u, _ ∂(boxMeasure T) ≤ p * ∫ u, _ ∂(boxMeasure T)
      rw [← integral_const_mul]; refine integral_mono h_int_lhs h_int_rhs fun u ↦ ?_
      have hmax0 : 0 ≤ h_max u := le_max_of_le_left (abs_nonneg _)
      rw [abs_of_nonneg hmax0]
      calc |(|fn n u| ^ p - |f u| ^ p)| ≤ p * h_max u ^ (p - 1) * |(|fn n u| - |f u|)| :=
            abs_rpow_sub_rpow_le (abs_nonneg (fn n u)) (abs_nonneg (f u)) (by linarith)
        _ ≤ p * (|fn n u - f u| * h_max u ^ (p - 1)) := by
            nlinarith [abs_abs_sub_abs_le_abs_sub (fn n u) (f u),
              mul_nonneg (by linarith : 0 ≤ p) (Real.rpow_nonneg hmax0 (p - 1))]
    rw [hq_eq, rpow_integral_toReal_eq_eLpNorm (by linarith) ((hfn n).sub hf),
      show (∫ u, (|h_max u| ^ (p - 1)) ^ (p / (p - 1)) ∂(boxMeasure T)) ^ (1 / (p / (p - 1))) =
        ((eLpNorm h_max (ENNReal.ofReal p) (boxMeasure T)).toReal) ^ (p - 1) by
        rw [show (fun u ↦ (|h_max u| ^ (p - 1)) ^ (p / (p - 1))) = fun u ↦ |h_max u| ^ p by
            ext u; rw [← Real.rpow_mul (abs_nonneg _)]; congr 1
            field_simp; exact div_self (by linarith),
          show 1 / (p / (p - 1)) = (1 / p) * (p - 1) by field_simp,
          Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          rpow_integral_toReal_eq_eLpNorm (by linarith) hh_mem]] at h_holder
    have hpow_r := Real.rpow_le_rpow ENNReal.toReal_nonneg hh_norm_le (by linarith : 0 ≤ p - 1)
    simp only [Pi.sub_apply] at h_holder
    change ∫ u, _ ∂(boxMeasure T) ≤ p * ∫ u, _ ∂(boxMeasure T) at h_mono
    change ∫ u, _ ∂(boxMeasure T) ≤ _
    calc ∫ u, |(|fn n u| ^ p - |f u| ^ p)| ∂(boxMeasure T)
        ≤ p * ∫ u, |fn n u - f u| * |h_max u| ^ (p - 1) ∂(boxMeasure T) := h_mono
      _ ≤ p * ((eLpNorm (fn n - f) (ENNReal.ofReal p) (boxMeasure T)).toReal *
            (eLpNorm h_max (ENNReal.ofReal p) (boxMeasure T)).toReal ^ (p - 1)) :=
          mul_le_mul_of_nonneg_left h_holder (by linarith)
      _ ≤ p * ((eLpNorm (fn n - f) (ENNReal.ofReal p) (boxMeasure T)).toReal *
            (B + (eLpNorm f (ENNReal.ofReal p) (boxMeasure T)).toReal) ^ (p - 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpow_r ENNReal.toReal_nonneg) (by linarith)
      _ = M_maj * (eLpNorm (fn n - f) (ENNReal.ofReal p) (boxMeasure T)).toReal := by
          dsimp only [M_maj]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n ↦ M_maj * (eLpNorm (fn n - f) (ENNReal.ofReal p) (boxMeasure T)).toReal)
    (by simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hfn_tendsto).const_mul M_maj)
    (fun n ↦ setIntegral_nonneg (measurableSet_paramBox T) fun _ _ ↦ abs_nonneg _) hstep

/-- Every coordinate hyperplane $\{u \in \mathbb{R}^d \mid u_i = x\}$ has Lebesgue measure $0$. -/
theorem volume_hyperplane_eq_zero {d : ℕ} (i : Fin d) (x : ℝ) :
    (volume : Measure (Fin d → ℝ)) {u : Fin d → ℝ | u i = x} = 0 := by
  rw [show {u : Fin d → ℝ | u i = x} =
      Set.univ.pi (Function.update (fun _ : Fin d ↦ (Set.univ : Set ℝ)) i {x}) by
    ext u; simp only [mem_ofPred_eq, Set.mem_pi]
    refine ⟨fun h j _ ↦ ?_, fun h ↦ by simpa using h i (mem_univ i)⟩
    by_cases hji : j = i
    · subst hji; simp [h]
    · simp [hji]]
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) _ = 0
  rw [Measure.pi_pi]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

private lemma boxMeasure_compl_openClosedRect_zero_eq_zero {d : ℕ} (T : Fin d → ℝ) :
    boxMeasure T (openClosedRect (0 : Fin d → ℝ) T)ᶜ = 0 := by
  rw [boxMeasure_def, Measure.restrict_apply_eq_zero
    (measurableSet_openClosedRect (0 : Fin d → ℝ) T).compl.nullMeasurableSet]
  refine measure_mono_null (fun u ⟨hnot, hu_box⟩ ↦ ?_)
    (measure_iUnion_null fun i ↦ volume_hyperplane_eq_zero i 0)
  rw [mem_compl_iff, mem_openClosedRect_iff, not_forall] at hnot; obtain ⟨i, hi⟩ := hnot
  exact mem_iUnion.mpr ⟨i, le_antisymm (not_lt.mp fun hpos ↦ hi ⟨hpos, hu_box.2 i⟩) (hu_box.1 i)⟩

end AnalyticHelpers

/-! ### 2. Density of Half-Open Rectangle Step Functions in $L^p([0, T])$ -/

section RectangleStepDensity

/-- The linear subspace of $L^p([0, T])$ spanned by indicator functions $\mathbf{1}_{(s, t]}$ of
half-open rectangles with $0 \le s \le t \le T$. -/
def rectStepSubmodule {d : ℕ} (T : Fin d → ℝ) (p : ℝ≥0∞) :
    Submodule ℝ (Lp ℝ p (boxMeasure T)) :=
  Submodule.span ℝ {g : Lp ℝ p (boxMeasure T) | ∃ (s t : Fin d → ℝ), 0 ≤ s ∧ s ≤ t ∧ t ≤ T ∧
    g = indicatorConstLp p (measurableSet_openClosedRect s t) (measure_ne_top _ _) (1 : ℝ)}

/-- Half-open rectangle step functions are dense in $L^p([0, T])$ for every $0 \le T$ and
$1 \le p < \infty$. -/
theorem dense_rectStepSubmodule {d : ℕ} {T : Fin d → ℝ} (hT : 0 ≤ T)
    {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)] (hp_ne_top : p ≠ ∞) :
    Dense (rectStepSubmodule T p : Set (Lp ℝ p (boxMeasure T))) := by
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le hp1.out).ne'
  let D := rectStepSubmodule T p
  let ind {A : Set (Fin d → ℝ)} (hA : MeasurableSet A) : Lp ℝ p (boxMeasure T) :=
    indicatorConstLp p hA (measure_ne_top (boxMeasure T) _) (1 : ℝ)
  have ind_coe {A : Set (Fin d → ℝ)} (hA : MeasurableSet A) :
      ⇑(ind hA) =ᵐ[boxMeasure T] A.indicator (fun _ ↦ (1 : ℝ)) :=
    indicatorConstLp_coeFn (p := p) (μ := boxMeasure T)
      (hs := hA) (hμs := measure_ne_top (boxMeasure T) _) (c := (1 : ℝ))
  have ind_eq_of_ae {A B : Set (Fin d → ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B)
      (hae : ∀ᵐ u ∂(boxMeasure T), u ∈ A ↔ u ∈ B) : ind hA = ind hB := by
    apply Lp.ext; filter_upwards [ind_coe hA, ind_coe hB, hae] with u h1 h2 hu
    rw [h1, h2]; by_cases huA : u ∈ A
    · rw [Set.indicator_of_mem huA, Set.indicator_of_mem (hu.mp huA)]
    · rw [Set.indicator_of_notMem huA, Set.indicator_of_notMem (mt hu.mpr huA)]
  have htop : D.topologicalClosure = ⊤ := by
    rw [eq_top_iff]; intro g _
    have hsub : Set.range ((↑) : Lp.simpleFunc ℝ p (boxMeasure T) → Lp ℝ p (boxMeasure T)) ⊆
        (D.topologicalClosure : Set (Lp ℝ p (boxMeasure T))) := by
      rintro _ ⟨sf, rfl⟩; change (sf : Lp ℝ p (boxMeasure T)) ∈ D.topologicalClosure
      induction sf using Lp.simpleFunc.induction hp_ne_zero hp_ne_top with
      | @indicatorConst c A hA hμA =>
        have hmem_ind : ind hA ∈ D.topologicalClosure := by
          let 𝒞 : Set (Set (Fin d → ℝ)) :=
            {B | ∃ (s t : Fin d → ℝ), 0 ≤ s ∧ s ≤ t ∧ t ≤ T ∧ B = openClosedRect s t}
          have h𝒞_pi : IsPiSystem 𝒞 := by
            rintro _ ⟨s₁, t₁, hs₁, hst₁, ht₁T, rfl⟩ _ ⟨s₂, t₂, hs₂, hst₂, ht₂T, rfl⟩ _
            by_cases hvalid : ∀ i : Fin d, max (s₁ i) (s₂ i) ≤ min (t₁ i) (t₂ i)
            · refine ⟨fun i ↦ max (s₁ i) (s₂ i), fun i ↦ min (t₁ i) (t₂ i),
                fun i ↦ le_max_of_le_left (hs₁ i), hvalid,
                fun i ↦ (min_le_left _ _).trans (ht₁T i), ?_⟩
              ext u; simp only [mem_inter_iff, mem_openClosedRect_iff, max_lt_iff, le_min_iff]
              exact ⟨fun h i ↦ ⟨⟨(h.1 i).1, (h.2 i).1⟩, ⟨(h.1 i).2, (h.2 i).2⟩⟩,
                fun h ↦ ⟨fun i ↦ ⟨(h i).1.1, (h i).2.1⟩, fun i ↦ ⟨(h i).1.2, (h i).2.2⟩⟩⟩
            · push Not at hvalid; obtain ⟨i₀, hi₀⟩ := hvalid
              refine ⟨0, 0, le_rfl, le_rfl, hT, ?_⟩
              ext u; simp only [mem_inter_iff, mem_openClosedRect_iff, Pi.zero_apply]
              refine ⟨fun ⟨h1, h2⟩ ↦ False.elim ?_, fun h ↦ False.elim (by have := h i₀; linarith)⟩
              have := h1 i₀; have := h2 i₀
              rcases max_choice (s₁ i₀) (s₂ i₀) with hm1 | hm1 <;>
                rcases min_choice (t₁ i₀) (t₂ i₀) with hm2 | hm2 <;> linarith
          have h_gen (B : Set (Fin d → ℝ))
              (hB_gen : MeasurableSet[MeasurableSpace.generateFrom 𝒞] B) :
              ∃ hB : MeasurableSet B, ind hB ∈ D.topologicalClosure := by
            refine MeasurableSpace.induction_on_inter
              (C := fun B (_ : MeasurableSet[MeasurableSpace.generateFrom 𝒞] B) ↦
                ∃ hB₀ : MeasurableSet B, ind hB₀ ∈ D.topologicalClosure)
              rfl h𝒞_pi ?_ ?_ ?_ ?_ B hB_gen
            · refine ⟨MeasurableSet.empty, ?_⟩; convert D.topologicalClosure.zero_mem using 1
              apply Lp.ext; filter_upwards [ind_coe MeasurableSet.empty,
                Lp.coeFn_zero ℝ p (boxMeasure T)] with u h1 h2; rw [h1, h2]; simp
            · rintro _ ⟨s, t, hs, hst, htT, rfl⟩
              exact ⟨measurableSet_openClosedRect s t,
                D.le_topologicalClosure (Submodule.subset_span ⟨s, t, hs, hst, htT, rfl⟩)⟩
            · rintro B _ ⟨hB₀, hB_mem⟩; refine ⟨hB₀.compl, ?_⟩
              have huniv : ind MeasurableSet.univ ∈ D.topologicalClosure := by
                rw [ind_eq_of_ae MeasurableSet.univ (measurableSet_openClosedRect (0 : Fin d → ℝ) T)
                  (Filter.Eventually.mono
                    (compl_mem_ae_iff.mpr (boxMeasure_compl_openClosedRect_zero_eq_zero T))
                    fun _ hu ↦ ⟨fun _ ↦ not_not.mp hu, fun _ ↦ mem_univ _⟩)]
                exact D.le_topologicalClosure
                  (Submodule.subset_span ⟨0, T, le_rfl, hT, le_rfl, rfl⟩)
              have hcompl_eq : ind hB₀.compl = ind MeasurableSet.univ - ind hB₀ := by
                apply Lp.ext; filter_upwards [ind_coe hB₀.compl,
                  Lp.coeFn_sub (ind MeasurableSet.univ) (ind hB₀),
                  ind_coe MeasurableSet.univ, ind_coe hB₀] with u h1 hsub h2 h3
                rw [h1, hsub, Pi.sub_apply, h2, h3]; by_cases huB : u ∈ B <;> simp [huB]
              rw [hcompl_eq]; exact D.topologicalClosure.sub_mem huniv hB_mem
            · intro f hf_disj _ ih; choose hf_meas hf_mem using ih
              refine ⟨MeasurableSet.iUnion hf_meas, ?_⟩
              let S_n (N : ℕ) : Lp ℝ p (boxMeasure T) := ∑ k ∈ Finset.range N, ind (hf_meas k)
              have hSn_ae (N : ℕ) : ⇑(S_n N) =ᵐ[boxMeasure T]
                  (⋃ k ∈ Finset.range N, f k).indicator (fun _ ↦ (1 : ℝ)) := by
                induction N with
                | zero =>
                  filter_upwards [Lp.coeFn_zero ℝ p (boxMeasure T)] with u hu; simpa [S_n] using hu
                | succ N ihN =>
                  filter_upwards [ihN, Lp.coeFn_add (S_n N) (ind (hf_meas N)),
                    ind_coe (hf_meas N)] with u huN hadd hu_last
                  rw [show S_n (N + 1) = S_n N + ind (hf_meas N) by
                      simp [S_n, Finset.sum_range_succ],
                    hadd, Pi.add_apply, huN, hu_last,
                    show (⋃ k ∈ Finset.range (N + 1), f k) = (⋃ k ∈ Finset.range N, f k) ∪ f N by
                      ext x; simp [Finset.mem_range, le_iff_lt_or_eq, or_comm],
                    Set.indicator_union_of_disjoint (by
                      simp only [Set.disjoint_iUnion_left, Finset.mem_range]
                      exact fun k hkN ↦ hf_disj hkN.ne)]
              have hSn_tendsto : Tendsto S_n atTop (𝓝 (ind (MeasurableSet.iUnion hf_meas))) := by
                rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
                have hp_toReal_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hp_ne_top
                have heLp_eq (N : ℕ) :
                    eLpNorm (⇑(S_n N) - ⇑(ind (MeasurableSet.iUnion hf_meas))) p (boxMeasure T) =
                      boxMeasure T (⋃ k ≥ N, f k) ^ (1 / p.toReal) := by
                  have hsplit : (⋃ k, f k) = (⋃ k ∈ Finset.range N, f k) ∪ (⋃ k ≥ N, f k) := by
                    ext x; simp only [mem_iUnion, mem_union, Finset.mem_range]
                    refine ⟨fun ⟨k, hk⟩ ↦ ?_, by rintro (⟨k, _, hk⟩ | ⟨k, _, hk⟩) <;> exact ⟨k, hk⟩⟩
                    by_cases h : k < N
                    · exact Or.inl ⟨k, h, hk⟩
                    · exact Or.inr ⟨k, not_lt.mp h, hk⟩
                  have hdisj_tail : Disjoint (⋃ k ∈ Finset.range N, f k) (⋃ k ≥ N, f k) := by
                    simp only [Set.disjoint_iUnion_left, Set.disjoint_iUnion_right,
                      Finset.mem_range]
                    exact fun k₁ hk₁ k₂ hk₂ ↦ hf_disj (by omega)
                  have hdiff_ae : (⇑(S_n N) - ⇑(ind (MeasurableSet.iUnion hf_meas)))
                      =ᵐ[boxMeasure T] -((⋃ k ≥ N, f k).indicator (fun _ ↦ (1 : ℝ))) := by
                    filter_upwards [hSn_ae N,
                      ind_coe (MeasurableSet.iUnion hf_meas)] with u huN hlim
                    rw [Pi.sub_apply, huN, hlim, hsplit,
                      Set.indicator_union_of_disjoint hdisj_tail, Pi.neg_apply]; ring
                  rw [eLpNorm_congr_ae hdiff_ae, eLpNorm_neg, eLpNorm_indicator_const
                    (MeasurableSet.biUnion (Set.to_countable _) fun k _ ↦
                      hf_meas k).nullMeasurableSet hp_ne_zero hp_ne_top]; simp
                simp_rw [heLp_eq]
                have hcomp :=
                  ((by fun_prop : Continuous fun x : ℝ≥0∞ ↦ x ^ (1 / p.toReal)).tendsto 0).comp
                    (tendsto_measure_biUnion_Ici_zero_of_pairwise_disjoint (μ := boxMeasure T)
                      (fun k ↦ (hf_meas k).nullMeasurableSet) hf_disj)
                rwa [ENNReal.zero_rpow_of_pos (by positivity : 0 < 1 / p.toReal)] at hcomp
              exact D.isClosed_topologicalClosure.mem_of_tendsto hSn_tendsto
                (Eventually.of_forall fun N ↦ sum_mem fun k _ ↦ hf_mem k)
          let U : Set (Fin d → ℝ) := openClosedRect (0 : Fin d → ℝ) T
          have hU_gen : MeasurableSet[MeasurableSpace.generateFrom 𝒞] U :=
            MeasurableSpace.measurableSet_generateFrom ⟨0, T, le_rfl, hT, le_rfl, rfl⟩
          let ℳ₀ : MeasurableSpace (Fin d → ℝ) :=
            { MeasurableSet' := fun B ↦ MeasurableSet[MeasurableSpace.generateFrom 𝒞] (B ∩ U)
              measurableSet_empty := by simp
              measurableSet_compl := fun B hB ↦ by
                rw [show Bᶜ ∩ U = U \ (B ∩ U) by ext x; simp [and_comm]]; exact hU_gen.diff hB
              measurableSet_iUnion := fun f hf ↦ by
                rw [show (⋃ n, f n) ∩ U = ⋃ n, (f n ∩ U) by ext x; simp]
                exact MeasurableSet.iUnion hf }
          have h_borel_le : MeasurableSpace.pi ≤ ℳ₀ := by
            refine iSup_le fun i ↦ ?_
            rw [MeasurableSpace.comap_le_iff_le_map, BorelSpace.measurable_eq (α := ℝ),
              borel_eq_generateFrom_Ioc ℝ]
            refine MeasurableSpace.generateFrom_le ?_; rintro _ ⟨a, b, hab, rfl⟩
            change MeasurableSet[MeasurableSpace.generateFrom 𝒞]
              (((fun u : Fin d → ℝ ↦ u i) ⁻¹' Set.Ioc a b) ∩ U)
            by_cases hvalid : max a 0 ≤ min b (T i)
            · have heq : ((fun u : Fin d → ℝ ↦ u i) ⁻¹' Set.Ioc a b) ∩ U =
                  openClosedRect (Function.update (0 : Fin d → ℝ) i (max a 0))
                    (Function.update T i (min b (T i))) := by
                ext u; simp only [mem_preimage, mem_Ioc, U, mem_inter_iff, mem_openClosedRect_iff]
                refine ⟨fun ⟨⟨ha_u, hu_b⟩, huU⟩ j ↦ ?_, fun h ↦ ?_⟩
                · by_cases hji : j = i
                  · subst hji; simp only [Function.update_self]
                    exact ⟨max_lt ha_u (huU j).1, le_min hu_b (huU j).2⟩
                  · simp only [Function.update_of_ne hji, Pi.zero_apply]; exact huU j
                · have hi := h i; simp only [Function.update_self, max_lt_iff, le_min_iff] at hi
                  refine ⟨⟨hi.1.1, hi.2.1⟩, fun j ↦ ?_⟩
                  by_cases hji : j = i
                  · subst hji; exact ⟨hi.1.2, hi.2.2⟩
                  · simpa [Function.update_of_ne hji] using h j
              rw [heq]; refine MeasurableSpace.measurableSet_generateFrom
                ⟨Function.update (0 : Fin d → ℝ) i (max a 0),
                  Function.update T i (min b (T i)),
                  fun j ↦ by by_cases hji : j = i <;> simp [hji],
                  by intro j; by_cases hji : j = i
                     · subst hji; simpa using hvalid
                     · simp only [Function.update_of_ne hji]; exact hT j,
                  fun j ↦ by by_cases hji : j = i <;> simp [hji], rfl⟩
            · push Not at hvalid
              have heq : ((fun u : Fin d → ℝ ↦ u i) ⁻¹' Set.Ioc a b) ∩ U =
                  openClosedRect (0 : Fin d → ℝ) 0 := by
                ext u; simp only [mem_preimage, mem_Ioc, U, mem_inter_iff, mem_openClosedRect_iff,
                  Pi.zero_apply]
                refine ⟨fun ⟨⟨ha_u, hu_b⟩, huU⟩ ↦ False.elim ?_,
                  fun h ↦ False.elim (by have := h i; linarith)⟩
                have := max_lt ha_u (huU i).1; have := le_min hu_b (huU i).2; linarith
              rw [heq]
              exact MeasurableSpace.measurableSet_generateFrom ⟨0, 0, le_rfl, le_rfl, hT, rfl⟩
          obtain ⟨hAU_meas, hAU_mem⟩ := h_gen (A ∩ U) (h_borel_le A hA)
          rwa [ind_eq_of_ae hA hAU_meas (Filter.Eventually.mono
            (compl_mem_ae_iff.mpr (boxMeasure_compl_openClosedRect_zero_eq_zero T))
            fun _ hu ↦ ⟨fun h ↦ ⟨h, not_not.mp hu⟩, fun h ↦ h.1⟩)]
        rw [Lp.simpleFunc.coe_indicatorConst]
        have hsmul : indicatorConstLp p hA hμA.ne c = c • ind hA := by
          apply Lp.ext; filter_upwards [indicatorConstLp_coeFn (p := p) (μ := boxMeasure T)
              (hs := hA) (hμs := hμA.ne) (c := c),
            Lp.coeFn_smul c (ind hA), ind_coe hA] with u h1 h2 h3
          rw [h1, h2, Pi.smul_apply, h3]; by_cases huA : u ∈ A <;> simp [huA]
        rw [hsmul]; exact D.topologicalClosure.smul_mem c hmem_ind
      | add hf hg _ hfP hgP => convert D.topologicalClosure.add_mem hfP hgP using 1
    exact D.isClosed_topologicalClosure.closure_subset_iff.mpr hsub
      ((Lp.simpleFunc.denseRange hp_ne_top) g)
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, htop]; rfl

end RectangleStepDensity

end Papers.arxiv_2504_00733
