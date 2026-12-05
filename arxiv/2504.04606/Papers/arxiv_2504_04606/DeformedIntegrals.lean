module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio Cesar Jaramillo Quiceno, Plamen
   Neytchev Nechev, "On the Deformed Algebras Applications to Quantum Physics", arXiv:2504.04606
   (v1), https://arxiv.org/abs/2504.04606v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.Symmetric
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Deformed Integrals and Tempered Distributions (Section 5 & Figure 1)

Formalization of Section 5 (`\section{Deformed integrals}`, L130–180) and Figure 1
(, `grafica.png`) of `arXiv:2504.04606v1` under standard Lean
axioms:

1. **Symmetric one-sided Jackson integral as a point-measure distribution (L134–139)**:
   Complex-valued one-sided symmetric Jackson integral `symmBaseJacksonC` on `𝓢(ℝ, ℂ)`,
   bounded and Schwartz-space convergence (`summable_symmBaseJacksonC_of_bounded`,
   `summable_symmBaseJacksonIntegral_schwartz`), finite countable Dirac sum `symmBaseMeasure`,
   temperate growth (`symmBaseMeasure_hasTemperateGrowth`), and tempered-distribution identity
   `symmBaseMeasure_toTemperedDistribution_apply`.
2. **Half-line integral erratum (L140–145) and bilateral improper distribution (L167–174)**:
   Bilateral positive-ray sum `symmHalfLineJacksonIntegral` and `symmHalfLineJacksonC`, the
   erratum disproof `literal_halfLine_integral_misses_neg_indices`, rapid-decay convergence on
   `𝓢(ℝ, ℂ)` (`symmHalfLineJacksonIntegral_summable_schwartz`,
   `symmImproperJacksonIntegral_summable_schwartz`), the infinite bilateral point measure
   `symmImproperMeasure` of temperate growth (exponent `k = 2`), its tempered-distribution
   representation `symmImproperMeasure_toTemperedDistribution_apply`, and the reflection identity
   `symmIntervalJacksonIntegral_neg_left`.
3. **Interval integral (`\eqref{integral}`, L146–148) & Figure 1 (`grafica.png`, L150–166)**:
   Smooth Schwartz counterexample pair `fig1G` ($e^{-x^2}$) and `fig1F` ($10^5 x^{30} e^{-x^2}$)
   for $q = 1/2$, $a = 3/4$, $b = 1$, proving `fig1G_strictAntiOn`, `fig1F_strictMonoOn`,
   `fig1G_lt_fig1F_on_Icc`, `fig1_intervalJackson_lt`, and the impossibility theorem
   `not_exists_posMeasure_intervalJackson` showing that no positive Borel measure on $\mathbb{R}$
   represents the interval Jackson integral $\int_{3/4}^1 \cdot\,d_{1/2} x$.
4. **Lattice equivalence classes (L175–180)**:
   The bilateral lattice `symmJacksonLattice`, congruence of improper Jackson integrals on the
   lattice (`symmImproperJacksonIntegral_eq_of_eqOn_lattice`,
   `symmImproperJacksonC_eq_of_eqOn_lattice`), and distinct Schwartz functions agreeing everywhere
   on the lattice (`exists_ne_schwartz_eqOn_lattice`).

## Source correspondence and errata

* L135 & L141 write `\delta_{2n+1}(f)` where $\delta_{b q^{2n+1}}(f) = f(b q^{2n+1})$ is meant
  (and L135 repeats the same expression on both sides).
* L141 writes $\sum_{n=0}^{\infty} q^{2n+1} f(q^{2n+1})$ for $\int_0^\infty f(x)\,d_q x$,
  omitting negative subscripts $n < 0$ (which sample $q^{2n+1} > 1$, cf. L144, L170, L176, L236).
  `literal_halfLine_integral_misses_neg_indices` refutes the literal $n \ge 0$ formula for every
  $q \in (0, 1)$.
* L165 asserts no point measure represents $\int_a^b \cdot\,d_q x$;
  `not_exists_posMeasure_intervalJackson` proves that no positive Borel measure on $\mathbb{R}$
  (in particular none supported on $[a, b]$) represents $\int_{3/4}^1 \cdot\,d_{1/2} x$ on
  `𝓢(ℝ, ℝ)`.
-/

public section

namespace Papers.arxiv_2504_04606

open MeasureTheory SchwartzMap
open scoped ENNReal NNReal Topology ContDiff

/-! ### 1. Symmetric one-sided Jackson integral as a point-measure distribution -/

section BaseDistribution

/-- Complex-valued symmetric one-sided Jackson integral
$b(q^{-1} - q)\sum_{n=0}^{\infty} q^{2n+1} f(b q^{2n+1})$ for `f : ℝ → ℂ` and `q, b : ℝ`. -/
noncomputable def symmBaseJacksonC (q : ℝ) (f : ℝ → ℂ) (b : ℝ) : ℂ :=
  ((b * (q⁻¹ - q) : ℝ) : ℂ) *
    ∑' n : ℕ, ((q ^ (2 * n + 1) : ℝ) : ℂ) * f (b * q ^ (2 * n + 1))

/-- Defining formula for `symmBaseJacksonC`. -/
theorem symmBaseJacksonC_def (q : ℝ) (f : ℝ → ℂ) (b : ℝ) :
    symmBaseJacksonC q f b =
      ((b * (q⁻¹ - q) : ℝ) : ℂ) *
        ∑' n : ℕ, ((q ^ (2 * n + 1) : ℝ) : ℂ) * f (b * q ^ (2 * n + 1)) := by
  rw [symmBaseJacksonC]

/-- Compatibility between `symmBaseJacksonC` on real-valued functions and
`QCalculus.symmBaseJacksonIntegral`. -/
theorem symmBaseJacksonC_ofReal (q : ℝ) (f : ℝ → ℝ) (b : ℝ) :
    symmBaseJacksonC q (fun x ↦ (f x : ℂ)) b =
      ((QCalculus.symmBaseJacksonIntegral q f b : ℝ) : ℂ) := by
  simp only [symmBaseJacksonC_def, QCalculus.symmBaseJacksonIntegral_def, Complex.ofReal_mul,
    Complex.ofReal_tsum]

/-- Summability of the complex symmetric one-sided Jackson series whenever `‖q‖ < 1` and `f` is
bounded along `{b q^{2n+1} : n ∈ ℕ}`. -/
theorem summable_symmBaseJacksonC_of_bounded {q : ℝ} (hq : ‖q‖ < 1) (f : ℝ → ℂ) (b : ℝ) {M : ℝ}
    (hM : ∀ n : ℕ, ‖f (b * q ^ (2 * n + 1))‖ ≤ M) :
    Summable fun n : ℕ ↦ ((q ^ (2 * n + 1) : ℝ) : ℂ) * f (b * q ^ (2 * n + 1)) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hq2 : ‖q‖ ^ 2 < 1 := by nlinarith [norm_nonneg q]
  have hgeom : Summable fun n : ℕ ↦ (M * ‖q‖) * (‖q‖ ^ 2) ^ n :=
    (summable_geometric_of_lt_one (sq_nonneg ‖q‖) hq2).mul_left (M * ‖q‖)
  refine Summable.of_norm_bounded hgeom fun n ↦ ?_
  rw [norm_mul, Complex.norm_real, norm_pow, pow_add, pow_mul, pow_one]
  calc
    (‖q‖ ^ 2) ^ n * ‖q‖ * ‖f (b * q ^ (2 * n + 1))‖
      ≤ (‖q‖ ^ 2) ^ n * ‖q‖ * M := by gcongr; exact hM n
    _ = M * ‖q‖ * (‖q‖ ^ 2) ^ n := by ring

/-- Summability of the symmetric one-sided Jackson series for any complex Schwartz function
`f : 𝓢(ℝ, ℂ)` when `0 < q < 1`. -/
theorem summable_symmBaseJacksonIntegral_schwartz {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (f : 𝓢(ℝ, ℂ)) (b : ℝ) :
    Summable fun n : ℕ ↦ ((q ^ (2 * n + 1) : ℝ) : ℂ) * f (b * q ^ (2 * n + 1)) := by
  have hq : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hq0] using hq1
  exact summable_symmBaseJacksonC_of_bounded hq f b (M := SchwartzMap.seminorm ℝ 0 0 f)
    fun n ↦ f.norm_le_seminorm ℝ _

/-- Summability of the symmetric one-sided Jackson series for any real Schwartz function
`f : 𝓢(ℝ, ℝ)` when `0 < q < 1`. -/
theorem summable_symmBaseJacksonIntegral_schwartz_real {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (f : 𝓢(ℝ, ℝ)) (b : ℝ) :
    Summable fun n : ℕ ↦ q ^ (2 * n + 1) * f (b * q ^ (2 * n + 1)) := by
  have hq : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hq0] using hq1
  exact QCalculus.summable_symmBaseJacksonIntegral_of_bounded hq f b
    (M := SchwartzMap.seminorm ℝ 0 0 f) fun n ↦ f.norm_le_seminorm ℝ _

/-- Point-measure realization $\sum_{n=0}^{\infty} q^{2n+1} \delta_{b q^{2n+1}}$ on $\mathbb{R}$
for `q, b : ℝ`. -/
noncomputable def symmBaseMeasure (q b : ℝ) : Measure ℝ :=
  Measure.sum fun n : ℕ ↦
    ENNReal.ofReal (q ^ (2 * n + 1)) • Measure.dirac (b * q ^ (2 * n + 1))

/-- Defining formula for `symmBaseMeasure`. -/
theorem symmBaseMeasure_def (q b : ℝ) :
    symmBaseMeasure q b =
      Measure.sum fun n : ℕ ↦
        ENNReal.ofReal (q ^ (2 * n + 1)) • Measure.dirac (b * q ^ (2 * n + 1)) := by
  rw [symmBaseMeasure]

/-- For $0 \le q < 1$, `symmBaseMeasure q b` is a finite Borel measure on $\mathbb{R}$. -/
theorem symmBaseMeasure_isFiniteMeasure {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (b : ℝ) :
    IsFiniteMeasure (symmBaseMeasure q b) := by
  refine ⟨?_⟩
  rw [symmBaseMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  have hq2 : q ^ 2 < 1 := by nlinarith
  have hsum : Summable fun n : ℕ ↦ q ^ (2 * n + 1) :=
    ((summable_geometric_of_lt_one (sq_nonneg q) hq2).mul_left q).congr fun n ↦ by
      rw [pow_add, pow_mul, pow_one]; ring
  simpa [Measure.dirac_apply' _ MeasurableSet.univ] using hsum.tsum_ofReal_lt_top

/-- For $0 \le q < 1$, `symmBaseMeasure q b` has temperate growth. -/
theorem symmBaseMeasure_hasTemperateGrowth {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (b : ℝ) :
    (symmBaseMeasure q b).HasTemperateGrowth := by
  have := symmBaseMeasure_isFiniteMeasure hq0 hq1 b
  infer_instance

/-- Acting on any Schwartz function `f : 𝓢(ℝ, ℂ)`, the scaled tempered distribution associated to
`symmBaseMeasure q b` evaluates to `symmBaseJacksonC q f b`. -/
theorem symmBaseMeasure_toTemperedDistribution_apply {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (b : ℝ)
    [hμ : (symmBaseMeasure q b).HasTemperateGrowth] (f : 𝓢(ℝ, ℂ)) :
    (((b * (q⁻¹ - q) : ℝ) : ℂ) • (symmBaseMeasure q b).toTemperedDistribution) f =
      symmBaseJacksonC q f b := by
  rw [smul_apply, Measure.toTemperedDistribution_apply (μ := symmBaseMeasure q b),
    symmBaseMeasure_def, symmBaseJacksonC_def]
  have hq2 : q ^ 2 < 1 := by nlinarith
  have hgeom : Summable fun n : ℕ ↦ (SchwartzMap.seminorm ℝ 0 0 f * q) * (q ^ 2) ^ n :=
    (summable_geometric_of_lt_one (sq_nonneg q) hq2).mul_left (SchwartzMap.seminorm ℝ 0 0 f * q)
  have hsum_norm :
      Summable fun n : ℕ ↦
        (ENNReal.ofReal (q ^ (2 * n + 1))).toReal * ‖f (b * q ^ (2 * n + 1))‖ := by
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
      (fun n ↦ ?_) hgeom
    rw [ENNReal.toReal_ofReal (pow_nonneg hq0 _)]
    nth_rw 1 [pow_add, pow_mul, pow_one]
    calc
      (q ^ 2) ^ n * q * ‖f (b * q ^ (2 * n + 1))‖
        ≤ (q ^ 2) ^ n * q * SchwartzMap.seminorm ℝ 0 0 f := by
          gcongr; exact f.norm_le_seminorm ℝ _
      _ = SchwartzMap.seminorm ℝ 0 0 f * q * (q ^ 2) ^ n := by ring
  rw [integral_sum_dirac_eq_tsum (fun _ ↦ ENNReal.ofReal_ne_top) hsum_norm, smul_eq_mul]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [ENNReal.toReal_ofReal (pow_nonneg hq0 _), Complex.real_smul]

/-- Tempered distribution $b(q^{-1}-q) \sum_{n=0}^{\infty} q^{2n+1} \delta_{b q^{2n+1}}$
on $\mathcal{S}(\mathbb{R}, \mathbb{C})$ for $0 \le q < 1$. -/
noncomputable def symmBaseDistribution {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (b : ℝ) :
    𝓢'(ℝ, ℂ) :=
  ((b * (q⁻¹ - q) : ℝ) : ℂ) •
    @Measure.toTemperedDistribution ℝ _ _ _ _ _ (symmBaseMeasure q b)
      (symmBaseMeasure_hasTemperateGrowth hq0 hq1 b)

/-- Defining formula for `symmBaseDistribution`. -/
theorem symmBaseDistribution_def {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (b : ℝ) :
    symmBaseDistribution hq0 hq1 b =
      ((b * (q⁻¹ - q) : ℝ) : ℂ) •
        @Measure.toTemperedDistribution ℝ _ _ _ _ _ (symmBaseMeasure q b)
          (symmBaseMeasure_hasTemperateGrowth hq0 hq1 b) := by
  rw [symmBaseDistribution]

/-- Evaluation of `symmBaseDistribution` on `f : 𝓢(ℝ, ℂ)` equals `symmBaseJacksonC q f b`. -/
@[simp]
theorem symmBaseDistribution_apply {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (b : ℝ)
    (f : 𝓢(ℝ, ℂ)) :
    symmBaseDistribution hq0 hq1 b f = symmBaseJacksonC q f b := by
  rw [symmBaseDistribution_def]
  exact symmBaseMeasure_toTemperedDistribution_apply hq0 hq1 b
    (hμ := symmBaseMeasure_hasTemperateGrowth hq0 hq1 b) f

end BaseDistribution

/-! ### 2. Half-line integral erratum & bilateral improper tempered distribution -/

section HalfAndFullLine

/-- Bilateral positive-ray symmetric Jackson integral
$(q^{-1} - q) \sum_{n \in \mathbb{Z}} q^{2n+1} f(q^{2n+1})$ over $(0, \infty)$. -/
noncomputable def symmHalfLineJacksonIntegral (q : ℝ) (f : ℝ → ℝ) : ℝ :=
  (q⁻¹ - q) * ∑' n : ℤ, q ^ (2 * n + 1) * f (q ^ (2 * n + 1))

/-- Defining formula for `symmHalfLineJacksonIntegral`. -/
theorem symmHalfLineJacksonIntegral_def (q : ℝ) (f : ℝ → ℝ) :
    symmHalfLineJacksonIntegral q f =
      (q⁻¹ - q) * ∑' n : ℤ, q ^ (2 * n + 1) * f (q ^ (2 * n + 1)) := by
  rw [symmHalfLineJacksonIntegral]

/-- Complex-valued bilateral positive-ray symmetric Jackson integral
$(q^{-1} - q) \sum_{n \in \mathbb{Z}} q^{2n+1} f(q^{2n+1})$ for `f : ℝ → ℂ`. -/
noncomputable def symmHalfLineJacksonC (q : ℝ) (f : ℝ → ℂ) : ℂ :=
  ((q⁻¹ - q : ℝ) : ℂ) * ∑' n : ℤ, ((q ^ (2 * n + 1) : ℝ) : ℂ) * f (q ^ (2 * n + 1))

/-- Defining formula for `symmHalfLineJacksonC`. -/
theorem symmHalfLineJacksonC_def (q : ℝ) (f : ℝ → ℂ) :
    symmHalfLineJacksonC q f =
      ((q⁻¹ - q : ℝ) : ℂ) * ∑' n : ℤ, ((q ^ (2 * n + 1) : ℝ) : ℂ) * f (q ^ (2 * n + 1)) := by
  rw [symmHalfLineJacksonC]

/-- Compatibility between `symmHalfLineJacksonC` and `symmHalfLineJacksonIntegral`. -/
theorem symmHalfLineJacksonC_ofReal (q : ℝ) (f : ℝ → ℝ) :
    symmHalfLineJacksonC q (fun x ↦ (f x : ℂ)) = (symmHalfLineJacksonIntegral q f : ℂ) := by
  simp only [symmHalfLineJacksonC_def, symmHalfLineJacksonIntegral_def, Complex.ofReal_mul,
    Complex.ofReal_tsum]

/-- Complex-valued bilateral improper symmetric Jackson integral
$(q^{-1} - q)\bigl(\sum_{n \in \mathbb{Z}} q^{2n+1} f(-q^{2n+1}) +
\sum_{n \in \mathbb{Z}} q^{2n+1} f(q^{2n+1})\bigr)$ for `f : ℝ → ℂ`. -/
noncomputable def symmImproperJacksonC (q : ℝ) (f : ℝ → ℂ) : ℂ :=
  ((q⁻¹ - q : ℝ) : ℂ) *
    ((∑' n : ℤ, ((q ^ (2 * n + 1) : ℝ) : ℂ) * f (-(q ^ (2 * n + 1)))) +
      ∑' n : ℤ, ((q ^ (2 * n + 1) : ℝ) : ℂ) * f (q ^ (2 * n + 1)))

/-- Defining formula for `symmImproperJacksonC`. -/
theorem symmImproperJacksonC_def (q : ℝ) (f : ℝ → ℂ) :
    symmImproperJacksonC q f =
      ((q⁻¹ - q : ℝ) : ℂ) *
        ((∑' n : ℤ, ((q ^ (2 * n + 1) : ℝ) : ℂ) * f (-(q ^ (2 * n + 1)))) +
          ∑' n : ℤ, ((q ^ (2 * n + 1) : ℝ) : ℂ) * f (q ^ (2 * n + 1))) := by
  rw [symmImproperJacksonC]

/-- Compatibility between `symmImproperJacksonC` on real-valued functions and
`QCalculus.symmImproperJacksonIntegral`. -/
theorem symmImproperJacksonC_ofReal (q : ℝ) (f : ℝ → ℝ) :
    symmImproperJacksonC q (fun x ↦ (f x : ℂ)) =
      ((QCalculus.symmImproperJacksonIntegral q f : ℝ) : ℂ) := by
  simp only [symmImproperJacksonC_def, QCalculus.symmImproperJacksonIntegral_def,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_tsum]

/-- Erratum disproof: for every $q \in (0, 1)$, the literal nonnegative-index half-line formula
`QCalculus.symmBaseJacksonIntegral q φ 1` misses negative subscripts $n < 0$ (which sample
$q^{2n+1} > 1$): there exists a compactly supported smooth Schwartz function $\varphi \in
\mathcal{S}(\mathbb{R}, \mathbb{R})$ supported in $(1, \infty)$ such that the literal $n \ge 0$
sum vanishes identically while the full positive-ray sum `symmHalfLineJacksonIntegral q φ` equals
$(q^{-1} - q) q^{-1} > 0$. -/
theorem literal_halfLine_integral_misses_neg_indices {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ φ : 𝓢(ℝ, ℝ),
      QCalculus.symmBaseJacksonIntegral q φ 1 = 0 ∧
        symmHalfLineJacksonIntegral q φ = (q⁻¹ - q) * q⁻¹ ∧
        0 < symmHalfLineJacksonIntegral q φ := by
  have hqinv : 1 < q⁻¹ := (one_lt_inv₀ hq0).mpr hq1
  obtain ⟨g, hg_tsupp, hg_comp, hg_cd, -, hg_val⟩ := exists_contDiff_tsupport_subset
    (n := (⊤ : ℕ∞)) (Metric.ball_mem_nhds q⁻¹ (sub_pos.mpr hqinv))
  let φ : 𝓢(ℝ, ℝ) := hg_comp.toSchwartzMap hg_cd
  have hφ_out : ∀ x : ℝ, x ∉ Metric.ball q⁻¹ (q⁻¹ - 1) → φ x = 0 := fun x hx ↦ by
    have hxg : x ∉ Function.support g := fun h ↦ hx (hg_tsupp (subset_tsupport g h))
    simpa [φ] using Function.notMem_support.mp hxg
  have hφ_lt_one : ∀ x : ℝ, x < 1 → φ x = 0 := fun x hx ↦ hφ_out x <| by
    rw [Metric.mem_ball, Real.dist_eq, not_lt, abs_of_neg (by linarith)]; linarith
  have hbase : QCalculus.symmBaseJacksonIntegral q φ 1 = 0 := by
    rw [QCalculus.symmBaseJacksonIntegral_def]
    have hzero : ∀ n : ℕ, φ (1 * q ^ (2 * n + 1)) = 0 := fun n ↦
      hφ_lt_one _ (by linarith [pow_le_of_le_one hq0.le hq1.le (by omega : 2 * n + 1 ≠ 0)])
    rw [tsum_congr fun n ↦ by rw [hzero n, mul_zero], tsum_zero, mul_zero]
  have hhalf : symmHalfLineJacksonIntegral q φ = (q⁻¹ - q) * q⁻¹ := by
    rw [symmHalfLineJacksonIntegral_def]
    have hsingle :
        (∑' n : ℤ, q ^ (2 * n + 1) * φ (q ^ (2 * n + 1))) =
          q ^ (2 * (-1 : ℤ) + 1) * φ (q ^ (2 * (-1 : ℤ) + 1)) := by
      refine tsum_eq_single (-1 : ℤ) fun n hn ↦ ?_
      rcases le_or_gt 0 n with hn0 | hn_neg
      · lift n to ℕ using hn0
        have hpow_le : q ^ (2 * n + 1) ≤ q := pow_le_of_le_one hq0.le hq1.le (by omega)
        rw [show q ^ (2 * (n : ℤ) + 1) = q ^ (2 * n + 1) by norm_cast,
          hφ_lt_one _ (lt_of_le_of_lt hpow_le hq1), mul_zero]
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, -(2 * n + 1) = (m : ℤ) ∧ 3 ≤ m :=
          ⟨(-(2 * n + 1)).toNat, by omega, by omega⟩
        have hpow_eq : q ^ (2 * n + 1) = (q⁻¹) ^ m := by
          rw [show 2 * n + 1 = -(m : ℤ) by omega, zpow_neg, zpow_natCast, inv_pow]
        have hcube : 2 * q⁻¹ - 1 < (q⁻¹) ^ 3 := by
          have hdiff : 0 < (q⁻¹ - 1) * ((q⁻¹) ^ 2 + q⁻¹ - 1) := by nlinarith
          nlinarith [show (q⁻¹) ^ 3 - (2 * q⁻¹ - 1) = (q⁻¹ - 1) * ((q⁻¹) ^ 2 + q⁻¹ - 1) by ring]
        have hpow3 : (q⁻¹) ^ 3 ≤ (q⁻¹) ^ m := pow_le_pow_right₀ hqinv.le hm.2
        have hfar : q ^ (2 * n + 1) ∉ Metric.ball q⁻¹ (q⁻¹ - 1) := by
          rw [hpow_eq, Metric.mem_ball, Real.dist_eq, not_lt, abs_of_pos (by linarith)]; linarith
        rw [hφ_out _ hfar, mul_zero]
    rw [hsingle, show q ^ (2 * (-1 : ℤ) + 1) = q⁻¹ by simp,
      show φ q⁻¹ = 1 by simpa [φ] using hg_val, mul_one]
  exact ⟨φ, hbase, hhalf, hhalf ▸ mul_pos (sub_pos.mpr (lt_trans hq1 hqinv)) (inv_pos.mpr hq0)⟩

/-- Summability of the signed bilateral complex series $\sum_{n \in \mathbb{Z}} q^{2n+1}
f(s q^{2n+1})$ for $0 < \lVert q \rVert < 1$, $s \ne 0$, and $f : \mathbb{R} \to \mathbb{C}$
satisfying $\lVert f(x) \rVert \le C_0$ and $\lVert x \rVert^2 \lVert f(x) \rVert \le C_2$. -/
theorem summable_symmImproperC_of_norm_bound {q : ℝ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    {f : ℝ → ℂ} {s : ℝ} (hs : s ≠ 0) {C₀ C₂ : ℝ} (hC₀ : ∀ x : ℝ, ‖f x‖ ≤ C₀)
    (hC₂ : ∀ x : ℝ, ‖x‖ ^ 2 * ‖f x‖ ≤ C₂) :
    Summable fun n : ℤ ↦ ((q ^ (2 * n + 1) : ℝ) : ℂ) * f (s * q ^ (2 * n + 1)) := by
  have hC₀' : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0)
  have hC₂' : 0 ≤ C₂ := by simpa using hC₂ 0
  let g : ℂ → ℂ := fun z ↦ if z.im = 0 then f z.re else 0
  have hg₀ : ∀ z : ℂ, ‖g z‖ ≤ C₀ := fun z ↦ by
    dsimp [g]; split_ifs
    · exact hC₀ z.re
    · simpa using hC₀'
  have hg₂ : ∀ z : ℂ, ‖z‖ ^ 2 * ‖g z‖ ≤ C₂ := fun z ↦ by
    dsimp [g]; split_ifs with hz
    · have hzre : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hz)
      have hnorm : ‖z‖ = ‖z.re‖ := by nth_rw 1 [hzre]; exact Complex.norm_real z.re
      rw [hnorm]; exact hC₂ z.re
    · simpa using hC₂'
  have hsum := QCalculus.summable_symmImproper_of_norm_bound
    (q := (q : ℂ)) (by simpa using hq0) (by simpa using hq1)
    (Complex.ofReal_ne_zero.mpr hs) hg₀ hg₂
  refine hsum.congr fun n ↦ ?_
  have harg : (s : ℂ) * (q : ℂ) ^ (2 * n + 1) = ((s * q ^ (2 * n + 1) : ℝ) : ℂ) := by
    simp [Complex.ofReal_mul, Complex.ofReal_zpow]
  rw [harg]
  dsimp [g]
  simp [Complex.ofReal_zpow]

/-- Bilateral positive-ray summability for any Schwartz function `f : 𝓢(ℝ, ℂ)` when
$0 < q < 1$. -/
theorem symmHalfLineJacksonIntegral_summable_schwartz {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (f : 𝓢(ℝ, ℂ)) :
    Summable fun n : ℤ ↦ ((q ^ (2 * n + 1) : ℝ) : ℂ) * f (q ^ (2 * n + 1)) := by
  have hq0' : 0 < ‖q‖ := by simpa [Real.norm_eq_abs, abs_of_pos hq0] using hq0
  have hq1' : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hq0] using hq1
  simpa only [one_mul] using summable_symmImproperC_of_norm_bound hq0' hq1' (s := 1) one_ne_zero
    (fun x ↦ f.norm_le_seminorm ℝ x) (fun x ↦ f.norm_pow_mul_le_seminorm ℝ 2 x)

/-- Full bilateral summability on both rays $\pm q^{2n+1}$ for any Schwartz function
`f : 𝓢(ℝ, ℂ)` when $0 < q < 1$. -/
theorem symmImproperJacksonIntegral_summable_schwartz {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (f : 𝓢(ℝ, ℂ)) :
    (Summable fun n : ℤ ↦ ((q ^ (2 * n + 1) : ℝ) : ℂ) * f (-(q ^ (2 * n + 1)))) ∧
      (Summable fun n : ℤ ↦ ((q ^ (2 * n + 1) : ℝ) : ℂ) * f (q ^ (2 * n + 1))) := by
  have hq0' : 0 < ‖q‖ := by simpa [Real.norm_eq_abs, abs_of_pos hq0] using hq0
  have hq1' : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hq0] using hq1
  refine ⟨?_, symmHalfLineJacksonIntegral_summable_schwartz hq0 hq1 f⟩
  simpa only [neg_one_mul] using summable_symmImproperC_of_norm_bound hq0' hq1' (s := -1)
    (by norm_num) (fun x ↦ f.norm_le_seminorm ℝ x) (fun x ↦ f.norm_pow_mul_le_seminorm ℝ 2 x)

/-- Bilateral point measure $\sum_{n \in \mathbb{Z}} q^{2n+1} (\delta_{-q^{2n+1}} +
\delta_{q^{2n+1}})$ on $\mathbb{R}$. -/
noncomputable def symmImproperMeasure (q : ℝ) : Measure ℝ :=
  Measure.sum fun n : ℤ ↦
    ENNReal.ofReal (q ^ (2 * n + 1)) •
      (Measure.dirac (-(q ^ (2 * n + 1))) + Measure.dirac (q ^ (2 * n + 1)))

/-- Defining formula for `symmImproperMeasure`. -/
theorem symmImproperMeasure_def (q : ℝ) :
    symmImproperMeasure q =
      Measure.sum fun n : ℤ ↦
        ENNReal.ofReal (q ^ (2 * n + 1)) •
          (Measure.dirac (-(q ^ (2 * n + 1))) + Measure.dirac (q ^ (2 * n + 1))) := by
  rw [symmImproperMeasure]

/-- For $0 < q < 1$, `symmImproperMeasure q` has temperate growth (verified with polynomial
decay exponent $k = 2$). -/
theorem symmImproperMeasure_hasTemperateGrowth {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (symmImproperMeasure q).HasTemperateGrowth := by
  refine ⟨⟨2, ?_⟩⟩
  let w : ℝ → ℝ := fun x ↦ (1 + ‖x‖) ^ (-(2 : ℕ) : ℝ)
  have hw_eq : ∀ x : ℝ, w x = ((1 + ‖x‖) ^ 2)⁻¹ := fun x ↦ by
    dsimp [w]; rw [Real.rpow_neg (by positivity)]; norm_num
  have hw_nonneg : ∀ x : ℝ, 0 ≤ w x := fun x ↦ by rw [hw_eq]; positivity
  have hw_bound : ∀ x : ℝ, ‖w x‖ ≤ 1 := fun x ↦ by
    rw [Real.norm_of_nonneg (hw_nonneg x), hw_eq]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x)))
  have hw_sq_bound : ∀ x : ℝ, ‖x‖ ^ 2 * ‖w x‖ ≤ 1 := fun x ↦ by
    rw [Real.norm_of_nonneg (hw_nonneg x), hw_eq, ← div_eq_mul_inv]
    exact div_le_one_of_le₀
      (pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) 2) (by positivity)
  have hq0' : 0 < ‖q‖ := by simpa [Real.norm_eq_abs, abs_of_pos hq0] using hq0
  have hq1' : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hq0] using hq1
  have hsum_w := QCalculus.summable_symmImproper_of_norm_bound hq0' hq1' (s := (1 : ℝ))
    one_ne_zero hw_bound hw_sq_bound
  rw [symmImproperMeasure_def]
  refine integrable_sum_measure (fun n ↦ ?_) ?_
  · exact ((integrable_dirac (by simp)).add_measure
      (integrable_dirac (by simp))).smul_measure ENNReal.ofReal_ne_top
  · refine (hsum_w.mul_left 2).congr fun n ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (zpow_nonneg hq0.le _),
      integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
      integral_dirac, integral_dirac, Real.norm_of_nonneg (hw_nonneg _),
      Real.norm_of_nonneg (hw_nonneg _)]
    have hwn : w (-(q ^ (2 * n + 1))) = w (q ^ (2 * n + 1)) := by simp [w]
    rw [hwn, one_mul, smul_eq_mul]; ring

/-- Acting on any Schwartz function `f : 𝓢(ℝ, ℂ)`, the scaled tempered distribution associated to
`symmImproperMeasure q` evaluates to `symmImproperJacksonC q f`. -/
theorem symmImproperMeasure_toTemperedDistribution_apply {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    [hμ : (symmImproperMeasure q).HasTemperateGrowth] (f : 𝓢(ℝ, ℂ)) :
    (((q⁻¹ - q : ℝ) : ℂ) • (symmImproperMeasure q).toTemperedDistribution) f =
      symmImproperJacksonC q f := by
  have hf_int : Integrable (f : ℝ → ℂ) (symmImproperMeasure q) := f.integrable
  rw [smul_apply, Measure.toTemperedDistribution_apply (μ := symmImproperMeasure q),
    symmImproperMeasure_def]
  rw [symmImproperMeasure_def] at hf_int
  rw [integral_sum_measure hf_int, symmImproperJacksonC_def]
  have hterm :
      (fun n : ℤ ↦
        ∫ x, f x ∂(ENNReal.ofReal (q ^ (2 * n + 1)) •
          (Measure.dirac (-(q ^ (2 * n + 1))) + Measure.dirac (q ^ (2 * n + 1))))) =
        fun n : ℤ ↦
          ((q ^ (2 * n + 1) : ℝ) : ℂ) * f (-(q ^ (2 * n + 1))) +
            ((q ^ (2 * n + 1) : ℝ) : ℂ) * f (q ^ (2 * n + 1)) := by
    ext n
    rw [integral_smul_measure, ENNReal.toReal_ofReal (zpow_nonneg hq0.le _),
      integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
      integral_dirac, integral_dirac, Complex.real_smul, mul_add]
  obtain ⟨hs_neg, hs_pos⟩ := symmImproperJacksonIntegral_summable_schwartz hq0 hq1 f
  rw [hterm, hs_neg.tsum_add hs_pos, smul_eq_mul]

/-- Tempered distribution $(q^{-1}-q) \sum_{n \in \mathbb{Z}} q^{2n+1} (\delta_{-q^{2n+1}} +
\delta_{q^{2n+1}})$ on $\mathcal{S}(\mathbb{R}, \mathbb{C})$ for $0 < q < 1$. -/
noncomputable def symmImproperDistribution {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 𝓢'(ℝ, ℂ) :=
  ((q⁻¹ - q : ℝ) : ℂ) •
    @Measure.toTemperedDistribution ℝ _ _ _ _ _ (symmImproperMeasure q)
      (symmImproperMeasure_hasTemperateGrowth hq0 hq1)

/-- Defining formula for `symmImproperDistribution`. -/
theorem symmImproperDistribution_def {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    symmImproperDistribution hq0 hq1 =
      ((q⁻¹ - q : ℝ) : ℂ) •
        @Measure.toTemperedDistribution ℝ _ _ _ _ _ (symmImproperMeasure q)
          (symmImproperMeasure_hasTemperateGrowth hq0 hq1) := by
  rw [symmImproperDistribution]

/-- Evaluation of `symmImproperDistribution` on `f : 𝓢(ℝ, ℂ)` equals
`symmImproperJacksonC q f`. -/
@[simp]
theorem symmImproperDistribution_apply {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (f : 𝓢(ℝ, ℂ)) :
    symmImproperDistribution hq0 hq1 f = symmImproperJacksonC q f := by
  rw [symmImproperDistribution_def]
  exact symmImproperMeasure_toTemperedDistribution_apply hq0 hq1
    (hμ := symmImproperMeasure_hasTemperateGrowth hq0 hq1) f

/-- Reflection symmetry at a negative left endpoint ($d_q(-x) = -d_q x$):
$\int_{-b}^{0} f(x)\,d_q^{\mathrm{sym}} x =
b (q^{-1} - q) \sum_{n=0}^{\infty} q^{2n+1} f(-b q^{2n+1})$. -/
theorem symmIntervalJacksonIntegral_neg_left (q : ℝ) (f : ℝ → ℝ) (b : ℝ) :
    QCalculus.symmIntervalJacksonIntegral q f (-b) 0 =
      b * (q⁻¹ - q) * ∑' n : ℕ, q ^ (2 * n + 1) * f (-(b * q ^ (2 * n + 1))) := by
  rw [QCalculus.symmIntervalJacksonIntegral_def, QCalculus.symmBaseJacksonIntegral_zero_right,
    zero_sub, QCalculus.symmBaseJacksonIntegral_def]
  simp only [neg_mul, neg_neg]

end HalfAndFullLine

/-! ### 3. Interval integral, monotonicity counterexample, and non-measure theorem -/

section IntervalCounterexample

/-- Real Gaussian Schwartz function $x \mapsto e^{-x^2}$. -/
noncomputable def fig1G : 𝓢(ℝ, ℝ) :=
  (SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)).postcompCLM Complex.reCLM

/-- Pointwise evaluation formula for `fig1G`. -/
@[simp]
theorem fig1G_apply (x : ℝ) : fig1G x = Real.exp (-x ^ 2) := by
  rw [fig1G, SchwartzMap.postcompCLM_apply, SchwartzMap.gaussian_apply]
  simp only [Complex.reCLM_apply, Real.norm_eq_abs, neg_mul, one_mul]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re, sq_abs]

/-- Weighted Gaussian Schwartz function $x \mapsto 10^5 x^{30} e^{-x^2}$. -/
noncomputable def fig1F : 𝓢(ℝ, ℝ) :=
  (10 ^ 5 : ℝ) • SchwartzMap.smulLeftCLM ℝ (fun x : ℝ ↦ x ^ 30) fig1G

/-- Pointwise evaluation formula for `fig1F`. -/
@[simp]
theorem fig1F_apply (x : ℝ) : fig1F x = 10 ^ 5 * x ^ 30 * Real.exp (-x ^ 2) := by
  have hx30 : Function.HasTemperateGrowth (fun x : ℝ ↦ x ^ 30) := by fun_prop
  rw [fig1F, smul_apply, smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply hx30,
    smul_eq_mul, fig1G_apply]
  ring

/-- `fig1G` is strictly decreasing on $[0, \infty)$. -/
theorem fig1G_strictAntiOn : StrictAntiOn fig1G (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [fig1G_apply, fig1G_apply, Real.exp_lt_exp, neg_lt_neg_iff]
  exact sq_lt_sq' (by linarith [Set.mem_Ici.mp hx]) hxy

/-- `fig1F` is strictly increasing on $[0, 1]$. -/
theorem fig1F_strictMonoOn : StrictMonoOn fig1F (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) fig1F.continuous.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  have hderiv :
      HasDerivAt (fun t : ℝ ↦ fig1F t)
        (10 ^ 5 * (30 * x ^ 29 - 2 * x ^ 31) * Real.exp (-x ^ 2)) x := by
    have hp : HasDerivAt (fun t : ℝ ↦ (10 ^ 5 : ℝ) * t ^ 30) (10 ^ 5 * (30 * x ^ 29)) x := by
      simpa using (hasDerivAt_pow 30 x).const_mul (10 ^ 5 : ℝ)
    have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2)) (Real.exp (-x ^ 2) * -(2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).neg.exp
    convert (hp.mul he).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ fig1F_apply t) using 1
    ring
  rw [hderiv.deriv]
  have hpoly : 0 < 30 * x ^ 29 - 2 * x ^ 31 := by
    rw [show 2 * x ^ 31 = (2 * x ^ 2) * x ^ 29 by ring, ← sub_mul]
    exact mul_pos (by nlinarith) (pow_pos hx0 29)
  exact mul_pos (mul_pos (by positivity) hpoly) (Real.exp_pos _)

/-- On $[3/4, 1]$, `fig1G x < fig1F x` everywhere. -/
theorem fig1G_lt_fig1F_on_Icc : ∀ x ∈ Set.Icc (3 / 4 : ℝ) 1, fig1G x < fig1F x := by
  intro x hx
  rw [fig1G_apply, fig1F_apply]
  have hpow : (1 : ℝ) < 10 ^ 5 * x ^ 30 := by
    have hnum : (1 : ℝ) < 10 ^ 5 * (3 / 4 : ℝ) ^ 30 := by norm_num
    have hle : (3 / 4 : ℝ) ^ 30 ≤ x ^ 30 := pow_le_pow_left₀ (by norm_num) hx.1 30
    linarith
  nlinarith [Real.exp_pos (-x ^ 2)]

private lemma pow_half_two_succ_le (m : ℕ) : (1 / 2 : ℝ) ^ (2 * (m + 1) + 1) ≤ 1 / 8 := by
  have := pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (show 3 ≤ 2 * (m + 1) + 1 by omega)
  norm_num at this ⊢; exact this

/-- Comparison reversal for the symmetric interval Jackson integral at $q = 1/2$, $a = 3/4$,
$b = 1$: $\int_{3/4}^1 f\,d_{1/2} x < \int_{3/4}^1 g\,d_{1/2} x$ despite $g < f$ on $[3/4, 1]$. -/
theorem fig1_intervalJackson_lt :
    QCalculus.symmIntervalJacksonIntegral (1 / 2) fig1F (3 / 4) 1 <
      QCalculus.symmIntervalJacksonIntegral (1 / 2) fig1G (3 / 4) 1 := by
  have hq0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hf_le : QCalculus.symmIntervalJacksonIntegral (1 / 2) fig1F (3 / 4) 1 ≤
      (10 ^ 5 : ℝ) * (1 / 2) ^ 30 := by
    rw [QCalculus.symmIntervalJacksonIntegral_def]
    have hfa_nonneg : 0 ≤ QCalculus.symmBaseJacksonIntegral (1 / 2) fig1F (3 / 4) := by
      rw [QCalculus.symmBaseJacksonIntegral_def]
      refine mul_nonneg (by norm_num) (tsum_nonneg fun n ↦ ?_)
      rw [fig1F_apply]; positivity
    have hfb_le : QCalculus.symmBaseJacksonIntegral (1 / 2) fig1F 1 ≤
        (10 ^ 5 : ℝ) * (1 / 2) ^ 30 := by
      rw [QCalculus.symmBaseJacksonIntegral_def]
      have hterm_le :
          ∀ n : ℕ, (1 / 2 : ℝ) ^ (2 * n + 1) * fig1F (1 * (1 / 2 : ℝ) ^ (2 * n + 1)) ≤
            (10 ^ 5 * (1 / 2) ^ 30) * ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n) := fun n ↦ by
        rw [one_mul, fig1F_apply]
        have hxle : (1 / 2 : ℝ) ^ (2 * n + 1) ≤ 1 / 2 :=
          pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
        have hpow30 : ((1 / 2 : ℝ) ^ (2 * n + 1)) ^ 30 ≤ (1 / 2 : ℝ) ^ 30 :=
          pow_le_pow_left₀ (by positivity) hxle 30
        have hexp1 : Real.exp (-((1 / 2 : ℝ) ^ (2 * n + 1)) ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
        have hpow_eq : (1 / 2 : ℝ) ^ (2 * n + 1) = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n := by
          rw [pow_add, pow_mul, pow_one]; norm_num [mul_comm]
        calc
          (1 / 2 : ℝ) ^ (2 * n + 1) *
              (10 ^ 5 * ((1 / 2 : ℝ) ^ (2 * n + 1)) ^ 30 *
                Real.exp (-((1 / 2 : ℝ) ^ (2 * n + 1)) ^ 2))
            ≤ (1 / 2 : ℝ) ^ (2 * n + 1) * (10 ^ 5 * ((1 / 2 : ℝ) ^ (2 * n + 1)) ^ 30 * 1) := by
              gcongr
          _ ≤ (1 / 2 : ℝ) ^ (2 * n + 1) * (10 ^ 5 * (1 / 2 : ℝ) ^ 30) := by
              rw [mul_one]; gcongr
          _ = 10 ^ 5 * (1 / 2) ^ 30 * ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n) := by
              rw [hpow_eq]; ring
      have hs1 := summable_symmBaseJacksonIntegral_schwartz_real hq0 hq1 fig1F 1
      have hs2 : Summable fun n : ℕ ↦ (10 ^ 5 * (1 / 2 : ℝ) ^ 30) * ((1 / 2 : ℝ) * (1 / 4) ^ n) :=
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).mul_left _
      have htsum_le := hs1.tsum_le_tsum hterm_le hs2
      have hgeom_val : (∑' n : ℕ, (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n) = 2 / 3 := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      rw [tsum_mul_left, hgeom_val] at htsum_le
      calc
        1 * ((1 / 2 : ℝ)⁻¹ - 1 / 2) *
            ∑' n : ℕ, (1 / 2 : ℝ) ^ (2 * n + 1) * fig1F (1 * (1 / 2 : ℝ) ^ (2 * n + 1))
          ≤ 1 * ((1 / 2 : ℝ)⁻¹ - 1 / 2) * (10 ^ 5 * (1 / 2) ^ 30 * (2 / 3)) := by gcongr
        _ = 10 ^ 5 * (1 / 2) ^ 30 := by norm_num
    linarith
  have hg_ge :
      (27 / 304 : ℝ) ≤ QCalculus.symmIntervalJacksonIntegral (1 / 2) fig1G (3 / 4) 1 := by
    rw [QCalculus.symmIntervalJacksonIntegral_def, QCalculus.symmBaseJacksonIntegral_def,
      QCalculus.symmBaseJacksonIntegral_def]
    have hs1 :
        Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (2 * n + 1) * fig1G ((1 / 2 : ℝ) ^ (2 * n + 1)) := by
      simpa only [one_mul] using summable_symmBaseJacksonIntegral_schwartz_real hq0 hq1 fig1G 1
    have hs2 : Summable fun n : ℕ ↦
        (1 / 2 : ℝ) ^ (2 * n + 1) * ((3 / 4 : ℝ) * fig1G (3 / 4 * (1 / 2 : ℝ) ^ (2 * n + 1))) :=
      ((summable_symmBaseJacksonIntegral_schwartz_real hq0 hq1 fig1G (3 / 4)).mul_left
        (3 / 4)).congr fun n ↦ by ring
    have hhs :
        Summable fun n : ℕ ↦
          (1 / 2 : ℝ) ^ (2 * n + 1) *
            (fig1G ((1 / 2 : ℝ) ^ (2 * n + 1)) -
              (3 / 4 : ℝ) * fig1G (3 / 4 * (1 / 2 : ℝ) ^ (2 * n + 1))) := by
      simpa only [mul_sub] using hs1.sub hs2
    have hcoeff :
        1 * ((1 / 2 : ℝ)⁻¹ - 1 / 2) *
            ∑' n : ℕ, (1 / 2 : ℝ) ^ (2 * n + 1) * fig1G (1 * (1 / 2 : ℝ) ^ (2 * n + 1)) -
          3 / 4 * ((1 / 2 : ℝ)⁻¹ - 1 / 2) *
            ∑' n : ℕ, (1 / 2 : ℝ) ^ (2 * n + 1) * fig1G (3 / 4 * (1 / 2 : ℝ) ^ (2 * n + 1)) =
          (3 / 2 : ℝ) *
            ∑' n : ℕ, (1 / 2 : ℝ) ^ (2 * n + 1) *
              (fig1G ((1 / 2 : ℝ) ^ (2 * n + 1)) -
                (3 / 4 : ℝ) * fig1G (3 / 4 * (1 / 2 : ℝ) ^ (2 * n + 1))) := by
      have hsub := hs1.tsum_sub hs2
      simp_rw [mul_sub] at hsub ⊢
      have h34 :
          (∑' n : ℕ, (1 / 2 : ℝ) ^ (2 * n + 1) *
            ((3 / 4 : ℝ) * fig1G (3 / 4 * (1 / 2 : ℝ) ^ (2 * n + 1)))) =
            (3 / 4 : ℝ) * ∑' n : ℕ, (1 / 2 : ℝ) ^ (2 * n + 1) *
              fig1G (3 / 4 * (1 / 2 : ℝ) ^ (2 * n + 1)) := by
        rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by ring
      rw [hsub, h34]; simp only [one_mul]; ring
    have h0_bound : (9 / 76 : ℝ) ≤
        fig1G (1 / 2 : ℝ) - (3 / 4 : ℝ) * fig1G (3 / 4 * (1 / 2 : ℝ)) := by
      rw [fig1G_apply, fig1G_apply]
      have he1 : (3 / 4 : ℝ) ≤ Real.exp (-((1 / 2 : ℝ) ^ 2)) := by
        have := Real.add_one_le_exp (-((1 / 2 : ℝ) ^ 2)); linarith
      have he2 : Real.exp (7 / 64 : ℝ) ≤ 64 / 57 := by
        have hpos : (57 / 64 : ℝ) ≤ (Real.exp (7 / 64 : ℝ))⁻¹ := by
          rw [← Real.exp_neg]; have := Real.add_one_le_exp (-(7 / 64 : ℝ)); linarith
        calc
          Real.exp (7 / 64 : ℝ) = ((Real.exp (7 / 64 : ℝ))⁻¹)⁻¹ := (inv_inv _).symm
          _ ≤ (57 / 64 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hpos
          _ = 64 / 57 := by norm_num
      have hsplit : Real.exp (-((3 / 4 * (1 / 2 : ℝ)) ^ 2)) =
          Real.exp (-((1 / 2 : ℝ) ^ 2)) * Real.exp (7 / 64 : ℝ) := by
        rw [← Real.exp_add]; congr 1; norm_num
      rw [hsplit, show Real.exp (-((1 / 2 : ℝ) ^ 2)) -
          3 / 4 * (Real.exp (-((1 / 2 : ℝ) ^ 2)) * Real.exp (7 / 64 : ℝ)) =
        Real.exp (-((1 / 2 : ℝ) ^ 2)) * (1 - 3 / 4 * Real.exp (7 / 64 : ℝ)) by ring]
      calc
        (9 / 76 : ℝ) = (3 / 4 : ℝ) * (1 - 3 / 4 * (64 / 57)) := by norm_num
        _ ≤ Real.exp (-((1 / 2 : ℝ) ^ 2)) * (1 - 3 / 4 * Real.exp (7 / 64 : ℝ)) := by gcongr
    have hterm_nonneg :
        ∀ n : ℕ, 0 ≤ (1 / 2 : ℝ) ^ (2 * n + 1) *
          (fig1G ((1 / 2 : ℝ) ^ (2 * n + 1)) -
            (3 / 4 : ℝ) * fig1G (3 / 4 * (1 / 2 : ℝ) ^ (2 * n + 1))) := fun n ↦ by
      refine mul_nonneg (by positivity) ?_
      cases n with
      | zero => simpa using (by norm_num : (0 : ℝ) ≤ 9 / 76).trans h0_bound
      | succ m =>
        rw [fig1G_apply, fig1G_apply]
        have hsq64 : ((1 / 2 : ℝ) ^ (2 * (m + 1) + 1)) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (pow_half_two_succ_le m) 2
        have hge63 : (63 / 64 : ℝ) ≤ Real.exp (-((1 / 2 : ℝ) ^ (2 * (m + 1) + 1)) ^ 2) := by
          have := Real.add_one_le_exp (-((1 / 2 : ℝ) ^ (2 * (m + 1) + 1)) ^ 2); linarith
        have hle1 : Real.exp (-((3 / 4 * (1 / 2 : ℝ) ^ (2 * (m + 1) + 1)) ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
        linarith
    have h0_ge :
        (9 / 152 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * 0 + 1) *
          (fig1G ((1 / 2 : ℝ) ^ (2 * 0 + 1)) -
            (3 / 4 : ℝ) * fig1G (3 / 4 * (1 / 2 : ℝ) ^ (2 * 0 + 1))) := by
      simp only [mul_zero, zero_add, pow_one]; linarith
    have htsum_ge := h0_ge.trans (hhs.le_tsum 0 fun n _ ↦ hterm_nonneg n)
    rw [hcoeff]; linarith
  have hnum : (10 ^ 5 : ℝ) * (1 / 2) ^ 30 < 27 / 304 := by norm_num
  linarith

/-- No positive Borel measure $\mu$ on $\mathbb{R}$ (in particular none supported on $[3/4, 1]$)
can represent the symmetric interval Jackson integral $\int_{3/4}^1 \varphi\,d_{1/2} x$ on
$\mathcal{S}(\mathbb{R}, \mathbb{R})$. -/
theorem not_exists_posMeasure_intervalJackson :
    ∀ μ : Measure ℝ, ¬ ∀ φ : 𝓢(ℝ, ℝ),
      QCalculus.symmIntervalJacksonIntegral (1 / 2) φ (3 / 4) 1 = ∫ x, φ x ∂μ := by
  intro μ hμ
  obtain ⟨g, hg_tsupp, hg_comp, hg_cd, hg_range, hg_val⟩ := exists_contDiff_tsupport_subset
    (n := (⊤ : ℕ∞)) (Ioo_mem_nhds (by norm_num : (1 / 4 : ℝ) < 3 / 8)
      (by norm_num : (3 / 8 : ℝ) < 7 / 16))
  let φ : 𝓢(ℝ, ℝ) := hg_comp.toSchwartzMap hg_cd
  have hφ_out : ∀ x : ℝ, x ∉ Set.Ioo (1 / 4 : ℝ) (7 / 16) → φ x = 0 := fun x hx ↦ by
    have hxg : x ∉ Function.support g := fun h ↦ hx (hg_tsupp (subset_tsupport g h))
    simpa [φ] using Function.notMem_support.mp hxg
  have hφ_nonneg : ∀ x : ℝ, 0 ≤ φ x := fun x ↦ (hg_range (Set.mem_range_self x)).1
  have hb1 : QCalculus.symmBaseJacksonIntegral (1 / 2) φ 1 = 0 := by
    rw [QCalculus.symmBaseJacksonIntegral_def]
    have hzero : ∀ n : ℕ, φ (1 * (1 / 2 : ℝ) ^ (2 * n + 1)) = 0 := fun n ↦ hφ_out _ <| by
      cases n with
      | zero => norm_num
      | succ m => intro h; linarith [h.1, pow_half_two_succ_le m]
    rw [tsum_congr fun n ↦ by rw [hzero n, mul_zero], tsum_zero, mul_zero]
  have ha34 : QCalculus.symmBaseJacksonIntegral (1 / 2) φ (3 / 4) = 9 / 16 := by
    rw [QCalculus.symmBaseJacksonIntegral_def]
    have hsingle :
        (∑' n : ℕ, (1 / 2 : ℝ) ^ (2 * n + 1) * φ (3 / 4 * (1 / 2 : ℝ) ^ (2 * n + 1))) =
          (1 / 2 : ℝ) ^ (2 * 0 + 1) * φ (3 / 4 * (1 / 2 : ℝ) ^ (2 * 0 + 1)) := by
      refine tsum_eq_single 0 fun n hn ↦ ?_
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      have hout : 3 / 4 * (1 / 2 : ℝ) ^ (2 * (m + 1) + 1) ∉ Set.Ioo (1 / 4 : ℝ) (7 / 16) :=
        fun h ↦ by linarith [h.1, pow_half_two_succ_le m]
      rw [hφ_out _ hout, mul_zero]
    rw [hsingle, show (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * 0 + 1) = 3 / 8 by norm_num,
      show φ (3 / 8) = 1 by simpa [φ] using hg_val]
    norm_num
  have hint_neg : QCalculus.symmIntervalJacksonIntegral (1 / 2) φ (3 / 4) 1 = -(9 / 16) := by
    rw [QCalculus.symmIntervalJacksonIntegral_def, hb1, ha34]; norm_num
  have hmeas_nonneg : 0 ≤ ∫ x, φ x ∂μ := integral_nonneg hφ_nonneg
  have hctr := hμ φ
  linarith

end IntervalCounterexample

/-! ### 4. Lattice equivalence classes -/

section LatticeEquivalence

/-- Countable bilateral lattice $\{\pm q^{2n+1} : n \in \mathbb{Z}\}$ supporting the symmetric
improper Jackson integral. -/
def symmJacksonLattice (q : ℝ) : Set ℝ :=
  {x : ℝ | ∃ n : ℤ, x = q ^ (2 * n + 1) ∨ x = -(q ^ (2 * n + 1))}

/-- Membership characterization for `symmJacksonLattice`. -/
@[simp]
theorem mem_symmJacksonLattice_iff (q x : ℝ) :
    x ∈ symmJacksonLattice q ↔ ∃ n : ℤ, x = q ^ (2 * n + 1) ∨ x = -(q ^ (2 * n + 1)) :=
  Iff.rfl

/-- Functions agreeing on `symmJacksonLattice q` have equal real symmetric improper Jackson
integrals. -/
theorem symmImproperJacksonIntegral_eq_of_eqOn_lattice {q : ℝ} {f g : ℝ → ℝ}
    (h : Set.EqOn f g (symmJacksonLattice q)) :
    QCalculus.symmImproperJacksonIntegral q f = QCalculus.symmImproperJacksonIntegral q g := by
  refine QCalculus.symmImproperJacksonIntegral_congr q fun n ↦ ⟨?_, ?_⟩
  · exact h ((mem_symmJacksonLattice_iff q _).mpr ⟨n, Or.inl rfl⟩)
  · exact h ((mem_symmJacksonLattice_iff q _).mpr ⟨n, Or.inr rfl⟩)

/-- Functions agreeing on `symmJacksonLattice q` have equal complex symmetric improper Jackson
integrals. -/
theorem symmImproperJacksonC_eq_of_eqOn_lattice {q : ℝ} {f g : ℝ → ℂ}
    (h : Set.EqOn f g (symmJacksonLattice q)) :
    symmImproperJacksonC q f = symmImproperJacksonC q g := by
  rw [symmImproperJacksonC_def, symmImproperJacksonC_def]
  congr 1; congr 1
  · exact tsum_congr fun n ↦ by rw [h ((mem_symmJacksonLattice_iff q _).mpr ⟨n, Or.inr rfl⟩)]
  · exact tsum_congr fun n ↦ by rw [h ((mem_symmJacksonLattice_iff q _).mpr ⟨n, Or.inl rfl⟩)]

/-- For every $q \in (0, 1)$, there exist distinct Schwartz functions in $\mathcal{S}(\mathbb{R},
\mathbb{C})$ that agree everywhere on `symmJacksonLattice q` and hence share the same symmetric
improper Jackson integral. -/
theorem exists_ne_schwartz_eqOn_lattice {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ φ₁ φ₂ : 𝓢(ℝ, ℂ),
      φ₁ ≠ φ₂ ∧
        Set.EqOn φ₁ φ₂ (symmJacksonLattice q) ∧
        symmImproperJacksonC q φ₁ = symmImproperJacksonC q φ₂ := by
  have hqinv : 1 < q⁻¹ := (one_lt_inv₀ hq0).mpr hq1
  obtain ⟨g, hg_tsupp, hg_comp, hg_cd, -, hg_val⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (Ioo_mem_nhds hq1 hqinv)
  let φr : 𝓢(ℝ, ℝ) := hg_comp.toSchwartzMap hg_cd
  let φ₁ : 𝓢(ℝ, ℂ) := φr.postcompCLM Complex.ofRealCLM
  have hdisj : ∀ x ∈ symmJacksonLattice q, x ∉ Set.Ioo q q⁻¹ := by
    intro x hx hIoo
    rcases (mem_symmJacksonLattice_iff q x).mp hx with ⟨n, rfl | rfl⟩
    · rcases le_or_gt 0 n with hn0 | hn_neg
      · lift n to ℕ using hn0
        have hle : q ^ (2 * n + 1) ≤ q := pow_le_of_le_one hq0.le hq1.le (by omega)
        rw [show q ^ (2 * (n : ℤ) + 1) = q ^ (2 * n + 1) by norm_cast] at hIoo
        linarith [hIoo.1]
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, -(2 * n + 1) = (m : ℤ) ∧ 1 ≤ m :=
          ⟨(-(2 * n + 1)).toNat, by omega, by omega⟩
        have hpow_eq : q ^ (2 * n + 1) = (q⁻¹) ^ m := by
          rw [show 2 * n + 1 = -(m : ℤ) by omega, zpow_neg, zpow_natCast, inv_pow]
        have hge : q⁻¹ ≤ (q⁻¹) ^ m := le_self_pow₀ hqinv.le (by omega)
        rw [hpow_eq] at hIoo
        linarith [hIoo.2]
    · linarith [hIoo.1, zpow_pos hq0 (2 * n + 1)]
  have heq : Set.EqOn φ₁ (0 : 𝓢(ℝ, ℂ)) (symmJacksonLattice q) := fun x hx ↦ by
    have hxg : x ∉ Function.support g := fun h ↦ hdisj x hx (hg_tsupp (subset_tsupport g h))
    simp [φ₁, φr, Function.notMem_support.mp hxg]
  have hne : φ₁ ≠ (0 : 𝓢(ℝ, ℂ)) := fun h0 ↦ by
    have h1 : φ₁ 1 = (0 : 𝓢(ℝ, ℂ)) 1 := congrArg (fun φ : 𝓢(ℝ, ℂ) ↦ φ 1) h0
    have hval : φ₁ 1 = 1 := by simp [φ₁, φr, hg_val]
    rw [hval, zero_apply] at h1
    exact one_ne_zero h1
  exact ⟨φ₁, 0, hne, heq, symmImproperJacksonC_eq_of_eqOn_lattice heq⟩

end LatticeEquivalence

end Papers.arxiv_2504_04606
