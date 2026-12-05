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

public import PaperLib.Geometry.Sphere.CapVolume
public import Papers.arxiv_2508_20079.GaussianTails
public import Papers.arxiv_2508_20079.HermiteAnalysis
public import TauCeti.Analysis.BoundedVariation.Convex
public import TauCeti.Analysis.BoundedVariation.Dilation
public import TauCeti.Analysis.BoundedVariation.ParallelVolume
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.BoundedVariation.MinkowskiContent

/-!
# Gaussian Surface Area, Convex Influence, and Upper Bounds

This module formalizes the Gaussian surface area $\mathrm{GSA}(K)$, the maximal convex Gaussian
surface area $\Gamma(n)$, total convex influence $\mathbf{TInf}[K]$, its spectral and surface
integral representations, its Hermite/Parseval bounds, and the inradius upper bounds (together with
the one-dimensional thin-slab counterexample) from Sections 1, 2.2, and 3.3 of Nadimpalli and
Pascale (*On the Maximal Gaussian Perimeter of Convex Sets, Revisited*, `arXiv:2508.20079`).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set TopologicalSpace
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2508_20079

/-! ### 1. Gaussian Surface Area (`def:GSA`) and Maximal Convex GSA `Γ(n)` -/

/-- The Gaussian surface area
$\mathrm{GSA}(K) = \int_{\partial^* K} \phi_n(y) \, d|\nabla \mathbf{1}_K|(y)$ of a subset
$K \subseteq \mathbb{R}^n$. -/
def gaussianSurfaceArea (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∫ y : (⊤ : Opens (EuclideanSpace ℝ (Fin n))),
    stdGaussianDensity n (y : EuclideanSpace ℝ (Fin n))
    ∂TauCeti.variationMeasure volume ⊤ (K.indicator 1)

/-- Unapplied defining identity for `gaussianSurfaceArea`. -/
theorem gaussianSurfaceArea_def (n : ℕ) :
    gaussianSurfaceArea n = fun K ↦
      ∫ y : (⊤ : Opens (EuclideanSpace ℝ (Fin n))),
        stdGaussianDensity n (y : EuclideanSpace ℝ (Fin n))
        ∂TauCeti.variationMeasure volume ⊤ (K.indicator 1) := by
  delta gaussianSurfaceArea; rfl

/-- Evaluation formula for `gaussianSurfaceArea`. -/
@[simp]
theorem gaussianSurfaceArea_apply (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) :
    gaussianSurfaceArea n K =
      ∫ y : (⊤ : Opens (EuclideanSpace ℝ (Fin n))),
        stdGaussianDensity n (y : EuclideanSpace ℝ (Fin n))
        ∂TauCeti.variationMeasure volume ⊤ (K.indicator 1) := by
  delta gaussianSurfaceArea; rfl

/-- Gaussian surface area is nonnegative. -/
theorem gaussianSurfaceArea_nonneg (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) :
    0 ≤ gaussianSurfaceArea n K := by
  rw [gaussianSurfaceArea_apply]
  exact integral_nonneg fun y ↦ stdGaussianDensity_nonneg n y

private lemma convex_ae_eq_closure_volume {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K) :
    K =ᵐ[volume] closure K :=
  ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 subset_closure, measure_empty],
    measure_mono_null (t := frontier K)
      (fun x (hx : x ∈ closure K \ K) ↦ ⟨hx.1, fun hxi ↦ hx.2 (interior_subset hxi)⟩)
      (hK.addHaar_frontier volume)⟩

private lemma locallyIntegrableOn_indicator_of_convex {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K) :
    LocallyIntegrableOn (K.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ))
      (⊤ : Opens (EuclideanSpace ℝ (Fin n))) volume := by
  intro x hx
  obtain ⟨s, hs, hInt⟩ := ((locallyIntegrable_const (μ := volume) (1 : ℝ)).indicator
    (isClosed_closure (s := K)).measurableSet).locallyIntegrableOn _ x hx
  exact ⟨s, hs, hInt.congr_fun_ae (ae_restrict_of_ae
    ((convex_ae_eq_closure_volume hK).mono fun x hx ↦ by
      by_cases h : x ∈ K
      · simp [h, hx.mp h]
      · simp [h, show x ∉ closure K from fun hc ↦ h (hx.mpr hc)]))⟩

private lemma exists_totalVariationOn_ne_top_of_convex {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K)
    (C : Set (EuclideanSpace ℝ (Fin n))) (hC : IsCompact C)
    (_ : C ⊆ (⊤ : Opens (EuclideanSpace ℝ (Fin n)))) :
    ∃ U : Opens (EuclideanSpace ℝ (Fin n)),
      C ⊆ (U : Set (EuclideanSpace ℝ (Fin n))) ∧
        TauCeti.totalVariationOn volume U (K.indicator 1) ≠ ∞ := by
  obtain ⟨r, _, hCr⟩ := hC.isBounded.subset_ball_lt 0 0
  let U : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
  refine ⟨U, hCr, ?_⟩
  rw [← TauCeti.perimeter_def]
  have hinter : K ∩ (U : Set (EuclideanSpace ℝ (Fin n))) =
      (K ∩ Metric.ball 0 r) ∩ (U : Set (EuclideanSpace ℝ (Fin n))) := by ext x; simp [U]
  rw [TauCeti.perimeter_congr_of_inter_eq hinter]
  exact ne_of_lt ((TauCeti.perimeter_mono le_top).trans_lt
    ((hK.inter (convex_ball 0 r)).perimeter_lt_top (isBounded_ball.subset inter_subset_right)))

private lemma variationMeasure_eq_zero_of_perimeter_zero {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K)
    (hP : TauCeti.perimeter volume ⊤ K = 0) :
    TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (K.indicator 1) = 0 := by
  exact Measure.measure_univ_eq_zero.mp <| by
    rw [TauCeti.variationMeasure_univ (locallyIntegrableOn_indicator_of_convex hK)
      (exists_totalVariationOn_ne_top_of_convex hK), ← TauCeti.perimeter_def, hP]

/-- The empty set has Gaussian surface area `0`. -/
theorem gaussianSurfaceArea_empty (n : ℕ) : gaussianSurfaceArea n ∅ = 0 := by
  rw [gaussianSurfaceArea_apply,
    variationMeasure_eq_zero_of_perimeter_zero convex_empty TauCeti.perimeter_empty,
    integral_zero_measure]

/-- The whole space has Gaussian surface area `0`. -/
theorem gaussianSurfaceArea_univ (n : ℕ) : gaussianSurfaceArea n univ = 0 := by
  rw [gaussianSurfaceArea_apply,
    variationMeasure_eq_zero_of_perimeter_zero convex_univ TauCeti.perimeter_univ,
    integral_zero_measure]

private lemma variationMeasure_ball_le_of_convex {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K) {R : ℝ} (_ : 0 < R) :
    TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (K.indicator 1)
        ((↑) ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) ≤
      TauCeti.perimeter volume ⊤ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) := by
  let U : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  change TauCeti.variationMeasure volume ⊤ (K.indicator 1)
    ((↑) ⁻¹' (U : Set (EuclideanSpace ℝ (Fin n)))) ≤ _
  rw [TauCeti.variationMeasure_preimage_coe (locallyIntegrableOn_indicator_of_convex hK)
    (exists_totalVariationOn_ne_top_of_convex hK) le_top, ← TauCeti.perimeter_def]
  have hinter : K ∩ (U : Set (EuclideanSpace ℝ (Fin n))) =
      (K ∩ Metric.ball 0 R) ∩ (U : Set (EuclideanSpace ℝ (Fin n))) := by ext x; simp [U]
  rw [TauCeti.perimeter_congr_of_inter_eq hinter]
  exact (TauCeti.perimeter_mono le_top).trans
    ((hK.inter (convex_ball 0 R)).perimeter_le_of_subset inter_subset_right
      measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne)

private lemma perimeter_ball_euclideanSpace {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) :
    TauCeti.perimeter volume ⊤ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) =
      ENNReal.ofReal (R ^ (n - 1) * Metric.unitSphereArea n) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R =
      R • Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    ext x; simp only [Metric.mem_ball, dist_zero_right, Set.mem_smul_set]
    refine ⟨fun hx ↦ ⟨R⁻¹ • x, ?_, smul_inv_smul₀ hR.ne' x⟩, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_lt_iff₀ hR]
      simpa [mul_comm] using hx
    · rintro ⟨y, hy, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg hR.le]; exact mul_lt_of_lt_one_right hR hy
  rw [hball, TauCeti.perimeter_smul (V := ⊤) (Ω := ⊤) hR.ne'
    (fun _ _ ↦ Opens.mem_top _) (fun _ _ ↦ Opens.mem_top _),
    Metric.perimeter_unitBall_euclideanSpace, finrank_euclideanSpace_fin]
  simp only [abs_of_pos hR, ← ENNReal.ofReal_mul (pow_nonneg hR.le _)]

private lemma summable_shell_gaussian_bound (n : ℕ) (p : ℕ) :
    Summable fun k : ℕ ↦
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(k : ℝ) ^ 2 / 2) *
        (k + 1 : ℝ) ^ p * Metric.unitSphereArea n := by
  let a : ℕ → ℝ := fun k ↦ (k + 1 : ℝ) ^ p * Real.exp (-(k : ℝ) ^ 2 / 2)
  have ha_pos (k : ℕ) : 0 < a k := by dsimp [a]; positivity
  have hlim : Tendsto (fun k : ℕ ↦ ‖a (k + 1)‖ / ‖a k‖) atTop (𝓝 0) := by
    have hrat : (fun k : ℕ ↦ ‖a (k + 1)‖ / ‖a k‖) =
        fun k : ℕ ↦ (((k + 2 : ℝ) / (k + 1 : ℝ)) ^ p) * Real.exp (-((k : ℝ) + 1 / 2)) := by
      ext k
      rw [Real.norm_of_nonneg (ha_pos (k + 1)).le, Real.norm_of_nonneg (ha_pos k).le]
      dsimp [a]
      have hexp : Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / 2) / Real.exp (-(k : ℝ) ^ 2 / 2) =
          Real.exp (-((k : ℝ) + 1 / 2)) := by rw [← Real.exp_sub]; congr 1; push_cast; ring
      rw [mul_div_mul_comm, ← div_pow, hexp]; push_cast; ring_nf
    rw [hrat]
    have hinv1 : Tendsto (fun k : ℕ ↦ 1 / (k + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hbase : Tendsto (fun k : ℕ ↦ (k + 2 : ℝ) / (k + 1 : ℝ)) atTop (𝓝 1) := by
      have hsplit : (fun k : ℕ ↦ (k + 2 : ℝ) / (k + 1 : ℝ)) =
          fun k : ℕ ↦ 1 + 1 / (k + 1 : ℝ) := by
        ext k; have hk1 : (k + 1 : ℝ) ≠ 0 := (by positivity); field_simp [hk1]; ring
      rw [hsplit]; simpa using tendsto_const_nhds.add hinv1
    have hexp : Tendsto (fun k : ℕ ↦ Real.exp (-((k : ℝ) + 1 / 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa using (hbase.pow p).mul hexp
  have ha_sum : Summable a :=
    summable_of_ratio_test_tendsto_lt_one zero_lt_one
      (Filter.Eventually.of_forall fun k ↦ (ha_pos k).ne') hlim
  exact (ha_sum.mul_left ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Metric.unitSphereArea n)).congr
    fun k ↦ by dsimp [a]; ring

private lemma lintegral_norm_pow_mul_stdGaussianDensity_le {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K) (p : ℕ) :
    ∫⁻ y : (⊤ : Opens (EuclideanSpace ℝ (Fin n))),
      ENNReal.ofReal (‖(y : EuclideanSpace ℝ (Fin n))‖ ^ p * stdGaussianDensity n y)
      ∂TauCeti.variationMeasure volume ⊤ (K.indicator 1) ≤
      ENNReal.ofReal (∑' k : ℕ,
        (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(k : ℝ) ^ 2 / 2) *
          (k + 1 : ℝ) ^ (p + (n - 1)) * Metric.unitSphereArea n) := by
  let σ := TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (K.indicator 1)
  let S : ℕ → Set (⊤ : Opens (EuclideanSpace ℝ (Fin n))) :=
    fun k ↦ {y | (k : ℝ) ≤ ‖(y : EuclideanSpace ℝ (Fin n))‖ ∧
      ‖(y : EuclideanSpace ℝ (Fin n))‖ < (k + 1 : ℝ)}
  have huniv : (univ : Set (⊤ : Opens (EuclideanSpace ℝ (Fin n)))) = ⋃ k : ℕ, S k := by
    ext y; simp only [mem_univ, mem_iUnion, true_iff, S, mem_ofPred_eq]
    exact ⟨⌊‖(y : EuclideanSpace ℝ (Fin n))‖⌋₊, Nat.floor_le (norm_nonneg _),
      Nat.lt_floor_add_one _⟩
  have hshell (k : ℕ) :
      ∫⁻ y in S k,
        ENNReal.ofReal (‖(y : EuclideanSpace ℝ (Fin n))‖ ^ p * stdGaussianDensity n y) ∂σ ≤
        ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(k : ℝ) ^ 2 / 2) *
          (k + 1 : ℝ) ^ (p + (n - 1)) * Metric.unitSphereArea n) := by
    have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have hpt : ∀ y ∈ S k,
        ENNReal.ofReal (‖(y : EuclideanSpace ℝ (Fin n))‖ ^ p * stdGaussianDensity n y) ≤
          ENNReal.ofReal ((k + 1 : ℝ) ^ p *
            ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(k : ℝ) ^ 2 / 2))) := by
      intro y hy; refine ENNReal.ofReal_le_ofReal ?_; rw [stdGaussianDensity_apply]
      have hp1 := pow_le_pow_left₀ (norm_nonneg _) hy.2.le p
      have hk2 := pow_le_pow_left₀ (Nat.cast_nonneg k) hy.1 2
      have hexp := Real.exp_le_exp.mpr
        (by linarith : -‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2 / 2 ≤ -(k : ℝ) ^ 2 / 2)
      have hpi : 0 ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) := by positivity
      gcongr
    have hmeas : σ (S k) ≤ ENNReal.ofReal ((k + 1 : ℝ) ^ (n - 1) * Metric.unitSphereArea n) :=
      (measure_mono fun y hy ↦ by simpa [Metric.mem_ball] using hy.2).trans
        ((variationMeasure_ball_le_of_convex hK hk1).trans_eq
          (perimeter_ball_euclideanSpace hn hk1))
    calc ∫⁻ y in S k,
          ENNReal.ofReal (‖(y : EuclideanSpace ℝ (Fin n))‖ ^ p * stdGaussianDensity n y) ∂σ
        ≤ ∫⁻ _ in S k,
            ENNReal.ofReal ((k + 1 : ℝ) ^ p *
              ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(k : ℝ) ^ 2 / 2))) ∂σ :=
          setLIntegral_mono_ae (by fun_prop) (Filter.Eventually.of_forall hpt)
      _ = ENNReal.ofReal ((k + 1 : ℝ) ^ p *
            ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(k : ℝ) ^ 2 / 2))) * σ (S k) := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal ((k + 1 : ℝ) ^ p *
            ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(k : ℝ) ^ 2 / 2))) *
            ENNReal.ofReal ((k + 1 : ℝ) ^ (n - 1) * Metric.unitSphereArea n) := by gcongr
      _ = ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(k : ℝ) ^ 2 / 2) *
            (k + 1 : ℝ) ^ (p + (n - 1)) * Metric.unitSphereArea n) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; rw [pow_add]; ring
  have hnonneg (k : ℕ) :
      0 ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(k : ℝ) ^ 2 / 2) *
        (k + 1 : ℝ) ^ (p + (n - 1)) * Metric.unitSphereArea n :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by positivity))
      (Metric.unitSphereArea_nonneg n)
  calc ∫⁻ y : (⊤ : Opens (EuclideanSpace ℝ (Fin n))),
        ENNReal.ofReal (‖(y : EuclideanSpace ℝ (Fin n))‖ ^ p * stdGaussianDensity n y) ∂σ
      = ∫⁻ y in ⋃ k : ℕ, S k,
          ENNReal.ofReal (‖(y : EuclideanSpace ℝ (Fin n))‖ ^ p * stdGaussianDensity n y) ∂σ := by
          rw [← huniv, Measure.restrict_univ]
    _ ≤ ∑' k : ℕ, ∫⁻ y in S k,
          ENNReal.ofReal (‖(y : EuclideanSpace ℝ (Fin n))‖ ^ p * stdGaussianDensity n y) ∂σ :=
          lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(k : ℝ) ^ 2 / 2) *
          (k + 1 : ℝ) ^ (p + (n - 1)) * Metric.unitSphereArea n) := tsum_le_tsum hshell
    _ = ENNReal.ofReal (∑' k : ℕ, (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(k : ℝ) ^ 2 / 2) *
          (k + 1 : ℝ) ^ (p + (n - 1)) * Metric.unitSphereArea n) :=
          (ENNReal.ofReal_tsum_of_nonneg hnonneg
            (summable_shell_gaussian_bound n (p + (n - 1)))).symm

private lemma set_fin_zero_eq_empty_or_univ (K : Set (EuclideanSpace ℝ (Fin 0))) :
    K = ∅ ∨ K = univ := by
  by_cases hne : K.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    exact Or.inr (by ext x; rw [Subsingleton.elim x x₀]; exact ⟨fun _ ↦ mem_univ _, fun _ ↦ hx₀⟩)
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)

/-- Integrability of `‖y‖ ^ p * stdGaussianDensity n y` along the boundary of convex `K`. -/
theorem integrable_norm_pow_mul_stdGaussianDensity_variationMeasure {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K) (p : ℕ) :
    Integrable
      (fun y : (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ↦
        ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ p * stdGaussianDensity n y)
      (TauCeti.variationMeasure volume ⊤ (K.indicator 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases set_fin_zero_eq_empty_or_univ K with rfl | rfl
    · rw [variationMeasure_eq_zero_of_perimeter_zero convex_empty TauCeti.perimeter_empty]
      exact integrable_zero_measure
    · rw [variationMeasure_eq_zero_of_perimeter_zero convex_univ TauCeti.perimeter_univ]
      exact integrable_zero_measure
  · refine ⟨?_, ?_⟩
    · have hcont : Continuous fun y : (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ↦
          (y : EuclideanSpace ℝ (Fin n)) := continuous_subtype_val
      have hdens : Continuous (stdGaussianDensity n) := by rw [stdGaussianDensity_def]; fun_prop
      exact ((hcont.norm.pow p).mul (hdens.comp hcont)).aestronglyMeasurable
    · have hnn : ∀ y : (⊤ : Opens (EuclideanSpace ℝ (Fin n))),
          0 ≤ ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ p * stdGaussianDensity n y :=
        fun y ↦ mul_nonneg (pow_nonneg (norm_nonneg _) p) (stdGaussianDensity_nonneg n y)
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnn)]
      exact (lintegral_norm_pow_mul_stdGaussianDensity_le hn hK p).trans_lt ENNReal.ofReal_lt_top

/-- The maximal Gaussian surface area over all convex subsets of $\mathbb{R}^n$,
$\Gamma(n) = \sup\{\mathrm{GSA}(K) : K \subseteq \mathbb{R}^n \text{ convex}\}$. -/
def maxConvexGSA (n : ℕ) : ℝ :=
  sSup {gaussianSurfaceArea n K | (K : Set (EuclideanSpace ℝ (Fin n))) (_ : Convex ℝ K)}

/-- Unapplied defining identity for `maxConvexGSA`. -/
theorem maxConvexGSA_def (n : ℕ) :
    maxConvexGSA n =
      sSup {gaussianSurfaceArea n K | (K : Set (EuclideanSpace ℝ (Fin n))) (_ : Convex ℝ K)} := by
  delta maxConvexGSA; rfl

/-- The set of Gaussian surface areas of convex subsets of $\mathbb{R}^n$ is nonempty. -/
theorem nonempty_convex_gaussianSurfaceArea (n : ℕ) :
    {gaussianSurfaceArea n K | (K : Set (EuclideanSpace ℝ (Fin n))) (_ : Convex ℝ K)}.Nonempty :=
  ⟨gaussianSurfaceArea n ∅, ∅, convex_empty, rfl⟩

/-- The set of Gaussian surface areas of convex subsets of $\mathbb{R}^n$ is bounded above. -/
theorem bddAbove_convex_gaussianSurfaceArea (n : ℕ) :
    BddAbove {gaussianSurfaceArea n K | (K : Set (EuclideanSpace ℝ (Fin n))) (_ : Convex ℝ K)} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, ?_⟩
    rintro _ ⟨K, _, rfl⟩
    rcases set_fin_zero_eq_empty_or_univ K with rfl | rfl
    · rw [gaussianSurfaceArea_empty]
    · rw [gaussianSurfaceArea_univ]
  · refine ⟨∑' k : ℕ, (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(k : ℝ) ^ 2 / 2) *
        (k + 1 : ℝ) ^ (n - 1) * Metric.unitSphereArea n, ?_⟩
    rintro _ ⟨K, hK, rfl⟩
    rw [gaussianSurfaceArea_apply]
    have hint := integrable_norm_pow_mul_stdGaussianDensity_variationMeasure hK 0
    simp only [pow_zero, one_mul] at hint
    have hl := lintegral_norm_pow_mul_stdGaussianDensity_le hn hK 0
    simp only [pow_zero, one_mul, zero_add] at hl
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun y : (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ↦
        stdGaussianDensity_nonneg n y)
      hint.aestronglyMeasurable]
    have hnonneg (k : ℕ) :
        0 ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(k : ℝ) ^ 2 / 2) *
          (k + 1 : ℝ) ^ (n - 1) * Metric.unitSphereArea n :=
      mul_nonneg (by positivity) (Metric.unitSphereArea_nonneg n)
    exact ENNReal.toReal_le_of_le_ofReal (tsum_nonneg hnonneg) hl

/-- `maxConvexGSA n` is nonnegative. -/
theorem maxConvexGSA_nonneg (n : ℕ) : 0 ≤ maxConvexGSA n := by
  rw [maxConvexGSA_def, ← gaussianSurfaceArea_empty n]
  exact le_csSup (bddAbove_convex_gaussianSurfaceArea n) ⟨∅, convex_empty, rfl⟩

/-- Every convex set $K \subseteq \mathbb{R}^n$ has $\mathrm{GSA}(K) \le \Gamma(n)$. -/
theorem gaussianSurfaceArea_le_maxConvexGSA {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K) :
    gaussianSurfaceArea n K ≤ maxConvexGSA n := by
  rw [maxConvexGSA_def]
  exact le_csSup (bddAbove_convex_gaussianSurfaceArea n) ⟨K, hK, rfl⟩

/-! ### 2. Total Convex Influence (`def:influence`) and Spectral Formula (`eq:spectral-def`) -/

/-- The total convex influence
$\mathbf{TInf}[K] = \left.\frac{d}{dt}\mathrm{Vol}((1+t)K)\right|_{t=0}$. -/
def totalConvexInfluence (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  deriv (fun t : ℝ ↦ gaussianVol n ((1 + t) • K)) 0

/-- Unapplied defining identity for `totalConvexInfluence`. -/
theorem totalConvexInfluence_def (n : ℕ) :
    totalConvexInfluence n = fun K ↦ deriv (fun t : ℝ ↦ gaussianVol n ((1 + t) • K)) 0 := by
  delta totalConvexInfluence; rfl

/-- Evaluation formula for `totalConvexInfluence`. -/
@[simp]
theorem totalConvexInfluence_apply (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) :
    totalConvexInfluence n K = deriv (fun t : ℝ ↦ gaussianVol n ((1 + t) • K)) 0 := by
  delta totalConvexInfluence; rfl

private lemma integrable_exp_neg_div_sixteen (n : ℕ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-‖y‖ ^ 2 / 16)) volume := by
  let c : ℝ := 1 / (2 * Real.sqrt 2)
  have hc : 0 < c := by positivity
  have hcomp :
      (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-‖y‖ ^ 2 / 16)) =
        fun y : EuclideanSpace ℝ (Fin n) ↦
          (2 * Real.pi) ^ ((n : ℝ) / 2) * stdGaussianDensity n (c • y) := by
    ext y
    rw [stdGaussianDensity_apply, norm_smul, Real.norm_of_nonneg hc.le]
    have hsq : (c * ‖y‖) ^ 2 / 2 = ‖y‖ ^ 2 / 16 := by
      dsimp [c]; rw [mul_pow, one_div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    have hzero : (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 := by ring
    rw [neg_div, ← hsq, ← mul_assoc, ← Real.rpow_add (by positivity), hzero,
      Real.rpow_zero, one_mul]
    ring_nf
  rw [hcomp]
  exact ((integrable_stdGaussianDensity n).comp_smul hc.ne').const_mul _

private lemma integrable_poly_mul_exp_neg_div_eight (n : ℕ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Integrable
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (A + B * ‖y‖ ^ 2) * Real.exp (-‖y‖ ^ 2 / 8))
      volume := by
  refine ((integrable_exp_neg_div_sixteen n).const_mul (A + 16 * B)).mono' ?_ ?_
  · exact (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦
      (A + B * ‖y‖ ^ 2) * Real.exp (-‖y‖ ^ 2 / 8)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
    have hexp1 : ‖y‖ ^ 2 / 16 + 1 ≤ Real.exp (‖y‖ ^ 2 / 16) := Real.add_one_le_exp _
    have hexp2 : (‖y‖ ^ 2 / 16) * Real.exp (-(‖y‖ ^ 2 / 16)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; linarith
    have hexp_split : Real.exp (-‖y‖ ^ 2 / 8) =
        Real.exp (-(‖y‖ ^ 2 / 16)) * Real.exp (-(‖y‖ ^ 2 / 16)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_le : Real.exp (-‖y‖ ^ 2 / 8) ≤ Real.exp (-(‖y‖ ^ 2 / 16)) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖y‖])
    calc (A + B * ‖y‖ ^ 2) * Real.exp (-‖y‖ ^ 2 / 8)
        = A * Real.exp (-‖y‖ ^ 2 / 8) +
            16 * B * ((‖y‖ ^ 2 / 16) * Real.exp (-(‖y‖ ^ 2 / 16))) *
              Real.exp (-(‖y‖ ^ 2 / 16)) := by rw [hexp_split]; ring
      _ ≤ A * Real.exp (-(‖y‖ ^ 2 / 16)) + 16 * B * 1 * Real.exp (-(‖y‖ ^ 2 / 16)) := by
          gcongr
      _ = (A + 16 * B) * Real.exp (-‖y‖ ^ 2 / 16) := by rw [neg_div]; ring

private lemma gaussianVol_smul_eq_setIntegral {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : MeasurableSet K) {c : ℝ} (hc : 0 < c) :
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
    smul_eq_mul, ← integral_const_mul]
  have hmul : (fun y ↦ c ^ n * g y) =
      K.indicator (fun y ↦ c ^ n * stdGaussianDensity n (c • y)) := by
    ext y; by_cases hy : y ∈ K <;> simp [g, hy]
  rw [hmul, integral_indicator hK]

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

private lemma hasDerivAt_gaussianVol_one_add_smul {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : MeasurableSet K) :
    HasDerivAt (fun t : ℝ ↦ gaussianVol n ((1 + t) • K))
      (∫ x in K, ((n : ℝ) - ‖x‖ ^ 2) ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))
      0 := by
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
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ n) ((n : ℝ) * (1 + t) ^ (n - 1)) t := by
      simpa using h1.fun_pow n
    have h3 : HasDerivAt (fun s : ℝ ↦ -(1 + s) ^ 2 * ‖y‖ ^ 2 / 2) (-(1 + t) * ‖y‖ ^ 2) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 2) (2 * (1 + t) ^ 1) t := by
        simpa using h1.fun_pow 2
      convert (hsq.neg.mul_const (‖y‖ ^ 2)).div_const 2 using 1; ring
    have h4 : HasDerivAt (fun s : ℝ ↦ stdGaussianDensity n ((1 + s) • y))
        (-(1 + t) * ‖y‖ ^ 2 * stdGaussianDensity n ((1 + t) • y)) t := by
      have heq : (fun s : ℝ ↦ stdGaussianDensity n ((1 + s) • y)) =
          fun s : ℝ ↦ C * Real.exp (-(1 + s) ^ 2 * ‖y‖ ^ 2 / 2) := by
        ext s; rw [stdGaussianDensity_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        dsimp [C]; ring_nf
      rw [heq]; convert (h3.exp.const_mul C) using 1
      rw [stdGaussianDensity_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      dsimp [C]; ring_nf
    convert h2.mul h4 using 1
    dsimp [F']
    rcases Nat.eq_zero_or_pos n with rfl | _
    · simp; ring
    · rw [← show (1 + t) ^ n * (1 + t) = (1 + t) ^ (n + 1) by ring]; ring
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball (0 : ℝ) (1 / 2)) (x₀ := 0) (μ := μ) (F := F) (F' := F') (bound := bound)
    (Metric.ball_mem_nhds 0 (by norm_num))
    (Filter.Eventually.of_forall fun t ↦
      (by dsimp [F]; rw [stdGaussianDensity_def]; fun_prop : Continuous (F t)).aestronglyMeasurable)
    (by rw [show F 0 = stdGaussianDensity n from by ext y; simp [F]]
        exact (integrable_stdGaussianDensity n).restrict)
    (by
      have hc : Continuous (F' 0) := by dsimp [F']; rw [stdGaussianDensity_def]; fun_prop
      exact hc.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y t ht ↦ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at ht
      have ht1 : (1 / 2 : ℝ) < 1 + t := by linarith
      have ht2 : 1 + t < (3 / 2 : ℝ) := by linarith
      rw [Real.norm_eq_abs]; dsimp [F', bound]
      have hpos_dens : 0 < (2 * Real.pi) ^ (-(n : ℝ) / 2) *
          Real.exp (-((1 + t) * ‖y‖) ^ 2 / 2) :=
        mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
      rw [stdGaussianDensity_apply, norm_smul, Real.norm_of_nonneg (by positivity), abs_mul,
        abs_of_pos hpos_dens]
      have hsq1 : (1 / 4 : ℝ) * ‖y‖ ^ 2 ≤ ((1 + t) * ‖y‖) ^ 2 := by
        have h14 : (1 / 4 : ℝ) ≤ (1 + t) ^ 2 := by nlinarith
        rw [mul_pow]; nlinarith [sq_nonneg ‖y‖]
      have hexp : Real.exp (-((1 + t) * ‖y‖) ^ 2 / 2) ≤ Real.exp (-‖y‖ ^ 2 / 8) :=
        Real.exp_le_exp.mpr (by linarith)
      have habs : |(n : ℝ) * (1 + t) ^ (n - 1) - (1 + t) ^ (n + 1) * ‖y‖ ^ 2| ≤
          (n : ℝ) * (3 / 2 : ℝ) ^ (n - 1) + (3 / 2 : ℝ) ^ (n + 1) * ‖y‖ ^ 2 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; gcongr
      have hC : (2 * Real.pi) ^ (-(n : ℝ) / 2) = C := rfl
      rw [hC]
      calc |(n : ℝ) * (1 + t) ^ (n - 1) - (1 + t) ^ (n + 1) * ‖y‖ ^ 2| *
            (C * Real.exp (-((1 + t) * ‖y‖) ^ 2 / 2))
          ≤ ((n : ℝ) * (3 / 2 : ℝ) ^ (n - 1) + (3 / 2 : ℝ) ^ (n + 1) * ‖y‖ ^ 2) *
              (C * Real.exp (-‖y‖ ^ 2 / 8)) := by gcongr
        _ = (C * ((n : ℝ) * (3 / 2 : ℝ) ^ (n - 1)) +
              C * ((3 / 2 : ℝ) ^ (n + 1)) * ‖y‖ ^ 2) * Real.exp (-‖y‖ ^ 2 / 8) := by ring)
    ((integrable_poly_mul_exp_neg_div_eight n
      (C * ((n : ℝ) * (3 / 2 : ℝ) ^ (n - 1))) (C * ((3 / 2 : ℝ) ^ (n + 1)))
      (by positivity) (by positivity)).restrict)
    (Filter.Eventually.of_forall fun y t _ ↦ hdiff y t)
  have hev : (fun t : ℝ ↦ gaussianVol n ((1 + t) • K)) =ᶠ[𝓝 0] fun t : ℝ ↦ ∫ y, F t y ∂μ := by
    refine Filter.eventually_of_mem
      (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)) fun t ht ↦ ?_
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at ht
    exact gaussianVol_smul_eq_setIntegral hK (by linarith)
  have h0eq :
      ∫ y, F' 0 y ∂μ =
        ∫ x in K, ((n : ℝ) - ‖x‖ ^ 2)
          ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    rw [setIntegral_stdGaussian_eq_integral_mul hK, ← integral_indicator hK]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ K
    · simp only [indicator_of_mem hy, F']
      rcases Nat.eq_zero_or_pos n with rfl | _ <;> simp
    · simp [hy]
  rw [← h0eq]
  exact hmain.2.congr_of_eventuallyEq hev

private lemma convex_ae_eq_closure {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K) :
    K =ᵐ[volume] closure K ∧
      K =ᵐ[ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))] closure K := by
  refine ⟨convex_ae_eq_closure_volume hK, ?_⟩
  rw [stdGaussian_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _ (convex_ae_eq_closure_volume hK)

/-- Gaussian volume-integral formula for measurable sets:
$\mathbf{TInf}[K] = \int_K (n - \|x\|^2) \, d\gamma_n(x)$. -/
theorem totalConvexInfluence_eq_setIntegral {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : MeasurableSet K) :
    totalConvexInfluence n K =
      ∫ x in K, ((n : ℝ) - ‖x‖ ^ 2) ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  rw [totalConvexInfluence_apply]
  exact (hasDerivAt_gaussianVol_one_add_smul hK).deriv

private lemma gaussianVol_one_add_smul_eq_closure {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K) (t : ℝ) :
    gaussianVol n ((1 + t) • K) = gaussianVol n ((1 + t) • closure K) := by
  have hdiff_vol : volume (closure K \ K) = 0 := (ae_eq_set.1 (convex_ae_eq_closure hK).1).2
  rw [gaussianVol_apply, gaussianVol_apply]; refine measureReal_congr ?_
  rw [stdGaussian_eq_withDensity]
  refine ae_eq_set.2 ⟨withDensity_absolutelyContinuous _ _
    (by rw [sdiff_eq_empty.2 (smul_set_mono subset_closure), measure_empty]),
    withDensity_absolutelyContinuous _ _ ?_⟩
  by_cases ht : 1 + t = 0
  · rcases K.eq_empty_or_nonempty with rfl | hne
    · simp [ht]
    · simp [ht, zero_smul_set hne, zero_smul_set hne.closure]
  · have hsub : (1 + t) • closure K \ (1 + t) • K ⊆ (1 + t) • (closure K \ K) := by
      rintro x ⟨⟨y, hyc, rfl⟩, hnot⟩
      exact Set.mem_smul_set.mpr ⟨y, ⟨hyc, fun hyK ↦ hnot ⟨y, hyK, rfl⟩⟩, rfl⟩
    exact measure_mono_null hsub
      (by rw [Measure.addHaar_smul volume (1 + t) (closure K \ K), hdiff_vol, mul_zero])

/-- Gaussian volume-integral formula for arbitrary convex sets:
$\mathbf{TInf}[K] = \int_K (n - \|x\|^2) \, d\gamma_n(x)$. -/
theorem totalConvexInfluence_convex_eq_setIntegral {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K) :
    totalConvexInfluence n K =
      ∫ x in K, ((n : ℝ) - ‖x‖ ^ 2) ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have hvol_eq : (fun t : ℝ ↦ gaussianVol n ((1 + t) • K)) =
      fun t : ℝ ↦ gaussianVol n ((1 + t) • closure K) :=
    funext (gaussianVol_one_add_smul_eq_closure hK)
  rw [totalConvexInfluence_apply, hvol_eq, ← totalConvexInfluence_apply,
    totalConvexInfluence_eq_setIntegral isClosed_closure.measurableSet,
    setIntegral_congr_set (convex_ae_eq_closure hK).2]

/-! ### 3. Surface Integral Formula (`lemma:surf-integral`) -/

private lemma trace_smulRight_euclideanSpace {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      ((L.smulRight x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = L x := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  have hdiag : ∀ i : Fin n,
      (LinearMap.toMatrix b.toBasis b.toBasis
        ((L.smulRight x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) i i =
        L (EuclideanSpace.single i (1 : ℝ)) * x i := by
    intro i; rw [LinearMap.toMatrix_apply]; simp [b, smul_eq_mul, mul_comm]
  simp_rw [Matrix.diag_apply, hdiag]
  have hdecomp : x = ∑ i : Fin n, x i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  calc ∑ i : Fin n, L (EuclideanSpace.single i (1 : ℝ)) * x i
      = L (∑ i : Fin n, x i • EuclideanSpace.single i (1 : ℝ)) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    _ = L x := by rw [← hdecomp]

private lemma trace_fderiv_stdGaussianDensity_smul_id {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      (fderiv ℝ (fun u : EuclideanSpace ℝ (Fin n) ↦ stdGaussianDensity n u • u) x :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      ((n : ℝ) - ‖x‖ ^ 2) * stdGaussianDensity n x := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ := stdGaussianDensity n
  have hg : HasFDerivAt g (-g x • innerSL ℝ x) x := by
    have hnorm2 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ inner ℝ u u)
        (innerSL ℝ x + innerSL ℝ x) x := by
      refine (HasFDerivAt.inner ℝ (hasFDerivAt_id x) (hasFDerivAt_id x)).congr_fderiv ?_
      ext v; simp [real_inner_comm]
    have hhalf : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ -‖u‖ ^ 2 / 2)
        (-innerSL ℝ x) x := by
      convert (hnorm2.neg.const_mul (2 : ℝ)⁻¹) using 1
      · ext u; dsimp; rw [real_inner_self_eq_norm_sq]; ring
      · ext v; simp [smul_add]; ring
    have hexp : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-‖u‖ ^ 2 / 2))
        (Real.exp (-‖x‖ ^ 2 / 2) • (-innerSL ℝ x)) x := hhalf.exp
    have heq : g = fun u ↦ (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / 2) := by
      ext u; dsimp [g]; rw [stdGaussianDensity_apply]
    rw [heq]; convert hexp.const_mul ((2 * Real.pi) ^ (-(n : ℝ) / 2)) using 1
    ext v; simp [smul_eq_mul]; ring
  have hv : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ g u • u)
      (g x • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
        (-g x • innerSL ℝ x).smulRight x) x := hg.smul (hasFDerivAt_id x)
  rw [hv.fderiv]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    map_add, map_smul, trace_smulRight_euclideanSpace]
  have hid : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = (n : ℝ) := by simp
  rw [hid]
  simp only [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul]
  dsimp [g]; ring

/-- Surface integral characterization of total convex influence:
$\mathbf{TInf}[K] =
\int_{\partial^* K} \langle x, \nu_x \rangle \phi_n(x) \, d|\nabla \mathbf{1}_K|(x)$. -/
theorem totalConvexInfluence_eq_surfaceIntegral {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K) :
    totalConvexInfluence n K =
      ∫ y : (⊤ : Opens (EuclideanSpace ℝ (Fin n))),
        inner ℝ (y : EuclideanSpace ℝ (Fin n))
          (TauCeti.outerNormal volume ⊤ K (y : EuclideanSpace ℝ (Fin n))) *
          stdGaussianDensity n (y : EuclideanSpace ℝ (Fin n))
        ∂TauCeti.variationMeasure volume ⊤ (K.indicator 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [totalConvexInfluence_convex_eq_setIntegral hK]
    have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
    rw [setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by simp [Subsingleton.elim x 0],
      integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y ↦ by
        simp [Subsingleton.elim (y : EuclideanSpace ℝ (Fin 0)) 0])]
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
      { rIn := 1, rOut := 2, rIn_pos := zero_lt_one, rIn_lt_rOut := one_lt_two }
    have hb_cont : ContDiff ℝ 1 b := b.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
    obtain ⟨M, hM⟩ :=
      (hb_cont.continuous_fderiv
        (by decide : (1 : WithTop ℕ∞) ≠ 0)).norm.bounded_above_of_compact_support
        (b.hasCompactSupport.fderiv (𝕜 := ℝ)).norm
    let M₀ : ℝ := max M 0
    have hM₀ : ∀ z : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ b z‖ ≤ M₀ :=
      fun z ↦ (by simpa using hM z : ‖fderiv ℝ b z‖ ≤ M).trans (le_max_left M 0)
    let χ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦ b (((k + 1 : ℝ)⁻¹) • x)
    let V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun x ↦ stdGaussianDensity n x • x
    let φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun k x ↦ χ k x • V x
    have hV_cont : ContDiff ℝ 1 V := by
      have hinner : ContDiff ℝ 1 fun x : EuclideanSpace ℝ (Fin n) ↦ inner ℝ x x :=
        ContDiff.inner (𝕜 := ℝ) contDiff_id contDiff_id
      have heq : V = fun x : EuclideanSpace ℝ (Fin n) ↦
          ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-inner ℝ x x / 2)) • x := by
        ext x; dsimp [V]; rw [stdGaussianDensity_apply, real_inner_self_eq_norm_sq]
      rw [heq]
      exact (contDiff_const.mul (hinner.neg.div_const 2).exp).smul contDiff_id
    have hχ_cont (k : ℕ) : ContDiff ℝ 1 (χ k) := hb_cont.comp (contDiff_id.const_smul _)
    have hχ_supp (k : ℕ) : HasCompactSupport (χ k) :=
      b.hasCompactSupport.comp_isClosedEmbedding
        (Homeomorph.smulOfNeZero (k + 1 : ℝ)⁻¹ (inv_ne_zero (by positivity))).isClosedEmbedding
    have hχ_one {k : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ (k + 1 : ℝ)) : χ k x = 1 := by
      refine b.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), inv_mul_le_iff₀ (by positivity)]
      simpa [b, mul_comm] using hx
    have hfderiv_χ_norm (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ‖fderiv ℝ (χ k) x‖ ≤ M₀ := by
      have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      have h2 : HasFDerivAt (χ k)
          ((fderiv ℝ b (((k + 1 : ℝ)⁻¹) • x)).comp
            (((k + 1 : ℝ)⁻¹) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) x :=
        (hb_cont.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0) _).hasFDerivAt.comp x
          ((hasFDerivAt_id x).const_smul ((k + 1 : ℝ)⁻¹))
      rw [h2.fderiv]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      calc ‖fderiv ℝ b (((k + 1 : ℝ)⁻¹) • x)‖ *
              ‖((k + 1 : ℝ)⁻¹) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖
          ≤ M₀ * 1 := by
            gcongr
            · exact hM₀ _
            · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk1.le),
                ContinuousLinearMap.norm_id, mul_one, inv_le_one_iff₀]
              right; linarith [Nat.cast_nonneg (α := ℝ) k]
        _ = M₀ := mul_one _
    have htr_φ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          (fderiv ℝ (φ k) x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
          χ k x * (((n : ℝ) - ‖x‖ ^ 2) * stdGaussianDensity n x) +
            (fderiv ℝ (χ k) x) (V x) := by
      have hf : HasFDerivAt (φ k)
          (χ k x • fderiv ℝ V x + (fderiv ℝ (χ k) x).smulRight (V x)) x :=
        ((hχ_cont k).differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0) x).hasFDerivAt.smul
          (hV_cont.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0) x).hasFDerivAt
      rw [hf.fderiv]
      simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
        map_add, map_smul, smul_eq_mul, trace_smulRight_euclideanSpace]
      dsimp [V]; rw [trace_fderiv_stdGaussianDensity_smul_id]
    let σ := TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (K.indicator 1)
    have hIBP (k : ℕ) :
        ∫ x, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          (fderiv ℝ (φ k) x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) *
          K.indicator 1 x ∂volume =
          ∫ y : (⊤ : Opens (EuclideanSpace ℝ (Fin n))),
            χ k y * (inner ℝ (y : EuclideanSpace ℝ (Fin n))
              (TauCeti.outerNormal volume ⊤ K (y : EuclideanSpace ℝ (Fin n))) *
              stdGaussianDensity n y) ∂σ := by
      have hφ_eq : φ k = χ k • V := rfl
      rw [hφ_eq, TauCeti.integral_trace_fderiv_mul_indicator_eq_integral_inner_outerNormal
        (locallyIntegrableOn_indicator_of_convex hK)
        (exists_totalVariationOn_ne_top_of_convex hK)
        ((hχ_cont k).smul hV_cont) (hχ_supp k).smul_right (Set.subset_univ _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp [V]; rw [inner_smul_left, inner_smul_left]
      simp only [RCLike.conj_to_real]; ring
    let C : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2)
    let boundLHS : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x ↦ (C * ((n : ℝ) + M₀ * ‖x‖) + C * ‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2 / 8)
    have hboundLHS_int : Integrable boundLHS volume := by
      refine (integrable_poly_mul_exp_neg_div_eight n
        (C * ((n : ℝ) + M₀)) (C * (1 + M₀)) (by positivity) (by positivity)).mono'
        (by fun_prop : Continuous boundLHS).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]; dsimp [boundLHS]
      have hlin : C * ((n : ℝ) + M₀ * ‖x‖) + C * ‖x‖ ^ 2 ≤
          C * ((n : ℝ) + M₀) + C * (1 + M₀) * ‖x‖ ^ 2 := by
        have hx1 : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
        have hM0 : 0 ≤ M₀ := le_max_right _ _
        have hC0 : 0 ≤ C := by positivity
        have h1 : C * M₀ * ‖x‖ ≤ C * M₀ * (1 + ‖x‖ ^ 2) := by gcongr
        linarith
      exact mul_le_mul_of_nonneg_right hlin (Real.exp_nonneg _)
    have hLHS :
        Tendsto (fun k : ℕ ↦
          ∫ x, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
            (fderiv ℝ (φ k) x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) *
            K.indicator 1 x ∂volume)
          atTop
          (𝓝 (∫ x in K, ((n : ℝ) - ‖x‖ ^ 2)
            ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))) := by
      obtain ⟨hae_vol, hae_gauss⟩ := convex_ae_eq_closure hK
      have hlim_eq :
          (∫ x in K, ((n : ℝ) - ‖x‖ ^ 2)
            ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) =
            ∫ x, (((n : ℝ) - ‖x‖ ^ 2) * stdGaussianDensity n x) *
              (closure K).indicator 1 x ∂volume := by
        rw [setIntegral_congr_set hae_gauss,
          setIntegral_stdGaussian_eq_integral_mul isClosed_closure.measurableSet]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ closure K <;> simp [hx, mul_comm]
      have hcongr_k (k : ℕ) :
          (∫ x, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
            (fderiv ℝ (φ k) x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) *
            K.indicator 1 x ∂volume) =
            ∫ x, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
              (fderiv ℝ (φ k) x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) *
              (closure K).indicator 1 x ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards [hae_vol] with x hx
        by_cases hxK : x ∈ K <;> simp_all [indicator]
      simp_rw [hcongr_k]; rw [hlim_eq]
      refine tendsto_integral_of_dominated_convergence boundLHS ?_ hboundLHS_int ?_ ?_
      · intro k
        have hc : Continuous fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
            (fderiv ℝ (φ k) x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
          simp_rw [htr_φ]
          have hdensc : Continuous (stdGaussianDensity n) := by
            rw [stdGaussianDensity_def]; fun_prop
          exact ((hχ_cont k).continuous.mul
            ((continuous_const.sub (continuous_norm.pow 2)).mul hdensc)).add
            (((hχ_cont k).continuous_fderiv (by decide : (1 : WithTop ℕ∞) ≠ 0)).clm_apply
              hV_cont.continuous)
        exact hc.aestronglyMeasurable.mul
          ((aestronglyMeasurable_const (b := (1 : ℝ))).indicator isClosed_closure.measurableSet)
      · intro k
        refine Filter.Eventually.of_forall fun x ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        have hind1 : |(closure K).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x| ≤ 1 := by
          by_cases hx : x ∈ closure K <;> simp [hx]
        have hexp_le : Real.exp (-‖x‖ ^ 2 / 2) ≤ Real.exp (-‖x‖ ^ 2 / 8) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖x‖])
        have hpos_dens : 0 < (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) :=
          mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
        have htr_le :
            |LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
              (fderiv ℝ (φ k) x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))| ≤
              boundLHS x := by
          rw [htr_φ]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_nonneg b.nonneg]
          have h1 : χ k x * |((n : ℝ) - ‖x‖ ^ 2) * stdGaussianDensity n x| ≤
              1 * (((n : ℝ) + ‖x‖ ^ 2) * (C * Real.exp (-‖x‖ ^ 2 / 8))) := by
            rw [abs_mul, stdGaussianDensity_apply, abs_of_pos hpos_dens]
            have habs : |(n : ℝ) - ‖x‖ ^ 2| ≤ (n : ℝ) + ‖x‖ ^ 2 :=
              (abs_sub _ _).trans (by rw [abs_of_nonneg (Nat.cast_nonneg n),
                abs_of_nonneg (sq_nonneg ‖x‖)])
            have hχ1 : χ k x ≤ 1 := b.le_one
            have hC : (2 * Real.pi) ^ (-(n : ℝ) / 2) = C := rfl
            rw [hC]; gcongr
          have h2 : |(fderiv ℝ (χ k) x) (V x)| ≤ M₀ * (‖x‖ * (C * Real.exp (-‖x‖ ^ 2 / 8))) := by
            refine ((fderiv ℝ (χ k) x).le_opNorm (V x)).trans ?_
            have hVnorm : ‖V x‖ = ‖x‖ * (C * Real.exp (-‖x‖ ^ 2 / 2)) := by
              dsimp [V, C]
              rw [norm_smul, stdGaussianDensity_apply, Real.norm_eq_abs, abs_of_pos hpos_dens]
              ring
            rw [hVnorm]
            have hM0 : 0 ≤ M₀ := le_max_right _ _
            have hC0 : 0 ≤ C := by positivity
            gcongr; exact hfderiv_χ_norm k x
          dsimp [boundLHS]; linarith
        calc |LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
                (fderiv ℝ (φ k) x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))| *
              |(closure K).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x|
            ≤ boundLHS x * 1 := by gcongr
          _ = boundLHS x := mul_one _
      · refine Filter.Eventually.of_forall fun x ↦ ?_
        obtain ⟨N, hN⟩ := exists_nat_ge (‖x‖ + 1)
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
        have hNk : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
        have hxk : ‖x‖ ≤ (k + 1 : ℝ) := by linarith
        have hχ_eq : χ k =ᶠ[𝓝 x] 1 := by
          refine Filter.eventually_of_mem (Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 2))
            fun z hz ↦ ?_
          rw [Metric.mem_ball, dist_eq_norm] at hz
          have hz_norm : ‖z‖ ≤ (k + 1 : ℝ) := by
            have := norm_add_le (z - x) x; simp only [sub_add_cancel] at this; linarith
          exact hχ_one hz_norm
        rw [htr_φ, hχ_one hxk, hχ_eq.fderiv_eq]; simp
    have hRHS :
        Tendsto (fun k : ℕ ↦
          ∫ y : (⊤ : Opens (EuclideanSpace ℝ (Fin n))),
            χ k y * (inner ℝ (y : EuclideanSpace ℝ (Fin n))
              (TauCeti.outerNormal volume ⊤ K (y : EuclideanSpace ℝ (Fin n))) *
              stdGaussianDensity n y) ∂σ)
          atTop
          (𝓝 (∫ y : (⊤ : Opens (EuclideanSpace ℝ (Fin n))),
            inner ℝ (y : EuclideanSpace ℝ (Fin n))
              (TauCeti.outerNormal volume ⊤ K (y : EuclideanSpace ℝ (Fin n))) *
              stdGaussianDensity n y ∂σ)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun y : (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ↦
          ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 1 * stdGaussianDensity n y)
        ?_ (integrable_norm_pow_mul_stdGaussianDensity_variationMeasure hK 1) ?_ ?_
      · intro k
        have hnorm_meas : AEMeasurable
            (fun y : (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ↦
              TauCeti.outerNormal volume ⊤ K (y : EuclideanSpace ℝ (Fin n))) σ :=
          (Measurable.neg (TauCeti.measurable_polarDensity (μ := volume) (Ω := ⊤)
            (u := K.indicator 1))).aemeasurable.congr
            (TauCeti.ae_outerNormal_eq.mono fun _ h ↦ h.symm)
        exact (((hχ_cont k).continuous.comp continuous_subtype_val).aemeasurable.mul
          ((continuous_inner.measurable.comp_aemeasurable
            (continuous_subtype_val.measurable.aemeasurable.prodMk hnorm_meas)).mul
            ((measurable_stdGaussianDensity n).comp
              continuous_subtype_val.measurable).aemeasurable)).aestronglyMeasurable
      · intro k
        filter_upwards [TauCeti.ae_mem_reducedBoundary] with y hy
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg b.nonneg,
          abs_of_nonneg (stdGaussianDensity_nonneg n y), pow_one]
        have hinner : |inner ℝ (y : EuclideanSpace ℝ (Fin n))
            (TauCeti.outerNormal volume ⊤ K (y : EuclideanSpace ℝ (Fin n)))| ≤
            ‖(y : EuclideanSpace ℝ (Fin n))‖ := by
          simpa [TauCeti.norm_outerNormal hy] using abs_real_inner_le_norm
            (y : EuclideanSpace ℝ (Fin n))
            (TauCeti.outerNormal volume ⊤ K (y : EuclideanSpace ℝ (Fin n)))
        have hχ1 : χ k y ≤ 1 := b.le_one
        have hd0 : 0 ≤ stdGaussianDensity n y := stdGaussianDensity_nonneg n y
        calc χ k y * (|inner ℝ (y : EuclideanSpace ℝ (Fin n))
                (TauCeti.outerNormal volume ⊤ K (y : EuclideanSpace ℝ (Fin n)))| *
              stdGaussianDensity n y)
            ≤ 1 * (‖(y : EuclideanSpace ℝ (Fin n))‖ * stdGaussianDensity n y) := by
              gcongr
          _ = ‖(y : EuclideanSpace ℝ (Fin n))‖ * stdGaussianDensity n y := one_mul _
      · refine Filter.Eventually.of_forall fun y ↦ ?_
        obtain ⟨N, hN⟩ := exists_nat_ge ‖(y : EuclideanSpace ℝ (Fin n))‖
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
        have hyk : ‖(y : EuclideanSpace ℝ (Fin n))‖ ≤ (k + 1 : ℝ) := by
          have : (N : ℝ) ≤ k := Nat.cast_le.mpr hk; linarith
        rw [hχ_one hyk, one_mul]
    simp_rw [hIBP] at hLHS
    rw [totalConvexInfluence_convex_eq_setIntegral hK]
    exact tendsto_nhds_unique hLHS hRHS

/-! ### 4. Degree-2 Hermite and Parseval Bounds on Convex Influence (`eq:influence-ub`) -/

/-- Degree-2 Hermite expansion of total convex influence:
$\mathbf{TInf}[K] = -\sqrt{2} \sum_{i=1}^n \widehat{\mathbf{1}_K}(2 e_i)$. -/
theorem totalConvexInfluence_eq_sum_hermiteCoeff {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : MeasurableSet K) :
    totalConvexInfluence n K =
      -Real.sqrt 2 * ∑ i : Fin n, hermiteCoeff n (K.indicator 1) (Pi.single i 2) := by
  rw [totalConvexInfluence_eq_setIntegral hK, ← integral_indicator hK]
  have hpt (x : EuclideanSpace ℝ (Fin n)) :
      K.indicator (fun y ↦ (n : ℝ) - ‖y‖ ^ 2) x =
        -Real.sqrt 2 * ∑ i : Fin n, K.indicator 1 x * hermitePoly n (Pi.single i 2) x := by
    by_cases hx : x ∈ K
    · simp only [indicator_of_mem hx, Pi.one_apply, one_mul, hermitePoly_single,
        hermitePoly1D_two]
      rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_div, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hsq2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
      field_simp [hsq2]; ring
    · simp [hx]
  have hint (i : Fin n) :
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        K.indicator 1 x * hermitePoly n (Pi.single i 2) x)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    ((memLp_const (1 : ℝ)).indicator hK.nullMeasurableSet).integrable_mul (p := 2) (q := 2)
      (memLp_hermitePoly n (Pi.single i 2))
  have hsum_int : ∀ s : Finset (Fin n),
      ((∫ x, ∑ i ∈ s, K.indicator 1 x * hermitePoly n (Pi.single i 2) x
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) =
        ∑ i ∈ s, ∫ x, K.indicator 1 x * hermitePoly n (Pi.single i 2) x
          ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) ∧
      Integrable (fun x ↦ ∑ i ∈ s, K.indicator 1 x * hermitePoly n (Pi.single i 2) x)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ⟨by rw [integral_add (hint a) ih.2, ih.1], (hint a).add ih.2⟩
  simp_rw [hpt, hermiteCoeff_def]
  rw [integral_const_mul, (hsum_int Finset.univ).1]

/-- Cauchy–Schwarz bound on total convex influence in terms of degree-2 Hermite coefficients:
$\mathbf{TInf}[K] \le \left(2n \sum_{i=1}^n \widehat{\mathbf{1}_K}(2 e_i)^2\right)^{1/2}$. -/
theorem totalConvexInfluence_le_sqrt_two_mul_sum_sq {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : MeasurableSet K) :
    totalConvexInfluence n K ≤
      Real.sqrt (2 * (n : ℝ) *
        ∑ i : Fin n, hermiteCoeff n (K.indicator 1) (Pi.single i 2) ^ 2) := by
  rw [totalConvexInfluence_eq_sum_hermiteCoeff hK]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ : Fin n ↦ (1 : ℝ)) (fun i ↦ hermiteCoeff n (K.indicator 1) (Pi.single i 2))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  have hsq :
      (-Real.sqrt 2 * ∑ i : Fin n, hermiteCoeff n (K.indicator 1) (Pi.single i 2)) ^ 2 ≤
        2 * (n : ℝ) * ∑ i : Fin n, hermiteCoeff n (K.indicator 1) (Pi.single i 2) ^ 2 := by
    calc (-Real.sqrt 2 * ∑ i : Fin n, hermiteCoeff n (K.indicator 1) (Pi.single i 2)) ^ 2
        = 2 * (∑ i : Fin n, hermiteCoeff n (K.indicator 1) (Pi.single i 2)) ^ 2 := by
          rw [mul_pow, neg_sq, Real.sq_sqrt two_pos.le]
      _ ≤ 2 * ((n : ℝ) * ∑ i : Fin n, hermiteCoeff n (K.indicator 1) (Pi.single i 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs two_pos.le
      _ = 2 * (n : ℝ) * ∑ i : Fin n, hermiteCoeff n (K.indicator 1) (Pi.single i 2) ^ 2 := by ring
  exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hsq))

/-- Dimension-only upper bound on total convex influence:
$\mathbf{TInf}[K] \le \sqrt{2n}$. -/
theorem totalConvexInfluence_le_sqrt_two_mul_dim {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : MeasurableSet K) :
    totalConvexInfluence n K ≤ Real.sqrt (2 * (n : ℝ)) := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := K.indicator 1
  have hf : MemLp f 2 (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    (memLp_const (1 : ℝ)).indicator hK.nullMeasurableSet
  let F := hf.toLp f
  have hinj : Function.Injective (fun i : Fin n ↦ (Pi.single i 2 : Fin n → ℕ)) := by
    intro i j hij; have h := congr_fun hij i; by_contra hne; simp [Pi.single_eq_of_ne hne] at h
  have hsum_le :
      (∑ i : Fin n, hermiteCoeff n f (Pi.single i 2) ^ 2) ≤
        ∑' α : Fin n → ℕ, hermiteCoeff n f α ^ 2 := by
    have h1 := Finset.sum_image (s := (Finset.univ : Finset (Fin n)))
      (f := fun α : Fin n → ℕ ↦ hermiteCoeff n f α ^ 2)
      (g := fun i : Fin n ↦ (Pi.single i 2 : Fin n → ℕ)) (fun i _ j _ hij ↦ hinj hij)
    rw [← h1]
    exact ((summable_hermiteCoeff_sq F).congr fun α ↦ by rw [hermiteCoeff_toLp hf α]).sum_le_tsum
      _ fun α _ ↦ sq_nonneg _
  have hparseval : (∑' α : Fin n → ℕ, hermiteCoeff n f α ^ 2) ≤ 1 := by
    have hEq :
        (∑' α : Fin n → ℕ, hermiteCoeff n f α ^ 2) =
          ∫ x, f x ^ 2 ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) := by
      have hF_coeff : ∀ α : Fin n → ℕ, hermiteCoeff n f α = hermiteCoeff n F α :=
        fun α ↦ (hermiteCoeff_toLp hf α).symm
      simp_rw [hF_coeff]
      rw [← hermite_parseval_self F]
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp] with x hx; rw [hx]
    have hsq_ind : (fun x ↦ f x ^ 2) = f := by
      ext x; by_cases hx : x ∈ K <;> simp [f, hx]
    rw [hEq, hsq_ind, integral_indicator hK]
    simpa [gaussianVol_apply, measureReal_def] using gaussianVol_le_one n K
  have hmul : 2 * (n : ℝ) * ∑ i : Fin n, hermiteCoeff n f (Pi.single i 2) ^ 2 ≤ 2 * (n : ℝ) := by
    have hsum1 : ∑ i : Fin n, hermiteCoeff n f (Pi.single i 2) ^ 2 ≤ 1 := hsum_le.trans hparseval
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact (totalConvexInfluence_le_sqrt_two_mul_sum_sq hK).trans (Real.sqrt_le_sqrt hmul)

/-! ### 5. Upper Bounds on GSA via Convex Influence (`sec:GSA-ubs`) -/

/-- The inradius $r_{\mathrm{in}}(K) = \sup\{r \ge 0 : \overline{B}(0, r) \subseteq K\}$ of a set
$K \subseteq \mathbb{R}^n$ containing the origin. -/
def inradius (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ K}

/-- Unapplied defining identity for `inradius`. -/
theorem inradius_def (n : ℕ) :
    inradius n = fun K ↦
      sSup {r : ℝ | 0 ≤ r ∧ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ K} := by
  delta inradius; rfl

/-- Evaluation formula for `inradius`. -/
@[simp]
theorem inradius_apply (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) :
    inradius n K =
      sSup {r : ℝ | 0 ≤ r ∧ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ K} := by
  delta inradius; rfl

/-- The inradius is always nonnegative. -/
theorem inradius_nonneg (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) : 0 ≤ inradius n K := by
  rw [inradius_apply]; exact Real.sSup_nonneg fun r hr ↦ hr.1

/-- For any set $K$ with positive inradius, the open origin-centered ball of radius
$r_{\mathrm{in}}(K)$ is contained in $K$. -/
theorem ball_inradius_subset {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hr : 0 < inradius n K) :
    Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (inradius n K) ⊆ K := by
  let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ K}
  have hSne : S.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : inradius n K = 0 := by
      rw [inradius_apply]; change sSup S = 0; rw [hemp, Real.sSup_empty]
    rw [h0] at hr; exact lt_irrefl 0 hr
  intro x hx; rw [Metric.mem_ball, dist_zero_right, inradius_apply] at hx
  obtain ⟨r, hrS, hxr⟩ := exists_lt_of_lt_csSup hSne hx
  exact hrS.2 (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hxr.le))

/-- For a closed set $K$ with positive inradius, the closed origin-centered ball of radius
$r_{\mathrm{in}}(K)$ is contained in $K$. -/
theorem closedBall_inradius_subset {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsClosed K) (hr : 0 < inradius n K) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (inradius n K) ⊆ K := by
  have hcl := closure_mono (ball_inradius_subset hr)
  rwa [closure_ball (0 : EuclideanSpace ℝ (Fin n)) hr.ne', hK.closure_eq] at hcl

private lemma thickening_inradius_subset_dilate {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKc : Convex ℝ K)
    (hr : 0 < inradius n K) {t : ℝ} (ht : 0 ≤ t) :
    Metric.thickening (t * inradius n K) K ⊆ (1 + t) • K := by
  let ρ := inradius n K
  have hball := ball_inradius_subset hr
  intro x hx
  obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.mp hx
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [zero_mul] at hxy; exact absurd hxy (not_lt_of_ge dist_nonneg)
  · have h1t : 0 < 1 + t := by linarith
    have hz : t⁻¹ • (x - y) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), ← dist_eq_norm, inv_mul_lt_iff₀ ht_pos]
      exact hxy
    refine Set.mem_smul_set.mpr ⟨(1 / (1 + t)) • y + (t / (1 + t)) • (t⁻¹ • (x - y)),
      hKc hy (hball hz) (by positivity) (by positivity) (by field_simp [h1t.ne']), ?_⟩
    rw [smul_add, smul_smul, smul_smul, smul_smul, mul_one_div_cancel h1t.ne', one_smul]
    have hcoeff : (1 + t) * (t / (1 + t)) * t⁻¹ = 1 := by field_simp [h1t.ne', ht_pos.ne']
    rw [hcoeff, one_smul, add_sub_cancel]

private lemma gaussianSurfaceArea_le_of_eventually_thickening_le {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKc : Convex ℝ K)
    {M : ℝ} (hM : ∀ᶠ s : ℝ in 𝓝[>] 0,
      gaussianVol n (Metric.thickening s K \ K) / s ≤ M) :
    gaussianSurfaceArea n K ≤ M := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hM
  obtain ⟨δ, hδ, hMδ⟩ := hM
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  let u : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + (N : ℝ) + 1)
  have hu_pos (m : ℕ) : 0 < u m := by dsimp [u]; positivity
  have hu_lt_δ (m : ℕ) : u m < δ := by
    have h1 : 1 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
    rw [div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hu_tendsto : Tendsto u atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds),
      Filter.Eventually.of_forall hu_pos⟩
  have hu_bound (m : ℕ) : gaussianVol n (Metric.thickening (u m) K \ K) / u m ≤ M :=
    hMδ (by rw [dist_zero_right, Real.norm_of_nonneg (hu_pos m).le]; exact hu_lt_δ m) (hu_pos m)
  have hM0 : 0 ≤ M := (div_nonneg (gaussianVol_nonneg n _) (hu_pos 0).le).trans (hu_bound 0)
  let σ := TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (K.indicator 1)
  have hint := integrable_norm_pow_mul_stdGaussianDensity_variationMeasure hKc 0
  simp only [pow_zero, one_mul] at hint
  have hGSA_enn : ENNReal.ofReal (gaussianSurfaceArea n K) =
      ∫⁻ y : (⊤ : Opens (EuclideanSpace ℝ (Fin n))),
        ENNReal.ofReal (stdGaussianDensity n y) ∂σ := by
    have heq : (fun y : (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ↦ ‖stdGaussianDensity n y‖ₑ) =
        fun y : (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ↦
          ENNReal.ofReal (stdGaussianDensity n y) :=
      funext fun y ↦ Real.eNorm_eq_ofReal (stdGaussianDensity_nonneg n y)
    have hfi := hint.hasFiniteIntegral; rw [hasFiniteIntegral_def, heq] at hfi
    rw [gaussianSurfaceArea_apply, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall
        fun y : (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ↦ stdGaussianDensity_nonneg n y)
      hint.aestronglyMeasurable, ENNReal.ofReal_toReal hfi.ne]
  have hdens_meas : AEMeasurable
      (fun y : (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ↦ stdGaussianDensity n y) σ :=
    ((measurable_stdGaussianDensity n).comp continuous_subtype_val.measurable).aemeasurable
  have hae_ind : (K.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)) =ᵐ[volume]
      (closure K).indicator 1 := by
    filter_upwards [convex_ae_eq_closure_volume hKc] with x hx
    by_cases hxK : x ∈ K
    · simp [hxK, hx.mp hxK]
    · simp [hxK, show x ∉ closure K from fun hc ↦ hxK (hx.mpr hc)]
  have hlevel (c : ℝ) (_ : c ∈ Ioi (0 : ℝ)) :
      σ {y : (⊤ : Opens (EuclideanSpace ℝ (Fin n))) | c < stdGaussianDensity n y} ≤
        liminf (fun m : ℕ ↦ (volume.restrict (Metric.thickening (u m) K \ K))
          {x : EuclideanSpace ℝ (Fin n) | c < stdGaussianDensity n x} / ENNReal.ofReal (u m))
          atTop := by
    let U : Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨{x : EuclideanSpace ℝ (Fin n) | c < stdGaussianDensity n x},
        isOpen_lt continuous_const (by rw [stdGaussianDensity_def]; fun_prop)⟩
    change σ ((↑) ⁻¹' (U : Set (EuclideanSpace ℝ (Fin n)))) ≤ _
    have hvar_eq : σ = TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin n)))
        ((closure K).indicator 1) :=
      TauCeti.variationMeasure_congr_ae (ae_restrict_of_ae hae_ind)
    rw [hvar_eq, TauCeti.variationMeasure_preimage_coe
        (locallyIntegrableOn_indicator_of_convex hKc.closure)
        (exists_totalVariationOn_ne_top_of_convex hKc.closure) le_top, ← TauCeti.perimeter_def]
    have hsub (ε : ℝ) :
        volume (Metric.thickening ε K \ closure K ∩ (U : Set _)) / ENNReal.ofReal ε ≤
          volume (Metric.thickening ε K \ K ∩ (U : Set _)) / ENNReal.ofReal ε :=
      ENNReal.div_le_div_right (measure_mono (inter_subset_inter_left _
        (sdiff_subset_sdiff_right subset_closure))) _
    have hcomp :
        liminf (fun ε ↦
            volume (Metric.thickening ε K \ K ∩ (U : Set _)) / ENNReal.ofReal ε) (𝓝[>] 0) ≤
          liminf (fun m : ℕ ↦
            volume (Metric.thickening (u m) K \ K ∩ (U : Set _)) / ENNReal.ofReal (u m)) atTop := by
      rw [Filter.liminf_eq, Filter.liminf_eq]
      exact sSup_le_sSup fun _ ha ↦ hu_tendsto.eventually ha
    refine ((TauCeti.perimeter_closure_le_liminf_measure_thickening_sdiff_div
      (μ := volume) U K).trans (Filter.liminf_le_liminf (Filter.Eventually.of_forall hsub))).trans
        (hcomp.trans_eq (congrArg (fun g ↦ liminf g atTop) (funext fun m ↦ ?_)))
    congr 1; rw [inter_comm]; exact (Measure.restrict_apply U.isOpen.measurableSet).symm
  have hcav (m : ℕ) :
      (∫⁻ c in Ioi (0 : ℝ), (volume.restrict (Metric.thickening (u m) K \ K))
        {x : EuclideanSpace ℝ (Fin n) | c < stdGaussianDensity n x} / ENNReal.ofReal (u m)) ≤
        ENNReal.ofReal M := by
    simp_rw [div_eq_mul_inv]
    have hsdiff :
        (volume.withDensity fun x ↦ ENNReal.ofReal (stdGaussianDensity n x))
            (Metric.thickening (u m) K \ K) =
          ENNReal.ofReal (gaussianVol n (Metric.thickening (u m) K \ K)) := by
      rw [← stdGaussian_eq_withDensity, gaussianVol_apply, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (hu_pos m)).ne'),
      ← lintegral_eq_lintegral_meas_lt (volume.restrict (Metric.thickening (u m) K \ K))
        (Filter.Eventually.of_forall fun x ↦ stdGaussianDensity_nonneg n x)
        (measurable_stdGaussianDensity n).aemeasurable, ← div_eq_mul_inv,
      ← MeasureTheory.withDensity_apply' _ (Metric.thickening (u m) K \ K), hsdiff,
      ← ENNReal.ofReal_div_of_pos (hu_pos m)]
    exact ENNReal.ofReal_le_ofReal (hu_bound m)
  have henn : ENNReal.ofReal (gaussianSurfaceArea n K) ≤ ENNReal.ofReal M := by
    rw [hGSA_enn, lintegral_eq_lintegral_meas_lt σ
      (Filter.Eventually.of_forall fun y ↦ stdGaussianDensity_nonneg n y) hdens_meas]
    calc (∫⁻ c in Ioi (0 : ℝ),
            σ {y : (⊤ : Opens (EuclideanSpace ℝ (Fin n))) | c < stdGaussianDensity n y})
        ≤ (∫⁻ c in Ioi (0 : ℝ), liminf (fun m : ℕ ↦
              (volume.restrict (Metric.thickening (u m) K \ K))
                {x : EuclideanSpace ℝ (Fin n) | c < stdGaussianDensity n x} /
                ENNReal.ofReal (u m)) atTop) :=
          setLIntegral_mono_ae' measurableSet_Ioi (Filter.Eventually.of_forall hlevel)
      _ ≤ liminf (fun m : ℕ ↦ ∫⁻ c in Ioi (0 : ℝ),
              (volume.restrict (Metric.thickening (u m) K \ K))
                {x : EuclideanSpace ℝ (Fin n) | c < stdGaussianDensity n x} /
                ENNReal.ofReal (u m)) atTop := lintegral_liminf_le fun m ↦ by
          simp_rw [div_eq_mul_inv]
          exact (Antitone.measurable fun _ _ hle ↦
            measure_mono fun _ hx ↦ lt_of_le_of_lt hle hx).mul_const _
      _ ≤ liminf (fun _ : ℕ ↦ ENNReal.ofReal M) atTop :=
          liminf_le_liminf (Filter.Eventually.of_forall hcav)
      _ = ENNReal.ofReal M := liminf_const _
  exact (ENNReal.ofReal_le_ofReal_iff hM0).mp henn

/-- Inradius-GSA-influence inequality: for any convex set
$K \subseteq \mathbb{R}^n$ with $r_{\mathrm{in}}(K) > 0$,
$r_{\mathrm{in}}(K) \cdot \mathrm{GSA}(K) \le \mathbf{TInf}[K]$. -/
theorem inradius_mul_gaussianSurfaceArea_le_totalConvexInfluence {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKc : Convex ℝ K) (hr : 0 < inradius n K) :
    inradius n K * gaussianSurfaceArea n K ≤ totalConvexInfluence n K := by
  let ρ := inradius n K
  have hρ : 0 < ρ := hr
  have h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K :=
    ball_inradius_subset hr (Metric.mem_ball_self hr)
  have hK_vol : gaussianVol n K = gaussianVol n (closure K) := by
    simpa [one_smul] using gaussianVol_one_add_smul_eq_closure hKc 0
  have hslope :
      Tendsto (fun t : ℝ ↦ ((gaussianVol n ((1 + t) • K) - gaussianVol n K) / t) / ρ)
        (𝓝[>] 0) (𝓝 (totalConvexInfluence n K / ρ)) := by
    have hinf_eq : totalConvexInfluence n (closure K) = totalConvexInfluence n K := by
      rw [totalConvexInfluence_eq_setIntegral isClosed_closure.measurableSet,
        ← setIntegral_congr_set (convex_ae_eq_closure hKc).2,
        ← totalConvexInfluence_convex_eq_setIntegral hKc]
    have hd := (hasDerivAt_gaussianVol_one_add_smul
      (K := closure K) isClosed_closure.measurableSet).tendsto_slope_zero_right
    simp only [zero_add, add_zero, one_smul] at hd
    rw [← totalConvexInfluence_eq_setIntegral isClosed_closure.measurableSet, hinf_eq] at hd
    have hdiv : (fun t : ℝ ↦ ((gaussianVol n ((1 + t) • K) - gaussianVol n K) / t) / ρ) =
        fun t : ℝ ↦
          (t⁻¹ • (gaussianVol n ((1 + t) • closure K) - gaussianVol n (closure K))) / ρ :=
      funext fun t ↦ by
        rw [gaussianVol_one_add_smul_eq_closure hKc t, hK_vol, smul_eq_mul, div_eq_inv_mul]; ring
    rw [hdiv]; exact hd.div_const ρ
  have hle_all : ∀ M : ℝ, totalConvexInfluence n K / ρ < M → gaussianSurfaceArea n K ≤ M := by
    intro M hM
    refine gaussianSurfaceArea_le_of_eventually_thickening_le hKc ?_
    have hdiv0 : Tendsto (fun s : ℝ ↦ s / ρ) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_id (α := ℝ)).div_const ρ).mono_left
        (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi (0 : ℝ)))
    have hmap : Tendsto (fun s : ℝ ↦ s / ρ) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hdiv0, eventually_nhdsWithin_of_forall fun _ (hs : 0 < _) ↦ div_pos hs hr⟩
    filter_upwards [self_mem_nhdsWithin, hmap.eventually (hslope.eventually (gt_mem_nhds hM))] with
      s (hs : s ∈ Ioi (0 : ℝ)) hMs
    have hs0 : 0 < s := hs.out
    have hsub := thickening_inradius_subset_dilate hKc hr (div_nonneg hs0.le hr.le)
    rw [div_mul_cancel₀ s hr.ne'] at hsub
    have hK_sub_cl : closure K ⊆ (1 + s / ρ) • closure K := fun y hy ↦ by
      have h1t : 0 < 1 + s / ρ := by linarith [div_nonneg hs0.le hr.le]
      refine Set.mem_smul_set.mpr ⟨(1 / (1 + s / ρ)) • y + ((s / ρ) / (1 + s / ρ)) • 0,
        hKc.closure hy (subset_closure h0K) (by positivity) (by positivity)
          (by field_simp [h1t.ne']), ?_⟩
      rw [smul_zero, add_zero, smul_smul, mul_one_div_cancel h1t.ne', one_smul]
    have hsplit : Metric.thickening s K \ K ⊆
        ((1 + s / ρ) • closure K \ closure K) ∪ (closure K \ K) := by
      rintro x ⟨hx_th, hxK⟩
      by_cases hx_cl : x ∈ closure K
      · exact Or.inr ⟨hx_cl, hxK⟩
      · exact Or.inl ⟨smul_set_mono subset_closure (hsub hx_th), hx_cl⟩
    let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))
    have h1 := (measureReal_mono (μ := γ) hsplit).trans (measureReal_union_le _ _)
    have h0 : γ.real (closure K \ K) = 0 := by
      rw [Measure.real, (ae_eq_set.1 (convex_ae_eq_closure hKc).2).2, ENNReal.toReal_zero]
    have h2 : γ.real ((1 + s / ρ) • closure K \ closure K) =
        gaussianVol n ((1 + s / ρ) • closure K) - gaussianVol n (closure K) := by
      simp only [gaussianVol_apply]
      exact measureReal_sdiff hK_sub_cl isClosed_closure.measurableSet (measure_ne_top _ _)
    rw [← gaussianVol_apply, h0, add_zero, h2,
      ← gaussianVol_one_add_smul_eq_closure hKc, ← hK_vol] at h1
    calc gaussianVol n (Metric.thickening s K \ K) / s
        ≤ (gaussianVol n ((1 + s / ρ) • K) - gaussianVol n K) / s :=
          div_le_div_of_nonneg_right h1 hs0.le
      _ = ((gaussianVol n ((1 + s / ρ) • K) - gaussianVol n K) / (s / ρ)) / ρ := by
          rw [div_div, div_mul_cancel₀ s hr.ne']
      _ ≤ M := hMs.le
  rw [mul_comm]
  exact (le_div_iff₀ hr).mp (le_of_forall_gt_imp_ge_of_dense hle_all)

private lemma convex_indicator_ae_eq_closure {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKc : Convex ℝ K) :
    K.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[ProbabilityTheory.stdGaussian
        (EuclideanSpace ℝ (Fin n))]
      (closure K).indicator 1 := by
  filter_upwards [(convex_ae_eq_closure hKc).2] with x hx
  by_cases hxK : x ∈ K
  · simp [hxK, hx.mp hxK]
  · simp [hxK, show x ∉ closure K from fun hc ↦ hxK (hx.mpr hc)]

/-- Degree-2 Hermite upper bound on Gaussian surface area:
$\mathrm{GSA}(K) \le \frac{1}{r_{\mathrm{in}}(K)}
\left(2n \sum_{i=1}^n \widehat{\mathbf{1}_K}(2 e_i)^2\right)^{1/2}$. -/
theorem gaussianSurfaceArea_le_deg2_hermite {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKc : Convex ℝ K) (hr : 0 < inradius n K) :
    gaussianSurfaceArea n K ≤
      (1 / inradius n K) *
        Real.sqrt (2 * (n : ℝ) *
          ∑ i : Fin n, hermiteCoeff n (K.indicator 1) (Pi.single i 2) ^ 2) := by
  have hae := convex_indicator_ae_eq_closure hKc
  have hinf_eq : totalConvexInfluence n K = totalConvexInfluence n (closure K) := by
    rw [totalConvexInfluence_convex_eq_setIntegral hKc,
      setIntegral_congr_set (convex_ae_eq_closure hKc).2,
      ← totalConvexInfluence_eq_setIntegral isClosed_closure.measurableSet]
  have h1 := (inradius_mul_gaussianSurfaceArea_le_totalConvexInfluence hKc hr).trans
    (hinf_eq ▸ totalConvexInfluence_le_sqrt_two_mul_sum_sq isClosed_closure.measurableSet)
  have hcoeff : ∀ i : Fin n,
      hermiteCoeff n ((closure K).indicator 1) (Pi.single i 2) =
        hermiteCoeff n (K.indicator 1) (Pi.single i 2) :=
    fun i ↦ (hermiteCoeff_congr_ae hae (Pi.single i 2)).symm
  simp_rw [hcoeff] at h1
  rw [mul_comm] at h1; rw [one_div_mul_eq_div]; exact (le_div_iff₀ hr).mpr h1

/-- Variance upper bound on Gaussian surface area:
$\mathrm{GSA}(K) \le
\frac{\sqrt{2n} \cdot \sqrt{\mathrm{Var}[\mathbf{1}_K]}}{r_{\mathrm{in}}(K)}$. -/
theorem gaussianSurfaceArea_le_variance {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKc : Convex ℝ K) (hr : 0 < inradius n K) :
    gaussianSurfaceArea n K ≤
      (Real.sqrt (2 * (n : ℝ)) *
        Real.sqrt (ProbabilityTheory.variance (K.indicator 1)
          (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))))) / inradius n K := by
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))
  let f : EuclideanSpace ℝ (Fin n) → ℝ := K.indicator 1
  let fc : EuclideanSpace ℝ (Fin n) → ℝ := (closure K).indicator 1
  have hae : f =ᵐ[γ] fc := convex_indicator_ae_eq_closure hKc
  have hfc : MemLp fc 2 γ :=
    (memLp_const (1 : ℝ)).indicator isClosed_closure.measurableSet.nullMeasurableSet
  let injFn : Fin n → {α : Fin n → ℕ // α ≠ 0} :=
    fun i ↦ ⟨Pi.single i 2, fun h0 ↦ by have h := congr_fun h0 i; simp at h⟩
  have hinj : Function.Injective injFn := fun i j hij ↦ by
    have h := congr_fun (congr_arg Subtype.val hij) i
    by_contra hne; simp [injFn, Pi.single_eq_of_ne hne] at h
  have hsum_var :
      (∑ i : Fin n, hermiteCoeff n f (Pi.single i 2) ^ 2) ≤ ProbabilityTheory.variance f γ := by
    rw [ProbabilityTheory.variance_congr hae, variance_eq_tsum_hermiteCoeff_sq hfc]
    have hcoeff : ∀ i : Fin n,
        hermiteCoeff n f (Pi.single i 2) = hermiteCoeff n fc (Pi.single i 2) :=
      fun i ↦ hermiteCoeff_congr_ae hae (Pi.single i 2)
    simp_rw [hcoeff]
    rw [← Finset.sum_image (s := Finset.univ)
      (f := fun α : {α : Fin n → ℕ // α ≠ 0} ↦ hermiteCoeff n fc α.1 ^ 2)
      (g := injFn) (fun i _ j _ hij ↦ hinj hij)]
    exact (((summable_hermiteCoeff_sq (hfc.toLp fc)).congr
      fun α ↦ by rw [hermiteCoeff_toLp hfc α]).subtype _).sum_le_tsum _ fun _ _ ↦ sq_nonneg _
  have hdeg2 := gaussianSurfaceArea_le_deg2_hermite hKc hr
  rw [one_div_mul_eq_div, Real.sqrt_mul (by positivity)] at hdeg2; exact hdeg2.trans (by gcongr)

/-- Failure of a universal $O(n^{1/4})$ variance-to-inradius ratio bound in dimension $n = 1$:
for the thin slab $S_\theta = \{x \in \mathbb{R}^1 : |x_0| \le \theta\}$ with $\theta > 0$,
$r_{\mathrm{in}}(S_\theta) = \theta$ and
$\sqrt{2}\sqrt{\mathrm{Var}[\mathbf{1}_{S_\theta}]} / r_{\mathrm{in}}(S_\theta) \to +\infty$ as
$\theta \to 0^+$. -/
theorem thinSlab_variance_ratio_tendsto_atTop :
    (∀ {θ : ℝ}, 0 < θ →
      inradius 1 {x : EuclideanSpace ℝ (Fin 1) | |x 0| ≤ θ} = θ) ∧
    Tendsto
      (fun θ : ℝ ↦
        Real.sqrt 2 *
          Real.sqrt (ProbabilityTheory.variance
            ({x : EuclideanSpace ℝ (Fin 1) | |x 0| ≤ θ}.indicator 1)
            (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 1)))) /
          inradius 1 {x : EuclideanSpace ℝ (Fin 1) | |x 0| ≤ θ})
      (𝓝[>] 0) Filter.atTop := by
  let S : ℝ → Set (EuclideanSpace ℝ (Fin 1)) := fun θ ↦ {x | |x 0| ≤ θ}
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 1))
  have hinr : ∀ {θ : ℝ}, 0 < θ → inradius 1 (S θ) = θ := by
    intro θ hθ; rw [inradius_apply]
    have hset : {r : ℝ | 0 ≤ r ∧ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r ⊆ S θ} =
        Set.Icc 0 θ := by
      ext r; simp only [mem_ofPred_eq, Set.mem_Icc, S]
      refine ⟨fun ⟨hr0, hrS⟩ ↦ ⟨hr0, ?_⟩, fun ⟨hr0, hrθ⟩ ↦ ⟨hr0, ?_⟩⟩
      · let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 r
        have hx₀_norm : ‖x₀‖ = r := by
          rw [EuclideanSpace.norm_eq]; simp [x₀, PiLp.single_apply, Real.sqrt_sq hr0]
        have hx₀_mem := hrS (by rw [Metric.mem_closedBall, dist_zero_right, hx₀_norm])
        simpa [x₀, PiLp.single_apply, abs_of_nonneg hr0] using hx₀_mem
      · intro x hx
        rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq] at hx
        simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
          Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, mem_ofPred_eq] at hx ⊢
        exact hx.trans hrθ
    rw [hset, csSup_Icc hθ.le]
  refine ⟨fun hθ ↦ hinr hθ, ?_⟩
  let c₀ : ℝ := 2 * Real.exp (-1 / 2) / Real.sqrt (2 * Real.pi)
  have hc₀ : 0 < c₀ := by positivity
  have hlower_ev : ∀ᶠ θ : ℝ in 𝓝[>] 0,
      Real.sqrt c₀ / Real.sqrt θ ≤
        Real.sqrt 2 * Real.sqrt (ProbabilityTheory.variance ((S θ).indicator 1) γ) /
          inradius 1 (S θ) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with θ ⟨hθ0, hθhalf⟩
    rw [hinr hθ0]
    have hS_meas : MeasurableSet (S θ) :=
      (isClosed_le (continuous_abs.comp (EuclideanSpace.proj (0 : Fin 1)).continuous)
        continuous_const).measurableSet
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := (S θ).indicator 1
    have hf : MemLp f 2 γ := (memLp_const (1 : ℝ)).indicator hS_meas.nullMeasurableSet
    let p : ℝ := gaussianVol 1 (S θ)
    have hvar_eq : ProbabilityTheory.variance f γ = p * (1 - p) := by
      rw [ProbabilityTheory.variance_eq_sub hf]
      have hsq : (fun x ↦ f x ^ 2) = f := by ext x; by_cases hx : x ∈ S θ <;> simp [f, hx]
      have hint_f : ∫ x, f x ∂γ = p := by
        rw [integral_indicator hS_meas]; simp [p, γ, gaussianVol_apply, measureReal_def]
      simp only [Pi.pow_apply, hsq, hint_f]; ring
    have hp_eq :
        p = (1 / Real.sqrt (2 * Real.pi)) * ∫ t in Set.Icc (-θ) θ, Real.exp (-t ^ 2 / 2) := by
      have hpre : (WithLp.toLp 2 : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1)) ⁻¹' S θ =
          Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (-θ) θ := by
        ext v; simp only [mem_preimage, S, mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
          forall_true_left, Set.mem_Icc, abs_le]
        exact ⟨fun h i ↦ by fin_cases i; exact h, fun h ↦ h 0⟩
      have hgauss_eq : γ (S θ) = (ProbabilityTheory.gaussianReal 0 1) (Set.Icc (-θ) θ) := by
        dsimp [γ]
        rw [← ProbabilityTheory.map_pi_eq_stdGaussian,
          Measure.map_apply (WithLp.measurable_toLp 2 (Fin 1 → ℝ)) hS_meas,
          hpre, Measure.pi_pi]; simp
      rw [show p = (ProbabilityTheory.gaussianReal 0 1).real (Set.Icc (-θ) θ) by
          simp [p, γ, gaussianVol_apply, measureReal_def, hgauss_eq], MeasureTheory.measureReal_def,
        ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Icc (-θ) θ),
        ENNReal.toReal_ofReal (integral_nonneg fun x ↦ gaussianPDFReal_nonneg 0 1 x)]
      have hpdf : ∀ t : ℝ,
          gaussianPDFReal 0 1 t = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-t ^ 2 / 2) := by
        intro t; rw [gaussianPDFReal]; simp [one_div]
      simp_rw [hpdf]; rw [MeasureTheory.integral_const_mul]
    have hconst : 0 ≤ 1 / Real.sqrt (2 * Real.pi) := by positivity
    have hint_c (c : ℝ) : ∫ _ in Set.Icc (-θ) θ, c = 2 * θ * c := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      simp [smul_eq_mul, sub_neg_eq_add, two_mul]
    have hexp_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) (Set.Icc (-θ) θ) :=
      (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)).integrableOn_Icc
    have hp_upper : p ≤ (2 / Real.sqrt (2 * Real.pi)) * θ := by
      have hint_le : ∫ t in Set.Icc (-θ) θ, Real.exp (-t ^ 2 / 2) ≤ 2 * θ :=
        (setIntegral_mono_on hexp_int (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
          fun t _ ↦ Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])).trans_eq
          (by rw [hint_c 1, mul_one])
      rw [hp_eq]; exact (mul_le_mul_of_nonneg_left hint_le hconst).trans_eq (by ring)
    have hp_lower : c₀ * θ ≤ p := by
      have hint_ge : 2 * θ * Real.exp (-1 / 2) ≤ ∫ t in Set.Icc (-θ) θ, Real.exp (-t ^ 2 / 2) :=
        (hint_c (Real.exp (-1 / 2))).symm.trans_le (setIntegral_mono_on
          (integrableOn_const measure_Icc_lt_top.ne) hexp_int measurableSet_Icc
          fun t ht ↦ Real.exp_le_exp.mpr (by
            have : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
            linarith))
      rw [hp_eq]
      exact (by dsimp [c₀]; ring : c₀ * θ =
        (1 / Real.sqrt (2 * Real.pi)) * (2 * θ * Real.exp (-1 / 2))).trans_le
        (mul_le_mul_of_nonneg_left hint_ge hconst)
    have hp_half : p ≤ 1 / 2 := by
      have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
        (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm.trans_le
          (Real.sqrt_le_sqrt (by linarith [Real.two_le_pi]))
      exact hp_upper.trans ((by gcongr : (2 / Real.sqrt (2 * Real.pi)) * θ ≤
        (2 / 2) * (1 / 2)).trans_eq (by norm_num))
    have hvar_ge : (c₀ / 2) * θ ≤ ProbabilityTheory.variance f γ := by
      rw [hvar_eq]
      linarith [mul_le_mul hp_lower (by linarith : 1 / 2 ≤ 1 - p) (by norm_num)
        (gaussianVol_nonneg 1 (S θ))]
    have hnum :
        Real.sqrt c₀ * Real.sqrt θ ≤ Real.sqrt 2 * Real.sqrt (ProbabilityTheory.variance f γ) := by
      rw [← Real.sqrt_mul hc₀.le, ← Real.sqrt_mul two_pos.le]; exact Real.sqrt_le_sqrt (by linarith)
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hnum hθ0.le)
    rw [div_eq_div_iff (Real.sqrt_ne_zero'.mpr hθ0) hθ0.ne', mul_assoc,
      Real.mul_self_sqrt hθ0.le]
  have hsqrt_tendsto : Tendsto (fun θ : ℝ ↦ Real.sqrt θ) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(by convert (Real.continuous_sqrt.tendsto 0).mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))); exact Real.sqrt_zero.symm),
        eventually_nhdsWithin_of_forall fun _ (hθ : 0 < _) ↦ Real.sqrt_pos.mpr hθ⟩
  refine tendsto_atTop_mono' (𝓝[>] 0) hlower_ev ?_
  simpa [div_eq_mul_inv] using
    Tendsto.const_mul_atTop (Real.sqrt_pos.mpr hc₀) (tendsto_inv_nhdsGT_zero.comp hsqrt_tendsto)

end Papers.arxiv_2508_20079
