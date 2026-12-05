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

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Papers.arxiv_2508_08562.Defs
public import Papers.arxiv_2508_08562.SphericalHarmonics

import PaperLib.Analysis.Approximation.LegendreProjection
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Continuous-Kernel Spherical Integrals and Riemann-Sum $L^2(\mathbb{P})$ Theory

Develops measurability, $L^2(\mathbb{P})$ integrability, zero mean, exact Fubini covariance
formulas, and joint Gaussianity for continuous-kernel spherical integrals
$\omega \mapsto \int_{\mathbb{S}^2} T(z, \omega) K(z)\,d\mu_{\mathbb{S}^2}(z)$ via Riemann-sum
approximations on finite partitions of $\mathbb{S}^2$.

## Main declarations

* `Papers.arxiv_2508_08562.sphericalKernelIntegral`,
  `Papers.arxiv_2508_08562.sphericalKernelIntegral_def`:
  continuous-kernel spherical integral of a spherical random field.
* `Papers.arxiv_2508_08562.measurable_sphericalKernelIntegral`,
  `Papers.arxiv_2508_08562.memLp_two_sphericalKernelIntegral`,
  `Papers.arxiv_2508_08562.integral_sphericalKernelIntegral_eq_zero`:
  measurability, $L^2(\mathbb{P})$ membership, and centeredness.
* `Papers.arxiv_2508_08562.integral_sphericalKernelIntegral_mul`,
  `Papers.arxiv_2508_08562.integral_sphericalKernelIntegral_mul_right`,
  `Papers.arxiv_2508_08562.isGaussianProcess_fieldOrKernel`:
  exact covariance formulas and joint Gaussianity with the field $T$.

## Source correspondence

* `Final_Paper.tex` (Section 2.2, lines 200–213).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2508_08562

open scoped Papers.arxiv_2508_08562

/-- Continuous-kernel spherical integral
$\int_{\mathbb{S}^2} T(z, \omega) K(z)\,d\mu_{\mathbb{S}^2}(z)$. -/
def sphericalKernelIntegral {Ω : Type*} (T : Sphere2 → Ω → ℝ) (K : C(Sphere2, ℝ))
    (ω : Ω) : ℝ :=
  ∫ z : Sphere2, T z ω * K z ∂μS2

/-- Definitional unfolding of `sphericalKernelIntegral`. -/
theorem sphericalKernelIntegral_def {Ω : Type*} (T : Sphere2 → Ω → ℝ) (K : C(Sphere2, ℝ))
    (ω : Ω) :
    sphericalKernelIntegral T K ω = ∫ z : Sphere2, T z ω * K z ∂μS2 := by rfl

private lemma compactSpace_sphere2_local : CompactSpace Sphere2 :=
  isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)

private structure SpherePartition (m : ℕ) where
  n : ℕ
  pt : Fin n → Sphere2
  cell : Fin n → Set Sphere2
  measurableSet_cell : ∀ i, MeasurableSet (cell i)
  pairwise_disjoint : Pairwise (fun i j ↦ Disjoint (cell i) (cell j))
  iUnion_eq : (⋃ i : Fin n, cell i) = Set.univ
  dist_lt : ∀ i, ∀ z ∈ cell i, dist z (pt i) < 1 / ((m : ℝ) + 1)

private lemma exists_spherePartition (m : ℕ) : Nonempty (SpherePartition m) := by
  classical
  have : CompactSpace Sphere2 := compactSpace_sphere2_local
  let r : ℝ := 1 / ((m : ℝ) + 1); have hr : 0 < r := by positivity
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun z : Sphere2 ↦ Metric.ball z r)
    (fun _ ↦ Metric.isOpen_ball) (fun z _ ↦ Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self hr⟩)
  let e := t.equivFin; let pt : Fin t.card → Sphere2 := fun i ↦ (e.symm i).1
  let cell : Fin t.card → Set Sphere2 := fun i ↦
    Metric.ball (pt i) r \ ⋃ (j : Fin t.card) (_ : j < i), Metric.ball (pt j) r
  refine ⟨⟨t.card, pt, cell, fun i ↦ MeasurableSet.diff measurableSet_ball
      (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_ball),
    fun i j hij ↦ Set.disjoint_left.mpr fun z hzi hzj ↦ ?_, ?_, fun _ _ hz ↦
      Metric.mem_ball.mp hz.1⟩⟩
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hzj.2 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hlt, hzi.1⟩⟩)
    · exact hzi.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hgt, hzj.1⟩⟩)
  · ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨y, hy, hyz⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ z))
    let S : Finset (Fin t.card) := Finset.univ.filter (fun i ↦ z ∈ Metric.ball (pt i) r)
    have hS : S.Nonempty :=
      ⟨e ⟨y, hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [pt] using hyz⟩⟩
    refine ⟨S.min' hS, (Finset.mem_filter.mp (Finset.min'_mem S hS)).2, ?_⟩
    simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
    exact fun j hj hzj ↦
      (not_le_of_gt hj) (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzj⟩))

private def kernelRiemannSum {Ω : Type*} (T : Sphere2 → Ω → ℝ) (K : C(Sphere2, ℝ))
    {m : ℕ} (p : SpherePartition m) (ω : Ω) : ℝ :=
  ∑ i : Fin p.n, μS2.real (p.cell i) * (T (p.pt i) ω * K (p.pt i))

private lemma sum_measureReal_spherePartition {m : ℕ} (p : SpherePartition m) :
    ∑ i : Fin p.n, μS2.real (p.cell i) = 4 * Real.pi := by
  have h := measureReal_iUnion_fintype (μ := μS2) p.pairwise_disjoint p.measurableSet_cell
    (fun i ↦ measure_ne_top μS2 _)
  rw [p.iUnion_eq, μS2_real_univ] at h; exact h.symm

private lemma abs_integral_sub_riemannSum_le {m : ℕ} (p : SpherePartition m)
    {g : Sphere2 → ℝ} (hg : Continuous g) {ε : ℝ}
    (hosc : ∀ z w : Sphere2, dist z w < 1 / ((m : ℝ) + 1) → |g z - g w| ≤ ε) :
    |∫ z : Sphere2, g z ∂μS2 - ∑ i : Fin p.n, μS2.real (p.cell i) * g (p.pt i)| ≤
      (4 * Real.pi) * ε := by
  have : CompactSpace Sphere2 := compactSpace_sphere2_local
  have hg_int : Integrable g μS2 := hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_eq : ∫ z : Sphere2, g z ∂μS2 = ∑ i : Fin p.n, ∫ z in p.cell i, g z ∂μS2 := by
    have hu := integral_iUnion_fintype (μ := μS2) (f := g) p.measurableSet_cell
      p.pairwise_disjoint (fun _ ↦ hg_int.integrableOn)
    rwa [p.iUnion_eq, Measure.restrict_univ] at hu
  have hdiff_eq :
      ∫ z : Sphere2, g z ∂μS2 - ∑ i : Fin p.n, μS2.real (p.cell i) * g (p.pt i) =
        ∑ i : Fin p.n, ∫ z in p.cell i, (g z - g (p.pt i)) ∂μS2 := by
    rw [hint_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← smul_eq_mul, ← setIntegral_const, ← integral_sub hg_int.integrableOn integrableOn_const]
  rw [hdiff_eq]
  calc |∑ i : Fin p.n, ∫ z in p.cell i, (g z - g (p.pt i)) ∂μS2|
      ≤ ∑ i : Fin p.n, |∫ z in p.cell i, (g z - g (p.pt i)) ∂μS2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin p.n, ∫ z in p.cell i, |g z - g (p.pt i)| ∂μS2 :=
        Finset.sum_le_sum fun _ _ ↦ abs_integral_le_integral_abs
    _ ≤ ∑ i : Fin p.n, ∫ _ in p.cell i, ε ∂μS2 := Finset.sum_le_sum fun i _ ↦
        setIntegral_mono_on (hg_int.integrableOn.sub integrableOn_const).abs integrableOn_const
          (p.measurableSet_cell i) fun z hz ↦ hosc z (p.pt i) (p.dist_lt i z hz)
    _ = (4 * Real.pi) * ε := by
        simp_rw [setIntegral_const, smul_eq_mul, ← Finset.sum_mul, sum_measureReal_spherePartition]

private lemma exists_riemannSum_close {g : Sphere2 → ℝ} (hg : Continuous g)
    (p : (m : ℕ) → SpherePartition m) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m ≥ N,
      |∑ i : Fin (p m).n, μS2.real ((p m).cell i) * g ((p m).pt i) -
        ∫ z : Sphere2, g z ∂μS2| < ε := by
  have : CompactSpace Sphere2 := compactSpace_sphere2_local
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hg) (ε / (4 * Real.pi + 1)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos; refine ⟨N, fun m hm ↦ ?_⟩
  have hm_lt : 1 / ((m : ℝ) + 1) < δ := (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.succ_le_succ hm)).trans_lt hN
  rw [abs_sub_comm]
  refine (abs_integral_sub_riemannSum_le (p m) hg
    fun z w hzw ↦ (hδ (hzw.trans hm_lt)).le).trans_lt ?_
  rw [show (4 * Real.pi) * (ε / (4 * Real.pi + 1)) =
      ε * ((4 * Real.pi) / (4 * Real.pi + 1)) by ring]
  exact mul_lt_of_lt_one_right hε ((div_lt_one (by positivity)).mpr (by linarith))

private lemma kernelRiemannSum_tendsto_pointwise {Ω : Type*} {T : Sphere2 → Ω → ℝ}
    (K : C(Sphere2, ℝ)) (p : (m : ℕ) → SpherePartition m) {ω : Ω}
    (hcont : Continuous (fun z : Sphere2 ↦ T z ω)) :
    Tendsto (fun m : ℕ ↦ kernelRiemannSum T K (p m) ω) atTop
      (𝓝 (sphericalKernelIntegral T K ω)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  simpa [kernelRiemannSum, sphericalKernelIntegral, Real.dist_eq] using
    exists_riemannSum_close (hcont.mul K.continuous) p hε

private lemma continuous_integral_sphere {F : Sphere2 → Sphere2 → ℝ}
    (hF : Continuous (Function.uncurry F)) :
    Continuous (fun z : Sphere2 ↦ ∫ w : Sphere2, F z w ∂μS2) := by
  have : CompactSpace Sphere2 := compactSpace_sphere2_local
  rw [Metric.continuous_iff]; intro z η hη
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hF) (η / (4 * Real.pi + 1)) (by positivity)
  simp only [Function.uncurry, Real.dist_eq] at hδ; refine ⟨δ, hδ_pos, fun z' hz' ↦ ?_⟩
  have hF_int (u : Sphere2) : Integrable (F u) μS2 :=
    (hF.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [Real.dist_eq, ← integral_sub (hF_int z') (hF_int z)]
  refine (calc |∫ w : Sphere2, (F z' w - F z w) ∂μS2|
      ≤ ∫ w : Sphere2, |F z' w - F z w| ∂μS2 := abs_integral_le_integral_abs
    _ ≤ ∫ _ : Sphere2, (η / (4 * Real.pi + 1)) ∂μS2 := integral_mono
        ((hF_int z').sub (hF_int z)).abs (integrable_const _) fun w ↦ by
          have hp : dist (z', w) (z, w) < δ := by
            rw [Prod.dist_eq, max_lt_iff]; exact ⟨hz', (dist_self w).symm ▸ hδ_pos⟩
          exact (hδ hp).le
    _ = (4 * Real.pi) * (η / (4 * Real.pi + 1)) := by
        rw [integral_const, μS2_real_univ, smul_eq_mul]).trans_lt ?_
  rw [show (4 * Real.pi) * (η / (4 * Real.pi + 1)) =
    η * ((4 * Real.pi) / (4 * Real.pi + 1)) by ring]
  exact mul_lt_of_lt_one_right hη ((div_lt_one (by positivity)).mpr (by linarith))

private lemma abs_double_integral_sub_riemannSum_le
    {m₁ m₂ : ℕ} (p₁ : SpherePartition m₁) (p₂ : SpherePartition m₂)
    {F : Sphere2 → Sphere2 → ℝ} (hF : Continuous (Function.uncurry F)) {ε : ℝ}
    (hosc : ∀ z z' w w' : Sphere2,
      dist z z' < 1 / ((m₁ : ℝ) + 1) → dist w w' < 1 / ((m₂ : ℝ) + 1) → |F z w - F z' w'| ≤ ε) :
    |∫ z : Sphere2, ∫ w : Sphere2, F z w ∂μS2 ∂μS2 -
      ∑ i : Fin p₁.n, ∑ j : Fin p₂.n,
        μS2.real (p₁.cell i) * μS2.real (p₂.cell j) * F (p₁.pt i) (p₂.pt j)| ≤
      2 * (4 * Real.pi) ^ 2 * ε := by
  have : CompactSpace Sphere2 := compactSpace_sphere2_local
  let I₂ : Sphere2 → ℝ := fun z ↦ ∫ w : Sphere2, F z w ∂μS2
  let S₂ : Sphere2 → ℝ := fun z ↦ ∑ j : Fin p₂.n, μS2.real (p₂.cell j) * F z (p₂.pt j)
  have hI₂_int : Integrable I₂ μS2 :=
    (continuous_integral_sphere hF).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hF_col (j : Fin p₂.n) : Integrable (fun z : Sphere2 ↦ F z (p₂.pt j)) μS2 :=
    (hF.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hS₂_int : Integrable S₂ μS2 :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hF_col j).const_mul _
  have h1 : |∫ z : Sphere2, I₂ z ∂μS2 - ∫ z : Sphere2, S₂ z ∂μS2| ≤ (4 * Real.pi) ^ 2 * ε := by
    rw [← integral_sub hI₂_int hS₂_int]
    calc |∫ z : Sphere2, (I₂ z - S₂ z) ∂μS2|
        ≤ ∫ z : Sphere2, |I₂ z - S₂ z| ∂μS2 := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Sphere2, (4 * Real.pi) * ε ∂μS2 := integral_mono
          (hI₂_int.sub hS₂_int).abs (integrable_const _) fun z ↦
          abs_integral_sub_riemannSum_le p₂ (hF.comp (continuous_const.prodMk continuous_id))
            fun w w' hw ↦ hosc z z w w'
              (by simpa [dist_self] using (by positivity : (0 : ℝ) < 1 / ((m₁ : ℝ) + 1))) hw
      _ = (4 * Real.pi) ^ 2 * ε := by rw [integral_const, μS2_real_univ, smul_eq_mul]; ring
  have h2 : |∫ z : Sphere2, S₂ z ∂μS2 - ∑ i : Fin p₁.n, ∑ j : Fin p₂.n,
      μS2.real (p₁.cell i) * μS2.real (p₂.cell j) * F (p₁.pt i) (p₂.pt j)| ≤
      (4 * Real.pi) ^ 2 * ε := by
    rw [show ∫ z : Sphere2, S₂ z ∂μS2 =
        ∑ j : Fin p₂.n, μS2.real (p₂.cell j) * ∫ z : Sphere2, F z (p₂.pt j) ∂μS2 by
      simp only [S₂, integral_finsetSum Finset.univ fun j _ ↦ (hF_col j).const_mul _]
      exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _,
      Finset.sum_comm, show ∑ j : Fin p₂.n, ∑ i : Fin p₁.n,
        μS2.real (p₁.cell i) * μS2.real (p₂.cell j) * F (p₁.pt i) (p₂.pt j) =
        ∑ j : Fin p₂.n, μS2.real (p₂.cell j) *
          ∑ i : Fin p₁.n, μS2.real (p₁.cell i) * F (p₁.pt i) (p₂.pt j) from
      Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring,
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j : Fin p₂.n, |μS2.real (p₂.cell j) * ∫ z : Sphere2, F z (p₂.pt j) ∂μS2 -
          μS2.real (p₂.cell j) * ∑ i : Fin p₁.n, μS2.real (p₁.cell i) * F (p₁.pt i) (p₂.pt j)|
        ≤ ∑ j : Fin p₂.n, μS2.real (p₂.cell j) * ((4 * Real.pi) * ε) :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [← mul_sub, abs_mul, abs_of_nonneg measureReal_nonneg]
            exact mul_le_mul_of_nonneg_left (abs_integral_sub_riemannSum_le p₁
              (hF.comp (continuous_id.prodMk continuous_const)) fun z z' hz ↦ hosc z z'
              (p₂.pt j) (p₂.pt j) hz
              (by simpa [dist_self] using (by positivity : (0 : ℝ) < 1 / ((m₂ : ℝ) + 1))))
              measureReal_nonneg
      _ = (4 * Real.pi) ^ 2 * ε := by
          rw [← Finset.sum_mul, sum_measureReal_spherePartition]; ring
  calc |∫ z : Sphere2, ∫ w : Sphere2, F z w ∂μS2 ∂μS2 -
        ∑ i : Fin p₁.n, ∑ j : Fin p₂.n,
          μS2.real (p₁.cell i) * μS2.real (p₂.cell j) * F (p₁.pt i) (p₂.pt j)|
      = |(∫ z : Sphere2, I₂ z ∂μS2 - ∫ z : Sphere2, S₂ z ∂μS2) +
        (∫ z : Sphere2, S₂ z ∂μS2 - ∑ i : Fin p₁.n, ∑ j : Fin p₂.n,
          μS2.real (p₁.cell i) * μS2.real (p₂.cell j) * F (p₁.pt i) (p₂.pt j))| := by
        dsimp [I₂]; ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-- Continuity of the covariance kernel $(x, y) \mapsto \mathbb{E}[T(x) T(y)]$ on
$\mathbb{S}^2 \times \mathbb{S}^2$. -/
theorem continuous_covariance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C) :
    Continuous (fun q : Sphere2 × Sphere2 ↦ ∫ ω, T q.1 ω * T q.2 ω ∂P) := by
  have heq : (fun q : Sphere2 × Sphere2 ↦ ∫ ω, T q.1 ω * T q.2 ω ∂P) =
      fun q ↦ ∑' ℓ : ℕ, C ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) *
        (Polynomial.legendre ℓ).eval (@inner ℝ _ _ q.1.1 q.2.1) := funext fun q ↦
    hT.covariance_eq q.1 q.2
  rw [heq]
  refine continuous_tsum (u := fun ℓ : ℕ ↦ C ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)))
    (fun ℓ ↦ continuous_const.mul ((continuous_legendrePoly ℓ).comp
      ((continuous_subtype_val.comp continuous_fst).inner
        (continuous_subtype_val.comp continuous_snd)))) hT.spectrum_summable fun ℓ q ↦ ?_
  have hw : 0 ≤ C ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) :=
    mul_nonneg (hT.spectrum_nonneg ℓ) (by positivity)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
  exact mul_le_of_le_one_right hw
    (Polynomial.abs_legendre_eval_le_one ℓ (inner_mem_Icc_sphere2 q.1 q.2))

private lemma integral_abs_mul_le_sqrt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ ω, |f ω * g ω| ∂P ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) * Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have h := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (h2 ▸ hf) (h2 ▸ hg)
  simp only [Real.norm_eq_abs, ← abs_mul, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at h
  exact h

private lemma memLp_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      convert (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) using 1
      ext ω; exact Finset.sum_insert ha

private lemma tendsto_integral_mul_of_tendsto_l2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : ℕ → Ω → ℝ} {f₀ g₀ : Ω → ℝ}
    (hf : ∀ m, MemLp (f m) 2 P) (hf₀ : MemLp f₀ 2 P)
    (hg : ∀ m, MemLp (g m) 2 P) (hg₀ : MemLp g₀ 2 P)
    (hfl2 : Tendsto (fun m ↦ ∫ ω, (f m ω - f₀ ω) ^ 2 ∂P) atTop (𝓝 0))
    (hgl2 : Tendsto (fun m ↦ ∫ ω, (g m ω - g₀ ω) ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫ ω, f m ω * g m ω ∂P) atTop (𝓝 (∫ ω, f₀ ω * g₀ ω ∂P)) := by
  have hbound (m : ℕ) : |∫ ω, f m ω * g m ω ∂P - ∫ ω, f₀ ω * g₀ ω ∂P| ≤
      Real.sqrt (∫ ω, (f m ω - f₀ ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (g m ω - g₀ ω) ^ 2 ∂P) +
      Real.sqrt (∫ ω, (f m ω - f₀ ω) ^ 2 ∂P) * Real.sqrt (∫ ω, g₀ ω ^ 2 ∂P) +
      Real.sqrt (∫ ω, f₀ ω ^ 2 ∂P) * Real.sqrt (∫ ω, (g m ω - g₀ ω) ^ 2 ∂P) := by
    have hd₁ := (hf m).sub hf₀; have hd₂ := (hg m).sub hg₀
    have hi₁ : Integrable (fun ω ↦ (f m ω - f₀ ω) * (g m ω - g₀ ω)) P := hd₁.integrable_mul hd₂
    have hi₂ : Integrable (fun ω ↦ (f m ω - f₀ ω) * g₀ ω) P := hd₁.integrable_mul hg₀
    have hi₁₂ : Integrable
        (fun ω ↦ (f m ω - f₀ ω) * (g m ω - g₀ ω) + (f m ω - f₀ ω) * g₀ ω) P := hi₁.add hi₂
    have hi₃ : Integrable (fun ω ↦ f₀ ω * (g m ω - g₀ ω)) P := hf₀.integrable_mul hd₂
    have hfgm : Integrable (fun ω ↦ f m ω * g m ω) P := (hf m).integrable_mul (hg m)
    have hfg0 : Integrable (fun ω ↦ f₀ ω * g₀ ω) P := hf₀.integrable_mul hg₀
    rw [← integral_sub hfgm hfg0,
      show (fun ω ↦ f m ω * g m ω - f₀ ω * g₀ ω) = fun ω ↦
        ((f m ω - f₀ ω) * (g m ω - g₀ ω) + (f m ω - f₀ ω) * g₀ ω) +
          f₀ ω * (g m ω - g₀ ω) from funext fun ω ↦ by ring,
      integral_add hi₁₂ hi₃, integral_add hi₁ hi₂]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      (abs_integral_le_integral_abs.trans (integral_abs_mul_le_sqrt hd₁ hd₂))
      (abs_integral_le_integral_abs.trans (integral_abs_mul_le_sqrt hd₁ hg₀))))
      (abs_integral_le_integral_abs.trans (integral_abs_mul_le_sqrt hf₀ hd₂)))
  have hsf := Real.sqrt_zero ▸ Real.continuous_sqrt.continuousAt.tendsto.comp hfl2
  have hsg := Real.sqrt_zero ▸ Real.continuous_sqrt.continuousAt.tendsto.comp hgl2
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_)
  simpa using ((hsf.mul hsg).add (hsf.mul tendsto_const_nhds)).add (tendsto_const_nhds.mul hsg)

private lemma memLp_two_kernelRiemannSum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (K : C(Sphere2, ℝ)) {m : ℕ} (p : SpherePartition m) :
    MemLp (kernelRiemannSum T K p) 2 P :=
  memLp_finset_sum Finset.univ fun i _ ↦ by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (hT.memLp_two (p.pt i)).const_mul (μS2.real (p.cell i) * K (p.pt i))

private lemma measurable_kernelRiemannSum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (K : C(Sphere2, ℝ)) {m : ℕ} (p : SpherePartition m) :
    Measurable (kernelRiemannSum T K p) :=
  Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.mul ((hT.measurable (p.pt i)).mul measurable_const)

private lemma integral_kernelRiemannSum_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (K : C(Sphere2, ℝ)) {m : ℕ} (p : SpherePartition m) :
    ∫ ω, kernelRiemannSum T K p ω ∂P = 0 := by
  dsimp [kernelRiemannSum]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    ((hT.memLp_two (p.pt i)).integrable one_le_two |>.mul_const _).const_mul _]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [integral_const_mul, integral_mul_const, hT.integral_eq_zero (p.pt i), zero_mul, mul_zero]

private lemma integral_kernelRiemannSum_mul_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (K₁ K₂ : C(Sphere2, ℝ)) {m₁ m₂ : ℕ} (p₁ : SpherePartition m₁) (p₂ : SpherePartition m₂) :
    ∫ ω, kernelRiemannSum T K₁ p₁ ω * kernelRiemannSum T K₂ p₂ ω ∂P =
      ∑ i : Fin p₁.n, ∑ j : Fin p₂.n,
        μS2.real (p₁.cell i) * μS2.real (p₂.cell j) *
          (K₁ (p₁.pt i) * K₂ (p₂.pt j) * ∫ ω, T (p₁.pt i) ω * T (p₂.pt j) ω ∂P) := by
  let c (i : Fin p₁.n) (j : Fin p₂.n) : ℝ :=
    μS2.real (p₁.cell i) * μS2.real (p₂.cell j) * K₁ (p₁.pt i) * K₂ (p₂.pt j)
  have hint (i : Fin p₁.n) (j : Fin p₂.n) :
      Integrable (fun ω ↦ c i j * (T (p₁.pt i) ω * T (p₂.pt j) ω)) P :=
    ((hT.memLp_two (p₁.pt i)).integrable_mul (hT.memLp_two (p₂.pt j))).const_mul _
  simp_rw [kernelRiemannSum, Finset.sum_mul, Finset.mul_sum, show ∀ ω i j,
      μS2.real (p₁.cell i) * (T (p₁.pt i) ω * K₁ (p₁.pt i)) *
        (μS2.real (p₂.cell j) * (T (p₂.pt j) ω * K₂ (p₂.pt j))) =
      c i j * (T (p₁.pt i) ω * T (p₂.pt j) ω) from fun ω i j ↦ by dsimp [c]; ring]
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul]; dsimp [c]; ring

private lemma kernelRiemannSum_mul_close
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (K₁ K₂ : C(Sphere2, ℝ)) (p₁ : (m : ℕ) → SpherePartition m)
    (p₂ : (m : ℕ) → SpherePartition m) :
    ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      |∫ ω, kernelRiemannSum T K₁ (p₁ m) ω * kernelRiemannSum T K₂ (p₂ n) ω ∂P -
        ∫ z : Sphere2, ∫ w : Sphere2,
          K₁ z * K₂ w * (∫ ω, T z ω * T w ω ∂P) ∂μS2 ∂μS2| ≤ ε := by
  have : CompactSpace Sphere2 := compactSpace_sphere2_local
  let F : Sphere2 → Sphere2 → ℝ := fun z w ↦ K₁ z * K₂ w * ∫ ω, T z ω * T w ω ∂P
  have hF_cont : Continuous (Function.uncurry F) :=
    ((K₁.continuous.comp continuous_fst).mul (K₂.continuous.comp continuous_snd)).mul
      (continuous_covariance hT)
  intro ε hε; let denom : ℝ := 2 * (4 * Real.pi) ^ 2 + 1
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hF_cont) (ε / denom) (by positivity)
  simp only [Function.uncurry, Real.dist_eq] at hδ
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos; refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hm_lt : 1 / ((m : ℝ) + 1) < δ := (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.succ_le_succ hm)).trans_lt hN
  have hn_lt : 1 / ((n : ℝ) + 1) < δ := (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.succ_le_succ hn)).trans_lt hN
  have hbound := abs_double_integral_sub_riemannSum_le (p₁ m) (p₂ n) hF_cont
    fun z z' w w' hzz' hww' ↦ by
      have hp : dist (z, w) (z', w') < δ := by
        rw [Prod.dist_eq, max_lt_iff]; exact ⟨hzz'.trans hm_lt, hww'.trans hn_lt⟩
      exact (hδ hp).le
  rw [← integral_kernelRiemannSum_mul_eq hT K₁ K₂ (p₁ m) (p₂ n), abs_sub_comm] at hbound
  refine hbound.trans ?_
  rw [show 2 * (4 * Real.pi) ^ 2 * (ε / denom) = ε * ((2 * (4 * Real.pi) ^ 2) / denom) by ring]
  exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).mpr (by dsimp [denom]; linarith))

private lemma kernelRiemannSum_l2_cauchy
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (K : C(Sphere2, ℝ)) (p : (m : ℕ) → SpherePartition m) :
    ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ∫ ω, (kernelRiemannSum T K (p m) ω - kernelRiemannSum T K (p n) ω) ^ 2 ∂P ≤ ε := by
  intro ε hε; obtain ⟨N, hN⟩ := kernelRiemannSum_mul_close hT K K p p (ε / 4) (by positivity)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hm_mem := memLp_two_kernelRiemannSum hT K (p m)
  have hn_mem := memLp_two_kernelRiemannSum hT K (p n)
  have hi1 : Integrable (fun ω ↦
      kernelRiemannSum T K (p m) ω * kernelRiemannSum T K (p m) ω) P :=
    hm_mem.integrable_mul hm_mem
  have hi2 : Integrable (fun ω ↦
      2 * (kernelRiemannSum T K (p m) ω * kernelRiemannSum T K (p n) ω)) P :=
    (hm_mem.integrable_mul hn_mem).const_mul 2
  have hi12 : Integrable (fun ω ↦
      kernelRiemannSum T K (p m) ω * kernelRiemannSum T K (p m) ω -
        2 * (kernelRiemannSum T K (p m) ω * kernelRiemannSum T K (p n) ω)) P := hi1.sub hi2
  have hi3 : Integrable (fun ω ↦
      kernelRiemannSum T K (p n) ω * kernelRiemannSum T K (p n) ω) P :=
    hn_mem.integrable_mul hn_mem
  rw [show (fun ω ↦ (kernelRiemannSum T K (p m) ω - kernelRiemannSum T K (p n) ω) ^ 2) =
      fun ω ↦ (kernelRiemannSum T K (p m) ω * kernelRiemannSum T K (p m) ω -
        2 * (kernelRiemannSum T K (p m) ω * kernelRiemannSum T K (p n) ω)) +
        kernelRiemannSum T K (p n) ω * kernelRiemannSum T K (p n) ω from funext fun ω ↦ by ring,
    integral_add hi12 hi3, integral_sub hi1 hi2, integral_const_mul]
  linarith [(abs_le.mp (hN m hm m hm)).2, (abs_le.mp (hN m hm n hn)).1,
    (abs_le.mp (hN n hn n hn)).2]

private lemma memLp_two_and_tendsto_l2_of_cauchy
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : ℕ → Ω → ℝ} {S₀ : Ω → ℝ}
    (hmeas : ∀ m, Measurable (S m)) (hmem : ∀ m, MemLp (S m) 2 P)
    (hpt : ∀ ω, Tendsto (fun m ↦ S m ω) atTop (𝓝 (S₀ ω)))
    (hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∫ ω, (S m ω - S n ω) ^ 2 ∂P ≤ ε) :
    Measurable S₀ ∧ MemLp S₀ 2 P ∧
      Tendsto (fun m ↦ ∫ ω, (S m ω - S₀ ω) ^ 2 ∂P) atTop (𝓝 0) := by
  have hS₀_meas : Measurable S₀ := measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.mpr hpt)
  have hfatou : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N,
      Integrable (fun ω ↦ (S m ω - S₀ ω) ^ 2) P ∧ ∫ ω, (S m ω - S₀ ω) ^ 2 ∂P ≤ ε := by
    intro ε hε; obtain ⟨N, hN⟩ := hcauchy ε hε; refine ⟨N, fun m hm ↦ ?_⟩
    have hliminf : ∫⁻ ω, ENNReal.ofReal ((S m ω - S₀ ω) ^ 2) ∂P ≤
        liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal ((S m ω - S n ω) ^ 2) ∂P) atTop := by
      rw [show (fun ω ↦ ENNReal.ofReal ((S m ω - S₀ ω) ^ 2)) =
          fun ω ↦ liminf (fun n ↦ ENNReal.ofReal ((S m ω - S n ω) ^ 2)) atTop from funext fun ω ↦
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((tendsto_const_nhds.sub (hpt ω)).pow 2)).liminf_eq.symm]
      exact lintegral_liminf_le' fun n ↦
        (ENNReal.measurable_ofReal.comp (((hmeas m).sub (hmeas n)).pow_const 2)).aemeasurable
    have hlim_le : liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal ((S m ω - S n ω) ^ 2) ∂P) atTop ≤
        ENNReal.ofReal ε := by
      refine Filter.liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
      obtain ⟨n, hbn, hnc⟩ := (hb.and (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦
        (ofReal_integral_eq_lintegral_ofReal (((hmem m).sub (hmem n)).integrable_sq)
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).symm.trans_le
          (ENNReal.ofReal_le_ofReal (hN m hm n hn))⟩)).exists
      exact hbn.trans hnc
    have hint : Integrable (fun ω ↦ (S m ω - S₀ ω) ^ 2) P :=
      ⟨((hmeas m).sub hS₀_meas).pow_const 2 |>.aestronglyMeasurable, by
        rw [HasFiniteIntegral, show (fun ω ↦ ‖(S m ω - S₀ ω) ^ 2‖ₑ) =
            fun ω ↦ ENNReal.ofReal ((S m ω - S₀ ω) ^ 2) from funext fun ω ↦ by
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]]
        exact (hliminf.trans hlim_le).trans_lt ENNReal.ofReal_lt_top⟩
    refine ⟨hint, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff hε.le,
      ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact hliminf.trans hlim_le
  obtain ⟨N₁, hN₁⟩ := hfatou 1 one_pos
  have hS₀_mem : MemLp S₀ 2 P := by
    rw [show S₀ = fun ω ↦ S N₁ ω - (S N₁ ω - S₀ ω) by ext ω; ring]
    exact (hmem N₁).sub ((memLp_two_iff_integrable_sq
      ((hmeas N₁).sub hS₀_meas).aestronglyMeasurable).mpr (hN₁ N₁ le_rfl).1)
  refine ⟨hS₀_meas, hS₀_mem, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hfatou (ε / 2) (by positivity)
  exact ⟨N, fun m hm ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact (hN m hm).2.trans_lt (by linarith)⟩

private def stdSpherePartition (m : ℕ) : SpherePartition m :=
  Classical.choice (exists_spherePartition m)

private lemma sphericalKernelIntegral_approx_data
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (K : C(Sphere2, ℝ)) :
    Measurable (sphericalKernelIntegral T K) ∧ MemLp (sphericalKernelIntegral T K) 2 P ∧
      Tendsto (fun m ↦ ∫ ω, (kernelRiemannSum T K (stdSpherePartition m) ω -
        sphericalKernelIntegral T K ω) ^ 2 ∂P) atTop (𝓝 0) :=
  memLp_two_and_tendsto_l2_of_cauchy
    (fun m ↦ measurable_kernelRiemannSum hT K (stdSpherePartition m))
    (fun m ↦ memLp_two_kernelRiemannSum hT K (stdSpherePartition m))
    (fun ω ↦ kernelRiemannSum_tendsto_pointwise K stdSpherePartition (hT.continuous_paths ω))
    (kernelRiemannSum_l2_cauchy hT K stdSpherePartition)

/-- Measurability of the continuous-kernel spherical integral
$\omega \mapsto \int_{\mathbb{S}^2} T(z, \omega) K(z)\,d\mu_{\mathbb{S}^2}(z)$. -/
theorem measurable_sphericalKernelIntegral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (K : C(Sphere2, ℝ)) : Measurable (sphericalKernelIntegral T K) :=
  (sphericalKernelIntegral_approx_data hT K).1

/-- Square-integrability of `sphericalKernelIntegral T K` in $L^2(\mathbb{P})$. -/
theorem memLp_two_sphericalKernelIntegral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (K : C(Sphere2, ℝ)) : MemLp (sphericalKernelIntegral T K) 2 P :=
  (sphericalKernelIntegral_approx_data hT K).2.1

/-- Every continuous-kernel spherical integral of a centered isotropic spherical Gaussian field
has zero expectation. -/
theorem integral_sphericalKernelIntegral_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (K : C(Sphere2, ℝ)) : ∫ ω, sphericalKernelIntegral T K ω ∂P = 0 := by
  obtain ⟨-, hmem, hl2⟩ := sphericalKernelIntegral_approx_data hT K
  have hmean := tendsto_integral_mul_of_tendsto_l2
    (fun m ↦ memLp_two_kernelRiemannSum hT K (stdSpherePartition m)) hmem
    (fun _ ↦ memLp_const (1 : ℝ)) (memLp_const (1 : ℝ)) hl2 (by simp)
  rw [show (fun m ↦ ∫ ω, kernelRiemannSum T K (stdSpherePartition m) ω * 1 ∂P) = fun _ ↦ 0 from
    funext fun m ↦ by
      simpa using integral_kernelRiemannSum_eq_zero hT K (stdSpherePartition m)] at hmean
  simpa using tendsto_nhds_unique hmean tendsto_const_nhds

/-- Exact Fubini covariance formula between two continuous-kernel spherical integrals. -/
theorem integral_sphericalKernelIntegral_mul
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (K₁ K₂ : C(Sphere2, ℝ)) :
    ∫ ω, sphericalKernelIntegral T K₁ ω * sphericalKernelIntegral T K₂ ω ∂P =
      ∫ z : Sphere2, ∫ w : Sphere2,
        K₁ z * K₂ w * (∫ ω, T z ω * T w ω ∂P) ∂μS2 ∂μS2 := by
  obtain ⟨-, hmem₁, hl2₁⟩ := sphericalKernelIntegral_approx_data hT K₁
  obtain ⟨-, hmem₂, hl2₂⟩ := sphericalKernelIntegral_approx_data hT K₂
  have h1 := tendsto_integral_mul_of_tendsto_l2
    (fun m ↦ memLp_two_kernelRiemannSum hT K₁ (stdSpherePartition m)) hmem₁
    (fun m ↦ memLp_two_kernelRiemannSum hT K₂ (stdSpherePartition m)) hmem₂ hl2₁ hl2₂
  have h2 : Tendsto (fun m ↦ ∫ ω, kernelRiemannSum T K₁ (stdSpherePartition m) ω *
      kernelRiemannSum T K₂ (stdSpherePartition m) ω ∂P) atTop
      (𝓝 (∫ z : Sphere2, ∫ w : Sphere2,
        K₁ z * K₂ w * (∫ ω, T z ω * T w ω ∂P) ∂μS2 ∂μS2)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := kernelRiemannSum_mul_close hT K₁ K₂ stdSpherePartition stdSpherePartition
      (ε / 2) (by positivity)
    exact ⟨N, fun m hm ↦ (hN m hm m hm).trans_lt (by linarith)⟩
  exact tendsto_nhds_unique h1 h2

/-- Exact covariance formula between a continuous-kernel spherical integral and a pointwise
evaluation $T(y)$. -/
theorem integral_sphericalKernelIntegral_mul_right
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (K : C(Sphere2, ℝ)) (y : Sphere2) :
    ∫ ω, sphericalKernelIntegral T K ω * T y ω ∂P =
      ∫ z : Sphere2, K z * (∫ ω, T z ω * T y ω ∂P) ∂μS2 := by
  obtain ⟨-, hmem, hl2⟩ := sphericalKernelIntegral_approx_data hT K
  have hy_mem := hT.memLp_two y
  have h1 := tendsto_integral_mul_of_tendsto_l2
    (fun m ↦ memLp_two_kernelRiemannSum hT K (stdSpherePartition m)) hmem
    (fun _ ↦ hy_mem) hy_mem hl2 (by simp)
  let g : Sphere2 → ℝ := fun z ↦ K z * ∫ ω, T z ω * T y ω ∂P
  have hg : Continuous g := K.continuous.mul
    ((continuous_covariance hT).comp (continuous_id.prodMk continuous_const))
  have h2 : Tendsto (fun m ↦ ∫ ω, kernelRiemannSum T K (stdSpherePartition m) ω * T y ω ∂P)
      atTop (𝓝 (∫ z : Sphere2, g z ∂μS2)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_riemannSum_close hg stdSpherePartition hε
    refine ⟨N, fun m hm ↦ ?_⟩
    have hint_i (i : Fin (stdSpherePartition m).n) :
        Integrable (fun ω ↦ μS2.real ((stdSpherePartition m).cell i) *
          (K ((stdSpherePartition m).pt i) *
            (T ((stdSpherePartition m).pt i) ω * T y ω))) P :=
      (((hT.memLp_two ((stdSpherePartition m).pt i)).integrable_mul hy_mem).const_mul
        (K ((stdSpherePartition m).pt i))).const_mul _
    rw [Real.dist_eq, show ∫ ω, kernelRiemannSum T K (stdSpherePartition m) ω * T y ω ∂P =
        ∑ i : Fin (stdSpherePartition m).n,
          μS2.real ((stdSpherePartition m).cell i) * g ((stdSpherePartition m).pt i) by
      rw [show (fun ω ↦ kernelRiemannSum T K (stdSpherePartition m) ω * T y ω) =
          fun ω ↦ ∑ i : Fin (stdSpherePartition m).n, μS2.real ((stdSpherePartition m).cell i) *
            (K ((stdSpherePartition m).pt i) * (T ((stdSpherePartition m).pt i) ω * T y ω)) from
        funext fun ω ↦ by
          dsimp [kernelRiemannSum]; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring]
      rw [integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
      exact Finset.sum_congr rfl fun i _ ↦ by
        dsimp [g]; rw [integral_const_mul, integral_const_mul]]
    exact hN m hm
  exact tendsto_nhds_unique h1 h2

private def stdSpherePt : Sphere2 := ⟨WithLp.toLp 2 ![1, 0, 0], by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]⟩

private lemma hasGaussianLaw_finset_linear
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    {J : Type*} [Fintype J] (pts : J → Sphere2) (coeff : J → ℝ) :
    HasGaussianLaw (fun ω ↦ ∑ j : J, coeff j * T (pts j) ω) P := by
  classical
  let F : Finset Sphere2 := Finset.univ.image pts; obtain ⟨S, hS⟩ := hT.centered_gaussian F
  let Φ : Ω → EuclideanSpace ℝ F := fun ω ↦ WithLp.toLp 2 (fun i : F ↦ T i.1 ω)
  have hΦ_meas : Measurable Φ := (EuclideanSpace.equiv F ℝ).symm.continuous.measurable.comp
    (measurable_pi_iff.mpr fun i ↦ hT.measurable i.1)
  have hLaw_Φ : HasGaussianLaw Φ P := ⟨hΦ_meas.aemeasurable, hS ▸ inferInstance⟩
  let M : EuclideanSpace ℝ F →L[ℝ] ℝ := ∑ j : J, coeff j • ((ContinuousLinearMap.proj
    ⟨pts j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩).comp
    (EuclideanSpace.equiv F ℝ).toContinuousLinearMap)
  rw [show (fun ω ↦ ∑ j : J, coeff j * T (pts j) ω) = M ∘ Φ by
    ext ω; simp [M, Φ, smul_eq_mul]]
  exact hLaw_Φ.map M

private lemma hasGaussianLaw_of_tendsto_l2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → ℝ} {W₀ : Ω → ℝ} (hG : ∀ m, HasGaussianLaw (W m) P)
    (hW₀_meas : Measurable W₀) (hW₀_mem : MemLp W₀ 2 P)
    (hpt : ∀ ω, Tendsto (fun m ↦ W m ω) atTop (𝓝 (W₀ ω)))
    (hl2 : Tendsto (fun m ↦ ∫ ω, (W m ω - W₀ ω) ^ 2 ∂P) atTop (𝓝 0)) :
    HasGaussianLaw W₀ P := by
  refine (ProbabilityTheory.hasGaussianLaw_iff_charFun_map_eq hW₀_meas.aemeasurable).mpr
    fun t ↦ ?_
  have hcf_eq (f : Ω → ℝ) (hf : AEMeasurable f P) :
      charFun (P.map f) t = ∫ ω, Complex.exp (↑(t * f ω) * Complex.I) ∂P := by
    rw [MeasureTheory.charFun_apply_real, integral_map hf (by fun_prop)]
    congr 1 with ω; simp [Complex.ofReal_mul]
  have hcf_tend : Tendsto (fun m ↦ charFun (P.map (W m)) t) atTop (𝓝 (charFun (P.map W₀) t)) := by
    simp_rw [fun m ↦ hcf_eq (W m) (hG m).aemeasurable, hcf_eq W₀ hW₀_meas.aemeasurable]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun m ↦ (by fun_prop : Measurable fun x : ℝ ↦
        Complex.exp (↑(t * x) * Complex.I)).aestronglyMeasurable.comp_aemeasurable
          (hG m).aemeasurable)
      (integrable_const 1)
      (fun m ↦ Filter.Eventually.of_forall fun ω ↦ (Complex.norm_exp_ofReal_mul_I (t * W m ω)).le)
      (Filter.Eventually.of_forall fun ω ↦ Complex.continuous_exp.continuousAt.tendsto.comp
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_const_nhds.mul (hpt ω))).mul tendsto_const_nhds))
  have hmean : Tendsto (fun m ↦ ∫ ω, W m ω ∂P) atTop (𝓝 (∫ ω, W₀ ω ∂P)) := by
    simpa using tendsto_integral_mul_of_tendsto_l2 (fun m ↦ (hG m).memLp_two) hW₀_mem
      (fun _ ↦ memLp_const (1 : ℝ)) (memLp_const (1 : ℝ)) hl2 (by simp)
  have hsq : Tendsto (fun m ↦ ∫ ω, W m ω ^ 2 ∂P) atTop (𝓝 (∫ ω, W₀ ω ^ 2 ∂P)) := by
    simpa [sq] using tendsto_integral_mul_of_tendsto_l2 (fun m ↦ (hG m).memLp_two) hW₀_mem
      (fun m ↦ (hG m).memLp_two) hW₀_mem hl2 hl2
  have hvar_eq (f : Ω → ℝ) (hf : MemLp f 2 P) :
      Var[f; P] = ∫ ω, f ω ^ 2 ∂P - (∫ ω, f ω ∂P) ^ 2 := by
    simpa [Pi.pow_apply] using ProbabilityTheory.variance_eq_sub hf
  have hvar : Tendsto (fun m ↦ Var[W m; P]) atTop (𝓝 Var[W₀; P]) := by
    simp_rw [fun m ↦ hvar_eq (W m) (hG m).memLp_two, hvar_eq W₀ hW₀_mem]
    exact hsq.sub (hmean.pow 2)
  have hrhs_eq (f : Ω → ℝ) :
      Complex.exp ((∫ ω, @inner ℝ _ _ t (f ω) ∂P : ℝ) * Complex.I -
        Var[fun ω ↦ @inner ℝ _ _ t (f ω); P] / 2) =
      Complex.exp (↑(t * ∫ ω, f ω ∂P) * Complex.I - ↑(t ^ 2 * Var[f; P]) / 2) := by
    rw [show (fun ω ↦ @inner ℝ _ _ t (f ω)) = fun ω ↦ t * f ω from
      funext fun ω ↦ by simp [mul_comm], integral_const_mul, ProbabilityTheory.variance_const_mul]
  have hrhs_tend : Tendsto (fun m ↦
      Complex.exp ((∫ ω, @inner ℝ _ _ t (W m ω) ∂P : ℝ) * Complex.I -
        Var[fun ω ↦ @inner ℝ _ _ t (W m ω); P] / 2)) atTop
      (𝓝 (Complex.exp ((∫ ω, @inner ℝ _ _ t (W₀ ω) ∂P : ℝ) * Complex.I -
        Var[fun ω ↦ @inner ℝ _ _ t (W₀ ω); P] / 2))) := by
    simp_rw [hrhs_eq]
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      (((Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul hmean)).mul tendsto_const_nhds).sub
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_const_nhds.mul hvar)).div_const 2))
  simp_rw [fun m ↦ (hG m).charFun_map_eq t] at hcf_tend
  exact tendsto_nhds_unique hcf_tend hrhs_tend

/-- Joint Gaussianity of the field $T$ and all continuous-kernel spherical integrals
$\int_{\mathbb{S}^2} T(z) K(z)\,d\mu_{\mathbb{S}^2}(z)$. -/
theorem isGaussianProcess_fieldOrKernel
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C) :
    IsGaussianProcess (Sum.elim T (fun K : C(Sphere2, ℝ) ↦ sphericalKernelIntegral T K)) P := by
  classical
  let X : Sphere2 ⊕ C(Sphere2, ℝ) → Ω → ℝ :=
    Sum.elim T (fun K : C(Sphere2, ℝ) ↦ sphericalKernelIntegral T K)
  have hX_meas (u : Sphere2 ⊕ C(Sphere2, ℝ)) : Measurable (X u) :=
    Sum.rec (fun x ↦ hT.measurable x) (fun K ↦ measurable_sphericalKernelIntegral hT K) u
  have hX_mem (u : Sphere2 ⊕ C(Sphere2, ℝ)) : MemLp (X u) 2 P :=
    Sum.rec (fun x ↦ hT.memLp_two x) (fun K ↦ memLp_two_sphericalKernelIntegral hT K) u
  refine ⟨fun I ↦ ?_⟩
  let Z : Ω → (I → ℝ) := fun ω ↦ I.restrict (X · ω)
  have hZ_meas : Measurable Z := measurable_pi_iff.mpr fun i ↦ hX_meas i.1
  refine ⟨hZ_meas.aemeasurable, ProbabilityTheory.isGaussian_of_isGaussian_map fun L ↦ ?_⟩
  rw [Measure.map_map L.continuous.measurable hZ_meas]
  let c : I → ℝ := fun i ↦ L (Pi.single i 1)
  have hL_eq : L ∘ Z = fun ω ↦ ∑ i : I, c i * X i.1 ω := by
    ext ω
    have hv : Z ω = ∑ i : I, (Z ω i) • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [Function.comp_apply, hv, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]; rfl
  rw [hL_eq]
  let app : Sphere2 ⊕ C(Sphere2, ℝ) → ℕ → Ω → ℝ :=
    Sum.elim (fun x _ ↦ T x) (fun K m ↦ kernelRiemannSum T K (stdSpherePartition m))
  let W : ℕ → Ω → ℝ := fun m ω ↦ ∑ i : I, c i * app i.1 m ω
  let W₀ : Ω → ℝ := fun ω ↦ ∑ i : I, c i * X i.1 ω
  have hG (m : ℕ) : HasGaussianLaw (W m) P := by
    let pts : I × Fin ((stdSpherePartition m).n + 1) → Sphere2 := fun ⟨i, j⟩ ↦
      Fin.cases (Sum.elim id (fun _ ↦ stdSpherePt) i.1) (stdSpherePartition m).pt j
    let coeff : I × Fin ((stdSpherePartition m).n + 1) → ℝ := fun ⟨i, j⟩ ↦
      Fin.cases (Sum.elim (fun _ ↦ c i) (fun _ ↦ 0) i.1)
        (fun k ↦ Sum.elim (fun _ ↦ 0) (fun K ↦ c i * (μS2.real ((stdSpherePartition m).cell k) *
          K ((stdSpherePartition m).pt k))) i.1) j
    rw [show W m = fun ω ↦ ∑ q : I × Fin ((stdSpherePartition m).n + 1),
        coeff q * T (pts q) ω from funext fun ω ↦ by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_succ]; cases hi : i.1 with
      | inl x => simp [app, pts, coeff, hi]
      | inr K =>
          simp only [app, Sum.elim_inr, kernelRiemannSum, pts, coeff, hi, Fin.cases_zero,
            zero_mul, zero_add, Fin.cases_succ, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring]
    exact hasGaussianLaw_finset_linear hT pts coeff
  have happ_pt (u : Sphere2 ⊕ C(Sphere2, ℝ)) (ω : Ω) :
      Tendsto (fun m ↦ app u m ω) atTop (𝓝 (X u ω)) := by
    rcases u with x | K
    · exact tendsto_const_nhds
    · exact kernelRiemannSum_tendsto_pointwise K stdSpherePartition (hT.continuous_paths ω)
  have happ_l2 (u : Sphere2 ⊕ C(Sphere2, ℝ)) :
      Tendsto (fun m ↦ ∫ ω, (app u m ω - X u ω) ^ 2 ∂P) atTop (𝓝 0) := by
    rcases u with x | K
    · simp [app, X]
    · exact (sphericalKernelIntegral_approx_data hT K).2.2
  have hW₀_mem : MemLp W₀ 2 P := memLp_finset_sum Finset.univ fun i _ ↦ (hX_mem i.1).const_mul (c i)
  have hW_l2 : Tendsto (fun m ↦ ∫ ω, (W m ω - W₀ ω) ^ 2 ∂P) atTop (𝓝 0) := by
    have hbd (m : ℕ) : ∫ ω, (W m ω - W₀ ω) ^ 2 ∂P ≤
        (Fintype.card I : ℝ) * ∑ i : I, c i ^ 2 * ∫ ω, (app i.1 m ω - X i.1 ω) ^ 2 ∂P := by
      have hint_i (i : I) : Integrable (fun ω ↦ c i ^ 2 * (app i.1 m ω - X i.1 ω) ^ 2) P := by
        have hm_i : MemLp (fun ω ↦ app i.1 m ω) 2 P := by
          rcases h : i.1 with x | K
          · simpa [app] using hT.memLp_two x
          · simpa [app] using memLp_two_kernelRiemannSum hT K (stdSpherePartition m)
        exact (hm_i.sub (hX_mem i.1)).integrable_sq.const_mul (c i ^ 2)
      calc ∫ ω, (W m ω - W₀ ω) ^ 2 ∂P
          ≤ ∫ ω, (Fintype.card I : ℝ) * ∑ i : I, c i ^ 2 * (app i.1 m ω - X i.1 ω) ^ 2 ∂P :=
            integral_mono ((hG m).memLp_two.sub hW₀_mem).integrable_sq
              ((integrable_finsetSum Finset.univ fun i _ ↦ hint_i i).const_mul _) fun ω ↦ by
              rw [show W m ω - W₀ ω = ∑ i : I, 1 * (c i * (app i.1 m ω - X i.1 ω)) by
                simp only [W, W₀, ← Finset.sum_sub_distrib, one_mul]
                exact Finset.sum_congr rfl fun i _ ↦ by ring]
              simpa [mul_pow] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I)
                (fun _ ↦ (1 : ℝ)) (fun i ↦ c i * (app i.1 m ω - X i.1 ω))
        _ = (Fintype.card I : ℝ) * ∑ i : I, c i ^ 2 * ∫ ω, (app i.1 m ω - X i.1 ω) ^ 2 ∂P := by
            rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
            congr 1; exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
    exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hbd
      (by simpa using tendsto_const_nhds.mul (tendsto_finsetSum (Finset.univ : Finset I)
        fun i _ ↦ tendsto_const_nhds.mul (happ_l2 i.1)))
  exact (hasGaussianLaw_of_tendsto_l2 hG
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (hX_meas i.1)) hW₀_mem
    (fun ω ↦ tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_const_nhds.mul (happ_pt i.1 ω))
    hW_l2).isGaussian_map

end Papers.arxiv_2508_08562
