module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Frédéric Blondeel, Lorenzo Pareschi, and Giovanni Samaey, "Collective Annealing by Switching
Temperatures: a Boltzmann-type framework", arXiv:2512.13522, https://arxiv.org/abs/2512.13522.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2512_13522.EntropyAndLaplace
public import Papers.arxiv_2512_13522.MomentEvolution

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Illustrative Counterexamples and Convention Clarifications

This module collects compiling genuine-carrier counterexamples illustrating the necessity of the
structural hypotheses and conventions in `main.tex` (`arXiv:2512.13522v2`), paired with the
corresponding theorems in the main formalization modules:

1. **Positivity condition in Lemma 2.1 (Eq. (2.8))**:
   `Papers.«arxiv-2512.13522».exists_counterexample_lemma21` (in
   `Papers/arxiv-2512.13522/ParticleDynamics.lean`) exhibits a convex quadratic objective
   $\mathcal{F}(x) = \|x\|^2$ on $\mathbb{R}^1$ and parameters satisfying the unguarded bound
   $\sigma \le a^{-1}\min\{(1-\lambda)T + \lambda T_*, (1-\mu)T + \mu T_*\}$ for which
   $T' = -9/4 < 0$, demonstrating why both the outer $T$ inside $\min$ (present in
   `arXiv:2512.13522v2` Eq. (2.8)) and the implicit nonnegativity / $|\sigma|$ convention
   (made explicit in `Papers.«arxiv-2512.13522».tempUpdate_nonneg_of_bound`) are required.
2. **Fiberwise normalization of the Boltzmann–Gibbs weight (Eq. (2.11))**:
   `Papers.«arxiv-2512.13522».not_integrableOn_gibbsWeight_omegaPhase` (in
   `Papers/arxiv-2512.13522/KineticOperators.lean`) proves that
   $(x, T) \mapsto \exp(-\mathcal{F}(x)/T)$ is not Lebesgue-integrable on
   $\Omega = \mathbb{R}^d \times (0, \infty)$ for any continuous $\mathcal{F}$, justifying the
   fiberwise normalization `Papers.«arxiv-2512.13522».fiberGibbsEquilibrium` (Eq. (2.11)) and
   `Papers.«arxiv-2512.13522».boundedTempGibbsEquilibrium`.
3. **Sign in the weak entropy-production identity (Eq. (3.3))**:
   `Papers.«arxiv-2512.13522».exists_counterexample_eq_SAentr_long` (in
   `Papers/arxiv-2512.13522/EntropyAndLaplace.lean`) exhibits a positive non-equilibrium density on
   $\mathbb{R}^1 \times (0, \infty)$ where $\langle \mathcal{L}(f), \log(f/f^\infty)\rangle < 0$
   while $+I_{\mathcal{F}}[f] > 0$, confirming the necessity of the leading minus sign in Eq. (3.3)
   (`Papers.«arxiv-2512.13522».explorationWeakSymm_log_ratio_eq_neg_fisher`).
4. **Non-closure of moment reductions without separability (Lemmas 3.1 and 3.2)**:
   `Papers.«arxiv-2512.13522».exists_counterexample_moment1_nonseparable` constructs an explicit
   non-separable probability density $f(x, T)$ on $\mathbb{R}^1 \times (0, \infty)$ with zero
   tie mass on $\mathcal{F}(x) = x_0$ for which
   $\langle Q(f, f), T \rangle \ne
   \frac{1}{4}(\mu - \lambda)\iint |T - T_*| f f_*\,d\Omega\,d\Omega_*$, confirming the remarks
   after Lemmas 3.1 and 3.2 that no closed marginal expression holds without an additional
   separability assumption (`Papers.«arxiv-2512.13522».boltzmannPovznerWeak_temp_separable` and
   `Papers.«arxiv-2512.13522».boltzmannPovznerWeak_temp_sq_separable`).
5. **Local-temperature gradient flux in the spatial Fokker–Planck equation (Section 3.2.1,
   Eq. (3.16))**:
   `Papers.«arxiv-2512.13522».exists_counterexample_spatial_fp_nonuniform_temp` constructs a
   smooth normalized density $f(x, T)$ on $\mathbb{R} \times (0, \infty)$ with spatially varying
   local mean temperature $\bar{T}(x) = x^2 + 1$ for which
   $\partial_{xx}(\bar{T}(x)\rho(x)) \ne \partial_x(\bar{T}(x)\partial_x\rho(x))$ at $x = 0$,
   illustrating the $\partial_x(\rho(x)\partial_x\bar{T}(x))$ term in Eq. (3.16) prior to the
   spatially uniform closure in Eq. (3.17).
-/

namespace Papers.arxiv_2512_13522

open scoped MeasureTheory ENNReal Topology
open Filter MeasureTheory

public section

noncomputable section

/-! ### Counterexample 4: Non-separable first-moment reduction (cf. Lemma 3.1) -/

section NonSeparableMomentCounterexample

private def ctrA : EuclideanSpace ℝ (Fin 1) := 0

private def ctrB : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 3

private def boxA : Set (EuclideanSpace ℝ (Fin 1) × ℝ) :=
  Metric.ball ctrA (1 / 2) ×ˢ Set.Ioo (1 : ℝ) 2

private def boxB : Set (EuclideanSpace ℝ (Fin 1) × ℝ) :=
  Metric.ball ctrB (1 / 2) ×ˢ Set.Ioo (20 : ℝ) 21

private def volBallHalf : ℝ := volume.real (Metric.ball ctrA (1 / 2))

private lemma volBallHalf_pos : 0 < volBallHalf := by
  dsimp only [volBallHalf]
  exact ENNReal.toReal_pos
    (Metric.measure_ball_pos volume ctrA (by norm_num)).ne'
    (measure_ball_lt_top (x := ctrA) (r := 1 / 2)).ne

private lemma volume_boxA : volume boxA = volume (Metric.ball ctrA (1 / 2)) := by
  dsimp only [boxA]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  norm_num

private lemma volume_boxB : volume boxB = volume (Metric.ball ctrA (1 / 2)) := by
  dsimp only [boxB]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
    Measure.addHaar_ball_center volume ctrB (1 / 2),
    Measure.addHaar_ball_center volume ctrA (1 / 2)]
  norm_num

private lemma volume_boxA_ne_top : volume boxA ≠ ⊤ := by
  rw [volume_boxA]
  exact (measure_ball_lt_top (x := ctrA) (r := 1 / 2)).ne

private lemma volume_boxB_ne_top : volume boxB ≠ ⊤ := by
  rw [volume_boxB]
  exact (measure_ball_lt_top (x := ctrA) (r := 1 / 2)).ne

private lemma volume_real_boxA : volume.real boxA = volBallHalf := by
  simp [Measure.real, volume_boxA, volBallHalf]

private lemma volume_real_boxB : volume.real boxB = volBallHalf := by
  simp [Measure.real, volume_boxB, volBallHalf]

private def nonSepCounterDensity (p : EuclideanSpace ℝ (Fin 1) × ℝ) : ℝ :=
  boxA.indicator (fun _ ↦ (2 * volBallHalf)⁻¹) p +
    boxB.indicator (fun _ ↦ (2 * volBallHalf)⁻¹) p

private lemma measurableSet_boxA : MeasurableSet boxA :=
  measurableSet_ball.prod measurableSet_Ioo

private lemma measurableSet_boxB : MeasurableSet boxB :=
  measurableSet_ball.prod measurableSet_Ioo

private lemma disjoint_boxA_boxB : Disjoint boxA boxB := by
  rw [Set.disjoint_left]
  intro p hpA hpB
  have h1 : dist p.1 ctrA < 1 / 2 := hpA.1
  have h2 : dist p.1 ctrB < 1 / 2 := hpB.1
  have hdist : dist ctrA ctrB = 3 := by
    rw [dist_comm, ctrB, ctrA, dist_zero_right, PiLp.norm_single]
    norm_num
  have htri : dist ctrA ctrB ≤ dist ctrA p.1 + dist p.1 ctrB := dist_triangle ctrA p.1 ctrB
  rw [dist_comm ctrA p.1] at htri
  linarith

private lemma boxA_coord_lt_one {p : EuclideanSpace ℝ (Fin 1) × ℝ} (hp : p ∈ boxA) :
    p.1 0 < 1 := by
  have h1 : ‖p.1‖ < 1 / 2 := by simpa [boxA, ctrA, dist_zero_right] using hp.1
  have h2 : |p.1 0| ≤ ‖p.1‖ := PiLp.norm_apply_le p.1 0
  linarith [(abs_le.mp (h2.trans h1.le)).2]

private lemma boxB_coord_gt_two {p : EuclideanSpace ℝ (Fin 1) × ℝ} (hp : p ∈ boxB) :
    2 < p.1 0 := by
  have h1 : ‖p.1 - ctrB‖ < 1 / 2 := by simpa [boxB, dist_eq_norm] using hp.1
  have h2 : |(p.1 - ctrB) 0| ≤ ‖p.1 - ctrB‖ := PiLp.norm_apply_le (p.1 - ctrB) 0
  have h3 : (p.1 - ctrB) 0 = p.1 0 - 3 := by simp [ctrB]
  rw [h3] at h2
  linarith [(abs_le.mp (h2.trans h1.le)).1]

private lemma boxA_subset_omegaPhase : boxA ⊆ omegaPhase 1 := by
  intro p hp
  rw [mem_omegaPhase_iff]
  linarith [hp.2.1]

private lemma boxB_subset_omegaPhase : boxB ⊆ omegaPhase 1 := by
  intro p hp
  rw [mem_omegaPhase_iff]
  linarith [hp.2.1]

private lemma integrable_nonSepCounterDensity : Integrable nonSepCounterDensity volume := by
  have hA : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 1) × ℝ ↦ (2 * volBallHalf)⁻¹) boxA :=
    integrableOn_const (hs := volume_boxA_ne_top)
  have hB : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 1) × ℝ ↦ (2 * volBallHalf)⁻¹) boxB :=
    integrableOn_const (hs := volume_boxB_ne_top)
  exact (hA.integrable_indicator measurableSet_boxA).add
    (hB.integrable_indicator measurableSet_boxB)

private lemma nonSepCounterDensity_nonneg (p : EuclideanSpace ℝ (Fin 1) × ℝ) :
    0 ≤ nonSepCounterDensity p := by
  have hpos : 0 ≤ (2 * volBallHalf)⁻¹ := inv_nonneg.mpr (by linarith [volBallHalf_pos])
  dsimp only [nonSepCounterDensity]
  exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ hpos) p)
    (Set.indicator_nonneg (fun _ _ ↦ hpos) p)

private lemma nonSepCounterDensity_eq_zero_of_notMem {p : EuclideanSpace ℝ (Fin 1) × ℝ}
    (hA : p ∉ boxA) (hB : p ∉ boxB) : nonSepCounterDensity p = 0 := by
  simp [nonSepCounterDensity, Set.indicator_of_notMem hA, Set.indicator_of_notMem hB]

private lemma integral_omegaPhase_nonSepCounterDensity :
    ∫ p in omegaPhase 1, nonSepCounterDensity p = 1 := by
  have hA : IntegrableOn (boxA.indicator (fun _ ↦ (2 * volBallHalf)⁻¹)) (omegaPhase 1) :=
    ((integrableOn_const (hs := volume_boxA_ne_top)).integrable_indicator
      measurableSet_boxA).integrableOn
  have hB : IntegrableOn (boxB.indicator (fun _ ↦ (2 * volBallHalf)⁻¹)) (omegaPhase 1) :=
    ((integrableOn_const (hs := volume_boxB_ne_top)).integrable_indicator
      measurableSet_boxB).integrableOn
  dsimp only [nonSepCounterDensity]
  rw [integral_add hA hB, setIntegral_indicator measurableSet_boxA,
    setIntegral_indicator measurableSet_boxB,
    Set.inter_eq_right.mpr boxA_subset_omegaPhase,
    Set.inter_eq_right.mpr boxB_subset_omegaPhase,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
    volume_real_boxA, volume_real_boxB]
  have hne : volBallHalf ≠ 0 := volBallHalf_pos.ne'
  field_simp [hne]
  ring

private lemma volume_tie_zero :
    (volume.prod volume)
      {q : (EuclideanSpace ℝ (Fin 1) × ℝ) × (EuclideanSpace ℝ (Fin 1) × ℝ) |
        q.1.1 = q.2.1} = 0 := by
  have hm : MeasurableSet
      {q : (EuclideanSpace ℝ (Fin 1) × ℝ) × (EuclideanSpace ℝ (Fin 1) × ℝ) |
        q.1.1 = q.2.1} :=
    measurableSet_eq_fun (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)
  rw [Measure.prod_apply hm]
  refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun p ↦ ?_)
  have hsec : Prod.mk p ⁻¹'
      {q : (EuclideanSpace ℝ (Fin 1) × ℝ) × (EuclideanSpace ℝ (Fin 1) × ℝ) |
        q.1.1 = q.2.1} =
      {p.1} ×ˢ Set.univ := by
    ext r
    simp [eq_comm]
  change volume (Prod.mk p ⁻¹' _) = 0
  rw [hsec, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]

private lemma fin1_eq_iff_coord0 (x y : EuclideanSpace ℝ (Fin 1)) : x = y ↔ x 0 = y 0 := by
  constructor
  · intro h; rw [h]
  · intro h
    ext i
    fin_cases i
    exact h

/-- **Counterexample for tie-free first-moment reduction without separability (cf. Lemma 3.1)**:
on $\Omega = \mathbb{R}^1 \times (0, \infty)$ with $\mathcal{F}(x) = x_0$,
$\lambda = 1$, $\mu = 0$, $\sigma = 0$, and Dirac noise $\nu_\xi = \delta_{(0, 0)}$, the
non-separable probability density
$f(x, T) = \frac{1}{2|B_{1/2}(0)|}\mathbf{1}_{B_{1/2}(0)\times(1,2)}(x, T) +
\frac{1}{2|B_{1/2}(3e_0)|}\mathbf{1}_{B_{1/2}(3e_0)\times(20,21)}(x, T)$ has unit mass on $\Omega$,
has zero tie mass $\iint_{\{\mathcal{F}(x) = \mathcal{F}(x_*)\}} f f_*\,d\Omega\,d\Omega_* = 0$,
yet satisfies
$$-1 \le \langle Q(f, f), T \rangle \quad \text{and} \quad
\frac{1}{4}(\mu - \lambda)\iint_{\Omega \times \Omega} |T - T_*|\,f(x, T) f(x_*, T_*)
\,d\Omega\,d\Omega_* \le -\frac{9}{8}.$$ -/
theorem exists_counterexample_moment1_nonseparable :
    ∃ (F : EuclideanSpace ℝ (Fin 1) → ℝ) (lam mu : ℝ)
      (f : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ),
      Continuous F ∧ mu < lam ∧
      (∀ p : EuclideanSpace ℝ (Fin 1) × ℝ, 0 ≤ f p.1 p.2) ∧
      (∫ p in omegaPhase 1, f p.1 p.2 = 1) ∧
      (∫ q in omegaPhase 1 ×ˢ omegaPhase 1,
        Set.indicator {r | F r.1.1 = F r.2.1} (fun r ↦ f r.1.1 r.1.2 * f r.2.1 r.2.2) q = 0) ∧
      boltzmannPovznerWeak F lam mu (fun _ _ _ _ ↦ 0) (Measure.dirac (0, 0)) f (fun _ T ↦ T) ≠
        (1 / 4 : ℝ) * (mu - lam) * ∫ q in omegaPhase 1 ×ˢ omegaPhase 1,
          |q.1.2 - q.2.2| * (f q.1.1 q.1.2 * f q.2.1 q.2.2) := by
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
  let f : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x T ↦ nonSepCounterDensity (x, T)
  have hF_cont : Continuous F := (EuclideanSpace.proj (0 : Fin 1)).continuous
  have hf_int : Integrable (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ f p.1 p.2) volume :=
    integrable_nonSepCounterDensity
  have hf_prod_int : Integrable
      (fun q : (EuclideanSpace ℝ (Fin 1) × ℝ) × (EuclideanSpace ℝ (Fin 1) × ℝ) ↦
        f q.1.1 q.1.2 * f q.2.1 q.2.2) (volume.prod volume) :=
    hf_int.mul_prod hf_int
  have htie : ∫ q in omegaPhase 1 ×ˢ omegaPhase 1,
      Set.indicator {r | F r.1.1 = F r.2.1} (fun r ↦ f r.1.1 r.1.2 * f r.2.1 r.2.2) q = 0 := by
    rw [Measure.volume_eq_prod]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    have hae : ∀ᵐ q ∂(volume.prod volume),
        q ∉ {r : (EuclideanSpace ℝ (Fin 1) × ℝ) × (EuclideanSpace ℝ (Fin 1) × ℝ) |
          r.1.1 = r.2.1} :=
      ae_iff.mpr (by simpa using volume_tie_zero)
    filter_upwards [hae] with q hq _
    have hne : F q.1.1 ≠ F q.2.1 := fun h ↦ hq ((fin1_eq_iff_coord0 q.1.1 q.2.1).mpr h)
    exact Set.indicator_of_notMem hne _
  refine ⟨F, 1, 0, f, hF_cont, zero_lt_one, nonSepCounterDensity_nonneg,
    integral_omegaPhase_nonSepCounterDensity, htie, ?_⟩
  let Ω₂ := omegaPhase 1 ×ˢ omegaPhase 1
  have hΩ₂ : MeasurableSet Ω₂ := (measurableSet_omegaPhase 1).prod (measurableSet_omegaPhase 1)
  have hm_chi : AEStronglyMeasurable
      (fun q : (EuclideanSpace ℝ (Fin 1) × ℝ) × (EuclideanSpace ℝ (Fin 1) × ℝ) ↦
        (q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (volume.prod volume) := by
    have hm1 : Measurable (fun q : (EuclideanSpace ℝ (Fin 1) × ℝ) × (EuclideanSpace ℝ (Fin 1) × ℝ) ↦
        q.1.2 - q.2.2) :=
      (measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd)
    have hm2 : Measurable (fun q : (EuclideanSpace ℝ (Fin 1) × ℝ) × (EuclideanSpace ℝ (Fin 1) × ℝ) ↦
        castChi F q.1.1 q.2.1 q.1.2 q.2.2) := by
      simp only [castChi_def]
      refine Measurable.ite ?_ measurable_const measurable_const
      exact (measurableSet_lt (hF_cont.measurable.comp (measurable_fst.comp measurable_fst))
        (hF_cont.measurable.comp (measurable_fst.comp measurable_snd))).inter
        (measurableSet_lt (measurable_snd.comp measurable_snd) (measurable_snd.comp measurable_fst))
    exact ((hm1.mul hm2).aestronglyMeasurable).mul hf_prod_int.aestronglyMeasurable
  have hbd_chi : ∀ q ∈ Ω₂,
      |(q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)| ≤
        21 * (f q.1.1 q.1.2 * f q.2.1 q.2.2) := by
    intro q _
    by_cases h1A : q.1 ∈ boxA
    · by_cases h2A : q.2 ∈ boxA
      · have hchi_nn : 0 ≤ castChi F q.1.1 q.2.1 q.1.2 q.2.2 := castChi_nonneg _ _ _ _ _
        have hchi_le : castChi F q.1.1 q.2.1 q.1.2 q.2.2 ≤ 1 := castChi_le_one _ _ _ _ _
        have hT : |q.1.2 - q.2.2| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [h1A.2.1, h1A.2.2, h2A.2.1, h2A.2.2]
        have h1 : |q.1.2 - q.2.2| * castChi F q.1.1 q.2.1 q.1.2 q.2.2 ≤ 21 := by nlinarith
        have hff : 0 ≤ f q.1.1 q.1.2 * f q.2.1 q.2.2 :=
          mul_nonneg (nonSepCounterDensity_nonneg _) (nonSepCounterDensity_nonneg _)
        rw [abs_mul, abs_mul, abs_of_nonneg hchi_nn, abs_of_nonneg hff]
        exact mul_le_mul_of_nonneg_right h1 hff
      · by_cases h2B : q.2 ∈ boxB
        · have hchi : castChi F q.1.1 q.2.1 q.1.2 q.2.2 = 0 :=
            castChi_of_not fun h ↦ by linarith [h1A.2.2, h2B.2.1, h.2]
          rw [hchi, mul_zero, zero_mul, abs_zero]
          exact mul_nonneg (by norm_num) (mul_nonneg (nonSepCounterDensity_nonneg _)
            (nonSepCounterDensity_nonneg _))
        · dsimp only [f]
          rw [nonSepCounterDensity_eq_zero_of_notMem h2A h2B]
          simp
    · by_cases h1B : q.1 ∈ boxB
      · by_cases h2A : q.2 ∈ boxA
        · have hchi : castChi F q.1.1 q.2.1 q.1.2 q.2.2 = 0 :=
            castChi_of_not fun h ↦ by
              linarith [boxB_coord_gt_two h1B, boxA_coord_lt_one h2A, h.1]
          rw [hchi, mul_zero, zero_mul, abs_zero]
          exact mul_nonneg (by norm_num) (mul_nonneg (nonSepCounterDensity_nonneg _)
            (nonSepCounterDensity_nonneg _))
        · by_cases h2B : q.2 ∈ boxB
          · have hchi_nn : 0 ≤ castChi F q.1.1 q.2.1 q.1.2 q.2.2 := castChi_nonneg _ _ _ _ _
            have hchi_le : castChi F q.1.1 q.2.1 q.1.2 q.2.2 ≤ 1 := castChi_le_one _ _ _ _ _
            have hT : |q.1.2 - q.2.2| ≤ 1 := by
              rw [abs_le]; constructor <;> linarith [h1B.2.1, h1B.2.2, h2B.2.1, h2B.2.2]
            have h1 : |q.1.2 - q.2.2| * castChi F q.1.1 q.2.1 q.1.2 q.2.2 ≤ 21 := by nlinarith
            have hff : 0 ≤ f q.1.1 q.1.2 * f q.2.1 q.2.2 :=
              mul_nonneg (nonSepCounterDensity_nonneg _) (nonSepCounterDensity_nonneg _)
            rw [abs_mul, abs_mul, abs_of_nonneg hchi_nn, abs_of_nonneg hff]
            exact mul_le_mul_of_nonneg_right h1 hff
          · dsimp only [f]
            rw [nonSepCounterDensity_eq_zero_of_notMem h2A h2B]
            simp
      · dsimp only [f]
        rw [nonSepCounterDensity_eq_zero_of_notMem h1A h1B]
        simp
  have hint_chi : IntegrableOn
      (fun q : (EuclideanSpace ℝ (Fin 1) × ℝ) × (EuclideanSpace ℝ (Fin 1) × ℝ) ↦
        (q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      Ω₂ :=
    (hf_prod_int.integrableOn.const_mul 21).mono' hm_chi.restrict
      (ae_restrict_of_forall_mem hΩ₂ fun q hq ↦ by simpa [Real.norm_eq_abs] using hbd_chi q hq)
  have hlhs_eq :
      boltzmannPovznerWeak F 1 0 (fun _ _ _ _ ↦ 0) (Measure.dirac (0, 0)) f (fun _ T ↦ T) =
        -∫ q in Ω₂,
          (q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
            (f q.1.1 q.1.2 * f q.2.1 q.2.2) := by
    have hmean : ∫ ξ : ℝ, ξ ∂((Measure.dirac ((0 : ℝ), (0 : ℝ))).map Prod.fst) = 0 := by
      rw [Measure.map_dirac, integral_dirac]
    have hint_sigma : IntegrableOn
        (fun q : (EuclideanSpace ℝ (Fin 1) × ℝ) × (EuclideanSpace ℝ (Fin 1) × ℝ) ↦
          (0 : ℝ) * (f q.1.1 q.1.2 * f q.2.1 q.2.2)) Ω₂ := by
      simp
    have hnu_int : Integrable (fun ξ : ℝ ↦ ξ)
        ((Measure.dirac ((0 : ℝ), (0 : ℝ))).map Prod.fst) := by
      rw [Measure.map_dirac]
      exact integrable_dirac (by simp)
    rw [boltzmannPovznerWeak_temp_eq F 1 0 (fun _ _ _ _ ↦ 0) (Measure.dirac (0, 0)) f
      hnu_int hmean hint_chi hint_sigma]
    ring
  have hdom : ∀ q ∈ Ω₂,
      (q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2) ≤
        f q.1.1 q.1.2 * f q.2.1 q.2.2 := by
    intro q _
    by_cases h1A : q.1 ∈ boxA
    · by_cases h2A : q.2 ∈ boxA
      · have hchi_nn : 0 ≤ castChi F q.1.1 q.2.1 q.1.2 q.2.2 := castChi_nonneg _ _ _ _ _
        have hchi_le : castChi F q.1.1 q.2.1 q.1.2 q.2.2 ≤ 1 := castChi_le_one _ _ _ _ _
        have hT : q.1.2 - q.2.2 ≤ 1 := by linarith [h1A.2.2, h2A.2.1]
        have h1 : (q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 ≤ 1 := by nlinarith
        have hff : 0 ≤ f q.1.1 q.1.2 * f q.2.1 q.2.2 :=
          mul_nonneg (nonSepCounterDensity_nonneg _) (nonSepCounterDensity_nonneg _)
        calc (q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)
            ≤ 1 * (f q.1.1 q.1.2 * f q.2.1 q.2.2) := mul_le_mul_of_nonneg_right h1 hff
          _ = f q.1.1 q.1.2 * f q.2.1 q.2.2 := one_mul _
      · by_cases h2B : q.2 ∈ boxB
        · have hchi : castChi F q.1.1 q.2.1 q.1.2 q.2.2 = 0 :=
            castChi_of_not fun h ↦ by linarith [h1A.2.2, h2B.2.1, h.2]
          rw [hchi, mul_zero, zero_mul]
          exact mul_nonneg (nonSepCounterDensity_nonneg _) (nonSepCounterDensity_nonneg _)
        · dsimp only [f]
          rw [nonSepCounterDensity_eq_zero_of_notMem h2A h2B]
          simp
    · by_cases h1B : q.1 ∈ boxB
      · by_cases h2A : q.2 ∈ boxA
        · have hchi : castChi F q.1.1 q.2.1 q.1.2 q.2.2 = 0 :=
            castChi_of_not fun h ↦ by
              linarith [boxB_coord_gt_two h1B, boxA_coord_lt_one h2A, h.1]
          rw [hchi, mul_zero, zero_mul]
          exact mul_nonneg (nonSepCounterDensity_nonneg _) (nonSepCounterDensity_nonneg _)
        · by_cases h2B : q.2 ∈ boxB
          · have hchi_nn : 0 ≤ castChi F q.1.1 q.2.1 q.1.2 q.2.2 := castChi_nonneg _ _ _ _ _
            have hchi_le : castChi F q.1.1 q.2.1 q.1.2 q.2.2 ≤ 1 := castChi_le_one _ _ _ _ _
            have hT : q.1.2 - q.2.2 ≤ 1 := by linarith [h1B.2.2, h2B.2.1]
            have h1 : (q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 ≤ 1 := by nlinarith
            have hff : 0 ≤ f q.1.1 q.1.2 * f q.2.1 q.2.2 :=
              mul_nonneg (nonSepCounterDensity_nonneg _) (nonSepCounterDensity_nonneg _)
            calc (q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
                  (f q.1.1 q.1.2 * f q.2.1 q.2.2)
                ≤ 1 * (f q.1.1 q.1.2 * f q.2.1 q.2.2) := mul_le_mul_of_nonneg_right h1 hff
              _ = f q.1.1 q.1.2 * f q.2.1 q.2.2 := one_mul _
          · dsimp only [f]
            rw [nonSepCounterDensity_eq_zero_of_notMem h2A h2B]
            simp
      · dsimp only [f]
        rw [nonSepCounterDensity_eq_zero_of_notMem h1A h1B]
        simp
  have hprod_mass : ∫ q in Ω₂, f q.1.1 q.1.2 * f q.2.1 q.2.2 = 1 := by
    dsimp only [Ω₂]
    rw [Measure.volume_eq_prod, setIntegral_prod _ (by simpa [Measure.volume_eq_prod] using
      hf_prod_int.integrableOn)]
    simp_rw [integral_const_mul,
      show ∀ x : EuclideanSpace ℝ (Fin 1) × ℝ, f x.1 x.2 = nonSepCounterDensity x from fun _ ↦ rfl,
      integral_omegaPhase_nonSepCounterDensity, mul_one,
      integral_omegaPhase_nonSepCounterDensity]
  have hlhs_ge : -1 ≤
      boltzmannPovznerWeak F 1 0 (fun _ _ _ _ ↦ 0) (Measure.dirac (0, 0)) f (fun _ T ↦ T) := by
    rw [hlhs_eq]
    have hle := setIntegral_mono_on hint_chi hf_prod_int.integrableOn hΩ₂ hdom
    linarith [hprod_mass]
  let AB := boxA ×ˢ boxB
  have hAB_sub : AB ⊆ Ω₂ := Set.prod_mono boxA_subset_omegaPhase boxB_subset_omegaPhase
  have hAB_meas : MeasurableSet AB := measurableSet_boxA.prod measurableSet_boxB
  have hAB_real_vol : (volume.prod volume).real AB = volBallHalf ^ 2 := by
    dsimp only [AB]
    rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul, volume_boxA, volume_boxB, sq]
    rfl
  have habs_int : IntegrableOn
      (fun q : (EuclideanSpace ℝ (Fin 1) × ℝ) × (EuclideanSpace ℝ (Fin 1) × ℝ) ↦
        |q.1.2 - q.2.2| * (f q.1.1 q.1.2 * f q.2.1 q.2.2)) Ω₂ := by
    have hm : AEStronglyMeasurable
        (fun q : (EuclideanSpace ℝ (Fin 1) × ℝ) × (EuclideanSpace ℝ (Fin 1) × ℝ) ↦
          |q.1.2 - q.2.2| * (f q.1.1 q.1.2 * f q.2.1 q.2.2)) (volume.prod volume) :=
      ((continuous_abs.measurable.comp ((measurable_snd.comp measurable_fst).sub
        (measurable_snd.comp measurable_snd))).aestronglyMeasurable).mul
        hf_prod_int.aestronglyMeasurable
    refine (hf_prod_int.integrableOn.const_mul 21).mono' hm.restrict
      (ae_restrict_of_forall_mem hΩ₂ fun q _ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _)
      (mul_nonneg (nonSepCounterDensity_nonneg _) (nonSepCounterDensity_nonneg _)))]
    by_cases h1A : q.1 ∈ boxA
    · by_cases h2A : q.2 ∈ boxA
      · have hT : |q.1.2 - q.2.2| ≤ 21 := by
          rw [abs_le]; constructor <;> linarith [h1A.2.1, h1A.2.2, h2A.2.1, h2A.2.2]
        nlinarith [mul_nonneg (nonSepCounterDensity_nonneg q.1) (nonSepCounterDensity_nonneg q.2)]
      · by_cases h2B : q.2 ∈ boxB
        · have hT : |q.1.2 - q.2.2| ≤ 21 := by
            rw [abs_le]; constructor <;> linarith [h1A.2.1, h1A.2.2, h2B.2.1, h2B.2.2]
          nlinarith [mul_nonneg (nonSepCounterDensity_nonneg q.1) (nonSepCounterDensity_nonneg q.2)]
        · dsimp only [f]
          rw [nonSepCounterDensity_eq_zero_of_notMem h2A h2B]
          simp
    · by_cases h1B : q.1 ∈ boxB
      · by_cases h2A : q.2 ∈ boxA
        · have hT : |q.1.2 - q.2.2| ≤ 21 := by
            rw [abs_le]; constructor <;> linarith [h1B.2.1, h1B.2.2, h2A.2.1, h2A.2.2]
          nlinarith [mul_nonneg (nonSepCounterDensity_nonneg q.1) (nonSepCounterDensity_nonneg q.2)]
        · by_cases h2B : q.2 ∈ boxB
          · have hT : |q.1.2 - q.2.2| ≤ 21 := by
              rw [abs_le]; constructor <;> linarith [h1B.2.1, h1B.2.2, h2B.2.1, h2B.2.2]
            nlinarith [mul_nonneg (nonSepCounterDensity_nonneg q.1)
              (nonSepCounterDensity_nonneg q.2)]
          · dsimp only [f]
            rw [nonSepCounterDensity_eq_zero_of_notMem h2A h2B]
            simp
      · dsimp only [f]
        rw [nonSepCounterDensity_eq_zero_of_notMem h1A h1B]
        simp
  have hAB_lb : ∀ q ∈ AB,
      (9 / 2 : ℝ) * (volBallHalf ^ 2)⁻¹ ≤
        |q.1.2 - q.2.2| * (f q.1.1 q.1.2 * f q.2.1 q.2.2) := by
    intro q hq
    have h1B : q.1 ∉ boxB := Set.disjoint_left.mp disjoint_boxA_boxB hq.1
    have h2A : q.2 ∉ boxA := Set.disjoint_right.mp disjoint_boxA_boxB hq.2
    have hf1 : f q.1.1 q.1.2 = (2 * volBallHalf)⁻¹ := by
      simp [f, nonSepCounterDensity, Set.indicator_of_mem hq.1, Set.indicator_of_notMem h1B]
    have hf2 : f q.2.1 q.2.2 = (2 * volBallHalf)⁻¹ := by
      simp [f, nonSepCounterDensity, Set.indicator_of_notMem h2A, Set.indicator_of_mem hq.2]
    have hT : 18 ≤ |q.1.2 - q.2.2| := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hq.1.2.2, hq.2.2.1])]
      linarith [hq.1.2.2, hq.2.2.1]
    have hprod_eq :
        (2 * volBallHalf)⁻¹ * (2 * volBallHalf)⁻¹ = (1 / 4 : ℝ) * (volBallHalf ^ 2)⁻¹ := by
      have hne : volBallHalf ≠ 0 := volBallHalf_pos.ne'
      field_simp [hne]
      ring
    rw [hf1, hf2, hprod_eq]
    have hpos : 0 ≤ (volBallHalf ^ 2)⁻¹ := by positivity
    nlinarith
  have hAB_vol_ne_top : (volume.prod volume) AB ≠ ⊤ := by
    dsimp only [AB]
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top volume_boxA_ne_top volume_boxB_ne_top
  have hset_ge : (9 / 2 : ℝ) ≤ ∫ q in Ω₂, |q.1.2 - q.2.2| * (f q.1.1 q.1.2 * f q.2.1 q.2.2) := by
    have hne : volBallHalf ≠ 0 := volBallHalf_pos.ne'
    have h1 : (9 / 2 : ℝ) = ∫ _ in AB, (9 / 2 : ℝ) * (volBallHalf ^ 2)⁻¹ := by
      rw [setIntegral_const, smul_eq_mul, Measure.volume_eq_prod, hAB_real_vol]
      field_simp [hne]
    have h2 : ∫ _ in AB, (9 / 2 : ℝ) * (volBallHalf ^ 2)⁻¹ ≤ ∫ q in AB,
        |q.1.2 - q.2.2| * (f q.1.1 q.1.2 * f q.2.1 q.2.2) :=
      setIntegral_mono_on (integrableOn_const (hs := hAB_vol_ne_top))
        (habs_int.mono_set hAB_sub) hAB_meas hAB_lb
    have h3 : ∫ q in AB, |q.1.2 - q.2.2| * (f q.1.1 q.1.2 * f q.2.1 q.2.2) ≤
        ∫ q in Ω₂, |q.1.2 - q.2.2| * (f q.1.1 q.1.2 * f q.2.1 q.2.2) :=
      setIntegral_mono_set habs_int
        (Eventually.of_forall fun q ↦ mul_nonneg (abs_nonneg _)
          (mul_nonneg (nonSepCounterDensity_nonneg _) (nonSepCounterDensity_nonneg _)))
        hAB_sub.eventuallySubset
    linarith
  linarith

end NonSeparableMomentCounterexample

/-! ### Counterexample 5: Necessity of $\nabla_x(\rho \nabla_x \bar{T})$ in Eq. (3.16) -/

section SpatialFokkerPlanckCounterexample

/-- **Necessity of the $\rho\nabla_x\bar{T}$ term in Section 3.2.1 (Eq. (3.16))**: for the smooth
normalized
probability density
$f(x, T) = \pi^{-1/2} e^{-x^2}\,(x^2 + 1)^{-1} \exp(-T / (x^2 + 1))$ on
$\mathbb{R} \times (0, \infty)$, the spatial marginal is $\rho(x) = \pi^{-1/2} e^{-x^2} > 0$
(integrating to $1$), the local mean temperature is $\bar{T}(x) = x^2 + 1 > 0$, and at $x = 0$:
$$\partial_{xx}\bigl(\bar{T}(x)\rho(x)\bigr)\big|_{x=0} = 0 \ne -2\pi^{-1/2} =
\partial_x\bigl(\bar{T}(x)\partial_x\rho(x)\bigr)\big|_{x=0},$$
differing by the omitted term
$\partial_x\bigl(\rho(x)\partial_x\bar{T}(x)\bigr)\big|_{x=0} = 2\pi^{-1/2} \ne 0$. -/
theorem exists_counterexample_spatial_fp_nonuniform_temp :
    ∃ (ρ Tbar : ℝ → ℝ),
      (∀ x, 0 < ρ x) ∧ (∀ x, 0 < Tbar x) ∧
      (∫ x, ρ x = 1) ∧
      deriv (deriv (fun x ↦ Tbar x * ρ x)) 0 ≠
        deriv (fun x ↦ Tbar x * deriv ρ x) 0 := by
  let c : ℝ := (Real.sqrt Real.pi)⁻¹
  let ρ : ℝ → ℝ := fun x ↦ c * Real.exp (-x ^ 2)
  let Tbar : ℝ → ℝ := fun x ↦ x ^ 2 + 1
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)
  refine ⟨ρ, Tbar, fun x ↦ mul_pos hc_pos (Real.exp_pos _), fun x ↦ by positivity, ?_, ?_⟩
  · dsimp only [ρ, c]
    have hg : (fun x : ℝ ↦ Real.exp (-x ^ 2)) = fun x : ℝ ↦ Real.exp (-1 * x ^ 2) := by
      ext x; ring_nf
    rw [integral_const_mul, hg, integral_gaussian 1, div_one]
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne'
  · have hρ_deriv : ∀ x, deriv ρ x = c * (-2 * x * Real.exp (-x ^ 2)) := by
      intro x
      have h1 : HasDerivAt (fun y : ℝ ↦ -y ^ 2) (-2 * x) x := by
        simpa [two_mul] using ((hasDerivAt_pow 2 x).fun_neg)
      have h2 : HasDerivAt (fun y : ℝ ↦ c * Real.exp (-y ^ 2))
          (c * (Real.exp (-x ^ 2) * (-2 * x))) x :=
        (h1.exp).const_mul c
      change deriv (fun y : ℝ ↦ c * Real.exp (-y ^ 2)) x = _
      rw [h2.deriv]
      ring
    have hprod_deriv : ∀ x, deriv (fun y ↦ Tbar y * ρ y) x =
        c * ((2 * x - 2 * x * (x ^ 2 + 1)) * Real.exp (-x ^ 2)) := by
      intro x
      have hT : HasDerivAt (fun y : ℝ ↦ y ^ 2 + 1) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).add_const (1 : ℝ)
      have hρ : HasDerivAt (fun y : ℝ ↦ c * Real.exp (-y ^ 2))
          (c * (-2 * x * Real.exp (-x ^ 2))) x := by
        have h1 : HasDerivAt (fun y : ℝ ↦ -y ^ 2) (-2 * x) x := by
          simpa [two_mul] using ((hasDerivAt_pow 2 x).fun_neg)
        convert (h1.exp).const_mul c using 1
        ring
      have hm : HasDerivAt (fun y : ℝ ↦ (y ^ 2 + 1) * (c * Real.exp (-y ^ 2)))
          (2 * x * (c * Real.exp (-x ^ 2)) +
            (x ^ 2 + 1) * (c * (-2 * x * Real.exp (-x ^ 2)))) x :=
        hT.fun_mul hρ
      change deriv (fun y : ℝ ↦ (y ^ 2 + 1) * (c * Real.exp (-y ^ 2))) x = _
      rw [hm.deriv]
      ring
    have hd1 : deriv (deriv (fun y ↦ Tbar y * ρ y)) 0 = 0 := by
      have hfn : deriv (fun y ↦ Tbar y * ρ y) =
          fun x ↦ c * ((2 * x - 2 * x * (x ^ 2 + 1)) * Real.exp (-x ^ 2)) :=
        funext hprod_deriv
      rw [hfn]
      have hp : HasDerivAt (fun x : ℝ ↦ 2 * x - 2 * x * (x ^ 2 + 1)) (2 - 2) 0 := by
        have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
        have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x * (x ^ 2 + 1))
            (2 * (0 ^ 2 + 1) + 2 * 0 * (2 * 0)) 0 := by
          have ha : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
          have hb : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * 0) 0 := by
            simpa using (hasDerivAt_pow 2 (0 : ℝ)).add_const (1 : ℝ)
          exact ha.fun_mul hb
        convert h1.fun_sub h2 using 1
        norm_num
      have he : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2)) 0 0 := by
        have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2) (-2 * 0) 0 := by
          simpa [two_mul] using ((hasDerivAt_pow 2 (0 : ℝ)).fun_neg)
        convert h1.exp using 1
        norm_num
      have htot := ((hp.fun_mul he).const_mul c)
      rw [htot.deriv]
      norm_num
    have hd2 : deriv (fun x ↦ Tbar x * deriv ρ x) 0 = -2 * c := by
      have hfn : (fun x ↦ Tbar x * deriv ρ x) =
          fun x ↦ c * (-2 * x * (x ^ 2 + 1) * Real.exp (-x ^ 2)) := by
        ext x
        rw [hρ_deriv]
        dsimp only [Tbar]
        ring
      rw [hfn]
      have hp : HasDerivAt (fun x : ℝ ↦ -2 * x * (x ^ 2 + 1)) (-2) 0 := by
        have ha : HasDerivAt (fun x : ℝ ↦ -2 * x) (-2) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)
        have hb : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * 0) 0 := by
          simpa using (hasDerivAt_pow 2 (0 : ℝ)).add_const (1 : ℝ)
        convert ha.fun_mul hb using 1
        norm_num
      have he : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2)) 0 0 := by
        have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2) (-2 * 0) 0 := by
          simpa [two_mul] using ((hasDerivAt_pow 2 (0 : ℝ)).fun_neg)
        convert h1.exp using 1
        norm_num
      have htot := ((hp.fun_mul he).const_mul c)
      rw [htot.deriv]
      norm_num [Real.exp_zero]
      ring
    rw [hd1, hd2]
    linarith [hc_pos]

end SpatialFokkerPlanckCounterexample

end

end

end Papers.arxiv_2512_13522
