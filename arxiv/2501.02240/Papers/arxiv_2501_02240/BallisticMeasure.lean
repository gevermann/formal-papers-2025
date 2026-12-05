module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhe Xue, Weiran Sun, Zhennan Zhou, Min
   Tang, "Crossover from ballistic transport to normal diffusion: a kinetic view",
   arXiv:2501.02240 (v1), https://arxiv.org/abs/2501.02240. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.EquilibriumArcsine
public import Papers.arxiv_2501_02240.BallisticApprox
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# Fundamental Ballistic Probability Measure (`\mu_F`), Moments, and 1D Arcsine Law

Constructs the fundamental self-similar ballistic probability measure `ballisticMeasure d` on
`Metric.closedBall 0 1` in `\mathbb{R}^d` for every `d \ge 1` via Prokhorov compactness of
`ballisticApproxMeasure d n`, establishes its Laplace–Fourier resolvent identity
`\eqref{laplacefourierF}`, uniqueness (`ballisticMeasure_unique`), antipodal symmetry, zero mean,
universal second moment `1 / 2` (`\eqref{MSDgamma1/2}`), and exact 1D identification with
`ProbabilityTheory.equilibriumArcsineMeasure` (`\eqref{onedimensionrho}`).

## Main declarations

- `Papers.«arxiv-2501.02240».ballisticMeasure`,
  `Papers.«arxiv-2501.02240».ballisticMeasure_compl_closedBall`: `\mu_F` on `closedBall 0 1`.
- `Papers.«arxiv-2501.02240».integral_inv_add_inner_ballisticMeasure`,
  `Papers.«arxiv-2501.02240».ballisticMeasure_unique`: resolvent identity and uniqueness.
- `Papers.«arxiv-2501.02240».integral_neg_ballisticMeasure`,
  `Papers.«arxiv-2501.02240».integral_id_ballisticMeasure`,
  `Papers.«arxiv-2501.02240».integral_norm_sq_ballisticMeasure`: symmetry, mean, and second moment.
- `Papers.«arxiv-2501.02240».map_eval_ballisticMeasure_one`: 1D specialization to
  `ProbabilityTheory.equilibriumArcsineMeasure`.

## Source correspondence

In `main.tex` (`\S3.3`, `\S4.2`): `\eqref{laplacefourierF}`,
`\eqref{MSDgamma1/2}`, `\eqref{onedimensionrho}`.
-/

public section

namespace Papers.arxiv_2501_02240

open MeasureTheory ProbabilityTheory Complex Real Filter Topology Set
open scoped RealInnerProductSpace InnerProductSpace ENNReal NNReal BoundedContinuousFunction

noncomputable section

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Fundamental ballistic probability measure `ballisticMeasure` -/

private lemma exists_ballisticMeasure (d : ℕ) [NeZero d] :
    ∃ μ, MapClusterPt μ atTop (ballisticApproxMeasure d) := by
  have hcomp : IsCompact (closure (Set.range (ballisticApproxMeasure d))) :=
    isCompact_closure_of_isTightMeasureSet <|
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun _ _ ↦
        ⟨Metric.closedBall 0 1, isCompact_closedBall 0 1, by
          rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; rw [ballisticApproxMeasure_compl_closedBall]; exact bot_le⟩
  obtain ⟨μ, -, hμ⟩ := hcomp.exists_mapClusterPt (f := (atTop : Filter ℕ))
    (u := ballisticApproxMeasure d)
    (tendsto_principal.mpr <| Filter.Eventually.of_forall fun n ↦ subset_closure ⟨n, rfl⟩)
  exact ⟨μ, hμ⟩

/-- The fundamental ballistic probability measure `\mu_F` on `\mathbb{R}^d`, obtained as a weak
cluster point of `ballisticApproxMeasure d n` via Prokhorov compactness on `closedBall 0 1`. -/
def ballisticMeasure (d : ℕ) [NeZero d] : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
  Classical.choose (exists_ballisticMeasure d)

private lemma mapClusterPt_ballisticMeasure (d : ℕ) [NeZero d] :
    MapClusterPt (ballisticMeasure d) atTop (ballisticApproxMeasure d) :=
  Classical.choose_spec (exists_ballisticMeasure d)

/-- `ballisticMeasure d` assigns mass `0` outside `Metric.closedBall 0 1`. -/
theorem ballisticMeasure_compl_closedBall (d : ℕ) [NeZero d] :
    (ballisticMeasure d : Measure (EuclideanSpace ℝ (Fin d))) (Metric.closedBall 0 1)ᶜ = 0 := by
  have hun : (Metric.closedBall (0 : Vec d) 1)ᶜ =
      ⋃ k : ℕ, {y : Vec d | 1 + 1 / ((k : ℝ) + 1) ≤ ‖y‖} := by
    ext y; simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le,
      Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun hy ↦ let ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hy : 0 < ‖y‖ - 1)
      ⟨k, by linarith⟩, fun ⟨k, hk⟩ ↦ ?_⟩
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  rw [hun]; refine measure_iUnion_null fun k ↦ ?_
  set δ : ℝ := 1 / ((k : ℝ) + 1); have hδ : 0 < δ := by positivity
  let g : Vec d →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y ↦ max 0 (min 1 ((‖y‖ - 1) / δ))) (by fun_prop) 1 fun y ↦ by
      rw [Real.norm_of_nonneg (le_max_left _ _)]; exact max_le zero_le_one (min_le_left _ _)
  have hlim : ∫ y, g y ∂(ballisticMeasure d : Measure _) = 0 :=
    (isClosed_eq (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g)
      continuous_const).mem_of_mapClusterPt (mapClusterPt_ballisticMeasure d)
      (Filter.Eventually.of_forall fun n ↦ integral_eq_zero_of_ae <| by
        filter_upwards [ae_iff.mpr (ballisticApproxMeasure_compl_closedBall d n)] with y hy
        simp only [Metric.mem_closedBall, dist_zero_right] at hy; dsimp [g]
        exact max_eq_left (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)))
  have hle : (ballisticMeasure d : Measure (Vec d)) {y : Vec d | 1 + δ ≤ ‖y‖} ≤
      ENNReal.ofReal (∫ y, g y ∂(ballisticMeasure d : Measure _)) := by
    have hmul := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ le_max_left 0 _)
      (g.integrable (μ := (ballisticMeasure d : Measure (Vec d)))) (1 : ℝ)
    calc (ballisticMeasure d : Measure (Vec d)) {y : Vec d | 1 + δ ≤ ‖y‖}
        ≤ (ballisticMeasure d : Measure (Vec d)) {y : Vec d | 1 ≤ g y} :=
          measure_mono fun y hy ↦ by
            simp only [Set.mem_ofPred_eq] at hy ⊢; dsimp [g]
            rw [min_eq_left ((le_div_iff₀ hδ).mpr (by linarith)), max_eq_right zero_le_one]
      _ = ENNReal.ofReal (1 * ((ballisticMeasure d : Measure (Vec d)).real
            {y : Vec d | 1 ≤ g y})) := by
          rw [one_mul, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ ENNReal.ofReal (∫ y, g y ∂(ballisticMeasure d : Measure _)) :=
          ENNReal.ofReal_le_ofReal hmul
  rw [hlim, ENNReal.ofReal_zero] at hle; exact le_antisymm hle bot_le

/-- Laplace–Fourier resolvent identity `\eqref{laplacefourierF}` for `ballisticMeasure d`:
`\int_{\mathbb{R}^d} (s + i \langle \xi, y \rangle)^{-1} \, d\mu_F(y) = 2 s^{-1} H(s^{-1} \xi)`. -/
theorem integral_inv_add_inner_ballisticMeasure (d : ℕ) [NeZero d] {s : ℝ} (hs : 0 < s)
    (xi : EuclideanSpace ℝ (Fin d)) :
    ∫ y : EuclideanSpace ℝ (Fin d),
        ((s : ℂ) + Complex.I * ⟪xi, y⟫)⁻¹ ∂(ballisticMeasure d : Measure _) =
      2 * ((s : ℂ))⁻¹ * ballisticH d (s⁻¹ • xi) := by
  let f : Vec d →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y ↦ ((s : ℂ) + Complex.I * ⟪xi, y⟫)⁻¹) (cont_inv_add_inner hs xi) s⁻¹
    fun y ↦ norm_inv_add_I_mul_le hs ⟪xi, y⟫
  have hc : Continuous (fun ν : ProbabilityMeasure (Vec d) ↦ ∫ y, f y ∂ν) :=
    continuous_iff_continuousAt.mpr fun _ ↦
      (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp tendsto_id f
  have hcl : ClusterPt (∫ y, f y ∂(ballisticMeasure d : Measure _))
      (Filter.map (fun n ↦ ∫ y, f y ∂(ballisticApproxMeasure d n : Measure _)) atTop) :=
    (mapClusterPt_ballisticMeasure d).continuousAt_comp hc.continuousAt
  exact eq_of_nhds_neBot <| hcl.mono (tendsto_integral_inv_add_inner_ballisticApproxMeasure d hs xi)

private lemma integrable_exp_neg_mul_Ioi {s : ℝ} (hs : 0 < s) :
    Integrable (fun t : ℝ ↦ Real.exp (-(s * t))) (volume.restrict (Ioi (0 : ℝ))) :=
  (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).congr_fun
    (fun _ _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi

private lemma laplace_charFun_eq_integral_inv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] {s : ℝ} (hs : 0 < s) (xi : E) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * MeasureTheory.charFun μ (-t • xi) =
      ∫ y : E, ((s : ℂ) + Complex.I * ⟪xi, y⟫)⁻¹ ∂μ := by
  let F : E × ℝ → ℂ := fun yt ↦
    (Real.exp (-(s * yt.2)) : ℂ) * Complex.exp (⟪yt.1, -yt.2 • xi⟫ * Complex.I)
  have hFi : Integrable F (μ.prod (volume.restrict (Ioi (0 : ℝ)))) :=
    ((integrable_const (1 : ℝ)).mul_prod (integrable_exp_neg_mul_Ioi hs)).mono'
      (by fun_prop : Continuous F).aestronglyMeasurable (Filter.Eventually.of_forall fun yt ↦ by
        dsimp [F]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          Complex.norm_exp_ofReal_mul_I, mul_one, one_mul])
  rw [show (∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * MeasureTheory.charFun μ (-t • xi)) =
      ∫ t in Ioi (0 : ℝ), ∫ y : E, F (y, t) ∂μ from
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
        rw [MeasureTheory.charFun_apply, ← integral_const_mul], ← integral_integral_swap hFi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  set a : ℂ := -((s : ℂ) + Complex.I * ⟪xi, y⟫)
  have har : a.re < 0 := by dsimp [a]; simp [hs]
  simp_rw [show ∀ t : ℝ, F (y, t) = Complex.exp (a * (t : ℂ)) from fun t ↦ by
    dsimp [F, a]; rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1
    rw [real_inner_smul_right, real_inner_comm]; push_cast; ring,
    integral_exp_mul_complex_Ioi har 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]; dsimp [a]
  field_simp [add_I_mul_ne_zero hs _]

private lemma eq_of_laplace_charFun_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hlap : ∀ (u : E) {s : ℝ}, 1 ≤ s →
      ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * MeasureTheory.charFun μ (t • u) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * MeasureTheory.charFun ν (t • u)) :
    μ = ν := by
  refine MeasureTheory.Measure.ext_of_charFun (funext fun u ↦ ?_)
  have hint : ∀ (ρ : Measure E) [IsFiniteMeasure ρ] {s : ℝ} (hs : 0 < s),
      Integrable (fun t : ℝ ↦ (Real.exp (-(s * t)) : ℂ) * MeasureTheory.charFun ρ (t • u))
        (volume.restrict (Ioi (0 : ℝ))) := fun ρ _ s hs ↦
    ((integrable_exp_neg_mul_Ioi hs).mul_const (ρ.real Set.univ)).mono'
      (by fun_prop : Continuous fun t : ℝ ↦ (Real.exp (-(s * t)) : ℂ) *
        MeasureTheory.charFun ρ (t • u)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (MeasureTheory.norm_charFun_le _) (Real.exp_pos _).le)
  have hpart : ∀ L : ℂ →L[ℝ] ℝ, L (MeasureTheory.charFun μ ((1 : ℝ) • u)) =
      L (MeasureTheory.charFun ν ((1 : ℝ) • u)) := fun L ↦ by
    have hL : ∀ (ρ : Measure E) [IsFiniteMeasure ρ],
        IntegrableOn (fun t : ℝ ↦ Real.exp (-(1 * t)) * L (MeasureTheory.charFun ρ (t • u)))
          (Ioi 0) := fun ρ _ ↦
      (L.integrable_comp (hint ρ zero_lt_one)).congr (Filter.Eventually.of_forall fun t ↦ by
        change L ((Real.exp (-(1 * t)) : ℂ) * MeasureTheory.charFun ρ (t • u)) = _
        rw [← Complex.real_smul, map_smul]; rfl)
    exact eq_of_laplace_eq_of_continuousOn
      (f := fun t : ℝ ↦ L (MeasureTheory.charFun μ (t • u)))
      (g := fun t : ℝ ↦ L (MeasureTheory.charFun ν (t • u)))
      (L.continuous.comp (MeasureTheory.continuous_charFun.comp
        (continuous_id.smul continuous_const))).continuousOn
      (L.continuous.comp (MeasureTheory.continuous_charFun.comp
        (continuous_id.smul continuous_const))).continuousOn
      (hL μ) (hL ν) (fun s hs1 ↦ by
        have hc : ∀ (ρ : Measure E) [IsFiniteMeasure ρ],
            L (∫ t in Ioi (0 : ℝ), (Real.exp (-(s * t)) : ℂ) * MeasureTheory.charFun ρ (t • u)) =
              ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * L (MeasureTheory.charFun ρ (t • u)) :=
          fun ρ _ ↦ by
            rw [← L.integral_comp_comm (hint ρ (lt_of_lt_of_le zero_lt_one hs1))]
            exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
              rw [← Complex.real_smul, map_smul]; rfl
        rw [← hc μ, ← hc ν]; exact congrArg L (hlap u hs1)) (by norm_num : (1 : ℝ) ∈ Ioi 0)
  simpa using Complex.ext (hpart Complex.reCLM) (hpart Complex.imCLM)

/-- Uniqueness of `ballisticMeasure d`: any finite measure `ν` on `\mathbb{R}^d` whose
Laplace–Fourier resolvent matches `2 s^{-1} H(s^{-1} \xi)` for all `s > 0` and `\xi \in
\mathbb{R}^d` coincides with `(ballisticMeasure d : Measure _)`. -/
theorem ballisticMeasure_unique (d : ℕ) [NeZero d]
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    (hres : ∀ {s : ℝ}, 0 < s → ∀ xi : EuclideanSpace ℝ (Fin d),
      ∫ y : EuclideanSpace ℝ (Fin d), ((s : ℂ) + Complex.I * ⟪xi, y⟫)⁻¹ ∂ν =
        2 * ((s : ℂ))⁻¹ * ballisticH d (s⁻¹ • xi)) :
    ν = (ballisticMeasure d : Measure (EuclideanSpace ℝ (Fin d))) := by
  refine eq_of_laplace_charFun_eq fun u {s} hs1 ↦ ?_
  have hs : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  simp_rw [show ∀ t : ℝ, t • u = (-t) • (-u) from fun _ ↦ by simp]
  rw [laplace_charFun_eq_integral_inv ν hs (-u),
    laplace_charFun_eq_integral_inv (ballisticMeasure d : Measure _) hs (-u),
    hres hs (-u), integral_inv_add_inner_ballisticMeasure d hs (-u)]

/-! ### Symmetry, moments, and 1D equilibrium arcsine specialization -/

private lemma ballisticH_neg (d : ℕ) (eta : Vec d) : ballisticH d (-eta) = ballisticH d eta := by
  rw [ballisticH_def, ballisticH_def]
  congr 1
  · congr 1; rw [← integral_neg_velocityMeasure]; simp [inner_neg_left, inner_neg_right]
  · rw [← integral_neg_velocityMeasure]; simp [inner_neg_left, inner_neg_right]

/-- Antipodal invariance `y ↦ -y` of `ballisticMeasure d`. -/
theorem integral_neg_ballisticMeasure (d : ℕ) [NeZero d]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : EuclideanSpace ℝ (Fin d) → F) :
    ∫ y : EuclideanSpace ℝ (Fin d), Φ (-y) ∂(ballisticMeasure d : Measure _) =
      ∫ y : EuclideanSpace ℝ (Fin d), Φ y ∂(ballisticMeasure d : Measure _) := by
  let μ : Measure (Vec d) := (ballisticMeasure d : Measure _)
  have hmap : μ.map Neg.neg = μ := by
    refine ballisticMeasure_unique d (μ.map Neg.neg) fun {s} hs xi ↦ ?_
    rw [integral_map measurable_neg.aemeasurable (cont_inv_add_inner hs xi).aestronglyMeasurable]
    simp only [inner_neg_right, ← inner_neg_left]
    rw [integral_inv_add_inner_ballisticMeasure d hs (-xi), smul_neg, ballisticH_neg]
  exact (⟨(Homeomorph.neg _).toMeasurableEquiv.measurable, hmap⟩ :
    MeasurePreserving (Homeomorph.neg _).toMeasurableEquiv μ μ).integral_comp' Φ

/-- Vanishing mean `\int_{\mathbb{R}^d} y \, d\mu_F(y) = 0`. -/
theorem integral_id_ballisticMeasure (d : ℕ) [NeZero d] :
    ∫ y : EuclideanSpace ℝ (Fin d), y ∂(ballisticMeasure d : Measure _) = 0 := by
  have h1 := integral_neg_ballisticMeasure d (fun y : Vec d ↦ y); rw [integral_neg] at h1
  have h2 : (2 : ℝ) • ∫ y : Vec d, y ∂(ballisticMeasure d : Measure _) = 0 := by
    rw [two_smul]; nth_rw 1 [← h1]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma one_le_re_sqrt_one_add_I_mul (r : ℝ) :
    1 ≤ (Complex.sqrt (1 + Complex.I * (r : ℂ))).re := by
  rw [sqrt_one_add_I_re_eq]; exact Real.one_le_sqrt.mpr (by
    have := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg r] : (1 : ℝ) ≤ 1 + r ^ 2); linarith)

/-- Universal second moment `\int_{\mathbb{R}^d} \|y\|^2 \, d\mu_F(y) = 1 / 2` in every
dimension `d ≥ 1` (`\eqref{MSDgamma1/2}`). -/
theorem integral_norm_sq_ballisticMeasure (d : ℕ) [NeZero d] :
    ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2 ∂(ballisticMeasure d : Measure _) = 1 / 2 := by
  let μ : Measure (Vec d) := (ballisticMeasure d : Measure _)
  have hae : ∀ᵐ y ∂μ, ‖y‖ ≤ 1 := by
    filter_upwards [ae_iff.mpr (ballisticMeasure_compl_closedBall d)] with y hy
    simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hint : ∀ i : Fin d, Integrable (fun y : Vec d ↦ (y i) ^ 2) μ := fun i ↦
    (integrable_const (1 : ℝ)).mono'
      (by fun_prop : Continuous fun y : Vec d ↦ (y i) ^ 2).aestronglyMeasurable
      (by filter_upwards [hae] with y hy; rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hsq : (y i) ^ 2 ≤ ‖y‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simpa [Real.norm_eq_abs, sq_abs] using
              Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖y j‖) (Finset.mem_univ i)
          nlinarith [norm_nonneg y])
  have hcoord : ∀ i : Fin d, ∫ y : Vec d, (y i) ^ 2 ∂μ = (2 * (d : ℝ))⁻¹ := fun i ↦ by
    let ei : Vec d := EuclideanSpace.single i 1
    have hlhs : Tendsto (fun t : ℝ ↦
        (1 - (∫ y : Vec d, ((1 : ℂ) + Complex.I * ⟪t • ei, y⟫)⁻¹ ∂μ).re) / t ^ 2)
        (𝓝[≠] 0) (𝓝 (∫ y : Vec d, (y i) ^ 2 ∂μ)) := by
      have hrew : EqOn (fun t : ℝ ↦ ∫ y : Vec d, (y i) ^ 2 / (1 + t ^ 2 * (y i) ^ 2) ∂μ)
          (fun t : ℝ ↦ (1 - (∫ y : Vec d, ((1 : ℂ) + Complex.I * ⟪t • ei, y⟫)⁻¹ ∂μ).re) / t ^ 2)
          ({0}ᶜ : Set ℝ) := fun t ht ↦ by
        rw [Set.mem_compl_singleton_iff] at ht
        have hri : Integrable (fun y : Vec d ↦ ((1 : ℂ) + Complex.I * ⟪t • ei, y⟫)⁻¹) μ :=
          (integrable_const (1 : ℝ)).mono'
            (cont_inv_add_inner zero_lt_one (t • ei)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun y ↦ by
              simpa using norm_inv_add_I_mul_le zero_lt_one ⟪t • ei, y⟫)
        have hrei : (∫ y : Vec d, ((1 : ℂ) + Complex.I * ⟪t • ei, y⟫)⁻¹ ∂μ).re =
            ∫ y : Vec d, (1 + t ^ 2 * (y i) ^ 2)⁻¹ ∂μ := by
          rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hri]
          exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
            simp only [Complex.reCLM_apply]
            rw [Complex.inv_def, Complex.re_mul_ofReal, Complex.conj_re, Complex.normSq_apply]
            simp [ei, real_inner_smul_left, EuclideanSpace.inner_single_left]; ring)
        have h1i : Integrable (fun y : Vec d ↦ (1 + t ^ 2 * (y i) ^ 2)⁻¹) μ :=
          (integrable_const (1 : ℝ)).mono'
            (Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity).aestronglyMeasurable
            (Filter.Eventually.of_forall fun y ↦ by
              rw [Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
              exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (t * y i)]))
        dsimp only
        rw [hrei, show (1 : ℝ) - ∫ y : Vec d, (1 + t ^ 2 * (y i) ^ 2)⁻¹ ∂μ =
            ∫ y : Vec d, (1 - (1 + t ^ 2 * (y i) ^ 2)⁻¹) ∂μ by
          rw [integral_sub (integrable_const 1) h1i, integral_const]; simp, ← integral_div]
        exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
          field_simp [ht, (by positivity : 1 + t ^ 2 * (y i) ^ 2 ≠ 0)]; ring)
      refine (tendsto_integral_filter_of_dominated_convergence (fun y : Vec d ↦ (y i) ^ 2)
        (Filter.Eventually.of_forall fun t ↦ (Continuous.div₀ (f := fun y : Vec d ↦ (y i) ^ 2)
          (by fun_prop) (by fun_prop) fun _ ↦ by positivity).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun t ↦ Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))]
          exact div_le_self (sq_nonneg _) (by nlinarith [sq_nonneg (t * y i)]))
        (hint i) (Filter.Eventually.of_forall fun y ↦ by
          simpa using ((Continuous.div₀ (f := fun _ : ℝ ↦ (y i) ^ 2) continuous_const
            (by fun_prop : Continuous fun t : ℝ ↦ 1 + t ^ 2 * (y i) ^ 2)
            fun _ ↦ by positivity).tendsto 0).mono_left nhdsWithin_le_nhds)).congr'
        (eventuallyEq_nhdsWithin_of_eqOn hrew)
    have hrhs : Tendsto (fun t : ℝ ↦
        (1 - (∫ y : Vec d, ((1 : ℂ) + Complex.I * ⟪t • ei, y⟫)⁻¹ ∂μ).re) / t ^ 2)
        (𝓝[≠] 0) (𝓝 ((2 * (d : ℝ))⁻¹)) := by
      let wp : ℝ → VelocitySpace d → ℂ := fun t v ↦
        Complex.sqrt (1 + Complex.I * ((t * ⟪ei, (v : Vec d)⟫ : ℝ) : ℂ))
      let wm : ℝ → VelocitySpace d → ℂ := fun t v ↦
        Complex.sqrt (1 + Complex.I * ((-(t * ⟪ei, (v : Vec d)⟫) : ℝ) : ℂ))
      let numI : ℝ → ℂ := fun t ↦ ∫ v : VelocitySpace d,
        ((⟪ei, (v : Vec d)⟫ ^ 2 : ℝ) : ℂ) / (wp t v * wm t v * (wm t v + wp t v)) ∂velocityMeasure d
      let denI : ℝ → ℂ := fun t ↦ ∫ v : VelocitySpace d, wp t v ∂velocityMeasure d
      have hsum_ne : ∀ t v, wm t v + wp t v ≠ 0 := fun t v h0 ↦ by
        have hre := congrArg Complex.re h0
        have := sqrt_one_add_I_re_pos (t * ⟪ei, (v : Vec d)⟫)
        have := sqrt_one_add_I_re_pos (-(t * ⟪ei, (v : Vec d)⟫))
        simp only [Complex.add_re, Complex.zero_re] at hre; linarith
      have hwpc : ∀ t, Continuous (wp t) := fun t ↦ (cont_sqrt_inner (t • ei)).congr fun v ↦ by
        dsimp [wp]; simp only [real_inner_smul_left]
      have hwmc : ∀ t, Continuous (wm t) := fun t ↦ (cont_sqrt_inner ((-t) • ei)).congr fun v ↦ by
        dsimp [wm]; simp only [real_inner_smul_left, neg_mul]
      have halg : EqOn (fun t : ℝ ↦ (numI t / denI t).re)
          (fun t : ℝ ↦ (1 - (∫ y : Vec d, ((1 : ℂ) + Complex.I * ⟪t • ei, y⟫)⁻¹ ∂μ).re) / t ^ 2)
          ({0}ᶜ : Set ℝ) := fun t ht ↦ by
        rw [Set.mem_compl_singleton_iff] at ht; dsimp only
        have hres1 := integral_inv_add_inner_ballisticMeasure d zero_lt_one (t • ei)
        simp only [Complex.ofReal_one, inv_one, mul_one, one_smul] at hres1
        change (numI t / denI t).re = (1 - (∫ y : Vec d,
          ((1 : ℂ) + Complex.I * ⟪t • ei, y⟫)⁻¹ ∂(ballisticMeasure d : Measure _)).re) / t ^ 2
        rw [hres1, show (1 - (2 * ballisticH d (t • ei)).re) / t ^ 2 =
            ((1 - 2 * ballisticH d (t • ei)) / ((t : ℂ) ^ 2)).re by
          rw [show ((t : ℂ) ^ 2) = ((t ^ 2 : ℝ) : ℂ) by push_cast; rfl,
            Complex.div_ofReal_re, Complex.sub_re, Complex.one_re]]
        congr 1; rw [ballisticH_def]
        set Nt := ∫ v : VelocitySpace d,
          (Complex.sqrt (1 + Complex.I * ⟪t • ei, (v : Vec d)⟫))⁻¹ ∂velocityMeasure d
        have hDeq : (∫ v : VelocitySpace d,
            Complex.sqrt (1 + Complex.I * ⟪t • ei, (v : Vec d)⟫) ∂velocityMeasure d) = denI t :=
          integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by
            dsimp [wp]; simp only [real_inner_smul_left])
        rw [hDeq]
        have hDn : denI t ≠ 0 := fun h0 ↦ by
          have := ballisticH_denom_re_pos (t • ei); rw [hDeq, h0, Complex.zero_re] at this; linarith
        have h2 : (2 : ℂ) * (denI t - Nt) = ∫ v : VelocitySpace d,
            ((wp t v - (wp t v)⁻¹) + (wm t v - (wm t v)⁻¹)) ∂velocityMeasure d := by
          have hsub : denI t - Nt =
              ∫ v : VelocitySpace d, (wp t v - (wp t v)⁻¹) ∂velocityMeasure d := by
            dsimp [denI, Nt]
            rw [← integral_sub (integrable_vel (hwpc t))
              (integrable_vel (cont_inv_sqrt_inner (t • ei)))]
            exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by
              dsimp [wp]; simp only [real_inner_smul_left])
          rw [two_mul, hsub]
          conv_lhs => rhs; rw [← integral_neg_velocityMeasure
            (fun v : VelocitySpace d ↦ wp t v - (wp t v)⁻¹),
            show (fun v : VelocitySpace d ↦ wp t (-v) - (wp t (-v))⁻¹) =
              fun v : VelocitySpace d ↦ wm t v - (wm t v)⁻¹ from funext fun v ↦ by
              dsimp [wp, wm]; simp [inner_neg_right]]
          exact (integral_add
            (integrable_vel ((hwpc t).sub ((hwpc t).inv₀ fun _ ↦ sqrt_one_add_I_ne_zero _)))
            (integrable_vel ((hwmc t).sub ((hwmc t).inv₀ fun _ ↦ sqrt_one_add_I_ne_zero _)))).symm
        simp_rw [show ∀ v : VelocitySpace d, (wp t v - (wp t v)⁻¹) + (wm t v - (wm t v)⁻¹) =
            (2 : ℂ) * ((t : ℂ) ^ 2 * (((⟪ei, (v : Vec d)⟫ ^ 2 : ℝ) : ℂ) /
              (wp t v * wm t v * (wm t v + wp t v)))) from fun v ↦ by
          set u : ℂ := Complex.I * (t * ⟪ei, (v : Vec d)⟫)
          have hwp_ne : wp t v ≠ 0 := sqrt_one_add_I_ne_zero _
          have hwm_ne : wm t v ≠ 0 := sqrt_one_add_I_ne_zero _
          have hps : wp t v ^ 2 = 1 + u := by dsimp [wp, u]; rw [Complex.sq_sqrt]; push_cast; ring
          have hms : wm t v ^ 2 = 1 - u := by dsimp [wm, u]; rw [Complex.sq_sqrt]; push_cast; ring
          have hu2 : u ^ 2 = -((t : ℂ) ^ 2 * ((⟪ei, (v : Vec d)⟫ ^ 2 : ℝ) : ℂ)) := by
            dsimp [u]; rw [mul_pow, Complex.I_sq]; push_cast; ring
          rw [show wp t v - (wp t v)⁻¹ = u * (wp t v)⁻¹ by
              field_simp [hwp_ne]; linear_combination hps,
            show wm t v - (wm t v)⁻¹ = (-u) * (wm t v)⁻¹ by
              field_simp [hwm_ne]; linear_combination hms]
          field_simp [hwp_ne, hwm_ne, hsum_ne t v]; linear_combination u * (hms - hps) - 2 * hu2,
          integral_const_mul] at h2
        have hdeq2 : denI t - Nt = (t : ℂ) ^ 2 * numI t := by
          dsimp [numI]; linear_combination (1 / 2 : ℂ) * h2
        have htn : (t : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ht)
        calc numI t / denI t = (numI t * (t : ℂ) ^ 2) / (denI t * (t : ℂ) ^ 2) :=
              (mul_div_mul_right _ _ htn).symm
          _ = (denI t - Nt) / (denI t * (t : ℂ) ^ 2) := by rw [hdeq2, mul_comm]
          _ = (1 - 2 * ((1 / 2 : ℂ) * Nt / denI t)) / (t : ℂ) ^ 2 := by field_simp [hDn, htn]
      have hct : ∀ c : ℝ, Continuous fun t : ℝ ↦
          Complex.sqrt (1 + Complex.I * ((t * c : ℝ) : ℂ)) := fun _ ↦
        continuous_iff_continuousAt.mpr fun _ ↦
          (Complex.continuousAt_sqrt (Or.inl (by simp))).comp (by fun_prop)
      have hnc : Continuous numI := continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
        (fun t ↦ (Continuous.div (by fun_prop) (((hwpc t).mul (hwmc t)).mul ((hwmc t).add (hwpc t)))
          fun v ↦ mul_ne_zero (mul_ne_zero (sqrt_one_add_I_ne_zero _) (sqrt_one_add_I_ne_zero _))
            (hsum_ne t v)).aestronglyMeasurable)
        (fun t ↦ Filter.Eventually.of_forall fun v ↦ by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_mul]
          have h1 : 1 ≤ ‖wp t v‖ := (one_le_re_sqrt_one_add_I_mul _).trans (Complex.re_le_norm _)
          have h2 : 1 ≤ ‖wm t v‖ := (one_le_re_sqrt_one_add_I_mul _).trans (Complex.re_le_norm _)
          have h3 : 1 ≤ ‖wm t v + wp t v‖ := by
            have := one_le_re_sqrt_one_add_I_mul (t * ⟪ei, (v : Vec d)⟫)
            have := one_le_re_sqrt_one_add_I_mul (-(t * ⟪ei, (v : Vec d)⟫))
            linarith [Complex.add_re (wm t v) (wp t v), Complex.re_le_norm (wm t v + wp t v)]
          have ha : |⟪ei, (v : Vec d)⟫| ≤ 1 := by
            simpa [ei, norm_eq_of_mem_sphere v] using abs_real_inner_le_norm ei (v : Vec d)
          have hnl : ⟪ei, (v : Vec d)⟫ ^ 2 ≤ 1 := by
            nlinarith [abs_nonneg ⟪ei, (v : Vec d)⟫, sq_abs ⟪ei, (v : Vec d)⟫]
          have h12 : 1 ≤ ‖wp t v‖ * ‖wm t v‖ := by nlinarith
          exact (div_le_one (by nlinarith)).mpr (hnl.trans (by nlinarith)))
        (integrable_const 1) (Filter.Eventually.of_forall fun v ↦ Continuous.div continuous_const
          (((hct ⟪ei, (v : Vec d)⟫).mul ((hct (-⟪ei, (v : Vec d)⟫)).congr fun _ ↦ by
              dsimp [wm]; ring_nf)).mul
            (((hct (-⟪ei, (v : Vec d)⟫)).congr fun _ ↦ by dsimp [wm]; ring_nf).add
              (hct ⟪ei, (v : Vec d)⟫)))
          fun t ↦ mul_ne_zero (mul_ne_zero (sqrt_one_add_I_ne_zero _) (sqrt_one_add_I_ne_zero _))
            (hsum_ne t v))
      have hdc : ContinuousAt denI 0 :=
        ((continuousOn_iff_continuous_domRestrict (f := denI) (s := Metric.ball (0 : ℝ) 1)).mpr <|
          continuous_of_dominated (bound := fun _ : VelocitySpace d ↦ Real.sqrt 2)
            (fun t ↦ (hwpc t).aestronglyMeasurable) (fun t ↦ Filter.Eventually.of_forall fun v ↦ by
              have ht1 : |(t : ℝ)| < 1 := by
                have h := t.2; rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at h
              have hv1 : |⟪ei, (v : Vec d)⟫| ≤ 1 := by
                simpa [ei, norm_eq_of_mem_sphere v] using abs_real_inner_le_norm ei (v : Vec d)
              have htv : |(t : ℝ) * ⟪ei, (v : Vec d)⟫| ≤ 1 := by
                rw [abs_mul]; nlinarith [abs_nonneg (t : ℝ), abs_nonneg ⟪ei, (v : Vec d)⟫]
              rw [Complex.norm_def, normSq_sqrt_one_add_I]
              exact Real.sqrt_le_sqrt (Real.sqrt_le_iff.mpr ⟨by norm_num, by
                nlinarith [sq_abs ((t : ℝ) * ⟪ei, (v : Vec d)⟫),
                  abs_nonneg ((t : ℝ) * ⟪ei, (v : Vec d)⟫)]⟩))
            (integrable_const _) (Filter.Eventually.of_forall fun v ↦
              (hct ⟪ei, (v : Vec d)⟫).comp continuous_subtype_val)).continuousAt
          (Metric.ball_mem_nhds 0 zero_lt_one)
      have hd0 : denI 0 = 1 := by dsimp [denI, wp]; simp [integral_const]
      have hn0 : (numI 0).re = (2 * (d : ℝ))⁻¹ := by
        dsimp [numI, wp, wm]; simp only [zero_mul, neg_zero, Complex.ofReal_zero, mul_zero,
          add_zero, Complex.sqrt_one, one_mul, show (1 : ℂ) + 1 = ((2 : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_div]
        rw [integral_re_vel (by fun_prop : Continuous _)]; simp only [Complex.ofReal_re]
        rw [integral_div, integral_inner_sq_velocityMeasure ei, show ‖ei‖ = 1 by simp [ei],
          one_pow]; ring
      have hqt : Tendsto (fun t : ℝ ↦ (numI t / denI t).re) (𝓝[≠] 0) (𝓝 ((numI 0 / denI 0).re)) :=
        (Complex.continuous_re.continuousAt.comp
          (hnc.continuousAt.div hdc (by rw [hd0]; exact one_ne_zero))).tendsto.mono_left
          nhdsWithin_le_nhds
      rw [hd0, div_one, hn0] at hqt; exact hqt.congr' (eventuallyEq_nhdsWithin_of_eqOn halg)
    exact tendsto_nhds_unique hlhs hrhs
  simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [(Nat.cast_ne_zero.mpr (NeZero.ne d) : (d : ℝ) ≠ 0)]

private lemma integral_inv_one_add_mul_cos_sq (a : ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi, (1 + a ^ 2 * Real.cos θ ^ 2)⁻¹ =
      (Real.sqrt (1 + a ^ 2))⁻¹ * Real.pi := by
  set c : ℝ := (Real.sqrt (1 + a ^ 2))⁻¹
  have hcp : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hcs : c ^ 2 = (1 + a ^ 2)⁻¹ := by dsimp [c]; rw [inv_pow, Real.sq_sqrt (by positivity)]
  let F : ℝ → ℝ := fun θ ↦
    if θ = Real.pi / 2 then c * (Real.pi / 2) else c * Real.arctan (c * Real.tan θ)
  have hFc : ContinuousOn F (Set.Icc (0 : ℝ) (Real.pi / 2)) := fun θ hθ ↦ by
    rcases eq_or_lt_of_le hθ.2 with rfl | hlt
    · have h1 : Tendsto F (𝓝[<] (Real.pi / 2)) (𝓝 (F (Real.pi / 2))) := by
        simp only [F, ↓reduceIte]
        exact (((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
          (Real.tendsto_tan_pi_div_two.const_mul_atTop hcp)).const_mul c).congr'
          (by filter_upwards [self_mem_nhdsWithin] with x hx; simp [ne_of_lt hx])
      have hsub : 𝓝[Set.Icc (0 : ℝ) (Real.pi / 2)] (Real.pi / 2) ≤
          𝓝[<] (Real.pi / 2) ⊔ pure (Real.pi / 2) := by
        rw [← nhdsWithin_singleton, ← nhdsWithin_union]
        exact nhdsWithin_mono _ fun x hx ↦ (le_iff_eq_or_lt.mp hx.2).symm
      exact (h1.sup (tendsto_pure_nhds F (Real.pi / 2))).mono_left hsub
    · have hcn : Real.cos θ ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hlt⟩).ne'
      exact ((ContinuousAt.mul continuousAt_const (Real.continuous_arctan.continuousAt.comp
        (ContinuousAt.mul continuousAt_const (Real.continuousAt_tan.mpr hcn))) :
        ContinuousAt (fun x : ℝ ↦ c * Real.arctan (c * Real.tan x)) θ).congr_of_eventuallyEq
        (by filter_upwards [gt_mem_nhds hlt] with x hx; simp [F, ne_of_lt hx])).continuousWithinAt
  have hFd : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt F ((1 + a ^ 2 * Real.cos θ ^ 2)⁻¹) θ := fun θ hθ ↦ by
    have hcn : Real.cos θ ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).ne'
    refine (((((Real.hasDerivAt_tan hcn).const_mul c).arctan).const_mul c).congr_of_eventuallyEq
      (by filter_upwards [gt_mem_nhds hθ.2] with x hx; simp [F, ne_of_lt hx])).congr_deriv ?_
    rw [Real.tan_eq_sin_div_cos]
    have h2 : (1 + a ^ 2) * (Real.cos θ ^ 2 + c ^ 2 * Real.sin θ ^ 2) =
        1 + a ^ 2 * Real.cos θ ^ 2 := by
      have : (1 + a ^ 2) * c ^ 2 = 1 := by rw [hcs, mul_inv_cancel₀ (by positivity)]
      linear_combination Real.sin_sq_add_cos_sq θ + this * Real.sin θ ^ 2
    have h3 : c * (1 / (1 + (c * (Real.sin θ / Real.cos θ)) ^ 2) * (c * (1 / Real.cos θ ^ 2))) *
        ((1 + a ^ 2) * (Real.cos θ ^ 2 + c ^ 2 * Real.sin θ ^ 2)) = 1 := by
      field_simp [hcn, (by positivity : (1 + a ^ 2) ≠ 0)]
      rw [hcs, inv_mul_cancel₀ (by positivity : (1 + a ^ 2) ≠ 0)]
    exact eq_inv_of_mul_eq_one_left (by rwa [h2] at h3)
  have hintc : ∀ u v : ℝ,
      IntervalIntegrable (fun θ : ℝ ↦ (1 + a ^ 2 * Real.cos θ ^ 2)⁻¹) volume u v := fun u v ↦
    (Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity).intervalIntegrable u v
  have hhalf : ∫ θ in (0 : ℝ)..(Real.pi / 2), (1 + a ^ 2 * Real.cos θ ^ 2)⁻¹ =
      c * (Real.pi / 2) := by
    simpa [F, ne_of_lt (half_pos Real.pi_pos)] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)
        hFc hFd (hintc _ _)
  have hsym : ∫ θ in (Real.pi / 2)..Real.pi, (1 + a ^ 2 * Real.cos θ ^ 2)⁻¹ =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (1 + a ^ 2 * Real.cos θ ^ 2)⁻¹ := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ ↦ (1 + a ^ 2 * Real.cos θ ^ 2)⁻¹) Real.pi (a := (0 : ℝ)) (b := Real.pi / 2)
    simp_rw [show ∀ θ : ℝ, (1 + a ^ 2 * Real.cos (Real.pi - θ) ^ 2)⁻¹ =
        (1 + a ^ 2 * Real.cos θ ^ 2)⁻¹ from fun θ ↦ by rw [Real.cos_pi_sub, neg_sq],
      show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, sub_zero] at hsub
    exact hsub.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (hintc 0 _) (hintc _ _), hsym, hhalf]; ring

/-- One-dimensional specialization (`d = 1`): pushing `ballisticMeasure 1` forward along the
coordinate projection `y ↦ y 0` recovers `ProbabilityTheory.equilibriumArcsineMeasure`
(`\eqref{onedimensionrho}`). -/
theorem map_eval_ballisticMeasure_one :
    (ballisticMeasure 1 : Measure (EuclideanSpace ℝ (Fin 1))).map
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) =
      ProbabilityTheory.equilibriumArcsineMeasure := by
  let ν : Measure ℝ := (ballisticMeasure 1 : Measure (Vec 1)).map (fun y : Vec 1 ↦ y 0)
  have hme : Measurable (fun y : Vec 1 ↦ y 0) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
  have hprob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hme.aemeasurable).mpr inferInstance
  refine eq_of_laplace_charFun_eq fun r {s} hs1 ↦ ?_
  have hs : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have hlap : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
      ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * MeasureTheory.charFun μ (t • r) =
        ∫ x : ℝ, ((s : ℂ) + Complex.I * (((-r) : ℂ) * (x : ℂ)))⁻¹ ∂μ := fun μ _ ↦ by
    simp_rw [show ∀ t : ℝ, t • r = (-t) • (-r) from fun _ ↦ by simp]
    simpa [RCLike.inner_apply, mul_comm] using laplace_charFun_eq_integral_inv μ hs (-r)
  rw [hlap ν, hlap ProbabilityTheory.equilibriumArcsineMeasure]
  have hc : Continuous (fun x : ℝ ↦ ((s : ℂ) + Complex.I * (((-r) : ℂ) * (x : ℂ)))⁻¹) :=
    Continuous.inv₀ (by fun_prop) fun x ↦ by
      simpa [Complex.ofReal_mul] using add_I_mul_ne_zero hs ((-r) * x)
  have hres_ν : ∫ x : ℝ, ((s : ℂ) + Complex.I * (((-r) : ℂ) * (x : ℂ)))⁻¹ ∂ν =
      (((Real.sqrt (s ^ 2 + (-r) ^ 2))⁻¹ : ℝ) : ℂ) := by
    dsimp [ν]; rw [integral_map hme.aemeasurable hc.aestronglyMeasurable]
    let xi : Vec 1 := EuclideanSpace.single 0 (-r)
    simp_rw [show ∀ y : Vec 1, (s : ℂ) + Complex.I * (((-r) : ℂ) * (y 0 : ℂ)) =
      (s : ℂ) + Complex.I * ⟪xi, y⟫ from fun y ↦ by simp [xi, EuclideanSpace.inner_single_left]]
    rw [integral_inv_add_inner_ballisticMeasure 1 hs xi, ballisticH_def]
    let e₀ : VelocitySpace 1 := baseVel 1
    have hv1 : velocityMeasure 1 =
        (1 / 2 : ℝ≥0∞) • Measure.dirac e₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac (-e₀) := by
      rw [velocityMeasure_def]
      exact TauCeti.Probability.uniformSphereMeasure_eq_of_finrank_eq_one (by simp) e₀
    have h2pt : ∀ Φ : VelocitySpace 1 → ℂ, (∫ v : VelocitySpace 1, Φ v ∂velocityMeasure 1) =
        (1 / 2 : ℂ) * (Φ e₀ + Φ (-e₀)) := fun Φ ↦ by
      rw [hv1, integral_add_measure, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac]
      · simp; ring
      · exact (integrable_dirac (by norm_num)).smul_measure (by norm_num)
      · exact (integrable_dirac (by norm_num)).smul_measure (by norm_num)
    rw [h2pt, h2pt, show ⟪s⁻¹ • xi, (e₀ : Vec 1)⟫ = s⁻¹ * (-r) by
        simp [xi, e₀, baseVel_coe, real_inner_smul_left, EuclideanSpace.inner_single_left],
      show ⟪s⁻¹ • xi, ((-e₀ : VelocitySpace 1) : Vec 1)⟫ = -(s⁻¹ * (-r)) by
        simp [xi, e₀, baseVel_coe, inner_neg_right, real_inner_smul_left,
          EuclideanSpace.inner_single_left]]
    set wp := Complex.sqrt (1 + Complex.I * ((s⁻¹ * (-r) : ℝ) : ℂ))
    set wm := Complex.sqrt (1 + Complex.I * ((-(s⁻¹ * (-r)) : ℝ) : ℂ))
    have hsum_ne : wp + wm ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      have := sqrt_one_add_I_re_pos (s⁻¹ * (-r)); have := sqrt_one_add_I_re_pos (-(s⁻¹ * (-r)))
      simp only [Complex.add_re, Complex.zero_re] at hre; linarith
    have hprod : wp * wm = ((Real.sqrt (1 + (s⁻¹ * (-r)) ^ 2) : ℝ) : ℂ) := by
      rw [show wm = starRingEnd ℂ wp by
        dsimp [wm, wp]; rw [← sqrt_conj_of_re_pos' (by simp)]; congr 1; simp,
        Complex.mul_conj, normSq_sqrt_one_add_I]
    have hrad : (s : ℂ) * ((Real.sqrt (1 + (s⁻¹ * (-r)) ^ 2) : ℝ) : ℂ) =
        ((Real.sqrt (s ^ 2 + (-r) ^ 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.sqrt_sq hs.le, ← Real.sqrt_mul (sq_nonneg s)]
      congr 2; field_simp [hs.ne']; rw [Real.sq_sqrt (sq_nonneg s)]
    have hfrac : (wp⁻¹ + wm⁻¹) / (wp + wm) = (wp * wm)⁻¹ := by
      have h1 : wp ≠ 0 := sqrt_one_add_I_ne_zero _; have h2 : wm ≠ 0 := sqrt_one_add_I_ne_zero _
      field_simp [h1, h2, hsum_ne]; ring
    calc 2 * (s : ℂ)⁻¹ * ((1 / 2 : ℂ) * ((1 / 2 : ℂ) * (wp⁻¹ + wm⁻¹)) / ((1 / 2 : ℂ) * (wp + wm)))
        = (s : ℂ)⁻¹ * ((wp⁻¹ + wm⁻¹) / (wp + wm)) := by
          field_simp [Complex.ofReal_ne_zero.mpr hs.ne', (by norm_num : (1 / 2 : ℂ) ≠ 0), hsum_ne]
      _ = ((s : ℂ) * (wp * wm))⁻¹ := by rw [hfrac, ← mul_inv]
      _ = (((Real.sqrt (s ^ 2 + (-r) ^ 2))⁻¹ : ℝ) : ℂ) := by rw [hprod, hrad]; push_cast; rfl
  have hres_arc : ∫ x : ℝ, ((s : ℂ) + Complex.I * (((-r) : ℂ) * (x : ℂ)))⁻¹
      ∂ProbabilityTheory.equilibriumArcsineMeasure =
      (((Real.sqrt (s ^ 2 + (-r) ^ 2))⁻¹ : ℝ) : ℂ) := by
    have hic : Integrable (fun x : ℝ ↦ ((s : ℂ) + Complex.I * (((-r) : ℂ) * (x : ℂ)))⁻¹)
        ProbabilityTheory.equilibriumArcsineMeasure :=
      (integrable_const s⁻¹).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
        simpa [Complex.ofReal_mul] using norm_inv_add_I_mul_le hs ((-r) * x))
    have him0 : (∫ x : ℝ, ((s : ℂ) + Complex.I * (((-r) : ℂ) * (x : ℂ)))⁻¹
        ∂ProbabilityTheory.equilibriumArcsineMeasure).im = 0 := by
      rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hic]
      simp_rw [Complex.imCLM_apply, show ∀ x : ℝ,
          (((s : ℂ) + Complex.I * (((-r) : ℂ) * (x : ℂ)))⁻¹).im =
          -((-r) * x) / (s ^ 2 + (-r) ^ 2 * x ^ 2) from fun x ↦ by
        rw [Complex.inv_def, Complex.im_mul_ofReal, Complex.conj_im, Complex.normSq_apply]
        simp; ring, ProbabilityTheory.integral_equilibriumArcsineMeasure_eq_integral_cos]
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun θ : ℝ ↦ -((-r) * Real.cos θ) / (s ^ 2 + (-r) ^ 2 * Real.cos θ ^ 2))
        Real.pi (a := (0 : ℝ)) (b := Real.pi)
      simp_rw [show ∀ θ : ℝ, -((-r) * Real.cos (Real.pi - θ)) /
          (s ^ 2 + (-r) ^ 2 * Real.cos (Real.pi - θ) ^ 2) =
          -(-((-r) * Real.cos θ) / (s ^ 2 + (-r) ^ 2 * Real.cos θ ^ 2)) from fun θ ↦ by
        rw [Real.cos_pi_sub]; ring, sub_self, intervalIntegral.integral_neg, sub_zero] at hsub
      rw [show ∫ θ in (0 : ℝ)..Real.pi,
        -((-r) * Real.cos θ) / (s ^ 2 + (-r) ^ 2 * Real.cos θ ^ 2) = 0 by linarith, mul_zero]
    have hre_eq : (∫ x : ℝ, ((s : ℂ) + Complex.I * (((-r) : ℂ) * (x : ℂ)))⁻¹
        ∂ProbabilityTheory.equilibriumArcsineMeasure).re = (Real.sqrt (s ^ 2 + (-r) ^ 2))⁻¹ := by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hic]
      simp_rw [Complex.reCLM_apply, show ∀ x : ℝ,
          (((s : ℂ) + Complex.I * (((-r) : ℂ) * (x : ℂ)))⁻¹).re =
          s / (s ^ 2 + (-r) ^ 2 * x ^ 2) from fun x ↦ by
        rw [Complex.inv_def, Complex.re_mul_ofReal, Complex.conj_re, Complex.normSq_apply]
        simp; ring, ProbabilityTheory.integral_equilibriumArcsineMeasure_eq_integral_cos,
        show ∀ θ : ℝ, s / (s ^ 2 + (-r) ^ 2 * Real.cos θ ^ 2) =
          s⁻¹ * (1 + ((-r) / s) ^ 2 * Real.cos θ ^ 2)⁻¹ from fun θ ↦ by
        field_simp [hs.ne', (show 1 + (-r / s) ^ 2 * Real.cos θ ^ 2 ≠ 0 by positivity)],
        intervalIntegral.integral_const_mul, integral_inv_one_add_mul_cos_sq]
      rw [show Real.pi⁻¹ * (s⁻¹ * ((Real.sqrt (1 + (-r / s) ^ 2))⁻¹ * Real.pi)) =
          (s * Real.sqrt (1 + (-r / s) ^ 2))⁻¹ by
            rw [mul_comm Real.pi⁻¹, mul_assoc, mul_assoc,
              mul_inv_cancel₀ Real.pi_pos.ne', mul_one, mul_inv, mul_comm],
        show s * Real.sqrt (1 + (-r / s) ^ 2) = Real.sqrt (s ^ 2 + (-r) ^ 2) by
          nth_rw 1 [← Real.sqrt_sq hs.le]; rw [← Real.sqrt_mul (sq_nonneg s)]
          congr 1; field_simp [hs.ne']]
    exact Complex.ext (by simpa using hre_eq) him0
  rw [hres_ν, hres_arc]

end

end Papers.arxiv_2501_02240
