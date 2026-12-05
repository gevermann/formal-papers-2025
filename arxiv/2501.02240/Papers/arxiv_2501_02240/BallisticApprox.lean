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

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2501_02240.BallisticKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Distributions.Levy.Transforms

/-!
# Finite Lévy-Weighted Spherical Barycenter Approximations

Constructs the finite i.i.d. Lévy-weighted spherical barycenter probability measures
`ballisticApproxMeasure d n` supported on `Metric.closedBall 0 1` in `\mathbb{R}^d`, computes
their Fubini resolvent integral, and proves convergence as `n \to \infty` to
`2 s^{-1} H(s^{-1} \xi)`.

## Main declarations

- `Papers.«arxiv-2501.02240».ballisticApproxMeasure`,
  `Papers.«arxiv-2501.02240».coe_ballisticApproxMeasure`: `(n + 2)`-sample Lévy-weighted
  spherical barycenter probability measure on `\mathbb{R}^d`.
- `Papers.«arxiv-2501.02240».ballisticApproxMeasure_compl_closedBall`: tightness/support on
  `Metric.closedBall 0 1`.
- `Papers.«arxiv-2501.02240».tendsto_integral_inv_add_inner_ballisticApproxMeasure`: convergence
  of the resolvent `\int (s + i \langle \xi, y \rangle)^{-1} d\mu_n(y)` to
  `2 s^{-1} ballisticH d (s^{-1} \xi)`.

## Source correspondence

In `main.tex` (`\S4.2`): constructs the finite-sum approximation
establishing existence of the measure `\mu_F` with Laplace–Fourier resolvent
`\eqref{laplacefourierF}` = `2 s^{-1} H(i s^{-1} \xi)`.
-/

public section

namespace Papers.arxiv_2501_02240

open MeasureTheory ProbabilityTheory Complex Real Filter Topology Set
open scoped RealInnerProductSpace InnerProductSpace

noncomputable section

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

private noncomputable instance instIsProbLevyHalf :
    IsProbabilityMeasure (TauCeti.Probability.levyMeasure 0 (1 / 2)) :=
  TauCeti.Probability.isProbabilityMeasure_levyMeasure (by norm_num) 0

private def barycenterMap (d m : ℕ) : (Fin m → ℝ × VelocitySpace d) → Vec d :=
  fun p ↦ (∑ i : Fin m, (p i).1)⁻¹ • ∑ i : Fin m, (p i).1 • ((p i).2 : Vec d)

private lemma measurable_barycenterMap (d m : ℕ) : Measurable (barycenterMap d m) :=
  Measurable.smul
    (Finset.measurable_sum _ fun i _ ↦ measurable_fst.comp (measurable_pi_apply i)).inv
    (Finset.measurable_sum _ fun i _ ↦
      (show Measurable fun p : Fin m → ℝ × VelocitySpace d ↦ (p i).1 from
        measurable_fst.comp (measurable_pi_apply i)).smul
      (show Measurable fun p : Fin m → ℝ × VelocitySpace d ↦ ((p i).2 : Vec d) from
        measurable_subtype_coe.comp (measurable_snd.comp (measurable_pi_apply i))))

private abbrev approxSampleMeasure (d m : ℕ) : Measure (Fin m → ℝ × VelocitySpace d) :=
  Measure.pi fun _ : Fin m ↦ (TauCeti.Probability.levyMeasure 0 (1 / 2)).prod (velocityMeasure d)

private noncomputable instance instIsProbApproxSample (d m : ℕ) [NeZero d] :
    IsProbabilityMeasure (approxSampleMeasure d m) := by unfold approxSampleMeasure; infer_instance

/-- Finite i.i.d. Lévy-weighted spherical barycenter law on `\mathbb{R}^d` with `n + 2` samples:
pushforward of `Measure.pi (fun _ : Fin (n + 2) ↦ (levyMeasure 0 (1 / 2)).prod (velocityMeasure d))`
along `(\sum_i X_i)^{-1} \sum_i X_i v_i`. -/
def ballisticApproxMeasure (d : ℕ) [NeZero d] (n : ℕ) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
  ⟨(approxSampleMeasure d (n + 2)).map (barycenterMap d (n + 2)),
    (Measure.isProbabilityMeasure_map_iff (measurable_barycenterMap d (n + 2)).aemeasurable).mpr
      inferInstance⟩

/-- Unfolding lemma for `(ballisticApproxMeasure d n : Measure _)`. -/
lemma coe_ballisticApproxMeasure (d : ℕ) [NeZero d] (n : ℕ) :
    (ballisticApproxMeasure d n : Measure (EuclideanSpace ℝ (Fin d))) =
      (Measure.pi fun _ : Fin (n + 2) ↦
        (TauCeti.Probability.levyMeasure 0 (1 / 2)).prod (velocityMeasure d)).map
        (fun p ↦ (∑ i : Fin (n + 2), (p i).1)⁻¹ •
          ∑ i : Fin (n + 2), (p i).1 • ((p i).2 : EuclideanSpace ℝ (Fin d))) := by
  rfl

private lemma ae_pos_approxSampleMeasure (d m : ℕ) [NeZero d] :
    ∀ᵐ p ∂approxSampleMeasure d m, ∀ i : Fin m, 0 < (p i).1 := by
  rw [Filter.eventually_all]; intro i
  exact (MeasureTheory.measurePreserving_fst.comp (MeasureTheory.measurePreserving_eval
    (fun _ : Fin m ↦ (TauCeti.Probability.levyMeasure 0 (1 / 2)).prod (velocityMeasure d))
    i)).quasiMeasurePreserving.ae (TauCeti.Probability.ae_lt_levyMeasure 0 (1 / 2))

/-- Every finite approximation `ballisticApproxMeasure d n` assigns mass `0` outside
`Metric.closedBall 0 1`. -/
lemma ballisticApproxMeasure_compl_closedBall (d : ℕ) [NeZero d] (n : ℕ) :
    (ballisticApproxMeasure d n : Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall 0 1)ᶜ = 0 := by
  change ((approxSampleMeasure d (n + 2)).map (barycenterMap d (n + 2)))
    (Metric.closedBall 0 1)ᶜ = 0
  rw [Measure.map_apply (measurable_barycenterMap d (n + 2))
      Metric.isClosed_closedBall.measurableSet.compl, measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_pos_approxSampleMeasure d (n + 2)] with p hp
  simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_not]
  set S := ∑ i : Fin (n + 2), (p i).1
  have hSp : 0 < S := Finset.sum_pos (fun i _ ↦ hp i) Finset.univ_nonempty
  rw [barycenterMap, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hSp.le)]
  have hsum : ‖∑ i : Fin (n + 2), (p i).1 • ((p i).2 : Vec d)‖ ≤ S :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hp i).le, norm_eq_of_mem_sphere (p i).2, mul_one])
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hSp.le)).trans_eq (inv_mul_cancel₀ hSp.ne')

private lemma integrable_step_exp {d : ℕ} [NeZero d] {s u : ℝ} (hs : 0 < s) (hu : 0 < u)
    (xi : Vec d) :
    Integrable (fun q : ℝ × VelocitySpace d ↦
      Complex.exp (-((u : ℂ) * ((s : ℂ) + Complex.I * ⟪xi, (q.2 : Vec d)⟫)) * (q.1 : ℂ)))
      ((TauCeti.Probability.levyMeasure 0 (1 / 2)).prod (velocityMeasure d)) ∧
    Integrable (fun q : ℝ × VelocitySpace d ↦ (q.1 : ℂ) *
      Complex.exp (-((u : ℂ) * ((s : ℂ) + Complex.I * ⟪xi, (q.2 : Vec d)⟫)) * (q.1 : ℂ)))
      ((TauCeti.Probability.levyMeasure 0 (1 / 2)).prod (velocityMeasure d)) := by
  have hus : 0 < u * s := mul_pos hu hs
  have hae : ∀ᵐ q : ℝ × VelocitySpace d
      ∂((TauCeti.Probability.levyMeasure 0 (1 / 2)).prod (velocityMeasure d)), 0 < q.1 :=
    MeasureTheory.measurePreserving_fst.quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_lt_levyMeasure 0 (1 / 2))
  have hre : ∀ q : ℝ × VelocitySpace d,
      (-((u : ℂ) * ((s : ℂ) + Complex.I * ⟪xi, (q.2 : Vec d)⟫)) * (q.1 : ℂ)).re =
        -(u * s) * q.1 := fun _ ↦ by simp
  refine ⟨(integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous fun q : ℝ × VelocitySpace d ↦
      Complex.exp (-((u : ℂ) * ((s : ℂ) + Complex.I * ⟪xi, (q.2 : Vec d)⟫)) *
        (q.1 : ℂ))).aestronglyMeasurable ?_,
    (integrable_const ((u * s)⁻¹ : ℝ)).mono' (by fun_prop : Continuous fun q : ℝ × VelocitySpace d ↦
      (q.1 : ℂ) * Complex.exp (-((u : ℂ) * ((s : ℂ) + Complex.I * ⟪xi, (q.2 : Vec d)⟫)) *
        (q.1 : ℂ))).aestronglyMeasurable ?_⟩
  · filter_upwards [hae] with q hq
    rw [Complex.norm_exp, hre]; exact Real.exp_le_one_iff.mpr (by nlinarith)
  · filter_upwards [hae] with q hq
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq.le, Complex.norm_exp, hre]
    exact mul_exp_neg_mul_le_inv hus

private lemma single_step_laplace_eq {d : ℕ} [NeZero d] {s u : ℝ} (hs : 0 < s) (hu : 0 < u)
    (xi : Vec d) :
    (∫ q : ℝ × VelocitySpace d,
        Complex.exp (-((u : ℂ) * ((s : ℂ) + Complex.I * ⟪xi, (q.2 : Vec d)⟫)) * (q.1 : ℂ))
        ∂((TauCeti.Probability.levyMeasure 0 (1 / 2)).prod (velocityMeasure d)) =
      ∫ v : VelocitySpace d, Complex.exp (-((Real.sqrt (u * s) : ℝ) : ℂ) *
        Complex.sqrt (1 + Complex.I * ⟪s⁻¹ • xi, (v : Vec d)⟫)) ∂velocityMeasure d) ∧
    (∫ q : ℝ × VelocitySpace d, (q.1 : ℂ) *
        Complex.exp (-((u : ℂ) * ((s : ℂ) + Complex.I * ⟪xi, (q.2 : Vec d)⟫)) * (q.1 : ℂ))
        ∂((TauCeti.Probability.levyMeasure 0 (1 / 2)).prod (velocityMeasure d)) =
      (2 * ((Real.sqrt (u * s) : ℝ) : ℂ))⁻¹ *
        ∫ v : VelocitySpace d, (Complex.sqrt (1 + Complex.I * ⟪s⁻¹ • xi, (v : Vec d)⟫))⁻¹ *
          Complex.exp (-((Real.sqrt (u * s) : ℝ) : ℂ) *
            Complex.sqrt (1 + Complex.I * ⟪s⁻¹ • xi, (v : Vec d)⟫)) ∂velocityMeasure d) := by
  have hus : 0 < u * s := mul_pos hu hs; have hstep := integrable_step_exp hs hu xi
  have hzf : ∀ v : VelocitySpace d, (u : ℂ) * ((s : ℂ) + Complex.I * ⟪xi, (v : Vec d)⟫) =
      ((u * s : ℝ) : ℂ) * (1 + Complex.I * ⟪s⁻¹ • xi, (v : Vec d)⟫) := fun v ↦ by
    rw [real_inner_smul_left]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hs.ne']
  refine ⟨?_, ?_⟩
  · rw [integral_prod_symm _ hstep.1]
    exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by
      dsimp only; rw [integral_cexp_neg_mul_levyMeasure (by simp [hus]), hzf v,
        sqrt_mul_of_pos hus (by simp)]; ring_nf)
  · rw [integral_prod_symm _ hstep.2, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by
      dsimp only; rw [integral_mul_cexp_neg_mul_levyMeasure (by simp [hus]), hzf v,
        sqrt_mul_of_pos hus (by simp)]
      field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hus).ne',
        sqrt_one_add_I_ne_zero _])

private lemma sample_resolvent_slice_eq {d : ℕ} [NeZero d] (n : ℕ) {s u : ℝ} (hs : 0 < s)
    (hu : 0 < u) (xi : Vec d) :
    Integrable (fun p : Fin (n + 2) → ℝ × VelocitySpace d ↦
        ((∑ j : Fin (n + 2), (p j).1 : ℝ) : ℂ) * Complex.exp (-∑ k : Fin (n + 2),
          ((u : ℂ) * ((s : ℂ) + Complex.I * ⟪xi, ((p k).2 : Vec d)⟫)) * ((p k).1 : ℂ)))
      (approxSampleMeasure d (n + 2)) ∧
    ∫ p : Fin (n + 2) → ℝ × VelocitySpace d,
        ((∑ j : Fin (n + 2), (p j).1 : ℝ) : ℂ) * Complex.exp (-∑ k : Fin (n + 2),
          ((u : ℂ) * ((s : ℂ) + Complex.I * ⟪xi, ((p k).2 : Vec d)⟫)) * ((p k).1 : ℂ))
        ∂approxSampleMeasure d (n + 2) =
      (((n + 2 : ℕ) : ℂ) * (2 * ((Real.sqrt (u * s) : ℝ) : ℂ))⁻¹) *
        (∫ v : VelocitySpace d, (Complex.sqrt (1 + Complex.I * ⟪s⁻¹ • xi, (v : Vec d)⟫))⁻¹ *
          Complex.exp (-((Real.sqrt (u * s) : ℝ) : ℂ) *
            Complex.sqrt (1 + Complex.I * ⟪s⁻¹ • xi, (v : Vec d)⟫)) ∂velocityMeasure d) *
        (∫ v : VelocitySpace d, Complex.exp (-((Real.sqrt (u * s) : ℝ) : ℂ) *
          Complex.sqrt (1 + Complex.I * ⟪s⁻¹ • xi, (v : Vec d)⟫))
          ∂velocityMeasure d) ^ (n + 1) := by
  let ν := (TauCeti.Probability.levyMeasure 0 (1 / 2)).prod (velocityMeasure d)
  let g : ℝ × VelocitySpace d → ℂ := fun q ↦
    Complex.exp (-((u : ℂ) * ((s : ℂ) + Complex.I * ⟪xi, (q.2 : Vec d)⟫)) * (q.1 : ℂ))
  have hstep := integrable_step_exp hs hu xi
  have hfac : ∀ (j : Fin (n + 2)) (p : Fin (n + 2) → ℝ × VelocitySpace d),
      ((p j).1 : ℂ) * ∏ k : Fin (n + 2), g (p k) =
        ∏ k : Fin (n + 2), (if k = j then ((p k).1 : ℂ) * g (p k) else g (p k)) := fun j p ↦ by
    classical
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ g (p k)) (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ
        (fun k ↦ if k = j then ((p k).1 : ℂ) * g (p k) else g (p k)) (Finset.mem_univ j)]
    simp only [↓reduceIte, mul_assoc]; congr 1; congr 1
    exact Finset.prod_congr rfl fun k hk ↦ (ite_eq_right_iff.mpr fun h ↦
      absurd h (Finset.ne_of_mem_erase hk)).symm
  have hti : ∀ j : Fin (n + 2), Integrable (fun p : Fin (n + 2) → ℝ × VelocitySpace d ↦
      ((p j).1 : ℂ) * ∏ k : Fin (n + 2), g (p k)) (approxSampleMeasure d (n + 2)) := fun j ↦
    (Integrable.fintype_prod (μ := fun _ : Fin (n + 2) ↦ ν)
      (f := fun k q ↦ if k = j then (q.1 : ℂ) * g q else g q) fun k ↦ by
        split_ifs; exacts [hstep.2, hstep.1]).congr
      (Filter.Eventually.of_forall fun p ↦ (hfac j p).symm)
  have hte : ∀ j : Fin (n + 2), (∫ p : Fin (n + 2) → ℝ × VelocitySpace d,
      ((p j).1 : ℂ) * ∏ k : Fin (n + 2), g (p k) ∂approxSampleMeasure d (n + 2)) =
        (∫ q, (q.1 : ℂ) * g q ∂ν) * (∫ q, g q ∂ν) ^ (n + 1) := fun j ↦ by
    simp_rw [hfac j]
    rw [MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin (n + 2) ↦ ν)
      (f := fun k q ↦ if k = j then (q.1 : ℂ) * g q else g q)]
    classical
    rw [← Finset.mul_prod_erase Finset.univ
      (fun k ↦ ∫ q, (if k = j then (q.1 : ℂ) * g q else g q) ∂ν) (Finset.mem_univ j)]
    simp only [↓reduceIte]; congr 1
    rw [show (∏ k ∈ Finset.univ.erase j, ∫ q, (if k = j then (q.1 : ℂ) * g q else g q) ∂ν) =
        ∏ _k ∈ Finset.univ.erase j, ∫ q, g q ∂ν from
        Finset.prod_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk],
      Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin]; simp
  have hrew : (fun p : Fin (n + 2) → ℝ × VelocitySpace d ↦
      ((∑ j : Fin (n + 2), (p j).1 : ℝ) : ℂ) * Complex.exp (-∑ k : Fin (n + 2),
        ((u : ℂ) * ((s : ℂ) + Complex.I * ⟪xi, ((p k).2 : Vec d)⟫)) * ((p k).1 : ℂ))) =
      fun p ↦ ∑ j : Fin (n + 2), ((p j).1 : ℂ) * ∏ k : Fin (n + 2), g (p k) := funext fun p ↦ by
    rw [Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, Complex.exp_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ congrArg _ (Finset.prod_congr rfl fun _ _ ↦ by
      dsimp [g]; rw [neg_mul])
  refine ⟨hrew ▸ integrable_finsetSum _ fun j _ ↦ hti j, ?_⟩
  rw [hrew, integral_finsetSum _ fun j _ ↦ hti j]
  simp_rw [hte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp only [g, ν]
  rw [(single_step_laplace_eq hs hu xi).2, (single_step_laplace_eq hs hu xi).1]; ring

private lemma resolvent_ballisticApproxMeasure_eq_fubini {d : ℕ} [NeZero d] (n : ℕ) {s : ℝ}
    (hs : 0 < s) (xi : Vec d) :
    ∫ y : Vec d, ((s : ℂ) + Complex.I * ⟪xi, y⟫)⁻¹ ∂(ballisticApproxMeasure d n : Measure _) =
      ∫ u in Ioi (0 : ℝ), ∫ p : Fin (n + 2) → ℝ × VelocitySpace d,
        ((∑ j : Fin (n + 2), (p j).1 : ℝ) : ℂ) * Complex.exp (-∑ k : Fin (n + 2),
          ((u : ℂ) * ((s : ℂ) + Complex.I * ⟪xi, ((p k).2 : Vec d)⟫)) * ((p k).1 : ℂ))
        ∂approxSampleMeasure d (n + 2) := by
  let μ := approxSampleMeasure d (n + 2)
  change ∫ y : Vec d, ((s : ℂ) + Complex.I * ⟪xi, y⟫)⁻¹ ∂(μ.map (barycenterMap d (n + 2))) = _
  rw [integral_map (measurable_barycenterMap d (n + 2)).aemeasurable
    (cont_inv_add_inner hs xi).aestronglyMeasurable]
  let F : (Fin (n + 2) → ℝ × VelocitySpace d) × ℝ → ℂ := fun pu ↦
    ((∑ j : Fin (n + 2), (pu.1 j).1 : ℝ) : ℂ) * Complex.exp (-∑ k : Fin (n + 2),
      ((pu.2 : ℂ) * ((s : ℂ) + Complex.I * ⟪xi, ((pu.1 k).2 : Vec d)⟫)) * ((pu.1 k).1 : ℂ))
  have hae := ae_pos_approxSampleMeasure d (n + 2)
  have hFi : Integrable F (μ.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff' (by fun_prop : Continuous F).aestronglyMeasurable]
    refine ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
               exact (sample_resolvent_slice_eq n hs hu xi).1, ?_⟩
    set m : ℝ := ((n + 2 : ℕ) : ℝ); have hmp : 0 < m := by positivity
    have hne : ∀ u > (0 : ℝ), ∫ p, ‖F (p, u)‖ ∂μ =
        (m / (2 * Real.sqrt (u * s))) * Real.exp (-m * Real.sqrt (u * s)) := fun u hu ↦ by
      have hc : ∫ p, ‖F (p, u)‖ ∂μ = (∫ p, ((∑ j : Fin (n + 2), (p j).1 : ℝ) : ℂ) *
          Complex.exp (-∑ k : Fin (n + 2), ((u : ℂ) * ((s : ℂ) +
            Complex.I * ⟪(0 : Vec d), ((p k).2 : Vec d)⟫)) * ((p k).1 : ℂ)) ∂μ).re := by
        rw [← Complex.reCLM_apply,
          ← Complex.reCLM.integral_comp_comm (sample_resolvent_slice_eq n hs hu (0 : Vec d)).1]
        refine integral_congr_ae ?_; filter_upwards [hae] with p hp
        dsimp [F]; rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ (hp i).le), Complex.norm_exp,
          Complex.re_ofReal_mul]; congr 1
        simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, add_zero, Complex.neg_re,
          Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
          Complex.I_re, Complex.I_im, zero_mul, Complex.add_re, Complex.add_im]
        rw [show (-∑ k : Fin (n + 2), (u : ℂ) * (s : ℂ) * ((p k).1 : ℂ)) =
            ((-∑ k : Fin (n + 2), u * s * (p k).1 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_exp, Complex.ofReal_re]
      rw [hc, (sample_resolvent_slice_eq n hs hu (0 : Vec d)).2]
      simp only [smul_zero, inner_zero_left, Complex.ofReal_zero, mul_zero, add_zero,
        Complex.sqrt_one, inv_one, one_mul, mul_one, integral_const, probReal_univ, one_smul]
      rw [show Complex.exp (-((Real.sqrt (u * s) : ℝ) : ℂ)) =
          ((Real.exp (-Real.sqrt (u * s)) : ℝ) : ℂ) by rw [Complex.ofReal_exp]; push_cast; rfl,
        ← Complex.ofReal_pow, ← Real.exp_nat_mul, show
        (((n + 2 : ℕ) : ℂ) * (2 * ((Real.sqrt (u * s) : ℝ) : ℂ))⁻¹) *
          ((Real.exp (-Real.sqrt (u * s)) : ℝ) : ℂ) *
          ((Real.exp ((n + 1 : ℕ) * -Real.sqrt (u * s)) : ℝ) : ℂ) =
          ((m * (2 * Real.sqrt (u * s))⁻¹ * (Real.exp (-Real.sqrt (u * s)) *
            Real.exp ((n + 1 : ℕ) * -Real.sqrt (u * s))) : ℝ) : ℂ) by dsimp [m]; push_cast; ring,
        Complex.ofReal_re, ← Real.exp_add, div_eq_mul_inv]
      congr 2; dsimp [m]; push_cast; ring
    refine (MeasureTheory.integrableOn_Ioi_deriv_of_nonneg
      (g := fun u : ℝ ↦ -s⁻¹ * Real.exp (-m * Real.sqrt (u * s))) (l := 0)
      (by fun_prop : Continuous _).continuousWithinAt
      (fun u hu ↦ by
        dsimp [Ioi] at hu; have hus : 0 < u * s := mul_pos hu hs
        refine ((((((hasDerivAt_id u).mul_const s).sqrt hus.ne').const_mul (-m)).exp).const_mul
          (-s⁻¹)).congr_deriv ?_
        dsimp only [id_eq]; field_simp [hs.ne', (Real.sqrt_pos.mpr hus).ne'])
      (fun u hu ↦ by dsimp [Ioi] at hu; positivity)
      (by simpa using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
        (neg_lt_zero.mpr hmp) (Real.tendsto_sqrt_atTop.comp
          (tendsto_id.atTop_mul_const hs)))).const_mul (-s⁻¹))).congr_fun
      (fun u hu ↦ (hne u hu).symm) measurableSet_Ioi
  rw [← integral_prod_symm _ hFi, integral_prod _ hFi]
  refine integral_congr_ae ?_; filter_upwards [hae] with p hp
  set S : ℝ := ∑ j : Fin (n + 2), (p j).1
  have hSp : 0 < S := Finset.sum_pos (fun i _ ↦ hp i) Finset.univ_nonempty
  set a : ℂ := -((S : ℂ) * ((s : ℂ) + Complex.I * ⟪xi, barycenterMap d (n + 2) p⟫))
  have har : a.re < 0 := by dsimp [a]; simp [mul_pos hSp hs]
  simp_rw [show ∀ u : ℝ, F (p, u) = (S : ℂ) * Complex.exp (a * (u : ℂ)) from fun u ↦ by
    dsimp [F, S, a]; congr 2
    have hS_ne : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hSp.ne'
    have hib : ((⟪xi, barycenterMap d (n + 2) p⟫ : ℝ) : ℂ) =
        (S : ℂ)⁻¹ * ∑ k : Fin (n + 2), ((p k).1 : ℂ) * (⟪xi, ((p k).2 : Vec d)⟫ : ℂ) := by
      simp only [barycenterMap, real_inner_smul_right, inner_sum]; dsimp [S]; push_cast; rfl
    rw [hib, show -((S : ℂ) * ((s : ℂ) + Complex.I * ((S : ℂ)⁻¹ * ∑ k : Fin (n + 2),
        ((p k).1 : ℂ) * (⟪xi, ((p k).2 : Vec d)⟫ : ℂ)))) * (u : ℂ) =
        -(u : ℂ) * ((s : ℂ) * (S : ℂ) + Complex.I * ∑ k : Fin (n + 2), ((p k).1 : ℂ) *
          (⟪xi, ((p k).2 : Vec d)⟫ : ℂ)) by field_simp [hS_ne],
      show (S : ℂ) = ∑ k : Fin (n + 2), ((p k).1 : ℂ) by dsimp [S]; push_cast; rfl,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring,
    integral_const_mul, integral_exp_mul_complex_Ioi har 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]; dsimp [a]
  field_simp [Complex.ofReal_ne_zero.mpr hSp.ne', add_I_mul_ne_zero hs _]

/-- Asymptotic convergence of the resolvent of `ballisticApproxMeasure d n` as `n → ∞` to
`2 s⁻¹ H(s⁻¹ ξ)` for every `s > 0` and `ξ ∈ \mathbb{R}^d`. -/
theorem tendsto_integral_inv_add_inner_ballisticApproxMeasure (d : ℕ) [NeZero d] {s : ℝ}
    (hs : 0 < s) (xi : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n : ℕ ↦ ∫ y : EuclideanSpace ℝ (Fin d),
        ((s : ℂ) + Complex.I * ⟪xi, y⟫)⁻¹ ∂(ballisticApproxMeasure d n : Measure _))
      atTop (𝓝 (2 * ((s : ℂ))⁻¹ * ballisticH d (s⁻¹ • xi))) := by
  let w : VelocitySpace d → ℂ := fun v ↦ Complex.sqrt (1 + Complex.I * ⟪s⁻¹ • xi, (v : Vec d)⟫)
  let A : ℝ → ℂ := fun t ↦
    ∫ v : VelocitySpace d, (w v)⁻¹ * Complex.exp (-(t : ℂ) * w v) ∂velocityMeasure d
  let B : ℝ → ℂ := fun t ↦ ∫ v : VelocitySpace d, Complex.exp (-(t : ℂ) * w v) ∂velocityMeasure d
  let D : ℂ := ∫ v : VelocitySpace d, w v ∂velocityMeasure d
  have hDr : 0 < D.re := ballisticH_denom_re_pos (s⁻¹ • xi)
  have hwc : Continuous w := cont_sqrt_inner (s⁻¹ • xi)
  have hwic : Continuous (fun v : VelocitySpace d ↦ (w v)⁻¹) := cont_inv_sqrt_inner (s⁻¹ • xi)
  have hwi : Integrable w (velocityMeasure d) := integrable_vel hwc
  obtain ⟨v₀, -, hv₀⟩ := isCompact_univ.exists_isMinOn ⟨baseVel d, Set.mem_univ _⟩
    (Complex.continuous_re.comp hwc).continuousOn
  set c₀ : ℝ := (w v₀).re; have hc₀ : 0 < c₀ := sqrt_one_add_I_re_pos _
  have hwr : ∀ v : VelocitySpace d, c₀ ≤ (w v).re := fun v ↦ hv₀ (Set.mem_univ v)
  obtain ⟨v₂, -, hv₂⟩ := isCompact_univ.exists_isMaxOn ⟨baseVel d, Set.mem_univ _⟩
    (continuous_norm.comp hwc).continuousOn
  set Cw : ℝ := max 1 ‖w v₂‖; have hCw : 0 < Cw := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hwn : ∀ v : VelocitySpace d, ‖w v‖ ≤ Cw := fun v ↦
    (hv₂ (Set.mem_univ v)).trans (le_max_right 1 _)
  have hwin : ∀ v : VelocitySpace d, ‖(w v)⁻¹‖ ≤ c₀⁻¹ := fun v ↦ by
    rw [norm_inv]; exact inv_anti₀ hc₀ ((hwr v).trans (Complex.re_le_norm (w v)))
  have hres : ∀ n : ℕ,
      (∫ y : Vec d, ((s : ℂ) + Complex.I * ⟪xi, y⟫)⁻¹ ∂(ballisticApproxMeasure d n : Measure _)) =
      ((s : ℂ))⁻¹ * ∫ r in Ioi (0 : ℝ),
        A (r / ((n + 2 : ℕ) : ℝ)) * (B (r / ((n + 2 : ℕ) : ℝ))) ^ (n + 1) := fun n ↦ by
    rw [resolvent_ballisticApproxMeasure_eq_fubini n hs xi,
      setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ (sample_resolvent_slice_eq n hs hu xi).2,
      ← MeasureTheory.integral_comp_rpow_Ioi_of_pos
        (g := fun u : ℝ ↦ (((n + 2 : ℕ) : ℂ) * (2 * ((Real.sqrt (u * s) : ℝ) : ℂ))⁻¹) *
          A (Real.sqrt (u * s)) * (B (Real.sqrt (u * s))) ^ (n + 1)) two_pos,
      setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ by
        dsimp [Ioi] at hx ⊢
        rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two,
          Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hx.ne',
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne'] : EqOn _
        (fun x : ℝ ↦ (((n + 2 : ℕ) : ℂ) * ((Real.sqrt s : ℝ) : ℂ)⁻¹) *
          (A (x * Real.sqrt s) * (B (x * Real.sqrt s)) ^ (n + 1))) (Ioi (0 : ℝ))),
      integral_const_mul]
    set m : ℝ := ((n + 2 : ℕ) : ℝ); have hmp : 0 < m := by positivity
    have hcr := MeasureTheory.integral_comp_mul_right_Ioi'
      (fun x : ℝ ↦ A (x * Real.sqrt s) * (B (x * Real.sqrt s)) ^ (n + 1))
      0 (inv_pos.mpr (mul_pos hmp (Real.sqrt_pos.mpr hs)))
    rw [zero_mul] at hcr
    simp_rw [show ∀ r : ℝ, (r * (m * Real.sqrt s)⁻¹) * Real.sqrt s = r / m from fun r ↦ by
      field_simp [hmp.ne', (Real.sqrt_pos.mpr hs).ne']] at hcr
    rw [← hcr, Complex.real_smul, ← mul_assoc]
    congr 1; dsimp [m]; rw [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast,
      ← show ((Real.sqrt s : ℝ) : ℂ) ^ 2 = (s : ℂ) by rw [← Complex.ofReal_pow, Real.sq_sqrt hs.le]]
    have hm_ne : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hm_ne, Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne']
  simp_rw [hres]
  have hlim : ∫ r in Ioi (0 : ℝ), (∫ v : VelocitySpace d, (w v)⁻¹ ∂velocityMeasure d) *
      Complex.exp (-(r : ℂ) * D) = 2 * ballisticH d (s⁻¹ • xi) := by
    simp_rw [show ∀ r : ℝ, -(r : ℂ) * D = (-D) * (r : ℂ) by intro r; ring]
    rw [integral_const_mul, integral_exp_mul_complex_Ioi (by simp [hDr] : (-D).re < 0) 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, ballisticH_def]
    have hDn : D ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hDr; linarith
    dsimp [D, w] at hDn ⊢; field_simp [hDn]
  rw [show 2 * ((s : ℂ))⁻¹ * ballisticH d (s⁻¹ • xi) =
      ((s : ℂ))⁻¹ * (2 * ballisticH d (s⁻¹ • xi)) by ring, ← hlim]
  refine Filter.Tendsto.const_mul ((s : ℂ))⁻¹ ?_
  have hAc : ContinuousOn A (Ici 0) :=
    (continuousOn_iff_continuous_domRestrict (f := A) (s := Ici 0)).mpr <|
      continuous_of_dominated (bound := fun _ : VelocitySpace d ↦ c₀⁻¹)
        (fun t ↦ (hwic.mul (Complex.continuous_exp.comp
          (continuous_const.mul hwc))).aestronglyMeasurable)
        (fun t ↦ Filter.Eventually.of_forall fun v ↦ by
          have ht : 0 ≤ (t : ℝ) := t.2
          rw [norm_mul, Complex.norm_exp,
            show (-((t : ℝ) : ℂ) * w v).re = -(t : ℝ) * (w v).re by simp]
          exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [hwr v]))
            (norm_nonneg _)).trans (by simpa using hwin v))
        (integrable_const c₀⁻¹) (Filter.Eventually.of_forall fun _ ↦ by fun_prop)
  have hBc : ContinuousOn B (Ici 0) :=
    (continuousOn_iff_continuous_domRestrict (f := B) (s := Ici 0)).mpr <|
      continuous_of_dominated (bound := fun _ : VelocitySpace d ↦ (1 : ℝ))
        (fun t ↦ (Complex.continuous_exp.comp (continuous_const.mul hwc)).aestronglyMeasurable)
        (fun t ↦ Filter.Eventually.of_forall fun v ↦ by
          have ht : 0 ≤ (t : ℝ) := t.2
          rw [Complex.norm_exp, show (-((t : ℝ) : ℂ) * w v).re = -(t : ℝ) * (w v).re by simp]
          exact Real.exp_le_one_iff.mpr (by nlinarith [hwr v]))
        (integrable_const 1) (Filter.Eventually.of_forall fun _ ↦ by fun_prop)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun r : ℝ ↦ c₀⁻¹ * Real.exp (-(c₀ / 2) * r))
    (Filter.Eventually.of_forall fun n ↦
      ((hAc.comp (continuous_id.div_const _).continuousOn
        (fun _ hr ↦ div_nonneg (le_of_lt hr) (by positivity))).mul
        ((hBc.comp (continuous_id.div_const _).continuousOn
          (fun _ hr ↦ div_nonneg (le_of_lt hr) (by positivity))).pow _)).aestronglyMeasurable
        measurableSet_Ioi)
    (Filter.Eventually.of_forall fun n ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr; dsimp [Ioi] at hr
      set t : ℝ := r / ((n + 2 : ℕ) : ℝ); have ht : 0 ≤ t := by positivity
      have hAb : ‖A t‖ ≤ c₀⁻¹ := (norm_integral_le_integral_norm _).trans <|
        (integral_mono (integrable_vel (f := fun v ↦ (w v)⁻¹ * Complex.exp (-(t : ℂ) * w v))
          (hwic.mul (Complex.continuous_exp.comp (continuous_const.mul hwc)))).norm
          (integrable_const c₀⁻¹) fun v ↦ by
            rw [norm_mul, Complex.norm_exp, show (-(t : ℂ) * w v).re = -t * (w v).re by simp]
            exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [hwr v]))
              (norm_nonneg _)).trans (by simpa using hwin v)).trans_eq (by simp)
      have hBb : ‖B t‖ ≤ Real.exp (-c₀ * t) := (norm_integral_le_integral_norm _).trans <|
        (integral_mono (integrable_vel (f := fun v ↦ Complex.exp (-(t : ℂ) * w v))
          (Complex.continuous_exp.comp (continuous_const.mul hwc))).norm
          (integrable_const (Real.exp (-c₀ * t))) fun v ↦ by
            rw [Complex.norm_exp, show (-(t : ℂ) * w v).re = -t * (w v).re by simp]
            exact Real.exp_le_exp.mpr (by nlinarith [hwr v])).trans_eq (by simp)
      rw [norm_mul, norm_pow]
      refine mul_le_mul hAb ((pow_le_pow_left₀ (norm_nonneg _) hBb _).trans ?_)
        (pow_nonneg (norm_nonneg _) _) (inv_nonneg.mpr hc₀.le)
      rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
      have hf : (1 / 2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; push_cast; linarith
      have hcr : 0 < c₀ * r := mul_pos hc₀ hr
      calc ((n + 1 : ℕ) : ℝ) * (-c₀ * t)
          = -(c₀ * r) * (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) := by dsimp [t]; ring
        _ ≤ -(c₀ / 2) * r := by nlinarith)
    ((integrableOn_exp_mul_Ioi (by linarith) 0).const_mul c₀⁻¹) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr; dsimp [Ioi] at hr
  have ht0 : Tendsto (fun n : ℕ ↦ r / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  have hAl : Tendsto (fun n : ℕ ↦ A (r / ((n + 2 : ℕ) : ℝ))) atTop
      (𝓝 (∫ v : VelocitySpace d, (w v)⁻¹ ∂velocityMeasure d)) := by
    rw [show (∫ v : VelocitySpace d, (w v)⁻¹ ∂velocityMeasure d) = A 0 by simp [A]]
    exact (hAc 0 (le_refl (0 : ℝ))).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht0
        (Filter.Eventually.of_forall fun _ ↦ div_nonneg hr.le (by positivity)))
  refine hAl.mul ?_
  let g : ℕ → ℂ := fun n ↦ B (r / ((n + 1 : ℕ) : ℝ)) - 1
  simp_rw [show ∀ n : ℕ, (B (r / ((n + 2 : ℕ) : ℝ))) ^ (n + 1) = (1 + g (n + 1)) ^ (n + 1)
    from fun _ ↦ by dsimp [g]; ring]
  refine (Complex.tendsto_one_add_pow_exp_of_tendsto (g := g) (t := -(r : ℂ) * D)
    (tendsto_iff_norm_sub_tendsto_zero.mpr ?_)).comp (tendsto_add_atTop_nat 1)
  have hBt : ∀ {t : ℝ}, 0 ≤ t → t ≤ Cw⁻¹ → ‖B t - (1 - (t : ℂ) * D)‖ ≤ (t * Cw) ^ 2 := by
    intro t ht htC
    rw [show (1 : ℂ) - (t : ℂ) * D =
        ∫ v : VelocitySpace d, (1 - (t : ℂ) * w v) ∂velocityMeasure d by
      rw [integral_sub (integrable_const (1 : ℂ)) (hwi.const_mul _), integral_const,
        probReal_univ, one_smul, integral_const_mul]]
    dsimp [B]
    rw [← integral_sub (f := fun v : VelocitySpace d ↦ Complex.exp (-(t : ℂ) * w v))
      (g := fun v : VelocitySpace d ↦ (1 : ℂ) - (t : ℂ) * w v)
      (integrable_vel (Complex.continuous_exp.comp (continuous_const.mul hwc)))
      ((integrable_const (1 : ℂ)).sub (hwi.const_mul _))]
    refine (norm_integral_le_integral_norm _).trans <| (integral_mono
      (integrable_vel (f := fun v ↦ Complex.exp (-(t : ℂ) * w v) - (1 - (t : ℂ) * w v))
        ((Complex.continuous_exp.comp (continuous_const.mul hwc)).sub
          (continuous_const.sub (continuous_const.mul hwc)))).norm
      (integrable_const ((t * Cw) ^ 2)) fun v ↦ ?_).trans_eq (by simp)
    have hzl : ‖-(t : ℂ) * w v‖ ≤ 1 := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht]
      exact (mul_le_mul_of_nonneg_left (hwn v) ht).trans
        ((mul_le_mul_of_nonneg_right htC hCw.le).trans_eq (inv_mul_cancel₀ hCw.ne'))
    rw [show Complex.exp (-(t : ℂ) * w v) - (1 - (t : ℂ) * w v) =
      Complex.exp (-(t : ℂ) * w v) - 1 - (-(t : ℂ) * w v) by ring]
    refine (Complex.norm_exp_sub_one_sub_id_le hzl).trans ?_
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hwn v) ht) 2
  have ht0' : Tendsto (fun n : ℕ ↦ r / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  refine squeeze_zero'
    (g := fun n : ℕ ↦ ((n : ℕ) : ℝ) * (r / ((n + 1 : ℕ) : ℝ) * Cw) ^ 2 +
      r / ((n + 1 : ℕ) : ℝ) * ‖D‖)
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [ht0'.eventually_le_const (inv_pos.mpr hCw)] with n hnC
    set t : ℝ := r / ((n + 1 : ℕ) : ℝ)
    rw [show ((n : ℕ) : ℂ) * g n - -(r : ℂ) * D =
        ((n : ℕ) : ℂ) * (B t - (1 - (t : ℂ) * D)) + (t : ℂ) * D by
      dsimp [g, t]
      have hrt : (r : ℂ) = ((n + 1 : ℕ) : ℂ) * ((r / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
        push_cast
        field_simp [(by exact_mod_cast (by omega : n + 1 ≠ 0) : ((n : ℂ) + 1) ≠ 0)]
      rw [hrt]; push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_natCast, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have := hBt (by positivity) hnC; gcongr
  · have ht1 : Tendsto (fun n : ℕ ↦
        ((n : ℕ) : ℝ) * (r / ((n + 1 : ℕ) : ℝ) * Cw) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_)
        (by simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
          ((r * Cw) ^ 2)))
      have hmp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1 : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
      calc (n : ℝ) * (r / ((n + 1 : ℕ) : ℝ) * Cw) ^ 2
          ≤ ((n : ℝ) + 1) * (r / ((n : ℝ) + 1) * Cw) ^ 2 := by push_cast; gcongr
        _ = (r * Cw) ^ 2 * ((n : ℝ) + 1)⁻¹ := by field_simp [hmp.ne']
    simpa using ht1.add (ht0'.mul_const ‖D‖)

end

end Papers.arxiv_2501_02240
