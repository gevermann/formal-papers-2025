module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "Quantized Orbital Angular
   Momentum from Discrete Chaotic Phase Surfaces", arXiv:2507.10229 (v1),
   https://arxiv.org/abs/2507.10229. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10229.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Discrete Chaos Model, OAM Level Structure, and Coherence Ratio

This module formalizes the discrete chaotic phase surface model, the quantized orbital angular
momentum (OAM) level structure separating allowed and forbidden modes, and the coherent-versus-
incoherent power analysis.

## Main declarations

- `Papers.arxiv_2507_10229.discreteChaoticPhase`: phase surface
  $\phi(r, \theta) = \alpha \theta + \delta(r, \theta)$ combining a discrete integer azimuthal
  bias $\alpha \in \mathbb{Z}$ with spatial disorder $\delta(r, \theta)$.
- `Papers.arxiv_2507_10229.integral_cexp_I_mul_gaussian`: characteristic function evaluation
  $\mathbb{E}[e^{iX}] = e^{-v/2}$ for $X \sim \mathcal{N}(0, v)$.
- `Papers.arxiv_2507_10229.ensemblePhaseFactor_discreteChaos` and
  `Papers.arxiv_2507_10229.ensemblePhaseFactor_discreteChaos_finset`: factorized ensemble
  phase factor $\langle e^{i\phi(r, \theta)} \rangle = e^{-v/2} \sum_k p_k e^{ik\theta}$.
- `Papers.arxiv_2507_10229.ensembleOamAmplitude_discreteChaos`: exact ensemble OAM amplitude
  $\langle a_\ell(r) \rangle = E_0 e^{-v/2} p_\ell$.
- `Papers.arxiv_2507_10229.oamLevelStructure`: the quantized OAM level structure separating
  allowed levels ($p_\ell > 0$) from forbidden levels ($p_\ell = 0$), together with
  `oamLevelStructure_allowed`, `oamLevelStructure_forbidden`, `oamLevelStructure_ratio`, and
  `tsum_coherentOamPower_discreteChaos`.
- `Papers.arxiv_2507_10229.coherentOamPower_le_incoherentOamPower`,
  `Papers.arxiv_2507_10229.coherenceRatio`,
  `Papers.arxiv_2507_10229.incoherentOamPower_discreteChaos_allowed_pos`, and
  `Papers.arxiv_2507_10229.coherenceRatio_discreteChaos_allowed_pos`: upper bound
  $\lVert \langle a_\ell(r) \rangle \rVert^2 \le \langle \lVert a_\ell(r) \rangle^2 \rangle$,
  strict positivity of incoherent power and coherence ratio on allowed OAM levels, and
  vanishing of the coherence ratio on forbidden OAM levels.

## Source correspondence

Formalizes Section 3 (`sec:The Discrete Chaos Model`, equations `eq:discrete_model`,
`eq:ensemble_phase`, `eq:selection_result`, `eq:level_structure`, and
`theorem:OAM Level Structure`) and Section 8.5 (`Coherent versus Incoherent Power Analysis`) of
`arXiv:2507.10229v1` (`CT_11.tex`).
-/

public section

open MeasureTheory ProbabilityTheory Set

open scoped Real

namespace Papers.arxiv_2507_10229

private lemma two_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

private lemma summable_prob_int_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {α : Ω → ℤ} {p : ℤ → ℝ}
    (hα_meas : Measurable α) (hα_prob : ∀ k : ℤ, P.real {ω | α ω = k} = p k) :
    Summable p := by
  have hdisj : Pairwise fun i j : ℤ ↦ Disjoint {ω | α ω = i} {ω | α ω = j} := by
    intro i j hij
    rw [Set.disjoint_left]
    intro ω hωi hωj
    exact hij (hωi.symm.trans hωj)
  have hmeas : ∀ k : ℤ, MeasurableSet {ω | α ω = k} :=
    fun k ↦ hα_meas (measurableSet_singleton k)
  have hunion : (⋃ k : ℤ, {ω | α ω = k}) = Set.univ := by
    ext ω
    simp
  have htsum_enn : (∑' k : ℤ, P {ω | α ω = k}) ≠ ⊤ := by
    rw [← measure_iUnion hdisj hmeas, hunion, measure_univ]
    exact ENNReal.one_ne_top
  have hsum_real : Summable fun k : ℤ ↦ (P {ω | α ω = k}).toReal :=
    ENNReal.summable_toReal htsum_enn
  refine hsum_real.congr fun k ↦ ?_
  simpa [Measure.real] using hα_prob k

private lemma prob_int_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {α : Ω → ℤ} {p : ℤ → ℝ}
    (hα_prob : ∀ k : ℤ, P.real {ω | α ω = k} = p k) (k : ℤ) :
    0 ≤ p k := by
  rw [← hα_prob k]
  exact ENNReal.toReal_nonneg

private lemma norm_cexp_I_mul_int_mul_real (k : ℤ) (θ : ℝ) :
    ‖Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))‖ = 1 := by
  have h : Complex.I * (k : ℂ) * (θ : ℂ) = Complex.I * (((k : ℝ) * θ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h, Complex.norm_exp_I_mul_ofReal]

private lemma norm_cexp_neg_half_nnreal_sq (v : NNReal) :
    ‖Complex.exp (-(v : ℂ) / 2)‖ ^ 2 = Real.exp (-(v : ℝ)) := by
  have h : -(v : ℂ) / 2 = ((-(v : ℝ) / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal, ← Real.exp_nat_mul]
  congr 1
  ring

private lemma norm_oamAmplitude_le {E₀ : ℂ} (φ : ℝ → ℝ → ℝ) (l : ℤ) (r : ℝ) :
    ‖oamAmplitude E₀ φ l r‖ ≤ ‖E₀‖ := by
  rw [oamAmplitude_def, norm_mul]
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := two_pi_pos
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := hpi_pos.ne'
  have hpref : ‖E₀ / (2 * Real.pi : ℂ)‖ = ‖E₀‖ / (2 * Real.pi) := by
    have h2pi : ((2 * Real.pi : ℝ) : ℂ) = (2 * Real.pi : ℂ) := by push_cast; rfl
    rw [norm_div, ← h2pi, Complex.norm_real, Real.norm_of_nonneg hpi_pos.le]
  have hint :
      ‖∫ θ in (0 : ℝ)..2 * Real.pi,
        Complex.exp (Complex.I * (φ r θ : ℂ)) * Complex.exp (-Complex.I * (l : ℂ) * (θ : ℂ))‖ ≤
        1 * |2 * Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal,
      show -Complex.I * (l : ℂ) * (θ : ℂ) = Complex.I * ((-(l : ℝ) * θ : ℝ) : ℂ) by
        push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, mul_one]
  rw [sub_zero, one_mul, abs_of_pos hpi_pos] at hint
  rw [hpref]
  calc
    (‖E₀‖ / (2 * Real.pi)) *
        ‖∫ θ in (0 : ℝ)..2 * Real.pi,
          Complex.exp (Complex.I * (φ r θ : ℂ)) * Complex.exp (-Complex.I * (l : ℂ) * (θ : ℂ))‖
      ≤ (‖E₀‖ / (2 * Real.pi)) * (2 * Real.pi) := by
        gcongr
    _ = ‖E₀‖ := div_mul_cancel₀ _ hpi_ne

/-- Discrete chaotic optical phase surface $\phi(r, \theta) = \alpha \theta + \delta(r, \theta)$
combining a discrete integer azimuthal bias $\alpha \in \mathbb{Z}$ with a spatially chaotic
phase fluctuation $\delta(r, \theta)$. -/
@[expose] def discreteChaoticPhase {Ω : Type*} (α : Ω → ℤ) (δ : Ω → ℝ → ℝ → ℝ)
    (ω : Ω) (r θ : ℝ) : ℝ :=
  (α ω : ℝ) * θ + δ ω r θ

/-- Defining equation for `discreteChaoticPhase`. -/
lemma discreteChaoticPhase_def {Ω : Type*} (α : Ω → ℤ) (δ : Ω → ℝ → ℝ → ℝ)
    (ω : Ω) (r θ : ℝ) :
    discreteChaoticPhase α δ ω r θ = (α ω : ℝ) * θ + δ ω r θ :=
  rfl

/-- Characteristic function identity $\mathbb{E}[e^{iX}] = e^{-v/2}$ for a centered real
Gaussian random variable $X$ of variance $v \ge 0$. -/
theorem integral_cexp_I_mul_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {v : NNReal}
    (hX_meas : Measurable X) (hX_law : P.map X = gaussianReal 0 v) :
    ∫ ω, Complex.exp (Complex.I * (X ω : ℂ)) ∂P = Complex.exp (-(v : ℂ) / 2) := by
  have hmap :
      ∫ x, Complex.exp (Complex.I * (x : ℂ)) ∂(P.map X) =
        ∫ ω, Complex.exp (Complex.I * (X ω : ℂ)) ∂P := by
    refine integral_map hX_meas.aemeasurable ?_
    have hm : Measurable fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ)) := by fun_prop
    exact hm.aestronglyMeasurable
  rw [← hmap, hX_law]
  have hchar := charFun_apply_real (μ := gaussianReal 0 v) 1
  rw [charFun_gaussianReal] at hchar
  have hint_eq :
      (∫ x, Complex.exp (Complex.I * (x : ℂ)) ∂gaussianReal 0 v) =
        ∫ x, Complex.exp ((1 : ℝ) * (x : ℂ) * Complex.I) ∂gaussianReal 0 v := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    push_cast
    congr 1
    ring
  rw [hint_eq, ← hchar]
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, zero_sub, one_pow, mul_one]
  congr 1
  ring

/-- Factorization of the ensemble-averaged complex phase factor
$\langle e^{i\phi(r, \theta)} \rangle = e^{-v/2} \sum_{k \in \mathbb{Z}} p_k e^{ik\theta}$
for the discrete chaos model with independent integer bias $\alpha$ and centered Gaussian
disorder $\delta(r, \theta)$ of variance $v$. -/
theorem ensemblePhaseFactor_discreteChaos {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {α : Ω → ℤ} {δ : Ω → ℝ → ℝ → ℝ} {p : ℤ → ℝ} {v : NNReal} {r θ : ℝ}
    (hα_meas : Measurable α) (hα_prob : ∀ k : ℤ, P.real {ω | α ω = k} = p k)
    (hδ_meas : Measurable (fun ω ↦ δ ω r θ))
    (hδ_law : P.map (fun ω ↦ δ ω r θ) = gaussianReal 0 v)
    (hindep : IndepFun α (fun ω ↦ δ ω r θ) P) :
    ensemblePhaseFactor P (discreteChaoticPhase α δ) r θ =
      Complex.exp (-(v : ℂ) / 2) *
        ∑' k : ℤ, (p k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
  let f : Ω → ℂ := fun ω ↦ Complex.exp (Complex.I * (α ω : ℂ) * (θ : ℂ))
  let g : Ω → ℂ := fun ω ↦ Complex.exp (Complex.I * (δ ω r θ : ℂ))
  have hφ_meas : Measurable fun k : ℤ ↦ Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) :=
    measurable_of_countable _
  have hψ_meas : Measurable fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ)) := by fun_prop
  have hf_meas : Measurable f := hφ_meas.comp hα_meas
  have hg_meas : Measurable g := hψ_meas.comp hδ_meas
  have hindep_fg : IndepFun f g P := hindep.comp hφ_meas hψ_meas
  have hsplit :
      ensemblePhaseFactor P (discreteChaoticPhase α δ) r θ = ∫ ω, f ω * g ω ∂P := by
    rw [ensemblePhaseFactor_def]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only [f, g, discreteChaoticPhase]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hsplit, hindep_fg.integral_fun_mul_eq_mul_integral hf_meas.aestronglyMeasurable
    hg_meas.aestronglyMeasurable, integral_cexp_I_mul_gaussian hδ_meas hδ_law, mul_comm]
  congr 1
  let F : ℤ → Ω → ℂ := fun k ω ↦
    {ω' | α ω' = k}.indicator (fun _ ↦ Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) ω
  have hmeas_set : ∀ k : ℤ, MeasurableSet {ω | α ω = k} :=
    fun k ↦ hα_meas (measurableSet_singleton k)
  have hF_int : ∀ k : ℤ, Integrable (F k) P := by
    intro k
    rw [integrable_indicator_iff (hmeas_set k)]
    exact integrableOn_const
  have hF_norm : ∀ k : ℤ, ∫ ω, ‖F k ω‖ ∂P = p k := by
    intro k
    have hnorm_eq :
        (fun ω ↦ ‖F k ω‖) = {ω' | α ω' = k}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      dsimp only [F]
      by_cases hω : α ω = k
      · simp [hω, norm_cexp_I_mul_int_mul_real]
      · simp [hω]
    rw [hnorm_eq, integral_indicator_const (1 : ℝ) (hmeas_set k), smul_eq_mul, mul_one, hα_prob k]
  have hF_sum : Summable fun k : ℤ ↦ ∫ ω, ‖F k ω‖ ∂P :=
    (summable_prob_int_eq P hα_meas hα_prob).congr fun k ↦ (hF_norm k).symm
  have hf_eq_tsum : f = fun ω ↦ ∑' k : ℤ, F k ω := by
    ext ω
    symm
    refine (tsum_eq_single (α ω) ?_).trans ?_
    · intro k hk
      simp [F, Ne.symm hk]
    · simp [F, f]
  rw [hf_eq_tsum, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  refine tsum_congr fun k ↦ ?_
  dsimp only [F]
  rw [integral_indicator_const _ (hmeas_set k), Complex.real_smul, hα_prob k]

/-- Finite-support form of `ensemblePhaseFactor_discreteChaos` when the discrete bias probabilities
$p_k$ vanish outside a finite set $S \subset \mathbb{Z}$. -/
theorem ensemblePhaseFactor_discreteChaos_finset {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {α : Ω → ℤ} {δ : Ω → ℝ → ℝ → ℝ} {p : ℤ → ℝ} {S : Finset ℤ} {v : NNReal} {r θ : ℝ}
    (hα_meas : Measurable α) (hα_prob : ∀ k : ℤ, P.real {ω | α ω = k} = p k)
    (hsupp : ∀ k ∉ S, p k = 0)
    (hδ_meas : Measurable (fun ω ↦ δ ω r θ))
    (hδ_law : P.map (fun ω ↦ δ ω r θ) = gaussianReal 0 v)
    (hindep : IndepFun α (fun ω ↦ δ ω r θ) P) :
    ensemblePhaseFactor P (discreteChaoticPhase α δ) r θ =
      Complex.exp (-(v : ℂ) / 2) *
        ∑ k ∈ S, (p k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
  rw [ensemblePhaseFactor_discreteChaos P hα_meas hα_prob hδ_meas hδ_law hindep]
  congr 1
  refine tsum_eq_sum fun k hk ↦ ?_
  simp [hsupp k hk]

/-- Exact ensemble-averaged OAM amplitude $\langle a_\ell(r) \rangle = E_0 e^{-v/2} p_\ell$ for
the discrete chaos model. -/
theorem ensembleOamAmplitude_discreteChaos {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E₀ : ℂ)
    {α : Ω → ℤ} {δ : Ω → ℝ → ℝ → ℝ} {p : ℤ → ℝ} {v : NNReal} (l : ℤ) (r : ℝ)
    (hα_meas : Measurable α) (hα_prob : ∀ k : ℤ, P.real {ω | α ω = k} = p k)
    (hδ_meas : ∀ θ : ℝ, Measurable (fun ω ↦ δ ω r θ))
    (hδ_law : ∀ θ : ℝ, P.map (fun ω ↦ δ ω r θ) = gaussianReal 0 v)
    (hindep : ∀ θ : ℝ, IndepFun α (fun ω ↦ δ ω r θ) P) :
    ensembleOamAmplitude P E₀ (discreteChaoticPhase α δ) l r =
      E₀ * Complex.exp (-(v : ℂ) / 2) * (p l : ℂ) := by
  rw [ensembleOamAmplitude_def]
  let F : ℤ → ℝ → ℂ := fun k θ ↦
    (p k : ℂ) * Complex.exp (Complex.I * ((k : ℂ) - (l : ℂ)) * (θ : ℂ))
  have hint_rew :
      (∫ θ in (0 : ℝ)..2 * Real.pi,
        ensemblePhaseFactor P (discreteChaoticPhase α δ) r θ *
          Complex.exp (-Complex.I * (l : ℂ) * (θ : ℂ))) =
        Complex.exp (-(v : ℂ) / 2) *
          ∫ θ in (0 : ℝ)..2 * Real.pi, ∑' k : ℤ, F k θ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [ensemblePhaseFactor_discreteChaos P hα_meas hα_prob (hδ_meas θ) (hδ_law θ) (hindep θ),
      mul_assoc, ← tsum_mul_right]
    congr 1
    refine tsum_congr fun k ↦ ?_
    dsimp only [F]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  rw [hint_rew, intervalIntegral.integral_of_le two_pi_pos.le]
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have hF_int : ∀ k : ℤ, Integrable (F k) μ := by
    intro k
    have hcont : Continuous (F k) := by
      dsimp only [F]
      fun_prop
    exact hcont.integrableOn_Ioc
  have hF_norm : ∀ k : ℤ, ∫ θ, ‖F k θ‖ ∂μ = (2 * Real.pi) * p k := by
    intro k
    have hnorm_const : ∀ θ : ℝ, ‖F k θ‖ = p k := by
      intro θ
      dsimp only [F]
      have hexp :
          ‖Complex.exp (Complex.I * ((k : ℂ) - (l : ℂ)) * (θ : ℂ))‖ = 1 := by
        have h :
            Complex.I * ((k : ℂ) - (l : ℂ)) * (θ : ℂ) =
              Complex.I * ((((k : ℝ) - (l : ℝ)) * θ : ℝ) : ℂ) := by
          push_cast
          ring
        rw [h, Complex.norm_exp_I_mul_ofReal]
      rw [norm_mul, hexp, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (prob_int_nonneg P hα_prob k)]
    simp_rw [hnorm_const]
    rw [integral_const, smul_eq_mul]
    congr 1
    rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal two_pi_pos.le]
  have hF_sum : Summable fun k : ℤ ↦ ∫ θ, ‖F k θ‖ ∂μ := by
    have hsum := (summable_prob_int_eq P hα_meas hα_prob).mul_left (2 * Real.pi)
    exact hsum.congr fun k ↦ (hF_norm k).symm
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm :
      ∀ k : ℤ, (∫ θ, F k θ ∂μ) = if k = l then (p l : ℂ) * (2 * Real.pi : ℂ) else 0 := by
    intro k
    rw [← intervalIntegral.integral_of_le two_pi_pos.le]
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul, integral_cexp_int_sub_mul_I k l]
    split_ifs with hkl
    · subst hkl
      rfl
    · ring
  simp_rw [hterm]
  rw [tsum_eq_single l (fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  field_simp [hpi]

private lemma coherentOamPower_discreteChaos_formula {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E₀ : ℂ)
    {α : Ω → ℤ} {δ : Ω → ℝ → ℝ → ℝ} {p : ℤ → ℝ} {v : NNReal} (l : ℤ) (r : ℝ)
    (hα_meas : Measurable α) (hα_prob : ∀ k : ℤ, P.real {ω | α ω = k} = p k)
    (hδ_meas : ∀ θ : ℝ, Measurable (fun ω ↦ δ ω r θ))
    (hδ_law : ∀ θ : ℝ, P.map (fun ω ↦ δ ω r θ) = gaussianReal 0 v)
    (hindep : ∀ θ : ℝ, IndepFun α (fun ω ↦ δ ω r θ) P) :
    coherentOamPower P E₀ (discreteChaoticPhase α δ) l r =
      ‖E₀‖ ^ 2 * Real.exp (-(v : ℝ)) * (p l) ^ 2 := by
  rw [coherentOamPower_def,
    ensembleOamAmplitude_discreteChaos P E₀ l r hα_meas hα_prob hδ_meas hδ_law hindep,
    norm_mul, norm_mul, mul_pow, mul_pow, norm_cexp_neg_half_nnreal_sq, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

/-- **OAM Level Structure**: for a discrete chaotic phase surface, the coherent OAM power
spectrum separates into allowed levels ($p_\ell > 0$) with power
$\lVert E_0 \rVert^2 e^{-v} p_\ell^2$ and forbidden levels ($p_\ell = 0$) with vanishing power. -/
theorem oamLevelStructure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E₀ : ℂ)
    {α : Ω → ℤ} {δ : Ω → ℝ → ℝ → ℝ} {p : ℤ → ℝ} {v : NNReal} (l : ℤ) (r : ℝ)
    (hα_meas : Measurable α) (hα_prob : ∀ k : ℤ, P.real {ω | α ω = k} = p k)
    (hδ_meas : ∀ θ : ℝ, Measurable (fun ω ↦ δ ω r θ))
    (hδ_law : ∀ θ : ℝ, P.map (fun ω ↦ δ ω r θ) = gaussianReal 0 v)
    (hindep : ∀ θ : ℝ, IndepFun α (fun ω ↦ δ ω r θ) P) :
    coherentOamPower P E₀ (discreteChaoticPhase α δ) l r =
      if 0 < p l then ‖E₀‖ ^ 2 * Real.exp (-(v : ℝ)) * (p l) ^ 2 else 0 := by
  rw [coherentOamPower_discreteChaos_formula P E₀ l r hα_meas hα_prob hδ_meas hδ_law hindep]
  split_ifs with hl
  · rfl
  · have hle : p l ≤ 0 := not_lt.mp hl
    have heq : p l = 0 := le_antisymm hle (prob_int_nonneg P hα_prob l)
    simp [heq]

/-- Allowed-level evaluation $\langle P(\ell) \rangle = \lVert E_0 \rVert^2 e^{-v} p_\ell^2$ when
$p_\ell > 0$. -/
theorem oamLevelStructure_allowed {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E₀ : ℂ)
    {α : Ω → ℤ} {δ : Ω → ℝ → ℝ → ℝ} {p : ℤ → ℝ} {v : NNReal} (l : ℤ) (r : ℝ)
    (hα_meas : Measurable α) (hα_prob : ∀ k : ℤ, P.real {ω | α ω = k} = p k)
    (hδ_meas : ∀ θ : ℝ, Measurable (fun ω ↦ δ ω r θ))
    (hδ_law : ∀ θ : ℝ, P.map (fun ω ↦ δ ω r θ) = gaussianReal 0 v)
    (hindep : ∀ θ : ℝ, IndepFun α (fun ω ↦ δ ω r θ) P)
    (hl : 0 < p l) :
    coherentOamPower P E₀ (discreteChaoticPhase α δ) l r =
      ‖E₀‖ ^ 2 * Real.exp (-(v : ℝ)) * (p l) ^ 2 := by
  rw [oamLevelStructure P E₀ l r hα_meas hα_prob hδ_meas hδ_law hindep,
    ite_eq_left_iff.mpr fun h ↦ absurd hl h]

/-- Strict positivity of coherent OAM power on an allowed level ($p_\ell > 0$) whenever
$E_0 \ne 0$. -/
theorem oamLevelStructure_allowed_pos {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {E₀ : ℂ} (hE₀ : E₀ ≠ 0)
    {α : Ω → ℤ} {δ : Ω → ℝ → ℝ → ℝ} {p : ℤ → ℝ} {v : NNReal} (l : ℤ) (r : ℝ)
    (hα_meas : Measurable α) (hα_prob : ∀ k : ℤ, P.real {ω | α ω = k} = p k)
    (hδ_meas : ∀ θ : ℝ, Measurable (fun ω ↦ δ ω r θ))
    (hδ_law : ∀ θ : ℝ, P.map (fun ω ↦ δ ω r θ) = gaussianReal 0 v)
    (hindep : ∀ θ : ℝ, IndepFun α (fun ω ↦ δ ω r θ) P)
    (hl : 0 < p l) :
    0 < coherentOamPower P E₀ (discreteChaoticPhase α δ) l r := by
  rw [oamLevelStructure_allowed P E₀ l r hα_meas hα_prob hδ_meas hδ_law hindep hl]
  have hE₀_norm : 0 < ‖E₀‖ := norm_pos_iff.mpr hE₀
  positivity

/-- Forbidden-level vanishing: if $p_\ell = 0$, the coherent OAM power vanishes identically
regardless of the disorder variance $v$. -/
theorem oamLevelStructure_forbidden {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E₀ : ℂ)
    {α : Ω → ℤ} {δ : Ω → ℝ → ℝ → ℝ} {p : ℤ → ℝ} {v : NNReal} (l : ℤ) (r : ℝ)
    (hα_meas : Measurable α) (hα_prob : ∀ k : ℤ, P.real {ω | α ω = k} = p k)
    (hδ_meas : ∀ θ : ℝ, Measurable (fun ω ↦ δ ω r θ))
    (hδ_law : ∀ θ : ℝ, P.map (fun ω ↦ δ ω r θ) = gaussianReal 0 v)
    (hindep : ∀ θ : ℝ, IndepFun α (fun ω ↦ δ ω r θ) P)
    (hl : p l = 0) :
    coherentOamPower P E₀ (discreteChaoticPhase α δ) l r = 0 := by
  rw [oamLevelStructure P E₀ l r hα_meas hα_prob hδ_meas hδ_law hindep,
    ite_eq_right_iff.mpr fun h ↦ absurd (hl ▸ h) (lt_irrefl 0)]

/-- Universal relative spectral shape: the decoherence factor $e^{-v}$ cancels in cross-ratios of
coherent OAM power across modes $\ell_1, \ell_2 \in \mathbb{Z}$. -/
theorem oamLevelStructure_ratio {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E₀ : ℂ)
    {α : Ω → ℤ} {δ : Ω → ℝ → ℝ → ℝ} {p : ℤ → ℝ} {v : NNReal} (l₁ l₂ : ℤ) (r : ℝ)
    (hα_meas : Measurable α) (hα_prob : ∀ k : ℤ, P.real {ω | α ω = k} = p k)
    (hδ_meas : ∀ θ : ℝ, Measurable (fun ω ↦ δ ω r θ))
    (hδ_law : ∀ θ : ℝ, P.map (fun ω ↦ δ ω r θ) = gaussianReal 0 v)
    (hindep : ∀ θ : ℝ, IndepFun α (fun ω ↦ δ ω r θ) P) :
    coherentOamPower P E₀ (discreteChaoticPhase α δ) l₁ r * (p l₂) ^ 2 =
      coherentOamPower P E₀ (discreteChaoticPhase α δ) l₂ r * (p l₁) ^ 2 := by
  rw [coherentOamPower_discreteChaos_formula P E₀ l₁ r hα_meas hα_prob hδ_meas hδ_law hindep,
    coherentOamPower_discreteChaos_formula P E₀ l₂ r hα_meas hα_prob hδ_meas hδ_law hindep]
  ring

/-- Total coherent OAM power summed over all integer modes $\ell \in \mathbb{Z}$. -/
theorem tsum_coherentOamPower_discreteChaos {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E₀ : ℂ)
    {α : Ω → ℤ} {δ : Ω → ℝ → ℝ → ℝ} {p : ℤ → ℝ} {v : NNReal} (r : ℝ)
    (hα_meas : Measurable α) (hα_prob : ∀ k : ℤ, P.real {ω | α ω = k} = p k)
    (hδ_meas : ∀ θ : ℝ, Measurable (fun ω ↦ δ ω r θ))
    (hδ_law : ∀ θ : ℝ, P.map (fun ω ↦ δ ω r θ) = gaussianReal 0 v)
    (hindep : ∀ θ : ℝ, IndepFun α (fun ω ↦ δ ω r θ) P) :
    ∑' l : ℤ, coherentOamPower P E₀ (discreteChaoticPhase α δ) l r =
      ‖E₀‖ ^ 2 * Real.exp (-(v : ℝ)) * ∑' l : ℤ, (p l) ^ 2 := by
  simp_rw [coherentOamPower_discreteChaos_formula P E₀ _ r hα_meas hα_prob hδ_meas hδ_law hindep]
  rw [tsum_mul_left]

/-- Coherent OAM power never exceeds incoherent OAM power:
$\lVert \langle a_\ell(r) \rangle \rVert^2 \le \langle \lVert a_\ell(r) \rangle^2 \rangle$. -/
theorem coherentOamPower_le_incoherentOamPower {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E₀ : ℂ) (φ : Ω → ℝ → ℝ → ℝ) (l : ℤ) (r : ℝ)
    (hφ : Measurable (fun p : Ω × ℝ ↦ φ p.1 r p.2)) :
    coherentOamPower P E₀ φ l r ≤ incoherentOamPower P E₀ φ l r := by
  rw [coherentOamPower_def, ensembleOamAmplitude_eq_integral_oamAmplitude P E₀ φ l r hφ,
    incoherentOamPower_def]
  let f : Ω → ℂ := fun ω ↦ oamAmplitude E₀ (φ ω) l r
  let g : Ω → ℝ := fun ω ↦ ‖f ω‖
  have hf_meas : AEStronglyMeasurable f P := by
    let h : Ω × ℝ → ℂ := fun p ↦
      Complex.exp (Complex.I * (φ p.1 r p.2 : ℂ)) * Complex.exp (-Complex.I * (l : ℂ) * (p.2 : ℂ))
    have hh_meas : StronglyMeasurable h := by
      have hm : Measurable h := by
        dsimp only [h]
        fun_prop
      exact hm.stronglyMeasurable
    have hint_meas : StronglyMeasurable fun ω ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, h (ω, θ) := by
      simp_rw [intervalIntegral.integral_of_le two_pi_pos.le]
      exact hh_meas.integral_prod_right'
    have hf_eq : f = fun ω ↦ (E₀ / (2 * Real.pi : ℂ)) * ∫ θ in (0 : ℝ)..2 * Real.pi, h (ω, θ) :=
      rfl
    rw [hf_eq]
    exact (hint_meas.const_mul (E₀ / (2 * Real.pi : ℂ))).aestronglyMeasurable
  have hg_bound : ∀ ω : Ω, g ω ≤ ‖E₀‖ := fun ω ↦ norm_oamAmplitude_le (φ ω) l r
  have hg_int : Integrable g P :=
    Integrable.of_bound hf_meas.norm ‖E₀‖ (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hg_bound ω)
  have hg2_int : Integrable (fun ω ↦ g ω ^ 2) P :=
    Integrable.of_bound (hf_meas.norm.pow 2) (‖E₀‖ ^ 2) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hg_bound ω) 2)
  let m : ℝ := ∫ ω, g ω ∂P
  have hnorm_le_m : ‖∫ ω, f ω ∂P‖ ≤ m := norm_integral_le_integral_norm f
  have hsq_le_m2 : ‖∫ ω, f ω ∂P‖ ^ 2 ≤ m ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le_m 2
  have hvar_nonneg : 0 ≤ ∫ ω, (g ω - m) ^ 2 ∂P :=
    integral_nonneg fun ω ↦ sq_nonneg _
  have hvar_expand :
      (∫ ω, (g ω - m) ^ 2 ∂P) = (∫ ω, g ω ^ 2 ∂P) - m ^ 2 := by
    have hpt : (fun ω ↦ (g ω - m) ^ 2) = fun ω ↦ g ω ^ 2 - 2 * m * g ω + m ^ 2 := by
      ext ω
      ring
    have hsub_int : Integrable (fun ω ↦ g ω ^ 2 - 2 * m * g ω) P :=
      hg2_int.sub (hg_int.const_mul (2 * m))
    rw [hpt, integral_add hsub_int (integrable_const (m ^ 2)),
      integral_sub hg2_int (hg_int.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    change (∫ ω, g ω ^ 2 ∂P) - 2 * m * m + m ^ 2 = (∫ ω, g ω ^ 2 ∂P) - m ^ 2
    ring
  linarith

/-- Coherence ratio $\lVert \langle a_\ell(r) \rangle \rVert^2 / \langle \lVert a_\ell(r) \rangle^2
\rangle$ comparing coherent ensemble OAM power against total average incoherent OAM power. -/
@[expose] noncomputable def coherenceRatio {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (E₀ : ℂ) (φ : Ω → ℝ → ℝ → ℝ) (l : ℤ) (r : ℝ) : ℝ :=
  coherentOamPower P E₀ φ l r / incoherentOamPower P E₀ φ l r

/-- Defining equation for `coherenceRatio`. -/
lemma coherenceRatio_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (E₀ : ℂ) (φ : Ω → ℝ → ℝ → ℝ) (l : ℤ) (r : ℝ) :
    coherenceRatio P E₀ φ l r =
      coherentOamPower P E₀ φ l r / incoherentOamPower P E₀ φ l r :=
  rfl

/-- Non-negativity of the coherence ratio. -/
theorem coherenceRatio_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (E₀ : ℂ) (φ : Ω → ℝ → ℝ → ℝ) (l : ℤ) (r : ℝ) :
    0 ≤ coherenceRatio P E₀ φ l r := by
  rw [coherenceRatio_def]
  refine div_nonneg (sq_nonneg _) ?_
  rw [incoherentOamPower_def]
  exact integral_nonneg fun ω ↦ sq_nonneg _

/-- Upper bound $\text{coherenceRatio} \le 1$ on any probability space with jointly measurable
phase surface $\phi$. -/
theorem coherenceRatio_le_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E₀ : ℂ) (φ : Ω → ℝ → ℝ → ℝ) (l : ℤ) (r : ℝ)
    (hφ : Measurable (fun p : Ω × ℝ ↦ φ p.1 r p.2)) :
    coherenceRatio P E₀ φ l r ≤ 1 := by
  rw [coherenceRatio_def]
  refine div_le_one_of_le₀ (coherentOamPower_le_incoherentOamPower P E₀ φ l r hφ) ?_
  rw [incoherentOamPower_def]
  exact integral_nonneg fun ω ↦ sq_nonneg _

/-- Vanishing of the coherence ratio on forbidden OAM levels ($p_\ell = 0$) in the discrete chaos
model. -/
theorem coherenceRatio_discreteChaos_forbidden_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E₀ : ℂ)
    {α : Ω → ℤ} {δ : Ω → ℝ → ℝ → ℝ} {p : ℤ → ℝ} {v : NNReal} (l : ℤ) (r : ℝ)
    (hα_meas : Measurable α) (hα_prob : ∀ k : ℤ, P.real {ω | α ω = k} = p k)
    (hδ_meas : ∀ θ : ℝ, Measurable (fun ω ↦ δ ω r θ))
    (hδ_law : ∀ θ : ℝ, P.map (fun ω ↦ δ ω r θ) = gaussianReal 0 v)
    (hindep : ∀ θ : ℝ, IndepFun α (fun ω ↦ δ ω r θ) P)
    (hl : p l = 0) :
    coherenceRatio P E₀ (discreteChaoticPhase α δ) l r = 0 := by
  rw [coherenceRatio_def,
    oamLevelStructure_forbidden P E₀ l r hα_meas hα_prob hδ_meas hδ_law hindep hl, zero_div]

/-- Strict positivity of incoherent OAM power on an allowed level ($p_\ell > 0$) whenever
$E_0 \ne 0$ and the phase surface is jointly measurable, guarding division by zero in
`coherenceRatio`. -/
theorem incoherentOamPower_discreteChaos_allowed_pos {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {E₀ : ℂ} (hE₀ : E₀ ≠ 0)
    {α : Ω → ℤ} {δ : Ω → ℝ → ℝ → ℝ} {p : ℤ → ℝ} {v : NNReal} (l : ℤ) (r : ℝ)
    (hα_meas : Measurable α) (hα_prob : ∀ k : ℤ, P.real {ω | α ω = k} = p k)
    (hδ_meas : ∀ θ : ℝ, Measurable (fun ω ↦ δ ω r θ))
    (hδ_law : ∀ θ : ℝ, P.map (fun ω ↦ δ ω r θ) = gaussianReal 0 v)
    (hindep : ∀ θ : ℝ, IndepFun α (fun ω ↦ δ ω r θ) P)
    (hl : 0 < p l)
    (hφ : Measurable (fun q : Ω × ℝ ↦ discreteChaoticPhase α δ q.1 r q.2)) :
    0 < incoherentOamPower P E₀ (discreteChaoticPhase α δ) l r :=
  lt_of_lt_of_le
    (oamLevelStructure_allowed_pos P hE₀ l r hα_meas hα_prob hδ_meas hδ_law hindep hl)
    (coherentOamPower_le_incoherentOamPower P E₀ (discreteChaoticPhase α δ) l r hφ)

/-- Strict positivity of the coherence ratio on allowed OAM levels ($p_\ell > 0$) whenever
$E_0 \ne 0$ and the phase surface is jointly measurable. -/
theorem coherenceRatio_discreteChaos_allowed_pos {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {E₀ : ℂ} (hE₀ : E₀ ≠ 0)
    {α : Ω → ℤ} {δ : Ω → ℝ → ℝ → ℝ} {p : ℤ → ℝ} {v : NNReal} (l : ℤ) (r : ℝ)
    (hα_meas : Measurable α) (hα_prob : ∀ k : ℤ, P.real {ω | α ω = k} = p k)
    (hδ_meas : ∀ θ : ℝ, Measurable (fun ω ↦ δ ω r θ))
    (hδ_law : ∀ θ : ℝ, P.map (fun ω ↦ δ ω r θ) = gaussianReal 0 v)
    (hindep : ∀ θ : ℝ, IndepFun α (fun ω ↦ δ ω r θ) P)
    (hl : 0 < p l)
    (hφ : Measurable (fun q : Ω × ℝ ↦ discreteChaoticPhase α δ q.1 r q.2)) :
    0 < coherenceRatio P E₀ (discreteChaoticPhase α δ) l r := by
  rw [coherenceRatio_def]
  exact div_pos
    (oamLevelStructure_allowed_pos P hE₀ l r hα_meas hα_prob hδ_meas hδ_law hindep hl)
    (incoherentOamPower_discreteChaos_allowed_pos P hE₀ l r hα_meas hα_prob hδ_meas hδ_law
      hindep hl hφ)

end Papers.arxiv_2507_10229
