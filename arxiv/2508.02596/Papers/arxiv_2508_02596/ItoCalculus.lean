module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Biffis, Cristina Di Girolami,
   Salvatore Federico, Fausto Gozzi, "High risk aversion Merton's problem without transversality
   conditions", arXiv:2508.02596, https://arxiv.org/abs/2508.02596. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import PaperLib.Probability.StochasticCalculus.StochasticExpSDE

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Probability.BrownianMotion.ExponentialMartingale

/-!
# One-Dimensional Brownian Itô Process Calculus Helpers

Algebraic closure rules (scalar multiplication, subtraction, squaring, product rule via
polarization, deterministic $C^1$ processes, exponential time-discounting, and constant-parameter
exponential martingales) for `ProbabilityTheory.IsItoProcess`, supporting the wealth dynamics,
martingale deflator product, and HJB verification arguments in `arXiv:2508.02596`.

## Main declarations

* `Papers.«arxiv-2508.02596».itoProcess_congr_ae`
* `Papers.«arxiv-2508.02596».itoProcess_smul`
* `Papers.«arxiv-2508.02596».itoProcess_sub`
* `Papers.«arxiv-2508.02596».itoProcess_sq`
* `Papers.«arxiv-2508.02596».itoProcess_mul`
* `Papers.«arxiv-2508.02596».itoProcess_deterministic`
* `Papers.«arxiv-2508.02596».itoProcess_exp_mul`
* `Papers.«arxiv-2508.02596».itoProcess_stochasticExp_const`
* `Papers.«arxiv-2508.02596».itoProcess_exponentialMartingale`

## Source correspondence

* `2025-07-31_FINAL2.tex` (`arXiv:2508.02596`):
  Itô product and time-discounting calculations in Section 3 (`\label{lem:budget-Y}`,
  `\label{SolvesHJB}`, and Subsection `\ref{sub:ver}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2508_02596

section PrivateHelpers

private lemma deriv_sq_and_second :
    deriv (fun x : ℝ ↦ x ^ 2) = (fun x : ℝ ↦ 2 * x) ∧
    deriv (deriv (fun x : ℝ ↦ x ^ 2)) = fun _ : ℝ ↦ (2 : ℝ) := by
  have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := by
    ext x; simp [pow_one, mul_comm]
  refine ⟨hd1, ?_⟩
  rw [hd1]; ext x; simp

private lemma locallyBrownianIntegrable_mul_of_ae_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {g σ : ℝ≥0 → Ω → ℝ}
    (hg_pred : IsStronglyPredictable ℱ g)
    (hg_bdd : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ∈ Ioc 0 T, |g s ω| ≤ C)
    (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P (fun t ω ↦ g t ω * σ t ω) := by
  refine ⟨hg_pred.mul hσ.isStronglyPredictable, ?_⟩
  filter_upwards [hg_bdd, hσ.ae_memLp] with ω hgb hm T
  obtain ⟨C, hC⟩ := hgb T
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have hm' : MemLp (fun s ↦ σ s ω) 2 (nnvolume.restrict (Ioc 0 T)) := by
    simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hm T
  refine (hm'.const_mul (max C 0)).mono
    ((((hg_pred.mul hσ.isStronglyPredictable).mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right C 0)]
      exact mul_le_mul_of_nonneg_right ((hC s hs).trans (le_max_left _ _)) (abs_nonneg _))

private lemma ae_integrableOn_mul_of_ae_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {g μ : ℝ≥0 → Ω → ℝ}
    (hg_pred : IsStronglyPredictable ℱ g) (hμ_pred : IsStronglyPredictable ℱ μ)
    (hg_bdd : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ∈ Ioc 0 T, |g s ω| ≤ C)
    (hμ_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ μ s ω) (Ioc 0 T) nnvolume) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ g s ω * μ s ω) (Ioc 0 T) nnvolume := by
  filter_upwards [hg_bdd, hμ_int] with ω hgb hμi T
  obtain ⟨C, hC⟩ := hgb T
  refine ((hμi T).norm.const_mul (max C 0)).mono'
    ((((hg_pred.mul hμ_pred).mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hC s hs).trans (le_max_left _ _)) (abs_nonneg _))

private lemma ae_locally_bounded_of_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ∈ Ioc 0 T, |X s ω| ≤ C := by
  filter_upwards [hX] with ω hcX T
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    (continuous_abs.comp hcX).continuousOn
  refine ⟨C, fun s hs ↦ ?_⟩
  simpa [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)] using hC s ⟨zero_le, hs.2⟩

private lemma indist_of_forall_ae_eq_of_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ} (hX : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω)) (heq : ∀ t : ℝ≥0, X t =ᵐ[P] Y t) :
    X ≡ᵐ[P] Y := by
  filter_upwards [hX, hY, ae_all_iff.mpr fun q : ℚ ↦ heq (Real.toNNReal (q : ℝ))]
    with ω hcX hcY hq
  intro t
  have hdense : DenseRange (fun q : ℚ ↦ Real.toNNReal (q : ℝ)) := by
    intro u
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (u : ℝ) hε)
    have hq_nn : |((Real.toNNReal (q : ℝ) : ℝ≥0) : ℝ) - (u : ℝ)| < ε := by
      rcases le_or_gt (0 : ℝ) q with h0 | h0
      · rw [Real.coe_toNNReal _ h0, abs_sub_comm, abs_of_pos (sub_pos.mpr hq2)]
        linarith
      · simp only [Real.toNNReal_of_nonpos h0.le, NNReal.coe_zero, zero_sub, abs_neg,
          abs_of_nonneg u.coe_nonneg]
        linarith
    exact ⟨Real.toNNReal (q : ℝ), ⟨q, rfl⟩, by rw [NNReal.dist_eq, abs_sub_comm]; exact hq_nn⟩
  exact congr_fun (hdense.equalizer hcX hcY (funext fun q ↦ hq q)) t

end PrivateHelpers

section ItoCalculus

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X μ σ : ℝ≥0 → Ω → ℝ}

/-- Replace the process, drift, and diffusion of an `IsItoProcess` by `P`-almost-surely
indistinguishable versions preserving predictability and local integrability. -/
theorem itoProcess_congr_ae (hX : IsItoProcess ℱ W P X μ σ)
    {X' μ' σ' : ℝ≥0 → Ω → ℝ}
    (hX'_pred : IsStronglyPredictable ℱ X')
    (hX'_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X' t ω))
    (hμ'_pred : IsStronglyPredictable ℱ μ')
    (hμ'_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ μ' s ω) (Ioc 0 T) nnvolume)
    (hσ'_loc : LocallyBrownianIntegrable ℱ P σ')
    (hXX' : X ≡ᵐ[P] X')
    (hμμ' : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, μ t ω = μ' t ω)
    (hσσ' : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, σ t ω = σ' t ω) :
    IsItoProcess ℱ W P X' μ' σ' := by
  have hW := hX.isFilteredPreBrownian
  refine ⟨hW, hX.ae_continuous_W, hX'_pred, hX'_cont, hμ'_pred, hμ'_int, hσ'_loc, ?_⟩
  have hdiff_zero := hW.localItoIntegral_eq_zero_on_event_ae hX.ae_continuous_W
    (hX.locallyBrownianIntegrable_diff.sub hσ'_loc)
  have hdiff_sub := hW.localItoIntegral_sub_indist hX.ae_continuous_W
    hX.locallyBrownianIntegrable_diff hσ'_loc
  refine indist_of_forall_ae_eq_of_continuous hX'_cont
    (by
      filter_upwards [hμ'_int, hW.ae_continuous_localItoIntegral hX.ae_continuous_W hσ'_loc]
        with ω hi hcI
      exact (continuous_const.add
        (continuous_integral_Ioc_of_forall_integrable hi)).add hcI) fun t ↦ ?_
  filter_upwards [hX.eq_indist, hXX', hμμ', hσσ', hdiff_zero t, hdiff_sub]
    with ω hXeq hX'ω hμω hσω hz hsub
  have hInt : (∫ s in Ioc 0 t, μ s ω ∂nnvolume) = ∫ s in Ioc 0 t, μ' s ω ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hμω s
  have hIto : hW.localItoIntegral σ t ω = hW.localItoIntegral σ' t ω := by
    have h0 := hz fun s _ ↦ by simp [Pi.sub_apply, hσω s]
    have hsubt := hsub t; simp only [Pi.sub_apply] at hsubt; linarith
  rw [← hX'ω t, hXeq t, hX'ω 0, hInt, hIto]

/-- Scalar multiplication of a continuous Brownian Itô process by a real constant `c`. -/
theorem itoProcess_smul (hX : IsItoProcess ℱ W P X μ σ) (c : ℝ) :
    IsItoProcess ℱ W P (fun t ω ↦ c * X t ω) (fun t ω ↦ c * μ t ω) (fun t ω ↦ c * σ t ω) := by
  have hW := hX.isFilteredPreBrownian
  refine ⟨hW, hX.ae_continuous_W, hX.isStronglyPredictable_X.const_mul c,
    hX.ae_continuous_X.mono fun _ hc ↦ continuous_const.mul hc,
    hX.stronglyPredictable_drift.const_mul c,
    hX.ae_integrableOn_drift.mono fun _ hi T ↦ (hi T).const_mul c,
    hX.locallyBrownianIntegrable_diff.const_mul c, ?_⟩
  filter_upwards [hX.eq_indist,
    hW.localItoIntegral_const_mul_indist hX.ae_continuous_W c
      hX.locallyBrownianIntegrable_diff] with ω hω hmul t
  rw [hω t, integral_const_mul, hmul t]; ring

/-- Difference of two continuous Brownian Itô processes driven by `(ℱ, W, P)`. -/
theorem itoProcess_sub {X₁ μ₁ σ₁ X₂ μ₂ σ₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsItoProcess ℱ W P X₁ μ₁ σ₁) (h₂ : IsItoProcess ℱ W P X₂ μ₂ σ₂) :
    IsItoProcess ℱ W P (X₁ - X₂) (μ₁ - μ₂) (σ₁ - σ₂) := by
  have hsum := h₁.add (itoProcess_smul h₂ (-1))
  refine itoProcess_congr_ae hsum (h₁.isStronglyPredictable_X.sub h₂.isStronglyPredictable_X)
    (by filter_upwards [h₁.ae_continuous_X, h₂.ae_continuous_X] with _ c1 c2; exact c1.sub c2)
    (h₁.stronglyPredictable_drift.sub h₂.stronglyPredictable_drift)
    (by filter_upwards [h₁.ae_integrableOn_drift, h₂.ae_integrableOn_drift] with _ i1 i2 T
        exact (i1 T).sub (i2 T))
    (h₁.locallyBrownianIntegrable_diff.sub h₂.locallyBrownianIntegrable_diff)
    (.of_forall fun _ _ ↦ by simp [sub_eq_add_neg])
    (.of_forall fun _ _ ↦ by simp [sub_eq_add_neg])
    (.of_forall fun _ _ ↦ by simp [sub_eq_add_neg])

/-- Square of a continuous Brownian Itô process:
`d(X_t^2) = (2 X_t μ_t + σ_t^2) dt + 2 X_t σ_t dW_t`. -/
theorem itoProcess_sq (hX : IsItoProcess ℱ W P X μ σ) :
    IsItoProcess ℱ W P (fun t ω ↦ (X t ω) ^ 2)
      (fun t ω ↦ 2 * X t ω * μ t ω + (σ t ω) ^ 2)
      (fun t ω ↦ 2 * X t ω * σ t ω) := by
  have hF : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2) := by
    simpa only [id_eq] using (contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 2
  have hcomp := hX.comp_contDiff hF
  obtain ⟨hd1, hd2⟩ := deriv_sq_and_second
  have hbdd := ae_locally_bounded_of_continuous hX.ae_continuous_X
  refine itoProcess_congr_ae hcomp hcomp.isStronglyPredictable_X hcomp.ae_continuous_X
    (((hX.isStronglyPredictable_X.const_mul 2).mul hX.stronglyPredictable_drift).add
      (hX.locallyBrownianIntegrable_diff.isStronglyPredictable.pow 2))
    (by
      have h1 := ae_integrableOn_mul_of_ae_bdd (hX.isStronglyPredictable_X.const_mul 2)
        hX.stronglyPredictable_drift
        (hbdd.mono fun _ h T ↦ let ⟨C, hC⟩ := h T; ⟨2 * max C 0, fun s hs ↦ by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          exact mul_le_mul_of_nonneg_left ((hC s hs).trans (le_max_left _ _)) (by norm_num)⟩)
        hX.ae_integrableOn_drift
      filter_upwards [h1, hX.locallyBrownianIntegrable_diff.ae_integrableOn_sq] with _ i1 i2 T
      exact (i1 T).add (i2 T))
    (locallyBrownianIntegrable_mul_of_ae_bdd (hX.isStronglyPredictable_X.const_mul 2)
      (hbdd.mono fun _ h T ↦ let ⟨C, hC⟩ := h T; ⟨2 * max C 0, fun s hs ↦ by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_left ((hC s hs).trans (le_max_left _ _)) (by norm_num)⟩)
      hX.locallyBrownianIntegrable_diff)
    (.of_forall fun _ _ ↦ rfl)
    (.of_forall fun _ _ ↦ by rw [hd2, hd1]; ring)
    (.of_forall fun _ _ ↦ by rw [hd1])

/-- Product rule for two continuous Brownian Itô processes via polarization:
`d(X₁ X₂) = (X₁ μ₂ + X₂ μ₁ + σ₁ σ₂) dt + (X₁ σ₂ + X₂ σ₁) dW`. -/
theorem itoProcess_mul {X₁ μ₁ σ₁ X₂ μ₂ σ₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsItoProcess ℱ W P X₁ μ₁ σ₁) (h₂ : IsItoProcess ℱ W P X₂ μ₂ σ₂) :
    IsItoProcess ℱ W P (fun t ω ↦ X₁ t ω * X₂ t ω)
      (fun t ω ↦ X₁ t ω * μ₂ t ω + X₂ t ω * μ₁ t ω + σ₁ t ω * σ₂ t ω)
      (fun t ω ↦ X₁ t ω * σ₂ t ω + X₂ t ω * σ₁ t ω) := by
  have hpol := itoProcess_smul
    (itoProcess_sub (itoProcess_sub (itoProcess_sq (h₁.add h₂)) (itoProcess_sq h₁))
      (itoProcess_sq h₂)) (1 / 2)
  have hbdd1 := ae_locally_bounded_of_continuous h₁.ae_continuous_X
  have hbdd2 := ae_locally_bounded_of_continuous h₂.ae_continuous_X
  have hμ_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      IntegrableOn (fun s ↦ X₁ s ω * μ₂ s ω + X₂ s ω * μ₁ s ω + σ₁ s ω * σ₂ s ω)
        (Ioc 0 T) nnvolume := by
    have ha := ae_integrableOn_mul_of_ae_bdd h₁.isStronglyPredictable_X
      h₂.stronglyPredictable_drift hbdd1 h₂.ae_integrableOn_drift
    have hb := ae_integrableOn_mul_of_ae_bdd h₂.isStronglyPredictable_X
      h₁.stronglyPredictable_drift hbdd2 h₁.ae_integrableOn_drift
    have hc := h₁.locallyBrownianIntegrable_diff.ae_integrableOn_mul
      h₂.locallyBrownianIntegrable_diff
    filter_upwards [ha, hb, hc] with _ ia ib ic T
    exact ((ia T).add (ib T)).add (ic T)
  have hσ_loc : LocallyBrownianIntegrable ℱ P
      (fun t ω ↦ X₁ t ω * σ₂ t ω + X₂ t ω * σ₁ t ω) :=
    (locallyBrownianIntegrable_mul_of_ae_bdd h₁.isStronglyPredictable_X hbdd1
      h₂.locallyBrownianIntegrable_diff).add
    (locallyBrownianIntegrable_mul_of_ae_bdd h₂.isStronglyPredictable_X hbdd2
      h₁.locallyBrownianIntegrable_diff)
  refine itoProcess_congr_ae hpol (h₁.isStronglyPredictable_X.mul h₂.isStronglyPredictable_X)
    (by filter_upwards [h₁.ae_continuous_X, h₂.ae_continuous_X] with _ c1 c2; exact c1.mul c2)
    (((h₁.isStronglyPredictable_X.mul h₂.stronglyPredictable_drift).add
      (h₂.isStronglyPredictable_X.mul h₁.stronglyPredictable_drift)).add
      (h₁.locallyBrownianIntegrable_diff.isStronglyPredictable.mul
        h₂.locallyBrownianIntegrable_diff.isStronglyPredictable))
    hμ_int hσ_loc
    (.of_forall fun _ _ ↦ by simp only [Pi.sub_apply, Pi.add_apply]; ring)
    (.of_forall fun _ _ ↦ by simp only [Pi.sub_apply, Pi.add_apply]; ring)
    (.of_forall fun _ _ ↦ by simp only [Pi.sub_apply, Pi.add_apply]; ring)

/-- Any continuously differentiable deterministic function `f : ℝ → ℝ` defines a continuous
Brownian Itô process `t ↦ f t` with drift `t ↦ f' t` and zero diffusion. -/
theorem itoProcess_deterministic (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {f f' : ℝ → ℝ} (hf : ∀ r : ℝ, HasDerivAt f (f' r) r) (hf' : Continuous f') :
    IsItoProcess ℱ W P (fun t _ ↦ f t) (fun t _ ↦ f' t) 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun r ↦ (hf r).continuousAt
  refine ⟨hW, hcW,
    StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      fun _ ↦ hf_cont.comp NNReal.continuous_coe,
    .of_forall fun _ ↦ hf_cont.comp NNReal.continuous_coe,
    StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      fun _ ↦ hf'.comp NNReal.continuous_coe,
    .of_forall fun _ T ↦ by
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
        (hf'.comp NNReal.continuous_coe).continuousOn
      have hfin : nnvolume (Ioc 0 T) ≠ ∞ := by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top
      exact (integrableOn_const hfin (C := max C 0)).mono'
        ((hf'.comp NNReal.continuous_coe).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
          (hC s ⟨zero_le, hs.2⟩).trans (le_max_left _ _)),
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hW.localItoIntegral_zero_indist hcW] with ω h0 t
  rw [h0 t]; simp only [Pi.zero_apply, add_zero]
  have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) (nnvolume.restrict (Ioc 0 t)) =
      volume.restrict (Ioc (0 : ℝ) (t : ℝ)) := by
    have hsub : Ioc (0 : ℝ) (t : ℝ) ⊆ range ((↑) : ℝ≥0 → ℝ) :=
      fun x hx ↦ ⟨⟨x, hx.1.le⟩, rfl⟩
    rw [nnvolume_def, ← NNReal.comap_volume_restrict_Ioc,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap,
      Measure.restrict_restrict NNReal.isClosedEmbedding_coe.isClosed_range.measurableSet,
      inter_eq_right.mpr hsub]
  have hint_eq : (∫ s in Ioc 0 t, f' (s : ℝ) ∂nnvolume) = ∫ s in Ioc (0 : ℝ) (t : ℝ), f' s := by
    rw [← integral_map NNReal.continuous_coe.aemeasurable hf'.aestronglyMeasurable, ← hmap]
  have hftc : (∫ s in (0 : ℝ)..(t : ℝ), f' s) = f t - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hf r)
      (hf'.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)] at hftc
  rw [hint_eq, hftc]; simp only [NNReal.coe_zero]; ring

/-- Exponential time-discounting rule: `t ↦ exp (c * t) * X_t` is a continuous Brownian Itô
process with drift `exp (c * t) * (c * X_t + μ_t)` and diffusion `exp (c * t) * σ_t`. -/
theorem itoProcess_exp_mul (hX : IsItoProcess ℱ W P X μ σ) (c : ℝ) :
    IsItoProcess ℱ W P (fun t ω ↦ Real.exp (c * (t : ℝ)) * X t ω)
      (fun t ω ↦ Real.exp (c * (t : ℝ)) * (c * X t ω + μ t ω))
      (fun t ω ↦ Real.exp (c * (t : ℝ)) * σ t ω) := by
  have hE_cont : Continuous (fun r : ℝ ↦ Real.exp (c * r)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hE := itoProcess_deterministic hX.isFilteredPreBrownian hX.ae_continuous_W
    (fun r ↦ by simpa [mul_comm] using ((hasDerivAt_id r).const_mul c).exp)
    (continuous_const.mul hE_cont)
  have hmul := itoProcess_mul hE hX
  have hdiff_eq : (fun (t : ℝ≥0) ω ↦ Real.exp (c * (t : ℝ)) * σ t ω +
      X t ω * (0 : ℝ≥0 → Ω → ℝ) t ω) = fun (t : ℝ≥0) ω ↦ Real.exp (c * (t : ℝ)) * σ t ω := by
    ext t ω; simp
  refine itoProcess_congr_ae hmul hmul.isStronglyPredictable_X hmul.ae_continuous_X
    (hE.isStronglyPredictable_X.mul
      ((hX.isStronglyPredictable_X.const_mul c).add hX.stronglyPredictable_drift))
    (by
      filter_upwards [hmul.ae_integrableOn_drift] with _ hi T
      exact (hi T).congr_fun (fun _ _ ↦ by dsimp; ring) measurableSet_Ioc)
    (hdiff_eq ▸ hmul.locallyBrownianIntegrable_diff)
    (.of_forall fun _ _ ↦ rfl)
    (.of_forall fun _ _ ↦ by dsimp; ring)
    (.of_forall fun _ _ ↦ by dsimp; ring)

/-- For a continuous filtered Brownian motion `(ℱ, W, P)` and any constant `θ : ℝ`, the
stochastic exponential `Z = hW.stochasticExp (fun _ _ ↦ θ)` is a continuous Brownian Itô process
satisfying `dZ_t = θ Z_t dW_t`. -/
theorem itoProcess_stochasticExp_const (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (θ : ℝ) :
    IsItoProcess ℱ W P (hW.stochasticExp (fun _ _ ↦ θ)) 0
      (fun t ω ↦ θ * hW.stochasticExp (fun _ _ ↦ θ) t ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let H : ℝ≥0 → Ω → ℝ := fun _ _ ↦ θ
  have hH : LocallyBrownianIntegrable ℱ P H :=
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
  let Z : ℝ≥0 → Ω → ℝ := hW.stochasticExp H
  have hZ_pred : IsStronglyPredictable ℱ Z :=
    hW.isStronglyPredictable_stochasticExp hH.isStronglyPredictable
  have hZ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω) :=
    hW.ae_continuous_stochasticExp hcW hH
  have hZH_loc : LocallyBrownianIntegrable ℱ P (fun t ω ↦ Z t ω * H t ω) :=
    hW.locallyBrownianIntegrable_stochasticExp_mul hcW hH
  have hθZ_loc : LocallyBrownianIntegrable ℱ P (fun t ω ↦ θ * Z t ω) := by
    have heq : (fun t ω ↦ θ * Z t ω) = fun t ω ↦ Z t ω * H t ω := by
      ext t ω; dsimp [H]; ring
    rwa [heq]
  refine ⟨hW, hcW, hZ_pred, hZ_cont, stronglyMeasurable_const,
    .of_forall fun _ _ ↦ integrableOn_zero, hθZ_loc, ?_⟩
  have h2 := hW.stochasticExp_eq_one_add_localItoIntegral_indist hcW hH
  have h3 := hW.localItoIntegral_congr_indist hcW hZH_loc hθZ_loc.isStronglyPredictable
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by dsimp [H]; ring)
  filter_upwards [h2, h3, hW.stochasticExp_zero_time_ae_eq hcW hH] with ω h2ω h3ω hZ0 t
  have h2t := h2ω t; have h3t := h3ω t
  change Z t ω = Z 0 ω + (∫ s in Ioc 0 t, (0 : ℝ≥0 → Ω → ℝ) s ω ∂nnvolume) +
    hW.localItoIntegral (fun s ω' ↦ θ * Z s ω') t ω
  dsimp only [Z]
  rw [h2t, hZ0, h3t]; simp only [Pi.zero_apply, integral_zero, add_zero, Pi.one_apply, Z]

/-- When `W` is strongly predictable, the explicit exponential martingale
`Z_t = exp (θ W_t - θ^2 t / 2)` is a continuous Brownian Itô process satisfying
`dZ_t = θ Z_t dW_t`. -/
theorem itoProcess_exponentialMartingale (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W) (θ : ℝ) :
    IsItoProcess ℱ W P (TauCeti.Probability.exponentialMartingale θ W) 0
      (fun t ω ↦ θ * TauCeti.Probability.exponentialMartingale θ W t ω) := by
  have hZ := itoProcess_stochasticExp_const hW hcW θ
  have hind := hW.stochasticExp_const_indist hcW θ
  have hfn : exponentialMartingale θ W =
      fun t ω ↦ Real.exp (θ * W t ω - θ ^ 2 * (t : ℝ) / 2) := by
    ext t ω; exact exponentialMartingale_def θ W t ω
  have hE_pred : IsStronglyPredictable ℱ (exponentialMartingale θ W) := by
    rw [hfn]
    exact Real.continuous_exp.comp_stronglyMeasurable <|
      (hWp.const_mul θ).sub
        (((NNReal.continuous_coe.measurable.const_mul (θ ^ 2)).div_const 2).comp
          ℱ.measurable_fst_predictable).stronglyMeasurable
  have hE_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ exponentialMartingale θ W t ω) := by
    rw [hfn]
    filter_upwards [hcW] with ω hc
    exact Real.continuous_exp.comp
      ((continuous_const.mul hc).sub ((continuous_const.mul NNReal.continuous_coe).div_const 2))
  have hθE_loc : LocallyBrownianIntegrable ℱ P
      (fun t ω ↦ θ * exponentialMartingale θ W t ω) :=
    locallyBrownianIntegrable_mul_of_ae_bdd
      (stronglyMeasurable_const : IsStronglyPredictable ℱ (fun (_ : ℝ≥0) (_ : Ω) ↦ θ))
      (.of_forall fun _ _ ↦ ⟨|θ|, fun _ _ ↦ le_rfl⟩)
      ⟨hE_pred, by
        filter_upwards [hE_cont] with ω hc T
        obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
          hc.continuousOn
        rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
        have hfin : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T)) :=
          ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
        exact MemLp.of_bound hc.aestronglyMeasurable (max C 0)
          ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
            (hC s ⟨zero_le, hs.2⟩).trans (le_max_left _ _))⟩
  refine itoProcess_congr_ae hZ hE_pred hE_cont stronglyMeasurable_const
    (.of_forall fun _ _ ↦ integrableOn_zero) hθE_loc hind (.of_forall fun _ _ ↦ rfl) ?_
  filter_upwards [hind] with ω hω t
  exact congrArg (θ * ·) (hω t)

end ItoCalculus

end Papers.arxiv_2508_02596
