module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Atamas, Sergey Dashkovskiy, Vitalii
   Slynko, "Integral gains for non-autonomous Wazewski systems", arXiv:2503.09471,
   https://arxiv.org/abs/2503.09471. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_09471/README.md.
-/

public import Papers.arxiv_2503_09471.StabilityCriteria

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Example 1: Karafyllis–Tsinias System (Section IV, `arXiv:2503.09471v1`)

Formalizes Section IV (`main.tex` lines 558–606) of Atamas, Dashkovskiy, and Slynko
(`arXiv:2503.09471v1`): operators `\eqref{Ex-of-Karafylis}` and
`\eqref{comparison-systems-for-Karafyllis-ex}`, decoupled evolution bounds, Wazewski comparison,
exact weight integrals `\eqref{weights_q_i}`, discrepancy disproofs for lines 589–594, repaired
admissible weights restoring unconditional global asymptotic stability, and non-uniformity.

## Main declarations

* `karafyllisA11`, `karafyllisA22`, `karafyllisA12`, `karafyllisA21`, `karafyllisBlockOp`,
  `karafyllisComparisonBlockOp`.
* `evolutionOp_const_smul_id`, `isWazewskiSystem_karafyllisComparison`,
  `isDecoupledEvolutionBound_const_smul_id`, `isDecoupledEvolutionBound_karafyllisA11`,
  `isDecoupledEvolutionBound_karafyllisA22`.
* `karafyllis_comparison_abs_le`, `norm_trajFrom_karafyllis_le_comparison`,
  `karafyllis_phiWeight_eq`.
* `karafyllis_paper_weights_not_admissible`, `karafyllis_paper_matrix_discrepancy`.
* `karafyllis_repaired_admissible`, `karafyllis_comparison_asymptoticallyStable`,
  `karafyllis_asymptoticallyStable`, `karafyllis_not_uniformlyStable`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2503_09471

/-! ### 1. Karafyllis–Tsinias Operators (`\eqref{Ex-of-Karafylis}`,
`\eqref{comparison-systems-for-Karafyllis-ex}`) -/
section KarafyllisOperators
/-- Diagonal linear operator `A₁₁(t) x₁ = -x₁` of `\eqref{Ex-of-Karafylis}`. -/
@[expose] def karafyllisA11 (_ : ℝ) : ℝ →L[ℝ] ℝ := (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ
theorem karafyllisA11_def (t : ℝ) : karafyllisA11 t = (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ := rfl
@[simp] theorem karafyllisA11_apply (t x : ℝ) : karafyllisA11 t x = -x := by simp [karafyllisA11]

/-- Diagonal linear operator `A₂₂(t) x₂ = -K x₂` of `\eqref{Ex-of-Karafylis}`. -/
@[expose] def karafyllisA22 (K : ℝ) (_ : ℝ) : ℝ →L[ℝ] ℝ := (-K) • ContinuousLinearMap.id ℝ ℝ
theorem karafyllisA22_def (K t : ℝ) : karafyllisA22 K t = (-K) • ContinuousLinearMap.id ℝ ℝ := rfl
@[simp] theorem karafyllisA22_apply (K t x : ℝ) : karafyllisA22 K t x = -(K * x) := by
  simp [karafyllisA22]

/-- Off-diagonal coupling operator `A₁₂(t) x₂ = a₁ e^{-t} x₂` of `\eqref{Ex-of-Karafylis}`. -/
@[expose] noncomputable def karafyllisA12 (a₁ t : ℝ) : ℝ →L[ℝ] ℝ :=
  (a₁ * Real.exp (-t)) • ContinuousLinearMap.id ℝ ℝ
theorem karafyllisA12_def (a₁ t : ℝ) :
    karafyllisA12 a₁ t = (a₁ * Real.exp (-t)) • ContinuousLinearMap.id ℝ ℝ := rfl
@[simp] theorem karafyllisA12_apply (a₁ t x : ℝ) :
    karafyllisA12 a₁ t x = a₁ * Real.exp (-t) * x := by simp [karafyllisA12, mul_assoc]

/-- Off-diagonal coupling operator `A₂₁(t) x₁ = a₂ (1 + t) x₁` of `\eqref{Ex-of-Karafylis}`. -/
@[expose] def karafyllisA21 (a₂ t : ℝ) : ℝ →L[ℝ] ℝ :=
  (a₂ * (1 + t)) • ContinuousLinearMap.id ℝ ℝ
theorem karafyllisA21_def (a₂ t : ℝ) :
    karafyllisA21 a₂ t = (a₂ * (1 + t)) • ContinuousLinearMap.id ℝ ℝ := rfl
@[simp] theorem karafyllisA21_apply (a₂ t x : ℝ) :
    karafyllisA21 a₂ t x = a₂ * (1 + t) * x := by simp [karafyllisA21, mul_assoc]

/-- Block linear operator of `\eqref{Ex-of-Karafylis}` on `WithLp 2 (ℝ × ℝ)`. -/
@[expose] noncomputable def karafyllisBlockOp (a₁ a₂ K t : ℝ) :
    WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) :=
  blockOp (karafyllisA11 t) (karafyllisA12 a₁ t) (karafyllisA21 a₂ t) (karafyllisA22 K t)
theorem karafyllisBlockOp_def (a₁ a₂ K t : ℝ) : karafyllisBlockOp a₁ a₂ K t =
    blockOp (karafyllisA11 t) (karafyllisA12 a₁ t) (karafyllisA21 a₂ t) (karafyllisA22 K t) := rfl
@[simp] theorem karafyllisBlockOp_apply (a₁ a₂ K t : ℝ) (x : WithLp 2 (ℝ × ℝ)) :
    karafyllisBlockOp a₁ a₂ K t x = WithLp.toLp 2
      (-x.fst + a₁ * Real.exp (-t) * x.snd, a₂ * (1 + t) * x.fst + -(K * x.snd)) := by
  simp [karafyllisBlockOp, blockOp_apply]

/-- Wazewski comparison operator `\eqref{comparison-systems-for-Karafyllis-ex}` on
`WithLp 2 (ℝ × ℝ)`. -/
@[expose] noncomputable def karafyllisComparisonBlockOp (a₁ a₂ K : ℝ) :
    ℝ → WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) := karafyllisBlockOp |a₁| |a₂| K
theorem karafyllisComparisonBlockOp_def (a₁ a₂ K : ℝ) :
    karafyllisComparisonBlockOp a₁ a₂ K = karafyllisBlockOp |a₁| |a₂| K := rfl
@[simp] theorem karafyllisComparisonBlockOp_apply (a₁ a₂ K t : ℝ) (x : WithLp 2 (ℝ × ℝ)) :
    karafyllisComparisonBlockOp a₁ a₂ K t x = WithLp.toLp 2
      (-x.fst + |a₁| * Real.exp (-t) * x.snd, |a₂| * (1 + t) * x.fst + -(K * x.snd)) := by
  simp [karafyllisComparisonBlockOp]

private lemma norm_smul_id (c : ℝ) : ‖c • ContinuousLinearMap.id ℝ ℝ‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one]
private lemma norm_karafyllisA12 (a₁ t : ℝ) : ‖karafyllisA12 a₁ t‖ = |a₁| * Real.exp (-t) := by
  rw [karafyllisA12_def, norm_smul_id, abs_mul, abs_of_pos (Real.exp_pos _)]
private lemma norm_karafyllisA21 {a₂ t : ℝ} (ht : 0 ≤ t) :
    ‖karafyllisA21 a₂ t‖ = |a₂| * (1 + t) := by
  rw [karafyllisA21_def, norm_smul_id, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + t)]
private lemma continuous_karafyllisA12 (a₁ : ℝ) : Continuous (karafyllisA12 a₁) :=
  (by fun_prop : Continuous fun t ↦ a₁ * Real.exp (-t)).smul continuous_const
private lemma continuous_karafyllisA21 (a₂ : ℝ) : Continuous (karafyllisA21 a₂) :=
  (by fun_prop : Continuous fun t ↦ a₂ * (1 + t)).smul continuous_const
private lemma continuous_karafyllisBlockOp (a₁ a₂ K : ℝ) :
    Continuous (karafyllisBlockOp a₁ a₂ K) := by
  rw [show karafyllisBlockOp a₁ a₂ K = fun t ↦ blockOp (karafyllisA11 0) 0 0 (karafyllisA22 K 0) +
      (a₁ * Real.exp (-t)) • blockOp 0 (ContinuousLinearMap.id ℝ ℝ) 0 0 +
      (a₂ * (1 + t)) • blockOp 0 0 (ContinuousLinearMap.id ℝ ℝ) 0 by
    funext t; apply ContinuousLinearMap.ext; intro x; apply WithLp.ofLp_injective 2
    ext <;> simp [karafyllisBlockOp_apply, blockOp_apply, add_comm]]; fun_prop
private lemma continuousOn_traj_karafyllis {a₁ a₂ K t₀ t : ℝ} (x₀ : WithLp 2 (ℝ × ℝ)) :
    ContinuousOn (trajFrom (karafyllisBlockOp a₁ a₂ K) t₀ x₀) (Icc t₀ t) :=
  (isCauchySolutionFrom_trajFrom (ContinuousOn.isLocBochnerIntegrableFrom (τ := t₀)
    (continuous_karafyllisBlockOp a₁ a₂ K).continuousOn) le_rfl x₀).continuousOn.mono
    Icc_subset_Ici_self
end KarafyllisOperators

/-! ### 2. Decoupled Evolution Operators, Wazewski Cone, and Decoupled Bounds -/
section EvolutionAndBounds
/-- Exact evolution operator of a constant scalar multiple of the identity `t ↦ c • id`. -/
theorem evolutionOp_const_smul_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (c t s : ℝ) : evolutionOp (fun _ : ℝ ↦ c • ContinuousLinearMap.id ℝ E) t s =
      Real.exp (c * (t - s)) • ContinuousLinearMap.id ℝ E := by
  apply ContinuousLinearMap.ext; intro x
  let A : ℝ → E →L[ℝ] E := fun _ ↦ c • ContinuousLinearMap.id ℝ E
  let z : ℝ → E := fun r ↦ Real.exp (c * (r - s)) • x
  have hzd (r : ℝ) : HasDerivAt z (A r (z r)) r :=
    ((((hasDerivAt_id r).sub_const s).const_mul c).exp.smul_const x).congr_deriv (by
      simp only [A, z, smul_apply, ContinuousLinearMap.id_apply, smul_smul, id_eq]; congr 1; ring)
  have hzc : Continuous z := continuous_iff_continuousAt.mpr fun r ↦ (hzd r).continuousAt
  have hp := ODE.eq_l1LinearPropagator_apply (t := t)
    (continuous_const : Continuous A).aestronglyMeasurable
    (continuous_const : Continuous A).norm.continuousOn.integrableOn_uIcc hzc.continuousOn
    fun r _ ↦ by rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ ↦ hzd q)
      ((continuous_const.clm_apply hzc).intervalIntegrable s r), add_sub_cancel]
  simpa [evolutionOp_def, z] using hp.symm

private lemma isWazewskiSystem_const_smul_id (c : ℝ) :
    IsWazewskiSystem 0 (fun _ : ℝ ↦ c • ContinuousLinearMap.id ℝ ℝ) (ProperCone.positive ℝ ℝ) :=
  ⟨ContinuousOn.isLocBochnerIntegrableFrom (continuous_const : Continuous
      (fun _ : ℝ ↦ c • ContinuousLinearMap.id ℝ ℝ)).continuousOn,
    isGeneratingProperCone_positive_real, isSelfDual_positive_real,
    fun t s _ _ x hx ↦ by
      have h := evolutionOp_const_smul_id (E := ℝ) c t s
      rw [ProperCone.mem_positive] at hx ⊢
      simpa [h] using mul_nonneg (Real.exp_pos _).le hx⟩

private lemma ae_isConePositive_smul_id {c : ℝ → ℝ} (hc : ∀ s, 0 ≤ s → 0 ≤ c s) :
    ∀ᵐ s ∂volume.restrict (Ici 0),
      IsConePositiveOp (ProperCone.positive ℝ ℝ) (ProperCone.positive ℝ ℝ)
        (c s • ContinuousLinearMap.id ℝ ℝ) :=
  (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun s hs _ hx ↦ by
    rw [ProperCone.mem_positive] at hx ⊢
    simpa using mul_nonneg (hc s hs) hx)

private lemma ae_isConePositive_karafyllisA12 (a₁ : ℝ) :
    ∀ᵐ s ∂volume.restrict (Ici 0),
      IsConePositiveOp (ProperCone.positive ℝ ℝ) (ProperCone.positive ℝ ℝ)
        (karafyllisA12 |a₁| s) :=
  ae_isConePositive_smul_id fun _ _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le

private lemma ae_isConePositive_karafyllisA21 (a₂ : ℝ) :
    ∀ᵐ s ∂volume.restrict (Ici 0),
      IsConePositiveOp (ProperCone.positive ℝ ℝ) (ProperCone.positive ℝ ℝ)
        (karafyllisA21 |a₂| s) :=
  ae_isConePositive_smul_id fun _ hs ↦ mul_nonneg (abs_nonneg _) (by linarith)

/-- The comparison system `\eqref{comparison-systems-for-Karafyllis-ex}` is a Wazewski system on
`[0, ∞)` with respect to `(ProperCone.positive ℝ ℝ).prodLp (ProperCone.positive ℝ ℝ)`. -/
theorem isWazewskiSystem_karafyllisComparison (a₁ a₂ K : ℝ) :
    IsWazewskiSystem 0 (karafyllisComparisonBlockOp a₁ a₂ K)
      ((ProperCone.positive ℝ ℝ).prodLp (ProperCone.positive ℝ ℝ)) :=
  isWazewskiSystem_blockOp_of_decoupled_and_offDiag
    isGeneratingProperCone_positive_real isSelfDual_positive_real
    isGeneratingProperCone_positive_real isSelfDual_positive_real
    (isWazewskiSystem_const_smul_id (-1)).locIntegrable
    (ContinuousOn.isLocBochnerIntegrableFrom (continuous_karafyllisA12 |a₁|).continuousOn)
    (ContinuousOn.isLocBochnerIntegrableFrom (continuous_karafyllisA21 |a₂|).continuousOn)
    (isWazewskiSystem_const_smul_id (-K)).locIntegrable
    (fun _ _ hs hst ↦ (isWazewskiSystem_const_smul_id (-1)).evolutionOp_pos hs hst)
    (fun _ _ hs hst ↦ (isWazewskiSystem_const_smul_id (-K)).evolutionOp_pos hs hst)
    (ae_isConePositive_karafyllisA12 a₁) (ae_isConePositive_karafyllisA21 a₂)

/-- Decoupled evolution norm bounds Eq. (4) for `t ↦ c • id` on `ℝ`. -/
theorem isDecoupledEvolutionBound_const_smul_id (c : ℝ) :
    IsDecoupledEvolutionBound 0 (fun _ : ℝ ↦ c • ContinuousLinearMap.id ℝ ℝ)
      (fun t ↦ Real.exp (c * t)) (fun s ↦ Real.exp (-c * s))
      (fun t ↦ Real.exp (-c * t)) (fun s ↦ Real.exp (c * s)) := by
  refine ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop,
    fun _ _ ↦ ⟨Real.exp_pos _, Real.exp_pos _, Real.exp_pos _, Real.exp_pos _⟩, ?_, ?_⟩ <;>
  · intro t s _ _; rw [evolutionOp_const_smul_id, norm_smul_id, abs_of_pos (Real.exp_pos _)]
    simp only [← Real.exp_neg, ← Real.exp_add]; exact le_of_eq (by congr 1; ring)

/-- Decoupled evolution norm bounds for `karafyllisA11` (`α₁(t) = δ₁(t) = e^{-t}`,
`β₁(s) = γ₁(s) = e^s`). -/
theorem isDecoupledEvolutionBound_karafyllisA11 :
    IsDecoupledEvolutionBound 0 karafyllisA11 (fun t ↦ Real.exp (-t)) (fun s ↦ Real.exp s)
      (fun t ↦ Real.exp t) (fun s ↦ Real.exp (-s)) := by
  simpa only [show (fun _ : ℝ ↦ (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) = karafyllisA11 from rfl,
    neg_one_mul, neg_neg, one_mul] using isDecoupledEvolutionBound_const_smul_id (-1)

/-- Decoupled evolution norm bounds for `karafyllisA22 K` (`α₂(t) = δ₂(t) = e^{-Kt}`,
`β₂(s) = γ₂(s) = e^{Ks}`). -/
theorem isDecoupledEvolutionBound_karafyllisA22 (K : ℝ) :
    IsDecoupledEvolutionBound 0 (karafyllisA22 K) (fun t ↦ Real.exp (-K * t))
      (fun s ↦ Real.exp (K * s)) (fun t ↦ Real.exp (K * t)) (fun s ↦ Real.exp (-K * s)) := by
  simpa only [show (fun _ : ℝ ↦ (-K) • ContinuousLinearMap.id ℝ ℝ) = karafyllisA22 K from rfl,
    neg_neg] using isDecoupledEvolutionBound_const_smul_id (-K)
end EvolutionAndBounds

/-! ### 3. Wazewski Comparison (`\eqref{Ex-of-Karafylis}` vs
`\eqref{comparison-systems-for-Karafyllis-ex}`) -/
section WazewskiComparison
private lemma hasDerivAt_max_zero_sq (u : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (max 0 r) ^ 2) (2 * max 0 u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · simpa [max_eq_left hu.le] using (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hu] with r hr; simp [max_eq_left hr.le])
  · simpa only [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero, zero_add,
      zero_pow two_ne_zero, sub_zero, smul_zero, Asymptotics.isLittleO_iff] using
      fun ε hε ↦ Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hε) fun y hy ↦ by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
        nlinarith [le_max_left (0 : ℝ) y, max_le (abs_nonneg y) (le_abs_self y), abs_nonneg y]
  · simpa [max_eq_right hu.le] using (hasDerivAt_pow 2 u).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hu] with r hr; simp [max_eq_right hr.le])
private lemma hasDerivAt_karafyllis_coords {a₁ a₂ K t₀ r : ℝ} (hr : t₀ < r)
    (x₀ : WithLp 2 (ℝ × ℝ)) : let x := trajFrom (karafyllisBlockOp a₁ a₂ K) t₀ x₀
    HasDerivAt (fun s ↦ (x s).fst) (-1 * (x r).fst + (a₁ * Real.exp (-r)) * (x r).snd) r ∧
      HasDerivAt (fun s ↦ (x s).snd) (-K * (x r).snd + (a₂ * (1 + r)) * (x r).fst) r := by
  have hx := isCauchySolutionFrom_trajFrom (ContinuousOn.isLocBochnerIntegrableFrom (τ := t₀)
    (continuous_karafyllisBlockOp a₁ a₂ K).continuousOn) le_rfl x₀
  have hAx := (continuous_karafyllisBlockOp a₁ a₂ K).continuousOn.clm_apply hx.continuousOn
  have hxd := ((intervalIntegral.integral_hasDerivAt_right
    ((hAx.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hr.le)
    ((hAx.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi r hr)
    (hAx.continuousAt (Ici_mem_nhds hr))).const_add x₀).congr_of_eventuallyEq
    (by filter_upwards [Ici_mem_nhds hr] with s hs; exact hx.2 s hs)
  refine ⟨((WithLp.fstL 2 ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r hxd).congr_deriv ?_,
    ((WithLp.sndL 2 ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r hxd).congr_deriv ?_⟩ <;>
  · rw [karafyllisBlockOp_apply]
    first | (change -(trajFrom _ t₀ x₀ r).fst + _ = _; ring)
          | (change _ * _ + -(K * (trajFrom _ t₀ x₀ r).snd) = _; ring)
private lemma max_zero_cross_bound (σ : ℝ) {d a M : ℝ} (x y z w : ℝ) (hd : d ≤ 0) (hσ : |σ| ≤ 1)
    (haM : |a| ≤ M) : 2 * max 0 (σ * x - y) * (σ * (d * x + a * z) - (d * y + |a| * w)) ≤
      2 * (max 0 (σ * x - y) * M * (max 0 (z - w) + max 0 (-z - w))) := by
  set p := max 0 (σ * x - y)
  have hdiag : p * (d * (σ * x - y)) ≤ 0 := by rcases le_or_gt (σ * x - y) 0 with h | h <;>
    [simp [p, h]; exact mul_nonpos_of_nonneg_of_nonpos (le_max_left _ _) (by nlinarith)]
  have hc1 : σ * a * z ≤ |a| * |z| := (le_abs_self _).trans <| by
    rw [abs_mul, abs_mul, mul_assoc]; exact mul_le_of_le_one_left (by positivity) hσ
  have hc2 : |z| - w ≤ max 0 (z - w) + max 0 (-z - w) := by
    rcases abs_choice z with h | h <;> linarith [le_max_left (0 : ℝ) (z - w),
      le_max_right (0 : ℝ) (z - w), le_max_left (0 : ℝ) (-z - w), le_max_right (0 : ℝ) (-z - w)]
  have hc := mul_le_mul_of_nonneg_left (((by linarith : σ * a * z - |a| * w ≤
    |a| * (|z| - w)).trans (mul_le_mul_of_nonneg_left hc2 (abs_nonneg _))).trans
      (mul_le_mul_of_nonneg_right haM (add_nonneg (le_max_left 0 _) (le_max_left 0 _))))
    (le_max_left 0 (σ * x - y))
  linarith [show 2 * p * (σ * (d * x + a * z) - (d * y + |a| * w)) =
    2 * (p * (d * (σ * x - y)) + p * (σ * a * z - |a| * w)) by ring]
private lemma hasDerivAt_max_zero_sq_pair {x y : ℝ → ℝ} {r dx dy d a M z w : ℝ}
    (hx : HasDerivAt x dx r) (hy : HasDerivAt y dy r) (hdx : dx = d * x r + a * z)
    (hdy : dy = d * y r + |a| * w) (hd : d ≤ 0) (haM : |a| ≤ M) :
    ∃ D, HasDerivAt (fun s ↦ (max 0 (x s - y s)) ^ 2 + (max 0 (-x s - y s)) ^ 2) D r ∧
      D ≤ 2 * M * ((max 0 (x r - y r) + max 0 (-x r - y r)) *
        (max 0 (z - w) + max 0 (-z - w))) := by
  refine ⟨_, (((hasDerivAt_max_zero_sq (x r - y r)).comp r (hx.sub hy)).add
    ((hasDerivAt_max_zero_sq (-x r - y r)).comp r (hx.neg.sub hy))).congr_of_eventuallyEq
      EventuallyEq.rfl, ?_⟩
  have hb1 := max_zero_cross_bound 1 (x r) (y r) z w hd (by norm_num) haM
  have hb2 := max_zero_cross_bound (-1) (x r) (y r) z w hd (by norm_num) haM
  simp only [one_mul, neg_one_mul] at hb1 hb2; rw [hdx, hdy]; linarith

/-- **Wazewski comparison for `\eqref{Ex-of-Karafylis}`**: for `0 < K`, `0 ≤ t₀ ≤ t`, if
`|x₀.fst| ≤ y₀.fst` and `|x₀.snd| ≤ y₀.snd`, then each coordinate of the trajectory of
`karafyllisBlockOp a₁ a₂ K` is bounded in absolute value by the corresponding coordinate of the
trajectory of `karafyllisComparisonBlockOp a₁ a₂ K`. -/
theorem karafyllis_comparison_abs_le {a₁ a₂ K t₀ t : ℝ} (hK : 0 < K) (ht₀ : 0 ≤ t₀)
    (ht : t₀ ≤ t) {x₀ y₀ : WithLp 2 (ℝ × ℝ)} (h₁ : |x₀.fst| ≤ y₀.fst) (h₂ : |x₀.snd| ≤ y₀.snd) :
    |(trajFrom (karafyllisBlockOp a₁ a₂ K) t₀ x₀ t).fst| ≤
        (trajFrom (karafyllisComparisonBlockOp a₁ a₂ K) t₀ y₀ t).fst ∧
      |(trajFrom (karafyllisBlockOp a₁ a₂ K) t₀ x₀ t).snd| ≤
        (trajFrom (karafyllisComparisonBlockOp a₁ a₂ K) t₀ y₀ t).snd := by
  rcases eq_or_lt_of_le ht with rfl | ht_lt
  · simpa [trajFrom_self] using And.intro h₁ h₂
  let x := trajFrom (karafyllisBlockOp a₁ a₂ K) t₀ x₀
  let y := trajFrom (karafyllisComparisonBlockOp a₁ a₂ K) t₀ y₀; let Φ : ℝ → ℝ := fun r ↦
    ((max 0 ((x r).fst - (y r).fst)) ^ 2 + (max 0 (-(x r).fst - (y r).fst)) ^ 2) +
    ((max 0 ((x r).snd - (y r).snd)) ^ 2 + (max 0 (-(x r).snd - (y r).snd)) ^ 2)
  let M : ℝ := |a₁| + |a₂| * (1 + t); let C : ℝ := 2 * M
  let Ψ : ℝ → ℝ := fun r ↦ Real.exp (-2 * C * r) * Φ r
  have hxc : ContinuousOn x (Icc t₀ t) := continuousOn_traj_karafyllis x₀
  have hyc : ContinuousOn y (Icc t₀ t) := continuousOn_traj_karafyllis y₀
  have hPsi_c {g : WithLp 2 (ℝ × ℝ) → ℝ} (hg : Continuous g) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (max 0 (p.1 - p.2)) ^ 2 +
      (max 0 (-p.1 - p.2)) ^ 2).comp_continuousOn
        ((hg.comp_continuousOn hxc).prodMk (hg.comp_continuousOn hyc))
  have hΨ_cont : ContinuousOn Ψ (Icc t₀ t) :=
    (by fun_prop : Continuous fun r ↦ Real.exp (-2 * C * r)).continuousOn.mul
      ((hPsi_c (WithLp.continuous_fst (p := 2) (α := ℝ) (β := ℝ))).add
        (hPsi_c (WithLp.continuous_snd (p := 2) (α := ℝ) (β := ℝ))))
  have hΨ_deriv : ∀ r ∈ interior (Icc t₀ t), ∃ dΨ, HasDerivAt Ψ dΨ r ∧ dΨ ≤ 0 := by
    intro r hr; rw [interior_Icc] at hr; have hr0 : 0 ≤ r := ht₀.trans hr.1.le
    obtain ⟨hx₁, hx₂⟩ := hasDerivAt_karafyllis_coords (a₁ := a₁) (a₂ := a₂) (K := K) hr.1 x₀
    obtain ⟨hy₁, hy₂⟩ := hasDerivAt_karafyllis_coords (a₁ := |a₁|) (a₂ := |a₂|) (K := K) hr.1 y₀
    have ha1_le : |a₁ * Real.exp (-r)| ≤ M := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      nlinarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr0), abs_nonneg a₁, abs_nonneg a₂]
    have ha2_le : |a₂ * (1 + r)| ≤ M := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + r)]
      dsimp [M]; nlinarith [hr.2, abs_nonneg a₁, abs_nonneg a₂]
    obtain ⟨D₁, hD₁, hD₁_le⟩ := hasDerivAt_max_zero_sq_pair hx₁ hy₁ (d := -1)
      (a := a₁ * Real.exp (-r)) (z := (x r).snd) (w := (y r).snd) rfl
      (by rw [abs_mul, abs_of_pos (Real.exp_pos _)]; rfl) (by norm_num) ha1_le
    obtain ⟨D₂, hD₂, hD₂_le⟩ := hasDerivAt_max_zero_sq_pair hx₂ hy₂ (d := -K)
      (a := a₂ * (1 + r)) (z := (x r).fst) (w := (y r).fst) rfl
      (by rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + r)]; rfl) (neg_nonpos.mpr hK.le) ha2_le
    refine ⟨_, (((hasDerivAt_id r).const_mul (-2 * C)).exp.mul (hD₁.add hD₂)).congr_of_eventuallyEq
      EventuallyEq.rfl, ?_⟩
    set p₁ := max 0 ((x r).fst - (y r).fst) + max 0 (-(x r).fst - (y r).fst)
    set p₂ := max 0 ((x r).snd - (y r).snd) + max 0 (-(x r).snd - (y r).snd)
    have hM_nn : 0 ≤ M := by dsimp [M]; have : 0 ≤ t := ht₀.trans ht_lt.le; positivity
    have hD_le : D₁ + D₂ ≤ 2 * C * Φ r := by
      nlinarith [two_mul_le_add_sq p₁ p₂, show D₁ ≤ 2 * M * (p₁ * p₂) from hD₁_le,
        show D₂ ≤ 2 * M * (p₂ * p₁) from hD₂_le,
        sq_nonneg (max 0 ((x r).fst - (y r).fst) - max 0 (-(x r).fst - (y r).fst)),
        sq_nonneg (max 0 ((x r).snd - (y r).snd) - max 0 (-(x r).snd - (y r).snd))]
    simp only [id_eq]; change Real.exp (-2 * C * r) * (-2 * C * 1) * Φ r +
      Real.exp (-2 * C * r) * (D₁ + D₂) ≤ 0; nlinarith [Real.exp_pos (-2 * C * r)]
  have hΨ_le := (antitoneOn_of_deriv_nonpos (convex_Icc t₀ t) hΨ_cont
    (fun r hr ↦ (hΨ_deriv r hr).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hΨ_deriv r hr).choose_spec.1.deriv.symm ▸ (hΨ_deriv r hr).choose_spec.2))
    ⟨le_rfl, ht_lt.le⟩ ⟨ht_lt.le, le_rfl⟩ ht_lt.le
  have hmax {a b : ℝ} (h : |a| ≤ b) : max 0 (a - b) = 0 ∧ max 0 (-a - b) = 0 :=
    ⟨max_eq_left (by linarith [(abs_le.mp h).2]), max_eq_left (by linarith [(abs_le.mp h).1])⟩
  have hΦ₀ : Φ t₀ = 0 := by simp [Φ, x, y, hmax h₁, hmax h₂]
  have hΦt : Φ t ≤ 0 := nonpos_of_mul_nonpos_right
    (by simpa only [Ψ, hΦ₀, mul_zero] using hΨ_le) (Real.exp_pos _)
  have hle_of {a b : ℝ} (h : (max 0 (a - b)) ^ 2 + (max 0 (-a - b)) ^ 2 ≤ 0) : |a| ≤ b := by
    have h0 (u : ℝ) (hu : (max 0 u) ^ 2 ≤ 0) : u ≤ 0 :=
      (le_max_right (0 : ℝ) u).trans (sq_eq_zero_iff.mp (le_antisymm hu (sq_nonneg _))).le
    exact abs_le.mpr
      ⟨by linarith [h0 (-a - b) (by nlinarith)], by linarith [h0 (a - b) (by nlinarith)]⟩
  exact ⟨hle_of (by dsimp [Φ] at hΦt; nlinarith), hle_of (by dsimp [Φ] at hΦt; nlinarith)⟩

/-- Trajectory norm comparison between `karafyllisBlockOp a₁ a₂ K` and its Wazewski comparison
system `karafyllisComparisonBlockOp a₁ a₂ K`. -/
theorem norm_trajFrom_karafyllis_le_comparison {a₁ a₂ K t₀ t : ℝ} (hK : 0 < K) (ht₀ : 0 ≤ t₀)
    (ht : t₀ ≤ t) {x₀ y₀ : WithLp 2 (ℝ × ℝ)} (h₁ : |x₀.fst| ≤ y₀.fst) (h₂ : |x₀.snd| ≤ y₀.snd) :
    ‖trajFrom (karafyllisBlockOp a₁ a₂ K) t₀ x₀ t‖ ≤
      ‖trajFrom (karafyllisComparisonBlockOp a₁ a₂ K) t₀ y₀ t‖ := by
  obtain ⟨ht1, ht2⟩ := karafyllis_comparison_abs_le (a₁ := a₁) (a₂ := a₂) hK ht₀ ht h₁ h₂
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  exact add_le_add (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht1 2)
    (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht2 2)
end WazewskiComparison

/-! ### 4. Improper Tail Integrals and Weight Functions (`\eqref{weights_q_i}`) -/
section WeightIntegrals
private lemma tendsto_exp_neg_mul_atTop_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun s : ℝ ↦ Real.exp (-c * s)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
private lemma hasDerivAt_neg_exp_neg_mul_div {c : ℝ} (hc : c ≠ 0) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ -Real.exp (-c * r) / c) (Real.exp (-c * s)) s :=
  ((((hasDerivAt_id s).const_mul (-c)).exp.neg).div_const c).congr_deriv
    (by simp only [id_eq]; field_simp [hc])
private lemma integral_Ioi_exp_neg_mul {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ∫ s in Ioi a, Real.exp (-c * s) = Real.exp (-c * a) / c := by
  simpa [zero_sub, neg_div, neg_neg] using MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    (a := a) (l := 0) (fun s _ ↦ hasDerivAt_neg_exp_neg_mul_div hc.ne' s)
    (fun s _ ↦ (Real.exp_pos _).le)
    (by simpa using ((tendsto_exp_neg_mul_atTop_zero hc).neg).div_const c)
private lemma integrableOn_Ioi_exp_neg_mul {c : ℝ} (hc : 0 < c) (a : ℝ) :
    IntegrableOn (fun s ↦ Real.exp (-c * s)) (Ioi a) := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (Real.exp (-c * a) / c) a
    (fun _ ↦ (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-c * s)).integrableOn_Ioc)
    tendsto_id (Eventually.of_forall fun b ↦ ?_)
  dsimp only [id_eq]
  rw [intervalIntegral.integral_congr fun s _ ↦ Real.norm_of_nonneg (Real.exp_pos _).le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_neg_exp_neg_mul_div
      hc.ne' s) ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-c * s)).intervalIntegrable a b)]
  linarith [div_nonneg (Real.exp_pos (-c * b)).le hc.le,
    show -Real.exp (-c * b) / c - -Real.exp (-c * a) / c =
      Real.exp (-c * a) / c - Real.exp (-c * b) / c by ring]
private lemma one_add_pow_le_exp {c s p : ℝ} (n : ℕ) (hc : 0 < c) (hs : 0 ≤ s) (hsp : s ≤ p) :
    let m : ℝ := min 1 (c / (2 * max (n : ℝ) 1))
    (1 + p) ^ n ≤ (1 + s) ^ n * m⁻¹ ^ n * Real.exp ((c / 2) * (p - s)) := by
  intro m; have hmx : 0 < max (n : ℝ) 1 := by positivity
  have hm : 0 < m := lt_min zero_lt_one (div_pos hc (by positivity))
  have hnm : (n : ℝ) * m ≤ c / 2 := (mul_le_mul (le_max_left _ _) (min_le_right _ _) hm.le
    hmx.le).trans_eq (by field_simp [hmx.ne'])
  have h1u : 1 + (p - s) ≤ m⁻¹ * Real.exp (m * (p - s)) := by
    have h2 := (by nlinarith [min_le_left (1 : ℝ) (c / (2 * max (n : ℝ) 1))] :
      m * (1 + (p - s)) ≤ m * (p - s) + 1).trans (Real.add_one_le_exp _)
    simpa [← mul_assoc, inv_mul_cancel₀ hm.ne'] using
      mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hm).le
  refine (pow_le_pow_left₀ (by linarith) ((by nlinarith [mul_nonneg hs (sub_nonneg.mpr hsp)] :
    1 + p ≤ (1 + s) * (1 + (p - s))).trans
      (mul_le_mul_of_nonneg_left h1u (by linarith))) n).trans ?_
  rw [mul_pow, mul_pow, ← mul_assoc, ← Real.exp_nat_mul,
    show ((n : ℝ) * (m * (p - s))) = ((n : ℝ) * m) * (p - s) by ring]; gcongr
private lemma integrableOn_Ioi_of_norm_le_mul_one_add_pow_exp {f : ℝ → ℝ} {A c : ℝ} {n : ℕ}
    {s : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (hs : 0 ≤ s)
    (hf_sm : AEStronglyMeasurable f (volume.restrict (Ioi s)))
    (hf_le : ∀ p : ℝ, s ≤ p → ‖f p‖ ≤ A * (1 + p) ^ n * Real.exp (-c * p)) :
    IntegrableOn f (Ioi s) volume ∧
      (∫ p in Ioi s, ‖f p‖) ≤ A * ((min 1 (c / (2 * max (n : ℝ) 1)))⁻¹ ^ n * (c / 2)⁻¹) *
        (1 + s) ^ n * Real.exp (-c * s) := by
  let m := min 1 (c / (2 * max (n : ℝ) 1))
  let C := A * m⁻¹ ^ n * (1 + s) ^ n * Real.exp (-(c / 2) * s)
  have hpt (p : ℝ) (hsp : s ≤ p) : ‖f p‖ ≤ C * Real.exp (-(c / 2) * p) :=
    (hf_le p hsp).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (one_add_pow_le_exp n hc hs hsp) hA) (Real.exp_pos _).le).trans_eq (by
        dsimp [C]; rw [mul_assoc A, mul_assoc _ (Real.exp _), ← Real.exp_add,
          show (c / 2) * (p - s) + -c * p = -(c / 2) * s + -(c / 2) * p by ring,
          Real.exp_add]; ring))
  have hdom := (integrableOn_Ioi_exp_neg_mul (half_pos hc) s).const_mul C
  have hf_int := hdom.mono' hf_sm
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun p hp ↦ hpt p hp.le))
  have hmono := setIntegral_mono_on hf_int.norm hdom measurableSet_Ioi fun p hp ↦ hpt p hp.le
  rw [integral_const_mul, integral_Ioi_exp_neg_mul (half_pos hc) s] at hmono
  refine ⟨hf_int, hmono.trans_eq ?_⟩
  rw [show C * (Real.exp (-(c / 2) * s) / (c / 2)) = A * (m⁻¹ ^ n * (c / 2)⁻¹) * (1 + s) ^ n *
      (Real.exp (-(c / 2) * s) * Real.exp (-(c / 2) * s)) by dsimp [C]; ring,
    ← Real.exp_add]; congr 2; ring
private lemma integrableOn_Ioi_of_le_mul_one_add_pow_exp {f : ℝ → ℝ} {A c : ℝ} {n : ℕ} {s : ℝ}
    (hc : 0 < c) (hA : 0 ≤ A) (hs : 0 ≤ s)
    (hf_sm : AEStronglyMeasurable f (volume.restrict (Ioi s)))
    (hf_le : ∀ p : ℝ, s ≤ p → 0 ≤ f p ∧ f p ≤ A * (1 + p) ^ n * Real.exp (-c * p)) :
    IntegrableOn f (Ioi s) volume ∧
      ∫ p in Ioi s, f p ≤ A * ((min 1 (c / (2 * max (n : ℝ) 1)))⁻¹ ^ n * (c / 2)⁻¹) *
        (1 + s) ^ n * Real.exp (-c * s) :=
  have ⟨hi, hn⟩ := integrableOn_Ioi_of_norm_le_mul_one_add_pow_exp hc hA hs hf_sm
    fun p hp ↦ by rw [Real.norm_of_nonneg (hf_le p hp).1]; exact (hf_le p hp).2
  ⟨hi, (setIntegral_congr_fun measurableSet_Ioi
    fun p hp ↦ (Real.norm_of_nonneg (hf_le p hp.le).1).symm) ▸ hn⟩
private lemma one_add_mul_exp_neg_sq_integral {K t : ℝ} (hK : 0 < K) (ht : 0 ≤ t) :
    IntegrableOn (fun s ↦ (1 + s) * Real.exp (-K * s) ^ 2) (Ioi t) volume ∧
      Real.exp (K * t) ^ 2 * ∫ s in Ioi t, (1 + s) * Real.exp (-K * s) ^ 2 =
        t / (2 * K) + (2 * K + 1) / (4 * K ^ 2) := by
  let c : ℝ := 2 * K; have hc : 0 < c := by dsimp [c]; positivity
  have hexp2 (s : ℝ) : Real.exp (-K * s) ^ 2 = Real.exp (-c * s) := by
    rw [← Real.exp_nat_mul]; dsimp [c]; congr 1; ring
  refine ⟨(integrableOn_Ioi_of_le_mul_one_add_pow_exp (n := 1) hc zero_le_one ht
    (by fun_prop : Continuous fun s : ℝ ↦ (1 + s) * Real.exp (-K * s) ^ 2).aestronglyMeasurable
    fun p hp ↦ by
      rw [hexp2 p, one_mul, pow_one]; have := ht.trans hp; exact ⟨by positivity, le_rfl⟩).1, ?_⟩
  let g : ℝ → ℝ := fun s ↦ -(((1 + s) / c + 1 / c ^ 2) * Real.exp (-c * s))
  have hg_d : ∀ s ∈ Ici t, HasDerivAt g ((1 + s) * Real.exp (-K * s) ^ 2) s := fun s _ ↦
    ((((((hasDerivAt_id s).const_add 1).div_const c).add_const (1 / c ^ 2)).mul
      (((hasDerivAt_id s).const_mul (-c)).exp)).neg).congr_deriv
      (by simp only [id_eq]; rw [hexp2 s]; field_simp [hc.ne']; ring)
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hc)).const_mul (c⁻¹ * c⁻¹)
    simpa only [Function.comp_def, id_eq, mul_zero, add_zero, neg_zero] using
      (h1.add ((tendsto_exp_neg_mul_atTop_zero hc).const_mul (1 / c + 1 / c ^ 2))).neg.congr
        fun s ↦ by dsimp [g]; rw [pow_one]; field_simp [hc.ne']; ring
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hg_d
    (fun s (hs : t < s) ↦ mul_nonneg (by linarith) (sq_nonneg _)) hg_lim,
    show Real.exp (K * t) ^ 2 * (0 - g t) = ((1 + t) / c + 1 / c ^ 2) *
      (Real.exp (K * t) ^ 2 * Real.exp (-c * t)) by dsimp [g]; ring,
    show Real.exp (K * t) ^ 2 * Real.exp (-c * t) = 1 by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; dsimp [c]; ring_nf; exact Real.exp_zero, mul_one]
  dsimp [c]; field_simp [hK.ne']; ring

/-- Exact weight integrals (`\eqref{weights_q_i}`, `main.tex` lines 601–602) for
`q₁(s) = q₂(s) = 1 + s` and `α₁(t) = δ₁(t) = e^{-t}`, `β₁(s) = γ₁(s) = e^s`,
`α₂(t) = δ₂(t) = e^{-Kt}`, `β₂(s) = γ₂(s) = e^{Ks}`. -/
theorem karafyllis_phiWeight_eq {K t : ℝ} (hK : 0 < K) (ht : 0 ≤ t) :
    phiWeight (fun s ↦ 1 + s) (fun s ↦ Real.exp s) (fun s ↦ Real.exp (-s)) t = t / 2 + 3 / 4 ∧
      gWeight (fun s ↦ 1 + s) (fun s ↦ Real.exp (-s)) (fun s ↦ Real.exp s) t = t / 2 + 3 / 4 ∧
      phiWeight (fun s ↦ 1 + s) (fun s ↦ Real.exp (K * s)) (fun s ↦ Real.exp (-K * s)) t =
        t / (2 * K) + (2 * K + 1) / (4 * K ^ 2) ∧
      gWeight (fun s ↦ 1 + s) (fun s ↦ Real.exp (-K * s)) (fun s ↦ Real.exp (K * s)) t =
        t / (2 * K) + (2 * K + 1) / (4 * K ^ 2) := by
  have h1 : Real.exp t ^ 2 * ∫ s in Ioi t, (1 + s) * Real.exp (-s) ^ 2 = t / 2 + 3 / 4 := by
    simpa [neg_one_mul, one_mul] using
      (one_add_mul_exp_neg_sq_integral zero_lt_one ht).2.trans (by ring)
  have h2 := (one_add_mul_exp_neg_sq_integral hK ht).2
  exact ⟨by simpa [phiWeight_def] using h1, by simpa [gWeight_def] using h1,
    by simpa [phiWeight_def] using h2, by simpa [gWeight_def] using h2⟩
end WeightIntegrals

/-! ### 5. Compiled-Source Discrepancy Disproofs (`main.tex` lines 589–594) -/
section SourceDiscrepancies
/-- **Formalization note (`main.tex` lines 589, 601–602)**: with the paper's weights
`ω₁(t) = 1`, `ω₂(t) = (1 + t)^2` and `q₁(s) = q₂(s) = 1 + s`, neither `ω₁ * g₁` nor `ω₂ * g₂`
is bounded above on `[t₀, ∞)` for any `t₀ ≥ 0`, so `IsIntegralGainAdmissible` fails. -/
theorem karafyllis_paper_weights_not_admissible (a₁ a₂ : ℝ) {K t₀ : ℝ} (hK : 0 < K) (ht₀ : 0 ≤ t₀) :
    ¬ BddAbove ((fun t ↦ (1 : ℝ) * gWeight (fun s ↦ 1 + s)
        (fun s ↦ Real.exp (-s)) (fun s ↦ Real.exp s) t) '' Ici t₀) ∧
      ¬ BddAbove ((fun t ↦ (1 + t) ^ 2 * gWeight (fun s ↦ 1 + s)
        (fun s ↦ Real.exp (-K * s)) (fun s ↦ Real.exp (K * s)) t) '' Ici t₀) ∧
      ¬ IsIntegralGainAdmissible (fun s ↦ 1 + s) (fun s ↦ 1 + s) (fun _ ↦ 1)
        (fun t ↦ (1 + t) ^ 2) (fun s ↦ Real.exp (-s)) (fun s ↦ Real.exp s)
        (fun s ↦ Real.exp (-s)) (fun s ↦ Real.exp (-K * s)) (fun s ↦ Real.exp (K * s))
        (fun s ↦ Real.exp (-K * s)) (karafyllisA12 |a₁|) (karafyllisA21 |a₂|) t₀ := by
  have hbdd1 : ¬ BddAbove ((fun t ↦ (1 : ℝ) * gWeight (fun s ↦ 1 + s)
      (fun s ↦ Real.exp (-s)) (fun s ↦ Real.exp s) t) '' Ici t₀) := fun ⟨ub, hub⟩ ↦ by
    have hm := hub (mem_image_of_mem _ (le_max_left t₀ (2 * max ub 0 + 1)))
    rw [one_mul, (karafyllis_phiWeight_eq hK (ht₀.trans (le_max_left _ _))).2.1] at hm
    linarith [le_max_right t₀ (2 * max ub 0 + 1), le_max_left ub 0]
  have hbdd2 : ¬ BddAbove ((fun t ↦ (1 + t) ^ 2 * gWeight (fun s ↦ 1 + s)
      (fun s ↦ Real.exp (-K * s)) (fun s ↦ Real.exp (K * s)) t) '' Ici t₀) := fun ⟨ub, hub⟩ ↦ by
    let t := max t₀ (2 * K * (max ub 0 + 1)); have ht : t₀ ≤ t := le_max_left _ _
    have hm := hub (mem_image_of_mem _ ht)
    rw [(karafyllis_phiWeight_eq hK (ht₀.trans ht)).2.2.2] at hm
    have hdiv : max ub 0 + 1 ≤ t / (2 * K) := (le_div_iff₀ (by positivity)).mpr
      (by linarith [le_max_right t₀ (2 * K * (max ub 0 + 1))])
    have h1 : 1 ≤ (1 + t) ^ 2 := by nlinarith [ht₀.trans ht]
    nlinarith [le_max_left ub 0, show 0 ≤ t / (2 * K) by positivity,
      show 0 ≤ (2 * K + 1) / (4 * K ^ 2) by positivity]
  exact ⟨hbdd1, hbdd2, fun hadm ↦ hbdd1 hadm.2.2.2.2.1⟩

private lemma integral_Ioc_exp_neg_mul {c : ℝ} (hc : 0 < c) {L : ℝ} (hL : 0 ≤ L) (a : ℝ) :
    ∫ s in Ioc a (a + L), Real.exp (-c * s) = Real.exp (-c * a) * (1 - Real.exp (-c * L)) / c := by
  rw [← intervalIntegral.integral_of_le (le_add_of_nonneg_right hL),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_neg_exp_neg_mul_div
      hc.ne' s) ((by fun_prop : Continuous fun s ↦ Real.exp (-c * s)).intervalIntegrable a _),
    show -c * (a + L) = -c * a + -c * L by ring, Real.exp_add]; ring
private lemma integral_Ioi_bounds_exp {F g : ℝ → ℝ} {a d A : ℝ} (hd : 0 < d)
    (hg_cont : ContinuousOn g (Ioi a)) (hFeq : EqOn F g (Ioi a))
    (hg_b : ∀ s ∈ Ioi a, 0 ≤ g s ∧ g s ≤ A * Real.exp (-d * s)) :
    IntegrableOn F (Ioi a) volume ∧ ∫ s in Ioi a, F s ≤ A * Real.exp (-d * a) / d ∧
      ∀ {L B : ℝ}, 0 ≤ L → (∀ s ∈ Ioc a (a + L), B * Real.exp (-d * s) ≤ g s) →
        B * Real.exp (-d * a) * (1 - Real.exp (-d * L)) / d ≤ ∫ s in Ioi a, F s := by
  have hdom := (integrableOn_Ioi_exp_neg_mul hd a).const_mul A
  have hint : IntegrableOn F (Ioi a) volume := hdom.mono'
    ((hg_cont.aestronglyMeasurable (μ := volume) measurableSet_Ioi).congr
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs ↦ (hFeq hs).symm)))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs ↦ by
      rw [hFeq hs, Real.norm_of_nonneg (hg_b s hs).1]; exact (hg_b s hs).2))
  have hm := setIntegral_mono_on hint hdom measurableSet_Ioi fun s hs ↦ (hFeq hs) ▸ (hg_b s hs).2
  rw [integral_const_mul, integral_Ioi_exp_neg_mul hd a] at hm
  refine ⟨hint, hm.trans_eq (by ring), fun {L B} hL hlow ↦ ?_⟩
  have hm1 := setIntegral_mono_on (((integrableOn_Ioi_exp_neg_mul hd a).mono_set
    Ioc_subset_Ioi_self).const_mul B) (hint.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
    fun s hs ↦ (hlow s hs).trans_eq (hFeq hs.1).symm
  rw [integral_const_mul, integral_Ioc_exp_neg_mul hd hL a] at hm1
  exact (hm1.trans (setIntegral_mono_set hint ((ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall fun s hs ↦ (hFeq hs) ▸ (hg_b s hs).1))
    Ioc_subset_Ioi_self.eventuallySubset)).trans_eq' (by ring)
private lemma paper_inner_eq (a₂ K s : ℝ) (hs : 0 ≤ s) :
    (∫ p in Ioi s, Real.exp (-p) * Real.exp (-K * p) * ‖karafyllisA21 |a₂| p‖ / (1 + p) ^ 2) =
      |a₂| * ∫ p in Ioi s, Real.exp (-(K + 1) * p) / (1 + p) := by
  rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun p (hp : s < p) ↦ ?_
  rw [norm_karafyllisA21 (hs.trans hp.le), abs_abs, ← Real.exp_add,
    show -p + -K * p = -(K + 1) * p by ring]
  field_simp [show 1 + p ≠ 0 by linarith [hs.trans hp.le]]
private lemma paper_inner_props {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    IntegrableOn (fun p ↦ Real.exp (-c * p) / (1 + p)) (Ioi s) volume ∧
      ∫ p in Ioi s, Real.exp (-c * p) / (1 + p) ≤ Real.exp (-c * s) / (c * (1 + s)) ∧
      ∀ {L u : ℝ}, 0 ≤ L → 0 < u → 1 + s + L ≤ u →
        Real.exp (-c * s) * (1 - Real.exp (-c * L)) / (c * u) ≤
          ∫ p in Ioi s, Real.exp (-c * p) / (1 + p) := by
  obtain ⟨hint, hup, hlow⟩ := integral_Ioi_bounds_exp (g := fun p ↦ Real.exp (-c * p) / (1 + p))
    (A := (1 + s)⁻¹) hc (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun p (hp : s < p) ↦ by linarith) (eqOn_refl _ _) fun p (hp : s < p) ↦
    ⟨div_nonneg (Real.exp_pos _).le (by linarith), by rw [div_eq_mul_inv, mul_comm]; gcongr⟩
  refine ⟨hint, hup.trans_eq (by rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring),
    fun {L u} hL hu hle ↦ (hlow (B := u⁻¹) hL fun p (hp : s < p ∧ p ≤ s + L) ↦ by
      rw [div_eq_mul_inv, mul_comm u⁻¹]; gcongr <;> linarith [hp.1, hp.2, hle]).trans_eq' (by ring)⟩
private lemma paper_off01_props {a₂ K t : ℝ} (hK : 0 < K) (ht : 0 ≤ t) :
    let F : ℝ → ℝ := fun s ↦ Real.exp (-s) * ‖karafyllisA21 |a₂| s‖ *
      Real.exp (K * s) * ∫ p in Ioi s, Real.exp (-p) * Real.exp (-K * p) *
        ‖karafyllisA21 |a₂| p‖ / (1 + p) ^ 2
    Real.exp t ^ 2 * ∫ s in Ioi t, F s ≤ a₂ ^ 2 / (2 * (K + 1)) ∧
      ∀ L : ℝ, 0 ≤ L → a₂ ^ 2 / (2 * (K + 1)) * ((1 + t) / (1 + t + 2 * L)) *
          (1 - Real.exp (-(K + 1) * L)) * (1 - Real.exp (-2 * L)) ≤
          Real.exp t ^ 2 * ∫ s in Ioi t, F s := by
  intro F; have hK1 : 0 < K + 1 := by linarith
  let g : ℝ → ℝ := fun s ↦ |a₂| ^ 2 * ((1 + s) * Real.exp ((K - 1) * s)) *
    ∫ p in Ioi s, Real.exp (-(K + 1) * p) / (1 + p)
  have hF_eq : EqOn F g (Ioi t) := fun s (hs : t < s) ↦ by
    dsimp [F, g]
    rw [paper_inner_eq a₂ K s (ht.trans hs.le), norm_karafyllisA21 (ht.trans hs.le), abs_abs,
      show (K - 1) * s = -s + K * s by ring, Real.exp_add]
    ring
  have hexp2 (s : ℝ) : Real.exp ((K - 1) * s) * Real.exp (-(K + 1) * s) = Real.exp (-2 * s) := by
    rw [← Real.exp_add]; congr 1; ring
  obtain ⟨_, hmu, hlow_fn⟩ := integral_Ioi_bounds_exp (d := 2) (A := a₂ ^ 2 / (K + 1))
    (by norm_num) ((by fun_prop : Continuous fun s ↦ |a₂| ^ 2 * ((1 + s) *
      Real.exp ((K - 1) * s))).continuousOn.mul ((continuousOn_setIntegral_Ioi
        (paper_inner_props hK1 ht).1).mono Ioi_subset_Ici_self)) hF_eq fun s (hs : t < s) ↦ by
      have hs1 : 0 < 1 + s := by linarith
      refine ⟨mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi
          fun p (hp : s < p) ↦ div_nonneg (Real.exp_pos _).le (by linarith)),
        (mul_le_mul_of_nonneg_left (paper_inner_props hK1 (ht.trans hs.le)).2.1
          (by positivity)).trans_eq (by rw [sq_abs, ← hexp2 s]; field_simp [hs1.ne'])⟩
  have hcancel (c : ℝ) : Real.exp t ^ 2 * (c * Real.exp (-2 * t) / 2) = c / 2 := by
    rw [show Real.exp t ^ 2 * (c * Real.exp (-2 * t) / 2) =
      c / 2 * (Real.exp t ^ 2 * Real.exp (-2 * t)) by ring, ← Real.exp_nat_mul, ← Real.exp_add,
      show (2 : ℕ) * t + -2 * t = 0 by ring, Real.exp_zero, mul_one]
  refine ⟨(mul_le_mul_of_nonneg_left hmu (sq_nonneg _)).trans_eq
    ((hcancel _).trans (by rw [div_div, mul_comm (K + 1)])), fun L hL ↦ ?_⟩
  let C_L := a₂ ^ 2 * (1 + t) * (1 - Real.exp (-(K + 1) * L)) / ((K + 1) * (1 + t + 2 * L))
  have hlow := hlow_fn (B := C_L) hL fun s (hs : t < s ∧ s ≤ t + L) ↦ by
    have hs1 : 0 ≤ 1 + s := (by linarith [ht, hs.1]); have h1L : 0 ≤ 1 - Real.exp (-(K + 1) * L) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    refine (mul_le_mul_of_nonneg_left ((paper_inner_props hK1 (ht.trans hs.1.le)).2.2
      (u := 1 + t + 2 * L) hL (by linarith) (by linarith [hs.2])) (by positivity)).trans' ?_
    dsimp only; rw [show C_L * Real.exp (-2 * s) = |a₂| ^ 2 * ((1 + t) * Real.exp ((K - 1) * s)) *
        (Real.exp (-(K + 1) * s) * (1 - Real.exp (-(K + 1) * L)) /
          ((K + 1) * (1 + t + 2 * L))) by rw [sq_abs, ← hexp2 s]; dsimp [C_L]; ring]
    gcongr; linarith [hs.1]
  refine (mul_le_mul_of_nonneg_left hlow (sq_nonneg _)).trans' (le_of_eq ?_)
  rw [mul_right_comm C_L, hcancel]; dsimp [C_L]
  field_simp [hK1.ne', show 1 + t + 2 * L ≠ 0 by linarith]
private lemma paper_diag11_props {a₁ a₂ K t₀ : ℝ} (hK : 0 < K) (ht₀ : 0 ≤ t₀) :
    let F : ℝ → ℝ := fun s ↦ Real.exp (-K * s) *
      ‖karafyllisA12 |a₁| s‖ * Real.exp s * ∫ p in Ioi s, Real.exp (-K * p) * Real.exp (-p) *
        ‖karafyllisA21 |a₂| p‖ / (1 + p) ^ 2
    BddAbove ((fun t ↦ (1 + t) ^ 2 * (Real.exp (K * t) ^ 2 * ∫ s in Ioi t, F s)) '' Ici t₀) ∧
      |a₁ * a₂| / ((K + 1) * (2 * K + 1)) * Real.exp (-t₀) * (1 - Real.exp (-(K + 1))) *
          (1 - Real.exp (-(2 * K + 1))) * ((1 + t₀) ^ 2 / (3 + t₀)) ≤
        (1 + t₀) ^ 2 * (Real.exp (K * t₀) ^ 2 * ∫ s in Ioi t₀, F s) := by
  intro F; have ⟨hK1, hK2⟩ : 0 < K + 1 ∧ 0 < 2 * K + 1 := ⟨by linarith, by linarith⟩
  let g : ℝ → ℝ := fun s ↦
    |a₁ * a₂| * Real.exp (-K * s) * ∫ p in Ioi s, Real.exp (-(K + 1) * p) / (1 + p)
  have hF_eq (t : ℝ) (ht : 0 ≤ t) : EqOn F g (Ioi t) := fun s (hs : t < s) ↦ by
    dsimp [F, g]; rw [(setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring).trans
      (paper_inner_eq a₂ K s (ht.trans hs.le)), norm_karafyllisA12, abs_abs, abs_mul]
    rw [show Real.exp (-K * s) * (|a₁| * Real.exp (-s)) * Real.exp s =
        |a₁| * Real.exp (-K * s) * (Real.exp (-s) * Real.exp s) by ring,
      show Real.exp (-s) * Real.exp s = 1 by rw [← Real.exp_add]; simp]; ring
  have hexp_s (s : ℝ) : Real.exp (-K * s) * Real.exp (-(K + 1) * s) =
      Real.exp (-(2 * K + 1) * s) := by rw [← Real.exp_add]; congr 1; ring
  have hbounds (t : ℝ) (ht : 0 ≤ t) :=
    integral_Ioi_bounds_exp (A := |a₁ * a₂| / ((K + 1) * (1 + t))) hK2
      ((by fun_prop : Continuous fun s ↦ |a₁ * a₂| * Real.exp (-K * s)).continuousOn.mul
        ((continuousOn_setIntegral_Ioi (paper_inner_props hK1 ht).1).mono Ioi_subset_Ici_self))
      (hF_eq t ht) (fun s (hs : t < s) ↦ ⟨mul_nonneg (by positivity) (setIntegral_nonneg
        measurableSet_Ioi fun p (hp : s < p) ↦ div_nonneg (Real.exp_pos _).le (by linarith)),
        ((mul_le_mul_of_nonneg_left (paper_inner_props hK1 (ht.trans hs.le)).2.1
          (by positivity)).trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
            (Real.exp_pos _).le (by positivity : 0 < (K + 1) * (1 + t))
            (mul_le_mul_of_nonneg_left (by linarith) hK1.le)) (by positivity))).trans_eq
          (by rw [← hexp_s s]; ring)⟩)
  have hexp_t (t : ℝ) : Real.exp (K * t) ^ 2 * Real.exp (-(2 * K + 1) * t) = Real.exp (-t) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  refine ⟨⟨|a₁ * a₂| / ((K + 1) * (2 * K + 1)), ?_⟩, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    have h1te : (1 + t) * Real.exp (-t) ≤ 1 := (mul_le_mul_of_nonneg_right
      (show 1 + t ≤ Real.exp t by linarith [Real.add_one_le_exp t]) (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbounds t (ht₀.trans ht)).2.1
      (sq_nonneg _)) (sq_nonneg _)).trans ?_
    rw [show (1 + t) ^ 2 * (Real.exp (K * t) ^ 2 * (|a₁ * a₂| / ((K + 1) * (1 + t)) *
        Real.exp (-(2 * K + 1) * t) / (2 * K + 1))) = |a₁ * a₂| / ((K + 1) * (2 * K + 1)) *
        ((1 + t) * Real.exp (-t)) by
      rw [← hexp_t t]; field_simp [show 1 + t ≠ 0 by linarith [ht₀.trans ht]]]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h1te (by positivity)
  · let C_l := |a₁ * a₂| * (1 - Real.exp (-(K + 1))) / ((K + 1) * (3 + t₀))
    have hlow := (hbounds t₀ ht₀).2.2 (B := C_l) zero_le_one fun s (hs : t₀ < s ∧ s ≤ t₀ + 1) ↦ by
      have hJ := (paper_inner_props hK1 (ht₀.trans hs.1.le)).2.2 (L := 1) (u := 3 + t₀)
        zero_le_one (by linarith) (by linarith [hs.2])
      rw [mul_one] at hJ; exact (mul_le_mul_of_nonneg_left hJ (by positivity)).trans_eq'
        (by rw [← hexp_s s]; dsimp [C_l]; ring)
    rw [mul_one] at hlow
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlow (sq_nonneg _))
      (sq_nonneg _)).trans' (le_of_eq ?_)
    rw [show (1 + t₀) ^ 2 * (Real.exp (K * t₀) ^ 2 * (C_l * Real.exp (-(2 * K + 1) * t₀) *
        (1 - Real.exp (-(2 * K + 1))) / (2 * K + 1))) = Real.exp (-t₀) * ((1 + t₀) ^ 2 * C_l *
        (1 - Real.exp (-(2 * K + 1))) / (2 * K + 1)) by rw [← hexp_t t₀]; ring]
    dsimp [C_l]; field_simp [hK1.ne', hK2.ne', show 3 + t₀ ≠ 0 by linarith]

/-- **Formalization note (`main.tex` lines 590–594)**: with the paper's `ω₁(t) = 1` and
`ω₂(t) = (1 + t)^2`, when `0 < K` and `a₁, a₂ ≠ 0`:
(a) for all `t₀ ≥ 0`, `integralGainOff ω₁ ω₂ α₁ β₁ α₂ β₂ (karafyllisA21 |a₂|) t₀ = a₂^2 / (K + 1)`
    (strictly exceeding the paper's `(1, 0)` value `a₂^2 / (2(K + 1))` by a factor of `2`, and
    occupying entry `(0, 1)` of `integralGainMatrix` rather than `(1, 0)`);
(b) for sufficiently large `t₀`, `integralGainDiag ω₂ α₂ β₂ α₁ β₁ (karafyllisA21 |a₂|)
    (karafyllisA12 |a₁|) t₀` strictly exceeds `2 * |a₁ * a₂| / ((K + 1) * (2K + 1)) * e^{-t₀}`
    (which omits the growing factor `(1 + t₀)`). -/
theorem karafyllis_paper_matrix_discrepancy {a₁ a₂ K : ℝ} (hK : 0 < K)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) : (∀ t₀ : ℝ, 0 ≤ t₀ →
      integralGainOff (fun _ ↦ 1) (fun t ↦ (1 + t) ^ 2) (fun s ↦ Real.exp (-s))
          (fun s ↦ Real.exp s) (fun s ↦ Real.exp (-K * s)) (fun s ↦ Real.exp (K * s))
          (karafyllisA21 |a₂|) t₀ = a₂ ^ 2 / (K + 1) ∧
        a₂ ^ 2 / (2 * (K + 1)) <
          integralGainOff (fun _ ↦ 1) (fun t ↦ (1 + t) ^ 2) (fun s ↦ Real.exp (-s))
            (fun s ↦ Real.exp s) (fun s ↦ Real.exp (-K * s)) (fun s ↦ Real.exp (K * s))
            (karafyllisA21 |a₂|) t₀) ∧
    (∃ T : ℝ, 0 ≤ T ∧ ∀ t₀ : ℝ, T ≤ t₀ → 2 * |a₁ * a₂| / ((K + 1) * (2 * K + 1)) * Real.exp (-t₀) <
        integralGainDiag (fun t ↦ (1 + t) ^ 2) (fun s ↦ Real.exp (-K * s))
          (fun s ↦ Real.exp (K * s)) (fun s ↦ Real.exp (-s)) (fun s ↦ Real.exp s)
          (karafyllisA21 |a₂|) (karafyllisA12 |a₁|) t₀) := by
  have hK1 : 0 < K + 1 := by linarith
  constructor
  · intro t₀ ht₀; rw [integralGainOff_def]
    let f : ℝ → ℝ := fun t ↦ Real.exp t ^ 2 * ∫ s in Ioi t, Real.exp (-s) *
      ‖karafyllisA21 |a₂| s‖ * Real.exp (K * s) * ∫ p in Ioi s, Real.exp (-p) * Real.exp (-K * p) *
        ‖karafyllisA21 |a₂| p‖ / (1 + p) ^ 2
    have hbdd : BddAbove ((fun t ↦ (1 : ℝ) * f t) '' Ici t₀) := ⟨a₂ ^ 2 / (2 * (K + 1)),
      by rintro _ ⟨t, ht, rfl⟩; simpa only [one_mul] using (paper_off01_props hK (ht₀.trans ht)).1⟩
    have hsup_ge : a₂ ^ 2 / (2 * (K + 1)) ≤ weightedSup (fun _ ↦ 1) f t₀ := by
      by_contra! hlt; let C₀ := a₂ ^ 2 / (2 * (K + 1))
      have hC₀ : 0 < C₀ := div_pos (sq_pos_of_ne_zero ha₂) (by positivity)
      let δ := C₀ - weightedSup (fun _ ↦ 1) f t₀; let ε := min (1 / 2) (δ / (4 * C₀))
      have hε : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr hlt) (by positivity))
      obtain ⟨L, hLpos, hL1', hL2'⟩ := ((eventually_gt_atTop (0 : ℝ)).and
        (((tendsto_exp_neg_mul_atTop_zero hK1).eventually (gt_mem_nhds hε)).and
         ((tendsto_exp_neg_mul_atTop_zero (by norm_num : (0 : ℝ) < 2)).eventually
           (gt_mem_nhds hε)))).exists
      let t := max t₀ (2 * L / ε); have ht0 : 0 ≤ t := ht₀.trans (le_max_left _ _)
      have hmem := mul_apply_le_weightedSup hbdd (le_max_left t₀ (2 * L / ε))
      have h1e : 0 ≤ 1 - ε := by linarith [min_le_left (1 / 2 : ℝ) (δ / (4 * C₀))]
      have hfrac : 1 - ε ≤ (1 + t) / (1 + t + 2 * L) := (le_div_iff₀ (by linarith)).mpr <| by
        have : 2 * L ≤ ε * t := (div_le_iff₀' hε).mp (le_max_right _ _); nlinarith [hε.le, hLpos.le]
      have hp1 := mul_le_mul hfrac (by linarith : 1 - ε ≤ 1 - Real.exp (-(K + 1) * L)) h1e
        (div_nonneg (by linarith) (by linarith))
      have hprod : 1 - 3 * ε ≤ (1 + t) / (1 + t + 2 * L) * (1 - Real.exp (-(K + 1) * L)) *
          (1 - Real.exp (-2 * L)) := (by nlinarith [sq_nonneg ε] :
        1 - 3 * ε ≤ (1 - ε) * (1 - ε) * (1 - ε)).trans (mul_le_mul hp1
          (by linarith : 1 - ε ≤ 1 - Real.exp (-2 * L)) h1e ((mul_nonneg h1e h1e).trans hp1))
      have h3ε : 3 * C₀ * ε ≤ 3 / 4 * δ := (mul_le_mul_of_nonneg_left
        (min_le_right _ _) (by positivity)).trans_eq (by field_simp [hC₀.ne'])
      have hC_le : C₀ * (1 - 3 * ε) ≤ f t := (mul_le_mul_of_nonneg_left hprod hC₀.le).trans
        (by rw [← mul_assoc, ← mul_assoc]; exact (paper_off01_props hK ht0).2 L hLpos.le)
      rw [one_mul] at hmem; dsimp [δ] at h3ε; linarith
    have heq_val : 2 * weightedSup (fun _ ↦ 1) f t₀ = a₂ ^ 2 / (K + 1) := by
      rw [le_antisymm (weightedSup_le fun t ht ↦ by
        simpa only [one_mul] using (paper_off01_props hK (ht₀.trans ht)).1) hsup_ge]
      field_simp [hK1.ne']
    refine ⟨heq_val, heq_val.symm ▸ ?_⟩
    have : 0 < a₂ ^ 2 / (K + 1) := div_pos (sq_pos_of_ne_zero ha₂) hK1
    linarith [show a₂ ^ 2 / (2 * (K + 1)) = (a₂ ^ 2 / (K + 1)) / 2 by field_simp [hK1.ne']]
  · let C := (1 - Real.exp (-(K + 1))) * (1 - Real.exp (-(2 * K + 1)))
    have hC : 0 < C := mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
    refine ⟨1 / C + 1, by positivity, fun t₀ ht₀ ↦ ?_⟩; rw [integralGainDiag_def]
    obtain ⟨hbdd, hlow⟩ := paper_diag11_props (a₁ := a₁) (a₂ := a₂) hK
      (by linarith [show 0 ≤ 1 / C by positivity])
    have hC_gt1 : 1 < C * ((1 + t₀) ^ 2 / (3 + t₀)) := (div_lt_iff₀' hC).mp
      ((by linarith : 1 / C ≤ t₀ - 1).trans_lt ((lt_div_iff₀
        (by linarith [show (0 : ℝ) < 1 / C by positivity])).mpr (by nlinarith)))
    have hcoeff : 0 < |a₁ * a₂| / ((K + 1) * (2 * K + 1)) * Real.exp (-t₀) :=
      mul_pos (div_pos (abs_pos.mpr (mul_ne_zero ha₁ ha₂)) (by positivity)) (Real.exp_pos _)
    exact (lt_of_eq_of_lt (by ring) (mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_left hC_gt1 hcoeff) two_pos)).trans_le
        ((mul_le_mul_of_nonneg_left (hlow.trans (mul_apply_le_weightedSup hbdd (le_rfl : t₀ ≤ t₀)))
          (by norm_num : (0 : ℝ) ≤ 2)).trans_eq' (by dsimp [C]; ring))
end SourceDiscrepancies

/-! ### 6. Repaired Weights, Integral-Gain Admissibility, and Asymptotic Stability -/
section RepairedStability
private lemma weightedSup_exp_decay_props {k : ℕ} {d M : ℝ}
    (hd : 0 ≤ d) (hdk : 0 < d ∨ k = 0) (hM : 0 ≤ M) {ω f : ℝ → ℝ}
    (hnn : ∀ t, 0 ≤ t → 0 ≤ ω t * f t)
    (hle : ∀ t, 0 ≤ t → ω t * f t ≤ M * ((1 + t) ^ k * Real.exp (-d * t))) :
    (∀ t₀ : ℝ, 0 ≤ t₀ → BddAbove ((fun t ↦ ω t * f t) '' Ici t₀)) ∧
      (0 < d → Tendsto (fun t₀ ↦ 2 * weightedSup ω f t₀) atTop (𝓝 0)) := by
  have hpos (hd_pos : 0 < d) : (∀ t₀ : ℝ, 0 ≤ t₀ → BddAbove ((fun t ↦ ω t * f t) '' Ici t₀)) ∧
      Tendsto (fun t₀ ↦ 2 * weightedSup ω f t₀) atTop (𝓝 0) := by
    let m := min 1 (d / (2 * max (k : ℝ) 1)); have hpt (t₀ t : ℝ) (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) :
        ω t * f t ≤ (M * m⁻¹ ^ k) * Real.exp (-(d / 2) * t₀) := by
      have hpow := one_add_pow_le_exp k hd_pos le_rfl (ht₀.trans ht)
      simp only [add_zero, one_pow, one_mul, sub_zero] at hpow
      exact ((hle t (ht₀.trans ht)).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        hpow (Real.exp_pos _).le) hM).trans_eq (by
          rw [mul_assoc (m⁻¹ ^ k), ← Real.exp_add, ← mul_assoc]))).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity))
    exact ⟨fun t₀ ht₀ ↦ ⟨_, by rintro _ ⟨t, ht, rfl⟩; exact hpt t₀ t ht₀ ht⟩,
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa only [mul_zero] using
        ((tendsto_exp_neg_mul_atTop_zero (half_pos hd_pos)).const_mul (M * m⁻¹ ^ k)).const_mul 2)
        (eventually_ge_atTop (0 : ℝ) |>.mono fun t₀ ht₀ ↦ mul_nonneg (by norm_num)
          (weightedSup_nonneg fun t ht ↦ hnn t (ht₀.trans ht)))
        (eventually_ge_atTop (0 : ℝ) |>.mono fun t₀ ht₀ ↦ mul_le_mul_of_nonneg_left
          (weightedSup_le fun t ht ↦ hpt t₀ t ht₀ ht) (by norm_num))⟩
  refine ⟨?_, fun hd_pos ↦ (hpos hd_pos).2⟩
  rcases hdk with hd_pos | rfl
  · exact (hpos hd_pos).1
  · exact fun t₀ ht₀ ↦ ⟨M, by
      rintro _ ⟨t, (ht : t₀ ≤ t), rfl⟩
      have hle' := hle t (ht₀.trans ht); rw [pow_zero, one_mul] at hle'
      exact hle'.trans (mul_le_of_le_one_right hM
        (Real.exp_le_one_iff.mpr (by nlinarith [ht₀.trans ht])))⟩
private lemma repaired_gain_entry_props {r_out r_in M_out M_in d_out d_in : ℝ}
    {k_out k_in p_out p_in : ℕ} {c_out c_in : ℝ → ℝ}
    (hro : 0 < r_out) (hri : 0 < r_in) (hMo : 0 ≤ M_out) (hMi : 0 ≤ M_in)
    (hdo : 0 ≤ d_out) (hdi : 0 ≤ d_in) (hp : p_out ≤ k_out + k_in + p_in)
    (hdk : 0 < d_out + d_in ∨ k_out + k_in + p_in - p_out = 0)
    (hc_out : ContinuousOn c_out (Ici 0)) (hc_in : ContinuousOn c_in (Ici 0))
    (hbo : ∀ s, 0 ≤ s → 0 ≤ c_out s ∧ c_out s ≤ M_out * (1 + s) ^ k_out * Real.exp (-d_out * s))
    (hbi : ∀ p, 0 ≤ p → 0 ≤ c_in p ∧ c_in p ≤ M_in * (1 + p) ^ k_in * Real.exp (-d_in * p)) :
    let αo := fun s ↦ Real.exp (-r_out * s); let βo := fun s ↦ Real.exp (r_out * s)
    let αi := fun s ↦ Real.exp (-r_in * s); let βi := fun s ↦ Real.exp (r_in * s)
    let ωo := fun t ↦ ((1 + t) ^ p_out)⁻¹; let ωi := fun t ↦ ((1 + t) ^ p_in)⁻¹
    let f : ℝ → ℝ := fun t ↦ βo t ^ 2 * ∫ s in Ioi t, αo s * c_out s * βi s *
      ∫ p in Ioi s, αo p * αi p * c_in p / ωi p
    (∀ s : ℝ, 0 ≤ s → IntegrableOn (fun p ↦ αo p * αi p * c_in p / ωi p) (Ioi s) volume) ∧
    (∀ t : ℝ, 0 ≤ t → IntegrableOn (fun s ↦ αo s * c_out s * βi s *
      ∫ p in Ioi s, αo p * αi p * c_in p / ωi p) (Ioi t) volume) ∧
    (∀ t₀ : ℝ, 0 ≤ t₀ → BddAbove ((fun t ↦ ωo t * f t) '' Ici t₀)) ∧
    (0 < d_out + d_in → Tendsto (fun t₀ ↦ 2 * weightedSup ωo f t₀) atTop (𝓝 0)) := by
  intro αo βo αi βi ωo ωi f
  have ⟨hcin, hcout⟩ : 0 < r_out + r_in + d_in ∧ 0 < 2 * r_out + d_out + d_in :=
    ⟨by linarith, by linarith⟩
  have hin (s : ℝ) (hs : 0 ≤ s) := integrableOn_Ioi_of_le_mul_one_add_pow_exp (n := k_in + p_in)
    hcin hMi hs ((((((by fun_prop : Continuous fun p ↦ αo p * αi p).continuousOn).mul hc_in).mul
      (by fun_prop : Continuous fun p : ℝ ↦ (1 + p) ^ p_in).continuousOn).mono
      (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr hs))).aestronglyMeasurable
      measurableSet_Ioi |>.congr (ae_of_all _ fun p ↦ by dsimp [ωi]; rw [div_inv_eq_mul]) :
      AEStronglyMeasurable (fun p ↦ αo p * αi p * c_in p / ωi p) (volume.restrict (Ioi s)))
    fun p hp ↦ by
      obtain ⟨_, hbp⟩ := hbi p (hs.trans hp); have : 0 ≤ 1 + p := by linarith [hs.trans hp]
      dsimp [αo, αi, ωi]; rw [div_inv_eq_mul]
      refine ⟨by positivity, (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbp
        (by positivity)) (pow_nonneg this p_in)).trans_eq ?_⟩
      rw [show Real.exp (-r_out * p) * Real.exp (-r_in * p) * (M_in * (1 + p) ^ k_in *
          Real.exp (-d_in * p)) * (1 + p) ^ p_in = M_in * (1 + p) ^ (k_in + p_in) *
          (Real.exp (-r_out * p) * Real.exp (-r_in * p) * Real.exp (-d_in * p)) by
          rw [pow_add]; ring, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
  let C_in := M_in * ((min 1 ((r_out + r_in + d_in) /
    (2 * max ((k_in + p_in : ℕ) : ℝ) 1)))⁻¹ ^ (k_in + p_in) * ((r_out + r_in + d_in) / 2)⁻¹)
  have hin_nn (s : ℝ) (hs : 0 ≤ s) : 0 ≤ ∫ p in Ioi s, αo p * αi p * c_in p / ωi p :=
    setIntegral_nonneg measurableSet_Ioi fun p (hp : s < p) ↦ by
      have := (hbi p (hs.trans hp.le)).1; have : 0 ≤ 1 + p := by linarith [hs.trans hp.le]
      dsimp [αo, αi, ωi]; rw [div_inv_eq_mul]; positivity
  have hout (t : ℝ) (ht : 0 ≤ t) := integrableOn_Ioi_of_le_mul_one_add_pow_exp
    (f := fun s ↦ αo s * c_out s * βi s * ∫ p in Ioi s, αo p * αi p * c_in p / ωi p)
    (A := M_out * C_in) (n := k_out + k_in + p_in) hcout (by dsimp [C_in]; positivity) ht
    ((((((by fun_prop : Continuous αo).continuousOn.mul hc_out).mul
      (by fun_prop : Continuous βi).continuousOn).mul
      (continuousOn_setIntegral_Ioi (hin 0 le_rfl).1)).mono
      (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr ht))).aestronglyMeasurable measurableSet_Ioi)
    fun s hs ↦ by
      have hs0 := ht.trans hs; obtain ⟨_, hbo'⟩ := hbo s hs0; have := hin_nn s hs0
      dsimp [αo, βi]
      refine ⟨by positivity, (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbo'
        (by positivity)) (Real.exp_pos _).le) (hin s hs0).2 (hin_nn s hs0)
        (by positivity)).trans_eq ?_⟩
      rw [show Real.exp (-r_out * s) * (M_out * (1 + s) ^ k_out * Real.exp (-d_out * s)) *
          Real.exp (r_in * s) * (C_in * (1 + s) ^ (k_in + p_in) *
          Real.exp (-(r_out + r_in + d_in) * s)) =
          M_out * C_in * (1 + s) ^ (k_out + k_in + p_in) *
          (Real.exp (-r_out * s) * Real.exp (-d_out * s) * Real.exp (r_in * s) *
          Real.exp (-(r_out + r_in + d_in) * s)) by
          dsimp [C_in]; rw [add_assoc, pow_add]; ring,
        ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 2; ring
  let M_tot := M_out * C_in * ((min 1 ((2 * r_out + d_out + d_in) /
    (2 * max ((k_out + k_in + p_in : ℕ) : ℝ) 1)))⁻¹ ^ (k_out + k_in + p_in) *
    ((2 * r_out + d_out + d_in) / 2)⁻¹)
  refine ⟨fun s hs ↦ (hin s hs).1, fun t ht ↦ (hout t ht).1,
    weightedSup_exp_decay_props (M := M_tot) (ω := ωo) (f := f) (add_nonneg hdo hdi) hdk
      (by dsimp [M_tot, C_in]; positivity)
      (fun t ht ↦ mul_nonneg (by dsimp [ωo]; positivity) (mul_nonneg (sq_nonneg _)
        (setIntegral_nonneg measurableSet_Ioi fun s (hs : t < s) ↦ by
          have := (hbo s (ht.trans hs.le)).1; have := hin_nn s (ht.trans hs.le); positivity)))
      (fun t ht ↦ by
        dsimp [f, ωo]; rw [← mul_assoc]
        refine (mul_le_mul_of_nonneg_left (hout t ht).2 (by positivity)).trans_eq ?_; dsimp [βo]
        rw [show ((1 + t) ^ p_out)⁻¹ * Real.exp (r_out * t) ^ 2 * (M_tot *
            (1 + t) ^ (k_out + k_in + p_in) * Real.exp (-(2 * r_out + d_out + d_in) * t)) =
          M_tot * (((1 + t) ^ (k_out + k_in + p_in) * ((1 + t) ^ p_out)⁻¹) *
            (Real.exp (r_out * t) ^ 2 * Real.exp (-(2 * r_out + d_out + d_in) * t))) by ring,
          ← pow_sub₀ (1 + t) (by linarith) hp, ← Real.exp_nat_mul, ← Real.exp_add]; congr 3; ring)⟩
private lemma integrableOn_repaired_tail {a₁ a₂ K C t₀ t : ℝ} (hK : 0 < K) (hC : 0 ≤ C)
    (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) {g₁ g₂ : ℝ → ℝ}
    (hg₁_c : ContinuousOn g₁ (Ici t₀)) (hg₂_c : ContinuousOn g₂ (Ici t₀))
    (hg₁_le : ∀ s, t₀ ≤ s → |g₁ s| ≤ C * (1 + s) ^ 3)
    (hg₂_le : ∀ s, t₀ ≤ s → |g₂ s| ≤ C * (1 + s) ^ 3) :
    IntegrableOn (fun s ↦ Real.exp (-s) * Real.exp (-K * s) *
      (‖karafyllisA12 |a₁| s‖ * g₁ s + ‖karafyllisA21 |a₂| s‖ * g₂ s)) (Ioi t) volume := by
  have hsm : AEStronglyMeasurable (fun s ↦ Real.exp (-s) * Real.exp (-K * s) *
      (‖karafyllisA12 |a₁| s‖ * g₁ s + ‖karafyllisA21 |a₂| s‖ * g₂ s)) (volume.restrict (Ioi t)) :=
    ((((by fun_prop : Continuous fun s ↦ Real.exp (-s) * Real.exp (-K * s)).continuousOn).mul
      (((continuous_karafyllisA12 |a₁|).norm.continuousOn.mul hg₁_c).add
        ((continuous_karafyllisA21 |a₂|).norm.continuousOn.mul hg₂_c))).mono
      (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr ht))).aestronglyMeasurable measurableSet_Ioi
  refine (integrableOn_Ioi_of_norm_le_mul_one_add_pow_exp (n := 4) (by linarith : 0 < K + 1)
    (by positivity : 0 ≤ (|a₁| + |a₂|) * C) (ht₀.trans ht) hsm fun s hs ↦ ?_).1
  have hts := ht.trans hs; have hs0 := ht₀.trans hts
  rw [show Real.exp (-s) * Real.exp (-K * s) = Real.exp (-(K + 1) * s) by
      rw [← Real.exp_add]; congr 1; ring, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _), norm_karafyllisA12, norm_karafyllisA21 hs0]; simp only [abs_abs]
  have ht1 : |(|a₁| * Real.exp (-s)) * g₁ s| ≤ |a₁| * C * (1 + s) ^ 4 := by
    rw [abs_mul, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (mul_le_of_le_one_right (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (by linarith)))
      ((hg₁_le s hts).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith) (by decide) : (1 + s) ^ 3 ≤ (1 + s) ^ 4) hC))
      (abs_nonneg _) (abs_nonneg _)).trans_eq (by ring)
  have ht2 : |(|a₂| * (1 + s)) * g₂ s| ≤ |a₂| * C * (1 + s) ^ 4 := by
    rw [abs_mul, abs_mul, abs_abs, abs_of_nonneg (show 0 ≤ 1 + s by linarith)]
    exact (mul_le_mul_of_nonneg_left (hg₂_le s hts) (by positivity)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ht1 ht2))
    (Real.exp_pos _).le).trans_eq (by ring)
private lemma isAdmissibleWeight_inv_one_add_pow (p : ℕ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    IsAdmissibleWeight t₀ (fun t ↦ ((1 + t) ^ p)⁻¹) :=
  ⟨ContinuousOn.inv₀ (by fun_prop : Continuous fun t : ℝ ↦ (1 + t) ^ p).continuousOn
    fun r hr ↦ pow_ne_zero p (by linarith [ht₀.trans hr]),
   fun r hr ↦ inv_pos.mpr (pow_pos (by linarith [ht₀.trans hr]) p)⟩
private lemma karafyllis_repaired_gain_limits (a₁ a₂ : ℝ) {K : ℝ} (hK : 0 < K) :
    (∀ t₀ : ℝ, 0 ≤ t₀ → IsIntegralGainAdmissible (fun s ↦ 1 + s) (fun s ↦ 1 + s)
      (fun t ↦ ((1 + t) ^ 3)⁻¹) (fun t ↦ (1 + t)⁻¹) (fun s ↦ Real.exp (-s)) (fun s ↦ Real.exp s)
      (fun s ↦ Real.exp (-s)) (fun s ↦ Real.exp (-K * s)) (fun s ↦ Real.exp (K * s))
      (fun s ↦ Real.exp (-K * s)) (karafyllisA12 |a₁|) (karafyllisA21 |a₂|) t₀) ∧
    ∃ c₀₁ : ℝ, 0 ≤ c₀₁ ∧ Tendsto (integralGainMatrix (fun t ↦ ((1 + t) ^ 3)⁻¹) (fun t ↦ (1 + t)⁻¹)
        (fun s ↦ Real.exp (-s)) (fun s ↦ Real.exp s) (fun s ↦ Real.exp (-K * s))
        (fun s ↦ Real.exp (K * s)) (karafyllisA12 |a₁|) (karafyllisA21 |a₂|))
        atTop (𝓝 (mat2x2 0 c₀₁ 0 0)) := by
  let q : ℝ → ℝ := fun s ↦ 1 + s
  let ω₁ : ℝ → ℝ := fun t ↦ ((1 + t) ^ 3)⁻¹; let ω₂ : ℝ → ℝ := fun t ↦ (1 + t)⁻¹
  let α₁ : ℝ → ℝ := fun s ↦ Real.exp (-s); let β₁ : ℝ → ℝ := fun s ↦ Real.exp s
  let α₂ : ℝ → ℝ := fun s ↦ Real.exp (-K * s); let β₂ : ℝ → ℝ := fun s ↦ Real.exp (K * s)
  let A₁₂ := karafyllisA12 |a₁|; let A₂₁ := karafyllisA21 |a₂|
  have h12_c := (continuous_karafyllisA12 |a₁|).norm.continuousOn (s := Ici 0)
  have h21_c := (continuous_karafyllisA21 |a₂|).norm.continuousOn (s := Ici 0)
  have h12_b (s : ℝ) (_ : 0 ≤ s) : 0 ≤ ‖A₁₂ s‖ ∧ ‖A₁₂ s‖ ≤ |a₁| * (1 + s) ^ 0 * Real.exp (-1 * s) :=
    ⟨norm_nonneg _, le_of_eq (by rw [norm_karafyllisA12, abs_abs, pow_zero, mul_one, neg_one_mul])⟩
  have h21_b (s : ℝ) (hs : 0 ≤ s) :
      0 ≤ ‖A₂₁ s‖ ∧ ‖A₂₁ s‖ ≤ |a₂| * (1 + s) ^ 1 * Real.exp (-(0 : ℝ) * s) :=
    ⟨norm_nonneg _, le_of_eq (by simp [A₂₁, norm_karafyllisA21 hs])⟩
  obtain ⟨hin12, hout00, hbdd00, hlim00⟩ := repaired_gain_entry_props zero_lt_one hK
    (abs_nonneg a₂) (abs_nonneg a₁) le_rfl zero_le_one (by decide) (Or.inl (by norm_num))
    h21_c h12_c h21_b h12_b (k_out := 1) (k_in := 0) (p_out := 3) (p_in := 3)
  obtain ⟨hin21, hout01, hbdd01, _⟩ := repaired_gain_entry_props zero_lt_one hK
    (abs_nonneg a₂) (abs_nonneg a₂) le_rfl le_rfl (by decide) (Or.inr rfl)
    h21_c h21_c h21_b h21_b (k_out := 1) (k_in := 1) (p_out := 3) (p_in := 1)
  obtain ⟨_, hout10, hbdd10, hlim10⟩ := repaired_gain_entry_props hK zero_lt_one
    (abs_nonneg a₁) (abs_nonneg a₁) zero_le_one zero_le_one (by decide) (Or.inl (by norm_num))
    h12_c h12_c h12_b h12_b (k_out := 0) (k_in := 0) (p_out := 1) (p_in := 3)
  obtain ⟨_, hout11, hbdd11, hlim11⟩ := repaired_gain_entry_props hK zero_lt_one
    (abs_nonneg a₁) (abs_nonneg a₂) zero_le_one le_rfl (by decide) (Or.inl (by norm_num))
    h12_c h21_c h12_b h21_b (k_out := 0) (k_in := 1) (p_out := 1) (p_in := 1)
  have hω₁_adm := fun {t₀ : ℝ} (ht₀ : 0 ≤ t₀) ↦ isAdmissibleWeight_inv_one_add_pow 3 ht₀
  have hω₂_adm {t₀ : ℝ} (ht₀ : 0 ≤ t₀) : IsAdmissibleWeight t₀ ω₂ := by
    simpa only [ω₂, pow_one] using isAdmissibleWeight_inv_one_add_pow 1 ht₀
  have hadm (t₀ : ℝ) (ht₀ : 0 ≤ t₀) :
      IsIntegralGainAdmissible q q ω₁ ω₂ α₁ β₁ α₁ α₂ β₂ α₂ A₁₂ A₂₁ t₀ := by
    have hg1_bdd : BddAbove ((fun t ↦ ω₁ t * gWeight q α₁ β₁ t) '' Ici t₀) := ⟨1, by
      rintro _ ⟨t, ht, rfl⟩; dsimp only [q, ω₁, α₁, β₁]
      rw [(karafyllis_phiWeight_eq hK (ht₀.trans ht)).2.1, inv_mul_eq_div,
        div_le_one (pow_pos (by linarith [ht₀.trans ht]) 3)]; nlinarith [sq_nonneg t, ht₀.trans ht]⟩
    have hg2_bdd : BddAbove ((fun t ↦ ω₂ t * gWeight q α₂ β₂ t) '' Ici t₀) :=
      ⟨1 / (2 * K) + 1 / (4 * K ^ 2), by
        rintro _ ⟨t, ht, rfl⟩; dsimp only [q, ω₂, α₂, β₂]
        rw [(karafyllis_phiWeight_eq hK (ht₀.trans ht)).2.2.2, inv_mul_eq_div,
          div_le_iff₀ (by linarith [ht₀.trans ht] : 0 < 1 + t)]
        field_simp [hK.ne']; nlinarith [ht₀.trans ht]⟩
    have htail17 (t : ℝ) (ht : t₀ ≤ t) : IntegrableOn (fun s ↦ α₁ s * α₂ s * (‖A₁₂ s‖ *
        hDiag₁ q q ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s +
        ‖A₂₁ s‖ * hDiag₂ q q ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s)) (Ioi t) volume := by
      let P := integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀
      let g₁ := weightedSup ω₁ (gWeight q α₁ β₁) t₀; let g₂ := weightedSup ω₂ (gWeight q α₂ β₂) t₀
      let c₁₁ := ((1 - P 1 1) * g₁ + P 0 1 * g₂) / (1 - P.trace + P.det)
      let c₂₂ := (P 1 0 * g₁ + (1 - P 0 0) * g₂) / (1 - P.trace + P.det)
      refine integrableOn_repaired_tail (C := |c₁₁| + |c₂₂|) hK (by positivity) ht₀ ht
        (continuousOn_hDiag₁ q q ω₁ ω₂ α₁ β₁ α₂ β₂ _ _ (hω₁_adm ht₀))
        (continuousOn_hDiag₂ q q ω₁ ω₂ α₁ β₁ α₂ β₂ _ _ (hω₂_adm ht₀)) (fun s hs ↦ by
          have hs1 : 0 ≤ 1 + s := by linarith [ht₀.trans hs]
          rw [hDiag₁_def]; dsimp only [ω₁]; simp only [div_inv_eq_mul]
          rw [show ((1 - P 1 1) * (g₁ * (1 + s) ^ 3) + P 0 1 * (g₂ * (1 + s) ^ 3)) /
              (1 - P.trace + P.det) = c₁₁ * (1 + s) ^ 3 by dsimp [c₁₁]; ring,
            abs_mul, abs_of_nonneg (pow_nonneg hs1 3)]
          exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg c₂₂]) (pow_nonneg hs1 3))
        (fun s hs ↦ by
          have hs1 : 0 ≤ 1 + s := by linarith [ht₀.trans hs]
          rw [hDiag₂_def]; dsimp only [ω₂]; simp only [div_inv_eq_mul]
          rw [show (P 1 0 * (g₁ * (1 + s)) + (1 - P 0 0) * (g₂ * (1 + s))) /
              (1 - P.trace + P.det) = c₂₂ * (1 + s) by dsimp [c₂₂]; ring,
            abs_mul, abs_of_nonneg hs1]
          have : 1 + s ≤ (1 + s) ^ 3 := by nlinarith [sq_nonneg s, ht₀.trans hs]
          nlinarith [abs_nonneg c₁₁, abs_nonneg c₂₂])
    have h1_int (t : ℝ) (ht : t₀ ≤ t) :
        IntegrableOn (fun s ↦ (1 + s) * Real.exp (-s) ^ 2) (Ioi t) volume := by
      simpa [neg_one_mul] using (one_add_mul_exp_neg_sq_integral zero_lt_one (ht₀.trans ht)).1
    exact ⟨h1_int, fun t ht ↦ (one_add_mul_exp_neg_sq_integral hK (ht₀.trans ht)).1,
      h1_int, fun t ht ↦ (one_add_mul_exp_neg_sq_integral hK (ht₀.trans ht)).1, hg1_bdd, hg2_bdd,
      fun s hs ↦ by simpa only [ω₁, α₁, α₂, neg_one_mul] using hin12 s (ht₀.trans hs),
      fun s hs ↦ by simpa only [ω₂, α₁, α₂, neg_one_mul, pow_one] using hin21 s (ht₀.trans hs),
      fun t ht ↦ by simpa only [ω₁, α₁, α₂, β₂, neg_one_mul] using hout00 t (ht₀.trans ht),
      fun t ht ↦ by
        simpa only [ω₂, α₁, α₂, β₂, neg_one_mul, pow_one] using hout01 t (ht₀.trans ht),
      fun t ht ↦ by
        simpa only [ω₁, α₁, β₁, α₂, one_mul, neg_one_mul] using hout10 t (ht₀.trans ht),
      fun t ht ↦ by
        simpa only [ω₂, α₁, β₁, α₂, one_mul, neg_one_mul, pow_one] using hout11 t (ht₀.trans ht),
      by simpa only [ω₁, α₁, β₁, α₂, β₂, neg_one_mul, one_mul] using hbdd00 t₀ ht₀,
      by simpa only [ω₁, ω₂, α₁, β₁, α₂, β₂, neg_one_mul, one_mul, pow_one] using hbdd01 t₀ ht₀,
      by simpa only [ω₁, ω₂, α₁, β₁, α₂, β₂, neg_one_mul, one_mul, pow_one] using hbdd10 t₀ ht₀,
      by simpa only [ω₂, α₁, β₁, α₂, β₂, neg_one_mul, one_mul, pow_one] using hbdd11 t₀ ht₀,
      htail17⟩
  let g01 : Ici (0 : ℝ) → ℝ := fun t ↦ integralGainOff ω₁ ω₂ α₁ β₁ α₂ β₂ A₂₁ t.1
  have hg01_nn (t : Ici (0 : ℝ)) : 0 ≤ g01 t := integralGainOff_nonneg
    (fun r hr ↦ ((hω₁_adm t.2).2 r hr).le) (fun r hr ↦ ((hω₂_adm t.2).2 r hr).le)
    (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity)
    (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity)
  have hg01_anti : Antitone g01 := fun t₁ t₂ ht ↦ by
    dsimp [g01]; rw [integralGainOff_def, integralGainOff_def]
    refine mul_le_mul_of_nonneg_left (weightedSup_antitone ht ?_) (by norm_num)
    simpa only [ω₁, ω₂, α₁, β₁, α₂, β₂, neg_one_mul, one_mul, pow_one] using hbdd01 t₁.1 t₁.2
  have hlim01 : Tendsto (fun t₀ ↦ integralGainOff ω₁ ω₂ α₁ β₁ α₂ β₂ A₂₁ t₀)
      atTop (𝓝 (⨅ t : Ici (0 : ℝ), g01 t)) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_atTop_ciInf hg01_anti
      ⟨0, by rintro _ ⟨t, rfl⟩; exact hg01_nn t⟩) ε hε
    exact ⟨N.1, fun t ht ↦ hN ⟨t, N.2.trans ht⟩ ht⟩
  refine ⟨hadm, _, le_ciInf hg01_nn, tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_⟩
  revert i j; rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [integralGainMatrix_def, integralGainDiag_def, integralGainOff_def,
    mat2x2_apply_zero_zero, mat2x2_apply_zero_one, mat2x2_apply_one_zero, mat2x2_apply_one_one]
  exact ⟨⟨by simpa [ω₁, α₁, β₁, α₂, β₂] using hlim00 (by norm_num),
    by simpa only [integralGainOff_def] using hlim01⟩,
   ⟨by simpa [ω₁, ω₂, α₁, β₁, α₂, β₂] using hlim10 (by norm_num),
    by simpa [ω₂, α₁, β₁, α₂, β₂] using hlim11 (by norm_num)⟩⟩

/-- With repaired weights `ω₁(t) = ((1 + t)^3)⁻¹`, `ω₂(t) = (1 + t)⁻¹`, and `q(s) = 1 + s`,
the Karafyllis–Tsinias comparison system satisfies `IsIntegralGainAdmissible` at every
`t₀ ≥ 0`. -/
theorem karafyllis_repaired_admissible (a₁ a₂ : ℝ) {K : ℝ} (hK : 0 < K) :
    ∀ t₀ : ℝ, 0 ≤ t₀ → IsIntegralGainAdmissible (fun s ↦ 1 + s) (fun s ↦ 1 + s)
      (fun t ↦ ((1 + t) ^ 3)⁻¹) (fun t ↦ (1 + t)⁻¹) (fun s ↦ Real.exp (-s)) (fun s ↦ Real.exp s)
      (fun s ↦ Real.exp (-s)) (fun s ↦ Real.exp (-K * s)) (fun s ↦ Real.exp (K * s))
      (fun s ↦ Real.exp (-K * s)) (karafyllisA12 |a₁|) (karafyllisA21 |a₂|) t₀ :=
  (karafyllis_repaired_gain_limits a₁ a₂ hK).1

/-- The comparison system `\eqref{comparison-systems-for-Karafyllis-ex}` is globally
asymptotically stable on `[0, ∞)` for all `a₁, a₂ : ℝ` and `0 < K`. -/
theorem karafyllis_comparison_asymptoticallyStable (a₁ a₂ : ℝ) {K : ℝ} (hK : 0 < K) :
    IsAsymptoticallyStableSystem 0 (karafyllisComparisonBlockOp a₁ a₂ K) := by
  let q : ℝ → ℝ := fun s ↦ 1 + s
  let ω₁ : ℝ → ℝ := fun t ↦ ((1 + t) ^ 3)⁻¹; let ω₂ : ℝ → ℝ := fun t ↦ (1 + t)⁻¹
  let α₁ : ℝ → ℝ := fun s ↦ Real.exp (-s); let β₁ : ℝ → ℝ := fun s ↦ Real.exp s
  let α₂ : ℝ → ℝ := fun s ↦ Real.exp (-K * s); let β₂ : ℝ → ℝ := fun s ↦ Real.exp (K * s)
  obtain ⟨hadm_ge, c₀₁, hc₀₁, htend⟩ := karafyllis_repaired_gain_limits a₁ a₂ hK
  have hρ_lim : Matrix.perronRoot (mat2x2 0 c₀₁ 0 0) < 1 := by
    rw [perronRoot_fin_two_eq_trace_of_det_eq_zero (by rw [mat2x2_nonneg_iff]; exact
      ⟨le_rfl, hc₀₁, le_rfl, le_rfl⟩) (by simp [Matrix.det_fin_two])]; simp [Matrix.trace_fin_two]
  have hq_adm : IsAdmissibleWeight 0 q :=
    ⟨(by fun_prop : Continuous fun s : ℝ ↦ 1 + s).continuousOn, fun t ht ↦ by dsimp [q]; linarith⟩
  have hω₁_adm := isAdmissibleWeight_inv_one_add_pow 3 (le_rfl : (0 : ℝ) ≤ 0)
  have hω₂_adm : IsAdmissibleWeight 0 ω₂ := by
    simpa only [ω₂, pow_one] using isAdmissibleWeight_inv_one_add_pow 1 (le_rfl : (0 : ℝ) ≤ 0)
  have hφ_ge (t : ℝ) (ht : 0 ≤ t) : min (3 / 4) ((2 * K + 1) / (4 * K ^ 2)) ≤
      min (phiWeight q β₁ α₁ t) (phiWeight q β₂ α₂ t) := by
    obtain ⟨h1, _, h2, _⟩ := karafyllis_phiWeight_eq hK ht; dsimp [q, α₁, β₁, α₂, β₂]; rw [h1, h2]
    exact min_le_min (by linarith) (by linarith [div_nonneg ht (by positivity : 0 ≤ 2 * K)])
  have htail_int (t : ℝ) (ht : 0 ≤ t) :
      IntegrableOn (fun s ↦ α₁ s * α₂ s * corollaryWeight q q ω₁ ω₂ α₁ β₁ α₂ β₂ 0 s *
        (‖karafyllisA12 |a₁| s‖ + ‖karafyllisA21 |a₂| s‖)) (Ioi t) volume := by
    let g₁ := weightedSup ω₁ (gWeight q α₁ β₁) 0; let g₂ := weightedSup ω₂ (gWeight q α₂ β₂) 0
    have hg1 : 0 ≤ g₁ := weightedSup_nonneg fun r hr ↦ mul_nonneg (hω₁_adm.2 r hr).le
      (by dsimp [q, α₁, β₁]; rw [(karafyllis_phiWeight_eq hK hr).2.1]; positivity)
    have hg2 : 0 ≤ g₂ := weightedSup_nonneg fun r hr ↦ mul_nonneg (hω₂_adm.2 r hr).le
      (by dsimp [q, α₂, β₂]; rw [(karafyllis_phiWeight_eq hK hr).2.2.2]; positivity)
    have hinv {ω : ℝ → ℝ} (hω : IsAdmissibleWeight 0 ω) {c : ℝ} :
        ContinuousOn (fun s ↦ c / ω s) (Ici 0) :=
      continuousOn_const.div hω.1 fun r hr ↦ (hω.2 r hr).ne'
    have hcw_c : ContinuousOn (corollaryWeight q q ω₁ ω₂ α₁ β₁ α₂ β₂ 0) (Ici 0) :=
      (((hinv hω₁_adm).add (hinv hω₂_adm)).add (hinv hω₂_adm)).add (hinv hω₁_adm)
    have hcw_le (s : ℝ) (hs : 0 ≤ s) :
        |corollaryWeight q q ω₁ ω₂ α₁ β₁ α₂ β₂ 0 s| ≤ 2 * (g₁ + g₂) * (1 + s) ^ 3 := by
      rw [corollaryWeight_def]; dsimp only [ω₁, ω₂, g₁, g₂]; simp only [div_inv_eq_mul]
      have h1s3 : 1 + s ≤ (1 + s) ^ 3 := by nlinarith [sq_nonneg s]
      rw [abs_of_nonneg (by positivity)]; nlinarith
    exact (integrableOn_repaired_tail (a₁ := a₁) (a₂ := a₂) (C := 2 * (g₁ + g₂)) hK
      (by positivity) le_rfl ht hcw_c hcw_c hcw_le hcw_le).congr_fun
      (fun s _ ↦ by dsimp [α₁, α₂]; ring) measurableSet_Ioi
  have hconv_top : Tendsto (fun t ↦ min (phiWeight q β₁ α₁ t) (phiWeight q β₂ α₂ t)) atTop atTop :=
    Filter.tendsto_atTop.mpr fun b ↦ (eventually_ge_atTop (max 0 (max (2 * b) (2 * K * b)))).mono
      fun t ht ↦ by
        obtain ⟨h1, _, h2, _⟩ := karafyllis_phiWeight_eq hK ((le_max_left _ _).trans ht)
        have h2t : 2 * K * b ≤ t := (le_max_right _ _).trans ((le_max_right (0 : ℝ) _).trans ht)
        have hdiv : b ≤ t / (2 * K) := (le_div_iff₀ (by positivity : 0 < 2 * K)).mpr (by linarith)
        dsimp [q, α₁, β₁, α₂, β₂]; rw [h1, h2]; exact le_min
          (by linarith [(le_max_left _ _).trans ((le_max_right (0 : ℝ) _).trans ht)])
          (by linarith [show 0 ≤ (2 * K + 1) / (4 * K ^ 2) by positivity])
  exact corollary_asymptotic_stability_of_tendsto (isWazewskiSystem_const_smul_id (-1))
    (isWazewskiSystem_const_smul_id (-K))
    (ContinuousOn.isLocBochnerIntegrableFrom (continuous_karafyllisA12 |a₁|).continuousOn)
    (ContinuousOn.isLocBochnerIntegrableFrom (continuous_karafyllisA21 |a₂|).continuousOn)
    (ae_isConePositive_karafyllisA12 a₁) (ae_isConePositive_karafyllisA21 a₂)
    isDecoupledEvolutionBound_karafyllisA11 (isDecoupledEvolutionBound_karafyllisA22 K)
    hq_adm hq_adm hω₁_adm hω₂_adm le_rfl hadm_ge htend hρ_lim (lt_min (by norm_num) (by positivity))
    hφ_ge htail_int (Or.inl hconv_top)
private lemma norm_abs_withLp (x₀ : WithLp 2 (ℝ × ℝ)) :
    ‖WithLp.toLp 2 (|x₀.fst|, |x₀.snd|)‖ = ‖x₀‖ :=
  (pow_left_inj₀ (norm_nonneg _) (norm_nonneg x₀) two_ne_zero).mp (by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs])

/-- **Repaired Example 1 (Section IV, `main.tex` lines 575, 604–606)**: the Karafyllis–Tsinias
system `\eqref{Ex-of-Karafylis}` is globally asymptotically stable on `[0, ∞)` for **all**
`a₁, a₂ : ℝ` and `0 < K`, completely removing `\eqref{condition-of-Karafylis}`. -/
theorem karafyllis_asymptoticallyStable (a₁ a₂ : ℝ) {K : ℝ} (hK : 0 < K) :
    IsAsymptoticallyStableSystem 0 (karafyllisBlockOp a₁ a₂ K) := by
  obtain ⟨hs, ha⟩ := karafyllis_comparison_asymptoticallyStable a₁ a₂ hK
  refine ⟨fun ε hε t₀ ht₀ ↦ ?_, fun t₀ ht₀ ↦ ?_⟩
  · obtain ⟨δ, hδ, h⟩ := hs ε hε t₀ ht₀
    exact ⟨δ, hδ, fun x₀ _ t ht ↦ (norm_trajFrom_karafyllis_le_comparison hK ht₀ ht
      (y₀ := WithLp.toLp 2 (|x₀.fst|, |x₀.snd|)) le_rfl le_rfl).trans_lt
      (h _ (by rwa [norm_abs_withLp]) t ht)⟩
  · obtain ⟨η, hη, h⟩ := ha t₀ ht₀
    exact ⟨η, hη, fun x₀ _ ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h _ (by rwa [norm_abs_withLp])) (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_ge_atTop t₀ |>.mono fun t ht ↦ norm_trajFrom_karafyllis_le_comparison hK ht₀ ht
        (y₀ := WithLp.toLp 2 (|x₀.fst|, |x₀.snd|)) le_rfl le_rfl)⟩
end RepairedStability

/-! ### 7. Non-Uniformity of Stability (`main.tex` lines 571, 604) -/
section NonUniformity
/-- When `0 < K` and `a₂ ≠ 0`, the Karafyllis–Tsinias system `\eqref{Ex-of-Karafylis}` is **not**
uniformly stable on `[0, ∞)`: for any `δ > 0`, choosing `x₀ = (δ / 2, 0)` and sufficiently large
`t₀ ≥ 0` forces `‖trajFrom (karafyllisBlockOp a₁ a₂ K) t₀ x₀ (t₀ + 1)‖ ≥ 1`. -/
theorem karafyllis_not_uniformlyStable {a₁ a₂ K : ℝ} (hK : 0 < K) (ha₂ : a₂ ≠ 0) :
    ¬ IsUniformlyStableSystem 0 (karafyllisBlockOp a₁ a₂ K) := by
  intro hunif; obtain ⟨δ, hδ, hstab⟩ := hunif 1 zero_lt_one
  let x₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (δ / 2, 0)
  have hx₀_lt : ‖x₀‖ < δ := lt_of_pow_lt_pow_left₀ 2 hδ.le (by
    rw [WithLp.prod_norm_sq_eq_of_L2]; change ‖δ / 2‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 < δ ^ 2
    rw [norm_zero, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]; nlinarith)
  have hc : 0 < |a₂| * Real.exp (-K) * (Real.exp (-1) * (δ / 4)) := by positivity
  obtain ⟨t₀, ht₀, hcond1, hcond2⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (((by simpa only [mul_zero, neg_one_mul] using
        (tendsto_exp_neg_mul_atTop_zero zero_lt_one).const_mul |a₁| :
      Tendsto (fun t₀ : ℝ ↦ |a₁| * Real.exp (-t₀)) atTop (𝓝 0)).eventually
        (gt_mem_nhds (by positivity : (0 : ℝ) < Real.exp (-1) * (δ / 4)))).and
      ((Tendsto.const_mul_atTop hc (tendsto_atTop_add_const_left atTop 1 tendsto_id)).eventually
        (eventually_ge_atTop 1)))).exists
  dsimp only [id_eq] at hcond2; let x := trajFrom (karafyllisBlockOp a₁ a₂ K) t₀ x₀
  have hx_lt1 : ∀ s ∈ Icc t₀ (t₀ + 1), ‖x s‖ < 1 := fun s hs ↦ hstab t₀ ht₀ x₀ hx₀_lt s hs.1
  have hx_c : ContinuousOn x (Icc t₀ (t₀ + 1)) := continuousOn_traj_karafyllis x₀
  have hfst_c := (WithLp.continuous_fst (p := 2) (α := ℝ) (β := ℝ)).comp_continuousOn hx_c
  have hsnd_c := (WithLp.continuous_snd (p := 2) (α := ℝ) (β := ℝ)).comp_continuousOn hx_c
  have hx₁_ge (r : ℝ) (hr : r ∈ Icc t₀ (t₀ + 1)) : Real.exp (-1) * (δ / 4) ≤ (x r).fst := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
      (show ContinuousOn (fun s ↦ Real.exp s * (x s).fst) (Icc t₀ r) from
        (Real.continuous_exp.continuousOn.mul hfst_c).mono (Icc_subset_Icc_right hr.2))
      (fun s hs ↦ ((Real.hasDerivAt_exp s).mul (hasDerivAt_karafyllis_coords hs.1 x₀).1).congr_deriv
        (by linear_combination a₁ * (x s).snd * (by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] : Real.exp s * Real.exp (-s) = 1)))
      ((show ContinuousOn (fun s ↦ a₁ * (x s).snd) (Icc t₀ r) from
        ((continuousOn_const (c := a₁)).mul hsnd_c).mono
          (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1)
    have hnorm_int : ‖∫ s in t₀..r, a₁ * (x s).snd‖ ≤ |a₁| := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_).trans
        ((mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (sub_nonneg.mpr hr.1)]; linarith [hr.2] :
          |r - t₀| ≤ 1) (abs_nonneg _)).trans_eq (mul_one _))
      rw [uIoc_of_le hr.1] at hs; rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (by simpa [Real.norm_eq_abs] using
        ((WithLp.norm_snd_le (p := 2) (α := ℝ) (x s)).trans_lt
          (hx_lt1 s ⟨hs.1.le, hs.2.trans hr.2⟩)).le)
    rw [Real.norm_eq_abs] at hnorm_int; rw [show (x t₀).fst = δ / 2 by simp [x, x₀]] at hftc
    have hmul := (mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hnorm_int).1] :
      Real.exp t₀ * (δ / 2) - |a₁| ≤ Real.exp r * (x r).fst) (Real.exp_pos (-r)).le).trans_eq
      (by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul])
    have ht0r : Real.exp (-1) ≤ Real.exp (-r) * Real.exp t₀ :=
      (Real.exp_le_exp.mpr (by linarith [hr.2])).trans_eq (Real.exp_add _ _)
    have h1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hr.1] : -r ≤ -t₀))
      (abs_nonneg a₁)
    linarith [mul_le_mul_of_nonneg_right ht0r (by positivity : 0 ≤ δ / 2), hcond1.le]
  have hmain_c : ContinuousOn (fun s ↦ Real.exp (K * s) * (1 + s) * (x s).fst) (Icc t₀ (t₀ + 1)) :=
    ((by fun_prop : Continuous fun s ↦ Real.exp (K * s) * (1 + s)).continuousOn).mul hfst_c
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith : t₀ ≤ t₀ + 1)
    (show ContinuousOn (fun r ↦ Real.exp (K * r) * (x r).snd) (Icc t₀ (t₀ + 1)) from
      (by fun_prop : Continuous fun r ↦ Real.exp (K * r)).continuousOn.mul hsnd_c)
    (fun r hr ↦ (((hasDerivAt_id r).const_mul K).exp.mul
      (hasDerivAt_karafyllis_coords hr.1 x₀).2).congr_deriv (by simp only [id_eq]; ring))
    ((show ContinuousOn (fun s ↦ a₂ * (Real.exp (K * s) * (1 + s) * (x s).fst)) (Icc t₀ (t₀ + 1))
        from (continuousOn_const (c := a₂)).mul hmain_c).intervalIntegrable_of_Icc (by linarith))
  rw [show (x t₀).snd = 0 by simp [x, x₀], mul_zero, sub_zero,
    intervalIntegral.integral_const_mul] at hftc2
  have hint_ge : Real.exp (K * t₀) * (1 + t₀) * (Real.exp (-1) * (δ / 4)) ≤
      ∫ s in t₀..(t₀ + 1), Real.exp (K * s) * (1 + s) * (x s).fst := by
    simpa [intervalIntegral.integral_const, smul_eq_mul] using intervalIntegral.integral_mono_on
      (by linarith : t₀ ≤ t₀ + 1) (intervalIntegrable_const (μ := volume))
      (hmain_c.intervalIntegrable_of_Icc (by linarith)) fun s hs ↦ mul_le_mul
        (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.1 hK.le))
          (by linarith [hs.1]) (by linarith [ht₀, hs.1]) (Real.exp_pos _).le)
        (hx₁_ge s hs) (by positivity) (mul_nonneg (Real.exp_pos _).le (by linarith [ht₀, hs.1]))
  have h2_abs : Real.exp (K * (t₀ + 1)) * |(x (t₀ + 1)).snd| =
      |a₂| * |∫ s in t₀..(t₀ + 1), Real.exp (K * s) * (1 + s) * (x s).fst| := by
    have h := congrArg abs hftc2.symm; rwa [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)] at h
  have hlt1 : |(x (t₀ + 1)).snd| < 1 := by
    simpa [Real.norm_eq_abs] using (WithLp.norm_snd_le (p := 2) (α := ℝ) (x (t₀ + 1))).trans_lt
      (hx_lt1 (t₀ + 1) ⟨by linarith, le_rfl⟩)
  have hexpK : Real.exp (-K) * Real.exp (K * (t₀ + 1)) = Real.exp (K * t₀) := by
    rw [← Real.exp_add]; congr 1; ring
  have hge : Real.exp (K * (t₀ + 1)) ≤
      |a₂| * (Real.exp (K * t₀) * (1 + t₀) * (Real.exp (-1) * (δ / 4))) := by
    have h := mul_le_mul_of_nonneg_right hcond2 (Real.exp_pos (K * (t₀ + 1))).le
    rw [one_mul] at h; exact h.trans_eq (by rw [← hexpK]; ring)
  linarith [hge.trans ((mul_le_mul_of_nonneg_left (hint_ge.trans (le_abs_self _))
    (abs_nonneg _)).trans_eq h2_abs.symm),
    mul_lt_of_lt_one_right (Real.exp_pos (K * (t₀ + 1))) hlt1]
end NonUniformity

end Papers.arxiv_2503_09471
