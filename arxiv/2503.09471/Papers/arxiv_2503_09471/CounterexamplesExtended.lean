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

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Extended Counterexamples: UAS, Pointwise `L¹_loc` Wazewski, and Corollary 1

Constructs compiling formal counterexamples on genuine Hilbert carriers for the remaining
compiled-source discrepancies logged in `Papers/arxiv_2503_09471/README.md`
(`## Formalization Notes`):

4. `uniform_asymptotic_stability_counterexample` (`main.tex` lines 186, 289–290):
   a decoupled `2 × 2` Wazewski system satisfying all fixed-`t₀` Theorem 1 hypotheses and the
   literal `main.tex` line 186 Definition 2 predicates
   (`IsWeaklyUniformlyAsymptoticallyStableInCone`, `IsWeaklyUniformlyAsymptoticallyStableSystem`)
   yet failing standard uniform attractivity
   (`¬ IsUniformlyAsymptoticallyStableInCone`, `¬ IsUniformlyAsymptoticallyStableSystem`).
5. `wazewski_pointwise_l1loc_counterexample` (`main.tex` lines 146, 204–208):
   a locally Bochner-integrable `2 × 2` block system whose pointwise off-diagonal condition
   `\eqref{wazewski-conditions}` fails at `t = 1` despite being a Wazewski system on `[0, ∞)`
   (refuting pointwise necessity of `\eqref{wazewski-conditions}` without continuity).
6. `corollary_integrand_placement_counterexample` (`main.tex` lines 525, 530, 550–552):
   an admissible Wazewski coupled system with `perronRoot (Π(t₀)) = 0 < 1` and `Π(t₀) → 0`
   satisfying all side hypotheses of Corollary 1 where:
   * the outer-`w(t)` divergence integral (`main.tex` line 525) diverges to `+∞`, whereas the
     true inner-`w(s)` divergence integral (`main.tex` line 551) stays bounded above on `[0, ∞)`,
     and
   * the finite-horizon supremum `‖g₁‖_{ω₁, 1/4}` (`main.tex` line 530) is strictly smaller
     than `weightedSup ω₁ g₁ 0`.

## Main declarations

* `Papers.arxiv_2503_09471.uniform_asymptotic_stability_counterexample`
* `Papers.arxiv_2503_09471.wazewski_pointwise_l1loc_counterexample`
* `Papers.arxiv_2503_09471.corollary_integrand_placement_counterexample`
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2503_09471

section SharedHelpers

private lemma ceExt_integral_Ioi_exp_neg_mul {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ∫ s in Ioi a, Real.exp (-c * s) = Real.exp (-c * a) / c := by
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    (g := fun s ↦ -Real.exp (-c * s) / c) (g' := fun s ↦ Real.exp (-c * s)) (a := a) (l := 0)
    (fun s _ ↦ ((((hasDerivAt_id s).const_mul (-c)).exp.neg).div_const c).congr_deriv
      (by simp only [id_eq]; field_simp [hc.ne']))
    (fun s _ ↦ (Real.exp_pos _).le)
    (by
      have hlim : Tendsto (fun s ↦ Real.exp (-c * s)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
      simpa using (hlim.neg).div_const c)
  simpa [zero_sub, neg_div, neg_neg] using h

private lemma ceExt_integrableOn_Ioi_exp_neg_mul {c : ℝ} (hc : 0 < c) (a : ℝ) :
    IntegrableOn (fun s ↦ Real.exp (-c * s)) (Ioi a) := by
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (-c * s)) := by fun_prop
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (Real.exp (-c * a) / c) a
    (fun _ ↦ hcont.integrableOn_Ioc) tendsto_id (Eventually.of_forall fun b ↦ ?_)
  change ∫ x in a..b, ‖Real.exp (-c * x)‖ ≤ Real.exp (-c * a) / c
  simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ -Real.exp (-c * s) / c)
    (fun s _ ↦ ((((hasDerivAt_id s).const_mul (-c)).exp.neg).div_const c).congr_deriv
      (by simp only [id_eq]; field_simp [hc.ne']))
    (hcont.intervalIntegrable a b)
  have hpos : 0 ≤ Real.exp (-c * b) / c := div_nonneg (Real.exp_pos _).le hc.le
  linarith [show -Real.exp (-c * b) / c = -(Real.exp (-c * b) / c) by ring,
    show -Real.exp (-c * a) / c = -(Real.exp (-c * a) / c) by ring]

private lemma ceExt_evolutionOp_const_neg_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (c t s : ℝ) :
    evolutionOp (fun _ : ℝ ↦ (-c) • ContinuousLinearMap.id ℝ E) t s =
      Real.exp (-c * (t - s)) • ContinuousLinearMap.id ℝ E := by
  let A : ℝ → E →L[ℝ] E := fun _ ↦ (-c) • ContinuousLinearMap.id ℝ E
  apply ContinuousLinearMap.ext; intro x
  let z : ℝ → E := fun r ↦ Real.exp (-c * (r - s)) • x
  have hzd : ∀ r : ℝ, HasDerivAt z (A r (z r)) r := fun r ↦ by
    refine (((((hasDerivAt_id r).sub_const s).const_mul (-c)).exp).smul_const x).congr_deriv ?_
    simp only [z, A, id_eq, mul_one, smul_apply, ContinuousLinearMap.id_apply, smul_smul]
    congr 1; ring
  have hz_cont : Continuous z := continuous_iff_continuousAt.mpr fun r ↦ (hzd r).continuousAt
  have hA_cont : Continuous A := continuous_const
  have hint : ∀ r ∈ uIcc s t, z r = z s + ∫ τ in s..r, A τ (z τ) := fun r _ ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hzd τ) ((hA_cont.clm_apply hz_cont).intervalIntegrable s r), add_sub_cancel]
  have hprop := ODE.eq_l1LinearPropagator_apply hA_cont.aestronglyMeasurable
    hA_cont.norm.continuousOn.integrableOn_uIcc hz_cont.continuousOn hint
  rw [show z s = x by simp [z]] at hprop; simpa [z, evolutionOp_def, A] using hprop.symm

private lemma ceExt_norm_smul_id (c : ℝ) : ‖c • ContinuousLinearMap.id ℝ ℝ‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one]

end SharedHelpers

/-! ### 4. Non-uniform asymptotic stability under Theorem 1 (`main.tex` lines 186, 289–290) -/

section Counterexample4

private noncomputable def ce5ScalarOp (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) : E →L[ℝ] E :=
  (-(1 / (2 * (1 + t)))) • ContinuousLinearMap.id ℝ E

private noncomputable def ce5Op (t : ℝ) : ℝ →L[ℝ] ℝ :=
  ce5ScalarOp ℝ t

private noncomputable def ce5BlockOp (t : ℝ) :
    WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) :=
  blockOp (ce5Op t) 0 0 (ce5Op t)

private lemma ce5BlockOp_eq (t : ℝ) :
    ce5BlockOp t = ce5ScalarOp (WithLp 2 (ℝ × ℝ)) t := by
  apply ContinuousLinearMap.ext; intro x; apply WithLp.ofLp_injective 2
  ext <;> simp [ce5BlockOp, ce5Op, ce5ScalarOp, blockOp_apply]

private lemma ce5ScalarOp_continuousOn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContinuousOn (ce5ScalarOp E) (Ici (0 : ℝ)) := by
  refine ContinuousOn.smul (f := fun t : ℝ ↦ -(1 / (2 * (1 + t))))
    (g := fun _ : ℝ ↦ ContinuousLinearMap.id ℝ E) ?_ continuousOn_const
  refine ContinuousOn.neg (ContinuousOn.div (s := Ici (0 : ℝ))
    (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun t : ℝ ↦ 2 * (1 + t))
    continuousOn_const ?_ fun (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) ↦ ?_)
  · exact continuousOn_const.mul (continuousOn_const.add continuousOn_id)
  · linarith [show (0 : ℝ) ≤ t from ht]

private lemma ce5_hasDerivAt_invSqrt {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (fun s ↦ (Real.sqrt (1 + s))⁻¹)
      (-(1 / (2 * (1 + r))) * (Real.sqrt (1 + r))⁻¹) r := by
  have h1r : 0 < 1 + r := by linarith
  have hev : (fun s ↦ (Real.sqrt (1 + s))⁻¹) =ᶠ[𝓝 r] fun s ↦ (1 + s) ^ (-(1 / (2 : ℝ))) := by
    filter_upwards [Ioi_mem_nhds (by linarith : (-1 : ℝ) < r)] with s (hs : -1 < s)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith)]
  have hd := ((hasDerivAt_id r).const_add (1 : ℝ)).rpow_const (p := -(1 / (2 : ℝ)))
    (Or.inl h1r.ne')
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [id_eq]
  have hsub : -(1 / (2 : ℝ)) - 1 = -(1 / (2 : ℝ)) + (-1 : ℝ) := by ring
  rw [hsub, Real.rpow_add h1r, Real.rpow_neg_one, Real.rpow_neg h1r.le, ← Real.sqrt_eq_rpow]
  field_simp [h1r.ne']

private lemma ce5ScalarOp_evolutionOp_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : 0 ≤ t) (x₀ : E) :
    evolutionOp (ce5ScalarOp E) t t₀ x₀ = Real.sqrt ((1 + t₀) / (1 + t)) • x₀ := by
  let z : ℝ → E := fun r ↦ (Real.sqrt (1 + t₀) * (Real.sqrt (1 + r))⁻¹) • x₀
  have hz_deriv : ∀ r ∈ uIcc t₀ t, HasDerivAt z (ce5ScalarOp E r (z r)) r := fun r hr ↦ by
    have hr_ge : 0 ≤ r := by rcases mem_uIcc.mp hr with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have hd := ((ce5_hasDerivAt_invSqrt hr_ge).const_mul (Real.sqrt (1 + t₀))).smul_const x₀
    refine hd.congr_deriv ?_
    simp only [z, ce5ScalarOp, smul_apply, ContinuousLinearMap.id_apply, smul_smul]
    congr 1; ring
  have hz_cont : ContinuousOn z (uIcc t₀ t) :=
    fun r hr ↦ (hz_deriv r hr).continuousAt.continuousWithinAt
  have hce_cont : ContinuousOn (fun r ↦ ce5ScalarOp E r (z r)) (uIcc t₀ t) :=
    ((ce5ScalarOp_continuousOn E).mono fun (r : ℝ) (hr : r ∈ uIcc t₀ t) ↦ show (0 : ℝ) ≤ r by
      rcases mem_uIcc.mp hr with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith).clm_apply hz_cont
  have hint : ∀ r ∈ uIcc t₀ t, z r = z t₀ + ∫ s in t₀..r, ce5ScalarOp E s (z s) := fun r hr ↦ by
    have hsub : uIcc t₀ r ⊆ uIcc t₀ t := uIcc_subset_uIcc_left hr
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hz_deriv s (hsub hs)) (hce_cont.mono hsub).intervalIntegrable
    rw [hftc, add_sub_cancel]
  have hA := ContinuousOn.isLocBochnerIntegrableFrom (ce5ScalarOp_continuousOn E)
  have hprop := ODE.eq_l1LinearPropagator_apply
    (hA.aestronglyMeasurable_uIcc ht₀ ht) (hA.integrableOn_norm_uIcc ht₀ ht) hz_cont hint
  have h1t₀ : 0 < 1 + t₀ := by linarith
  have hzt₀ : z t₀ = x₀ := by
    dsimp [z]; rw [mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr h1t₀), one_smul]
  rw [hzt₀] at hprop
  rw [evolutionOp_def, ← hprop]; dsimp [z]; rw [Real.sqrt_div h1t₀.le, div_eq_mul_inv]

private lemma ce5ScalarOp_evolutionOp_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : 0 ≤ t) :
    evolutionOp (ce5ScalarOp E) t t₀ =
      Real.sqrt ((1 + t₀) / (1 + t)) • ContinuousLinearMap.id ℝ E := by
  apply ContinuousLinearMap.ext; intro x₀
  exact ce5ScalarOp_evolutionOp_apply ht₀ ht x₀

private lemma ce5_integral_inv_sq {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s ↦ 1 / (1 + s) ^ 2) (Ioi t) ∧
      ∫ s in Ioi t, 1 / (1 + s) ^ 2 = (1 + t)⁻¹ := by
  have hd : ∀ s, t ≤ s → HasDerivAt (fun x ↦ -(1 + x)⁻¹) (1 / (1 + s) ^ 2) s := fun s hs ↦ by
    have h1s : 1 + s ≠ 0 := by linarith
    exact ((((hasDerivAt_id s).const_add (1 : ℝ)).inv (by simpa using h1s)).neg).congr_deriv
      (by simp only [id_eq]; ring)
  have hcont_on {a b : ℝ} (hta : t ≤ a) : ContinuousOn (fun s : ℝ ↦ 1 / (1 + s) ^ 2) (Icc a b) :=
    continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
      fun s hs ↦ pow_ne_zero 2 (by dsimp; linarith [hs.1, hta, ht])
  refine ⟨?_, ?_⟩
  · refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (1 + t)⁻¹ t (fun b ↦ ?_)
      tendsto_id ((eventually_ge_atTop t).mono fun b hb ↦ ?_)
    · change IntegrableOn (fun s ↦ 1 / (1 + s) ^ 2) (Ioc t b)
      rcases le_or_gt b t with hbt | htb
      · rw [Ioc_eq_empty (not_lt.mpr hbt)]; exact integrableOn_empty
      · exact (hcont_on le_rfl).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · change ∫ x in t..b, ‖1 / (1 + x) ^ 2‖ ≤ (1 + t)⁻¹
      simp_rw [Real.norm_of_nonneg (div_nonneg zero_le_one (sq_nonneg _))]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hd s ((uIcc_of_le hb ▸ hs).1))
        ((uIcc_of_le hb ▸ hcont_on le_rfl :
          ContinuousOn (fun s : ℝ ↦ 1 / (1 + s) ^ 2) (uIcc t b)).intervalIntegrable)
      have hpos : 0 ≤ (1 + b)⁻¹ := inv_nonneg.mpr (by linarith)
      linarith
  · have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
      (g := fun s ↦ -(1 + s)⁻¹) (g' := fun s ↦ 1 / (1 + s) ^ 2) (a := t) (l := 0) hd
      (fun s _ ↦ by positivity)
      (by simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)).neg)
    simpa [zero_sub, neg_neg] using h

private lemma ce5_integral_inv_tendsto_atTop {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    Tendsto (fun t ↦ ∫ s in t₀..t, (1 + s)⁻¹ / 1) atTop atTop := by
  have hev : (fun t ↦ ∫ s in t₀..t, (1 + s)⁻¹ / 1) =ᶠ[atTop]
      fun t ↦ Real.log (1 + t) - Real.log (1 + t₀) := by
    filter_upwards [eventually_ge_atTop t₀] with t ht
    have hc : ContinuousOn (fun s : ℝ ↦ (1 + s)⁻¹ / 1) (uIcc t₀ t) := by
      rw [uIcc_of_le ht]
      exact (((continuousOn_const (c := (1 : ℝ))).add continuousOn_id).inv₀
        fun s hs ↦ by dsimp; linarith [hs.1]).div_const 1
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ Real.log (1 + s))
      (fun s hs ↦ by
        rw [uIcc_of_le ht] at hs; have h1s : 1 + s ≠ 0 := by linarith [hs.1]
        exact (((hasDerivAt_id s).const_add (1 : ℝ)).log (by simpa using h1s)).congr_deriv
          (by simp))
      hc.intervalIntegrable
  rw [tendsto_congr' hev]
  simpa [sub_eq_add_neg] using
    (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)).atTop_add tendsto_const_nhds

private lemma ce5ScalarOp_uniformlyStable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] :
    IsUniformlyStableSystem 0 (ce5ScalarOp E) := by
  intro ε hε; refine ⟨ε, hε, fun t₀ ht₀ x₀ hx₀ t ht ↦ ?_⟩
  rw [trajFrom_apply, ce5ScalarOp_evolutionOp_apply ht₀ (ht₀.trans ht), norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hle1 : Real.sqrt ((1 + t₀) / (1 + t)) ≤ 1 :=
    Real.sqrt_le_one.mpr ((div_le_one (by linarith)).mpr (by linarith))
  nlinarith [norm_nonneg x₀]

private lemma ce5ScalarOp_tendsto {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (x₀ : E) :
    Tendsto (fun t ↦ ‖trajFrom (ce5ScalarOp E) t₀ x₀ t‖) atTop (𝓝 0) := by
  have hev : (fun t ↦ ‖trajFrom (ce5ScalarOp E) t₀ x₀ t‖) =ᶠ[atTop]
      fun t ↦ (Real.sqrt (1 + t₀) * ‖x₀‖) * (Real.sqrt (1 + t))⁻¹ := by
    filter_upwards [eventually_ge_atTop t₀] with t ht
    rw [trajFrom_apply, ce5ScalarOp_evolutionOp_apply ht₀ (ht₀.trans ht), norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_div (by linarith), div_eq_mul_inv]; ring
  rw [tendsto_congr' hev]
  simpa using (tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id))).const_mul
    (Real.sqrt (1 + t₀) * ‖x₀‖)

private lemma ce5ScalarOp_asymptoticallyStable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] :
    IsAsymptoticallyStableSystem 0 (ce5ScalarOp E) := by
  refine ⟨fun ε hε t₀ ht₀ ↦ ?_, fun t₀ ht₀ ↦ ⟨1, zero_lt_one, fun x₀ _ ↦
    ce5ScalarOp_tendsto ht₀ x₀⟩⟩
  obtain ⟨δ, hδ, hstab⟩ := ce5ScalarOp_uniformlyStable (E := E) ε hε
  exact ⟨δ, hδ, fun x₀ hx₀ t ht ↦ hstab t₀ ht₀ x₀ hx₀ t ht⟩

private lemma ce5ScalarOp_weaklyUAS {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] :
    IsWeaklyUniformlyAsymptoticallyStableSystem 0 (ce5ScalarOp E) :=
  ⟨ce5ScalarOp_uniformlyStable, 1, zero_lt_one, fun _ ht₀ x₀ _ ↦ ce5ScalarOp_tendsto ht₀ x₀⟩

/-- **Counterexample 4 (`main.tex` lines 186, 289–290, Def. 2 and Thm. 1)**: on `WithLp 2 (ℝ × ℝ)`
with canonical solid self-dual proper cone
`K = (ProperCone.positive ℝ ℝ).prodLp (ProperCone.positive ℝ ℝ)`, the decoupled `2 × 2` Wazewski
system `B(t) = blockOp (A(t)) 0 0 (A(t))` built from `A(t) = -(1 / (2(1 + t))) • id` satisfies
every fixed-`t₀` hypothesis of Theorem 1 with `α(t) = δ(t) = (√(1 + t))⁻¹`,
`β(t) = γ(t) = √(1 + t)`, `q(s) = (1 + s)⁻¹`, and `ω = 1` (`φ(t) = 1`, `g(t) = 1`, `Π(t₀) = 0`,
`perronRoot = 0 < 1`, `h(t, t₀) = 1`, and `∫_{t₀}^t q(s)/h(s, t₀) ds → ∞`).
It satisfies the literal `main.tex` line 186 predicates
(`IsWeaklyUniformlyAsymptoticallyStableInCone`, `IsWeaklyUniformlyAsymptoticallyStableSystem`),
while standard uniform asymptotic stability fails directly
(`¬ IsUniformlyAsymptoticallyStableInCone 0 B K`, `¬ IsUniformlyAsymptoticallyStableSystem 0 B`).
-/
theorem uniform_asymptotic_stability_counterexample :
    ∃ (A : ℝ → ℝ →L[ℝ] ℝ) (α β γ δ q ω : ℝ → ℝ),
      let B : ℝ → WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) :=
        fun t ↦ blockOp (A t) 0 0 (A t)
      let K₁ : ProperCone ℝ ℝ := ProperCone.positive ℝ ℝ
      let K : ProperCone ℝ (WithLp 2 (ℝ × ℝ)) := K₁.prodLp K₁
      let A₁₂ : ℝ → ℝ →L[ℝ] ℝ := 0
      let A₂₁ : ℝ → ℝ →L[ℝ] ℝ := 0
      IsLocBochnerIntegrableFrom 0 A ∧ K.IsSolid ∧ K.IsSelfDual ∧
      IsWazewskiSystem 0 A K₁ ∧ IsWazewskiSystem 0 B K ∧
      IsDecoupledEvolutionBound 0 A α β γ δ ∧
      IsAdmissibleWeight 0 q ∧ IsAdmissibleWeight 0 ω ∧
      (∀ t : ℝ, 0 ≤ t → phiWeight q γ δ t = 1 ∧ gWeight q α β t = 1) ∧
      (∀ t₀ : ℝ, 0 ≤ t₀ →
        IsIntegralGainAdmissible q q ω ω α β δ α β δ A₁₂ A₂₁ t₀ ∧
        integralGainMatrix ω ω α β α β A₁₂ A₂₁ t₀ = 0 ∧
        Matrix.perronRoot (integralGainMatrix ω ω α β α β A₁₂ A₂₁ t₀) < 1 ∧
        (∀ t : ℝ, t₀ ≤ t → hBound q q ω ω α β α β A₁₂ A₂₁ t₀ t = 1) ∧
        Tendsto (fun t ↦ ∫ s in t₀..t, q s / hBound q q ω ω α β α β A₁₂ A₂₁ t₀ s)
          atTop atTop) ∧
      (∀ t₀ t x₀ : ℝ, 0 ≤ t₀ → 0 ≤ t →
        evolutionOp A t t₀ x₀ = Real.sqrt ((1 + t₀) / (1 + t)) * x₀) ∧
      IsUniformlyStableSystem 0 A ∧ IsAsymptoticallyStableSystem 0 A ∧
      IsUniformlyStableInCone 0 B K ∧ IsAsymptoticallyStableInCone 0 B K ∧
      IsWeaklyUniformlyAsymptoticallyStableInCone 0 B K ∧
      IsWeaklyUniformlyAsymptoticallyStableSystem 0 B ∧
      ¬ IsUniformlyAsymptoticallyStableInCone 0 B K ∧
      ¬ IsUniformlyAsymptoticallyStableSystem 0 B := by
  let α : ℝ → ℝ := fun t ↦ (Real.sqrt (1 + t))⁻¹
  let β : ℝ → ℝ := fun s ↦ Real.sqrt (1 + s)
  let q : ℝ → ℝ := fun s ↦ (1 + s)⁻¹
  let ω : ℝ → ℝ := fun _ ↦ 1
  refine ⟨ce5Op, α, β, β, α, q, ω, ?_⟩
  intro B K₁ K A₁₂ A₂₁
  have hK_solid : K.IsSolid :=
    ProperCone.isSolid_prodLp_iff.mpr ⟨isSolid_positive_real, isSolid_positive_real⟩
  have hK_sa : K.IsSelfDual :=
    ProperCone.isSelfDual_prodLp_iff.mpr ⟨isSelfDual_positive_real, isSelfDual_positive_real⟩
  have hK_gen : IsGeneratingProperCone K := isGeneratingProperCone_of_isSelfDual hK_sa
  have hA_loc : IsLocBochnerIntegrableFrom 0 ce5Op :=
    ContinuousOn.isLocBochnerIntegrableFrom (ce5ScalarOp_continuousOn ℝ)
  have hB_eq : B = ce5ScalarOp (WithLp 2 (ℝ × ℝ)) := funext ce5BlockOp_eq
  have hB_loc : IsLocBochnerIntegrableFrom 0 B := by
    rw [hB_eq]; exact ContinuousOn.isLocBochnerIntegrableFrom (ce5ScalarOp_continuousOn _)
  have hWA : IsWazewskiSystem 0 ce5Op K₁ :=
    ⟨hA_loc, isGeneratingProperCone_positive_real, isSelfDual_positive_real,
      fun t s hs hst x hx ↦ by
        rw [show ce5Op = ce5ScalarOp ℝ from rfl, ce5ScalarOp_evolutionOp_apply hs (hs.trans hst),
          smul_eq_mul, ProperCone.mem_positive]
        exact mul_nonneg (Real.sqrt_nonneg _) (ProperCone.mem_positive.mp hx)⟩
  have hWB : IsWazewskiSystem 0 B K :=
    ⟨hB_loc, hK_gen, hK_sa, fun t s hs hst x hx ↦ by
      rw [hB_eq, ce5ScalarOp_evolutionOp_apply hs (hs.trans hst)]
      exact K.smul_mem hx (Real.sqrt_nonneg _)⟩
  have hsqrt_cont : ContinuousOn β (Ici (0 : ℝ)) := (continuousOn_const.add continuousOn_id).sqrt
  have hsqrt_pos : ∀ t : ℝ, 0 ≤ t → 0 < β t := fun t ht ↦ Real.sqrt_pos.mpr (by linarith)
  have hdec : IsDecoupledEvolutionBound 0 ce5Op α β β α := by
    refine ⟨hsqrt_cont.inv₀ fun t ht ↦ (hsqrt_pos t ht).ne', hsqrt_cont, hsqrt_cont,
      hsqrt_cont.inv₀ fun t ht ↦ (hsqrt_pos t ht).ne', fun t ht ↦
      ⟨inv_pos.mpr (hsqrt_pos t ht), hsqrt_pos t ht, hsqrt_pos t ht, inv_pos.mpr (hsqrt_pos t ht)⟩,
      ?_, ?_⟩
    · intro t s hs hst
      rw [show ce5Op = ce5ScalarOp ℝ from rfl, ce5ScalarOp_evolutionOp_eq hs (hs.trans hst),
        norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), ContinuousLinearMap.norm_id, mul_one,
        Real.sqrt_div (by linarith), div_eq_mul_inv]
      exact le_of_eq (mul_comm _ _)
    · intro t s ht hts
      rw [show ce5Op = ce5ScalarOp ℝ from rfl, ce5ScalarOp_evolutionOp_eq (ht.trans hts) ht,
        norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), ContinuousLinearMap.norm_id, mul_one,
        Real.sqrt_div (by linarith), div_eq_mul_inv]
      dsimp [β, α]; rw [inv_inv, mul_comm]
  have hq_adm : IsAdmissibleWeight 0 q :=
    ⟨((continuousOn_const (c := (1 : ℝ))).add continuousOn_id).inv₀
      fun t (ht : 0 ≤ t) ↦ by dsimp; linarith, fun t ht ↦ inv_pos.mpr (by linarith)⟩
  have hweights_int : ∀ t : ℝ, 0 ≤ t →
      IntegrableOn (fun s ↦ q s * α s ^ 2) (Ioi t) ∧
        phiWeight q β α t = 1 ∧ gWeight q α β t = 1 := by
    intro t ht; obtain ⟨hint_sq, hint_val⟩ := ce5_integral_inv_sq ht
    have hfun : EqOn (fun s ↦ q s * α s ^ 2) (fun s ↦ 1 / (1 + s) ^ 2) (Ioi t) := by
      intro s (hs : t < s); dsimp only [q, α]
      rw [inv_pow, Real.sq_sqrt (by linarith), div_eq_mul_inv, ← mul_inv, sq, one_mul]
    have hint' := hint_sq.congr_fun (fun s hs ↦ (hfun hs).symm) measurableSet_Ioi
    have hval : β t ^ 2 * ∫ s in Ioi t, q s * α s ^ 2 = 1 := by
      rw [setIntegral_congr_fun measurableSet_Ioi hfun, hint_val]; dsimp only [β]
      rw [Real.sq_sqrt (by linarith), mul_inv_cancel₀ (by linarith)]
    exact ⟨hint', by rw [phiWeight_def, hval], by rw [gWeight_def, hval]⟩
  have hgains : ∀ t₀ : ℝ, 0 ≤ t₀ →
      IsIntegralGainAdmissible q q ω ω α β α α β α A₁₂ A₂₁ t₀ ∧
      integralGainMatrix ω ω α β α β A₁₂ A₂₁ t₀ = 0 ∧
      Matrix.perronRoot (integralGainMatrix ω ω α β α β A₁₂ A₂₁ t₀) < 1 ∧
      (∀ t : ℝ, t₀ ≤ t → hBound q q ω ω α β α β A₁₂ A₂₁ t₀ t = 1) ∧
      Tendsto (fun t ↦ ∫ s in t₀..t, q s / hBound q q ω ω α β α β A₁₂ A₂₁ t₀ s)
        atTop atTop := by
    intro t₀ ht₀
    have hbdd_g : BddAbove ((fun t ↦ ω t * gWeight q α β t) '' Ici t₀) := by
      have himg : ((fun t ↦ ω t * gWeight q α β t) '' Ici t₀) = {1} := by
        ext y; simp only [mem_image, mem_Ici, mem_singleton_iff]; constructor
        · rintro ⟨r, hr, rfl⟩; dsimp only [ω]; rw [one_mul, (hweights_int r (ht₀.trans hr)).2.2]
        · rintro rfl; exact ⟨t₀, le_rfl, by dsimp only [ω]; rw [one_mul, (hweights_int t₀ ht₀).2.2]⟩
      rw [himg]; exact bddAbove_singleton
    have hws_g : weightedSup ω (gWeight q α β) t₀ = 1 := by
      rw [weightedSup_def]
      have himg : ((fun t ↦ ω t * gWeight q α β t) '' Ici t₀) = {1} := by
        ext y; simp only [mem_image, mem_Ici, mem_singleton_iff]; constructor
        · rintro ⟨r, hr, rfl⟩; dsimp only [ω]; rw [one_mul, (hweights_int r (ht₀.trans hr)).2.2]
        · rintro rfl; exact ⟨t₀, le_rfl, by dsimp only [ω]; rw [one_mul, (hweights_int t₀ ht₀).2.2]⟩
      rw [himg, csSup_singleton]
    have hP0 : integralGainMatrix ω ω α β α β A₁₂ A₂₁ t₀ = 0 := by
      rw [integralGainMatrix_def, integralGainDiag_def, integralGainOff_def]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A₁₂, A₂₁, weightedSup_def, nonempty_Ici.image_const]
    have hρ : Matrix.perronRoot (integralGainMatrix ω ω α β α β A₁₂ A₂₁ t₀) < 1 := by
      rw [hP0, perronRoot_fin_two_eq (M := (0 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ _ ↦ le_rfl)]
      norm_num
    have hadm : IsIntegralGainAdmissible q q ω ω α β α α β α A₁₂ A₂₁ t₀ := by
      rw [isIntegralGainAdmissible_def]
      refine ⟨fun t ht ↦ (hweights_int t (ht₀.trans ht)).1,
        fun t ht ↦ (hweights_int t (ht₀.trans ht)).1,
        fun t ht ↦ (hweights_int t (ht₀.trans ht)).1,
        fun t ht ↦ (hweights_int t (ht₀.trans ht)).1,
        hbdd_g, hbdd_g,
        fun s _ ↦ by simp [A₁₂],
        fun s _ ↦ by simp [A₂₁],
        fun t _ ↦ by simp [A₂₁],
        fun t _ ↦ by simp [A₂₁],
        fun t _ ↦ by simp [A₁₂],
        fun t _ ↦ by simp [A₁₂],
        ?_, ?_, ?_, ?_, fun t _ ↦ by simp [A₁₂, A₂₁]⟩ <;>
      · simp [A₁₂, A₂₁, nonempty_Ici.image_const]
    have hh1 : ∀ t : ℝ, t₀ ≤ t → hBound q q ω ω α β α β A₁₂ A₂₁ t₀ t = 1 := by
      intro t _; rw [hBound_def, hDiag₁_def, hDiag₂_def, hOff_def, hP0]
      simp [A₁₂, A₂₁, ω, hws_g]
    have htend : Tendsto (fun t ↦ ∫ s in t₀..t, q s / hBound q q ω ω α β α β A₁₂ A₂₁ t₀ s)
        atTop atTop := by
      refine (ce5_integral_inv_tendsto_atTop ht₀).congr' ?_
      filter_upwards [eventually_ge_atTop t₀] with t ht
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      rw [hh1 s hs.1]
    exact ⟨hadm, hP0, hρ, hh1, htend⟩
  have hB_unif : IsUniformlyStableSystem 0 B := by
    rw [hB_eq]; exact ce5ScalarOp_uniformlyStable
  have hB_as : IsAsymptoticallyStableSystem 0 B := by
    rw [hB_eq]; exact ce5ScalarOp_asymptoticallyStable
  have hB_weak : IsWeaklyUniformlyAsymptoticallyStableSystem 0 B := by
    rw [hB_eq]; exact ce5ScalarOp_weaklyUAS
  have hB_unifC : IsUniformlyStableInCone 0 B K := fun ε hε ↦ by
    obtain ⟨δ, hδ, h⟩ := hB_unif ε hε
    exact ⟨δ, hδ, fun t₀ ht₀ x₀ _ hx₀ t ht ↦ h t₀ ht₀ x₀ hx₀ t ht⟩
  have hB_asC : IsAsymptoticallyStableInCone 0 B K :=
    ⟨fun ε hε t₀ ht₀ ↦ let ⟨δ, hδ, h⟩ := hB_as.1 ε hε t₀ ht₀
        ⟨δ, hδ, fun x₀ _ hx₀ t ht ↦ h x₀ hx₀ t ht⟩,
      fun t₀ ht₀ ↦ let ⟨η, hη, h⟩ := hB_as.2 t₀ ht₀
        ⟨η, hη, fun x₀ _ hx₀ ↦ h x₀ hx₀⟩⟩
  have hB_weakC : IsWeaklyUniformlyAsymptoticallyStableInCone 0 B K :=
    ⟨hB_unifC, let ⟨η, hη, h⟩ := hB_weak.2; ⟨η, hη, fun t₀ ht₀ x₀ _ hx₀ ↦ h t₀ ht₀ x₀ hx₀⟩⟩
  let e₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))
  have heK : e₀ ∈ K := ProperCone.mem_prodLp_iff.mpr
    ⟨ProperCone.mem_positive.mpr zero_le_one, ProperCone.mem_positive.mpr le_rfl⟩
  have henorm : ‖e₀‖ = 1 := by
    dsimp only [e₀]
    rw [← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]; simp
  have hhalf_e₀ : ∀ t₀ : ℝ, 0 ≤ t₀ →
      ‖trajFrom B t₀ e₀ (2 * t₀ + 1)‖ = 1 / Real.sqrt 2 := fun t₀ ht₀ ↦ by
    rw [trajFrom_apply, hB_eq, ce5ScalarOp_evolutionOp_apply ht₀ (by linarith), norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), henorm, mul_one]
    have hdiv : (1 + t₀) / (1 + (2 * t₀ + 1)) = 1 / 2 := by
      have : 1 + t₀ ≠ 0 := by linarith
      field_simp; ring
    rw [hdiv, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hnot_uasC : ¬ IsUniformlyAsymptoticallyStableInCone 0 B K := by
    intro hUAS
    obtain ⟨η, hη, hunif⟩ := hUAS.2
    let x₀ : WithLp 2 (ℝ × ℝ) := (η / 2) • e₀
    have hx₀K : x₀ ∈ K := K.smul_mem heK (half_pos hη).le
    have hx₀_lt : ‖x₀‖ < η := by
      rw [norm_smul, Real.norm_of_nonneg (half_pos hη).le, henorm, mul_one]; linarith
    let ε : ℝ := (η / 2) * (1 / 2)
    have hε : 0 < ε := by positivity
    obtain ⟨T, _, hT⟩ := hunif ε hε
    let t₀ : ℝ := max 0 T
    have ht₀ : 0 ≤ t₀ := le_max_left 0 T
    have hlt := hT t₀ ht₀ x₀ hx₀K hx₀_lt (2 * t₀ + 1) (by linarith [le_max_right (0 : ℝ) T])
    have hnorm_x : ‖trajFrom B t₀ x₀ (2 * t₀ + 1)‖ = (η / 2) * (1 / Real.sqrt 2) := by
      rw [trajFrom_apply, map_smul, norm_smul, Real.norm_of_nonneg (half_pos hη).le,
        ← trajFrom_apply, hhalf_e₀ t₀ ht₀]
    have hsq2 : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hhalf : 1 / 2 < 1 / Real.sqrt 2 :=
      one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by norm_num)) hsq2
    dsimp only [ε] at hlt; rw [hnorm_x] at hlt
    nlinarith [half_pos hη]
  have hnot_uas : ¬ IsUniformlyAsymptoticallyStableSystem 0 B := fun hUAS ↦
    hnot_uasC ⟨hB_unifC, let ⟨η, hη, hunif⟩ := hUAS.2
      ⟨η, hη, fun ε hε ↦ let ⟨T, hT, h⟩ := hunif ε hε
        ⟨T, hT, fun t₀ ht₀ x₀ _ hx₀ t ht ↦ h t₀ ht₀ x₀ hx₀ t ht⟩⟩⟩
  refine ⟨hA_loc, hK_solid, hK_sa, hWA, hWB, hdec, hq_adm,
    ⟨continuousOn_const, fun _ _ ↦ zero_lt_one⟩,
    fun t ht ↦ ⟨(hweights_int t ht).2.1, (hweights_int t ht).2.2⟩, hgains,
    fun t₀ t y₀ ht₀ ht ↦ by
      rw [show ce5Op = ce5ScalarOp ℝ from rfl]
      simpa [smul_eq_mul] using ce5ScalarOp_evolutionOp_apply ht₀ ht y₀,
    ce5ScalarOp_uniformlyStable, ce5ScalarOp_asymptoticallyStable,
    hB_unifC, hB_asC, hB_weakC, hB_weak, hnot_uasC, hnot_uas⟩

end Counterexample4

/-! ### 5. Pointwise `\eqref{wazewski-conditions}` fails for `L¹_loc`
(`main.tex` lines 146, 204–208) -/

section Counterexample5

private noncomputable def ce6A12 (t : ℝ) : ℝ →L[ℝ] ℝ :=
  if t = 1 then -ContinuousLinearMap.id ℝ ℝ else 0

private noncomputable def ce6BlockOp (t : ℝ) :
    WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) :=
  blockOp 0 (ce6A12 t) 0 0

private lemma ce6A12_ae_eq_zero : ce6A12 =ᶠ[ae (volume : Measure ℝ)] 0 := by
  have hne : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff, measure_singleton]
  filter_upwards [hne] with t ht
  simp [ce6A12, ht]

private lemma ce6BlockOp_ae_eq_zero : ce6BlockOp =ᶠ[ae (volume : Measure ℝ)] 0 := by
  filter_upwards [ce6A12_ae_eq_zero] with t (ht : ce6A12 t = 0)
  apply ContinuousLinearMap.ext; intro x
  apply WithLp.ofLp_injective 2
  ext <;> simp [ce6BlockOp, blockOp_apply, ht]

private lemma ce6_isLocBochner {G : Type*} [NormedAddCommGroup G] {F : ℝ → G}
    (hF : F =ᶠ[ae (volume : Measure ℝ)] 0) : IsLocBochnerIntegrableFrom 0 F := by
  intro a b _ _
  have hF_icc : ∀ᵐ t ∂volume.restrict (Icc a b), F t = 0 := ae_restrict_of_ae hF
  refine ⟨aestronglyMeasurable_zero.congr (hF_icc.mono fun t ht ↦ ht.symm), ?_⟩
  refine (integrableOn_zero (μ := volume)).congr_fun_ae ?_
  exact hF_icc.mono fun t ht ↦ by simp [ht]

private lemma ce6BlockOp_evolutionOp_eq (t s : ℝ) :
    evolutionOp ce6BlockOp t s = 1 := by
  apply ContinuousLinearMap.ext; intro x
  have hz_cont : ContinuousOn (fun _ : ℝ ↦ x) (uIcc s t) := continuousOn_const
  have hint : ∀ r ∈ uIcc s t, x = x + ∫ τ in s..r, ce6BlockOp τ x := fun r _ ↦ by
    have h0 : ∫ τ in s..r, ce6BlockOp τ x = ∫ _ in s..r, (0 : WithLp 2 (ℝ × ℝ)) :=
      intervalIntegral.integral_congr_ae
        (ce6BlockOp_ae_eq_zero.mono fun τ (hτ : ce6BlockOp τ = 0) _ ↦ by simp [hτ])
    rw [h0, intervalIntegral.integral_zero, add_zero]
  have hprop := ODE.eq_l1LinearPropagator_apply
    (aestronglyMeasurable_zero.congr ((ae_restrict_of_ae ce6BlockOp_ae_eq_zero).mono
      fun τ (hτ : ce6BlockOp τ = 0) ↦ hτ.symm))
    ((integrableOn_zero (μ := volume) (s := uIcc s t)).congr_fun_ae
      ((ae_restrict_of_ae ce6BlockOp_ae_eq_zero).mono fun τ (hτ : ce6BlockOp τ = 0) ↦ by
        change (0 : ℝ) = ‖ce6BlockOp τ‖; simp [hτ]))
    hz_cont hint
  rw [one_apply_eq_self, evolutionOp_def]; exact hprop.symm

/-- **Counterexample 5 (`main.tex` lines 146, 204–208 `\eqref{wazewski-conditions}`)**: on
`H₁ = H₂ = ℝ` with `K = ProperCone.positive ℝ ℝ`, taking `A₁₂(t) = -id` at `t = 1` and `0`
elsewhere gives a locally Bochner-integrable block system whose evolution operator equals `1`
everywhere, so `IsWazewskiSystem 0 (fun t ↦ blockOp 0 (A₁₂ t) 0 0) (K.prodLp K)` holds on
`[0, ∞)`, whereas the pointwise condition `∀ t ≥ 0, IsConePositiveOp K K (A₁₂ t)` fails at
`t = 1`. -/
theorem wazewski_pointwise_l1loc_counterexample :
    ∃ (A₁₂ : ℝ → ℝ →L[ℝ] ℝ),
      let K : ProperCone ℝ ℝ := ProperCone.positive ℝ ℝ
      IsLocBochnerIntegrableFrom 0 A₁₂ ∧
      IsWazewskiSystem 0 (fun t ↦ blockOp (0 : ℝ →L[ℝ] ℝ) (A₁₂ t) 0 0) (K.prodLp K) ∧
      (∀ t : ℝ, 0 ≤ t → IsConePositiveOp K K (0 : ℝ →L[ℝ] ℝ)) ∧
      ¬ (∀ t : ℝ, 0 ≤ t → IsConePositiveOp K K (A₁₂ t)) := by
  refine ⟨ce6A12, ce6_isLocBochner ce6A12_ae_eq_zero, ?_,
    fun _ _ ↦ isConePositiveOp_zero _ _, ?_⟩
  · refine ⟨ce6_isLocBochner ce6BlockOp_ae_eq_zero,
      isGeneratingProperCone_positive_real.prodLp isGeneratingProperCone_positive_real,
      ProperCone.isSelfDual_prodLp_iff.mpr ⟨isSelfDual_positive_real, isSelfDual_positive_real⟩,
      fun t s _ _ x hx ↦ ?_⟩
    change evolutionOp ce6BlockOp t s x ∈ _
    rwa [ce6BlockOp_evolutionOp_eq t s, one_apply_eq_self]
  · intro hpt
    have h1 := hpt 1 zero_le_one (1 : ℝ) (ProperCone.mem_positive.mpr zero_le_one)
    rw [ProperCone.mem_positive] at h1
    simp [ce6A12] at h1
    linarith

end Counterexample5

/-! ### 6. Corollary 1 integrand placement and finite-horizon norm
(`main.tex` lines 525, 530, 550–552) -/

section Counterexample6

private noncomputable def ce7Omega (t : ℝ) : ℝ :=
  (1 - max 0 (-Real.cos (2 * Real.pi * t))) * (2 + max t 0)⁻¹ ^ 5 +
    max 0 (-Real.cos (2 * Real.pi * t))

private lemma ce7_two_add_max_ne_zero (t : ℝ) : 2 + max t 0 ≠ 0 := by
  linarith [le_max_right t (0 : ℝ)]

private lemma ce7Omega_continuous : Continuous ce7Omega := by
  unfold ce7Omega
  have hcos : Continuous (fun t : ℝ ↦ -Real.cos (2 * Real.pi * t)) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).neg
  have hinv : Continuous (fun t : ℝ ↦ (2 + max t 0)⁻¹ ^ 5) :=
    ((continuous_const.add (continuous_id.max continuous_const)).inv₀
      ce7_two_add_max_ne_zero).pow 5
  exact ((continuous_const.sub (continuous_const.max hcos)).mul hinv).add
    (continuous_const.max hcos)

private lemma ce7Omega_bounds (t : ℝ) :
    (2 + max t 0)⁻¹ ^ 5 ≤ ce7Omega t ∧ 0 < ce7Omega t ∧ ce7Omega t ≤ 1 := by
  set c : ℝ := max 0 (-Real.cos (2 * Real.pi * t))
  set u : ℝ := (2 + max t 0)⁻¹ ^ 5
  have hc0 : 0 ≤ c := le_max_left _ _
  have hc1 : c ≤ 1 := max_le zero_le_one (neg_le.mp (Real.neg_one_le_cos _))
  have hu0 : 0 < u := pow_pos (inv_pos.mpr (by linarith [le_max_right t (0 : ℝ)])) 5
  have hu1 : u ≤ 1 := pow_le_one₀ (inv_nonneg.mpr (by linarith [le_max_right t (0 : ℝ)]))
    ((inv_le_one_iff₀.mpr (Or.inr (by linarith [le_max_right t (0 : ℝ)]))))
  have heq : ce7Omega t = (1 - c) * u + c := rfl
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

private lemma ce7Omega_eq_inv_pow_five {k : ℕ} {t : ℝ} (ht1 : (k : ℝ) ≤ t)
    (ht2 : t ≤ (k : ℝ) + 1 / 4) : ce7Omega t = (2 + t)⁻¹ ^ 5 := by
  have ht0 : 0 ≤ t := (Nat.cast_nonneg k).trans ht1
  have hper : Real.cos (2 * Real.pi * t) = Real.cos (2 * Real.pi * (t - k)) := by
    have hshift : 2 * Real.pi * t = 2 * Real.pi * (t - k) + k * (2 * Real.pi) := by ring
    rw [hshift]
    exact (Real.cos_periodic.nat_mul k (2 * Real.pi * (t - k)))
  have hcos : 0 ≤ Real.cos (2 * Real.pi * t) := by
    rw [hper]
    exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hmax : max 0 (-Real.cos (2 * Real.pi * t)) = 0 := max_eq_left (by linarith)
  simp [ce7Omega, hmax, max_eq_left ht0]

private lemma ce7Omega_at_half_add (k : ℕ) : ce7Omega ((k : ℝ) + 1 / 2) = 1 := by
  have hper : Real.cos (2 * Real.pi * ((k : ℝ) + 1 / 2)) = -1 := by
    have hshift : 2 * Real.pi * ((k : ℝ) + 1 / 2) = Real.pi + k * (2 * Real.pi) := by ring
    rw [hshift, Real.cos_periodic.nat_mul k Real.pi, Real.cos_pi]
  have hmax : max 0 (-Real.cos (2 * Real.pi * ((k : ℝ) + 1 / 2))) = 1 := by
    rw [hper]; norm_num
  dsimp only [ce7Omega]; rw [hmax]; ring

private lemma ce7Omega_ge_half {k : ℕ} {t : ℝ} (ht1 : (k : ℝ) + 1 / 3 ≤ t)
    (ht2 : t ≤ (k : ℝ) + 2 / 3) : 1 / 2 ≤ ce7Omega t := by
  have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hper : Real.cos (2 * Real.pi * t) = Real.cos (2 * Real.pi * (t - k)) := by
    have hshift : 2 * Real.pi * t = 2 * Real.pi * (t - k) + k * (2 * Real.pi) := by ring
    rw [hshift]
    exact (Real.cos_periodic.nat_mul k (2 * Real.pi * (t - k)))
  have hcos_le : Real.cos (2 * Real.pi * (t - k)) ≤ -(1 / 2) := by
    set θ : ℝ := 2 * Real.pi * (t - k)
    rcases le_or_gt θ Real.pi with hθ | hθ
    · have hmem1 : 2 * Real.pi / 3 ∈ Icc 0 Real.pi :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hmem2 : θ ∈ Icc 0 Real.pi := ⟨by nlinarith [Real.pi_pos], hθ⟩
      have hle : 2 * Real.pi / 3 ≤ θ := by dsimp [θ]; nlinarith [Real.pi_pos]
      exact (Real.strictAntiOn_cos.antitoneOn hmem1 hmem2 hle).trans_eq hcos_2pi3
    · have hmem1 : 2 * Real.pi / 3 ∈ Icc 0 Real.pi :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hmem2 : 2 * Real.pi - θ ∈ Icc 0 Real.pi :=
        ⟨by dsimp [θ]; nlinarith [Real.pi_pos], by linarith⟩
      have hle : 2 * Real.pi / 3 ≤ 2 * Real.pi - θ := by dsimp [θ]; nlinarith [Real.pi_pos]
      rw [← Real.cos_two_pi_sub θ]
      exact (Real.strictAntiOn_cos.antitoneOn hmem1 hmem2 hle).trans_eq hcos_2pi3
  have hc_ge : 1 / 2 ≤ max 0 (-Real.cos (2 * Real.pi * t)) :=
    le_max_of_le_right (by linarith [hper])
  have hc1 : max 0 (-Real.cos (2 * Real.pi * t)) ≤ 1 :=
    max_le zero_le_one (neg_le.mp (Real.neg_one_le_cos _))
  have hu0 : 0 ≤ (2 + max t 0)⁻¹ ^ 5 := by positivity
  dsimp only [ce7Omega]
  nlinarith

private noncomputable def ce7A12 (s : ℝ) : ℝ →L[ℝ] ℝ :=
  (2 + max s 0)⁻¹ ^ 3 • ContinuousLinearMap.id ℝ ℝ

private lemma ce7A12_continuous : Continuous ce7A12 := by
  unfold ce7A12
  exact (((continuous_const.add (continuous_id.max continuous_const)).inv₀
    ce7_two_add_max_ne_zero).pow 3).smul continuous_const

private lemma ce7A12_norm (s : ℝ) : ‖ce7A12 s‖ = (2 + max s 0)⁻¹ ^ 3 := by
  rw [ce7A12, ceExt_norm_smul_id, abs_of_nonneg (by positivity)]

private lemma ce7_exp_mul_two_add_pow_le (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (-2 * s) * (2 + s) ^ k ≤
      (max 2 (k : ℝ) * 2) ^ k * Real.exp (max 2 (k : ℝ) / 2) * Real.exp (-s) := by
  set M : ℝ := max 2 (k : ℝ) * 2
  have hM : 0 < M := by positivity
  have h1 : (2 + s) / M ≤ Real.exp ((2 + s) / M) := by linarith [Real.add_one_le_exp ((2 + s) / M)]
  have h2 : 2 + s ≤ M * Real.exp ((2 + s) / M) := (div_le_iff₀' hM).mp h1
  have hpow : (2 + s) ^ k ≤ M ^ k * Real.exp ((k : ℝ) * ((2 + s) / M)) := by
    calc (2 + s) ^ k ≤ (M * Real.exp ((2 + s) / M)) ^ k := pow_le_pow_left₀ (by linarith) h2 k
      _ = M ^ k * (Real.exp ((2 + s) / M)) ^ k := mul_pow _ _ _
      _ = M ^ k * Real.exp ((k : ℝ) * ((2 + s) / M)) := by rw [Real.exp_nat_mul]
  have hexp_le : Real.exp ((k : ℝ) * ((2 + s) / M)) ≤ Real.exp ((2 + s) / 2) := by
    refine Real.exp_le_exp.mpr ?_
    have hk : (k : ℝ) / M ≤ 1 / 2 :=
      (div_le_iff₀ hM).mpr (by dsimp [M]; nlinarith [le_max_right (2 : ℝ) k])
    calc (k : ℝ) * ((2 + s) / M) = ((k : ℝ) / M) * (2 + s) := by ring
      _ ≤ (1 / 2) * (2 + s) := mul_le_mul_of_nonneg_right hk (by linarith)
      _ = (2 + s) / 2 := by ring
  have hcomb : Real.exp (-2 * s) * Real.exp ((2 + s) / 2) ≤
      Real.exp (max 2 (k : ℝ) / 2) * Real.exp (-s) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [le_max_left (2 : ℝ) k])
  calc Real.exp (-2 * s) * (2 + s) ^ k
      ≤ Real.exp (-2 * s) * (M ^ k * Real.exp ((2 + s) / 2)) :=
        mul_le_mul_of_nonneg_left (hpow.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity)))
          (Real.exp_pos _).le
    _ = M ^ k * (Real.exp (-2 * s) * Real.exp ((2 + s) / 2)) := by ring
    _ ≤ M ^ k * (Real.exp (max 2 (k : ℝ) / 2) * Real.exp (-s)) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = M ^ k * Real.exp (max 2 (k : ℝ) / 2) * Real.exp (-s) := by ring

private lemma ce7_integrableOn_exp_mul_two_add_pow (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s ↦ Real.exp (-2 * s) * (2 + max s 0) ^ k) (Ioi t) volume := by
  set C : ℝ := (max 2 (k : ℝ) * 2) ^ k * Real.exp (max 2 (k : ℝ) / 2)
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (-2 * s) * (2 + max s 0) ^ k) := by fun_prop
  refine ((ceExt_integrableOn_Ioi_exp_neg_mul zero_lt_one t).const_mul C).mono'
    (hcont.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : t < s)
  have hs0 : 0 ≤ s := ht.trans hs.le
  rw [Real.norm_of_nonneg (by positivity), max_eq_left hs0]
  simpa only [neg_one_mul] using ce7_exp_mul_two_add_pow_le k hs0

private lemma ce7_integral_Ioi_exp_neg_two_mul_sq {s : ℝ} (hs : 0 ≤ s) :
    ∫ p in Ioi s, Real.exp (-2 * p) * (2 + max p 0) ^ 2 ≤ Real.exp (-2 * s) * (2 + s) ^ 2 := by
  let F : ℝ → ℝ := fun p ↦ -Real.exp (-2 * p) * ((2 + p) ^ 2 / 2 + (2 + p) / 2 + 1 / 4)
  have hF_deriv (p : ℝ) (_ : s ≤ p) : HasDerivAt F (Real.exp (-2 * p) * (2 + p) ^ 2) p := by
    have hd1 : HasDerivAt (fun x ↦ -Real.exp (-2 * x)) (2 * Real.exp (-2 * p)) p :=
      (((hasDerivAt_id p).const_mul (-2 : ℝ)).exp.neg).congr_deriv (by simp; ring)
    have hd2 : HasDerivAt (fun x ↦ (2 + x) ^ 2 / 2 + (2 + x) / 2 + 1 / 4) ((2 + p) + 1 / 2) p := by
      have ha : HasDerivAt (fun x ↦ (2 + x) ^ 2 / 2) (2 + p) p := by
        simpa using ((((hasDerivAt_id p).const_add (2 : ℝ)).pow 2).div_const 2).congr_deriv
          (by simp)
      have hb : HasDerivAt (fun x ↦ (2 + x) / 2) (1 / 2) p := by
        simpa using (((hasDerivAt_id p).const_add (2 : ℝ)).div_const 2).congr_deriv (by simp)
      exact (ha.add hb).add_const _
    refine (hd1.mul hd2).congr_deriv ?_
    ring
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    let C : ℝ := (max 2 (2 : ℝ) * 2) ^ 2 * Real.exp (max 2 (2 : ℝ) / 2)
    have hlimC : Tendsto (fun p : ℝ ↦ C * Real.exp (-p)) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlimC)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with p hp
    have hpoly : (2 + p) ^ 2 / 2 + (2 + p) / 2 + 1 / 4 ≤ (2 + p) ^ 2 := by nlinarith
    rw [Real.norm_eq_abs, abs_of_nonpos (by dsimp [F]; nlinarith [Real.exp_pos (-2 * p)])]
    dsimp [F]; rw [neg_mul, neg_neg]
    exact (mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le).trans
      (ce7_exp_mul_two_add_pow_le 2 hp)
  have hint_exact :
      ∫ p in Ioi s, Real.exp (-2 * p) * (2 + p) ^ 2 =
        Real.exp (-2 * s) * ((2 + s) ^ 2 / 2 + (2 + s) / 2 + 1 / 4) := by
    have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hF_deriv
      (fun p _ ↦ by positivity) hF_lim
    simpa [F] using h
  have hcongr : EqOn (fun p ↦ Real.exp (-2 * p) * (2 + max p 0) ^ 2)
      (fun p ↦ Real.exp (-2 * p) * (2 + p) ^ 2) (Ioi s) := fun p (hp : s < p) ↦ by
    dsimp only; rw [max_eq_left (hs.trans hp.le)]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hint_exact]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_pos _).le

private lemma ce7_phi_g_eq (t : ℝ) :
    phiWeight (fun _ ↦ 1) (fun s ↦ Real.exp s) (fun s ↦ Real.exp (-s)) t = 1 / 2 ∧
      gWeight (fun _ ↦ 1) (fun s ↦ Real.exp (-s)) (fun s ↦ Real.exp s) t = 1 / 2 := by
  have h : Real.exp t ^ 2 * ∫ s in Ioi t, (1 : ℝ) * Real.exp (-s) ^ 2 = 1 / 2 := by
    have heq : (fun s : ℝ ↦ (1 : ℝ) * Real.exp (-s) ^ 2) = fun s ↦ Real.exp (-2 * s) := by
      ext s; rw [one_mul, ← Real.exp_nat_mul]; push_cast; congr 1; ring
    rw [heq, ceExt_integral_Ioi_exp_neg_mul (by norm_num : (0 : ℝ) < 2) t, ← Real.exp_nat_mul,
      ← mul_div_assoc, ← Real.exp_add, show ↑(2 : ℕ) * t + -2 * t = 0 by push_cast; ring,
      Real.exp_zero]
  exact ⟨by simpa [phiWeight_def] using h, by simpa [gWeight_def] using h⟩

private lemma ce7_weightedSup_omega_g (t₀ : ℝ) :
    weightedSup ce7Omega (gWeight (fun _ ↦ 1) (fun s ↦ Real.exp (-s)) (fun s ↦ Real.exp s)) t₀ =
      1 / 2 := by
  rw [weightedSup_def]
  have hbdd : BddAbove ((fun t ↦ ce7Omega t * (1 / 2 : ℝ)) '' Ici t₀) :=
    ⟨1 / 2, by rintro _ ⟨t, _, rfl⟩; dsimp only; linarith [(ce7Omega_bounds t).2.2]⟩
  refine le_antisymm (csSup_le (nonempty_Ici.image _) ?_) ?_
  · rintro _ ⟨t, _, rfl⟩; dsimp only; rw [(ce7_phi_g_eq t).2]; linarith [(ce7Omega_bounds t).2.2]
  · let t₁ : ℝ := ((⌊t₀⌋₊ + 1 : ℕ) : ℝ) + 1 / 2
    have ht₁ : t₀ ≤ t₁ := by
      have : t₀ < (⌊t₀⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t₀
      dsimp [t₁]; push_cast; linarith
    have hmem : (1 / 2 : ℝ) ∈ (fun t ↦ ce7Omega t *
        gWeight (fun _ ↦ 1) (fun s ↦ Real.exp (-s)) (fun s ↦ Real.exp s) t) '' Ici t₀ :=
      ⟨t₁, ht₁, by dsimp only; rw [(ce7_phi_g_eq t₁).2, ce7Omega_at_half_add, one_mul]⟩
    exact le_csSup (by simpa only [fun t ↦ (ce7_phi_g_eq t).2] using hbdd) hmem

private lemma ce7_corollaryWeight_eq (t₀ s : ℝ) :
    corollaryWeight (fun _ ↦ 1) (fun _ ↦ 1) ce7Omega ce7Omega
      (fun r ↦ Real.exp (-r)) (fun r ↦ Real.exp r)
      (fun r ↦ Real.exp (-r)) (fun r ↦ Real.exp r) t₀ s = 2 / ce7Omega s := by
  rw [corollaryWeight_def, ce7_weightedSup_omega_g t₀]; ring

private lemma ce7_inv_two_add_sq_integral (t : ℝ) (ht : 0 ≤ t) :
    ∫ r in 0..t, (2 + r)⁻¹ ^ 2 = 1 / 2 - (2 + t)⁻¹ := by
  have hd : ∀ r ∈ uIcc 0 t, HasDerivAt (fun x ↦ -(2 + x)⁻¹) ((2 + r)⁻¹ ^ 2) r := fun r hr ↦ by
    rw [uIcc_of_le ht] at hr
    have h2r : 2 + r ≠ 0 := by linarith [hr.1]
    exact ((((hasDerivAt_id r).const_add (2 : ℝ)).inv h2r).neg).congr_deriv
      (by simp only [id_eq]; rw [inv_pow]; ring)
  have hc : ContinuousOn (fun r : ℝ ↦ (2 + r)⁻¹ ^ 2) (uIcc 0 t) := by
    rw [uIcc_of_le ht]
    exact (((continuousOn_const.add continuousOn_id).inv₀
      fun r hr ↦ by change (2 : ℝ) + r ≠ 0; linarith [hr.1]).pow 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  norm_num; ring

private lemma ce7_inv_exp_neg_two_cancel (r : ℝ) :
    Real.exp r ^ 2 * Real.exp (-2 * r) = 1 := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf; exact Real.exp_zero

private abbrev ce7NegId (_ : ℝ) : ℝ →L[ℝ] ℝ :=
  (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ

private noncomputable abbrev ce7Alpha (r : ℝ) : ℝ := Real.exp (-r)
private noncomputable abbrev ce7Beta (r : ℝ) : ℝ := Real.exp r
private abbrev ce7Q (_ : ℝ) : ℝ := 1
private abbrev ce7A21 (_ : ℝ) : ℝ →L[ℝ] ℝ := 0
private noncomputable def ce7W : ℝ → ℝ :=
  corollaryWeight ce7Q ce7Q ce7Omega ce7Omega ce7Alpha ce7Beta ce7Alpha ce7Beta 0

private lemma ce7W_eq (s : ℝ) : ce7W s = 2 / ce7Omega s := ce7_corollaryWeight_eq 0 s
private lemma ce7W_pos (s : ℝ) : 0 < ce7W s := by
  rw [ce7W_eq s]; exact div_pos zero_lt_two (ce7Omega_bounds s).2.1
private lemma ce7W_cont : ContinuousOn ce7W (Ici 0) :=
  ContinuousOn.congr (continuousOn_const.div ce7Omega_continuous.continuousOn
    fun s _ ↦ (ce7Omega_bounds s).2.1.ne') fun s _ ↦ ce7W_eq s

private lemma ce7_isWazewski_neg_id :
    IsWazewskiSystem 0 ce7NegId (ProperCone.positive ℝ ℝ) :=
  ⟨ContinuousOn.isLocBochnerIntegrableFrom continuousOn_const,
    isGeneratingProperCone_positive_real, isSelfDual_positive_real,
    fun t s _ _ x hx ↦ by
      have h := ceExt_evolutionOp_const_neg_id (E := ℝ) 1 t s
      rw [ProperCone.mem_positive] at hx ⊢
      change 0 ≤ (evolutionOp (fun _ : ℝ ↦ (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) t s) x
      simpa [h, -neg_smul] using mul_nonneg (Real.exp_pos _).le hx⟩

private lemma ce7_isDecoupledBound_neg_id :
    IsDecoupledEvolutionBound 0 ce7NegId ce7Alpha ce7Beta ce7Beta ce7Alpha := by
  refine ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop,
    fun _ _ ↦ ⟨Real.exp_pos _, Real.exp_pos _, Real.exp_pos _, Real.exp_pos _⟩, ?_, ?_⟩
  · intro t s _ _
    change ‖evolutionOp (fun _ ↦ (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) t s‖ ≤
      ce7Alpha t * ce7Beta s
    rw [ceExt_evolutionOp_const_neg_id, ceExt_norm_smul_id, abs_of_pos (Real.exp_pos _)]
    dsimp [ce7Alpha, ce7Beta]; rw [← Real.exp_add]; exact le_of_eq (by congr 1; ring)
  · intro t s _ _
    change ‖evolutionOp (fun _ ↦ (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) t s‖ ≤
      (ce7Beta t)⁻¹ * (ce7Alpha s)⁻¹
    rw [ceExt_evolutionOp_const_neg_id, ceExt_norm_smul_id, abs_of_pos (Real.exp_pos _)]
    dsimp [ce7Alpha, ce7Beta]; rw [← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add]
    exact le_of_eq (by congr 1; ring)

private lemma ce7_q_exp_int (t : ℝ) :
    IntegrableOn (fun s ↦ ce7Q s * ce7Alpha s ^ 2) (Ioi t) volume := by
  have heq : (fun s : ℝ ↦ ce7Q s * ce7Alpha s ^ 2) = fun s ↦ Real.exp (-2 * s) := by
    ext s; dsimp [ce7Q, ce7Alpha]; rw [one_mul, ← Real.exp_nat_mul]; push_cast; congr 1; ring
  rw [heq]; exact ceExt_integrableOn_Ioi_exp_neg_mul (c := 2) (by norm_num) t

private lemma ce7_alpha_sq (p : ℝ) : ce7Alpha p * ce7Alpha p = Real.exp (-2 * p) := by
  dsimp [ce7Alpha]; rw [← Real.exp_add]; congr 1; ring

private lemma ce7_exp_cancel (s : ℝ) : ce7Alpha s * ce7Beta s = 1 := by
  dsimp [ce7Alpha, ce7Beta]
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private lemma ce7_inner12_pt {p : ℝ} :
    ce7Alpha p * ce7Alpha p * ‖ce7A12 p‖ / ce7Omega p ≤
      Real.exp (-2 * p) * (2 + max p 0) ^ 2 := by
  have hw := ce7Omega_bounds p
  rw [ce7_alpha_sq p, ce7A12_norm, div_le_iff₀ hw.2.1]
  have hp2 : 0 < 2 + max p 0 := by linarith [le_max_right p (0 : ℝ)]
  have heq : (2 + max p 0)⁻¹ ^ 3 = (2 + max p 0) ^ 2 * (2 + max p 0)⁻¹ ^ 5 := by
    field_simp [hp2.ne']
  exact (mul_le_mul_of_nonneg_left heq.le (Real.exp_pos _).le).trans
    (by rw [mul_assoc]; gcongr; exact hw.1)

private lemma ce7_inner12_int {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun p ↦ ce7Alpha p * ce7Alpha p * ‖ce7A12 p‖ / ce7Omega p) (Ioi s) volume := by
  have hm : AEStronglyMeasurable
      (fun p ↦ ce7Alpha p * ce7Alpha p * ‖ce7A12 p‖ / ce7Omega p) (volume.restrict (Ioi s)) :=
    (((((by fun_prop : Continuous fun p ↦ ce7Alpha p * ce7Alpha p).mul
      ce7A12_continuous.norm).div ce7Omega_continuous
      fun p ↦ (ce7Omega_bounds p).2.1.ne')).aestronglyMeasurable)
  refine (ce7_integrableOn_exp_mul_two_add_pow 2 hs).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p _
  rw [Real.norm_of_nonneg (div_nonneg (by positivity) (ce7Omega_bounds p).2.1.le)]
  exact ce7_inner12_pt

private lemma ce7_outer_pt_inv {s : ℝ} (hs : 0 ≤ s) :
    ce7Alpha s * ‖ce7A12 s‖ * ce7Beta s *
        (∫ p in Ioi s, ce7Alpha p * ce7Alpha p * ‖ce7A12 p‖ / ce7Omega p) ≤
      (2 + s)⁻¹ * Real.exp (-2 * s) := by
  have hin_le : ∫ p in Ioi s, ce7Alpha p * ce7Alpha p * ‖ce7A12 p‖ / ce7Omega p ≤
      Real.exp (-2 * s) * (2 + s) ^ 2 :=
    (setIntegral_mono_on (ce7_inner12_int hs) (ce7_integrableOn_exp_mul_two_add_pow 2 hs)
      measurableSet_Ioi fun p _ ↦ ce7_inner12_pt).trans (ce7_integral_Ioi_exp_neg_two_mul_sq hs)
  have hprod_eq : ce7Alpha s * ‖ce7A12 s‖ * ce7Beta s *
      (∫ p in Ioi s, ce7Alpha p * ce7Alpha p * ‖ce7A12 p‖ / ce7Omega p) =
      ‖ce7A12 s‖ * ∫ p in Ioi s, ce7Alpha p * ce7Alpha p * ‖ce7A12 p‖ / ce7Omega p := by
    calc _ = (ce7Alpha s * ce7Beta s) * ‖ce7A12 s‖ *
            (∫ p in Ioi s, ce7Alpha p * ce7Alpha p * ‖ce7A12 p‖ / ce7Omega p) := by ring
      _ = ‖ce7A12 s‖ * ∫ p in Ioi s, ce7Alpha p * ce7Alpha p * ‖ce7A12 p‖ / ce7Omega p := by
          rw [ce7_exp_cancel s, one_mul]
  rw [hprod_eq, ce7A12_norm, max_eq_left hs]
  refine (mul_le_mul_of_nonneg_left hin_le (by positivity)).trans_eq ?_
  have hs2 : 0 < 2 + s := by linarith
  field_simp [hs2.ne']

private lemma ce7_outer_pt {s : ℝ} (hs : 0 ≤ s) :
    ce7Alpha s * ‖ce7A12 s‖ * ce7Beta s *
        (∫ p in Ioi s, ce7Alpha p * ce7Alpha p * ‖ce7A12 p‖ / ce7Omega p) ≤
      Real.exp (-2 * s) :=
  (ce7_outer_pt_inv hs).trans
    (mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ (by linarith)))

private lemma ce7_outer_int {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s ↦ ce7Alpha s * ‖ce7A12 s‖ * ce7Beta s *
      ∫ p in Ioi s, ce7Alpha p * ce7Alpha p * ‖ce7A12 p‖ / ce7Omega p) (Ioi t) volume := by
  have hm : AEStronglyMeasurable
      (fun s ↦ ce7Alpha s * ‖ce7A12 s‖ * ce7Beta s *
        ∫ p in Ioi s, ce7Alpha p * ce7Alpha p * ‖ce7A12 p‖ / ce7Omega p)
      (volume.restrict (Ioi t)) :=
    (((((by fun_prop : Continuous ce7Alpha).continuousOn.mul
      ce7A12_continuous.norm.continuousOn).mul (by fun_prop : Continuous ce7Beta).continuousOn).mul
      (continuousOn_setIntegral_Ioi (ce7_inner12_int ht))).mono
      Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  refine (ceExt_integrableOn_Ioi_exp_neg_mul (c := 2) (by norm_num) t).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : t < s)
  have hnn : 0 ≤ ∫ p in Ioi s, ce7Alpha p * ce7Alpha p * ‖ce7A12 p‖ / ce7Omega p :=
    setIntegral_nonneg measurableSet_Ioi fun p _ ↦
      div_nonneg (by positivity) (ce7Omega_bounds p).2.1.le
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hnn)]
  exact ce7_outer_pt (ht.trans hs.le)

private lemma ce7_bdd_g (t₀ : ℝ) :
    BddAbove ((fun t ↦ ce7Omega t * gWeight ce7Q ce7Alpha ce7Beta t) '' Ici t₀) :=
  ⟨1 / 2, by
    rintro _ ⟨t, _, rfl⟩; dsimp only; rw [(ce7_phi_g_eq t).2]; linarith [(ce7Omega_bounds t).2.2]⟩

private lemma ce7_P_mat (t₀ : ℝ) :
    integralGainMatrix ce7Omega ce7Omega ce7Alpha ce7Beta ce7Alpha ce7Beta ce7A12 ce7A21 t₀ =
      mat2x2 0 0
        (integralGainOff ce7Omega ce7Omega ce7Alpha ce7Beta ce7Alpha ce7Beta ce7A12 t₀) 0 := by
  have h00 : integralGainDiag ce7Omega ce7Alpha ce7Beta ce7Alpha ce7Beta ce7A12 ce7A21 t₀ = 0 := by
    rw [integralGainDiag_def]; simp [ce7A21, weightedSup_def, nonempty_Ici.image_const]
  have h01 : integralGainOff ce7Omega ce7Omega ce7Alpha ce7Beta ce7Alpha ce7Beta ce7A21 t₀ = 0 := by
    rw [integralGainOff_def]; simp [ce7A21, weightedSup_def, nonempty_Ici.image_const]
  have h11 : integralGainDiag ce7Omega ce7Alpha ce7Beta ce7Alpha ce7Beta ce7A21 ce7A12 t₀ = 0 := by
    rw [integralGainDiag_def]; simp [ce7A21, weightedSup_def, nonempty_Ici.image_const]
  rw [integralGainMatrix_def, h00, h01, h11]

private lemma ce7_P_perron (t₀ : ℝ) :
    Matrix.perronRoot
      (integralGainMatrix ce7Omega ce7Omega ce7Alpha ce7Beta ce7Alpha ce7Beta ce7A12 ce7A21 t₀) =
      0 := by
  have hnn : ∀ i j, 0 ≤ mat2x2 (0 : ℝ) 0
      (integralGainOff ce7Omega ce7Omega ce7Alpha ce7Beta ce7Alpha ce7Beta ce7A12 t₀) 0 i j := by
    rw [mat2x2_nonneg_iff]
    exact ⟨le_rfl, le_rfl, integralGainOff_nonneg (fun _ _ ↦ (ce7Omega_bounds _).2.1.le)
      (fun _ _ ↦ (ce7Omega_bounds _).2.1.le) (fun _ _ ↦ (Real.exp_pos _).le)
      (fun _ _ ↦ (Real.exp_pos _).le) (fun _ _ ↦ (Real.exp_pos _).le)
      (fun _ _ ↦ (Real.exp_pos _).le), le_rfl⟩
  rw [ce7_P_mat t₀, perronRoot_fin_two_eq hnn]; simp [mat2x2_trace]

private lemma ce7_P10_le {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    0 ≤ integralGainOff ce7Omega ce7Omega ce7Alpha ce7Beta ce7Alpha ce7Beta ce7A12 t₀ ∧
      integralGainOff ce7Omega ce7Omega ce7Alpha ce7Beta ce7Alpha ce7Beta ce7A12 t₀ ≤
        (2 + t₀)⁻¹ := by
  refine ⟨integralGainOff_nonneg (fun _ _ ↦ (ce7Omega_bounds _).2.1.le)
    (fun _ _ ↦ (ce7Omega_bounds _).2.1.le) (fun _ _ ↦ (Real.exp_pos _).le)
    (fun _ _ ↦ (Real.exp_pos _).le) (fun _ _ ↦ (Real.exp_pos _).le)
    (fun _ _ ↦ (Real.exp_pos _).le), ?_⟩
  rw [integralGainOff_def, weightedSup_def]
  have hsup : sSup ((fun t ↦ ce7Omega t * (ce7Beta t ^ 2 *
      ∫ s in Ioi t, ce7Alpha s * ‖ce7A12 s‖ * ce7Beta s *
        ∫ p in Ioi s, ce7Alpha p * ce7Alpha p * ‖ce7A12 p‖ / ce7Omega p)) '' Ici t₀) ≤
      (2 + t₀)⁻¹ / 2 := by
    refine csSup_le (nonempty_Ici.image _) ?_
    rintro _ ⟨t, (ht : t₀ ≤ t), rfl⟩
    have ht0 : 0 ≤ t := ht₀.trans ht
    have hdom : IntegrableOn (fun s ↦ (2 + t₀)⁻¹ * Real.exp (-2 * s)) (Ioi t) volume :=
      (ceExt_integrableOn_Ioi_exp_neg_mul (c := 2) (by norm_num) t).const_mul (2 + t₀)⁻¹
    have hint_le : ∫ s in Ioi t, ce7Alpha s * ‖ce7A12 s‖ * ce7Beta s *
          ∫ p in Ioi s, ce7Alpha p * ce7Alpha p * ‖ce7A12 p‖ / ce7Omega p ≤
        (2 + t₀)⁻¹ * (Real.exp (-2 * t) / 2) := by
      have hm := setIntegral_mono_on (ce7_outer_int ht0) hdom measurableSet_Ioi
        fun s (hs : t < s) ↦ (ce7_outer_pt_inv (ht0.trans hs.le)).trans
          (mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) (by linarith)) (Real.exp_pos _).le)
      rwa [integral_const_mul, ceExt_integral_Ioi_exp_neg_mul (c := 2) (by norm_num) t] at hm
    have hnn : 0 ≤ ce7Beta t ^ 2 * ∫ s in Ioi t,
        ce7Alpha s * ‖ce7A12 s‖ * ce7Beta s *
          ∫ p in Ioi s, ce7Alpha p * ce7Alpha p * ‖ce7A12 p‖ / ce7Omega p :=
      mul_nonneg (sq_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun s _ ↦
        mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun p _ ↦
          div_nonneg (by positivity) (ce7Omega_bounds p).2.1.le))
    dsimp only
    calc ce7Omega t * (ce7Beta t ^ 2 * ∫ s in Ioi t,
            ce7Alpha s * ‖ce7A12 s‖ * ce7Beta s *
              ∫ p in Ioi s, ce7Alpha p * ce7Alpha p * ‖ce7A12 p‖ / ce7Omega p)
        ≤ 1 * (ce7Beta t ^ 2 * ((2 + t₀)⁻¹ * (Real.exp (-2 * t) / 2))) :=
          mul_le_mul (ce7Omega_bounds t).2.2 (mul_le_mul_of_nonneg_left hint_le (sq_nonneg _))
            hnn zero_le_one
      _ = (2 + t₀)⁻¹ / 2 * (Real.exp t ^ 2 * Real.exp (-2 * t)) := by dsimp [ce7Beta]; ring
      _ = (2 + t₀)⁻¹ / 2 := by rw [ce7_inv_exp_neg_two_cancel t, mul_one]
  linarith

private lemma ce7_P_tend :
    Tendsto
      (integralGainMatrix ce7Omega ce7Omega ce7Alpha ce7Beta ce7Alpha ce7Beta ce7A12 ce7A21)
      atTop (𝓝 0) := by
  have hP10_tend : Tendsto
      (fun t₀ ↦ integralGainOff ce7Omega ce7Omega ce7Alpha ce7Beta ce7Alpha ce7Beta ce7A12 t₀)
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun t₀ : ℝ ↦ (2 + t₀)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 2 tendsto_id)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
      (Eventually.of_forall fun _ ↦ integralGainOff_nonneg (fun _ _ ↦ (ce7Omega_bounds _).2.1.le)
        (fun _ _ ↦ (ce7Omega_bounds _).2.1.le) (fun _ _ ↦ (Real.exp_pos _).le)
        (fun _ _ ↦ (Real.exp_pos _).le) (fun _ _ ↦ (Real.exp_pos _).le)
        (fun _ _ ↦ (Real.exp_pos _).le))
      ((eventually_ge_atTop (0 : ℝ)).mono fun t₀ ht₀ ↦ (ce7_P10_le ht₀).2)
  have hmat :
      integralGainMatrix ce7Omega ce7Omega ce7Alpha ce7Beta ce7Alpha ce7Beta ce7A12 ce7A21 =
        fun t₀ ↦ mat2x2 0 0
          (integralGainOff ce7Omega ce7Omega ce7Alpha ce7Beta ce7Alpha ce7Beta ce7A12 t₀) 0 :=
    funext ce7_P_mat
  rw [hmat]
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  revert i j; rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [mat2x2_apply_zero_zero, mat2x2_apply_zero_one, mat2x2_apply_one_zero,
    mat2x2_apply_one_one, Matrix.zero_apply]
  exact ⟨⟨tendsto_const_nhds, tendsto_const_nhds⟩, ⟨hP10_tend, tendsto_const_nhds⟩⟩

private lemma ce7_tail_dom {t : ℝ} (ht : 0 ≤ t) {C : ℝ} (_hC : 0 ≤ C) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici t))
    (hg_le : ∀ s, t ≤ s → |g s| ≤ C * (2 + max s 0) ^ 5) :
    IntegrableOn (fun s ↦ ce7Alpha s * ce7Alpha s * ‖ce7A12 s‖ * g s) (Ioi t) volume := by
  have hm : AEStronglyMeasurable
      (fun s ↦ ce7Alpha s * ce7Alpha s * ‖ce7A12 s‖ * g s) (volume.restrict (Ioi t)) :=
    (((by fun_prop : Continuous fun s ↦ ce7Alpha s * ce7Alpha s).continuousOn.mul
      ce7A12_continuous.norm.continuousOn).mul
      (hg_cont.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
  refine ((ce7_integrableOn_exp_mul_two_add_pow 2 ht).const_mul C).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : t < s)
  rw [ce7_alpha_sq s, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_norm, ce7A12_norm]
  have hp2 : (2 + max s 0)⁻¹ ^ 3 * (2 + max s 0) ^ 5 = (2 + max s 0) ^ 2 := by
    have hpos : 0 < 2 + max s 0 := by linarith [le_max_right s (0 : ℝ)]
    field_simp [hpos.ne']
  calc Real.exp (-2 * s) * (2 + max s 0)⁻¹ ^ 3 * |g s|
      ≤ Real.exp (-2 * s) * (2 + max s 0)⁻¹ ^ 3 * (C * (2 + max s 0) ^ 5) := by
        gcongr; exact hg_le s hs.le
    _ = C * (Real.exp (-2 * s) * (2 + max s 0) ^ 2) := by rw [← hp2]; ring

private lemma ce7_adm {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    IsIntegralGainAdmissible ce7Q ce7Q ce7Omega ce7Omega ce7Alpha ce7Beta ce7Alpha
      ce7Alpha ce7Beta ce7Alpha ce7A12 ce7A21 t₀ := by
  have hdiag_eq (s : ℝ) :
      hDiag₁ ce7Q ce7Q ce7Omega ce7Omega ce7Alpha ce7Beta ce7Alpha ce7Beta
        ce7A12 ce7A21 t₀ s = 1 / (2 * ce7Omega s) := by
    simp only [hDiag₁_def, ce7_P_mat t₀, ce7_weightedSup_omega_g t₀,
      mat2x2_apply_one_one, mat2x2_apply_zero_one, mat2x2_trace, mat2x2_det]; ring
  have hdiag_cont : ContinuousOn (hDiag₁ ce7Q ce7Q ce7Omega ce7Omega ce7Alpha ce7Beta ce7Alpha
      ce7Beta ce7A12 ce7A21 t₀) (Ici t₀) :=
    ContinuousOn.congr (continuousOn_const.div (continuousOn_const.mul
      ce7Omega_continuous.continuousOn) fun s _ ↦ by
        change (2 : ℝ) * ce7Omega s ≠ 0; linarith [(ce7Omega_bounds s).2.1])
      fun s _ ↦ hdiag_eq s
  rw [isIntegralGainAdmissible_def]
  refine ⟨fun t _ ↦ ce7_q_exp_int t, fun t _ ↦ ce7_q_exp_int t,
    fun t _ ↦ ce7_q_exp_int t, fun t _ ↦ ce7_q_exp_int t,
    ce7_bdd_g t₀, ce7_bdd_g t₀,
    fun s hs ↦ ce7_inner12_int (ht₀.trans hs),
    fun s _ ↦ by simp [ce7A21], fun t _ ↦ by simp [ce7A21], fun t _ ↦ by simp [ce7A21],
    fun t ht ↦ ce7_outer_int (ht₀.trans ht), fun t _ ↦ by simp [ce7A21],
    by simp [ce7A21, nonempty_Ici.image_const], by simp [ce7A21, nonempty_Ici.image_const],
    ⟨1 / 2, by
      rintro _ ⟨t, ht, rfl⟩
      have ht0 : 0 ≤ t := ht₀.trans ht
      have hint_le : ∫ s in Ioi t, ce7Alpha s * ‖ce7A12 s‖ * ce7Beta s *
            ∫ p in Ioi s, ce7Alpha p * ce7Alpha p * ‖ce7A12 p‖ / ce7Omega p ≤
          Real.exp (-2 * t) / 2 := by
        have h := setIntegral_mono_on (ce7_outer_int ht0)
          (ceExt_integrableOn_Ioi_exp_neg_mul (c := 2) (by norm_num) t) measurableSet_Ioi
          fun s hs ↦ ce7_outer_pt (ht0.trans hs.le)
        rwa [ceExt_integral_Ioi_exp_neg_mul (c := 2) (by norm_num) t] at h
      have hnn : 0 ≤ ce7Beta t ^ 2 * ∫ s in Ioi t,
          ce7Alpha s * ‖ce7A12 s‖ * ce7Beta s *
            ∫ p in Ioi s, ce7Alpha p * ce7Alpha p * ‖ce7A12 p‖ / ce7Omega p :=
        mul_nonneg (sq_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun s _ ↦
          mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun p _ ↦
            div_nonneg (by positivity) (ce7Omega_bounds p).2.1.le))
      dsimp only
      calc ce7Omega t * (ce7Beta t ^ 2 * ∫ s in Ioi t,
              ce7Alpha s * ‖ce7A12 s‖ * ce7Beta s *
                ∫ p in Ioi s, ce7Alpha p * ce7Alpha p * ‖ce7A12 p‖ / ce7Omega p)
          ≤ 1 * (ce7Beta t ^ 2 * (Real.exp (-2 * t) / 2)) :=
            mul_le_mul (ce7Omega_bounds t).2.2 (mul_le_mul_of_nonneg_left hint_le (sq_nonneg _))
              hnn zero_le_one
        _ = 1 / 2 := by rw [one_mul, ← mul_div_assoc, ce7_inv_exp_neg_two_cancel t]⟩,
    by simp [ce7A21, nonempty_Ici.image_const], ?_⟩
  intro t ht
  have heq : EqOn
      (fun s ↦ ce7Alpha s * ce7Alpha s *
        (‖ce7A12 s‖ * hDiag₁ ce7Q ce7Q ce7Omega ce7Omega ce7Alpha ce7Beta ce7Alpha ce7Beta
          ce7A12 ce7A21 t₀ s +
         ‖ce7A21 s‖ * hDiag₂ ce7Q ce7Q ce7Omega ce7Omega ce7Alpha ce7Beta ce7Alpha ce7Beta
          ce7A12 ce7A21 t₀ s))
      (fun s ↦ ce7Alpha s * ce7Alpha s * ‖ce7A12 s‖ *
        hDiag₁ ce7Q ce7Q ce7Omega ce7Omega ce7Alpha ce7Beta ce7Alpha ce7Beta
          ce7A12 ce7A21 t₀ s) (Ioi t) := fun s _ ↦ by simp [ce7A21]; ring
  refine (ce7_tail_dom (ht₀.trans ht) (C := 1 / 2) (by norm_num)
    (hdiag_cont.mono (Ici_subset_Ici.mpr ht)) fun s _ ↦ ?_).congr_fun
    (fun s hs ↦ (heq hs).symm) measurableSet_Ioi
  rw [hdiag_eq s, abs_of_nonneg (div_nonneg zero_le_one (by linarith [(ce7Omega_bounds s).2.1]))]
  have hp0 : 0 < 2 + max s 0 := by linarith [le_max_right s (0 : ℝ)]
  calc 1 / (2 * ce7Omega s)
      ≤ 1 / (2 * (2 + max s 0)⁻¹ ^ 5) :=
        one_div_le_one_div_of_le (by positivity) (by linarith [(ce7Omega_bounds s).1])
    _ = (1 / 2) * (2 + max s 0) ^ 5 := by field_simp [hp0.ne']

private lemma ce7_tail_w {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s ↦ ce7Alpha s * ce7Alpha s * ce7W s * (‖ce7A12 s‖ + ‖ce7A21 s‖))
      (Ioi t) volume := by
  have heq : EqOn (fun s ↦ ce7Alpha s * ce7Alpha s * ce7W s * (‖ce7A12 s‖ + ‖ce7A21 s‖))
      (fun s ↦ ce7Alpha s * ce7Alpha s * ‖ce7A12 s‖ * ce7W s) (Ioi t) := fun s _ ↦ by
    simp [ce7A21]; ring
  refine (ce7_tail_dom ht (C := 2) zero_le_two (ce7W_cont.mono (Ici_subset_Ici.mpr ht))
    fun s _ ↦ ?_).congr_fun (fun s hs ↦ (heq hs).symm) measurableSet_Ioi
  rw [ce7W_eq s, abs_of_nonneg (div_nonneg zero_le_two (ce7Omega_bounds s).2.1.le)]
  have hp0 : 0 < 2 + max s 0 := by linarith [le_max_right s (0 : ℝ)]
  calc 2 / ce7Omega s
      ≤ 2 / (2 + max s 0)⁻¹ ^ 5 :=
        div_le_div_of_nonneg_left zero_le_two (by positivity) (ce7Omega_bounds s).1
    _ = 2 * (2 + max s 0) ^ 5 := by field_simp [hp0.ne']

private lemma ce7_outer_div :
    Tendsto (fun t ↦ ∫ r in 0..t, min (ce7Q r) (ce7Q r) / (ce7W r * (1 + ce7Beta r * ce7Beta r *
      ∫ s in Ioi r, ce7Alpha s * ce7Alpha s * (‖ce7A12 s‖ + ‖ce7A21 s‖)))) atTop atTop := by
  let f_out : ℝ → ℝ := fun r ↦ min (ce7Q r) (ce7Q r) / (ce7W r * (1 + ce7Beta r * ce7Beta r *
    ∫ s in Ioi r, ce7Alpha s * ce7Alpha s * (‖ce7A12 s‖ + ‖ce7A21 s‖)))
  have hint0 :
      IntegrableOn (fun s ↦ ce7Alpha s * ce7Alpha s * (‖ce7A12 s‖ + ‖ce7A21 s‖))
        (Ioi 0) volume := by
    have hcA21 : Continuous (fun _ : ℝ ↦ ‖ce7A21 0‖) := continuous_const
    have hm : AEStronglyMeasurable
        (fun s ↦ ce7Alpha s * ce7Alpha s * (‖ce7A12 s‖ + ‖ce7A21 s‖))
        (volume.restrict (Ioi 0)) :=
      ((by fun_prop : Continuous fun s ↦ ce7Alpha s * ce7Alpha s).mul
        (ce7A12_continuous.norm.add hcA21)).aestronglyMeasurable
    refine (ceExt_integrableOn_Ioi_exp_neg_mul (c := 2) (by norm_num) 0).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (by positivity)), ce7_alpha_sq s]
    simp only [ce7A21, norm_zero, add_zero, ce7A12_norm]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (pow_le_one₀ (by positivity)
      (inv_le_one_of_one_le₀ (by linarith [le_max_right s (0 : ℝ)])))
  have hf_cont : ContinuousOn f_out (Ici 0) := by
    have hden_c : ContinuousOn (fun r ↦ ce7W r * (1 + ce7Beta r * ce7Beta r *
        ∫ s in Ioi r, ce7Alpha s * ce7Alpha s * (‖ce7A12 s‖ + ‖ce7A21 s‖))) (Ici 0) :=
      ce7W_cont.mul (continuousOn_const.add (((by fun_prop : Continuous ce7Beta).continuousOn.mul
        (by fun_prop : Continuous ce7Beta).continuousOn).mul
        (continuousOn_setIntegral_Ioi hint0)))
    have hq_c : ContinuousOn (fun r ↦ min (ce7Q r) (ce7Q r)) (Ici 0) := by
      dsimp only [ce7Q]; rw [show (fun _ : ℝ ↦ min (1 : ℝ) 1) = fun _ ↦ (1 : ℝ) by ext; simp]
      exact continuousOn_const
    refine hq_c.div hden_c fun r _ ↦ ?_
    have hi_nn : 0 ≤ ∫ s in Ioi r, ce7Alpha s * ce7Alpha s * (‖ce7A12 s‖ + ‖ce7A21 s‖) :=
      setIntegral_nonneg measurableSet_Ioi fun s _ ↦ by positivity
    have hw_pos := ce7W_pos r
    positivity
  have hf_nn (r : ℝ) : 0 ≤ f_out r := by
    have hw_pos := ce7W_pos r
    have hi_nn : 0 ≤ ∫ s in Ioi r, ce7Alpha s * ce7Alpha s * (‖ce7A12 s‖ + ‖ce7A21 s‖) :=
      setIntegral_nonneg measurableSet_Ioi fun s _ ↦ by positivity
    dsimp [f_out, ce7Q]; positivity
  have hf_mid (k : ℕ) {r : ℝ} (hr1 : (k : ℝ) + 1 / 3 ≤ r) (hr2 : r ≤ (k : ℝ) + 2 / 3) :
      1 / 6 ≤ f_out r := by
    have hr0 : 0 ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hw4 : ce7W r ≤ 4 := by
      rw [ce7W_eq r]; exact (div_le_iff₀ (ce7Omega_bounds r).2.1).mpr
        (by linarith [ce7Omega_ge_half hr1 hr2])
    have hi_le : ∫ s in Ioi r, ce7Alpha s * ce7Alpha s * (‖ce7A12 s‖ + ‖ce7A21 s‖) ≤
        Real.exp (-2 * r) / 2 := by
      have hm := setIntegral_mono_on (hint0.mono_set (Ioi_subset_Ioi hr0))
        (ceExt_integrableOn_Ioi_exp_neg_mul (c := 2) (by norm_num) r)
        measurableSet_Ioi fun s _ ↦ by
          rw [ce7_alpha_sq s]; simp only [ce7A21, norm_zero, add_zero, ce7A12_norm]
          exact mul_le_of_le_one_right (Real.exp_pos _).le (pow_le_one₀ (by positivity)
            (inv_le_one_of_one_le₀ (by linarith [le_max_right s (0 : ℝ)])))
      rwa [ceExt_integral_Ioi_exp_neg_mul (c := 2) (by norm_num) r] at hm
    have hj_le : ce7Beta r * ce7Beta r *
        ∫ s in Ioi r, ce7Alpha s * ce7Alpha s * (‖ce7A12 s‖ + ‖ce7A21 s‖) ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hi_le (mul_nonneg (Real.exp_pos r).le (Real.exp_pos r).le)
      refine this.trans_eq ?_
      rw [← sq, ← mul_div_assoc, ce7_inv_exp_neg_two_cancel r, one_div]
    have hw_pos := ce7W_pos r
    have hi_nn : 0 ≤ ∫ s in Ioi r, ce7Alpha s * ce7Alpha s * (‖ce7A12 s‖ + ‖ce7A21 s‖) :=
      setIntegral_nonneg measurableSet_Ioi fun s _ ↦ by positivity
    have hden_le : ce7W r * (1 + ce7Beta r * ce7Beta r *
        ∫ s in Ioi r, ce7Alpha s * ce7Alpha s * (‖ce7A12 s‖ + ‖ce7A21 s‖)) ≤ 6 := by nlinarith
    dsimp [f_out, ce7Q]; rw [min_self]
    exact (by norm_num : (1 / 6 : ℝ) ≤ 1 / 6).trans
      (one_div_le_one_div_of_le (by positivity) hden_le)
  have hstep_k (k : ℕ) : 1 / 18 ≤ ∫ r in (k : ℝ)..((k : ℝ) + 1), f_out r := by
    have hiv : IntervalIntegrable f_out volume (k : ℝ) ((k : ℝ) + 1) :=
      (hf_cont.mono (Icc_subset_Ici_self.trans
        (Ici_subset_Ici.mpr (Nat.cast_nonneg k)))).intervalIntegrable_of_Icc (by linarith)
    have hm1 : (k : ℝ) + 1 / 3 ∈ uIcc (k : ℝ) ((k : ℝ) + 1) := by
      rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩
    have hm2 : (k : ℝ) + 2 / 3 ∈ uIcc ((k : ℝ) + 1 / 3) ((k : ℝ) + 1) := by
      rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩
    have hiv23 := hiv.mono_set (uIcc_subset_uIcc_right hm1)
    have hiv2 := hiv23.mono_set (uIcc_subset_uIcc_left hm2)
    have hs1 := intervalIntegral.integral_add_adjacent_intervals
      (hiv.mono_set (uIcc_subset_uIcc_left hm1)) hiv23
    have hs2 := intervalIntegral.integral_add_adjacent_intervals
      hiv2 (hiv23.mono_set (uIcc_subset_uIcc_right hm2))
    have h1nn : 0 ≤ ∫ r in (k : ℝ)..((k : ℝ) + 1 / 3), f_out r :=
      intervalIntegral.integral_nonneg (by linarith) fun r _ ↦ hf_nn r
    have h3nn : 0 ≤ ∫ r in ((k : ℝ) + 2 / 3)..((k : ℝ) + 1), f_out r :=
      intervalIntegral.integral_nonneg (by linarith) fun r _ ↦ hf_nn r
    have h2ge : 1 / 18 ≤ ∫ r in ((k : ℝ) + 1 / 3)..((k : ℝ) + 2 / 3), f_out r := by
      have hc : (1 / 18 : ℝ) = ∫ _ in ((k : ℝ) + 1 / 3)..((k : ℝ) + 2 / 3), (1 / 6 : ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [hc]
      exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hiv2
        fun r hr ↦ hf_mid k hr.1 hr.2
    linarith
  have hnat (n : ℕ) : (n : ℝ) / 18 ≤ ∫ r in (0 : ℝ)..(n : ℝ), f_out r := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hiv0n : IntervalIntegrable f_out volume 0 (n : ℝ) :=
        (hf_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (Nat.cast_nonneg n)
      have hivns : IntervalIntegrable f_out volume (n : ℝ) ((n : ℝ) + 1) :=
        (hf_cont.mono (Icc_subset_Ici_self.trans
          (Ici_subset_Ici.mpr (Nat.cast_nonneg n)))).intervalIntegrable_of_Icc (by linarith)
      have hadd := intervalIntegral.integral_add_adjacent_intervals hiv0n hivns
      push_cast; linarith [hstep_k n]
  have hlim_lin : Tendsto (fun t : ℝ ↦ (t - 1) / 18) atTop atTop :=
    ((tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).atTop_div_const
      (by norm_num : (0 : ℝ) < 18)).congr fun t ↦ by dsimp only [id_eq]; ring
  refine tendsto_atTop_mono' atTop ?_ hlim_lin
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  let n : ℕ := ⌊t⌋₊
  have hn_le : (n : ℝ) ≤ t := Nat.floor_le ht
  have hlt_n1 : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
  have hiv0n : IntervalIntegrable f_out volume 0 (n : ℝ) :=
    (hf_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (Nat.cast_nonneg n)
  have hivnt : IntervalIntegrable f_out volume (n : ℝ) t :=
    (hf_cont.mono (Icc_subset_Ici_self.trans
      (Ici_subset_Ici.mpr (Nat.cast_nonneg n)))).intervalIntegrable_of_Icc hn_le
  have hadd := intervalIntegral.integral_add_adjacent_intervals hiv0n hivnt
  have hrem : 0 ≤ ∫ r in (n : ℝ)..t, f_out r :=
    intervalIntegral.integral_nonneg hn_le fun r _ ↦ hf_nn r
  change (t - 1) / 18 ≤ ∫ r in (0 : ℝ)..t, f_out r
  linarith [hnat n]

private lemma ce7_inner_bdd :
    BddAbove ((fun t ↦ ∫ r in 0..t, min (ce7Q r) (ce7Q r) / (ce7W r + ce7Beta r * ce7Beta r *
      ∫ s in Ioi r, ce7Alpha s * ce7Alpha s * ce7W s * (‖ce7A12 s‖ + ‖ce7A21 s‖))) '' Ici 0) := by
  let f_in : ℝ → ℝ := fun r ↦ min (ce7Q r) (ce7Q r) / (ce7W r + ce7Beta r * ce7Beta r *
    ∫ s in Ioi r, ce7Alpha s * ce7Alpha s * ce7W s * (‖ce7A12 s‖ + ‖ce7A21 s‖))
  have hf_cont : ContinuousOn f_in (Ici 0) := by
    have hden_c : ContinuousOn (fun r ↦ ce7W r + ce7Beta r * ce7Beta r *
        ∫ s in Ioi r, ce7Alpha s * ce7Alpha s * ce7W s * (‖ce7A12 s‖ + ‖ce7A21 s‖)) (Ici 0) :=
      ce7W_cont.add (((by fun_prop : Continuous ce7Beta).continuousOn.mul
        (by fun_prop : Continuous ce7Beta).continuousOn).mul
        (continuousOn_setIntegral_Ioi (ce7_tail_w le_rfl)))
    have hq_c : ContinuousOn (fun r ↦ min (ce7Q r) (ce7Q r)) (Ici 0) := by
      dsimp only [ce7Q]; rw [show (fun _ : ℝ ↦ min (1 : ℝ) 1) = fun _ ↦ (1 : ℝ) by ext; simp]
      exact continuousOn_const
    refine hq_c.div hden_c fun r _ ↦ ?_
    have hi_nn : 0 ≤ ∫ s in Ioi r, ce7Alpha s * ce7Alpha s * ce7W s *
        (‖ce7A12 s‖ + ‖ce7A21 s‖) :=
      setIntegral_nonneg measurableSet_Ioi fun s _ ↦ by have := (ce7W_pos s).le; positivity
    linarith [ce7W_pos r, mul_nonneg (mul_nonneg (Real.exp_pos r).le (Real.exp_pos r).le) hi_nn]
  have hf_le (r : ℝ) (hr : 0 ≤ r) : f_in r ≤ (2 * Real.exp 2) * (2 + r)⁻¹ ^ 2 := by
    let k : ℕ := ⌊r⌋₊
    have hk_le : (k : ℝ) ≤ r := Nat.floor_le hr
    have hr_lt : r < (k : ℝ) + 1 := Nat.lt_floor_add_one r
    have hi_nn : 0 ≤ ∫ s in Ioi r, ce7Alpha s * ce7Alpha s * ce7W s *
        (‖ce7A12 s‖ + ‖ce7A21 s‖) :=
      setIntegral_nonneg measurableSet_Ioi fun s _ ↦ by have := (ce7W_pos s).le; positivity
    rcases le_or_gt r ((k : ℝ) + 1 / 4) with hr_dip | hr_nodip
    · have hw_eq_r : ce7W r = 2 * (2 + r) ^ 5 := by
        rw [ce7W_eq r, ce7Omega_eq_inv_pow_five hk_le hr_dip]
        have hr2 : 0 < 2 + r := by linarith
        field_simp [hr2.ne']
      have hw_ge : (2 + r) ^ 2 ≤ ce7W r := by
        rw [hw_eq_r]
        have hpow5 : (2 + r) ^ 2 ≤ (2 + r) ^ 5 :=
          calc (2 + r) ^ 2 = (2 + r) ^ 2 * 1 := (mul_one _).symm
            _ ≤ (2 + r) ^ 2 * (2 + r) ^ 3 :=
                mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (by positivity)
            _ = (2 + r) ^ 5 := by ring
        linarith [show 0 ≤ (2 + r) ^ 5 by positivity]
      have hf1 : f_in r ≤ (2 + r)⁻¹ ^ 2 := by
        dsimp [f_in, ce7Q]; rw [min_self]
        calc 1 / (ce7W r + ce7Beta r * ce7Beta r *
                ∫ s in Ioi r, ce7Alpha s * ce7Alpha s * ce7W s * (‖ce7A12 s‖ + ‖ce7A21 s‖))
            ≤ 1 / ce7W r := one_div_le_one_div_of_le (ce7W_pos r)
              (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (Real.exp_pos _).le
                (Real.exp_pos _).le) hi_nn))
          _ ≤ 1 / (2 + r) ^ 2 := one_div_le_one_div_of_le (by positivity) hw_ge
          _ = (2 + r)⁻¹ ^ 2 := by rw [inv_pow, one_div]
      have he2 : 1 ≤ 2 * Real.exp 2 := by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)]
      exact hf1.trans (by nlinarith [show 0 ≤ (2 + r)⁻¹ ^ 2 by positivity])
    · have hsub_Ioi : Ioo ((k : ℝ) + 1) ((k : ℝ) + 5 / 4) ⊆ Ioi r :=
        fun s hs ↦ lt_of_lt_of_le hr_lt hs.1.le
      have hlow_pt : ∀ s ∈ Ioo ((k : ℝ) + 1) ((k : ℝ) + 5 / 4),
          Real.exp (-2 * ((k : ℝ) + 5 / 4)) * (2 * (2 + r) ^ 2) ≤
            ce7Alpha s * ce7Alpha s * ce7W s * (‖ce7A12 s‖ + ‖ce7A21 s‖) := fun s hs ↦ by
        have hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) k, hs.1]
        have hsk1 : ((k + 1 : ℕ) : ℝ) ≤ s := by push_cast; linarith [hs.1]
        have hsk2 : s ≤ ((k + 1 : ℕ) : ℝ) + 1 / 4 := by push_cast; linarith [hs.2]
        have hw_s : ce7W s = 2 * (2 + s) ^ 5 := by
          rw [ce7W_eq s, ce7Omega_eq_inv_pow_five hsk1 hsk2]
          have hs2 : 0 < 2 + s := by linarith
          field_simp [hs2.ne']
        have hprod_s : ce7W s * (‖ce7A12 s‖ + ‖ce7A21 s‖) = 2 * (2 + s) ^ 2 := by
          simp only [ce7A21, norm_zero, add_zero, ce7A12_norm, max_eq_left hs0]
          rw [hw_s]; have hs2 : 0 < 2 + s := by linarith
          field_simp [hs2.ne']
        have hexp_s : Real.exp (-2 * ((k : ℝ) + 5 / 4)) ≤ ce7Alpha s * ce7Alpha s := by
          rw [ce7_alpha_sq s]; exact Real.exp_le_exp.mpr (by linarith [hs.2])
        have hsr : 2 * (2 + r) ^ 2 ≤ 2 * (2 + s) ^ 2 := by
          have hrs : r ≤ s := (hr_lt.trans hs.1).le
          nlinarith
        rw [mul_assoc, hprod_s]
        exact mul_le_mul hexp_s hsr (by positivity)
          (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      have hmono1 := setIntegral_mono_set (ce7_tail_w hr)
        (Eventually.of_forall fun s ↦ by
          have := (ce7W_pos s).le
          positivity) hsub_Ioi.eventuallySubset
      have hmono2 := setIntegral_mono_on
        (continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        ((ce7_tail_w hr).mono_set hsub_Ioi) measurableSet_Ioo hlow_pt
      have hconst : ∫ _ in Ioo ((k : ℝ) + 1) ((k : ℝ) + 5 / 4),
          Real.exp (-2 * ((k : ℝ) + 5 / 4)) * (2 * (2 + r) ^ 2) =
          (1 / 4) * (Real.exp (-2 * ((k : ℝ) + 5 / 4)) * (2 * (2 + r) ^ 2)) := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]; ring
      have hexp_r :
          Real.exp (-2) ≤ ce7Beta r * ce7Beta r * Real.exp (-2 * ((k : ℝ) + 5 / 4)) := by
        dsimp [ce7Beta]; rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      have hmul := mul_le_mul_of_nonneg_left (hconst.symm.trans_le (hmono2.trans hmono1))
        (mul_nonneg (Real.exp_pos r).le (Real.exp_pos r).le)
      have hj_ge : (Real.exp (-2) / 2) * (2 + r) ^ 2 ≤
          ce7Beta r * ce7Beta r *
            ∫ s in Ioi r, ce7Alpha s * ce7Alpha s * ce7W s * (‖ce7A12 s‖ + ‖ce7A21 s‖) :=
        calc (Real.exp (-2) / 2) * (2 + r) ^ 2
            = (1 / 4) * (Real.exp (-2) * (2 * (2 + r) ^ 2)) := by ring
          _ ≤ (1 / 4) * ((ce7Beta r * ce7Beta r * Real.exp (-2 * ((k : ℝ) + 5 / 4))) *
                (2 * (2 + r) ^ 2)) := by gcongr
          _ = ce7Beta r * ce7Beta r *
                ((1 / 4) * (Real.exp (-2 * ((k : ℝ) + 5 / 4)) * (2 * (2 + r) ^ 2))) := by ring
          _ ≤ _ := hmul
      have hlow_den : (Real.exp (-2) / 2) * (2 + r) ^ 2 ≤
          ce7W r + ce7Beta r * ce7Beta r *
            ∫ s in Ioi r, ce7Alpha s * ce7Alpha s * ce7W s * (‖ce7A12 s‖ + ‖ce7A21 s‖) := by
        linarith [ce7W_pos r]
      dsimp [f_in, ce7Q]; rw [min_self]
      calc 1 / (ce7W r + ce7Beta r * ce7Beta r *
              ∫ s in Ioi r, ce7Alpha s * ce7Alpha s * ce7W s * (‖ce7A12 s‖ + ‖ce7A21 s‖))
          ≤ 1 / ((Real.exp (-2) / 2) * (2 + r) ^ 2) :=
            one_div_le_one_div_of_le (by positivity) hlow_den
        _ = (2 * Real.exp 2) * (2 + r)⁻¹ ^ 2 := by
            rw [Real.exp_neg]; have h2 : (2 + r) ≠ 0 := by linarith
            field_simp [h2]
  refine ⟨Real.exp 2, ?_⟩
  rintro _ ⟨t, (ht : 0 ≤ t), rfl⟩
  have hiv1 : IntervalIntegrable f_in volume 0 t :=
    (hf_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have hiv2 : IntervalIntegrable (fun r ↦ (2 * Real.exp 2) * (2 + r)⁻¹ ^ 2) volume 0 t :=
    (((((continuousOn_const.add continuousOn_id).inv₀
      fun r hr ↦ by change (2 : ℝ) + r ≠ 0; linarith [hr.1]).pow 2).const_mul
      (2 * Real.exp 2))).intervalIntegrable_of_Icc ht
  have hmono := intervalIntegral.integral_mono_on ht hiv1 hiv2 fun r hr ↦ hf_le r hr.1
  rw [intervalIntegral.integral_const_mul, ce7_inv_two_add_sq_integral t ht] at hmono
  have hpos : 0 ≤ (2 + t)⁻¹ := inv_nonneg.mpr (by linarith)
  nlinarith [Real.exp_pos 2]

private lemma ce7_fin_lt :
    sSup ((fun r ↦ ce7Omega r * gWeight ce7Q ce7Alpha ce7Beta r) '' Icc 0 (1 / 4)) <
      weightedSup ce7Omega (gWeight ce7Q ce7Alpha ce7Beta) 0 := by
  rw [ce7_weightedSup_omega_g 0]
  have hne : ((fun r ↦ ce7Omega r * gWeight ce7Q ce7Alpha ce7Beta r) '' Icc 0 (1 / 4)).Nonempty :=
    ⟨ce7Omega 0 * gWeight ce7Q ce7Alpha ce7Beta 0, 0, ⟨le_rfl, by norm_num⟩, rfl⟩
  have hsup : sSup ((fun r ↦ ce7Omega r * gWeight ce7Q ce7Alpha ce7Beta r) ''
      Icc 0 (1 / 4)) ≤ 1 / 64 := by
    refine csSup_le hne ?_
    rintro _ ⟨r, hr, rfl⟩
    dsimp only [ce7Q, ce7Alpha, ce7Beta]
    rw [ce7Omega_eq_inv_pow_five (k := 0) (by simpa using hr.1) (by simpa using hr.2),
      (ce7_phi_g_eq r).2]
    have hinv : (2 + r)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith [hr.1])
    have hpow : (2 + r)⁻¹ ^ 5 ≤ (1 / 2 : ℝ) ^ 5 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (by linarith [hr.1])) hinv 5
    linarith
  linarith

/-- **Counterexample 6 (`main.tex` lines 525, 530, 550–552, Corollary 1)**: on `H₁ = H₂ = ℝ` with
`K = ProperCone.positive ℝ ℝ`, `A₁₁ = A₂₂ = -id`, `A₂₁ = 0`, `A₁₂(s) = (2 + max s 0)⁻³ • id`,
`q₁ = q₂ = 1`, `αᵢ(t) = δᵢ(t) = e^{-t}`, `βᵢ(s) = γᵢ(s) = e^s`, and admissible periodic-dip
weight `ω₁ = ω₂ = ω` (`ce7Omega`, reaching `(2 + t)⁻⁵` on `[k, k + 1/4]` and `≥ 1/2` on
`[k + 1/3, k + 2/3]` with `ω(k + 1/2) = 1`):
all standing side hypotheses of Corollary 1 hold (`IsWazewskiSystem`, `IsDecoupledEvolutionBound`,
`IsAdmissibleWeight`, `∀ t₀ ≥ 0, IsIntegralGainAdmissible`, `Π(t₀) → 0`,
`∀ t₀ ≥ 0, perronRoot (Π(t₀)) = 0 < 1`, `inf φ ≥ 1/2 > 0`, and `htail_int`), while:
(a) the outer-`w(t)` `\eqref{divergence}` integral (`main.tex` line 525) diverges to `+∞`, whereas
    the corrected inner-`w(s)` integral (`main.tex` line 551) stays uniformly bounded on `[0, ∞)`
    (failing to diverge); and
(b) the finite-horizon supremum `‖g₁‖_{ω₁, 1/4}` (`main.tex` line 530) is strictly smaller than
    `weightedSup ω₁ g₁ 0`. -/
theorem corollary_integrand_placement_counterexample :
    ∃ (ω : ℝ → ℝ) (A₁₂ : ℝ → ℝ →L[ℝ] ℝ),
      let K : ProperCone ℝ ℝ := ProperCone.positive ℝ ℝ
      let A₁₁ : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ
      let A₂₂ : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ
      let A₂₁ : ℝ → ℝ →L[ℝ] ℝ := 0
      let α : ℝ → ℝ := fun r ↦ Real.exp (-r)
      let β : ℝ → ℝ := fun r ↦ Real.exp r
      let q : ℝ → ℝ := fun _ ↦ 1
      let w : ℝ → ℝ := corollaryWeight q q ω ω α β α β 0
      IsWazewskiSystem 0 A₁₁ K ∧ IsWazewskiSystem 0 A₂₂ K ∧
      IsLocBochnerIntegrableFrom 0 A₁₂ ∧ IsLocBochnerIntegrableFrom 0 A₂₁ ∧
      (∀ t : ℝ, 0 ≤ t → IsConePositiveOp K K (A₁₂ t)) ∧
      (∀ t : ℝ, 0 ≤ t → IsConePositiveOp K K (A₂₁ t)) ∧
      IsDecoupledEvolutionBound 0 A₁₁ α β β α ∧
      IsDecoupledEvolutionBound 0 A₂₂ α β β α ∧
      IsAdmissibleWeight 0 q ∧ IsAdmissibleWeight 0 ω ∧
      (∀ t₀ : ℝ, 0 ≤ t₀ →
        IsIntegralGainAdmissible q q ω ω α β α α β α A₁₂ A₂₁ t₀) ∧
      Tendsto (integralGainMatrix ω ω α β α β A₁₂ A₂₁) atTop (𝓝 0) ∧
      Matrix.perronRoot (0 : Matrix (Fin 2) (Fin 2) ℝ) < 1 ∧
      (∀ t₀ : ℝ, 0 ≤ t₀ →
        Matrix.perronRoot (integralGainMatrix ω ω α β α β A₁₂ A₂₁ t₀) = 0) ∧
      (∀ t : ℝ, 0 ≤ t → 1 / 2 ≤ min (phiWeight q β α t) (phiWeight q β α t)) ∧
      (∀ t : ℝ, 0 ≤ t →
        IntegrableOn (fun s ↦ α s * α s * w s * (‖A₁₂ s‖ + ‖A₂₁ s‖)) (Ioi t) volume) ∧
      Tendsto (fun t ↦ ∫ r in 0..t,
        min (q r) (q r) / (w r * (1 + β r * β r * ∫ s in Ioi r,
          α s * α s * (‖A₁₂ s‖ + ‖A₂₁ s‖)))) atTop atTop ∧
      BddAbove ((fun t ↦ ∫ r in 0..t,
        min (q r) (q r) / (w r + β r * β r * ∫ s in Ioi r,
          α s * α s * w s * (‖A₁₂ s‖ + ‖A₂₁ s‖))) '' Ici 0) ∧
      sSup ((fun r ↦ ω r * gWeight q α β r) '' Icc 0 (1 / 4)) <
        weightedSup ω (gWeight q α β) 0 := by
  refine ⟨ce7Omega, ce7A12, ?_⟩
  intro K A₁₁ A₂₂ A₂₁ α β q w
  have h12_loc : IsLocBochnerIntegrableFrom 0 ce7A12 :=
    ContinuousOn.isLocBochnerIntegrableFrom ce7A12_continuous.continuousOn
  have h21_loc : IsLocBochnerIntegrableFrom 0 A₂₁ :=
    ContinuousOn.isLocBochnerIntegrableFrom continuousOn_const
  have hpos12 : ∀ t : ℝ, 0 ≤ t → IsConePositiveOp K K (ce7A12 t) := fun t _ x hx ↦ by
    rw [ProperCone.mem_positive] at hx ⊢
    change 0 ≤ (2 + max t 0)⁻¹ ^ 3 * x
    exact mul_nonneg (by positivity) hx
  have hpos21 : ∀ t : ℝ, 0 ≤ t → IsConePositiveOp K K (A₂₁ t) :=
    fun _ _ ↦ isConePositiveOp_zero K K
  refine ⟨ce7_isWazewski_neg_id, ce7_isWazewski_neg_id, h12_loc, h21_loc, hpos12, hpos21,
    ce7_isDecoupledBound_neg_id, ce7_isDecoupledBound_neg_id,
    ⟨continuousOn_const, fun _ _ ↦ zero_lt_one⟩,
    ⟨ce7Omega_continuous.continuousOn, fun t _ ↦ (ce7Omega_bounds t).2.1⟩,
    fun t₀ ht₀ ↦ ce7_adm ht₀, ce7_P_tend, ?_, fun t₀ _ ↦ ce7_P_perron t₀,
    fun t _ ↦ by dsimp only [q, α, β]; rw [(ce7_phi_g_eq t).1, min_self],
    fun t ht ↦ ce7_tail_w ht, ce7_outer_div, ce7_inner_bdd, ce7_fin_lt⟩
  rw [perronRoot_fin_two_eq (M := (0 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ _ ↦ le_rfl)]; norm_num

end Counterexample6

end Papers.arxiv_2503_09471
