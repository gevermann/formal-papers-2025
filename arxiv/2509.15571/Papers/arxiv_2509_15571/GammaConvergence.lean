module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Elamvazhuthi, Sachin Shivakumar,
   "Uniform Sampling from the Reachable Set Using Optimal Transport", arXiv:2509.15571,
   https://arxiv.org/abs/2509.15571. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_15571.DensityEnergyConvergence
public import TauCeti.Topology.Semicontinuity.GammaConvergence

import PaperLib.MeasureTheory.OptimalTransport.EmpiricalLimit
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Empirical
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence
import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# $\Gamma$-Convergence and Convergence of Minimizers for Reachable-Set Optimal Transport

This module formalizes the $\Gamma$-convergence hierarchy (`prop:gamma1` (i)–(vi)) and convergence
of minimizers (`prop:OTsamp-conv` (i)–(iii)) from Section III of Karthik Elamvazhuthi and Sachin
Shivakumar, *Uniform Sampling from the Reachable Set Using Optimal Transport* (`arXiv:2509.15571`).

## Main declarations

* `prop_gamma1_i`, `prop_gamma1_ii`, `tendstoGamma_rotEps_rot`: $\Gamma$-convergence of the shifted
  penalized functionals $\mathcal{E}_\varepsilon - \frac{1}{c\varepsilon}$ to $\mathcal{E}$ as
  $\varepsilon \downarrow 0$ in `EReal`.
* `prop_gamma1_iii`, `prop_gamma1_iv`, `tendstoGamma_rotEpsDelta_rotEps`: $\Gamma$-convergence of
  $\mathcal{E}_{\varepsilon,\delta}$ to $\mathcal{E}_\varepsilon$ as $\delta \to 0$ (using
  `l2DensityEnergy_le_liminf_mollifiedDensityEnergy` and `mollifiedDensityEnergy_le_l2DensityEnergy`
  from `DensityEnergyConvergence`).
* `lowerSemicontinuous_rotEpsDeltaEnergy`, `extendedParticleEnergy`, `prop_gamma1_v_seq`,
  `prop_gamma1_v`, `prop_gamma1_v_extended`, `exists_empirical_tendsto_particleEnergy`,
  `prop_gamma1_vi`, `tendstoGamma_extendedParticle_rotEpsDelta`: $\Gamma$-convergence of the
  $N$-particle empirical energies $\mathcal{E}_{\varepsilon,\delta,N}$ to
  $\mathcal{E}_{\varepsilon,\delta}$ as $N \to \infty$, with the i.i.d. empirical-measure + SLLN
  recovery sequence construction.
* `nonempty_symmetricPositiveMollifier`, `not_prop_gamma1_vi_const_sequence_empirical`: concrete
  counterexample showing failure of the constant-sequence $\limsup$ inequality on non-atomic plans
  for the extended particle functional.
* `prop_OTsamp_conv_i`, `prop_OTsamp_conv_ii`, `prop_OTsamp_conv_iii`: subsequential convergence
  of minimizers across all three levels and full-sequence narrow convergence of terminal
  pushforwards $E_\#\mathbb{P}_\varepsilon \rightharpoonup m_R$.

## Source correspondence

* Section III (`prop:gamma1` (i)–(ii)): `prop_gamma1_i`, `prop_gamma1_ii`,
  `tendstoGamma_rotEps_rot`.
* Section III (`prop:gamma1` (iii)–(iv)): `prop_gamma1_iii`, `prop_gamma1_iv`,
  `tendstoGamma_rotEpsDelta_rotEps`.
* Section III (`prop:gamma1` (v)–(vi)): `prop_gamma1_v`, `prop_gamma1_vi`,
  `tendstoGamma_extendedParticle_rotEpsDelta`, `not_prop_gamma1_vi_const_sequence_empirical`.
* Section III (`prop:OTsamp-conv` (i)–(iii)): `prop_OTsamp_conv_i`, `prop_OTsamp_conv_ii`,
  `prop_OTsamp_conv_iii`.

## Formalization Notes

* `prop:gamma1`(vi) in the source paper states the recovery $\limsup$ inequality along the constant
  sequence $\mathbb{P}$ for $\mathcal{E}_N(\mathbb{P})$, which is `⊤` whenever $\mathbb{P}$ is not
  an $N$-particle empirical measure (`not_prop_gamma1_vi_const_sequence_empirical`). The repaired
  theorem `prop_gamma1_vi` constructs an $N$-particle empirical recovery sequence via Varadarajan's
  theorem (`TauCeti.tendsto_wassersteinEDist_empiricalMeasure_ae`) and the strong law of large
  numbers (`ProbabilityTheory.strong_law_ae`).
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2509_15571

/-! ### Extended-Real Liminf Helpers, Particle Nonnegativity, and Compactness -/

section Helpers

private lemma coe_ennreal_le_liminf {a : ℝ≥0∞} {u : ℕ → ℝ≥0∞}
    (h : a ≤ liminf u atTop) : (a : EReal) ≤ liminf (fun n ↦ (u n : EReal)) atTop := by
  rw [le_liminf_iff]
  intro c hc
  by_cases hc0 : c < 0
  · exact Eventually.of_forall fun n ↦ hc0.trans_le (EReal.coe_ennreal_nonneg (u n))
  · push Not at hc0
    have hc_coe : ((c.toENNReal : ℝ≥0∞) : EReal) = c := EReal.coe_toENNReal hc0
    have hlt : c.toENNReal < a := by
      rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, hc_coe]
      exact hc
    filter_upwards [eventually_lt_of_lt_liminf (hlt.trans_le h)] with n hn
    rw [← hc_coe, EReal.coe_ennreal_lt_coe_ennreal_iff]
    exact hn

private lemma tendsto_subseq_controlDomain_prob {d m : ℕ} {T : ℝ} {Ω : Set (State d)}
    (hΩ : IsCompact Ω) {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (P_seq : ℕ → ProbabilityMeasure (ControlDomain d m T Ω U)) :
    ∃ (P : ProbabilityMeasure (ControlDomain d m T Ω U)) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (P_seq ∘ φ) atTop (𝓝 P) := by
  have : CompactSpace (ControlDomain d m T Ω U) := compactSpace_controlDomain hΩ hU_comp hU_conv
  have : PolishSpace (ControlDomain d m T Ω U) := polishSpace_controlDomain hΩ hU_comp hU_conv
  let _ : MetricSpace (ControlDomain d m T Ω U) :=
    TopologicalSpace.completelyMetrizableMetric _
  obtain ⟨P, _, φ, hφ, hlim⟩ :=
    isCompact_univ.isSeqCompact (fun n ↦ mem_univ (P_seq n))
  exact ⟨P, φ, hφ, hlim⟩

private lemma empiricalPlan_eq_empiricalMeasure {d m N : ℕ} {T : ℝ} {Ω : Set (State d)}
    {U : Set (Ctrl m)} (y : ℕ → ControlDomain d m T Ω U) :
    empiricalPlan (fun i : Fin (N + 1) ↦ y i) = TauCeti.Probability.empiricalMeasure y N := by
  refine ProbabilityMeasure.toMeasure_injective ?_
  rw [empiricalPlan_toMeasure, TauCeti.Probability.empiricalMeasure_toMeasure]
  rw [Measure.sum_fintype, Finset.smul_sum]
  simpa only [Nat.cast_add, Nat.cast_one] using
    Fin.sum_univ_eq_sum_range
      (fun i : ℕ ↦ ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (y i)) (N + 1)

private lemma particleEnergy_nonneg {d m N : ℕ} [NeZero N] (f₀ : State d → State d)
    (f : Fin m → State d → State d) (T : ℝ) {Ω : Set (State d)} {U : Set (Ctrl m)}
    (k : SymmetricPositiveMollifier d) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (pts : Fin N → ControlDomain d m T Ω U) :
    0 ≤ particleEnergy f₀ f T k ε δ pts := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  refine add_nonneg (mul_nonneg (inv_nonneg.mpr hN_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) ?_
  refine mul_nonneg (inv_nonneg.mpr (mul_nonneg (sq_nonneg _) hε.le))
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  rw [mollifiedInteractionKernel_eq_integral]
  exact integral_nonneg fun y ↦ mul_nonneg (mollifiedKernel_nonneg k hδ _)
    (mollifiedKernel_nonneg k hδ _)

private lemma barrierEnergy_eq_top_of_ne {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} {Ω : Set (State d)} {U : Set (Ctrl m)}
    {hpos : 0 < volume (reachableSet f₀ f T Ω U)}
    {hfin : volume (reachableSet f₀ f T Ω U) < ⊤} {μ : ProbabilityMeasure (State d)}
    (hne : μ ≠ uniformReachableMeasure f₀ f T Ω U hpos hfin) :
    barrierEnergy f₀ f T Ω U hpos hfin μ = ⊤ := by
  change (@ite _ (μ = uniformReachableMeasure f₀ f T Ω U hpos hfin)
    (Classical.propDecidable _) (0 : ℝ≥0∞) ⊤) = ⊤
  rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]

end Helpers

/-! ### Part 1: $\Gamma$-Convergence as $\varepsilon \downarrow 0$ (`prop:gamma1` (i)–(ii)) -/

section GammaEps

/-- **Liminf inequality as $\varepsilon \downarrow 0$**: for any sequence
`P_seq → P` narrowly and `ε n → 0⁺`,
`rotEnergy P ≤ liminf (fun n ↦ rotEpsEnergy (ε n) (P_seq n) - (c * ε n)⁻¹)` in `EReal`,
where `c = (volume R).toReal`. -/
theorem prop_gamma1_i {d m : ℕ} {f₀ : State d → State d} {f : Fin m → State d → State d}
    {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f) {Ω : Set (State d)}
    (hΩ : IsCompact Ω) {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (hpos : 0 < volume (reachableSet f₀ f T Ω U))
    (hfin : volume (reachableSet f₀ f T Ω U) < ⊤)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    {P_seq : ℕ → ProbabilityMeasure (ControlDomain d m T Ω U)}
    {P : ProbabilityMeasure (ControlDomain d m T Ω U)}
    (hP_lim : Tendsto P_seq atTop (𝓝 P)) :
    (rotEnergy f₀ f T hT hf hU_comp hU_conv hpos hfin P : EReal) ≤
      liminf (fun n ↦
        (rotEpsEnergy f₀ f T hT hf hU_comp hU_conv (ε n) (P_seq n) : EReal) -
          (((volume (reachableSet f₀ f T Ω U)).toReal * ε n)⁻¹ : EReal)) atTop := by
  set R := reachableSet f₀ f T Ω U
  set c : ℝ := (volume R).toReal
  have hc_pos : 0 < c := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hc_eq : volume R = ENNReal.ofReal c := (ENNReal.ofReal_toReal hfin.ne).symm
  let shifted : ℕ → EReal := fun n ↦
    (rotEpsEnergy f₀ f T hT hf hU_comp hU_conv (ε n) (P_seq n) : EReal) -
      ((c * ε n)⁻¹ : EReal)
  have hshift_ge_G : ∀ n, (controlCost T (P_seq n) : EReal) ≤ shifted n := by
    intro n
    dsimp only [shifted]
    rw [rotEpsEnergy_def, EReal.coe_ennreal_add]
    have hjen : ENNReal.ofReal (c * ε n)⁻¹ ≤
        l2DensityEnergy (ε n) (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv (P_seq n)) := by
      have hj := jensen_l2DensityEnergy_ge hT hf hΩ hU_comp hU_conv hpos hfin (hε_pos n)
        (pushforwardEndpoint_compl_reachableSet hT hf hΩ hU_comp hU_conv (P_seq n))
      have h1 : (ENNReal.ofReal (ε n))⁻¹ * (volume R)⁻¹ ≤
          (ENNReal.ofReal (ε n))⁻¹ *
            (ENNReal.ofReal (ε n) * l2DensityEnergy (ε n)
              (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv (P_seq n))) := by
        gcongr
      rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (hε_pos n)).ne'
        ENNReal.ofReal_ne_top, one_mul] at h1
      refine le_trans ?_ h1
      rw [hc_eq, ← ENNReal.ofReal_inv_of_pos (hε_pos n), ← ENNReal.ofReal_inv_of_pos hc_pos,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (hε_pos n).le), mul_comm (ε n)⁻¹, ← mul_inv,
        ENNReal.ofReal_inv_of_pos (mul_pos hc_pos (hε_pos n))]
    have hjenE : ((c * ε n)⁻¹ : EReal) ≤
        (l2DensityEnergy (ε n) (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv (P_seq n)) :
          EReal) := by
      have hle := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hjen
      rw [EReal.coe_ennreal_ofReal, max_eq_left (inv_nonneg.mpr (mul_pos hc_pos (hε_pos n)).le)]
        at hle
      rwa [← EReal.coe_mul, ← EReal.coe_inv]
    have hres_nn : 0 ≤ (l2DensityEnergy (ε n)
        (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv (P_seq n)) : EReal) -
        ((c * ε n)⁻¹ : EReal) := by
      rw [← EReal.coe_mul, ← EReal.coe_inv]
      refine (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
        (.inl (EReal.coe_ne_top _))).mpr ?_
      rw [zero_add, EReal.coe_inv, EReal.coe_mul]
      exact hjenE
    have hsub_assoc :
        (controlCost T (P_seq n) : EReal) +
          (l2DensityEnergy (ε n) (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv (P_seq n)) :
            EReal) - ((c * ε n)⁻¹ : EReal) =
        (controlCost T (P_seq n) : EReal) +
          ((l2DensityEnergy (ε n) (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv (P_seq n)) :
            EReal) - ((c * ε n)⁻¹ : EReal)) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc]
    rw [hsub_assoc]
    exact le_add_of_nonneg_right hres_nn
  rcases eq_or_lt_of_le (le_top : liminf shifted atTop ≤ ⊤) with htop | hlt
  · rw [htop]; exact le_top
  · have hshift_nn : ∀ n, (0 : EReal) ≤ shifted n := fun n ↦
      (EReal.coe_ennreal_nonneg _).trans (hshift_ge_G n)
    have hlim_nn : (0 : EReal) ≤ liminf shifted atTop :=
      le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall hshift_nn)
    set M : ℝ := (liminf shifted atTop).toReal + 1
    have hM_gt : liminf shifted atTop < (M : EReal) := by
      have hne_bot : liminf shifted atTop ≠ ⊥ := (lt_of_lt_of_le EReal.bot_lt_zero hlim_nn).ne'
      rw [← EReal.coe_toReal hlt.ne hne_bot, EReal.coe_lt_coe_iff]
      linarith
    have hfreq : ∃ᶠ n in atTop, shifted n < (M : EReal) :=
      frequently_lt_of_liminf_lt (by isBoundedDefault) hM_gt
    obtain ⟨φ, hφ_mono, hφ_lt⟩ := extraction_of_frequently_atTop hfreq
    have hsq_le : ∀ k, (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv (P_seq (φ k)) :
        Measure (State d)).sqDensityEnergy volume ≤
        ENNReal.ofReal (M * ε (φ k) + c⁻¹) := by
      intro k
      set n := φ k
      have hF_lt : (l2DensityEnergy (ε n)
          (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv (P_seq n)) : EReal) -
          ((c * ε n)⁻¹ : EReal) < (M : EReal) := by
        refine lt_of_le_of_lt ?_ (hφ_lt k)
        dsimp only [shifted]
        rw [rotEpsEnergy_def, EReal.coe_ennreal_add, sub_eq_add_neg, sub_eq_add_neg, add_assoc]
        exact le_add_of_nonneg_left (EReal.coe_ennreal_nonneg _)
      have hF_le : (l2DensityEnergy (ε n)
          (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv (P_seq n)) : EReal) ≤
          ((M + (c * ε n)⁻¹ : ℝ) : EReal) := by
        rw [EReal.coe_add, EReal.coe_inv, EReal.coe_mul]
        exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _))
          (.inl (EReal.coe_ne_top _))).mp hF_lt.le
      have hF_enn : l2DensityEnergy (ε n)
          (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv (P_seq n)) ≤
          ENNReal.ofReal (M + (c * ε n)⁻¹) := by
        rw [← EReal.coe_ennreal_le_coe_ennreal_iff]
        refine hF_le.trans ?_
        rw [EReal.coe_ennreal_ofReal]
        exact EReal.coe_le_coe_iff.mpr (le_max_left _ _)
      have hmul : ENNReal.ofReal (ε n) * l2DensityEnergy (ε n)
          (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv (P_seq n)) ≤
          ENNReal.ofReal (ε n) * ENNReal.ofReal (M + (c * ε n)⁻¹) := by
        gcongr
      rw [l2DensityEnergy_def, ← mul_assoc,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (hε_pos n)).ne' ENNReal.ofReal_ne_top,
        one_mul, ← ENNReal.ofReal_mul (hε_pos n).le] at hmul
      refine hmul.trans (ENNReal.ofReal_le_ofReal ?_)
      have hε_ne : ε n ≠ 0 := (hε_pos n).ne'
      have hc_ne : c ≠ 0 := hc_pos.ne'
      exact (calc ε n * (M + (c * ε n)⁻¹)
        _ = M * ε n + ε n * (c * ε n)⁻¹ := by ring
        _ = M * ε n + c⁻¹ := by congr 1; field_simp [hε_ne, hc_ne]).le
    have hR_comp : IsCompact R := isCompact_reachableSet hT hf hΩ hU_comp hU_conv
    have hlsc := lowerSemicontinuousOn_l2DensityEnergy_of_isCompact (d := d) one_pos hR_comp
    have hE_lim : Tendsto (fun k ↦ pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv (P_seq (φ k)))
        atTop (𝓝 (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv P)) :=
      (continuous_pushforwardEndpoint hT hf hU_comp hU_conv).continuousAt.tendsto.comp
        (hP_lim.comp hφ_mono.tendsto_atTop)
    have hsq_P_le : (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv P :
        Measure (State d)).sqDensityEnergy volume ≤ (volume R)⁻¹ := by
      by_contra hnot
      push Not at hnot
      obtain ⟨a, ha2, ha1⟩ := exists_between hnot
      have ha1' : a < l2DensityEnergy 1 (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv P) := by
        simpa [l2DensityEnergy_def] using ha1
      have hmemP : (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv P :
          Measure (State d)) Rᶜ = 0 :=
        pushforwardEndpoint_compl_reachableSet hT hf hΩ hU_comp hU_conv P
      have hnbhd := hlsc (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv P) hmemP a ha1'
      rw [eventually_nhdsWithin_iff] at hnbhd
      have hev : ∀ᶠ k in atTop, a < l2DensityEnergy 1
          (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv (P_seq (φ k))) := by
        filter_upwards [hE_lim.eventually hnbhd] with k hk
        exact hk (pushforwardEndpoint_compl_reachableSet hT hf hΩ hU_comp hU_conv (P_seq (φ k)))
      have hev_le : ∀ᶠ k in atTop, a ≤ ENNReal.ofReal (M * ε (φ k) + c⁻¹) := by
        filter_upwards [hev] with k hk
        have hk' : a ≤ (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv (P_seq (φ k)) :
            Measure (State d)).sqDensityEnergy volume := by
          simpa [l2DensityEnergy_def] using hk.le
        exact hk'.trans (hsq_le k)
      have hlim_rhs : Tendsto (fun k ↦ ENNReal.ofReal (M * ε (φ k) + c⁻¹)) atTop
          (𝓝 (ENNReal.ofReal (M * 0 + c⁻¹))) :=
        ENNReal.continuous_ofReal.tendsto _ |>.comp
          (((tendsto_const_nhds.mul (hε_lim.comp hφ_mono.tendsto_atTop))).add tendsto_const_nhds)
      have ha_le := ge_of_tendsto hlim_rhs hev_le
      rw [mul_zero, zero_add, ENNReal.ofReal_inv_of_pos hc_pos, ← hc_eq] at ha_le
      exact (lt_of_lt_of_le ha2 ha_le).false
    have hsq_P_ge : (volume R)⁻¹ ≤ (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv P :
        Measure (State d)).sqDensityEnergy volume := by
      have hj := jensen_l2DensityEnergy_ge hT hf hΩ hU_comp hU_conv hpos hfin one_pos
        (pushforwardEndpoint_compl_reachableSet hT hf hΩ hU_comp hU_conv P)
      simpa [l2DensityEnergy_def] using hj
    have hP_mR : pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv P =
        uniformReachableMeasure f₀ f T Ω U hpos hfin :=
      (jensen_l2DensityEnergy_eq_iff hT hf hΩ hU_comp hU_conv hpos hfin one_pos
        (pushforwardEndpoint_compl_reachableSet hT hf hΩ hU_comp hU_conv P)).mp (by
          simpa [l2DensityEnergy_def] using le_antisymm hsq_P_le hsq_P_ge)
    have hrot_eq : rotEnergy f₀ f T hT hf hU_comp hU_conv hpos hfin P = controlCost T P := by
      rw [rotEnergy_def, hP_mR, barrierEnergy_eq_zero_iff.mpr rfl, add_zero]
    rw [hrot_eq]
    have hlsc_G : LowerSemicontinuous (fun Q : ProbabilityMeasure (ControlDomain d m T Ω U) ↦
        (controlCost T Q : EReal)) :=
      (continuous_coe_ennreal_ereal.comp_lowerSemicontinuous
        (lowerSemicontinuous_controlCost T hΩ hU_comp hU_conv)
        (fun _ _ h ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr h))
    calc (controlCost T P : EReal)
      _ ≤ liminf (fun n ↦ (controlCost T (P_seq n) : EReal)) atTop :=
          (hlsc_G.le_liminf P).trans hP_lim.liminf_le_liminf_comp
      _ ≤ liminf shifted atTop := liminf_le_liminf (Eventually.of_forall hshift_ge_G)

/-- Pointwise convergence of the shifted penalized energy `rotEpsEnergy (ε n) P - (c * ε n)⁻¹`
to `rotEnergy P` in `EReal` as `ε n → 0⁺`. -/
theorem tendsto_rotEpsEnergy_sub_const {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ω : Set (State d)} (hΩ : IsCompact Ω) {U : Set (Ctrl m)} (hU_comp : IsCompact U)
    (hU_conv : Convex ℝ U) (hpos : 0 < volume (reachableSet f₀ f T Ω U))
    (hfin : volume (reachableSet f₀ f T Ω U) < ⊤)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (P : ProbabilityMeasure (ControlDomain d m T Ω U)) :
    Tendsto (fun n ↦
        (rotEpsEnergy f₀ f T hT hf hU_comp hU_conv (ε n) P : EReal) -
          (((volume (reachableSet f₀ f T Ω U)).toReal * ε n)⁻¹ : EReal))
      atTop (𝓝 (rotEnergy f₀ f T hT hf hU_comp hU_conv hpos hfin P : EReal)) := by
  set R := reachableSet f₀ f T Ω U
  set c : ℝ := (volume R).toReal
  have hc_pos : 0 < c := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hc_eq : volume R = ENNReal.ofReal c := (ENNReal.ofReal_toReal hfin.ne).symm
  by_cases hmR : pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv P =
      uniformReachableMeasure f₀ f T Ω U hpos hfin
  · have hrot : rotEnergy f₀ f T hT hf hU_comp hU_conv hpos hfin P = controlCost T P := by
      rw [rotEnergy_def, hmR, barrierEnergy_eq_zero_iff.mpr rfl, add_zero]
    have hconst : ∀ n,
        (rotEpsEnergy f₀ f T hT hf hU_comp hU_conv (ε n) P : EReal) - ((c * ε n)⁻¹ : EReal) =
          (rotEnergy f₀ f T hT hf hU_comp hU_conv hpos hfin P : EReal) := by
      intro n
      rw [hrot, rotEpsEnergy_def]
      have hl2 : l2DensityEnergy (ε n) (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv P) =
          ENNReal.ofReal (c * ε n)⁻¹ := by
        rw [hmR, l2DensityEnergy_uniformReachableMeasure hT hf hΩ hU_comp hU_conv hpos hfin
          (hε_pos n), hc_eq, ← ENNReal.ofReal_mul (hε_pos n).le, mul_comm (ε n) c,
          ENNReal.ofReal_inv_of_pos (mul_pos hc_pos (hε_pos n))]
      rw [EReal.coe_ennreal_add, hl2, EReal.coe_ennreal_ofReal,
        max_eq_left (inv_nonneg.mpr (mul_pos hc_pos (hε_pos n)).le),
        ← EReal.coe_mul, ← EReal.coe_inv, EReal.add_sub_cancel_right]
    simp_rw [hconst]
    exact tendsto_const_nhds
  · have hbar : barrierEnergy f₀ f T Ω U hpos hfin
        (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv P) = ⊤ :=
      barrierEnergy_eq_top_of_ne hmR
    have hrot_top : (rotEnergy f₀ f T hT hf hU_comp hU_conv hpos hfin P : EReal) = ⊤ := by
      rw [rotEnergy_def, hbar, add_top, EReal.coe_ennreal_top]
    rw [hrot_top]
    have hG_lt : controlCost T P < ⊤ := controlCost_lt_top hT hU_comp P
    set S : ℝ≥0∞ :=
      (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv P : Measure (State d)).sqDensityEnergy
        volume
    by_cases hS_top : S = ⊤
    · have heq_top : ∀ n,
          (rotEpsEnergy f₀ f T hT hf hU_comp hU_conv (ε n) P : EReal) - ((c * ε n)⁻¹ : EReal) =
            ⊤ := by
        intro n
        rw [rotEpsEnergy_def, l2DensityEnergy_def]
        have hS' : (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv P :
            Measure (State d)).sqDensityEnergy volume = ⊤ := hS_top
        rw [hS', ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top), add_top,
          EReal.coe_ennreal_top, ← EReal.coe_mul, ← EReal.coe_inv, EReal.top_sub_coe]
      simp_rw [heq_top]
      exact tendsto_const_nhds
    · have hS_gt : (volume R)⁻¹ < S := by
        have hge := jensen_l2DensityEnergy_ge hT hf hΩ hU_comp hU_conv hpos hfin one_pos
          (pushforwardEndpoint_compl_reachableSet hT hf hΩ hU_comp hU_conv P)
        have hne : ENNReal.ofReal 1 *
            l2DensityEnergy 1 (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv P) ≠
            (volume R)⁻¹ := fun heq ↦
          hmR ((jensen_l2DensityEnergy_eq_iff hT hf hΩ hU_comp hU_conv hpos hfin one_pos
            (pushforwardEndpoint_compl_reachableSet hT hf hΩ hU_comp hU_conv P)).mp heq)
        have hlt := lt_of_le_of_ne hge hne.symm
        simpa [l2DensityEnergy_def, S] using hlt
      have hS_real_gt : c⁻¹ < S.toReal := by
        have hinv_eq : ((volume R)⁻¹).toReal = c⁻¹ := by
          rw [hc_eq, ENNReal.toReal_inv, ENNReal.toReal_ofReal hc_pos.le]
        rw [← hinv_eq]
        exact (ENNReal.toReal_lt_toReal (ENNReal.inv_ne_top.mpr hpos.ne') hS_top).mpr hS_gt
      set δ₀ : ℝ := S.toReal - c⁻¹
      have hδ₀_pos : 0 < δ₀ := sub_pos.mpr hS_real_gt
      have hval : ∀ n,
          (rotEpsEnergy f₀ f T hT hf hU_comp hU_conv (ε n) P : EReal) - ((c * ε n)⁻¹ : EReal) =
            ((controlCost T P).toReal + δ₀ / ε n : ℝ) := by
        intro n
        rw [rotEpsEnergy_def]
        have hl2_eq : l2DensityEnergy (ε n) (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv P) =
            ENNReal.ofReal (S.toReal / ε n) := by
          rw [l2DensityEnergy_def,
            show (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv P :
              Measure (State d)).sqDensityEnergy volume = S from rfl]
          nth_rw 1 [← ENNReal.ofReal_toReal hS_top]
          rw [← ENNReal.ofReal_inv_of_pos (hε_pos n),
            ← ENNReal.ofReal_mul (inv_nonneg.mpr (hε_pos n).le), div_eq_inv_mul]
        rw [EReal.coe_ennreal_add, hl2_eq,
          ← EReal.coe_ennreal_toReal hG_lt.ne, EReal.coe_ennreal_ofReal,
          max_eq_left (div_nonneg ENNReal.toReal_nonneg (hε_pos n).le),
          ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_inv, ← EReal.coe_sub]
        congr 1
        dsimp only [δ₀]
        have hε_ne : ε n ≠ 0 := (hε_pos n).ne'
        have hc_ne : c ≠ 0 := hc_pos.ne'
        field_simp [hε_ne, hc_ne]
        ring
      simp_rw [hval, EReal.tendsto_coe_nhds_top_iff]
      refine tendsto_atTop_add_const_left _ _ ?_
      rw [tendsto_atTop]
      intro M
      have h_ev : ∀ᶠ n in atTop, ε n < δ₀ / max M 1 :=
        hε_lim.eventually (gt_mem_nhds (div_pos hδ₀_pos (by positivity)))
      filter_upwards [h_ev] with n hn
      have hM_le : M ≤ max M 1 := le_max_left M 1
      have hmax_pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
      have hdiv : max M 1 < δ₀ / ε n := (lt_div_iff₀ (hε_pos n)).mpr (by
        have := (lt_div_iff₀ hmax_pos).mp hn
        linarith)
      exact hM_le.trans hdiv.le

/-- **Constant recovery sequence ($\limsup$ inequality) as $\varepsilon \downarrow 0$**:
for every `P`, `limsup (fun n ↦ rotEpsEnergy (ε n) P - (c * ε n)⁻¹) ≤ rotEnergy P` in `EReal`. -/
theorem prop_gamma1_ii {d m : ℕ} {f₀ : State d → State d} {f : Fin m → State d → State d}
    {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f) {Ω : Set (State d)}
    (hΩ : IsCompact Ω) {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (hpos : 0 < volume (reachableSet f₀ f T Ω U))
    (hfin : volume (reachableSet f₀ f T Ω U) < ⊤)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (P : ProbabilityMeasure (ControlDomain d m T Ω U)) :
    limsup (fun n ↦
        (rotEpsEnergy f₀ f T hT hf hU_comp hU_conv (ε n) P : EReal) -
          (((volume (reachableSet f₀ f T Ω U)).toReal * ε n)⁻¹ : EReal)) atTop ≤
      (rotEnergy f₀ f T hT hf hU_comp hU_conv hpos hfin P : EReal) :=
  (tendsto_rotEpsEnergy_sub_const hT hf hΩ hU_comp hU_conv hpos hfin hε_pos hε_lim
    P).limsup_eq.le

/-- **$\Gamma$-convergence of $\mathcal{E}_{\varepsilon_n} - (c\varepsilon_n)^{-1}$ to
$\mathcal{E}$** as $\varepsilon_n \downarrow 0$. -/
theorem tendstoGamma_rotEps_rot {d m : ℕ} {f₀ : State d → State d} {f : Fin m → State d → State d}
    {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f) {Ω : Set (State d)}
    (hΩ : IsCompact Ω) {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (hpos : 0 < volume (reachableSet f₀ f T Ω U))
    (hfin : volume (reachableSet f₀ f T Ω U) < ⊤)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    TauCeti.TendstoGamma
      (fun n (P : ProbabilityMeasure (ControlDomain d m T Ω U)) ↦
        (rotEpsEnergy f₀ f T hT hf hU_comp hU_conv (ε n) P : EReal) -
          (((volume (reachableSet f₀ f T Ω U)).toReal * ε n)⁻¹ : EReal))
      (fun P ↦ (rotEnergy f₀ f T hT hf hU_comp hU_conv hpos hfin P : EReal)) where
  le_liminf _ _ hP := prop_gamma1_i hT hf hΩ hU_comp hU_conv hpos hfin hε_pos hε_lim hP
  exists_tendsto_limsup_le P :=
    ⟨fun _ ↦ P, tendsto_const_nhds,
      prop_gamma1_ii hT hf hΩ hU_comp hU_conv hpos hfin hε_pos hε_lim P⟩

end GammaEps

/-! ### Part 2: $\Gamma$-Convergence as $\delta \to 0$ (`prop:gamma1` (iii)–(iv)) -/

section GammaDelta

/-- **Liminf inequality as $\delta \to 0$**: for any sequence `P_seq → P` narrowly and
`δ n → 0⁺`, `rotEpsEnergy ε P ≤ liminf (fun n ↦ rotEpsDeltaEnergy k ε (δ n) (P_seq n))`
in `EReal`. -/
theorem prop_gamma1_iii {d m : ℕ} {f₀ : State d → State d} {f : Fin m → State d → State d}
    {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f) {Ω : Set (State d)}
    (hΩ : IsCompact Ω) {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (k : SymmetricPositiveMollifier d) {ε : ℝ} (hε : 0 < ε)
    {δ : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ n) (hδ_lim : Tendsto δ atTop (𝓝 0))
    {P_seq : ℕ → ProbabilityMeasure (ControlDomain d m T Ω U)}
    {P : ProbabilityMeasure (ControlDomain d m T Ω U)}
    (hP_lim : Tendsto P_seq atTop (𝓝 P)) :
    (rotEpsEnergy f₀ f T hT hf hU_comp hU_conv ε P : EReal) ≤
      liminf (fun n ↦
        (rotEpsDeltaEnergy f₀ f T hT hf hU_comp hU_conv k ε (δ n) (P_seq n) : EReal)) atTop := by
  have hlsc_G : LowerSemicontinuous (fun Q : ProbabilityMeasure (ControlDomain d m T Ω U) ↦
      (controlCost T Q : EReal)) :=
    continuous_coe_ennreal_ereal.comp_lowerSemicontinuous
      (lowerSemicontinuous_controlCost T hΩ hU_comp hU_conv)
      (fun _ _ h ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr h)
  have hG_le : (controlCost T P : EReal) ≤
      liminf (fun n ↦ (controlCost T (P_seq n) : EReal)) atTop :=
    (hlsc_G.le_liminf P).trans hP_lim.liminf_le_liminf_comp
  have hE_lim : Tendsto (fun n ↦ pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv (P_seq n))
      atTop (𝓝 (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv P)) :=
    (continuous_pushforwardEndpoint hT hf hU_comp hU_conv).continuousAt.tendsto.comp hP_lim
  have hF_le : (l2DensityEnergy ε (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv P) : EReal) ≤
      liminf (fun n ↦
        (mollifiedDensityEnergy k ε (δ n)
          (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv (P_seq n)) : EReal)) atTop :=
    coe_ennreal_le_liminf <| l2DensityEnergy_le_liminf_mollifiedDensityEnergy k hε hδ_pos hδ_lim
      (isCompact_reachableSet hT hf hΩ hU_comp hU_conv) hE_lim
      (pushforwardEndpoint_compl_reachableSet hT hf hΩ hU_comp hU_conv P)
  rw [rotEpsEnergy_def, EReal.coe_ennreal_add]
  refine (add_le_add hG_le hF_le).trans (EReal.le_liminf_add.trans_eq ?_)
  refine congrArg (liminf · atTop) (funext fun n ↦ ?_)
  rw [Pi.add_apply, ← EReal.coe_ennreal_add, rotEpsDeltaEnergy_def]

/-- **Constant recovery sequence ($\limsup$ inequality) as $\delta \to 0$**: for every `P`,
`limsup (fun n ↦ rotEpsDeltaEnergy k ε (δ n) P) ≤ rotEpsEnergy ε P` in `EReal`. -/
theorem prop_gamma1_iv {d m : ℕ} {f₀ : State d → State d} {f : Fin m → State d → State d}
    {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f) {Ω : Set (State d)}
    {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (k : SymmetricPositiveMollifier d) (ε : ℝ)
    {δ : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ n)
    (P : ProbabilityMeasure (ControlDomain d m T Ω U)) :
    limsup (fun n ↦ (rotEpsDeltaEnergy f₀ f T hT hf hU_comp hU_conv k ε (δ n) P : EReal))
        atTop ≤
      (rotEpsEnergy f₀ f T hT hf hU_comp hU_conv ε P : EReal) := by
  refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)
  rw [EReal.coe_ennreal_le_coe_ennreal_iff, rotEpsDeltaEnergy_def, rotEpsEnergy_def]
  exact add_le_add le_rfl (mollifiedDensityEnergy_le_l2DensityEnergy k ε (hδ_pos n) _)

/-- **$\Gamma$-convergence of $\mathcal{E}_{\varepsilon,\delta_n}$ to
$\mathcal{E}_\varepsilon$** as $\delta_n \downarrow 0$. -/
theorem tendstoGamma_rotEpsDelta_rotEps {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ω : Set (State d)} (hΩ : IsCompact Ω) {U : Set (Ctrl m)} (hU_comp : IsCompact U)
    (hU_conv : Convex ℝ U) (k : SymmetricPositiveMollifier d) {ε : ℝ} (hε : 0 < ε)
    {δ : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ n) (hδ_lim : Tendsto δ atTop (𝓝 0)) :
    TauCeti.TendstoGamma
      (fun n (P : ProbabilityMeasure (ControlDomain d m T Ω U)) ↦
        (rotEpsDeltaEnergy f₀ f T hT hf hU_comp hU_conv k ε (δ n) P : EReal))
      (fun P ↦ (rotEpsEnergy f₀ f T hT hf hU_comp hU_conv ε P : EReal)) where
  le_liminf _ _ hP := prop_gamma1_iii hT hf hΩ hU_comp hU_conv k hε hδ_pos hδ_lim hP
  exists_tendsto_limsup_le P :=
    ⟨fun _ ↦ P, tendsto_const_nhds, prop_gamma1_iv hT hf hU_comp hU_conv k ε hδ_pos P⟩

end GammaDelta

/-! ### Part 3: $\Gamma$-Convergence as $N \to \infty$ (`prop:gamma1` (v)–(vi)) -/

section GammaParticle

/-- Weak lower semicontinuity of `rotEpsDeltaEnergy` on `ProbabilityMeasure (ControlDomain)`. -/
theorem lowerSemicontinuous_rotEpsDeltaEnergy {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ω : Set (State d)} (hΩ : IsCompact Ω) {U : Set (Ctrl m)} (hU_comp : IsCompact U)
    (hU_conv : Convex ℝ U) (k : SymmetricPositiveMollifier d) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    LowerSemicontinuous (rotEpsDeltaEnergy f₀ f T hT hf hU_comp hU_conv k ε δ (Ω := Ω)) :=
  (lowerSemicontinuous_controlCost T hΩ hU_comp hU_conv).add
    ((lowerSemicontinuous_mollifiedDensityEnergy k hε hδ).comp
      (continuous_pushforwardEndpoint hT hf hU_comp hU_conv))

/-- Extended `N`-particle functional on `ProbabilityMeasure (ControlDomain d m T Ω U)`, equal to
`rotEpsDeltaEnergy` (i.e. `ENNReal.ofReal (particleEnergy ...)`) on `N`-particle empirical plans
and `⊤` otherwise (`N ≥ 1`). -/
noncomputable def extendedParticleEnergy {d m : ℕ} (N : ℕ) [NeZero N]
    (f₀ : State d → State d) (f : Fin m → State d → State d) (T : ℝ) (hT : 0 ≤ T)
    (hf : HasSmoothLinearGrowth f₀ f) {Ω : Set (State d)} {U : Set (Ctrl m)}
    (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) (k : SymmetricPositiveMollifier d)
    (ε δ : ℝ) (P : ProbabilityMeasure (ControlDomain d m T Ω U)) : ℝ≥0∞ :=
  @ite _ (∃ pts : Fin N → ControlDomain d m T Ω U, empiricalPlan pts = P)
    (Classical.propDecidable _)
    (rotEpsDeltaEnergy f₀ f T hT hf hU_comp hU_conv k ε δ P)
    ⊤

@[simp, grind =]
theorem extendedParticleEnergy_empiricalPlan {d m N : ℕ} [NeZero N]
    (f₀ : State d → State d) (f : Fin m → State d → State d) (T : ℝ) (hT : 0 ≤ T)
    (hf : HasSmoothLinearGrowth f₀ f) {Ω : Set (State d)} {U : Set (Ctrl m)}
    (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) (k : SymmetricPositiveMollifier d)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (pts : Fin N → ControlDomain d m T Ω U) :
    extendedParticleEnergy N f₀ f T hT hf hU_comp hU_conv k ε δ (empiricalPlan pts) =
      ENNReal.ofReal (particleEnergy f₀ f T k ε δ pts) := by
  dsimp only [extendedParticleEnergy]
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨pts, rfl⟩)]
  exact rotEpsDeltaEnergy_empiricalPlan f₀ f T hT hf hU_comp hU_conv k hε hδ pts

theorem extendedParticleEnergy_of_not_empirical {d m N : ℕ} [NeZero N]
    (f₀ : State d → State d) (f : Fin m → State d → State d) (T : ℝ) (hT : 0 ≤ T)
    (hf : HasSmoothLinearGrowth f₀ f) {Ω : Set (State d)} {U : Set (Ctrl m)}
    (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) (k : SymmetricPositiveMollifier d)
    (ε δ : ℝ) {P : ProbabilityMeasure (ControlDomain d m T Ω U)}
    (hnot : ¬ ∃ pts : Fin N → ControlDomain d m T Ω U, empiricalPlan pts = P) :
    extendedParticleEnergy N f₀ f T hT hf hU_comp hU_conv k ε δ P = ⊤ := by
  dsimp only [extendedParticleEnergy]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]

/-- **Liminf inequality as $N \to \infty$ for general sequences `P_seq → P`**:
`rotEpsDeltaEnergy k ε δ P ≤ liminf (fun N ↦ rotEpsDeltaEnergy k ε δ (P_seq N))` in `EReal`. -/
theorem prop_gamma1_v_seq {d m : ℕ} {f₀ : State d → State d} {f : Fin m → State d → State d}
    {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f) {Ω : Set (State d)}
    (hΩ : IsCompact Ω) {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (k : SymmetricPositiveMollifier d) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {P_seq : ℕ → ProbabilityMeasure (ControlDomain d m T Ω U)}
    {P : ProbabilityMeasure (ControlDomain d m T Ω U)}
    (hP_lim : Tendsto P_seq atTop (𝓝 P)) :
    (rotEpsDeltaEnergy f₀ f T hT hf hU_comp hU_conv k ε δ P : EReal) ≤
      liminf (fun N ↦
        (rotEpsDeltaEnergy f₀ f T hT hf hU_comp hU_conv k ε δ (P_seq N) : EReal)) atTop := by
  have hlsc : LowerSemicontinuous (fun Q : ProbabilityMeasure (ControlDomain d m T Ω U) ↦
      (rotEpsDeltaEnergy f₀ f T hT hf hU_comp hU_conv k ε δ Q : EReal)) :=
    continuous_coe_ennreal_ereal.comp_lowerSemicontinuous
      (lowerSemicontinuous_rotEpsDeltaEnergy hT hf hΩ hU_comp hU_conv k hε hδ)
      (fun _ _ h ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr h)
  exact (hlsc.le_liminf P).trans hP_lim.liminf_le_liminf_comp

/-- **Liminf inequality as $N \to \infty$ for $(N + 1)$-particle configurations**: whenever
`empiricalPlan (pts N) → P` narrowly, `rotEpsDeltaEnergy k ε δ P ≤ liminf (particleEnergy (pts N))`
in `EReal`. -/
theorem prop_gamma1_v {d m : ℕ} {f₀ : State d → State d} {f : Fin m → State d → State d}
    {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f) {Ω : Set (State d)}
    (hΩ : IsCompact Ω) {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (k : SymmetricPositiveMollifier d) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {pts : ∀ N : ℕ, Fin (N + 1) → ControlDomain d m T Ω U}
    {P : ProbabilityMeasure (ControlDomain d m T Ω U)}
    (hP_lim : Tendsto (fun N ↦ empiricalPlan (pts N)) atTop (𝓝 P)) :
    (rotEpsDeltaEnergy f₀ f T hT hf hU_comp hU_conv k ε δ P : EReal) ≤
      liminf (fun N ↦ (particleEnergy f₀ f T k ε δ (pts N) : EReal)) atTop := by
  have h1 := prop_gamma1_v_seq hT hf hΩ hU_comp hU_conv k hε hδ hP_lim
  refine h1.trans_eq (congrArg (liminf · atTop) (funext fun N ↦ ?_))
  rw [rotEpsDeltaEnergy_empiricalPlan f₀ f T hT hf hU_comp hU_conv k hε hδ (pts N),
    EReal.coe_ennreal_ofReal, max_eq_left (particleEnergy_nonneg f₀ f T k hε hδ (pts N))]

/-- **Liminf inequality as $N \to \infty$ for the extended particle functional**: for any
sequence `P_seq → P` narrowly,
`rotEpsDeltaEnergy P ≤ liminf (extendedParticleEnergy (N + 1) (P_seq N))` in `EReal`. -/
theorem prop_gamma1_v_extended {d m : ℕ} {f₀ : State d → State d} {f : Fin m → State d → State d}
    {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f) {Ω : Set (State d)}
    (hΩ : IsCompact Ω) {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (k : SymmetricPositiveMollifier d) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {P_seq : ℕ → ProbabilityMeasure (ControlDomain d m T Ω U)}
    {P : ProbabilityMeasure (ControlDomain d m T Ω U)}
    (hP_lim : Tendsto P_seq atTop (𝓝 P)) :
    (rotEpsDeltaEnergy f₀ f T hT hf hU_comp hU_conv k ε δ P : EReal) ≤
      liminf (fun N ↦
        (extendedParticleEnergy (N + 1) f₀ f T hT hf hU_comp hU_conv k ε δ (P_seq N) : EReal))
        atTop := by
  refine (prop_gamma1_v_seq hT hf hΩ hU_comp hU_conv k hε hδ hP_lim).trans ?_
  refine liminf_le_liminf (Eventually.of_forall fun N ↦ ?_)
  rw [EReal.coe_ennreal_le_coe_ennreal_iff]
  dsimp only [extendedParticleEnergy]
  split_ifs
  · exact le_rfl
  · exact le_top

private lemma norm_sq_controlDomain_le {d m : ℕ} {T : ℝ} (hT : 0 ≤ T) {Ω : Set (State d)}
    {U : Set (Ctrl m)} (hU_comp : IsCompact U) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : ControlDomain d m T Ω U,
      ‖(toWeakSpace ℝ (L2Ctrl m T)).symm p.2.1‖ ^ 2 ≤ B ^ 2 := by
  obtain ⟨C, hC⟩ := hU_comp.isBounded.subset_closedBall (0 : Ctrl m)
  set R : ℝ := max C 0
  have hU_bdd : ∀ u ∈ U, ‖u‖ ≤ R := fun u hu ↦
    (dist_zero_right u ▸ Metric.mem_closedBall.mp (hC hu)).trans (le_max_left C 0)
  set B : ℝ := (max T 0) ^ (2 : ℝ)⁻¹ * R
  refine ⟨B, by positivity, fun p ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2⟩
  have hfin : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
  have hnorm := Lp.norm_le_of_ae_bound (le_max_right C 0)
    (p.2.prop_ae.mono fun t ht ↦ hU_bdd _ ht)
  have hmeas : (measureUnivNNReal (volume.restrict (Icc 0 T)) : ℝ) = max T 0 := by
    change ((measureUnivNNReal (volume.restrict (Icc 0 T)) : ℝ≥0∞).toReal) = max T 0
    rw [coe_measureUnivNNReal, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
      max_eq_left hT, ENNReal.toReal_ofReal hT]
  simpa only [ENNReal.toReal_ofNat, hmeas] using hnorm

/-- **Exact empirical recovery convergence**: for every `P ∈ P(Ω × U)`, there exists a sequence of
`(N + 1)`-particle configurations `pts N` whose empirical plans converge narrowly to `P` and whose
particle energies converge to `rotEpsDeltaEnergy k ε δ P` in `EReal`. -/
theorem exists_empirical_tendsto_particleEnergy {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ω : Set (State d)} (hΩ : IsCompact Ω) {U : Set (Ctrl m)} (hU_comp : IsCompact U)
    (hU_conv : Convex ℝ U) (k : SymmetricPositiveMollifier d) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (P : ProbabilityMeasure (ControlDomain d m T Ω U)) :
    ∃ pts : ∀ N : ℕ, Fin (N + 1) → ControlDomain d m T Ω U,
      Tendsto (fun N ↦ empiricalPlan (pts N)) atTop (𝓝 P) ∧
        Tendsto (fun N ↦ (particleEnergy f₀ f T k ε δ (pts N) : EReal)) atTop
          (𝓝 (rotEpsDeltaEnergy f₀ f T hT hf hU_comp hU_conv k ε δ P : EReal)) := by
  let D := ControlDomain d m T Ω U
  have : Nonempty D := P.nonempty
  have : CompactSpace D := compactSpace_controlDomain hΩ hU_comp hU_conv
  have : PolishSpace D := polishSpace_controlDomain hΩ hU_comp hU_conv
  let _ : MetricSpace D := TopologicalSpace.completelyMetrizableMetric D
  have hP_mom : TauCeti.HasFiniteMoment 1 (P : Measure D) :=
    TauCeti.hasFiniteMoment_of_boundedSpace (P : Measure D)
  obtain ⟨Ωs, _, Ps, X, _, hX_law, hX_indep, _⟩ :=
    ProbabilityTheory.exists_iid ℕ (P : Measure D)
  have hW₁ : ∀ᵐ ω ∂Ps, Tendsto (fun N ↦
      TauCeti.wassersteinEDist 1
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) N : Measure D)
        (P : Measure D)) atTop (𝓝 0) :=
    TauCeti.tendsto_wassersteinEDist_empiricalMeasure_ae one_ne_zero ENNReal.one_ne_top hP_mom
      hX_indep hX_law
  let g : D → ℝ := fun p ↦ ‖(toWeakSpace ℝ (L2Ctrl m T)).symm p.2.1‖ ^ 2
  have hg_meas : Measurable g :=
    ((lowerSemicontinuous_norm_sq_weakL2.comp continuous_subtype_val).measurable.comp
      continuous_snd.measurable)
  obtain ⟨B, -, hB⟩ := norm_sq_controlDomain_le (d := d) (m := m) (Ω := Ω) hT hU_comp
  have hg_int : Integrable g (P : Measure D) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable (B ^ 2)
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hB p)
  have hg_mean : ENNReal.ofReal (∫ p : D, g p ∂(P : Measure D)) = controlCost T P := by
    rw [controlCost_def, ofReal_integral_eq_lintegral_ofReal hg_int
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  let Y : ℕ → Ωs → ℝ := fun i ω ↦ g (X i ω)
  have hY_slln : ∀ᵐ ω ∂Ps, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω)
      atTop (𝓝 (Ps[Y 0])) :=
    ProbabilityTheory.strong_law_ae Y ((hX_law 0).integrable_comp hg_int)
      (fun i j hij ↦ (hX_indep.indepFun hij).comp hg_meas hg_meas)
      (fun i ↦ ((hX_law i).identDistrib (hX_law 0)).comp hg_meas)
  obtain ⟨ω, hω_W₁, hω_slln⟩ := (hW₁.and hY_slln).exists
  let pts : ∀ N : ℕ, Fin (N + 1) → D := fun N i ↦ X i.1 ω
  have hpts_weak : Tendsto (fun N ↦ empiricalPlan (pts N)) atTop (𝓝 P) := by
    have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
    let μ_W : ℕ → TauCeti.WassersteinSpace 1 D := fun N ↦
      TauCeti.WassersteinSpace.mk (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) N)
        (hasFiniteMoment_empiricalMeasure 1 (fun i ↦ X i ω) N)
    let P_W : TauCeti.WassersteinSpace 1 D := TauCeti.WassersteinSpace.mk P hP_mom
    have hW_lim : Tendsto μ_W atTop (𝓝 P_W) := by
      rw [tendsto_iff_edist_tendsto_0]
      simpa only [TauCeti.WassersteinSpace.edist_def, TauCeti.WassersteinSpace.coe_mk,
        μ_W, P_W] using hω_W₁
    have hprob_lim :=
      (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure (p := 1)
        (X := D)).continuousAt.tendsto.comp hW_lim
    change Tendsto (fun N ↦ TauCeti.WassersteinSpace.toProbabilityMeasure (μ_W N)) atTop
      (𝓝 (TauCeti.WassersteinSpace.toProbabilityMeasure P_W)) at hprob_lim
    rw [TauCeti.WassersteinSpace.coe_mk] at hprob_lim
    refine hprob_lim.congr fun N ↦ ?_
    rw [TauCeti.WassersteinSpace.coe_mk]
    exact (empiricalPlan_eq_empiricalMeasure (fun i ↦ X i ω)).symm
  have hcost_real : Tendsto (fun N : ℕ ↦
      ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (N + 1),
        ‖(toWeakSpace ℝ (L2Ctrl m T)).symm (pts N i).2.1‖ ^ 2)
      atTop (𝓝 (∫ p : D, g p ∂(P : Measure D))) := by
    have hmean_eq : Ps[Y 0] = ∫ p : D, g p ∂(P : Measure D) :=
      (hX_law 0).integral_comp hg_meas.aestronglyMeasurable
    have hshift := hω_slln.comp (tendsto_add_atTop_nat 1)
    rw [hmean_eq] at hshift
    refine hshift.congr fun N ↦ ?_
    simp only [Function.comp_apply, smul_eq_mul, Y, g, pts]
    congr 1
    exact (Fin.sum_univ_eq_sum_range (fun i ↦ ‖(toWeakSpace ℝ (L2Ctrl m T)).symm (X i ω).2.1‖ ^ 2)
      (N + 1)).symm
  have hcost_enn : Tendsto (fun N ↦ controlCost T (empiricalPlan (pts N))) atTop
      (𝓝 (controlCost T P)) := by
    have heq_G : ∀ N, controlCost T (empiricalPlan (pts N)) = ENNReal.ofReal
        (((N + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (N + 1),
          ‖(toWeakSpace ℝ (L2Ctrl m T)).symm (pts N i).2.1‖ ^ 2) := by
      intro N
      have hN_pos : (0 : ℝ) < (N + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos N)
      have hmeas_g : Measurable (fun p : ControlDomain d m T Ω U ↦
          ENNReal.ofReal (‖(toWeakSpace ℝ (L2Ctrl m T)).symm p.2.1‖ ^ 2)) :=
        hg_meas.ennreal_ofReal
      rw [controlCost_def, empiricalPlan_toMeasure, lintegral_smul_measure, lintegral_sum_measure]
      simp_rw [lintegral_dirac' _ hmeas_g, tsum_fintype, smul_eq_mul]
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hN_pos.le),
        ENNReal.ofReal_inv_of_pos hN_pos, ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    simp_rw [heq_G, ← hg_mean]
    exact (ENNReal.continuous_ofReal.tendsto _).comp hcost_real
  have hR_comp : IsCompact (reachableSet f₀ f T Ω U) :=
    isCompact_reachableSet hT hf hΩ hU_comp hU_conv
  obtain ⟨R₀_raw, hR₀_raw⟩ := hR_comp.isBounded.subset_closedBall (0 : State d)
  set R₀ : ℝ := max R₀_raw 0
  have hR_sub : reachableSet f₀ f T Ω U ⊆ Metric.closedBall (0 : State d) R₀ :=
    hR₀_raw.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨Rk_raw, hRk_raw⟩ :=
    (mollifiedKernel_hasCompactSupport k hδ).isBounded.subset_closedBall (0 : State d)
  set Rk : ℝ := max Rk_raw 0
  have hk_supp_sub : ∀ w : State d, Rk < ‖w‖ → mollifiedKernel k δ w = 0 := fun w hw ↦ by
    by_contra hne
    have hw_mem : w ∈ Metric.closedBall (0 : State d) Rk :=
      (hRk_raw.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))
        (subset_tsupport _ hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hw_mem
    linarith
  let μ_N : ℕ → ProbabilityMeasure (State d) := fun N ↦
    pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv (empiricalPlan (pts N))
  let μ_P : ProbabilityMeasure (State d) :=
    pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv P
  have hμ_tend : Tendsto μ_N atTop (𝓝 μ_P) :=
    (continuous_pushforwardEndpoint hT hf hU_comp hU_conv).continuousAt.tendsto.comp hpts_weak
  obtain ⟨Mk_raw, hMk_raw_nn, hMk_raw⟩ := k.bounded
  let Mk : ℝ := δ ^ (-(d : ℤ)) * Mk_raw
  have hμ_zero_out : ∀ (ν : ProbabilityMeasure (State d)),
      (ν : Measure (State d)) (reachableSet f₀ f T Ω U)ᶜ = 0 →
      ∀ y : State d, y ∉ Metric.closedBall (0 : State d) (R₀ + Rk) →
      mollifiedDensity k δ ν y = 0 := by
    intro ν hν_supp y hy
    have hy_norm : R₀ + Rk < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    rw [mollifiedDensity_apply]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_iff.mpr hν_supp] with x hx
    have hx_norm : ‖x‖ ≤ R₀ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR_sub hx
    have hdiff_norm : Rk < ‖y - x‖ := by
      have := norm_sub_norm_le y x
      linarith
    exact hk_supp_sub (y - x) hdiff_norm
  have hμ_le_Mk : ∀ (ν : ProbabilityMeasure (State d)) (y : State d),
      mollifiedDensity k δ ν y ≤ Mk := fun ν y ↦ by
    calc mollifiedDensity k δ ν y
      _ = ∫ x, mollifiedKernel k δ (y - x) ∂(ν : Measure (State d)) := rfl
      _ ≤ ∫ _x, Mk ∂(ν : Measure (State d)) := by
          refine integral_mono_of_nonneg
            (Eventually.of_forall fun x ↦ mollifiedKernel_nonneg k hδ _)
            (integrable_const _) (Eventually.of_forall fun x ↦ ?_)
          exact mul_le_mul_of_nonneg_left (hMk_raw _) (zpow_nonneg hδ.le _)
      _ = Mk := by simp
  have hmoll_int_tend : Tendsto (fun N ↦ ∫ y : State d, (mollifiedDensity k δ (μ_N N) y) ^ 2)
      atTop (𝓝 (∫ y : State d, (mollifiedDensity k δ μ_P y) ^ 2)) := by
    have hdom : Integrable (fun y : State d ↦
        (Metric.closedBall (0 : State d) (R₀ + Rk)).indicator (fun _ ↦ Mk ^ 2) y) := by
      rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
      exact integrableOn_const
        (hs := (isCompact_closedBall (0 : State d) (R₀ + Rk)).measure_lt_top.ne)
    refine tendsto_integral_of_dominated_convergence
      (fun y ↦ (Metric.closedBall (0 : State d) (R₀ + Rk)).indicator (fun _ ↦ Mk ^ 2) y)
      (fun N ↦ (((continuous_mollifiedDensity_of_measure k hδ).comp
        (continuous_const.prodMk continuous_id)).pow 2).aestronglyMeasurable)
      hdom ?_ ?_
    · intro N
      filter_upwards with y
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hy : y ∈ Metric.closedBall (0 : State d) (R₀ + Rk)
      · rw [indicator_of_mem hy]
        exact pow_le_pow_left₀ (mollifiedDensity_nonneg k hδ (μ_N N) y) (hμ_le_Mk (μ_N N) y) 2
      · rw [indicator_of_notMem hy,
          hμ_zero_out (μ_N N)
            (pushforwardEndpoint_compl_reachableSet hT hf hΩ hU_comp hU_conv
              (empiricalPlan (pts N)))
            y hy,
          zero_pow two_ne_zero]
    · filter_upwards with y
      have hcont := (continuous_mollifiedDensity_of_measure k hδ).tendsto (μ_P, y)
      exact ((continuous_pow 2).tendsto _).comp
        (hcont.comp (hμ_tend.prodMk_nhds tendsto_const_nhds))
  have hmoll_enn : Tendsto (fun N ↦ mollifiedDensityEnergy k ε δ (μ_N N)) atTop
      (𝓝 (mollifiedDensityEnergy k ε δ μ_P)) := by
    simp only [mollifiedDensityEnergy_def]
    exact (ENNReal.Tendsto.const_mul ((ENNReal.continuous_ofReal.tendsto _).comp hmoll_int_tend)
      (.inr (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hε).ne')))
  have hrot_tend : Tendsto (fun N ↦
      rotEpsDeltaEnergy f₀ f T hT hf hU_comp hU_conv k ε δ (empiricalPlan (pts N)))
      atTop (𝓝 (rotEpsDeltaEnergy f₀ f T hT hf hU_comp hU_conv k ε δ P)) := by
    simp only [rotEpsDeltaEnergy_def]
    exact hcost_enn.add hmoll_enn
  refine ⟨pts, hpts_weak, ?_⟩
  have hrot_ereal := EReal.tendsto_coe_ennreal.mpr hrot_tend
  refine hrot_ereal.congr fun N ↦ ?_
  rw [rotEpsDeltaEnergy_empiricalPlan f₀ f T hT hf hU_comp hU_conv k hε hδ (pts N),
    EReal.coe_ennreal_ofReal, max_eq_left (particleEnergy_nonneg f₀ f T k hε hδ (pts N))]

/-- **Repaired recovery sequence as $N \to \infty$**: for every `P ∈ P(Ω × U)`, there exists a
sequence of `(N + 1)`-particle configurations `pts N` such that `empiricalPlan (pts N) → P`
narrowly and `limsup (fun N ↦ particleEnergy (pts N)) ≤ rotEpsDeltaEnergy k ε δ P` in `EReal`. -/
theorem prop_gamma1_vi {d m : ℕ} {f₀ : State d → State d} {f : Fin m → State d → State d}
    {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f) {Ω : Set (State d)}
    (hΩ : IsCompact Ω) {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (k : SymmetricPositiveMollifier d) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (P : ProbabilityMeasure (ControlDomain d m T Ω U)) :
    ∃ pts : ∀ N : ℕ, Fin (N + 1) → ControlDomain d m T Ω U,
      Tendsto (fun N ↦ empiricalPlan (pts N)) atTop (𝓝 P) ∧
        limsup (fun N ↦ (particleEnergy f₀ f T k ε δ (pts N) : EReal)) atTop ≤
          (rotEpsDeltaEnergy f₀ f T hT hf hU_comp hU_conv k ε δ P : EReal) := by
  obtain ⟨pts, hweak, hlim⟩ :=
    exists_empirical_tendsto_particleEnergy hT hf hΩ hU_comp hU_conv k hε hδ P
  exact ⟨pts, hweak, hlim.limsup_eq.le⟩

/-- **$\Gamma$-convergence of the extended particle functional
$\mathcal{E}_{\varepsilon,\delta,N+1}$ to $\mathcal{E}_{\varepsilon,\delta}$** as
$N \to \infty$. -/
theorem tendstoGamma_extendedParticle_rotEpsDelta {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ω : Set (State d)} (hΩ : IsCompact Ω) {U : Set (Ctrl m)} (hU_comp : IsCompact U)
    (hU_conv : Convex ℝ U) (k : SymmetricPositiveMollifier d) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    TauCeti.TendstoGamma
      (fun N (P : ProbabilityMeasure (ControlDomain d m T Ω U)) ↦
        (extendedParticleEnergy (N + 1) f₀ f T hT hf hU_comp hU_conv k ε δ P : EReal))
      (fun P ↦ (rotEpsDeltaEnergy f₀ f T hT hf hU_comp hU_conv k ε δ P : EReal)) where
  le_liminf _ _ hP := prop_gamma1_v_extended hT hf hΩ hU_comp hU_conv k hε hδ hP
  exists_tendsto_limsup_le P := by
    obtain ⟨pts, hweak, hlim⟩ :=
      exists_empirical_tendsto_particleEnergy hT hf hΩ hU_comp hU_conv k hε hδ P
    refine ⟨fun N ↦ empiricalPlan (pts N), hweak, ?_⟩
    have heq : (fun N ↦ (extendedParticleEnergy (N + 1) f₀ f T hT hf hU_comp hU_conv k ε δ
        (empiricalPlan (pts N)) : EReal)) =
        fun N ↦ (particleEnergy f₀ f T k ε δ (pts N) : EReal) := by
      ext N
      rw [extendedParticleEnergy_empiricalPlan f₀ f T hT hf hU_comp hU_conv k hε hδ,
        EReal.coe_ennreal_ofReal, max_eq_left (particleEnergy_nonneg f₀ f T k hε hδ (pts N))]
    rw [heq]
    exact hlim.limsup_eq.le

end GammaParticle

/-! ### Part 4: Non-Vacuity of Mollifiers and Constant-Sequence Counterexample -/

section Counterexample

/-- Every Euclidean space $\mathbb{R}^d$ admits a symmetric positive mollifier, constructed from a
normalized radial smooth bump function. -/
theorem nonempty_symmetricPositiveMollifier (d : ℕ) :
    Nonempty (SymmetricPositiveMollifier d) := by
  let b : ContDiffBump (0 : State d) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨⟨b.normed volume, b.contDiff_normed, b.nonneg_normed, fun x ↦ b.normed_neg x,
    b.hasCompactSupport_normed, b.integral_normed⟩⟩

/-- **Erratum counterexample for the constant-sequence recovery inequality**: on the 1D system
`d = 1`, `m = 1`, `f₀ = 0`, `f₁ = 1`, `T = 1`, `Ω = [-1, 1]`, `U = [-1, 1]` (satisfying all
standing regularity, compactness, and Lebesgue-measure assumptions), the uniform measure `P` on
`[-1, 1] × {0}` is non-atomic and therefore cannot be an `N`-particle empirical plan for any
`N ≥ 1`. Consequently, for every mollifier `k` and `ε, δ > 0`, `rotEpsDeltaEnergy P < ⊤` while
`extendedParticleEnergy (N + 1) P = ⊤` for all `N`, refuting the constant-sequence recovery
inequality. -/
theorem not_prop_gamma1_vi_const_sequence_empirical :
    ∃ (f₀ : State 1 → State 1) (f : Fin 1 → State 1 → State 1) (T : ℝ)
      (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
      (Ω : Set (State 1)) (U : Set (Ctrl 1)) (hU : IsCompactConvexCtrlSet U)
      (P : ProbabilityMeasure (ControlDomain 1 1 T Ω U)),
      IsCompactInitialSet Ω ∧ HasPosFiniteLebesgueReachable f₀ f T Ω U ∧
        ∀ (k : SymmetricPositiveMollifier 1) {ε δ : ℝ}, 0 < ε → 0 < δ →
          (rotEpsDeltaEnergy f₀ f T hT hf hU.2.1 hU.2.2 k ε δ P : EReal) < ⊤ ∧
            ¬ limsup (fun N : ℕ ↦
                (extendedParticleEnergy (N + 1) f₀ f T hT hf hU.2.1 hU.2.2 k ε δ P : EReal))
                atTop ≤
              (rotEpsDeltaEnergy f₀ f T hT hf hU.2.1 hU.2.2 k ε δ P : EReal) := by
  let f₀ : State 1 → State 1 := fun _ ↦ 0
  let e₀ : State 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let f : Fin 1 → State 1 → State 1 := fun _ _ ↦ e₀
  have hf : HasSmoothLinearGrowth f₀ f := by
    refine ⟨contDiff_const, fun _ ↦ contDiff_const, ⟨1, one_pos, fun x ↦ ?_, fun _ x ↦ ?_⟩⟩
    · simp only [f₀, norm_zero, one_mul]
      linarith [norm_nonneg x]
    · have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      simp only [f, he₀, one_mul]
      linarith [norm_nonneg x]
  let Ω : Set (State 1) := Metric.closedBall 0 1
  have hΩ_ne : Ω.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hΩ_comp : IsCompact Ω := isCompact_closedBall 0 1
  have hΩ : IsCompactInitialSet Ω := ⟨hΩ_ne, hΩ_comp⟩
  let U : Set (Ctrl 1) := Metric.closedBall 0 1
  have hU_ne : U.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hU_comp : IsCompact U := isCompact_closedBall 0 1
  have hU_conv : Convex ℝ U := convex_closedBall 0 1
  have hU : IsCompactConvexCtrlSet U := ⟨hU_ne, hU_comp, hU_conv⟩
  have hT : (0 : ℝ) ≤ 1 := zero_le_one
  let u₀ : AdmissibleCtrl 1 1 U :=
    ⟨0, by
      rw [mem_admissibleControlSet_iff, map_zero]
      exact (Lp.coeFn_zero (Ctrl 1) 2 (volume.restrict (Icc 0 1))).mono fun t ht ↦ by
        rw [ht]
        simp [U]⟩
  have hΩ_sub_R : Ω ⊆ reachableSet f₀ f 1 Ω U := by
    intro x₀ hx₀
    refine ⟨x₀, hx₀, u₀.1, u₀.2, ?_⟩
    rw [endpointMap_apply, map_zero]
    have hsol : IsControlAffineSol f₀ f 1 x₀ (fun t ↦ (0 : L2Ctrl 1 1) t) (fun _ ↦ x₀) := by
      refine ⟨continuousOn_const, fun t ht ↦ ?_⟩
      have hae_on : ∀ᵐ s ∂volume.restrict (Icc 0 1),
          controlAffineField f₀ f x₀ ((0 : L2Ctrl 1 1) s) = 0 := by
        filter_upwards [Lp.coeFn_zero (Ctrl 1) 2 (volume.restrict (Icc 0 1))] with s hs
        rw [hs]
        rw [controlAffineField_def]
        simp [f₀]
      have hae_t : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
          controlAffineField f₀ f x₀ ((0 : L2Ctrl 1 1) s) = 0 :=
        ae_mono (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
          (le_refl volume)) hae_on
      have hint0 : ∫ s in (0 : ℝ)..t, controlAffineField f₀ f x₀ ((0 : L2Ctrl 1 1) s) = 0 := by
        rw [intervalIntegral.integral_of_le ht.1]
        exact integral_eq_zero_of_ae hae_t
      rw [hint0, add_zero]
    exact (eqOn_traj_of_isControlAffineSol hT hf x₀ (0 : L2Ctrl 1 1) hsol
      (right_mem_Icc.mpr hT)).symm
  have hpos : 0 < volume (reachableSet f₀ f 1 Ω U) := by
    refine lt_of_lt_of_le ?_ (measure_mono (Metric.ball_subset_closedBall.trans hΩ_sub_R))
    exact Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hfin : volume (reachableSet f₀ f 1 Ω U) < ⊤ :=
    (isCompact_reachableSet hT hf hΩ_comp hU_comp hU_conv).measure_lt_top
  have hR : HasPosFiniteLebesgueReachable f₀ f 1 Ω U := ⟨hpos, hfin⟩
  let cΩ : ℝ≥0∞ := volume Ω
  have hcΩ_pos : 0 < cΩ :=
    lt_of_lt_of_le (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩)
      (measure_mono Metric.ball_subset_closedBall)
  have hcΩ_fin : cΩ < ⊤ := hΩ_comp.measure_lt_top
  let μΩ : Measure (State 1) := cΩ⁻¹ • volume.restrict Ω
  have hμΩ_prob : IsProbabilityMeasure μΩ := by
    refine ⟨?_⟩
    dsimp only [μΩ]
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hcΩ_pos.ne' hcΩ_fin.ne
  let PΩ_meas : Measure ↥Ω := μΩ.comap Subtype.val
  have hΩ_mble : MeasurableSet Ω := Metric.isClosed_closedBall.measurableSet
  have hEmb : MeasurableEmbedding (Subtype.val : ↥Ω → State 1) :=
    MeasurableEmbedding.subtype_coe hΩ_mble
  have hPΩ_prob : IsProbabilityMeasure PΩ_meas := by
    refine ⟨?_⟩
    dsimp only [PΩ_meas]
    rw [hEmb.comap_apply, image_univ, Subtype.range_coe_subtype]
    have hcomp : μΩ Ωᶜ = 0 := by
      dsimp only [μΩ]
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply hΩ_mble.compl, compl_inter_self,
        measure_empty, mul_zero]
    exact (prob_compl_eq_zero_iff hΩ_mble).mp hcomp
  let PΩ : ProbabilityMeasure ↥Ω := ⟨PΩ_meas, hPΩ_prob⟩
  let P : ProbabilityMeasure (ControlDomain 1 1 1 Ω U) := PΩ.prod (diracProba u₀)
  refine ⟨f₀, f, 1, hT, hf, Ω, U, hU, P, hΩ, hR, fun k ε δ hε hδ ↦ ?_⟩
  have hP_lt : (rotEpsDeltaEnergy f₀ f 1 hT hf hU_comp hU_conv k ε δ P : EReal) < ⊤ := by
    rw [← EReal.coe_ennreal_top, EReal.coe_ennreal_lt_coe_ennreal_iff, rotEpsDeltaEnergy_def]
    refine ENNReal.add_lt_top.mpr ⟨controlCost_lt_top hT hU_comp P, ?_⟩
    rw [mollifiedDensityEnergy_def]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hε))
      ENNReal.ofReal_lt_top
  have : PolishSpace (ControlDomain 1 1 1 Ω U) := polishSpace_controlDomain hΩ_comp hU_comp hU_conv
  have hP_no_emp : ∀ N : ℕ, [NeZero N] →
      ¬ ∃ pts : Fin N → ControlDomain 1 1 1 Ω U, empiricalPlan pts = P := by
    intro N _ ⟨pts, hpts⟩
    let p₀ : ControlDomain 1 1 1 Ω U := pts ⟨0, NeZero.pos N⟩
    have hP_zero : (P : Measure (ControlDomain 1 1 1 Ω U)) {p₀} = 0 := by
      have hsub : ({p₀} : Set (ControlDomain 1 1 1 Ω U)) ⊆ {p₀.1} ×ˢ univ := by
        intro q hq
        rw [mem_singleton_iff] at hq
        subst hq
        exact ⟨rfl, trivial⟩
      refine nonpos_iff_eq_zero.mp ((measure_mono hsub).trans_eq ?_)
      dsimp only [P]
      rw [ProbabilityMeasure.toMeasure_prod, Measure.prod_prod]
      have hPΩ_sing : (PΩ : Measure ↥Ω) {p₀.1} = 0 := by
        change PΩ_meas {p₀.1} = 0
        dsimp only [PΩ_meas, μΩ]
        rw [hEmb.comap_apply, image_singleton, smul_apply, smul_eq_mul,
          Measure.restrict_apply (MeasurableSet.singleton _)]
        have hvol0 : volume ({p₀.1.1} ∩ Ω) = 0 :=
          measure_mono_null inter_subset_left (measure_singleton p₀.1.1)
        rw [hvol0, mul_zero]
      rw [hPΩ_sing, zero_mul]
    have hemp_pos : 0 < (empiricalPlan pts : Measure (ControlDomain 1 1 1 Ω U)) {p₀} := by
      rw [empiricalPlan_toMeasure, smul_apply, smul_eq_mul,
        Measure.sum_apply _ isClosed_singleton.measurableSet]
      have hN_ne : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
      have hterm : (1 : ℝ≥0∞) ≤ ∑' i : Fin N, Measure.dirac (pts i) {p₀} := by
        rw [tsum_fintype]
        refine (Finset.single_le_sum (f := fun i : Fin N ↦ Measure.dirac (pts i) {p₀})
          (fun _ _ ↦ bot_le) (Finset.mem_univ ⟨0, NeZero.pos N⟩)).trans_eq' ?_
        simp [p₀]
      calc (0 : ℝ≥0∞) < (N : ℝ≥0∞)⁻¹ * 1 :=
            ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hN_ne) one_ne_zero
        _ ≤ (N : ℝ≥0∞)⁻¹ * ∑' i : Fin N, Measure.dirac (pts i) {p₀} := by gcongr
    rw [hpts, hP_zero] at hemp_pos
    exact lt_irrefl _ hemp_pos
  have hext_top : ∀ N : ℕ,
      (extendedParticleEnergy (N + 1) f₀ f 1 hT hf hU_comp hU_conv k ε δ P : EReal) = ⊤ := by
    intro N
    rw [extendedParticleEnergy_of_not_empirical f₀ f 1 hT hf hU_comp hU_conv k ε δ
        (hP_no_emp (N + 1)),
      EReal.coe_ennreal_top]
  refine ⟨hP_lt, ?_⟩
  simp_rw [hext_top, limsup_const]
  exact not_le_of_gt hP_lt

end Counterexample

/-! ### Part 5: Convergence of Minimizers (`prop:OTsamp-conv` (i)–(iii)) -/

section ConvergenceOfMinimizers

/-- **Convergence of minimizers as $\varepsilon \downarrow 0$**: any sequence of minimizers
`P_seq n` of `rotEpsEnergy (ε n)` (`ε n → 0⁺`) admits a narrowly convergent subsequence whose
limit minimizes `rotEnergy`, and the full sequence of terminal pushforwards
`pushforwardEndpoint (P_seq n)` converges narrowly to `uniformReachableMeasure`. -/
theorem prop_OTsamp_conv_i {d m : ℕ} {f₀ : State d → State d} {f : Fin m → State d → State d}
    {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f) {Ω : Set (State d)}
    (hΩ_ne : Ω.Nonempty) (hΩ : IsCompact Ω) {U : Set (Ctrl m)} (hU_ne : U.Nonempty)
    (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (hpos : 0 < volume (reachableSet f₀ f T Ω U))
    (hfin : volume (reachableSet f₀ f T Ω U) < ⊤)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    {P_seq : ℕ → ProbabilityMeasure (ControlDomain d m T Ω U)}
    (hmin_seq : ∀ n, IsMinOn (rotEpsEnergy f₀ f T hT hf hU_comp hU_conv (ε n)) univ (P_seq n)) :
    (∃ (P : ProbabilityMeasure (ControlDomain d m T Ω U)) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (P_seq ∘ φ) atTop (𝓝 P) ∧
        IsMinOn (rotEnergy f₀ f T hT hf hU_comp hU_conv hpos hfin) univ P) ∧
      Tendsto (fun n ↦ pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv (P_seq n)) atTop
        (𝓝 (uniformReachableMeasure f₀ f T Ω U hpos hfin)) := by
  set c : ℝ := (volume (reachableSet f₀ f T Ω U)).toReal
  let F : ℕ → ProbabilityMeasure (ControlDomain d m T Ω U) → EReal := fun n Q ↦
    (rotEpsEnergy f₀ f T hT hf hU_comp hU_conv (ε n) Q : EReal) - ((c * ε n)⁻¹ : EReal)
  have hG : TauCeti.TendstoGamma F
      (fun Q ↦ (rotEnergy f₀ f T hT hf hU_comp hU_conv hpos hfin Q : EReal)) :=
    tendstoGamma_rotEps_rot hT hf hΩ hU_comp hU_conv hpos hfin hε_pos hε_lim
  have hF_min : ∀ n, IsMinOn (F n) univ (P_seq n) := fun n Q _ ↦ by
    dsimp only [F]
    exact EReal.sub_le_sub
      (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hmin_seq n (mem_univ Q))) le_rfl
  obtain ⟨P₀, hP₀_eq⟩ := feasible_rot hT hf hΩ_ne hΩ hU_ne hU_comp hU_conv hpos hfin
  have hP₀_lt : rotEnergy f₀ f T hT hf hU_comp hU_conv hpos hfin P₀ < ⊤ := by
    rw [rotEnergy_def, hP₀_eq, barrierEnergy_eq_zero_iff.mpr rfl, add_zero]
    exact controlCost_lt_top hT hU_comp P₀
  have hmin_push : ∀ Q, IsMinOn (rotEnergy f₀ f T hT hf hU_comp hU_conv hpos hfin) univ Q →
      pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv Q =
        uniformReachableMeasure f₀ f T Ω U hpos hfin := by
    intro Q hQ
    have hQ_lt : rotEnergy f₀ f T hT hf hU_comp hU_conv hpos hfin Q < ⊤ :=
      (hQ (mem_univ P₀)).trans_lt hP₀_lt
    rw [rotEnergy_def, ENNReal.add_lt_top] at hQ_lt
    by_contra hne
    have htop : barrierEnergy f₀ f T Ω U hpos hfin
        (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv Q) = ⊤ :=
      barrierEnergy_eq_top_of_ne hne
    exact hQ_lt.2.ne htop
  refine ⟨?_, ?_⟩
  · obtain ⟨P, φ, hφ, hφ_lim⟩ := tendsto_subseq_controlDomain_prob hΩ hU_comp hU_conv P_seq
    have hmin_E : IsMinOn (fun Q ↦ (rotEnergy f₀ f T hT hf hU_comp hU_conv hpos hfin Q : EReal))
        univ P :=
      hG.isMinOn_of_tendsto hF_min hφ.tendsto_atTop hφ_lim
    refine ⟨P, φ, hφ, hφ_lim, fun Q hQ ↦ ?_⟩
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mp (hmin_E hQ)
  · refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨P', ψ, hψ, hψ_lim⟩ :=
      tendsto_subseq_controlDomain_prob hΩ hU_comp hU_conv (fun k ↦ P_seq (ns k))
    have hmin_E : IsMinOn (fun Q ↦ (rotEnergy f₀ f T hT hf hU_comp hU_conv hpos hfin Q : EReal))
        univ P' :=
      (hG.comp hns).isMinOn_of_tendsto (fun k ↦ hF_min (ns k)) hψ.tendsto_atTop hψ_lim
    have hmin_P' : IsMinOn (rotEnergy f₀ f T hT hf hU_comp hU_conv hpos hfin) univ P' :=
      fun Q hQ ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mp (hmin_E hQ)
    have hpush_P' := hmin_push P' hmin_P'
    refine ⟨ψ, ?_⟩
    have hcont := (continuous_pushforwardEndpoint hT hf hU_comp hU_conv).continuousAt.tendsto.comp
      hψ_lim
    rwa [hpush_P'] at hcont

/-- **Convergence of minimizers as $\delta \to 0$**: any sequence of minimizers `P_seq n` of
`rotEpsDeltaEnergy k ε (δ n)` (`δ n → 0⁺`) admits a narrowly convergent subsequence whose limit
minimizes `rotEpsEnergy ε`. -/
theorem prop_OTsamp_conv_ii {d m : ℕ} {f₀ : State d → State d} {f : Fin m → State d → State d}
    {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f) {Ω : Set (State d)}
    (hΩ : IsCompact Ω) {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (k : SymmetricPositiveMollifier d) {ε : ℝ} (hε : 0 < ε)
    {δ : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ n) (hδ_lim : Tendsto δ atTop (𝓝 0))
    {P_seq : ℕ → ProbabilityMeasure (ControlDomain d m T Ω U)}
    (hmin_seq : ∀ n,
      IsMinOn (rotEpsDeltaEnergy f₀ f T hT hf hU_comp hU_conv k ε (δ n)) univ (P_seq n)) :
    ∃ (P : ProbabilityMeasure (ControlDomain d m T Ω U)) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (P_seq ∘ φ) atTop (𝓝 P) ∧
        IsMinOn (rotEpsEnergy f₀ f T hT hf hU_comp hU_conv ε) univ P := by
  have hG := tendstoGamma_rotEpsDelta_rotEps hT hf hΩ hU_comp hU_conv k hε hδ_pos hδ_lim
  have hF_min : ∀ n, IsMinOn
      (fun Q ↦ (rotEpsDeltaEnergy f₀ f T hT hf hU_comp hU_conv k ε (δ n) Q : EReal)) univ
      (P_seq n) := fun n Q hQ ↦
    EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hmin_seq n hQ)
  obtain ⟨P, φ, hφ, hφ_lim⟩ := tendsto_subseq_controlDomain_prob hΩ hU_comp hU_conv P_seq
  have hmin_E : IsMinOn (fun Q ↦ (rotEpsEnergy f₀ f T hT hf hU_comp hU_conv ε Q : EReal))
      univ P :=
    hG.isMinOn_of_tendsto hF_min hφ.tendsto_atTop hφ_lim
  exact ⟨P, φ, hφ, hφ_lim, fun Q hQ ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mp (hmin_E hQ)⟩

/-- **Convergence of minimizers as $N \to \infty$**: for any sequence of `(N + 1)`-particle
minimizers `pts N` of `particleEnergy`, the empirical plans `empiricalPlan (pts N)` admit a
narrowly convergent subsequence whose limit minimizes `rotEpsDeltaEnergy`. -/
theorem prop_OTsamp_conv_iii {d m : ℕ} {f₀ : State d → State d} {f : Fin m → State d → State d}
    {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f) {Ω : Set (State d)}
    (hΩ : IsCompact Ω) {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (k : SymmetricPositiveMollifier d) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {pts : ∀ N : ℕ, Fin (N + 1) → ControlDomain d m T Ω U}
    (hmin_seq : ∀ N, IsMinOn (particleEnergy f₀ f T k ε δ) univ (pts N)) :
    ∃ (P : ProbabilityMeasure (ControlDomain d m T Ω U)) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (fun j ↦ empiricalPlan (pts (φ j))) atTop (𝓝 P) ∧
        IsMinOn (rotEpsDeltaEnergy f₀ f T hT hf hU_comp hU_conv k ε δ) univ P := by
  let P_seq : ℕ → ProbabilityMeasure (ControlDomain d m T Ω U) := fun N ↦ empiricalPlan (pts N)
  obtain ⟨P, φ, hφ, hφ_lim⟩ := tendsto_subseq_controlDomain_prob hΩ hU_comp hU_conv P_seq
  refine ⟨P, φ, hφ, hφ_lim, fun Q _ ↦ ?_⟩
  change rotEpsDeltaEnergy f₀ f T hT hf hU_comp hU_conv k ε δ P ≤
    rotEpsDeltaEnergy f₀ f T hT hf hU_comp hU_conv k ε δ Q
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff]
  obtain ⟨q_pts, -, hq_tend⟩ :=
    exists_empirical_tendsto_particleEnergy hT hf hΩ hU_comp hU_conv k hε hδ Q
  have hliminf := prop_gamma1_v_seq hT hf hΩ hU_comp hU_conv k hε hδ hφ_lim
  have hcmp : ∀ j,
      (rotEpsDeltaEnergy f₀ f T hT hf hU_comp hU_conv k ε δ (P_seq (φ j)) : EReal) ≤
        (particleEnergy f₀ f T k ε δ (q_pts (φ j)) : EReal) := by
    intro j
    dsimp only [P_seq]
    rw [rotEpsDeltaEnergy_empiricalPlan f₀ f T hT hf hU_comp hU_conv k hε hδ (pts (φ j)),
      EReal.coe_ennreal_ofReal, max_eq_left (particleEnergy_nonneg f₀ f T k hε hδ (pts (φ j)))]
    exact EReal.coe_le_coe_iff.mpr (hmin_seq (φ j) (mem_univ _))
  calc (rotEpsDeltaEnergy f₀ f T hT hf hU_comp hU_conv k ε δ P : EReal)
    _ ≤ liminf (fun j ↦
          (rotEpsDeltaEnergy f₀ f T hT hf hU_comp hU_conv k ε δ (P_seq (φ j)) : EReal))
          atTop := hliminf
    _ ≤ liminf (fun j ↦ (particleEnergy f₀ f T k ε δ (q_pts (φ j)) : EReal)) atTop :=
        liminf_le_liminf (Eventually.of_forall hcmp)
    _ = (rotEpsDeltaEnergy f₀ f T hT hf hU_comp hU_conv k ε δ Q : EReal) :=
        (hq_tend.comp hφ.tendsto_atTop).liminf_eq

end ConvergenceOfMinimizers

end Papers.arxiv_2509_15571
