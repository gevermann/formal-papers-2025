module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedemann Krannich, "A Benamou-Brenier
   formulation for the multi-marginal optimal transport problem with infimal convolution cost",
   arXiv:2512.12555, https://arxiv.org/abs/2512.12555. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12555.BarycenterEquiv
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.MeasureTheory.OptimalTransport.Duality.Certificate
import Papers.arxiv_2512_12555.InfConvOptimality
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.OptimalTransport.Duality.Basic
import TauCeti.Probability.Distributions.Uniform.Ball.Basic

/-!
# Envelope Stationarity and Non-Vacuity Witness for Velocity Equilibrium

This module provides:

* `gradient_eq_neg_gradient_norm_rpow_of_mem_dualContactSet`: envelope stationarity of a
  differentiable Kantorovich potential at a contact point `(y, T y)` for `c_p(x - y) = ‖x - y‖^p`.
* `nonvacuity_velocityEquilibrium_three_marginals`: explicit unconditional non-degenerate joint
  witness for `N = 3` distinct absolutely continuous uniform-ball probability measures on
  `EuclideanSpace ℝ (Fin 2)` (`p = 2`), satisfying all hypotheses of Lemma 2.2, Corollary 2.3,
  and Theorem 2.1 (`Remark 2.4`).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2512_12555

section EnvelopeOptimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Envelope stationarity for Kantorovich potentials: if `(ψ, φ)` is dual-feasible for
`c_p(y', x') = ‖x' - y'‖^p` (`1 < p`), `(y, T y)` lies in the contact set, and `ψ` is
differentiable at `y`, then `y` minimizes `y' ↦ ‖T y - y'‖^p - ψ y'` and therefore
`∇ ψ(y) = -∇ c_p(T y - y)`. -/
theorem gradient_eq_neg_gradient_norm_rpow_of_mem_dualContactSet {p : ℝ} (hp : 1 < p)
    {ψ φ : E → ℝ} {T : E → E} {y : E}
    (hfeas : TauCeti.DualFeasible
      (fun z : E × E ↦ ((edist z.1 z.2 ^ p : ℝ≥0∞) : EReal)) ψ φ)
    (hcontact : (y, T y) ∈ TauCeti.dualContactSet
      (fun z : E × E ↦ (edist z.1 z.2 ^ p : ℝ≥0∞)) ψ φ)
    (hdiff : DifferentiableAt ℝ ψ y) :
    gradient ψ y = -gradient (fun u : E ↦ ‖u‖ ^ p) (T y - y) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hedist_eq (y' x' : E) : edist y' x' ^ p = ENNReal.ofReal (‖x' - y'‖ ^ p) := by
    rw [eDist_eq_eNorm_sub, eNorm_sub_rev, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  have hmin : IsMinOn (fun y' : E ↦ ‖T y - y'‖ ^ p - ψ y') univ y := by
    intro y' _
    have hfeas' := hfeas.ofReal_add_le y' (T y)
    rw [hedist_eq y' (T y),
      ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (norm_nonneg _) p)] at hfeas'
    have hcont' := TauCeti.toReal_eq_of_mem_dualContactSet hcontact
    dsimp only at hcont'
    rw [hedist_eq y (T y), ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) p)] at hcont'
    calc ‖T y - y‖ ^ p - ψ y = (ψ y + φ (T y)) - ψ y := by rw [hcont']
      _ = φ (T y) := by ring
      _ ≤ ‖T y - y'‖ ^ p - ψ y' := le_sub_iff_add_le.2 (by linarith)
  have hloc : IsLocalMin (fun y' : E ↦ ‖T y - y'‖ ^ p - ψ y') y :=
    hmin.isLocalMin Filter.univ_mem
  have hgrad_cost : HasGradientAt (fun y' : E ↦ ‖T y - y'‖ ^ p)
      (-gradient (fun u : E ↦ ‖u‖ ^ p) (T y - y)) y := by
    have h1 := hasGradientAt_norm_sub_rpow hp (T y) y
    rwa [← gradient_norm_rpow hp (T y - y)] at h1
  have hgrad_diff : HasGradientAt (fun y' : E ↦ ‖T y - y'‖ ^ p - ψ y')
      (-gradient (fun u : E ↦ ‖u‖ ^ p) (T y - y) - gradient ψ y) y := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sub]
    exact (hasGradientAt_iff_hasFDerivAt.1 hgrad_cost).sub
      (hasGradientAt_iff_hasFDerivAt.1 hdiff.hasGradientAt)
  have hf0 := hloc.hasFDerivAt_eq_zero (hasGradientAt_iff_hasFDerivAt.1 hgrad_diff)
  have hg0 : -gradient (fun u : E ↦ ‖u‖ ^ p) (T y - y) - gradient ψ y = 0 :=
    (InnerProductSpace.toDual ℝ E).injective (by simpa using hf0)
  have hneg : -(gradient ψ y + gradient (fun u : E ↦ ‖u‖ ^ p) (T y - y)) = 0 := by
    convert hg0 using 1
    abel
  exact eq_neg_of_add_eq_zero_left (neg_eq_zero.1 hneg)

end EnvelopeOptimality

section IntendedDomainNonVacuity

private lemma hasFiniteMoment_sq_uniformBallMeasure
    (a : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.HasFiniteMoment 2 (TauCeti.Probability.uniformBallMeasure a 1) := by
  refine TauCeti.hasFiniteMoment_def.2
    ⟨0, (TauCeti.Probability.memLp_id_uniformBallMeasure a 1 2).congr_eNorm
      (by fun_prop) (.of_forall fun y ↦ ?_)⟩
  simp [eDist_eq_eNorm_sub]

private lemma integrable_mul_inner_add_of_hasFiniteMoment
    {ν : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν) (a b : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ a * inner ℝ y w + b) ν := by
  have hid : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ |a| * ‖w‖ * ‖y‖ + |b|) ν :=
    (((hν.memLp_id.integrable one_le_two).norm.const_mul (|a| * ‖w‖)).add (integrable_const |b|))
  refine hid.mono' (by fun_prop : Continuous fun y ↦ a * inner ℝ y w + b).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |a * inner ℝ y w + b| ≤ |a * inner ℝ y w| + |b| := abs_add_le _ _
    _ = |a| * |inner ℝ y w| + |b| := by rw [abs_mul]
    _ ≤ |a| * (‖y‖ * ‖w‖) + |b| := by gcongr; exact abs_real_inner_le_norm _ _
    _ = |a| * ‖w‖ * ‖y‖ + |b| := by ring

/-- **Intended-domain non-vacuity witness** (`N = 3`, `d = 2`, `p = 2`, Remark 2.4):
on `EuclideanSpace ℝ (Fin 2)`, the three pairwise distinct, absolutely continuous unit-ball
uniform probability measures `μ_i = uniformBallMeasure (c_i) 1` with `c = ![e, -e, 0]` (`‖e‖ = 1`)
have finite second moment, `2`-barycenter `ν̄ = uniformBallMeasure 0 1 ≪ volume`, optimal transport
maps `T^i(y) = y + c_i`, and dynamical optimizer `(ρ̄^i_t, v̄^i_t) = ((T^i_t)_# ν̄, c_i)`
jointly satisfying all hypotheses of Lemma 2.2, Corollary 2.3, and Theorem 2.1. -/
theorem nonvacuity_velocityEquilibrium_three_marginals :
    ∃ (μ : Fin 3 → Measure (EuclideanSpace ℝ (Fin 2)))
      (νbar : Measure (EuclideanSpace ℝ (Fin 2)))
      (T : Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (ρbar : Fin 3 → ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin 2)))
      (vbar : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure νbar ∧
      νbar ≪ volume ∧
      TauCeti.HasFiniteMoment 2 νbar ∧
      (∀ i, IsProbabilityMeasure (μ i)) ∧
      (∀ i, μ i ≪ volume) ∧
      (∀ i, TauCeti.HasFiniteMoment 2 (μ i)) ∧
      Pairwise (fun i j ↦ μ i ≠ μ j) ∧
      IsMinOn
        (fun ν ↦ ∑ i : Fin 3, TauCeti.wassersteinEDist 2 ν (μ i) ^ (2 : ℝ≥0∞).toReal)
        {ν | IsProbabilityMeasure ν} νbar ∧
      (∀ i, Measurable (T i)) ∧
      (∀ i, TauCeti.IsKantorovichOptimalTransportMap
        (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal) νbar (μ i) (T i)) ∧
      (∀ i, TauCeti.wassersteinEDist 2 νbar (μ i) ≠ ∞) ∧
      (∃ i, ∀ y, T i y - y ≠ 0) ∧
      (∀ i, TauCeti.IsContinuityEquation
        (fun t ↦ (ρbar i t : Measure (EuclideanSpace ℝ (Fin 2)))) (vbar i) 0 1) ∧
      (∀ i, ContinuousOn (ρbar i) (Icc 0 1)) ∧
      (∀ i, (ρbar i 0 : Measure (EuclideanSpace ℝ (Fin 2))) = νbar) ∧
      (∀ i, (ρbar i 1 : Measure (EuclideanSpace ℝ (Fin 2))) = μ i) ∧
      (∀ i, ∀ᵐ y ∂νbar, vbar i 0 y = T i y - y) ∧
      (∑ i : Fin 3, ∫⁻ t in Ioo 0 1, ∫⁻ x, ‖vbar i t x‖ₑ ^ (2 : ℝ≥0∞).toReal
        ∂(ρbar i t : Measure (EuclideanSpace ℝ (Fin 2)))) = dynamicalMMOTCost 2 μ := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let e : E2 := EuclideanSpace.single 0 1
  have he_norm : ‖e‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have he_ne : e ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  have he_ne_neg : e ≠ -e := fun h ↦ by
    have h2 : (2 : ℝ) • e = 0 := by
      calc (2 : ℝ) • e = e + e := two_smul ℝ e
        _ = e - (-e) := (sub_neg_eq_add e e).symm
        _ = 0 := sub_eq_zero.2 h
    have hn : ‖(2 : ℝ) • e‖ = 2 := by
      rw [norm_smul, Real.norm_of_nonneg zero_le_two, he_norm, mul_one]
    rw [h2, norm_zero] at hn
    norm_num at hn
  let c : Fin 3 → E2 := ![e, -e, 0]
  have hc_sum : ∑ i : Fin 3, c i = 0 := by simp [Fin.sum_univ_three, c]
  have hc_pair : Pairwise (fun i j ↦ c i ≠ c j) := by
    intro i j hij h
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact he_ne_neg h
    · exact he_ne h
    · exact he_ne_neg h.symm
    · exact hij rfl
    · exact he_ne (neg_eq_zero.1 h)
    · exact he_ne h.symm
    · exact he_ne (neg_eq_zero.1 h.symm)
    · exact hij rfl
  let νbar : Measure E2 := TauCeti.Probability.uniformBallMeasure 0 1
  let μ : Fin 3 → Measure E2 := fun i ↦ TauCeti.Probability.uniformBallMeasure (c i) 1
  have hν_prob : IsProbabilityMeasure νbar :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure zero_le_one
  have hν_ac : νbar ≪ volume :=
    TauCeti.Probability.uniformBallMeasure_absolutelyContinuous one_ne_zero
  have hν_mom : TauCeti.HasFiniteMoment 2 νbar := hasFiniteMoment_sq_uniformBallMeasure 0
  have hμ_prob : ∀ i : Fin 3, IsProbabilityMeasure (μ i) := fun _ ↦
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure zero_le_one
  have hμ_ac : ∀ i : Fin 3, μ i ≪ volume := fun _ ↦
    TauCeti.Probability.uniformBallMeasure_absolutelyContinuous one_ne_zero
  have hμ_mom : ∀ i : Fin 3, TauCeti.HasFiniteMoment 2 (μ i) := fun i ↦
    hasFiniteMoment_sq_uniformBallMeasure (c i)
  have hμ_pair : Pairwise (fun i j ↦ μ i ≠ μ j) := fun i j hij h ↦
    hc_pair hij (by
      have hm := congrArg (fun ν : Measure E2 ↦ ∫ x, x ∂ν) h
      simpa [μ, TauCeti.Probability.integral_id_uniformBallMeasure _ zero_le_one] using hm)
  let T : Fin 3 → E2 → E2 := fun i y ↦ y + c i
  have hT_meas : ∀ i : Fin 3, Measurable (T i) := fun _ ↦ measurable_id.add measurable_const
  have hT_law (i : Fin 3) : ProbabilityTheory.HasLaw (T i) (μ i) νbar :=
    ⟨(hT_meas i).aemeasurable, by
      rw [show T i = fun y : E2 ↦ c i + y from funext fun y ↦ add_comm y (c i)]
      exact (TauCeti.Probability.uniformBallMeasure_eq_map_const_add (c i) 1).symm⟩
  let φ : Fin 3 → E2 → ℝ := fun i y ↦ (-2 : ℝ) * inner ℝ y (c i)
  let ψ : Fin 3 → E2 → ℝ := fun i z ↦ (2 : ℝ) * inner ℝ z (c i) + (-‖c i‖ ^ 2)
  have hφ_sum (y : E2) : ∑ i : Fin 3, φ i y = 0 := by
    simp only [φ, ← Finset.mul_sum, ← inner_sum, hc_sum, inner_zero_right, mul_zero]
  have hedist_sq (y z : E2) :
      edist y z ^ (2 : ℝ≥0∞).toReal = ENNReal.ofReal (‖y - z‖ ^ 2) := by
    rw [ENNReal.toReal_ofNat, eDist_eq_eNorm_sub, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two]
    norm_cast
  have hfeas (i : Fin 3) : TauCeti.DualFeasible
      (fun z : E2 × E2 ↦ ((edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal : ℝ≥0∞) : EReal)) (φ i) (ψ i) := by
    rw [TauCeti.dualFeasible_iff_ofReal_add_le]
    intro y z
    rw [hedist_sq y z, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)]
    have hsq : 0 ≤ ‖(z - y) - c i‖ ^ 2 := sq_nonneg _
    have hexp : ‖(z - y) - c i‖ ^ 2 = ‖y - z‖ ^ 2 - 2 * inner ℝ (z - y) (c i) + ‖c i‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_sub_rev z y]
    have hlin : inner ℝ (z - y) (c i) = inner ℝ z (c i) - inner ℝ y (c i) :=
      inner_sub_left _ _ _
    dsimp only [φ, ψ]
    linarith
  have hcontact (i : Fin 3) (y : E2) : (y, T i y) ∈ TauCeti.dualContactSet
      (fun z : E2 × E2 ↦ edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal) (φ i) (ψ i) := by
    rw [TauCeti.mk_mem_dualContactSet_iff, hedist_sq y (T i y), EReal.coe_ennreal_ofReal,
      max_eq_left (sq_nonneg _)]
    norm_cast
    have hlin : inner ℝ (y + c i) (c i) = inner ℝ y (c i) + ‖c i‖ ^ 2 := by
      rw [inner_add_left, real_inner_self_eq_norm_sq]
    dsimp only [φ, ψ, T]
    rw [sub_add_cancel_left, norm_neg, hlin]
    ring
  have hφ_int {ν : Measure E2} [IsProbabilityMeasure ν] (hν : TauCeti.HasFiniteMoment 2 ν)
      (i : Fin 3) : Integrable (φ i) ν := by
    simpa [φ] using integrable_mul_inner_add_of_hasFiniteMoment hν (-2) 0 (c i)
  have hψ_int (i : Fin 3) : Integrable (ψ i) (μ i) :=
    integrable_mul_inner_add_of_hasFiniteMoment (hμ_mom i) 2 (-‖c i‖ ^ 2) (c i)
  have htr (i : Fin 3) : TauCeti.transportCost (fun z : E2 × E2 ↦ edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal)
      νbar (μ i) = ∫⁻ y, edist y (T i y) ^ (2 : ℝ≥0∞).toReal ∂νbar :=
    TauCeti.transportCost_eq_lintegral_of_ae_mem_dualContactSet (hT_law i) (hfeas i)
      (hφ_int hν_mom i) (hψ_int i) (ae_of_all _ (hcontact i))
  have hT_opt (i : Fin 3) : TauCeti.IsKantorovichOptimalTransportMap
      (fun z : E2 × E2 ↦ edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal) νbar (μ i) (T i) :=
    ⟨hT_law i, (TauCeti.transportMapCost_def ..).trans (htr i).symm⟩
  have hW_val (i : Fin 3) :
      TauCeti.wassersteinEDist 2 νbar (μ i) ^ (2 : ℝ≥0∞).toReal = ENNReal.ofReal (‖c i‖ ^ 2) := by
    rw [TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero (by simp),
      htr i]
    have hconst : (fun y : E2 ↦ edist y (T i y) ^ (2 : ℝ≥0∞).toReal) =
        fun _ : E2 ↦ ENNReal.ofReal (‖c i‖ ^ 2) := by
      ext y
      rw [hedist_sq y (T i y)]
      simp [T]
    rw [hconst, lintegral_const, measure_univ, mul_one]
  have hfin (i : Fin 3) : TauCeti.wassersteinEDist 2 νbar (μ i) ≠ ∞ := by
    intro htop
    have h1 := hW_val i
    rw [htop, ENNReal.toReal_ofNat, ENNReal.top_rpow_of_pos two_pos] at h1
    exact ENNReal.ofReal_ne_top h1.symm
  have hνbar : IsMinOn
      (fun ν ↦ ∑ i : Fin 3, TauCeti.wassersteinEDist 2 ν (μ i) ^ (2 : ℝ≥0∞).toReal)
      {ν | IsProbabilityMeasure ν} νbar := by
    refine isMinOn_iff.2 fun ν hν ↦ ?_
    let _ : IsProbabilityMeasure ν := hν
    by_cases hall : ∀ i : Fin 3, TauCeti.wassersteinEDist 2 ν (μ i) ≠ ∞
    · have hν' : TauCeti.HasFiniteMoment 2 ν :=
        (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
          (hμ_mom 0)).2 (by rw [TauCeti.wassersteinEDist_comm measurable_edist]; exact hall 0)
      have hψ_val (i : Fin 3) : ∫ z, ψ i z ∂μ i = ‖c i‖ ^ 2 := by
        have hmean := TauCeti.Probability.integral_id_uniformBallMeasure (c i) zero_le_one
        have hint_lin : Integrable (fun z : E2 ↦ (2 : ℝ) * inner ℝ z (c i)) (μ i) := by
          simpa using integrable_mul_inner_add_of_hasFiniteMoment (hμ_mom i) 2 0 (c i)
        have hlin : ∫ z, inner ℝ z (c i) ∂μ i = inner ℝ (c i) (c i) := by
          have hid : Integrable id (μ i) :=
            (TauCeti.Probability.memLp_id_uniformBallMeasure (c i) 1 1).integrable le_rfl
          have hcc := ((InnerProductSpace.toDual ℝ E2 (c i)).integral_comp_comm hid).symm
          simp only [id_eq, InnerProductSpace.toDual_apply_apply] at hcc
          simpa only [μ, hmean, real_inner_comm] using hcc.symm
        rw [show (fun z ↦ ψ i z) = fun z ↦ 2 * inner ℝ z (c i) + (-‖c i‖ ^ 2) from rfl,
          integral_add hint_lin (integrable_const _), integral_const_mul, hlin,
          real_inner_self_eq_norm_sq, integral_const, probReal_univ, smul_eq_mul]
        ring
      have hdual_sum : ∑ i : Fin 3, TauCeti.kantorovichDualValue ν (μ i) (φ i) (ψ i) =
          ∑ i : Fin 3, ‖c i‖ ^ 2 := by
        simp only [TauCeti.kantorovichDualValue_def, Finset.sum_add_distrib]
        have hφ_zero : ∑ i : Fin 3, ∫ y, φ i y ∂ν = 0 := by
          rw [← integral_finsetSum Finset.univ fun i _ ↦ hφ_int hν' i]
          simp [hφ_sum]
        rw [hφ_zero, zero_add]
        exact Finset.sum_congr rfl fun i _ ↦ hψ_val i
      calc ∑ i : Fin 3, TauCeti.wassersteinEDist 2 νbar (μ i) ^ (2 : ℝ≥0∞).toReal
          = ∑ i : Fin 3, ENNReal.ofReal (‖c i‖ ^ 2) :=
            Finset.sum_congr rfl fun i _ ↦ hW_val i
        _ = ENNReal.ofReal (∑ i : Fin 3, ‖c i‖ ^ 2) :=
            (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _).symm
        _ = ENNReal.ofReal (∑ i : Fin 3, TauCeti.kantorovichDualValue ν (μ i) (φ i) (ψ i)) := by
            rw [hdual_sum]
        _ ≤ ∑ i : Fin 3, ENNReal.ofReal (TauCeti.kantorovichDualValue ν (μ i) (φ i) (ψ i)) :=
            Finset.le_sum_of_subadditive ENNReal.ofReal ENNReal.ofReal_zero.le
              (fun _ _ ↦ ENNReal.ofReal_add_le) _ _
        _ ≤ ∑ i : Fin 3, TauCeti.wassersteinEDist 2 ν (μ i) ^ (2 : ℝ≥0∞).toReal := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero
              (by simp)]
            exact (hfeas i).ofReal_kantorovichDualValue_le_transportCost (hφ_int hν' i) (hψ_int i)
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      have htop : (∑ i : Fin 3, TauCeti.wassersteinEDist 2 ν (μ i) ^ (2 : ℝ≥0∞).toReal) = ∞ := by
        refine eq_top_iff.2 ?_
        have h0 : TauCeti.wassersteinEDist 2 ν (μ j) ^ (2 : ℝ≥0∞).toReal = ∞ := by
          rw [hj, ENNReal.toReal_ofNat, ENNReal.top_rpow_of_pos two_pos]
        exact h0 ▸ Finset.single_le_sum
          (f := fun i : Fin 3 ↦ TauCeti.wassersteinEDist 2 ν (μ i) ^ (2 : ℝ≥0∞).toReal)
          (fun _ _ ↦ bot_le) (Finset.mem_univ j)
      rw [htop]
      exact le_top
  let ρbar : Fin 3 → ℝ → FiniteMeasure E2 := fun i t ↦ displacementMeasureCurve νbar (hT_meas i) t
  let vbar : Fin 3 → ℝ → E2 → E2 := fun i _ _ ↦ c i
  have hρ_eq (i : Fin 3) (t : ℝ) : (ρbar i t : Measure E2) = νbar.map (· + t • c i) := by
    rw [coe_displacementMeasureCurve]
    congr 1
    funext y
    simp only [displacementInterp_apply, T, smul_add]
    module
  have hce (i : Fin 3) :
      TauCeti.IsContinuityEquation (fun t ↦ (ρbar i t : Measure E2)) (vbar i) 0 1 := by
    rw [show (fun t ↦ (ρbar i t : Measure E2)) = fun t ↦ νbar.map (· + t • c i) from
      funext (hρ_eq i)]
    exact TauCeti.isContinuityEquation_map_add_smul νbar (c i) 0 1
  have hinit (i : Fin 3) : (ρbar i 0 : Measure E2) = νbar := by rw [hρ_eq i 0]; simp
  have hend (i : Fin 3) : (ρbar i 1 : Measure E2) = μ i := by
    rw [coe_displacementMeasureCurve,
      show displacementInterp (T i) 1 = T i from funext fun y ↦ displacementInterp_one (T i) y,
      (hT_law i).map_eq]
  have hact : (∑ i : Fin 3, ∫⁻ t in Ioo 0 1, ∫⁻ x,
      ‖vbar i t x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(ρbar i t : Measure E2)) = dynamicalMMOTCost 2 μ := by
    have hterm (i : Fin 3) :
        (∫⁻ t in Ioo 0 1, ∫⁻ x, ‖vbar i t x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(ρbar i t : Measure E2)) =
          TauCeti.wassersteinEDist 2 νbar (μ i) ^ (2 : ℝ≥0∞).toReal := by
      have hprob_t (t : ℝ) : IsProbabilityMeasure (ρbar i t : Measure E2) := by
        rw [hρ_eq i t]
        exact ⟨by
          rw [Measure.map_apply (by fun_prop : Measurable fun x : E2 ↦ x + t • c i)
            MeasurableSet.univ, preimage_univ]
          exact measure_univ⟩
      have hslice (t : ℝ) :
          (∫⁻ x, ‖vbar i t x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(ρbar i t : Measure E2)) =
            ENNReal.ofReal (‖c i‖ ^ 2) := by
        simp only [vbar, lintegral_const, measure_univ, mul_one, ENNReal.toReal_ofNat,
          ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two]
        norm_cast
      simp_rw [hslice]
      rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one, hW_val i]
    simp_rw [hterm]
    rw [← wassersteinBarycenterCost_eq_dynamicalMMOTCost (by norm_num) (by simp) μ,
      wassersteinBarycenterCost_def]
    exact le_antisymm (le_iInf₂ fun ν hν ↦ isMinOn_iff.1 hνbar ν hν) (iInf₂_le νbar hν_prob)
  refine ⟨μ, νbar, T, ρbar, vbar, hν_prob, hν_ac, hν_mom, hμ_prob, hμ_ac, hμ_mom, hμ_pair, hνbar,
    hT_meas, hT_opt, hfin, ⟨0, fun y ↦ ?_⟩, hce,
    fun i ↦ continuousOn_displacementMeasureCurve νbar (hT_meas i), hinit, hend, fun i ↦ ?_, hact⟩
  · simpa [T, c] using he_ne
  · exact ae_of_all _ fun y ↦ by simp [vbar, T]

end IntendedDomainNonVacuity

end Papers.arxiv_2512_12555
