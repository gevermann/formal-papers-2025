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

public import Papers.arxiv_2512_12555.Defs
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import TauCeti.MeasureTheory.OptimalTransport.Monge
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.BenamouBrenier
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Endpoint
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.MapInterpolation
import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Barycenter

/-!
# Equivalence of Static and Dynamical Multi-Marginal Optimal Transport

This module proves the central equivalence theorem of Section 2 of `arXiv:2512.12555`
(`C(μ₁, ..., μ_N) = DC(μ₁, ..., μ_N)`), and constructs the displacement-interpolation minimizers of
`DC(μ₁, ..., μ_N)` (existence and quadratic uniqueness of Wasserstein barycenters live in
`Papers.arxiv_2512_12555.BarycenterExistence`):

* `benamouBrenierCost_eq_wassersteinEDist_rpow`: identification of the two-marginal
  Benamou–Brenier functional `BB(μ₀, μ₁)` with `W_p(μ₀, μ₁)^p`.
* `wassersteinBarycenterCost_eq_mmotInfConvCost`: equivalence of the unweighted `p`-Wasserstein
  barycenter problem `WB(μ₁, ..., μ_N)` and the static multi-marginal optimal transport problem
  `C(μ₁, ..., μ_N)` with infimal convolution cost.
* `wassersteinBarycenterCostFiniteMoment_eq_wassersteinBarycenterCost`: equivalence of the
  infimum over `P_p(E)` and over `P(E)` when all marginals have finite `p`-th moment.
* `mmotInfConvCost_eq_dynamicalMMOTCost`: **Theorem 2.1**, proving
  `C(μ₁, ..., μ_N) = DC(μ₁, ..., μ_N)` for all `1 ≤ p < ∞` and probability measures
  `μ₁, ..., μ_N`.
* `displacementMeasureCurve` and `exists_minimizer_dynamicalMMOTCost`: McCann displacement
  interpolants `(T^i_t)_# ν̄` of a `p`-barycenter `ν̄` with optimal transport maps `T^i` solve
  the coupled continuity equations with `v̄^i_0(y) = T^i(y) - y` and attain `DC(μ₁, ..., μ_N)`.

## Source correspondence

* Equation (1): `benamouBrenierCost_eq_wassersteinEDist_rpow`
* Equation (5): `wassersteinBarycenterCost_eq_mmotInfConvCost`,
  `wassersteinBarycenterCostFiniteMoment_eq_wassersteinBarycenterCost`
* Theorem 2.1: `mmotInfConvCost_eq_dynamicalMMOTCost`
* Section 2 (displacement interpolants): `displacementMeasureCurve`,
  `exists_minimizer_dynamicalMMOTCost`
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2512_12555

section StaticEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [ProperSpace E]

omit [NormedSpace ℝ E] in
/-- **Equivalence of the `p`-Wasserstein barycenter problem and static multi-marginal optimal
transport with infimal convolution cost** (Section 1, Equation `(5)`):
`WB(μ₁, ..., μ_N) = C(μ₁, ..., μ_N)` for `1 ≤ p < ∞`. -/
theorem wassersteinBarycenterCost_eq_mmotInfConvCost {N : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (_hp_top : p ≠ ∞) (μ : Fin N → Measure E)
    [∀ i, IsProbabilityMeasure (μ i)] :
    wassersteinBarycenterCost p μ = mmotInfConvCost p.toReal μ := by
  cases N with
  | zero =>
    rw [wassersteinBarycenterCost_def, mmotInfConvCost_def]
    have hdirac : IsProbabilityMeasure (Measure.dirac (0 : E)) := inferInstance
    have hpi : TauCeti.Measure.IsMultiCoupling (Measure.pi μ) μ :=
      TauCeti.Measure.isMultiCoupling_pi μ
    refine le_antisymm ?_ ?_
    · refine (iInf₂_le (Measure.dirac (0 : E)) hdirac).trans ?_
      simp
    · refine (iInf₂_le (Measure.pi μ) hpi).trans ?_
      simp [infConvCost_def]
  | succ n =>
    let w : Fin (n + 1) → ℝ≥0 := fun _ ↦ (1 : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)
    have hn_ne : ((n + 1 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    have hw : ∑ i : Fin (n + 1), w i = 1 := by
      simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_one_div_cancel hn_ne
    have htau := TauCeti.iInf_sum_mul_wassersteinEDist_rpow_eq hp hw μ
    let c : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0)
    have hc_ne0 : c ≠ 0 := ENNReal.coe_ne_zero.2 hn_ne
    have hc_netop : c ≠ ∞ := ENNReal.coe_ne_top
    have hmul_w (i : Fin (n + 1)) : c * (w i : ℝ≥0∞) = 1 := by
      rw [← ENNReal.coe_mul]
      simp only [w, mul_one_div_cancel hn_ne, ENNReal.coe_one]
    have hnu_eq (ν : Measure E) :
        c * ∑ i : Fin (n + 1), (w i : ℝ≥0∞) * TauCeti.wassersteinEDist p ν (μ i) ^ p.toReal =
          ∑ i : Fin (n + 1), TauCeti.wassersteinEDist p ν (μ i) ^ p.toReal := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, hmul_w i, one_mul]
    have hgamma_eq (γ : Measure (Fin (n + 1) → E)) :
        c * ∫⁻ x, ⨅ z, ∑ i : Fin (n + 1), (w i : ℝ≥0∞) * edist z (x i) ^ p.toReal ∂γ =
          ∫⁻ x, infConvCost p.toReal x ∂γ := by
      rw [← lintegral_const_mul' _ _ hc_netop]
      refine lintegral_congr fun x ↦ ?_
      rw [infConvCost_def, ENNReal.mul_iInf fun h ↦ absurd h hc_netop]
      refine iInf_congr fun z ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, hmul_w i, one_mul, eDist_eq_eNorm_sub, eNorm_sub_rev]
    rw [wassersteinBarycenterCost_def, mmotInfConvCost_def]
    refine le_antisymm ?_ ?_
    · refine le_iInf₂ fun γ hγ ↦ ?_
      have h1 : (⨅ ν, ⨅ (_ : IsProbabilityMeasure ν),
          ∑ i : Fin (n + 1), (w i : ℝ≥0∞) * TauCeti.wassersteinEDist p ν (μ i) ^ p.toReal) ≤
          ∫⁻ x, ⨅ z, ∑ i : Fin (n + 1), (w i : ℝ≥0∞) * edist z (x i) ^ p.toReal ∂γ :=
        htau.trans_le (iInf₂_le γ hγ)
      have h2 : c⁻¹ * (⨅ ν, ⨅ (_ : IsProbabilityMeasure ν),
          ∑ i : Fin (n + 1), TauCeti.wassersteinEDist p ν (μ i) ^ p.toReal) ≤
          ⨅ ν, ⨅ (_ : IsProbabilityMeasure ν),
            ∑ i : Fin (n + 1), (w i : ℝ≥0∞) * TauCeti.wassersteinEDist p ν (μ i) ^ p.toReal := by
        refine le_iInf₂ fun ν hν ↦ ?_
        have hstep : c * (c⁻¹ * ⨅ ν', ⨅ (_ : IsProbabilityMeasure ν'),
            ∑ i : Fin (n + 1), TauCeti.wassersteinEDist p ν' (μ i) ^ p.toReal) ≤
            c * ∑ i : Fin (n + 1),
              (w i : ℝ≥0∞) * TauCeti.wassersteinEDist p ν (μ i) ^ p.toReal := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hc_ne0 hc_netop, one_mul, hnu_eq ν]
          exact iInf₂_le ν hν
        calc c⁻¹ * (⨅ ν', ⨅ (_ : IsProbabilityMeasure ν'),
                ∑ i : Fin (n + 1), TauCeti.wassersteinEDist p ν' (μ i) ^ p.toReal)
            = c⁻¹ * (c * (c⁻¹ * ⨅ ν', ⨅ (_ : IsProbabilityMeasure ν'),
                ∑ i : Fin (n + 1), TauCeti.wassersteinEDist p ν' (μ i) ^ p.toReal)) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hc_ne0 hc_netop, one_mul]
          _ ≤ c⁻¹ * (c * ∑ i : Fin (n + 1),
                (w i : ℝ≥0∞) * TauCeti.wassersteinEDist p ν (μ i) ^ p.toReal) :=
              mul_le_mul_right hstep c⁻¹
          _ = ∑ i : Fin (n + 1), (w i : ℝ≥0∞) * TauCeti.wassersteinEDist p ν (μ i) ^ p.toReal := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hc_ne0 hc_netop, one_mul]
      calc ⨅ ν, ⨅ (_ : IsProbabilityMeasure ν),
              ∑ i : Fin (n + 1), TauCeti.wassersteinEDist p ν (μ i) ^ p.toReal
          = c * (c⁻¹ * ⨅ ν, ⨅ (_ : IsProbabilityMeasure ν),
              ∑ i : Fin (n + 1), TauCeti.wassersteinEDist p ν (μ i) ^ p.toReal) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hc_ne0 hc_netop, one_mul]
        _ ≤ c * ∫⁻ x, ⨅ z, ∑ i : Fin (n + 1), (w i : ℝ≥0∞) * edist z (x i) ^ p.toReal ∂γ :=
            mul_le_mul_right (h2.trans h1) c
        _ = ∫⁻ x, infConvCost p.toReal x ∂γ := hgamma_eq γ
    · refine le_iInf₂ fun ν hν ↦ ?_
      have h1 : (⨅ γ, ⨅ (_ : TauCeti.Measure.IsMultiCoupling γ μ),
          ∫⁻ x, ⨅ z, ∑ i : Fin (n + 1), (w i : ℝ≥0∞) * edist z (x i) ^ p.toReal ∂γ) ≤
          ∑ i : Fin (n + 1), (w i : ℝ≥0∞) * TauCeti.wassersteinEDist p ν (μ i) ^ p.toReal :=
        htau.symm.trans_le (iInf₂_le ν hν)
      have h2 : c⁻¹ * (⨅ γ, ⨅ (_ : TauCeti.Measure.IsMultiCoupling γ μ),
          ∫⁻ x, infConvCost p.toReal x ∂γ) ≤
          ⨅ γ, ⨅ (_ : TauCeti.Measure.IsMultiCoupling γ μ),
            ∫⁻ x, ⨅ z, ∑ i : Fin (n + 1), (w i : ℝ≥0∞) * edist z (x i) ^ p.toReal ∂γ := by
        refine le_iInf₂ fun γ hγ ↦ ?_
        have hstep : c * (c⁻¹ * ⨅ γ', ⨅ (_ : TauCeti.Measure.IsMultiCoupling γ' μ),
            ∫⁻ x, infConvCost p.toReal x ∂γ') ≤
            c * ∫⁻ x, ⨅ z, ∑ i : Fin (n + 1), (w i : ℝ≥0∞) * edist z (x i) ^ p.toReal ∂γ := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hc_ne0 hc_netop, one_mul, hgamma_eq γ]
          exact iInf₂_le γ hγ
        calc c⁻¹ * (⨅ γ', ⨅ (_ : TauCeti.Measure.IsMultiCoupling γ' μ),
                ∫⁻ x, infConvCost p.toReal x ∂γ')
            = c⁻¹ * (c * (c⁻¹ * ⨅ γ', ⨅ (_ : TauCeti.Measure.IsMultiCoupling γ' μ),
                ∫⁻ x, infConvCost p.toReal x ∂γ')) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hc_ne0 hc_netop, one_mul]
          _ ≤ c⁻¹ * (c * ∫⁻ x, ⨅ z, ∑ i : Fin (n + 1),
                (w i : ℝ≥0∞) * edist z (x i) ^ p.toReal ∂γ) :=
              mul_le_mul_right hstep c⁻¹
          _ = ∫⁻ x, ⨅ z, ∑ i : Fin (n + 1), (w i : ℝ≥0∞) * edist z (x i) ^ p.toReal ∂γ := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hc_ne0 hc_netop, one_mul]
      calc ⨅ γ, ⨅ (_ : TauCeti.Measure.IsMultiCoupling γ μ),
              ∫⁻ x, infConvCost p.toReal x ∂γ
          = c * (c⁻¹ * ⨅ γ, ⨅ (_ : TauCeti.Measure.IsMultiCoupling γ μ),
              ∫⁻ x, infConvCost p.toReal x ∂γ) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hc_ne0 hc_netop, one_mul]
        _ ≤ c * ∑ i : Fin (n + 1), (w i : ℝ≥0∞) * TauCeti.wassersteinEDist p ν (μ i) ^ p.toReal :=
            mul_le_mul_right (h2.trans h1) c
        _ = ∑ i : Fin (n + 1), TauCeti.wassersteinEDist p ν (μ i) ^ p.toReal := hnu_eq ν

omit [NormedSpace ℝ E] in
/-- When all marginals `μ_i` have finite `p`-th moment, restricting the barycenter infimum
to probability measures with finite `p`-th moment does not change `WB(μ₁, ..., μ_N)`
(Equation `(5)`). -/
theorem wassersteinBarycenterCostFiniteMoment_eq_wassersteinBarycenterCost {N : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (μ : Fin N → Measure E)
    [∀ i, IsProbabilityMeasure (μ i)] (hmom : ∀ i, TauCeti.HasFiniteMoment p (μ i)) :
    wassersteinBarycenterCostFiniteMoment p μ = wassersteinBarycenterCost p μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rw [wassersteinBarycenterCostFiniteMoment_def, wassersteinBarycenterCost_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun ν hν ↦ ?_
    cases N with
    | zero =>
      have hdirac_mom : TauCeti.HasFiniteMoment p (Measure.dirac (0 : E)) :=
        TauCeti.hasFiniteMoment_def.2 ⟨0,
          (TauCeti.memLp_edist_iff_wassersteinEDist_dirac_ne_top measurable_edist (0 : E)
            (Measure.dirac (0 : E))).2 (by simp)⟩
      refine ((iInf₂_le (Measure.dirac (0 : E)) (inferInstance : IsProbabilityMeasure _)).trans
        (iInf_le _ hdirac_mom)).trans ?_
      simp
    | succ n =>
      by_cases hfin0 : TauCeti.wassersteinEDist p ν (μ 0) = ∞
      · have htop : (∑ i : Fin (n + 1), TauCeti.wassersteinEDist p ν (μ i) ^ p.toReal) = ∞ := by
          refine eq_top_iff.2 ?_
          have h0 : TauCeti.wassersteinEDist p ν (μ 0) ^ p.toReal = ∞ := by
            rw [hfin0, ENNReal.top_rpow_of_pos (ENNReal.toReal_pos hp0 hp_top)]
          exact h0 ▸ Finset.single_le_sum
            (f := fun i : Fin (n + 1) ↦ TauCeti.wassersteinEDist p ν (μ i) ^ p.toReal)
            (fun _ _ ↦ bot_le) (Finset.mem_univ (0 : Fin (n + 1)))
        rw [htop]
        exact le_top
      · obtain ⟨x₀, hx₀⟩ := TauCeti.hasFiniteMoment_def.1 (hmom 0)
        have hx₀_ne : TauCeti.wassersteinEDist p (Measure.dirac x₀) (μ 0) ≠ ∞ :=
          (TauCeti.memLp_edist_iff_wassersteinEDist_dirac_ne_top measurable_edist x₀ (μ 0)).1 hx₀
        have htri : TauCeti.wassersteinEDist p (Measure.dirac x₀) ν ≤
            TauCeti.wassersteinEDist p (Measure.dirac x₀) (μ 0) +
              TauCeti.wassersteinEDist p (μ 0) ν :=
          TauCeti.wassersteinEDist_triangle measurable_edist hp (Measure.dirac x₀) (μ 0) ν
        have hsymm : TauCeti.wassersteinEDist p (μ 0) ν ≠ ∞ :=
          (TauCeti.wassersteinEDist_comm measurable_edist p (μ 0) ν).trans_ne hfin0
        have hν_ne : TauCeti.wassersteinEDist p (Measure.dirac x₀) ν ≠ ∞ :=
          ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx₀_ne, hsymm⟩) htri
        have hν_mom : TauCeti.HasFiniteMoment p ν :=
          TauCeti.hasFiniteMoment_def.2 ⟨x₀,
            (TauCeti.memLp_edist_iff_wassersteinEDist_dirac_ne_top measurable_edist x₀ ν).2
              hν_ne⟩
        exact (iInf₂_le ν hν).trans (iInf_le _ hν_mom)
  · refine le_iInf₂ fun ν hν ↦ le_iInf fun _ ↦ iInf₂_le ν hν

end StaticEquivalence

section DynamicEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Identification of the two-marginal Benamou–Brenier action infimum `BB(μ₀, μ₁)` with
`W_p(μ₀, μ₁)^p` (Equation `(1)`). -/
theorem benamouBrenierCost_eq_wassersteinEDist_rpow {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] :
    benamouBrenierCost p μ₀ μ₁ = TauCeti.wassersteinEDist p μ₀ μ₁ ^ p.toReal := by
  rw [benamouBrenierCost_def,
    TauCeti.wassersteinEDist_rpow_eq_sInf_lintegral_isContinuityEquation hp hp_top]
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro A ⟨ρ, v, hce, hcont, h0, h1, rfl⟩
    exact (iInf₂_le ρ v).trans ((iInf_le _ hce).trans ((iInf_le _ hcont).trans
      ((iInf_le _ h0).trans (iInf_le _ h1))))
  · refine le_iInf₂ fun ρ v ↦ le_iInf fun hce ↦ le_iInf fun hcont ↦
      le_iInf fun h0 ↦ le_iInf fun h1 ↦ ?_
    exact sInf_le ⟨ρ, v, hce, hcont, h0, h1, rfl⟩

/-- Equivalence of the unweighted `p`-Wasserstein barycenter problem `WB(μ₁, ..., μ_N)` and the
dynamical multi-marginal problem `DC(μ₁, ..., μ_N)` (Proof of Theorem 2.1). -/
theorem wassersteinBarycenterCost_eq_dynamicalMMOTCost {N : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (μ : Fin N → Measure E)
    [∀ i, IsProbabilityMeasure (μ i)] :
    wassersteinBarycenterCost p μ = dynamicalMMOTCost p μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rw [wassersteinBarycenterCost_def, dynamicalMMOTCost_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun ρ v ↦ le_iInf fun hce ↦ le_iInf fun hcont ↦
      le_iInf fun hinit ↦ le_iInf fun hend ↦ ?_
    cases N with
    | zero =>
      refine (iInf₂_le (Measure.dirac (0 : E)) (inferInstance : IsProbabilityMeasure _)).trans ?_
      simp
    | succ n =>
      let ν : Measure E := (ρ 0 0 : Measure E)
      have h01 : (0 : ℝ) ≤ 1 := zero_le_one
      have hν_univ : ν univ = 1 := by
        calc ν univ = (ρ 0 1 : Measure E) univ :=
              ((hce 0).measure_univ_eq (hcont 0) (left_mem_Icc.2 h01) (right_mem_Icc.2 h01)).symm
          _ = (μ 0) univ := by rw [hend 0]
          _ = 1 := measure_univ
      have hν_prob : IsProbabilityMeasure ν := ⟨hν_univ⟩
      refine (iInf₂_le ν hν_prob).trans ?_
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi0 : (ρ i 0 : Measure E) = ν := hinit i 0
      have hi_prob : IsProbabilityMeasure (ρ i 0 : Measure E) := hi0 ▸ hν_prob
      have hbound := (hce i).wassersteinEDist_rpow_le (hcont i) h01 hp hp_top
      rw [hi0, hend i] at hbound
      simpa using hbound
  · refine le_iInf₂ fun ν hν ↦ ?_
    by_cases hall : ∀ i : Fin N, TauCeti.wassersteinEDist p ν (μ i) ≠ ∞
    · choose ρ v hce hcont h0 h1 hact using fun i : Fin N ↦
        (TauCeti.isLeast_lintegral_isContinuityEquation (μ₀ := ν) (μ₁ := μ i) hp hp_top
          (hall i)).1
      refine (iInf₂_le ρ v).trans ?_
      refine (iInf_le _ hce).trans ((iInf_le _ hcont).trans
        ((iInf_le _ (fun i j ↦ (h0 i).trans (h0 j).symm)).trans ((iInf_le _ h1).trans ?_)))
      simp only [hact, le_rfl]
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have htop : (∑ i : Fin N, TauCeti.wassersteinEDist p ν (μ i) ^ p.toReal) = ∞ := by
        refine eq_top_iff.2 ?_
        have h0 : TauCeti.wassersteinEDist p ν (μ i₀) ^ p.toReal = ∞ := by
          rw [hi₀, ENNReal.top_rpow_of_pos (ENNReal.toReal_pos hp0 hp_top)]
        exact h0 ▸ Finset.single_le_sum
          (f := fun i : Fin N ↦ TauCeti.wassersteinEDist p ν (μ i) ^ p.toReal)
          (fun _ _ ↦ bot_le) (Finset.mem_univ i₀)
      rw [htop]
      exact le_top

/-- **Theorem 2.1** of Krannich (`arXiv:2512.12555`):
For `1 ≤ p < ∞` and probability measures `μ₁, ..., μ_N` on a finite-dimensional real normed
space `E`, the static multi-marginal optimal transport problem `C(μ₁, ..., μ_N)` with infimal
convolution cost equals the dynamical multi-marginal problem `DC(μ₁, ..., μ_N)`. -/
theorem mmotInfConvCost_eq_dynamicalMMOTCost {N : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (μ : Fin N → Measure E)
    [∀ i, IsProbabilityMeasure (μ i)] :
    mmotInfConvCost p.toReal μ = dynamicalMMOTCost p μ :=
  (wassersteinBarycenterCost_eq_mmotInfConvCost hp hp_top μ).symm.trans
    (wassersteinBarycenterCost_eq_dynamicalMMOTCost hp hp_top μ)

end DynamicEquivalence

section DisplacementMinimizers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

private lemma measurable_displacementInterp {T : E → E} (hT : Measurable T) (t : ℝ) :
    Measurable (displacementInterp T t) := by
  have heq : displacementInterp T t = fun y : E ↦ (1 - t) • y + t • T y := by
    ext y
    exact displacementInterp_apply T t y
  rw [heq]
  fun_prop

/-- McCann's displacement interpolation curve `t ↦ (T_t)_# ν̄` of finite measures associated to
a probability measure `ν̄` and a measurable map `T : E → E` (Section 2). -/
noncomputable def displacementMeasureCurve (ν : Measure E) [IsProbabilityMeasure ν]
    {T : E → E} (hT : Measurable T) (t : ℝ) : FiniteMeasure E :=
  have := measurable_displacementInterp hT t
  let P : ProbabilityMeasure E := ⟨ν, inferInstance⟩
  (P.map (displacementInterp T t)).toFiniteMeasure

lemma coe_displacementMeasureCurve (ν : Measure E) [IsProbabilityMeasure ν]
    {T : E → E} (hT : Measurable T) (t : ℝ) :
    (displacementMeasureCurve ν hT t : Measure E) = ν.map (displacementInterp T t) := by
  let P : ProbabilityMeasure E := ⟨ν, inferInstance⟩
  rw [displacementMeasureCurve, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    ProbabilityMeasure.toMeasure_map P, ProbabilityMeasure.coe_mk]

lemma continuousOn_displacementMeasureCurve (ν : Measure E) [IsProbabilityMeasure ν]
    {T : E → E} (hT : Measurable T) :
    ContinuousOn (displacementMeasureCurve ν hT) (Icc 0 1) := by
  let P : ProbabilityMeasure E := ⟨ν, inferInstance⟩
  have hcont_t : ∀ y : E, Continuous (fun t : ℝ ↦ displacementInterp T t y) := fun y ↦ by
    have heq : (fun t : ℝ ↦ displacementInterp T t y) = fun t : ℝ ↦ (1 - t) • y + t • T y := by
      ext t
      exact displacementInterp_apply T t y
    rw [heq]
    fun_prop
  have hprob : Continuous (fun t : ℝ ↦ P.map (displacementInterp T t)) :=
    P.continuous_map_of_ae_continuous (fun t ↦ (measurable_displacementInterp hT t).aemeasurable)
      (ae_of_all _ hcont_t)
  exact (ProbabilityMeasure.toFiniteMeasure_continuous.comp hprob).continuousOn

/-- **Construction of minimizers for `DC(μ₁, ..., μ_N)` via displacement interpolation**
(Section 2, lines 125–135): given a `p`-Wasserstein barycenter `ν̄` of `μ₁, ..., μ_N` and
optimal transport maps `T^i` transporting `ν̄` to `μ_i` at finite Wasserstein distance
(`1 < p < ∞`), McCann's displacement interpolants `ρ̄^i_t = (T^i_t)_# ν̄` together with velocity
fields `v̄^i` satisfying `v̄^i_t(T^i_t(y)) = T^i(y) - y` (and `v̄^i_0(y) = T^i(y) - y` at `t = 0`)
solve the coupled continuity equations and minimize `DC(μ₁, ..., μ_N)`. -/
theorem exists_minimizer_dynamicalMMOTCost [StrictConvexSpace ℝ E] {N : ℕ} {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ∞) (μ : Fin N → Measure E)
    [∀ i, IsProbabilityMeasure (μ i)]
    (νbar : Measure E) [IsProbabilityMeasure νbar]
    (hνbar : IsMinOn (fun ν ↦ ∑ i : Fin N, TauCeti.wassersteinEDist p ν (μ i) ^ p.toReal)
      {ν | IsProbabilityMeasure ν} νbar)
    (T : Fin N → E → E) (hT_meas : ∀ i, Measurable (T i))
    (hT_opt : ∀ i, TauCeti.IsKantorovichOptimalTransportMap
      (fun z : E × E ↦ edist z.1 z.2 ^ p.toReal) νbar (μ i) (T i))
    (hfin : ∀ i, TauCeti.wassersteinEDist p νbar (μ i) ≠ ∞) :
    ∃ vbar : Fin N → ℝ → E → E,
      (∀ i, TauCeti.IsContinuityEquation
        (fun t ↦ (displacementMeasureCurve νbar (hT_meas i) t : Measure E)) (vbar i) 0 1) ∧
      (∀ i, ContinuousOn (displacementMeasureCurve νbar (hT_meas i)) (Icc 0 1)) ∧
      (∀ i j, (displacementMeasureCurve νbar (hT_meas i) 0 : Measure E) =
        (displacementMeasureCurve νbar (hT_meas j) 0 : Measure E)) ∧
      (∀ i, (displacementMeasureCurve νbar (hT_meas i) 1 : Measure E) = μ i) ∧
      (∀ i, ∀ᵐ t, t ∈ Ioo (0 : ℝ) 1 → ∀ᵐ y ∂νbar,
        vbar i t (displacementInterp (T i) t y) = T i y - y) ∧
      (∀ i, ∀ᵐ y ∂νbar, vbar i 0 y = T i y - y) ∧
      (∑ i : Fin N, ∫⁻ t in Ioo 0 1, ∫⁻ x, ‖vbar i t x‖ₑ ^ p.toReal
        ∂(displacementMeasureCurve νbar (hT_meas i) t : Measure E)) = dynamicalMMOTCost p μ := by
  have hc_meas : Measurable (fun z : E × E ↦ edist z.1 z.2 ^ p.toReal) := by fun_prop
  have hopt_plan (i : Fin N) : TauCeti.IsOptimalCoupling
      (fun z : E × E ↦ edist z.1 z.2 ^ p.toReal) (TauCeti.graphPlan (T i) νbar) νbar (μ i) :=
    (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan
      (hT_opt i).toHasLaw hc_meas.aemeasurable).1 (hT_opt i)
  choose v₀ hce₀ hae₀ hact₀ using fun i : Fin N ↦
    TauCeti.exists_isContinuityEquation_map_smul_add_smul_of_isOptimalCoupling
      νbar (hT_meas i) hp hp_top (hopt_plan i) (hfin i)
  classical
  let vbar : Fin N → ℝ → E → E := fun i t x ↦ if t = 0 then T i x - x else v₀ i t x
  have hvbar_meas (i : Fin N) : Measurable (Function.uncurry (vbar i)) := by
    have hs : MeasurableSet {q : ℝ × E | q.1 = (0 : ℝ)} :=
      measurableSet_eq.preimage measurable_fst
    have h0 : Measurable (fun q : ℝ × E ↦ T i q.2 - q.2) :=
      ((hT_meas i).comp measurable_snd).sub measurable_snd
    exact Measurable.ite hs h0 (hce₀ i).measurable_velocity
  have hmap_t (i : Fin N) (t : ℝ) :
      (displacementMeasureCurve νbar (hT_meas i) t : Measure E) =
        νbar.map fun y ↦ (1 - t) • y + t • T i y := by
    rw [coe_displacementMeasureCurve νbar (hT_meas i)]
    exact congrArg νbar.map (funext fun y ↦ displacementInterp_apply (T i) t y)
  refine ⟨vbar, ?_, fun i ↦ continuousOn_displacementMeasureCurve νbar (hT_meas i), ?_, ?_,
    ?_, ?_, ?_⟩
  · intro i
    have hfun : (fun t : ℝ ↦ (displacementMeasureCurve νbar (hT_meas i) t : Measure E)) =
        (fun t : ℝ ↦ νbar.map fun y ↦ (1 - t) • y + t • T i y) := funext (hmap_t i)
    rw [hfun]
    refine (hce₀ i).congr (hvbar_meas i) (ae_of_all _ fun t ht ↦ ae_of_all _ fun x ↦ ?_)
    simp [vbar, ht.1.ne']
  · intro i j
    rw [coe_displacementMeasureCurve νbar (hT_meas i),
      coe_displacementMeasureCurve νbar (hT_meas j)]
    have h0 (k : Fin N) : displacementInterp (T k) 0 = id :=
      funext fun y ↦ displacementInterp_zero (T k) y
    simp only [h0]
  · intro i
    rw [coe_displacementMeasureCurve νbar (hT_meas i)]
    have h1 : displacementInterp (T i) 1 = T i :=
      funext fun y ↦ displacementInterp_one (T i) y
    rw [h1]
    exact (hT_opt i).map_eq
  · intro i
    filter_upwards [hae₀ i] with t ht ht_mem
    filter_upwards [ht ht_mem] with y hy
    have hv : vbar i t (displacementInterp (T i) t y) =
        v₀ i t (displacementInterp (T i) t y) := by
      simp [vbar, ht_mem.1.ne']
    rw [hv]
    rwa [displacementInterp_apply]
  · intro i
    exact ae_of_all _ fun y ↦ by simp [vbar]
  · have hsum_act : (∑ i : Fin N, ∫⁻ t in Ioo 0 1, ∫⁻ x, ‖vbar i t x‖ₑ ^ p.toReal
        ∂(displacementMeasureCurve νbar (hT_meas i) t : Measure E)) =
        ∑ i : Fin N, TauCeti.wassersteinEDist p νbar (μ i) ^ p.toReal := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hact_eq : (∫⁻ t in Ioo 0 1, ∫⁻ x, ‖vbar i t x‖ₑ ^ p.toReal
            ∂(displacementMeasureCurve νbar (hT_meas i) t : Measure E)) =
          ∫⁻ t in Ioo 0 1, ∫⁻ x, ‖v₀ i t x‖ₑ ^ p.toReal
            ∂(νbar.map fun y ↦ (1 - t) • y + t • T i y) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        rw [hmap_t i t]
        refine lintegral_congr fun x ↦ ?_
        simp [vbar, ht.1.ne']
      exact hact_eq.trans (hact₀ i)
    rw [hsum_act, ← wassersteinBarycenterCost_eq_dynamicalMMOTCost hp.le hp_top μ,
      wassersteinBarycenterCost_def]
    refine le_antisymm ?_ (iInf₂_le νbar (inferInstance : IsProbabilityMeasure νbar))
    exact le_iInf₂ fun ν hν ↦ isMinOn_iff.1 hνbar ν hν

end DisplacementMinimizers

end Papers.arxiv_2512_12555
