/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liviu Aolaritei, Boubacar Bangoura, Saverio
   Bolognani, Nicolas Lanzetti, Florian Dörfler, "Hedging against Black Swans in Day-Ahead
   Energy Markets", arXiv:2510.14328 (v1), https://arxiv.org/abs/2510.14328, DOI:
   https://doi.org/10.1016/j.epsr.2026.113788. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14328.Defs

/-!
# Optimal Transport Ambiguity Sets, Pareto Tails, and Robust Optimization Limits

Optimal transport discrepancy, ambiguity balls, power-law Pareto tail decay, up-regulation price
spike bounds, and the diameter worst-case robust limit (`arXiv:2510.14328v1`, Sections 3 and 4.3):

1. **OT discrepancy and ambiguity ball**: `otDiscrepancy` (`TauCeti.transportCost`) and
   `otAmbiguitySet` (`Optimization.transportAmbiguityBall`) with radius/support/cost monotonicity,
   self-membership, and exact equivalence to `ChanceConstrained.wassersteinAmbiguityBall` for
   norm and power-norm costs.
2. **One-dimensional Pareto-type tail behavior**: collapse of the transport cost against `δ_0` to
   `∫ |y|^p dQ(y)`, exact criterion `α * |x|^p ≤ ε` for shifted mass `(1 - α) δ_0 + α δ_x`,
   Pareto envelope `α ≤ ε * |x|⁻¹^p`, and Markov exceedance bound `Q.real {y | q ≤ y} ≤ ε * q⁻¹^p`.
3. **Four-dimensional up-regulation spike tail bound**: projecting a 4D market distribution in
   the `p`-Wasserstein ball (`1 ≤ p < ∞`) around `x₀` onto its up-regulation price coordinate `r^+`
   yields `Q.real {v | x₀.rPlus + q ≤ (ofLp p v).rPlus} ≤ ε * q⁻¹^p`.
4. **Diameter robust optimization limit**: when `ε` bounds the transport diameter of a bounded
   support `S`, every Dirac `δ_ξ` (`ξ ∈ S`) is attainable and worst-case expected day-ahead profit
   reduces to the deterministic worst-case profit `sInf ((dayAheadProfit n ∘ ofLp p) '' S)`.
5. **Finnish spike exceedance benchmarks**: exact saturation/overshoot at `p = 1, ε = 1, q = 3000`
   (`α = 1/3000` vs `1/2000`) and empirical tail consistency across `ε ∈ {0.5, 1.0, 1.5}`.

## Main declarations

- `Papers.arxiv_2510_14328.otDiscrepancy`, `Papers.arxiv_2510_14328.otAmbiguitySet`,
  `Papers.arxiv_2510_14328.otAmbiguitySet_edist_eq_wasserstein`,
  `Papers.arxiv_2510_14328.otAmbiguitySet_edist_rpow_eq_wasserstein`.
- `Papers.arxiv_2510_14328.otDiscrepancy_dirac_zero_realPowerCost`,
  `Papers.arxiv_2510_14328.twoPointShift_mem_otAmbiguitySet_iff`,
  `Papers.arxiv_2510_14328.paretoTail_of_twoPointShift_mem`,
  `Papers.arxiv_2510_14328.realTail_le_mul_inv_rpow`,
  `Papers.arxiv_2510_14328.upRegSpikeProb_le_mul_inv_rpow_of_wasserstein`,
  `Papers.arxiv_2510_14328.upRegSpikeProb_le_div_rpow_of_wassersteinBall`.
- `Papers.arxiv_2510_14328.integrable_dayAheadProfit_of_bounded`,
  `Papers.arxiv_2510_14328.sInf_dayAheadProfit_otAmbiguitySet_eq_of_diam_le`.
- `Papers.arxiv_2510_14328.finnishSpike_pareto_benchmark`,
  `Papers.arxiv_2510_14328.finnishEmpiricalExceedance_witness`.

## Source correspondence

Source: `arXiv:2510.14328v1` (*Hedging against Black Swans in Day-Ahead Energy Markets*):

- Eq. `\eqref{eq:Wasserstein:distance}` (`main.tex:198`): `otDiscrepancy`.
- Ambiguity set `\mathbb{B}_\varepsilon(\mathbb{P}_x)` (`main.tex:210`): `otAmbiguitySet`,
  `otAmbiguitySet_edist_eq_wasserstein`, `otAmbiguitySet_edist_rpow_eq_wasserstein`.
- 1D Pareto decay `\alpha \le \varepsilon |x|^{-p}` (`main.tex:217, 312`):
  `otDiscrepancy_dirac_zero_realPowerCost`, `twoPointShift_mem_otAmbiguitySet_iff`,
  `paretoTail_of_twoPointShift_mem`, `realTail_le_mul_inv_rpow`,
  `upRegSpikeProb_le_mul_inv_rpow_of_wasserstein`,
  `upRegSpikeProb_le_div_rpow_of_wassersteinBall`.
- `p = 1, \varepsilon = 1, x = 3000` spike benchmark (`main.tex:219` & Table `tab:tail_rplus`):
  `finnishSpike_pareto_benchmark`, `finnishEmpiricalExceedance_witness`.
- Diameter worst-case limit (`main.tex:226, 453`, Fig. `fig:interpolation`):
  `sInf_dayAheadProfit_otAmbiguitySet_eq_of_diam_le`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_14328

open MeasureTheory Set
open scoped ENNReal

/-! ### 1. Optimal transport discrepancy and ambiguity sets -/

section AmbiguitySet

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- Optimal transport discrepancy `W(P, Q) := inf_{γ ∈ Γ(P, Q)} ∫ c dγ` (`main.tex:198`). -/
def otDiscrepancy (c : Ξ × Ξ → ℝ≥0∞) (P Q : Measure Ξ) : ℝ≥0∞ :=
  TauCeti.transportCost c P Q

/-- Definitional unfolding of `Papers.arxiv_2510_14328.otDiscrepancy`. -/
theorem otDiscrepancy_def (c : Ξ × Ξ → ℝ≥0∞) (P Q : Measure Ξ) :
    otDiscrepancy c P Q = TauCeti.transportCost c P Q :=
  rfl

/-- Evaluation of `Papers.arxiv_2510_14328.otDiscrepancy`. -/
@[simp, grind =]
theorem otDiscrepancy_apply (c : Ξ × Ξ → ℝ≥0∞) (P Q : Measure Ξ) :
    otDiscrepancy c P Q = TauCeti.transportCost c P Q :=
  rfl

/-- Optimal transport ambiguity ball `\mathbb{B}_ε(P_0)` supported on `S` (`main.tex:210`). -/
def otAmbiguitySet (c : Ξ × Ξ → ℝ≥0∞) (S : Set Ξ) (P₀ : Measure Ξ) (ε : ℝ) :
    Set (Measure Ξ) :=
  Optimization.transportAmbiguityBall c S P₀ ε

/-- Definitional unfolding of `Papers.arxiv_2510_14328.otAmbiguitySet`. -/
theorem otAmbiguitySet_def (c : Ξ × Ξ → ℝ≥0∞) (S : Set Ξ) (P₀ : Measure Ξ) (ε : ℝ) :
    otAmbiguitySet c S P₀ ε = Optimization.transportAmbiguityBall c S P₀ ε :=
  rfl

/-- Membership characterization for `Papers.arxiv_2510_14328.otAmbiguitySet`. -/
@[simp, grind =]
theorem mem_otAmbiguitySet_iff {c : Ξ × Ξ → ℝ≥0∞} {S : Set Ξ} {P₀ : Measure Ξ} {ε : ℝ}
    {Q : Measure Ξ} :
    Q ∈ otAmbiguitySet c S P₀ ε ↔
      IsProbabilityMeasure Q ∧ Q Sᶜ = 0 ∧ otDiscrepancy c P₀ Q ≤ ENNReal.ofReal ε :=
  Iff.rfl

/-- Monotonicity of `otAmbiguitySet` in the transport budget `ε`. -/
theorem otAmbiguitySet_mono_radius (c : Ξ × Ξ → ℝ≥0∞) (S : Set Ξ) (P₀ : Measure Ξ)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    otAmbiguitySet c S P₀ ε₁ ⊆ otAmbiguitySet c S P₀ ε₂ :=
  Optimization.transportAmbiguityBall_mono_radius c S P₀ hε

/-- Monotonicity of `otAmbiguitySet` in the support constraint `S`. -/
theorem otAmbiguitySet_mono_support (c : Ξ × Ξ → ℝ≥0∞) {S₁ S₂ : Set Ξ} (P₀ : Measure Ξ)
    (ε : ℝ) (hS : S₁ ⊆ S₂) :
    otAmbiguitySet c S₁ P₀ ε ⊆ otAmbiguitySet c S₂ P₀ ε :=
  Optimization.transportAmbiguityBall_mono_support c P₀ ε hS

/-- Self-membership of `P₀` in `otAmbiguitySet` when `P₀` is concentrated on `S` and `c` is
measurable with zero diagonal. -/
theorem self_mem_otAmbiguitySet {c : Ξ × Ξ → ℝ≥0∞} (hc : Measurable c)
    (hc0 : ∀ x, c (x, x) = 0) (S : Set Ξ) (P₀ : Measure Ξ) [IsProbabilityMeasure P₀]
    (hP₀ : P₀ Sᶜ = 0) (ε : ℝ) :
    P₀ ∈ otAmbiguitySet c S P₀ ε :=
  Optimization.self_mem_transportAmbiguityBall hc hc0 S P₀ hP₀ ε

/-- Exact identification of `otAmbiguitySet` for ground metric `edist` with the 1-Wasserstein
ambiguity ball (`ChanceConstrained.wassersteinAmbiguityBall 1`). -/
theorem otAmbiguitySet_edist_eq_wasserstein [PseudoMetricSpace Ξ] [SecondCountableTopology Ξ]
    [OpensMeasurableSpace Ξ] (S : Set Ξ) (P₀ : Measure Ξ) (ε : ℝ) :
    otAmbiguitySet (fun z : Ξ × Ξ ↦ edist z.1 z.2) S P₀ ε =
      ChanceConstrained.wassersteinAmbiguityBall 1 S P₀ ε :=
  Optimization.transportAmbiguityBall_edist_eq_wassersteinAmbiguityBall S P₀ ε

/-- Exact identification of `otAmbiguitySet` for `edist ^ p.toReal` (`0 < p < ∞`) with the
`p`-Wasserstein ball of radius `ε ^ p.toReal⁻¹`. -/
theorem otAmbiguitySet_edist_rpow_eq_wasserstein [PseudoMetricSpace Ξ] [SecondCountableTopology Ξ]
    [OpensMeasurableSpace Ξ] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (S : Set Ξ) (P₀ : Measure Ξ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    otAmbiguitySet (fun z : Ξ × Ξ ↦ edist z.1 z.2 ^ p.toReal) S P₀ ε =
      ChanceConstrained.wassersteinAmbiguityBall p S P₀ (ε ^ p.toReal⁻¹) :=
  Optimization.transportAmbiguityBall_edist_rpow_eq_wassersteinAmbiguityBall hp0 hp S P₀ hε

end AmbiguitySet

/-! ### 2. One-dimensional Pareto tails and 4D up-regulation projection -/

section Tails

/-- When centered at `Measure.dirac 0`, the optimal transport discrepancy against any probability
measure `Q` under `Optimization.realPowerCost p` (`0 ≤ p`) reduces to the `p`-th absolute moment
`∫⁻ y, ENNReal.ofReal (|y| ^ p) ∂Q` (`main.tex:217`). -/
theorem otDiscrepancy_dirac_zero_realPowerCost {p : ℝ} (hp : 0 ≤ p) (Q : Measure ℝ)
    [IsProbabilityMeasure Q] :
    otDiscrepancy (Optimization.realPowerCost p) (Measure.dirac (0 : ℝ)) Q =
      ∫⁻ y : ℝ, ENNReal.ofReal (|y| ^ p) ∂Q := by
  rw [otDiscrepancy_apply,
    TauCeti.transportCost_dirac_left (Optimization.measurable_realPowerCost hp) 0]
  simp [Optimization.realPowerCost_apply]

/-- Shifted two-point mass `(1 - α) • δ_0 + α • δ_x` lies in the power-law OT ball of budget `ε`
around `δ_0` iff `α * |x| ^ p ≤ ε` (`main.tex:217`). -/
theorem twoPointShift_mem_otAmbiguitySet_iff {p α x ε : ℝ} (hp : 0 < p) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hε : 0 ≤ ε) :
    ENNReal.ofReal (1 - α) • Measure.dirac (0 : ℝ) + ENNReal.ofReal α • Measure.dirac x ∈
        otAmbiguitySet (Optimization.realPowerCost p) Set.univ (Measure.dirac 0) ε ↔
      α * |x| ^ p ≤ ε :=
  Optimization.twoPointShift_mem_transportAmbiguityBall_realPowerCost_iff hp hα0 hα1 hε

/-- Pareto-type tail decay envelope for a two-point mass displacement (`main.tex:217`). -/
theorem paretoTail_of_twoPointShift_mem {p α x ε : ℝ} (hp : 0 < p) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hx : x ≠ 0) (hε : 0 ≤ ε)
    (hmem : ENNReal.ofReal (1 - α) • Measure.dirac (0 : ℝ) + ENNReal.ofReal α • Measure.dirac x ∈
      otAmbiguitySet (Optimization.realPowerCost p) Set.univ (Measure.dirac 0) ε) :
    α ≤ ε * |x|⁻¹ ^ p :=
  Optimization.le_mul_inv_rpow_of_twoPointShift_mem hp hα0 hα1 hx hε hmem

/-- General Markov power-law right-tail decay `Q.real {y | q ≤ y} ≤ ε * q⁻¹ ^ p` on `ℝ`
(`main.tex:312`). -/
theorem realTail_le_mul_inv_rpow {p ε q : ℝ} (hp : 0 < p) (hε : 0 ≤ ε) (hq : 0 < q)
    {Q : Measure ℝ}
    (hQ : Q ∈ otAmbiguitySet (Optimization.realPowerCost p) Set.univ (Measure.dirac 0) ε) :
    Q.real {y : ℝ | q ≤ y} ≤ ε * q⁻¹ ^ p :=
  Optimization.measureReal_ge_le_mul_inv_rpow hp hε hq hQ

/-- **Up-regulation price tail decay on 4D market distributions**: if `Q` on
`PiLp p (fun _ : Fin 4 ↦ ℝ)` (`1 ≤ p < ∞`) lies within power-cost budget `ε` of Dirac at `x₀`
under `edist ^ p.toReal` (`1 ≤ p.toReal`), then any deviation of the up-regulation coordinate `r^+`
at least `q > 0` above `x₀.rPlus` has probability at most `ε * q⁻¹ ^ p.toReal` (`main.tex:312`). -/
theorem upRegSpikeProb_le_mul_inv_rpow_of_wasserstein {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (x₀ : MarketOutcome) {S : Set (PiLp p (fun _ : Fin 4 ↦ ℝ))} {ε q : ℝ} (hε : 0 ≤ ε)
    (hq : 0 < q) {Q : Measure (PiLp p (fun _ : Fin 4 ↦ ℝ))}
    (hQ : Q ∈ otAmbiguitySet (fun z : PiLp p (fun _ : Fin 4 ↦ ℝ) × PiLp p (fun _ : Fin 4 ↦ ℝ) ↦
        edist z.1 z.2 ^ p.toReal) S (Measure.dirac (x₀.toLp p)) ε) :
    Q.real {v : PiLp p (fun _ : Fin 4 ↦ ℝ) | x₀.rPlus + q ≤ (MarketOutcome.ofLp p v).rPlus} ≤
      ε * q⁻¹ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have : IsProbabilityMeasure Q := hQ.1
  let mapR : PiLp p (fun _ : Fin 4 ↦ ℝ) → ℝ := fun v ↦ (MarketOutcome.ofLp p v).rPlus - x₀.rPlus
  have hcont_map : Continuous mapR := by
    change Continuous fun v : PiLp p (fun _ : Fin 4 ↦ ℝ) ↦ WithLp.ofLp v 3 - x₀.rPlus
    exact ((continuous_apply 3).comp (PiLp.continuous_ofLp p _)).sub continuous_const
  have hmeas_map : Measurable mapR := hcont_map.measurable
  let Q₁ : Measure ℝ := Q.map mapR
  have hQ₁_prob : IsProbabilityMeasure Q₁ :=
    (Measure.isProbabilityMeasure_map_iff hmeas_map.aemeasurable).mpr ‹IsProbabilityMeasure Q›
  have hpush_cost :
      otDiscrepancy (Optimization.realPowerCost p.toReal) (Measure.dirac (0 : ℝ)) Q₁ ≤
        ENNReal.ofReal ε := by
    rw [otDiscrepancy_dirac_zero_realPowerCost hp_pos.le]
    have hmap_lint : ∫⁻ y : ℝ, ENNReal.ofReal (|y| ^ p.toReal) ∂Q₁ =
        ∫⁻ v : PiLp p (fun _ : Fin 4 ↦ ℝ), ENNReal.ofReal (|mapR v| ^ p.toReal) ∂Q :=
      lintegral_map
        (ENNReal.continuous_ofReal.measurable.comp
          (continuous_abs.rpow_const fun _ ↦ Or.inr hp_pos.le).measurable)
        hmeas_map
    rw [hmap_lint]
    have hcost_Q : otDiscrepancy (fun z ↦ edist z.1 z.2 ^ p.toReal)
        (Measure.dirac (x₀.toLp p)) Q ≤ ENNReal.ofReal ε := hQ.2.2
    rw [otDiscrepancy_apply, TauCeti.transportCost_dirac_left
      (measurable_edist.pow_const p.toReal) (x₀.toLp p)] at hcost_Q
    refine le_trans (lintegral_mono fun v ↦ ?_) hcost_Q
    have hdiff_le : |mapR v| ≤ dist (x₀.toLp p) v := by
      have heq : mapR v = -((x₀.toLp p - v).ofLp 3) := by
        simp only [mapR, MarketOutcome.ofLp_rPlus, WithLp.ofLp_sub, Pi.sub_apply,
          MarketOutcome.ofLp_toLp_coord, MarketOutcome.toFin4_three]
        ring
      rw [heq, abs_neg, ← Real.norm_eq_abs, dist_eq_norm]
      exact PiLp.norm_apply_le (x₀.toLp p - v) 3
    have hrpow : ENNReal.ofReal (|mapR v| ^ p.toReal) ≤
        ENNReal.ofReal (dist (x₀.toLp p) v ^ p.toReal) :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) hdiff_le hp_pos.le)
    simpa only [edist_dist, ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp_pos.le] using hrpow
  have hQ₁_mem : Q₁ ∈ otAmbiguitySet (Optimization.realPowerCost p.toReal) Set.univ
      (Measure.dirac 0) ε :=
    ⟨hQ₁_prob, by simp, hpush_cost⟩
  have htail := realTail_le_mul_inv_rpow hp_pos hε hq hQ₁_mem
  have hmeas_set : MeasurableSet {y : ℝ | q ≤ y} := measurableSet_le measurable_const measurable_id
  have hpre : mapR ⁻¹' {y : ℝ | q ≤ y} =
      {v : PiLp p (fun _ : Fin 4 ↦ ℝ) | x₀.rPlus + q ≤ (MarketOutcome.ofLp p v).rPlus} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, mapR]
    constructor <;> intro hv <;> linarith
  have hreal_eq : Q₁.real {y : ℝ | q ≤ y} =
      Q.real {v : PiLp p (fun _ : Fin 4 ↦ ℝ) | x₀.rPlus + q ≤ (MarketOutcome.ofLp p v).rPlus} := by
    simp only [Measure.real_def, Q₁, Measure.map_apply hmeas_map hmeas_set, hpre]
  rwa [← hreal_eq]

/-- Up-regulation price spike tail bound directly on `ChanceConstrained.wassersteinAmbiguityBall p`
of radius `0 ≤ ρ`: `Q.real {v | x₀.rPlus + q ≤ (MarketOutcome.ofLp p v).rPlus} ≤ (ρ / q) ^ p.toReal`
(`main.tex:312`). -/
theorem upRegSpikeProb_le_div_rpow_of_wassersteinBall {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (x₀ : MarketOutcome) {S : Set (PiLp p (fun _ : Fin 4 ↦ ℝ))} {ρ q : ℝ} (hρ : 0 ≤ ρ)
    (hq : 0 < q) {Q : Measure (PiLp p (fun _ : Fin 4 ↦ ℝ))}
    (hQ : Q ∈ ChanceConstrained.wassersteinAmbiguityBall p S (Measure.dirac (x₀.toLp p)) ρ) :
    Q.real {v : PiLp p (fun _ : Fin 4 ↦ ℝ) | x₀.rPlus + q ≤ (MarketOutcome.ofLp p v).rPlus} ≤
      (ρ / q) ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hε : 0 ≤ ρ ^ p.toReal := Real.rpow_nonneg hρ _
  have hrad : (ρ ^ p.toReal) ^ p.toReal⁻¹ = ρ := by
    rw [← Real.rpow_mul hρ, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]
  have hQ' : Q ∈ otAmbiguitySet (fun z : PiLp p (fun _ : Fin 4 ↦ ℝ) × PiLp p (fun _ : Fin 4 ↦ ℝ) ↦
      edist z.1 z.2 ^ p.toReal) S (Measure.dirac (x₀.toLp p)) (ρ ^ p.toReal) := by
    rw [otAmbiguitySet_edist_rpow_eq_wasserstein hp0 hp S _ hε, hrad]
    exact hQ
  have hmul := upRegSpikeProb_le_mul_inv_rpow_of_wasserstein hp x₀ hε hq hQ'
  simpa only [Real.mul_rpow hρ (inv_nonneg.mpr hq.le), div_eq_mul_inv] using hmul

end Tails

/-! ### 3. Diameter worst-case robust optimization limit -/

section DiameterLimit

/-- On any support set `S : Set (PiLp p (fun _ : Fin 4 ↦ ℝ))` where `dayAheadProfit n ∘ ofLp p`
is bounded in absolute value, the profit integrand is `Q`-integrable for every `Q ∈ otAmbiguitySet`.
-/
theorem integrable_dayAheadProfit_of_bounded {p : ℝ≥0∞} (n : ℝ)
    {c : PiLp p (fun _ : Fin 4 ↦ ℝ) × PiLp p (fun _ : Fin 4 ↦ ℝ) → ℝ≥0∞}
    {S : Set (PiLp p (fun _ : Fin 4 ↦ ℝ))} {P₀ : Measure (PiLp p (fun _ : Fin 4 ↦ ℝ))} {ε : ℝ}
    {B : ℝ} (hB : ∀ v ∈ S, |dayAheadProfit n (MarketOutcome.ofLp p v)| ≤ B)
    {Q : Measure (PiLp p (fun _ : Fin 4 ↦ ℝ))} (hQ : Q ∈ otAmbiguitySet c S P₀ ε) :
    Integrable (fun v ↦ dayAheadProfit n (MarketOutcome.ofLp p v)) Q := by
  have : IsProbabilityMeasure Q := hQ.1
  have hcont : Continuous (fun v : PiLp p (fun _ : Fin 4 ↦ ℝ) ↦
      dayAheadProfit n (MarketOutcome.ofLp p v)) := by
    have hcoord : ∀ i : Fin 4, Continuous (fun v : PiLp p (fun _ : Fin 4 ↦ ℝ) ↦ WithLp.ofLp v i) :=
      fun i ↦ (continuous_apply i).comp (PiLp.continuous_ofLp p _)
    change Continuous fun v : PiLp p (fun _ : Fin 4 ↦ ℝ) ↦
      n * WithLp.ofLp v 1 + max (WithLp.ofLp v 0 - n) 0 * WithLp.ofLp v 2 -
        max (n - WithLp.ofLp v 0) 0 * WithLp.ofLp v 3
    exact ((continuous_const.mul (hcoord 1)).add
      ((((hcoord 0).sub continuous_const).max continuous_const).mul (hcoord 2))).sub
      (((continuous_const.sub (hcoord 0)).max continuous_const).mul (hcoord 3))
  have hmeas : AEStronglyMeasurable (fun v ↦ dayAheadProfit n (MarketOutcome.ofLp p v)) Q :=
    hcont.measurable.aestronglyMeasurable
  have hae : ∀ᵐ v ∂Q, ‖dayAheadProfit n (MarketOutcome.ofLp p v)‖ ≤ B :=
    (ae_iff.mpr hQ.2.1).mono fun v hv ↦ by simpa [Real.norm_eq_abs] using hB v hv
  exact Integrable.of_bound hmeas B hae

/-- **Diameter worst-case robust optimization limit (`main.tex:226, 453`)**: when `ε` bounds the
cost diameter of a nonempty bounded-profit support `S ⊆ PiLp p (fun _ : Fin 4 ↦ ℝ)`, the
worst-case expected profit over `otAmbiguitySet c S P₀ ε` equals the deterministic robust worst-case
profit `sInf ((dayAheadProfit n ∘ ofLp p) '' S)`. -/
theorem sInf_dayAheadProfit_otAmbiguitySet_eq_of_diam_le {p : ℝ≥0∞} (n : ℝ)
    {c : PiLp p (fun _ : Fin 4 ↦ ℝ) × PiLp p (fun _ : Fin 4 ↦ ℝ) → ℝ≥0∞}
    {S : Set (PiLp p (fun _ : Fin 4 ↦ ℝ))} {P₀ : Measure (PiLp p (fun _ : Fin 4 ↦ ℝ))}
    [IsProbabilityMeasure P₀] (hP₀ : P₀ Sᶜ = 0) (hS : S.Nonempty) {ε : ℝ}
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, c (x, y) ≤ ENNReal.ofReal ε)
    {B : ℝ} (hB : ∀ v ∈ S, |dayAheadProfit n (MarketOutcome.ofLp p v)| ≤ B) :
    sInf ((fun Q ↦ ∫ v, dayAheadProfit n (MarketOutcome.ofLp p v) ∂Q) ''
        otAmbiguitySet c S P₀ ε) =
      sInf ((fun v ↦ dayAheadProfit n (MarketOutcome.ofLp p v)) '' S) := by
  have hbdd : BddBelow ((fun v ↦ dayAheadProfit n (MarketOutcome.ofLp p v)) '' S) := by
    refine ⟨-B, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact neg_le_of_abs_le (hB v hv)
  exact Optimization.sInf_integral_transportAmbiguityBall_eq_of_diam_le hP₀ hS hdiam hbdd
    fun _ hQ ↦ integrable_dayAheadProfit_of_bounded n hB hQ

end DiameterLimit

/-! ### 4. Empirical spike tail benchmarks -/

/-- Exact `p = 1`, `ε = 1`, `q = 3000` spike benchmark (`main.tex:219`): mass `1/3000` at
deviation `3000` saturates the `W₁` transport budget while mass `1/2000` violates it. -/
theorem finnishSpike_pareto_benchmark :
    (ENNReal.ofReal (1 - (1 / 3000 : ℝ)) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (1 / 3000 : ℝ) • Measure.dirac (3000 : ℝ)) ∈
      otAmbiguitySet (Optimization.realPowerCost 1) Set.univ (Measure.dirac 0) 1 ∧
    (ENNReal.ofReal (1 - (1 / 2000 : ℝ)) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (1 / 2000 : ℝ) • Measure.dirac (3000 : ℝ)) ∉
      otAmbiguitySet (Optimization.realPowerCost 1) Set.univ (Measure.dirac 0) 1 :=
  Optimization.pareto_tail_saturation_and_overshoot_witness

/-- Consistency of empirical up-regulation exceedance implied budgets `q * (count / 35000)` with
the calibrated radius range `ε ∈ {0.5, 1.0, 1.5}`: at thresholds `200, 500, 1000, 3000`,
`q * freq ≤ 1.5` in every regime. -/
theorem finnishEmpiricalExceedance_witness :
    (200 : ℝ) * (236 / 35000) ≤ (3 / 2 : ℝ) ∧
      (500 : ℝ) * (20 / 35000) ≤ (1 / 2 : ℝ) ∧
      (1000 : ℝ) * (7 / 35000) ≤ (1 / 2 : ℝ) ∧
      (3000 : ℝ) * (5 / 35000) ≤ (1 / 2 : ℝ) := by
  norm_num

end Papers.arxiv_2510_14328
