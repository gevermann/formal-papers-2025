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

public import Papers.arxiv_2510_14328.AmbiguityAndTails
public import Papers.arxiv_2510_14328.DataCalibration
public import Papers.arxiv_2510_14328.Profit

/-!
# Primal OT-DRO Objectives, 4D-6D Lifting Bridge, and Support Relaxation

Infinite-dimensional OT-DRO primal objectives in 4D and 6D coordinates together with the exact
lifting/projection relationship, polyhedral support relaxation, and 6D diameter robust limit
(`arXiv:2510.14328v1`, Sections 3 and 4.4):

1. **Primal 4D and 6D OT-DRO objectives**: `Papers.arxiv_2510_14328.droPrimalObj4D` and
   `Papers.arxiv_2510_14328.droPrimalObj6D`, with integrability, lower boundedness under finite
   first moment, and monotonicity with respect to support sets and transport radii.
2. **4D-6D lifting, projection contraction, box relaxation, and diameter limit**: pushforward
   Wasserstein inequality under bounded-set Lipschitz maps
   (`wassersteinEDist_map_le_mul_of_lipschitzOnWith`), 4D box lifting
   (`map_marketLiftLp_mem_wassersteinAmbiguityBall_of_box`,
   `droPrimalObj6D_le_droPrimalObj4D_of_box`),
   6D-to-4D coordinate projection (`project4Lp`, `lipschitzWith_project4Lp`,
   `droPrimalObj4D_le_droPrimalObj6D_of_liftedImage`), conservative polyhedral relaxation
   (`droPrimalObj6D_calibratedSupport_le_of_lift_subset`), and the 6D diameter robust optimization
   limit (`droPrimalObj6D_eq_sInf_of_diam_le`).

## Main declarations

- `Papers.arxiv_2510_14328.droPrimalObj4D`, `Papers.arxiv_2510_14328.droPrimalObj4D_def`,
  `Papers.arxiv_2510_14328.droPrimalObj4D_apply`,
  `Papers.arxiv_2510_14328.droPrimalObj6D`, `Papers.arxiv_2510_14328.droPrimalObj6D_def`,
  `Papers.arxiv_2510_14328.droPrimalObj6D_apply`,
  `Papers.arxiv_2510_14328.droPrimalObj6D_eq_otAmbiguitySet`,
  `Papers.arxiv_2510_14328.integrable_liftedProfit_of_mem_ball`,
  `Papers.arxiv_2510_14328.bddBelow_integral_liftedProfit`,
  `Papers.arxiv_2510_14328.droPrimalObj4D_anti_support`,
  `Papers.arxiv_2510_14328.droPrimalObj4D_anti_radius`,
  `Papers.arxiv_2510_14328.droPrimalObj6D_anti_support`,
  `Papers.arxiv_2510_14328.droPrimalObj6D_anti_radius`.
- `Papers.arxiv_2510_14328.project4Lp`, `Papers.arxiv_2510_14328.project4Lp_def`,
  `Papers.arxiv_2510_14328.project4Lp_apply`,
  `Papers.arxiv_2510_14328.project4Lp_marketLiftLp`,
  `Papers.arxiv_2510_14328.continuous_project4Lp`,
  `Papers.arxiv_2510_14328.measurable_project4Lp`,
  `Papers.arxiv_2510_14328.lipschitzWith_project4Lp`,
  `Papers.arxiv_2510_14328.wassersteinEDist_map_le_mul_of_lipschitzOnWith`,
  `Papers.arxiv_2510_14328.map_marketLiftLp_mem_wassersteinAmbiguityBall_of_box`,
  `Papers.arxiv_2510_14328.droPrimalObj6D_le_droPrimalObj4D_of_box`,
  `Papers.arxiv_2510_14328.droPrimalObj4D_le_droPrimalObj6D_of_liftedImage`,
  `Papers.arxiv_2510_14328.droPrimalObj6D_calibratedSupport_le_of_lift_subset`,
  `Papers.arxiv_2510_14328.droPrimalObj6D_eq_sInf_of_diam_le`.

## Source correspondence

Source: `arXiv:2510.14328v1` (*Hedging against Black Swans in Day-Ahead Energy Markets*):

- Hourly OT-DRO inner minimization Eq. `\eqref{eq:dro}` (`main.tex:234-236`):
  `droPrimalObj4D`, `droPrimalObj4D_anti_support`, `droPrimalObj4D_anti_radius`.
- Lifted 6D OT-DRO inner minimization Eq. `\eqref{eq:dro:updated}` (`main.tex:358-360`):
  `droPrimalObj6D`, `droPrimalObj6D_anti_support`, `droPrimalObj6D_anti_radius`.
- Lifting Lipschitz reparametrization and box relaxation (`main.tex:352`):
  `wassersteinEDist_map_le_mul_of_lipschitzOnWith`,
  `map_marketLiftLp_mem_wassersteinAmbiguityBall_of_box`,
  `droPrimalObj6D_le_droPrimalObj4D_of_box`,
  `droPrimalObj4D_le_droPrimalObj6D_of_liftedImage`,
  `droPrimalObj6D_calibratedSupport_le_of_lift_subset`.
- Diameter robust optimization limit (`main.tex:226, 453`): `droPrimalObj6D_eq_sInf_of_diam_le`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_14328

open Filter MeasureTheory Set
open scoped ENNReal NNReal

/-! ### 1. Primal 4D and 6D OT-DRO objectives and monotonicity -/

section PrimalObjectives

/-- Inner worst-case expected profit `inf_{Q ∈ B_ε(P₀)} ∫ π(n, x) dQ(x)` in 4D coordinates
(`main.tex:234-236`). -/
def droPrimalObj4D {p : ℝ≥0∞}
    (c : PiLp p (fun _ : Fin 4 ↦ ℝ) × PiLp p (fun _ : Fin 4 ↦ ℝ) → ℝ≥0∞)
    (S : Set (PiLp p (fun _ : Fin 4 ↦ ℝ))) (P₀ : Measure (PiLp p (fun _ : Fin 4 ↦ ℝ)))
    (ε n : ℝ) : ℝ :=
  sInf ((fun Q ↦ ∫ v, dayAheadProfit n (MarketOutcome.ofLp p v) ∂Q) ''
    otAmbiguitySet c S P₀ ε)

/-- Definitional unfolding of `Papers.arxiv_2510_14328.droPrimalObj4D`. -/
theorem droPrimalObj4D_def {p : ℝ≥0∞}
    (c : PiLp p (fun _ : Fin 4 ↦ ℝ) × PiLp p (fun _ : Fin 4 ↦ ℝ) → ℝ≥0∞)
    (S : Set (PiLp p (fun _ : Fin 4 ↦ ℝ))) (P₀ : Measure (PiLp p (fun _ : Fin 4 ↦ ℝ)))
    (ε n : ℝ) :
    droPrimalObj4D c S P₀ ε n =
      sInf ((fun Q ↦ ∫ v, dayAheadProfit n (MarketOutcome.ofLp p v) ∂Q) ''
        otAmbiguitySet c S P₀ ε) :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2510_14328.droPrimalObj4D`. -/
@[simp, grind =]
theorem droPrimalObj4D_apply {p : ℝ≥0∞}
    (c : PiLp p (fun _ : Fin 4 ↦ ℝ) × PiLp p (fun _ : Fin 4 ↦ ℝ) → ℝ≥0∞)
    (S : Set (PiLp p (fun _ : Fin 4 ↦ ℝ))) (P₀ : Measure (PiLp p (fun _ : Fin 4 ↦ ℝ)))
    (ε n : ℝ) :
    droPrimalObj4D c S P₀ ε n =
      sInf ((fun Q ↦ ∫ v, dayAheadProfit n (MarketOutcome.ofLp p v) ∂Q) ''
        otAmbiguitySet c S P₀ ε) :=
  rfl

/-- Inner worst-case expected profit `inf_{Q ∈ B_ε(P₀)} ∫ π(n, ξ) dQ(ξ)` in 6D lifted coordinates
under the `1`-Wasserstein ambiguity ball (`main.tex:358-360`). -/
def droPrimalObj6D (p : ℝ≥0∞) [Fact (1 ≤ p)] (S : Set (PiLp p (fun _ : Fin 6 ↦ ℝ)))
    (P₀ : Measure (PiLp p (fun _ : Fin 6 ↦ ℝ))) (ε n : ℝ) : ℝ :=
  sInf ((fun Q ↦ ∫ v, liftedProfit n (WithLp.ofLp v) ∂Q) ''
    ChanceConstrained.wassersteinAmbiguityBall 1 S P₀ ε)

/-- Definitional unfolding of `Papers.arxiv_2510_14328.droPrimalObj6D`. -/
theorem droPrimalObj6D_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (S : Set (PiLp p (fun _ : Fin 6 ↦ ℝ)))
    (P₀ : Measure (PiLp p (fun _ : Fin 6 ↦ ℝ))) (ε n : ℝ) :
    droPrimalObj6D p S P₀ ε n =
      sInf ((fun Q ↦ ∫ v, liftedProfit n (WithLp.ofLp v) ∂Q) ''
        ChanceConstrained.wassersteinAmbiguityBall 1 S P₀ ε) :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2510_14328.droPrimalObj6D`. -/
@[simp, grind =]
theorem droPrimalObj6D_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (S : Set (PiLp p (fun _ : Fin 6 ↦ ℝ)))
    (P₀ : Measure (PiLp p (fun _ : Fin 6 ↦ ℝ))) (ε n : ℝ) :
    droPrimalObj6D p S P₀ ε n =
      sInf ((fun Q ↦ ∫ v, liftedProfit n (WithLp.ofLp v) ∂Q) ''
        ChanceConstrained.wassersteinAmbiguityBall 1 S P₀ ε) :=
  rfl

/-- `droPrimalObj6D` coincides with the general `otAmbiguitySet` infimum under ground distance
`edist`. -/
theorem droPrimalObj6D_eq_otAmbiguitySet (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (S : Set (PiLp p (fun _ : Fin 6 ↦ ℝ))) (P₀ : Measure (PiLp p (fun _ : Fin 6 ↦ ℝ)))
    (ε n : ℝ) :
    droPrimalObj6D p S P₀ ε n =
      sInf ((fun Q ↦ ∫ v, liftedProfit n (WithLp.ofLp v) ∂Q) ''
        otAmbiguitySet (fun z : PiLp p (fun _ : Fin 6 ↦ ℝ) × PiLp p (fun _ : Fin 6 ↦ ℝ) ↦
          edist z.1 z.2) S P₀ ε) := by
  rw [droPrimalObj6D_def, otAmbiguitySet_edist_eq_wasserstein]

/-- Every probability measure in a `1`-Wasserstein ambiguity ball around a finite-first-moment
anchor `P₀` integrates `liftedProfit n ∘ WithLp.ofLp`. -/
theorem integrable_liftedProfit_of_mem_ball {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {S : Set (PiLp p (fun _ : Fin 6 ↦ ℝ))} {P₀ Q : Measure (PiLp p (fun _ : Fin 6 ↦ ℝ))}
    [IsProbabilityMeasure P₀] (hP₀ : TauCeti.HasFiniteMoment 1 P₀) {ε : ℝ} (n : ℝ)
    (hQ : Q ∈ ChanceConstrained.wassersteinAmbiguityBall 1 S P₀ ε) :
    Integrable (fun v ↦ liftedProfit n (WithLp.ofLp v)) Q := by
  have : IsProbabilityMeasure Q := hQ.1
  have hW_ne : TauCeti.wassersteinEDist 1 P₀ Q ≠ ⊤ := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hQ.2.2
  have hQ_mom : TauCeti.HasFiniteMoment 1 Q :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hP₀).2 hW_ne
  exact hQ_mom.integrable_of_lipschitzWith (lipschitzWith_liftedProfit p n)

/-- Lower boundedness of expected `liftedProfit` across any `1`-Wasserstein ambiguity ball around
a finite-first-moment anchor `P₀`. -/
theorem bddBelow_integral_liftedProfit {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (S : Set (PiLp p (fun _ : Fin 6 ↦ ℝ))) (P₀ : Measure (PiLp p (fun _ : Fin 6 ↦ ℝ)))
    [IsProbabilityMeasure P₀] (hP₀ : TauCeti.HasFiniteMoment 1 P₀) (ε n : ℝ) :
    BddBelow ((fun Q ↦ ∫ v, liftedProfit n (WithLp.ofLp v) ∂Q) ''
      ChanceConstrained.wassersteinAmbiguityBall 1 S P₀ ε) := by
  let K : ℝ≥0 :=
    Finset.univ.sup fun j : Fin 2 ↦ ‖Optimization.piLpDotFunctional p (nominationLossFamily n j)‖₊
  have hlip : LipschitzWith K (fun v : PiLp p (fun _ : Fin 6 ↦ ℝ) ↦
      liftedProfit n (WithLp.ofLp v)) :=
    lipschitzWith_liftedProfit p n
  let W₀ : ℝ≥0∞ := TauCeti.wassersteinEDist 1 (Measure.dirac 0) P₀
  have hW₀_ne : W₀ ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_dirac_ne_top measurable_edist 0 P₀).1 hP₀
  refine ⟨liftedProfit n 0 - (K : ℝ) * (W₀.toReal + max ε 0), ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  have : IsProbabilityMeasure Q := hQ.1
  have hQ_int : Integrable (fun v ↦ liftedProfit n (WithLp.ofLp v)) Q :=
    integrable_liftedProfit_of_mem_ball hP₀ n hQ
  have hQ_mom : TauCeti.HasFiniteMoment 1 Q := by
    have hW_ne : TauCeti.wassersteinEDist 1 P₀ Q ≠ ⊤ := by
      rw [TauCeti.wassersteinEDist_comm measurable_edist]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hQ.2.2
    exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hP₀).2 hW_ne
  have hnorm_int : Integrable (fun v : PiLp p (fun _ : Fin 6 ↦ ℝ) ↦ ‖v‖) Q :=
    (hQ_mom.memLp_id.integrable le_rfl).norm
  have htri_W : TauCeti.wassersteinEDist 1 (Measure.dirac 0) Q ≤
      W₀ + ENNReal.ofReal (max ε 0) := by
    calc
      TauCeti.wassersteinEDist 1 (Measure.dirac 0) Q
          ≤ W₀ + TauCeti.wassersteinEDist 1 P₀ Q :=
            TauCeti.wassersteinEDist_triangle measurable_edist le_rfl (Measure.dirac 0) P₀ Q
      _ = W₀ + TauCeti.wassersteinEDist 1 Q P₀ := by
            rw [TauCeti.wassersteinEDist_comm measurable_edist]
      _ ≤ W₀ + ENNReal.ofReal ε := add_le_add le_rfl hQ.2.2
      _ ≤ W₀ + ENNReal.ofReal (max ε 0) :=
            add_le_add le_rfl (ENNReal.ofReal_le_ofReal (le_max_left ε 0))
  have hlint_norm : ∫⁻ v : PiLp p (fun _ : Fin 6 ↦ ℝ), ENNReal.ofReal ‖v‖ ∂Q ≤
      ENNReal.ofReal (W₀.toReal + max ε 0) := by
    have hdir : ∫⁻ v : PiLp p (fun _ : Fin 6 ↦ ℝ), edist 0 v ∂Q =
        TauCeti.wassersteinEDist 1 (Measure.dirac 0) Q := by
      rw [TauCeti.wassersteinEDist_dirac_left measurable_edist,
        eLpNorm_one_eq_lintegral_eNorm measurable_edist_right.aestronglyMeasurable]
      simp [eNorm_eq_self]
    have hed : ∀ v : PiLp p (fun _ : Fin 6 ↦ ℝ), ENNReal.ofReal ‖v‖ = edist 0 v := fun v ↦ by
      rw [edist_dist, dist_zero_left]
    simp_rw [hed, hdir]
    refine htri_W.trans_eq ?_
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (le_max_right ε 0), ENNReal.ofReal_toReal hW₀_ne]
  have hnorm_le : ∫ v : PiLp p (fun _ : Fin 6 ↦ ℝ), ‖v‖ ∂Q ≤ W₀.toReal + max ε 0 := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun v ↦ norm_nonneg v)
      hnorm_int.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg (le_max_right ε 0))
      hlint_norm
  have hpoint : ∀ v : PiLp p (fun _ : Fin 6 ↦ ℝ),
      liftedProfit n 0 - (K : ℝ) * ‖v‖ ≤ liftedProfit n (WithLp.ofLp v) := fun v ↦ by
    have hd : |liftedProfit n (WithLp.ofLp v) - liftedProfit n 0| ≤ (K : ℝ) * ‖v‖ := by
      simpa [Real.dist_eq, dist_zero_right] using hlip.dist_le_mul v 0
    have hlow : liftedProfit n 0 - liftedProfit n (WithLp.ofLp v) ≤
        |liftedProfit n (WithLp.ofLp v) - liftedProfit n 0| :=
      neg_sub (liftedProfit n (WithLp.ofLp v)) (liftedProfit n 0) ▸
        neg_le_abs (liftedProfit n (WithLp.ofLp v) - liftedProfit n 0)
    linarith
  have hint_mono : ∫ v : PiLp p (fun _ : Fin 6 ↦ ℝ), (liftedProfit n 0 - (K : ℝ) * ‖v‖) ∂Q ≤
      ∫ v, liftedProfit n (WithLp.ofLp v) ∂Q :=
    integral_mono ((integrable_const _).sub (hnorm_int.const_mul (K : ℝ))) hQ_int hpoint
  have hint_eq : ∫ v : PiLp p (fun _ : Fin 6 ↦ ℝ), (liftedProfit n 0 - (K : ℝ) * ‖v‖) ∂Q =
      liftedProfit n 0 - (K : ℝ) * ∫ v, ‖v‖ ∂Q := by
    rw [integral_sub (integrable_const _) (hnorm_int.const_mul (K : ℝ)), integral_const,
      integral_const_mul]
    simp [smul_eq_mul]
  have hmul_le : (K : ℝ) * ∫ v, ‖v‖ ∂Q ≤ (K : ℝ) * (W₀.toReal + max ε 0) :=
    mul_le_mul_of_nonneg_left hnorm_le K.coe_nonneg
  linarith

private lemma bddBelow_integral_dayAheadProfit {p : ℝ≥0∞}
    (c : PiLp p (fun _ : Fin 4 ↦ ℝ) × PiLp p (fun _ : Fin 4 ↦ ℝ) → ℝ≥0∞)
    (S : Set (PiLp p (fun _ : Fin 4 ↦ ℝ))) (P₀ : Measure (PiLp p (fun _ : Fin 4 ↦ ℝ)))
    (ε n : ℝ) {B : ℝ} (hB : ∀ v ∈ S, |dayAheadProfit n (MarketOutcome.ofLp p v)| ≤ B) :
    BddBelow ((fun Q ↦ ∫ v, dayAheadProfit n (MarketOutcome.ofLp p v) ∂Q) ''
      otAmbiguitySet c S P₀ ε) := by
  refine ⟨-B, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  have : IsProbabilityMeasure Q := hQ.1
  have hQ_int := integrable_dayAheadProfit_of_bounded n hB hQ
  have hae : ∀ᵐ v ∂Q, (-B : ℝ) ≤ dayAheadProfit n (MarketOutcome.ofLp p v) :=
    (ae_iff.mpr hQ.2.1).mono fun v hv ↦ neg_le_of_abs_le (hB v hv)
  have hle := integral_mono_ae (integrable_const (-B)) hQ_int hae
  simpa using hle

/-- Enlarging the 4D support set makes the worst-case expected profit weakly smaller. -/
theorem droPrimalObj4D_anti_support {p : ℝ≥0∞}
    {c : PiLp p (fun _ : Fin 4 ↦ ℝ) × PiLp p (fun _ : Fin 4 ↦ ℝ) → ℝ≥0∞} (hc : Measurable c)
    (hc0 : ∀ v, c (v, v) = 0) {S₁ S₂ : Set (PiLp p (fun _ : Fin 4 ↦ ℝ))} (hS : S₁ ⊆ S₂)
    {P₀ : Measure (PiLp p (fun _ : Fin 4 ↦ ℝ))} [IsProbabilityMeasure P₀] (hP₀ : P₀ S₁ᶜ = 0)
    (ε n : ℝ) {B : ℝ} (hB : ∀ v ∈ S₂, |dayAheadProfit n (MarketOutcome.ofLp p v)| ≤ B) :
    droPrimalObj4D c S₂ P₀ ε n ≤ droPrimalObj4D c S₁ P₀ ε n := by
  have hne : ((fun Q ↦ ∫ v, dayAheadProfit n (MarketOutcome.ofLp p v) ∂Q) ''
      otAmbiguitySet c S₁ P₀ ε).Nonempty :=
    ⟨_, P₀, self_mem_otAmbiguitySet hc hc0 S₁ P₀ hP₀ ε, rfl⟩
  exact csInf_le_csInf (bddBelow_integral_dayAheadProfit c S₂ P₀ ε n hB) hne
    (Set.image_mono (otAmbiguitySet_mono_support c P₀ ε hS))

/-- Enlarging the 4D transport budget `ε` makes the worst-case expected profit weakly smaller. -/
theorem droPrimalObj4D_anti_radius {p : ℝ≥0∞}
    {c : PiLp p (fun _ : Fin 4 ↦ ℝ) × PiLp p (fun _ : Fin 4 ↦ ℝ) → ℝ≥0∞} (hc : Measurable c)
    (hc0 : ∀ v, c (v, v) = 0) (S : Set (PiLp p (fun _ : Fin 4 ↦ ℝ)))
    {P₀ : Measure (PiLp p (fun _ : Fin 4 ↦ ℝ))} [IsProbabilityMeasure P₀] (hP₀ : P₀ Sᶜ = 0)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (n : ℝ) {B : ℝ}
    (hB : ∀ v ∈ S, |dayAheadProfit n (MarketOutcome.ofLp p v)| ≤ B) :
    droPrimalObj4D c S P₀ ε₂ n ≤ droPrimalObj4D c S P₀ ε₁ n := by
  have hne : ((fun Q ↦ ∫ v, dayAheadProfit n (MarketOutcome.ofLp p v) ∂Q) ''
      otAmbiguitySet c S P₀ ε₁).Nonempty :=
    ⟨_, P₀, self_mem_otAmbiguitySet hc hc0 S P₀ hP₀ ε₁, rfl⟩
  exact csInf_le_csInf (bddBelow_integral_dayAheadProfit c S P₀ ε₂ n hB) hne
    (Set.image_mono (otAmbiguitySet_mono_radius c S P₀ hε))

/-- Enlarging the 6D support set makes the worst-case expected lifted profit weakly smaller. -/
theorem droPrimalObj6D_anti_support {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {S₁ S₂ : Set (PiLp p (fun _ : Fin 6 ↦ ℝ))} (hS : S₁ ⊆ S₂)
    {P₀ : Measure (PiLp p (fun _ : Fin 6 ↦ ℝ))} [IsProbabilityMeasure P₀] (hP₀ : P₀ S₁ᶜ = 0)
    (hP₀m : TauCeti.HasFiniteMoment 1 P₀) (ε n : ℝ) :
    droPrimalObj6D p S₂ P₀ ε n ≤ droPrimalObj6D p S₁ P₀ ε n := by
  have hne : ((fun Q ↦ ∫ v, liftedProfit n (WithLp.ofLp v) ∂Q) ''
      ChanceConstrained.wassersteinAmbiguityBall 1 S₁ P₀ ε).Nonempty :=
    ⟨_, P₀, ChanceConstrained.self_mem_wassersteinAmbiguityBall 1 S₁ P₀ ε hP₀, rfl⟩
  exact csInf_le_csInf (bddBelow_integral_liftedProfit S₂ P₀ hP₀m ε n) hne
    (Set.image_mono (ChanceConstrained.wassersteinAmbiguityBall_mono_support 1 P₀ ε hS))

/-- Enlarging the 6D transport budget `ε` makes the worst-case expected lifted profit weakly
smaller (`main.tex:221, 400`). -/
theorem droPrimalObj6D_anti_radius {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (S : Set (PiLp p (fun _ : Fin 6 ↦ ℝ)))
    {P₀ : Measure (PiLp p (fun _ : Fin 6 ↦ ℝ))} [IsProbabilityMeasure P₀] (hP₀ : P₀ Sᶜ = 0)
    (hP₀m : TauCeti.HasFiniteMoment 1 P₀) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (n : ℝ) :
    droPrimalObj6D p S P₀ ε₂ n ≤ droPrimalObj6D p S P₀ ε₁ n := by
  have hne : ((fun Q ↦ ∫ v, liftedProfit n (WithLp.ofLp v) ∂Q) ''
      ChanceConstrained.wassersteinAmbiguityBall 1 S P₀ ε₁).Nonempty :=
    ⟨_, P₀, ChanceConstrained.self_mem_wassersteinAmbiguityBall 1 S P₀ ε₁ hP₀, rfl⟩
  exact csInf_le_csInf (bddBelow_integral_liftedProfit S P₀ hP₀m ε₂ n) hne
    (Set.image_mono (ChanceConstrained.wassersteinAmbiguityBall_mono_radius 1 S P₀ hε))

end PrimalObjectives

/-! ### 2. 4D-6D lifting, projection contraction, support relaxation, and diameter limit -/

section LiftingAndSupport

/-- Coordinate projection `(g, s, r^-, r^+, t^-, t^+) ↦ (g, s, r^-, r^+)` from
`PiLp p (fun _ : Fin 6 ↦ ℝ)` onto `PiLp p (fun _ : Fin 4 ↦ ℝ)`. -/
def project4Lp (p : ℝ≥0∞) (v : PiLp p (fun _ : Fin 6 ↦ ℝ)) : PiLp p (fun _ : Fin 4 ↦ ℝ) :=
  WithLp.toLp p fun c : Fin 4 ↦ WithLp.ofLp v ⟨c.val, by omega⟩

/-- Definitional unfolding of `Papers.arxiv_2510_14328.project4Lp`. -/
theorem project4Lp_def (p : ℝ≥0∞) (v : PiLp p (fun _ : Fin 6 ↦ ℝ)) :
    project4Lp p v = WithLp.toLp p fun c : Fin 4 ↦ WithLp.ofLp v ⟨c.val, by omega⟩ :=
  rfl

/-- Coordinate evaluation of `Papers.arxiv_2510_14328.project4Lp`. -/
@[simp, grind =]
theorem project4Lp_apply (p : ℝ≥0∞) (v : PiLp p (fun _ : Fin 6 ↦ ℝ)) (c : Fin 4) :
    WithLp.ofLp (project4Lp p v) c = WithLp.ofLp v ⟨c.val, by omega⟩ :=
  rfl

/-- `project4Lp p` is a left inverse to `marketLiftLp p ∘ MarketOutcome.ofLp p`. -/
@[simp, grind =]
theorem project4Lp_marketLiftLp (p : ℝ≥0∞) (x : MarketOutcome) :
    project4Lp p (marketLiftLp p x) = x.toLp p := by
  apply (WithLp.equiv p (Fin 4 → ℝ)).injective
  ext c
  fin_cases c <;> simp [project4Lp_def]

/-- Continuity of `project4Lp p`. -/
@[fun_prop]
theorem continuous_project4Lp (p : ℝ≥0∞) : Continuous (project4Lp p) := by
  refine (PiLp.continuous_toLp p _).comp ?_
  rw [continuous_pi_iff]
  intro c
  exact (continuous_apply (⟨c.val, by omega⟩ : Fin 6)).comp (PiLp.continuous_ofLp p _)

/-- Measurability of `project4Lp p`. -/
@[fun_prop]
theorem measurable_project4Lp (p : ℝ≥0∞) : Measurable (project4Lp p) :=
  (continuous_project4Lp p).measurable

/-- The coordinate projection `project4Lp p` is globally `1`-Lipschitz on
`PiLp p (fun _ : Fin 6 ↦ ℝ)` for every `1 ≤ p`. -/
theorem lipschitzWith_project4Lp (p : ℝ≥0∞) [Fact (1 ≤ p)] : LipschitzWith 1 (project4Lp p) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsub : project4Lp p u - project4Lp p v = project4Lp p (u - v) := by
    apply (WithLp.equiv p (Fin 4 → ℝ)).injective
    ext c
    simp
  rw [hsub]
  rcases eq_or_ne p ⊤ with rfl | hp
  · rw [PiLp.norm_eq_ciSup]
    refine ciSup_le fun c ↦ ?_
    simpa [project4Lp_def] using PiLp.norm_apply_le (u - v) ⟨c.val, by omega⟩
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    rw [PiLp.norm_eq_sum hpr, PiLp.norm_eq_sum hpr]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun c _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_
      (one_div_nonneg.mpr hpr.le)
    let ι : Fin 4 → Fin 6 := fun c ↦ ⟨c.val, by omega⟩
    have hinj : Function.Injective ι := fun a b hab ↦ Fin.ext (congrArg (@Fin.val 6) hab)
    calc
      ∑ c : Fin 4, ‖(project4Lp p (u - v)) c‖ ^ p.toReal
          = ∑ c : Fin 4, ‖(u - v) (ι c)‖ ^ p.toReal := rfl
      _ = ∑ k ∈ Finset.univ.image ι, ‖(u - v) k‖ ^ p.toReal :=
            (Finset.sum_image (f := fun k : Fin 6 ↦ ‖(u - v) k‖ ^ p.toReal)
              (fun a _ b _ hab ↦ hinj hab)).symm
      _ ≤ ∑ k : Fin 6, ‖(u - v) k‖ ^ p.toReal :=
            Finset.sum_le_univ_sum_of_nonneg fun k ↦ Real.rpow_nonneg (norm_nonneg _) _

/-- **Bounded-set Lipschitz pushforward bound for Wasserstein distance**: if `f : X → Y` is
`K`-Lipschitz on `A ⊆ X`, measurable, and `μ, ν` are probability measures concentrated on `A`
(`μ Aᶜ = 0`, `ν Aᶜ = 0`), then `W_p(μ.map f, ν.map f) ≤ K * W_p(μ, ν)`. -/
theorem wassersteinEDist_map_le_mul_of_lipschitzOnWith
    {X Y : Type*} [MeasurableSpace X] [PseudoEMetricSpace X] [MeasurableSpace Y]
    [PseudoEMetricSpace Y] {p : ℝ≥0∞} {K : ℝ≥0} {f : X → Y} {A : Set X}
    (hdY : Measurable fun z : Y × Y ↦ edist z.1 z.2) (hf : Measurable f)
    (hLip : LipschitzOnWith K f A) (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : μ Aᶜ = 0) (hν : ν Aᶜ = 0) :
    TauCeti.wassersteinEDist p (μ.map f) (ν.map f) ≤ K * TauCeti.wassersteinEDist p μ ν := by
  have hcoup : ∀ {π : Measure (X × X)}, TauCeti.IsCoupling π μ ν →
      TauCeti.wassersteinEDist p (μ.map f) (ν.map f) ≤
        K * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π := by
    intro π hπ
    have haeA : ∀ᵐ z ∂π, z.1 ∈ A ∧ z.2 ∈ A :=
      (hπ.measurePreserving_fst.quasiMeasurePreserving.ae (ae_iff.mpr hμ)).and
        (hπ.measurePreserving_snd.quasiMeasurePreserving.ae (ae_iff.mpr hν))
    calc
      TauCeti.wassersteinEDist p (μ.map f) (ν.map f)
          ≤ eLpNorm (fun z : Y × Y ↦ edist z.1 z.2) p (π.map (Prod.map f f)) :=
            TauCeti.wassersteinEDist_le (hπ.map hf hf) p
      _ = eLpNorm (fun z : X × X ↦ edist (f z.1) (f z.2)) p π := by
            have hcomp : (fun z : Y × Y ↦ edist z.1 z.2) ∘ Prod.map f f =
                fun z : X × X ↦ edist (f z.1) (f z.2) := rfl
            rw [eLpNorm_map_measure hdY.aestronglyMeasurable (hf.prodMap hf).aemeasurable, hcomp]
      _ ≤ K * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π := by
            have hmeas : Measurable fun z : X × X ↦ edist (f z.1) (f z.2) :=
              hdY.comp (hf.prodMap hf)
            refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (c := K)
              (g := fun z : X × X ↦ edist z.1 z.2) hmeas.aestronglyMeasurable
              (haeA.mono fun z hz ↦ ?_) p
            simpa only [eNorm_eq_self] using hLip hz.1 hz.2
  by_cases hK : K = 0
  · refine (hcoup (TauCeti.isCoupling_prod μ ν)).trans_eq ?_
    simp [hK]
  · by_contra hbound
    have hlt : K * TauCeti.wassersteinEDist p μ ν <
        TauCeti.wassersteinEDist p (μ.map f) (ν.map f) := lt_of_not_ge hbound
    have hsource : TauCeti.wassersteinEDist p μ ν <
        TauCeti.wassersteinEDist p (μ.map f) (ν.map f) / K := by
      refine (ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.coe_ne_zero.2 hK))
        (Or.inl ENNReal.coe_ne_top)).2 ?_
      simpa only [mul_comm] using hlt
    obtain ⟨π, hπ, hπlt⟩ := TauCeti.wassersteinEDist_lt_iff.1 hsource
    have hobj : K * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π <
        TauCeti.wassersteinEDist p (μ.map f) (ν.map f) := by
      simpa only [mul_comm] using ENNReal.mul_lt_of_lt_div hπlt
    exact (not_le_of_gt hobj) (hcoup hπ)

private lemma measurable_marketLiftLp_ofLp (p : ℝ≥0∞) :
    Measurable fun v : PiLp p (fun _ : Fin 4 ↦ ℝ) ↦ marketLiftLp p (MarketOutcome.ofLp p v) := by
  refine Continuous.measurable ?_
  refine (PiLp.continuous_toLp p _).comp ?_
  rw [continuous_pi_iff]
  intro c
  have hcoord : ∀ k : Fin 4, Continuous fun v : PiLp p (fun _ : Fin 4 ↦ ℝ) ↦ WithLp.ofLp v k :=
    fun k ↦ (continuous_apply k).comp (PiLp.continuous_ofLp p _)
  fin_cases c
  · exact hcoord 0
  · exact hcoord 1
  · exact hcoord 2
  · exact hcoord 3
  · exact (hcoord 0).mul (hcoord 2)
  · exact (hcoord 0).mul (hcoord 3)

private lemma measurable_liftedProfit_ofLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℝ) :
    Measurable fun v : PiLp p (fun _ : Fin 6 ↦ ℝ) ↦ liftedProfit n (WithLp.ofLp v) :=
  (lipschitzWith_liftedProfit p n).continuous.measurable

private lemma measurable_dayAheadProfit_ofLp (p : ℝ≥0∞) (n : ℝ) :
    Measurable fun v : PiLp p (fun _ : Fin 4 ↦ ℝ) ↦ dayAheadProfit n (MarketOutcome.ofLp p v) := by
  refine Continuous.measurable ?_
  have hcoord : ∀ k : Fin 4, Continuous fun v : PiLp p (fun _ : Fin 4 ↦ ℝ) ↦ WithLp.ofLp v k :=
    fun k ↦ (continuous_apply k).comp (PiLp.continuous_ofLp p _)
  have h1 : Continuous fun v : PiLp p (fun _ : Fin 4 ↦ ℝ) ↦ n * WithLp.ofLp v 1 :=
    continuous_const.mul (hcoord 1)
  have h2 : Continuous fun v : PiLp p (fun _ : Fin 4 ↦ ℝ) ↦
      max (WithLp.ofLp v 0 - n) 0 * WithLp.ofLp v 2 :=
    ((hcoord 0).sub continuous_const |>.max continuous_const).mul (hcoord 2)
  have h3 : Continuous fun v : PiLp p (fun _ : Fin 4 ↦ ℝ) ↦
      max (n - WithLp.ofLp v 0) 0 * WithLp.ofLp v 3 :=
    (continuous_const.sub (hcoord 0) |>.max continuous_const).mul (hcoord 3)
  simp only [dayAheadProfit_apply, MarketOutcome.ofLp_g, MarketOutcome.ofLp_s,
    MarketOutcome.ofLp_rMinus, MarketOutcome.ofLp_rPlus]
  exact (h1.add h2).sub h3

/-- Lifting probability measures from a bounded 4D box `|g| ≤ B_g`, `|r^-| ≤ B_r`, `|r^+| ≤ B_r`
maps the 1-Wasserstein ball around `P₀` into the 6D 1-Wasserstein ball around `P₀.map lift` with
budget scaled by the bounded-box Lipschitz constant `1 + 2 * B_g + 2 * B_r` (`main.tex:352`). -/
theorem map_marketLiftLp_mem_wassersteinAmbiguityBall_of_box
    (Bg Br : ℝ) (hBg : 0 ≤ Bg) (hBr : 0 ≤ Br)
    {S₄ : Set (PiLp 1 (fun _ : Fin 4 ↦ ℝ))}
    (hS₄ : S₄ ⊆ {v : PiLp 1 (fun _ : Fin 4 ↦ ℝ) |
      |(MarketOutcome.ofLp 1 v).g| ≤ Bg ∧
      |(MarketOutcome.ofLp 1 v).rMinus| ≤ Br ∧
      |(MarketOutcome.ofLp 1 v).rPlus| ≤ Br})
    {S₆ : Set (PiLp 1 (fun _ : Fin 6 ↦ ℝ))} (hS₆m : MeasurableSet S₆)
    (hS₆ : (fun v ↦ marketLiftLp 1 (MarketOutcome.ofLp 1 v)) '' S₄ ⊆ S₆)
    {P₀ Q : Measure (PiLp 1 (fun _ : Fin 4 ↦ ℝ))} [IsProbabilityMeasure P₀] (hP₀ : P₀ S₄ᶜ = 0)
    {ε : ℝ} (hQ : Q ∈ ChanceConstrained.wassersteinAmbiguityBall 1 S₄ P₀ ε) :
    Q.map (fun v ↦ marketLiftLp 1 (MarketOutcome.ofLp 1 v)) ∈
      ChanceConstrained.wassersteinAmbiguityBall 1 S₆
        (P₀.map (fun v ↦ marketLiftLp 1 (MarketOutcome.ofLp 1 v)))
        ((1 + 2 * Bg + 2 * Br) * ε) := by
  let lift : PiLp 1 (fun _ : Fin 4 ↦ ℝ) → PiLp 1 (fun _ : Fin 6 ↦ ℝ) :=
    fun v ↦ marketLiftLp 1 (MarketOutcome.ofLp 1 v)
  let box : Set (PiLp 1 (fun _ : Fin 4 ↦ ℝ)) := {v |
    |(MarketOutcome.ofLp 1 v).g| ≤ Bg ∧
    |(MarketOutcome.ofLp 1 v).rMinus| ≤ Br ∧
    |(MarketOutcome.ofLp 1 v).rPlus| ≤ Br}
  have : IsProbabilityMeasure Q := hQ.1
  have hmeas : Measurable lift := measurable_marketLiftLp_ofLp 1
  have hQ_prob : IsProbabilityMeasure (Q.map lift) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr ‹IsProbabilityMeasure Q›
  have hQ_supp : (Q.map lift) S₆ᶜ = 0 := by
    rw [Measure.map_apply hmeas hS₆m.compl]
    have hpre : lift ⁻¹' S₆ᶜ ⊆ S₄ᶜ := by
      intro v hv hv4
      exact hv (hS₆ ⟨v, hv4, rfl⟩)
    exact measure_mono_null hpre hQ.2.1
  have hQ_box : Q boxᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr hS₄) hQ.2.1
  have hP₀_box : P₀ boxᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr hS₄) hP₀
  have hW_le := wassersteinEDist_map_le_mul_of_lipschitzOnWith (p := 1) measurable_edist hmeas
    (lipschitzOnWith_marketLiftLp_of_box Bg Br hBg hBr) Q P₀ hQ_box hP₀_box
  let K : ℝ≥0 := ⟨1 + 2 * Bg + 2 * Br, by positivity⟩
  have hW_ball : TauCeti.wassersteinEDist 1 (Q.map lift) (P₀.map lift) ≤
      ENNReal.ofReal ((1 + 2 * Bg + 2 * Br) * ε) := by
    calc
      TauCeti.wassersteinEDist 1 (Q.map lift) (P₀.map lift)
          ≤ (K : ℝ≥0∞) * TauCeti.wassersteinEDist 1 Q P₀ := hW_le
      _ ≤ (K : ℝ≥0∞) * ENNReal.ofReal ε := by gcongr; exact hQ.2.2
      _ = ENNReal.ofReal (K : ℝ) * ENNReal.ofReal ε := by rw [ENNReal.ofReal_coe_nnreal]
      _ = ENNReal.ofReal ((1 + 2 * Bg + 2 * Br) * ε) := by
            rw [← ENNReal.ofReal_mul K.coe_nonneg]
            rfl
  exact ⟨hQ_prob, hQ_supp, hW_ball⟩

private lemma hasFiniteMoment_map_marketLiftLp_of_box (Bg Br : ℝ) (hBg : 0 ≤ Bg) (hBr : 0 ≤ Br)
    {S₄ : Set (PiLp 1 (fun _ : Fin 4 ↦ ℝ))}
    (hS₄ : S₄ ⊆ {v : PiLp 1 (fun _ : Fin 4 ↦ ℝ) |
      |(MarketOutcome.ofLp 1 v).g| ≤ Bg ∧
      |(MarketOutcome.ofLp 1 v).rMinus| ≤ Br ∧
      |(MarketOutcome.ofLp 1 v).rPlus| ≤ Br})
    {P₀ : Measure (PiLp 1 (fun _ : Fin 4 ↦ ℝ))} [IsProbabilityMeasure P₀] (hP₀ : P₀ S₄ᶜ = 0)
    (hP₀m : TauCeti.HasFiniteMoment 1 P₀) :
    TauCeti.HasFiniteMoment 1 (P₀.map fun v ↦ marketLiftLp 1 (MarketOutcome.ofLp 1 v)) := by
  let lift : PiLp 1 (fun _ : Fin 4 ↦ ℝ) → PiLp 1 (fun _ : Fin 6 ↦ ℝ) :=
    fun v ↦ marketLiftLp 1 (MarketOutcome.ofLp 1 v)
  let box : Set (PiLp 1 (fun _ : Fin 4 ↦ ℝ)) := {v |
    |(MarketOutcome.ofLp 1 v).g| ≤ Bg ∧
    |(MarketOutcome.ofLp 1 v).rMinus| ≤ Br ∧
    |(MarketOutcome.ofLp 1 v).rPlus| ≤ Br}
  have hmeas : Measurable lift := measurable_marketLiftLp_ofLp 1
  have : IsProbabilityMeasure (P₀.map lift) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : PiLp 1 (fun _ : Fin 6 ↦ ℝ)))
    measurable_edist_right.aestronglyMeasurable,
    memLp_map_measure_iff measurable_edist_right.aestronglyMeasurable hmeas.aemeasurable]
  have h0_mem : (0 : PiLp 1 (fun _ : Fin 4 ↦ ℝ)) ∈ box := by
    simp [box, hBg, hBr]
  have hl0 : lift 0 = 0 := by
    apply (WithLp.equiv 1 (Fin 6 → ℝ)).injective
    ext k
    fin_cases k <;> simp [lift, marketLiftLp_def, marketLiftVec_def]
  have hP₀_box : P₀ boxᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr hS₄) hP₀
  have hmem0 : MemLp (fun v : PiLp 1 (fun _ : Fin 4 ↦ ℝ) ↦ edist (0 : PiLp 1 _) v) 1 P₀ :=
    hP₀m.memLp measurable_edist_right.aestronglyMeasurable
  have hdist_meas : AEStronglyMeasurable (fun v ↦ edist (0 : PiLp 1 _) (lift v)) P₀ :=
    (measurable_edist_right.comp hmeas).aestronglyMeasurable
  let K : ℝ≥0 := ⟨1 + 2 * Bg + 2 * Br, by positivity⟩
  have hlip := lipschitzOnWith_marketLiftLp_of_box Bg Br hBg hBr
  refine hmem0.of_eNorm_le_mul (c := K) hdist_meas ?_
  filter_upwards [ae_iff.mpr hP₀_box] with v hv
  rw [eNorm_eq_self, eNorm_eq_self, ← hl0]
  exact hlip h0_mem hv

/-- **Box lifting inequality from 4D to 6D (`main.tex:352`)**: on any bounded 4D box satisfying
`r^- ≤ r^+`, the 6D worst-case expected profit on any measurable superset `S₆ ⊇ lift '' S₄` with
radius `(1 + 2 * B_g + 2 * B_r) * ε` is a conservative lower bound for the 4D worst-case
expected profit at radius `ε`. -/
theorem droPrimalObj6D_le_droPrimalObj4D_of_box
    (Bg Br : ℝ) (hBg : 0 ≤ Bg) (hBr : 0 ≤ Br)
    {S₄ : Set (PiLp 1 (fun _ : Fin 4 ↦ ℝ))}
    (hS₄ : S₄ ⊆ {v : PiLp 1 (fun _ : Fin 4 ↦ ℝ) |
      |(MarketOutcome.ofLp 1 v).g| ≤ Bg ∧
      |(MarketOutcome.ofLp 1 v).rMinus| ≤ Br ∧
      |(MarketOutcome.ofLp 1 v).rPlus| ≤ Br})
    (hr : ∀ v ∈ S₄, (MarketOutcome.ofLp 1 v).rMinus ≤ (MarketOutcome.ofLp 1 v).rPlus)
    {S₆ : Set (PiLp 1 (fun _ : Fin 6 ↦ ℝ))} (hS₆m : MeasurableSet S₆)
    (hS₆ : (fun v ↦ marketLiftLp 1 (MarketOutcome.ofLp 1 v)) '' S₄ ⊆ S₆)
    {P₀ : Measure (PiLp 1 (fun _ : Fin 4 ↦ ℝ))} [IsProbabilityMeasure P₀] (hP₀ : P₀ S₄ᶜ = 0)
    (hP₀m : TauCeti.HasFiniteMoment 1 P₀) (ε n : ℝ) :
    droPrimalObj6D 1 S₆ (P₀.map fun v ↦ marketLiftLp 1 (MarketOutcome.ofLp 1 v))
        ((1 + 2 * Bg + 2 * Br) * ε) n ≤
      droPrimalObj4D (fun z ↦ edist z.1 z.2) S₄ P₀ ε n := by
  let lift : PiLp 1 (fun _ : Fin 4 ↦ ℝ) → PiLp 1 (fun _ : Fin 6 ↦ ℝ) :=
    fun v ↦ marketLiftLp 1 (MarketOutcome.ofLp 1 v)
  have hmeas_lift : Measurable lift := measurable_marketLiftLp_ofLp 1
  have : IsProbabilityMeasure (P₀.map lift) :=
    (Measure.isProbabilityMeasure_map_iff hmeas_lift.aemeasurable).mpr inferInstance
  have hP₀m6 : TauCeti.HasFiniteMoment 1 (P₀.map lift) :=
    hasFiniteMoment_map_marketLiftLp_of_box Bg Br hBg hBr hS₄ hP₀ hP₀m
  have hbdd6 : BddBelow ((fun Q' ↦ ∫ u, liftedProfit n (WithLp.ofLp u) ∂Q') ''
      ChanceConstrained.wassersteinAmbiguityBall 1 S₆ (P₀.map lift)
        ((1 + 2 * Bg + 2 * Br) * ε)) :=
    bddBelow_integral_liftedProfit S₆ (P₀.map lift) hP₀m6 ((1 + 2 * Bg + 2 * Br) * ε) n
  have hne4 : ((fun Q ↦ ∫ v, dayAheadProfit n (MarketOutcome.ofLp 1 v) ∂Q) ''
      otAmbiguitySet (fun z : PiLp 1 (fun _ : Fin 4 ↦ ℝ) × PiLp 1 (fun _ : Fin 4 ↦ ℝ) ↦
        edist z.1 z.2) S₄ P₀ ε).Nonempty :=
    ⟨_, P₀, self_mem_otAmbiguitySet measurable_edist edist_self S₄ P₀ hP₀ ε, rfl⟩
  rw [droPrimalObj6D_def, droPrimalObj4D_def]
  refine csInf_le_csInf hbdd6 hne4 ?_
  rintro _ ⟨Q, hQ, rfl⟩
  rw [otAmbiguitySet_edist_eq_wasserstein] at hQ
  have hQ6 : Q.map lift ∈ ChanceConstrained.wassersteinAmbiguityBall 1 S₆ (P₀.map lift)
      ((1 + 2 * Bg + 2 * Br) * ε) :=
    map_marketLiftLp_mem_wassersteinAmbiguityBall_of_box Bg Br hBg hBr hS₄ hS₆m hS₆ hP₀ hQ
  refine ⟨Q.map lift, hQ6, ?_⟩
  dsimp only
  rw [integral_map hmeas_lift.aemeasurable (measurable_liftedProfit_ofLp 1 n).aestronglyMeasurable]
  refine integral_congr_ae ((ae_iff.mpr hQ.2.1).mono fun v hv ↦ ?_)
  dsimp only [lift]
  rw [ofLp_marketLiftLp, liftedProfit_marketLiftVec_eq n (hr v hv)]

/-- **Exact 6D-to-4D projection bound**: whenever the 6D support `S₆` lies inside the exact lifted
image `(marketLiftLp p ∘ MarketOutcome.ofLp p) '' S₄` with `r^- ≤ r^+`, pushing measures back via
`project4Lp p` yields `droPrimalObj4D ≤ droPrimalObj6D` at the same budget `ε`. -/
theorem droPrimalObj4D_le_droPrimalObj6D_of_liftedImage {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {S₄ : Set (PiLp p (fun _ : Fin 4 ↦ ℝ))} (hS₄m : MeasurableSet S₄)
    (hr : ∀ v ∈ S₄, (MarketOutcome.ofLp p v).rMinus ≤ (MarketOutcome.ofLp p v).rPlus)
    {S₆ : Set (PiLp p (fun _ : Fin 6 ↦ ℝ))}
    (hS₆ : S₆ ⊆ (fun v ↦ marketLiftLp p (MarketOutcome.ofLp p v)) '' S₄)
    {P₀ : Measure (PiLp p (fun _ : Fin 4 ↦ ℝ))} [IsProbabilityMeasure P₀]
    (hP₀S₆ : (P₀.map fun v ↦ marketLiftLp p (MarketOutcome.ofLp p v)) S₆ᶜ = 0)
    (ε n : ℝ) {B : ℝ} (hB : ∀ v ∈ S₄, |dayAheadProfit n (MarketOutcome.ofLp p v)| ≤ B) :
    droPrimalObj4D (fun z ↦ edist z.1 z.2) S₄ P₀ ε n ≤
      droPrimalObj6D p S₆ (P₀.map fun v ↦ marketLiftLp p (MarketOutcome.ofLp p v)) ε n := by
  let lift : PiLp p (fun _ : Fin 4 ↦ ℝ) → PiLp p (fun _ : Fin 6 ↦ ℝ) :=
    fun v ↦ marketLiftLp p (MarketOutcome.ofLp p v)
  have hmeas_lift : Measurable lift := measurable_marketLiftLp_ofLp p
  have hmeas_proj : Measurable (project4Lp p) := measurable_project4Lp p
  have : IsProbabilityMeasure (P₀.map lift) :=
    (Measure.isProbabilityMeasure_map_iff hmeas_lift.aemeasurable).mpr inferInstance
  have hbdd4 : BddBelow ((fun Q ↦ ∫ v, dayAheadProfit n (MarketOutcome.ofLp p v) ∂Q) ''
      otAmbiguitySet (fun z : PiLp p (fun _ : Fin 4 ↦ ℝ) × PiLp p (fun _ : Fin 4 ↦ ℝ) ↦
        edist z.1 z.2) S₄ P₀ ε) :=
    bddBelow_integral_dayAheadProfit (fun z ↦ edist z.1 z.2) S₄ P₀ ε n hB
  have hne6 : ((fun Q' ↦ ∫ u, liftedProfit n (WithLp.ofLp u) ∂Q') ''
      ChanceConstrained.wassersteinAmbiguityBall 1 S₆ (P₀.map lift) ε).Nonempty :=
    ⟨_, P₀.map lift,
      ChanceConstrained.self_mem_wassersteinAmbiguityBall 1 S₆ (P₀.map lift) ε hP₀S₆, rfl⟩
  rw [droPrimalObj4D_def, droPrimalObj6D_def]
  refine csInf_le_csInf hbdd4 hne6 ?_
  rintro _ ⟨Q', hQ', rfl⟩
  have : IsProbabilityMeasure Q' := hQ'.1
  let Q₄ : Measure (PiLp p (fun _ : Fin 4 ↦ ℝ)) := Q'.map (project4Lp p)
  have hQ₄_prob : IsProbabilityMeasure Q₄ :=
    (Measure.isProbabilityMeasure_map_iff hmeas_proj.aemeasurable).mpr inferInstance
  have hproj_comp : project4Lp p ∘ lift = id := by
    funext v
    change project4Lp p (marketLiftLp p (MarketOutcome.ofLp p v)) = v
    rw [project4Lp_marketLiftLp, MarketOutcome.toLp_ofLp]
  have hP₀_map : (P₀.map lift).map (project4Lp p) = P₀ := by
    rw [Measure.map_map hmeas_proj hmeas_lift, hproj_comp, Measure.map_id]
  have hW_le : TauCeti.wassersteinEDist 1 Q₄ P₀ ≤ ENNReal.ofReal ε := by
    calc
      TauCeti.wassersteinEDist 1 Q₄ P₀
          = TauCeti.wassersteinEDist 1 (Q'.map (project4Lp p)) ((P₀.map lift).map (project4Lp p)) :=
            by rw [hP₀_map]
      _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) * TauCeti.wassersteinEDist 1 Q' (P₀.map lift) :=
            wassersteinEDist_map_le_mul_of_lipschitzOnWith (A := Set.univ) measurable_edist
              hmeas_proj (lipschitzWith_project4Lp p).lipschitzOnWith Q' (P₀.map lift)
              (by simp) (by simp)
      _ = TauCeti.wassersteinEDist 1 Q' (P₀.map lift) := by simp
      _ ≤ ENNReal.ofReal ε := hQ'.2.2
  have hQ₄_supp : Q₄ S₄ᶜ = 0 := by
    rw [Measure.map_apply hmeas_proj hS₄m.compl]
    have hpre : project4Lp p ⁻¹' S₄ᶜ ⊆ S₆ᶜ := by
      intro u hu hu6
      rcases hS₆ hu6 with ⟨v, hv, rfl⟩
      exact hu (by simpa [lift] using hv)
    exact measure_mono_null hpre hQ'.2.1
  have hQ₄_mem : Q₄ ∈ otAmbiguitySet
      (fun z : PiLp p (fun _ : Fin 4 ↦ ℝ) × PiLp p (fun _ : Fin 4 ↦ ℝ) ↦ edist z.1 z.2)
      S₄ P₀ ε := by
    rw [otAmbiguitySet_edist_eq_wasserstein]
    exact ⟨hQ₄_prob, hQ₄_supp, hW_le⟩
  refine ⟨Q₄, hQ₄_mem, ?_⟩
  dsimp only
  rw [integral_map hmeas_proj.aemeasurable
    (measurable_dayAheadProfit_ofLp p n).aestronglyMeasurable]
  refine integral_congr_ae ((ae_iff.mpr hQ'.2.1).mono fun u hu ↦ ?_)
  rcases hS₆ hu with ⟨v, hv, rfl⟩
  change dayAheadProfit n (MarketOutcome.ofLp p (project4Lp p (lift v))) =
    liftedProfit n (WithLp.ofLp (lift v))
  have hproj_v : project4Lp p (lift v) = v := by
    change project4Lp p (marketLiftLp p (MarketOutcome.ofLp p v)) = v
    rw [project4Lp_marketLiftLp, MarketOutcome.toLp_ofLp]
  rw [hproj_v]
  dsimp only [lift]
  rw [ofLp_marketLiftLp, liftedProfit_marketLiftVec_eq n (hr v hv)]

/-- **Conservative relaxation of 6D support to the calibrated box polyhedron (`main.tex:352`)**:
relaxing any exact lifted support `S_exact ⊆ WithLp.toLp p '' calibratedSupport6D lo hi` to the
full box polyhedron yields a conservative lower bound on worst-case expected profit. -/
theorem droPrimalObj6D_calibratedSupport_le_of_lift_subset {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {lo hi : Fin 6 → ℝ} {S_exact : Set (PiLp p (fun _ : Fin 6 ↦ ℝ))}
    (hS : S_exact ⊆ WithLp.toLp p '' calibratedSupport6D lo hi)
    {P₀ : Measure (PiLp p (fun _ : Fin 6 ↦ ℝ))} [IsProbabilityMeasure P₀]
    (hP₀ : P₀ S_exactᶜ = 0) (hP₀m : TauCeti.HasFiniteMoment 1 P₀) (ε n : ℝ) :
    droPrimalObj6D p (WithLp.toLp p '' calibratedSupport6D lo hi) P₀ ε n ≤
      droPrimalObj6D p S_exact P₀ ε n :=
  droPrimalObj6D_anti_support hS hP₀ hP₀m ε n

/-- **Diameter worst-case robust optimization limit in 6D (`main.tex:226, 453`)**: once the
transport radius `ε` bounds the `edist`-diameter of a nonempty support `S`, `droPrimalObj6D`
reduces to the deterministic robust worst-case profit `sInf ((liftedProfit n ∘ ofLp) '' S)`. -/
theorem droPrimalObj6D_eq_sInf_of_diam_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {S : Set (PiLp p (fun _ : Fin 6 ↦ ℝ))} {P₀ : Measure (PiLp p (fun _ : Fin 6 ↦ ℝ))}
    [IsProbabilityMeasure P₀] (hP₀ : P₀ Sᶜ = 0) (hP₀m : TauCeti.HasFiniteMoment 1 P₀)
    (hS : S.Nonempty) {ε : ℝ} (hdiam : ∀ x ∈ S, ∀ y ∈ S, edist x y ≤ ENNReal.ofReal ε)
    (n : ℝ) :
    droPrimalObj6D p S P₀ ε n = sInf ((fun v ↦ liftedProfit n (WithLp.ofLp v)) '' S) := by
  rw [droPrimalObj6D_eq_otAmbiguitySet]
  have hbdd : BddBelow ((fun v ↦ liftedProfit n (WithLp.ofLp v)) '' S) := by
    obtain ⟨m, hm⟩ := bddBelow_integral_liftedProfit S P₀ hP₀m ε n
    refine ⟨m, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    have hdir : Measure.dirac v ∈
        ChanceConstrained.wassersteinAmbiguityBall 1 S P₀ ε := by
      rw [← otAmbiguitySet_edist_eq_wasserstein]
      exact Optimization.dirac_mem_transportAmbiguityBall_of_diam_le hP₀ hv
        fun x hx ↦ hdiam x hx v hv
    simpa [integral_dirac] using hm ⟨Measure.dirac v, hdir, rfl⟩
  refine Optimization.sInf_integral_transportAmbiguityBall_eq_of_diam_le hP₀ hS hdiam hbdd ?_
  intro Q hQ
  rw [Optimization.transportAmbiguityBall_edist_eq_wassersteinAmbiguityBall] at hQ
  exact integrable_liftedProfit_of_mem_ball hP₀m n hQ

end LiftingAndSupport

end Papers.arxiv_2510_14328
