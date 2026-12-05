module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Savin, Elena Ambrosovskaya, Dmitry
   Romaev, Anton Proskurnikov, "Assessing Linear Control Strategies for Zero-Speed Fin Roll
   Damping", arXiv:2507.05867 (v1), https://arxiv.org/abs/2507.05867v1, DOI:
   https://doi.org/10.1016/j.ifacol.2025.11.729. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_05867.Defs
public import Papers.arxiv_2507_05867.IncrementalStability

/-!
# Tuned Experimental Gain Verification and Polyharmonic Wave Entrainment

This module formalizes Section 4.3 (Fig. 8–9) and the Section 4 ($N = 10$ polyharmonic wave)
experimental stability verification of Savin, Ambrosovskaya, Romaev, and Proskurnikov, *Assessing
Linear Control Strategies for Zero-Speed Fin Roll Damping* (`arXiv:2507.05867v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2507_05867.re_rollNegFreqResp_nonneg_of_coeff_nonneg`,
  `Papers.arxiv_2507_05867.mem_feasibleRollGainSet_of_coeff_nonneg`,
  `Papers.arxiv_2507_05867.tendsto_rollNegFreqResp_atTop_zero`:
  sufficient right-half-plane Nyquist criterion and high-frequency loop closure at the origin.
* `Papers.arxiv_2507_05867.tunedGains_feasible_modelRollParams`,
  `Papers.arxiv_2507_05867.tunedGains_feasible_identifiedRollParams`:
  frequency-domain feasibility verification of the tuned experimental gains
  $(k_p, k_d, c) = (2.3, 15.1, 0.14)$ for both the benchmark digital-twin model and the
  least-squares identified roll parameters.
* `Papers.arxiv_2507_05867.tuned_navis_roll_stabilizer_incrementally_stable`:
  end-to-end incremental stability, differential and integrated Lyapunov decay, supremum ISS,
  origin convergence, and periodic entrainment for both Table 2 parameter sets.
* `Papers.arxiv_2507_05867.tuned_navis_polyharmonic_wave_entrainment_witness`,
  `Papers.arxiv_2507_05867.navis_closedLoop_nonvacuity_witness`:
  concrete $10$-harmonic polyharmonic wave entrainment witness and joint non-vacuity certificate
  for the Navis JSC testbench vessel.

## Source correspondence

* Section 4.3, Fig. 8: `re_rollNegFreqResp_nonneg_of_coeff_nonneg`,
  `mem_feasibleRollGainSet_of_coeff_nonneg`, `tendsto_rollNegFreqResp_atTop_zero`,
  `tunedGains_feasible_modelRollParams`, `tunedGains_feasible_identifiedRollParams`.
* Section 4.3, Fig. 8–9:
  `tuned_navis_roll_stabilizer_incrementally_stable`, `navis_closedLoop_nonvacuity_witness`.
* Section 4 (`main_LONG.tex`, line 391, $N = 10$ polyharmonic wave model):
  `tuned_navis_polyharmonic_wave_entrainment_witness`.
-/

public section

namespace Papers.arxiv_2507_05867

open Dynamics PaperLib.Dynamics Filter Matrix Set Topology

/-! ## Right-Half-Plane Nyquist Criterion and Loop Closure -/

/-- Sufficient coefficient condition ensuring that the negated frequency response lies in the
closed right half-plane, $\mathrm{Re}\,\tilde W(j\omega) \ge 0$, for all $\omega \in \mathbb{R}$. -/
theorem re_rollNegFreqResp_nonneg_of_coeff_nonneg {ω₀ n_θ c k_p k_d : ℝ}
    (hc : 0 < c)
    (hhi : k_p ≤ k_d * (c + 2 * n_θ))
    (hlo : k_d * c * ω₀ ^ 2 ≤ k_p * (ω₀ ^ 2 + 2 * c * n_θ)) :
    ∀ ω : ℝ, 0 ≤ (rollNegFreqResp ω₀ n_θ c k_p k_d ω).re := by
  intro ω
  rw [re_rollNegFreqResp_eq]
  have h1 : 0 ≤ k_d * (c + 2 * n_θ) - k_p := sub_nonneg.mpr hhi
  have h2 : 0 ≤ k_p * (ω₀ ^ 2 + 2 * c * n_θ) - k_d * c * ω₀ ^ 2 := sub_nonneg.mpr hlo
  have hnum : 0 ≤ ω ^ 2 * ((k_d * (c + 2 * n_θ) - k_p) * ω ^ 2 +
      (k_p * (ω₀ ^ 2 + 2 * c * n_θ) - k_d * c * ω₀ ^ 2)) := by positivity
  have hc_pos : 0 < c ^ 2 + ω ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hc) (sq_nonneg ω)
  have hden : 0 ≤ (c ^ 2 + ω ^ 2) * ((ω₀ ^ 2 - ω ^ 2) ^ 2 + 4 * n_θ ^ 2 * ω ^ 2) :=
    mul_nonneg hc_pos.le (by positivity)
  exact div_nonneg hnum hden

/-- Under the right-half-plane Nyquist coefficient inequalities and $k_f > 0$, the PD gain pair
$(k_p, k_d)$ belongs to `feasibleRollGainSet ω₀ n_θ c k_f`. -/
theorem mem_feasibleRollGainSet_of_coeff_nonneg {ω₀ n_θ c k_f k_p k_d : ℝ}
    (hc : 0 < c) (hk : 0 < k_f)
    (hhi : k_p ≤ k_d * (c + 2 * n_θ))
    (hlo : k_d * c * ω₀ ^ 2 ≤ k_p * (ω₀ ^ 2 + 2 * c * n_θ)) :
    (k_p, k_d) ∈ feasibleRollGainSet ω₀ n_θ c k_f := by
  rw [mem_feasibleRollGainSet_iff]
  intro ω
  have hre := re_rollNegFreqResp_nonneg_of_coeff_nonneg hc hhi hlo ω
  have hinv : 0 < 1 / k_f := one_div_pos.mpr hk
  linarith

/-- High-frequency loop closure: $\tilde W(j\omega) \to 0$ as $\omega \to +\infty$ for
$\omega_0, n_\theta, c > 0$. -/
theorem tendsto_rollNegFreqResp_atTop_zero {ω₀ n_θ c : ℝ}
    (hω₀ : 0 < ω₀) (hn : 0 < n_θ) (hc : 0 < c) (k_p k_d : ℝ) :
    Filter.Tendsto (rollNegFreqResp ω₀ n_θ c k_p k_d) Filter.atTop (nhds 0) := by
  have heq : rollNegFreqResp ω₀ n_θ c k_p k_d =
      fun ω => -Matrix.sisoFreqResp (rollLureA ω₀ n_θ c k_p k_d) rollLureB
        (rollLureC c k_p k_d) ω := by
    funext ω
    rw [sisoFreqResp_rollLure_eq_neg_rollNegFreqResp hω₀ hn hc, neg_neg]
  rw [heq]
  simpa only [neg_zero] using
    (Matrix.tendsto_sisoFreqResp_atTop_zero (rollLureA ω₀ n_θ c k_p k_d) rollLureB
      (rollLureC c k_p k_d)).neg

/-! ## Tuned Experimental Gain Verification -/

private lemma tunedC_pos : 0 < tunedC := by
  rw [tunedC_def]; norm_num

private lemma dampingRate_pos_of_pos {p : RollModelParams} (hω : 0 < p.ω₀) (hν : 0 < p.ν_θ) :
    0 < p.dampingRate := by
  rw [RollModelParams.dampingRate_def]; exact mul_pos hν hω

private lemma maxTorqueSlope_navis_pos {k₀₂ : ℝ} (hk : 0 < k₀₂) :
    0 < maxTorqueSlope k₀₂ navisShipParticulars.finMaxRateRad := by
  rw [maxTorqueSlope_def]
  have hrate := navisShipParticulars_finMaxRateRad_pos
  positivity

/-- For the benchmark digital-twin roll parameters `modelRollParams`, the tuned experimental gains
$(k_p, k_d, c) = (2.3, 15.1, 0.14)$ keep $\mathrm{Re}\,\tilde W(j\omega) \ge 0$ for all
$\omega \in \mathbb{R}$ and lie in the feasible incremental-stability gain set. -/
theorem tunedGains_feasible_modelRollParams :
    (∀ ω : ℝ, 0 ≤ (rollNegFreqResp modelRollParams.ω₀ modelRollParams.dampingRate
        tunedC tunedKp tunedKd ω).re) ∧
      (tunedKp, tunedKd) ∈ feasibleRollGainSet modelRollParams.ω₀
        modelRollParams.dampingRate tunedC
        (maxTorqueSlope modelRollParams.k₀₂ navisShipParticulars.finMaxRateRad) := by
  have hhi : tunedKp ≤ tunedKd * (tunedC + 2 * modelRollParams.dampingRate) := by
    have hω : modelRollParams.ω₀ = 0.698 := rfl
    have hν : modelRollParams.ν_θ = 0.073 := rfl
    rw [tunedKp_def, tunedKd_def, tunedC_def, RollModelParams.dampingRate_def, hω, hν]; norm_num
  have hlo : tunedKd * tunedC * modelRollParams.ω₀ ^ 2 ≤
      tunedKp * (modelRollParams.ω₀ ^ 2 + 2 * tunedC * modelRollParams.dampingRate) := by
    have hω : modelRollParams.ω₀ = 0.698 := rfl
    have hν : modelRollParams.ν_θ = 0.073 := rfl
    rw [tunedKp_def, tunedKd_def, tunedC_def, RollModelParams.dampingRate_def, hω, hν]; norm_num
  have hkf : 0 < maxTorqueSlope modelRollParams.k₀₂ navisShipParticulars.finMaxRateRad :=
    maxTorqueSlope_navis_pos modelRollParams_pos.2.2
  exact ⟨re_rollNegFreqResp_nonneg_of_coeff_nonneg tunedC_pos hhi hlo,
    mem_feasibleRollGainSet_of_coeff_nonneg tunedC_pos hkf hhi hlo⟩

/-- For the least-squares identified roll parameters `identifiedRollParams`, the tuned experimental
gains $(k_p, k_d, c) = (2.3, 15.1, 0.14)$ keep $\mathrm{Re}\,\tilde W(j\omega) \ge 0$ for all
$\omega \in \mathbb{R}$ and lie in the feasible incremental-stability gain set. -/
theorem tunedGains_feasible_identifiedRollParams :
    (∀ ω : ℝ, 0 ≤ (rollNegFreqResp identifiedRollParams.ω₀ identifiedRollParams.dampingRate
        tunedC tunedKp tunedKd ω).re) ∧
      (tunedKp, tunedKd) ∈ feasibleRollGainSet identifiedRollParams.ω₀
        identifiedRollParams.dampingRate tunedC
        (maxTorqueSlope identifiedRollParams.k₀₂ navisShipParticulars.finMaxRateRad) := by
  have hhi : tunedKp ≤ tunedKd * (tunedC + 2 * identifiedRollParams.dampingRate) := by
    have hω : identifiedRollParams.ω₀ = 0.729 := rfl
    have hν : identifiedRollParams.ν_θ = 0.060 := rfl
    rw [tunedKp_def, tunedKd_def, tunedC_def, RollModelParams.dampingRate_def, hω, hν]; norm_num
  have hlo : tunedKd * tunedC * identifiedRollParams.ω₀ ^ 2 ≤
      tunedKp * (identifiedRollParams.ω₀ ^ 2 + 2 * tunedC * identifiedRollParams.dampingRate) := by
    have hω : identifiedRollParams.ω₀ = 0.729 := rfl
    have hν : identifiedRollParams.ν_θ = 0.060 := rfl
    rw [tunedKp_def, tunedKd_def, tunedC_def, RollModelParams.dampingRate_def, hω, hν]; norm_num
  have hkf : 0 < maxTorqueSlope identifiedRollParams.k₀₂ navisShipParticulars.finMaxRateRad :=
    maxTorqueSlope_navis_pos identifiedRollParams_pos.2.2
  exact ⟨re_rollNegFreqResp_nonneg_of_coeff_nonneg tunedC_pos hhi hlo,
    mem_feasibleRollGainSet_of_coeff_nonneg tunedC_pos hkf hhi hlo⟩

/-! ## End-to-End Incremental Stability for the Tuned Navis Roll Stabilizer -/

/-- **End-to-end incremental stability of the tuned Navis JSC roll stabilizer**: for both the
benchmark digital-twin roll parameters `modelRollParams` and the least-squares identified
parameters `identifiedRollParams`, the closed-loop Lur'e system with gains
$(k_p, k_d, c) = (2.3, 15.1, 0.14)$ and saturated zero-speed drag torque is Hurwitz-stable,
slope-restricted with $k_f > 0$, strictly satisfies the frequency-domain circle inequality, and
enjoys quadratic Lyapunov decay, supremum ISS, exponential origin convergence, and unique
periodic entrainment. -/
theorem tuned_navis_roll_stabilizer_incrementally_stable :
    ∀ p ∈ ({modelRollParams, identifiedRollParams} : Set RollModelParams),
      let A := rollLureA p.ω₀ p.dampingRate tunedC tunedKp tunedKd
      let B := rollLureB
      let C := rollLureC tunedC tunedKp tunedKd
      let ω_fmax := navisShipParticulars.finMaxRateRad
      let k_f := maxTorqueSlope p.k₀₂ ω_fmax
      let h := saturatedZeroSpeedTorque p.k₀₂ ω_fmax
      A.IsHurwitzStable ∧
      0 < k_f ∧
      Dynamics.SlopeRestricted k_f h ∧
      (∀ ω : ℝ, 0 < (rollNegFreqResp p.ω₀ p.dampingRate tunedC tunedKp tunedKd ω).re + 1 / k_f) ∧
      (∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (ε C₁ C₂ : ℝ),
        P.IsSymm ∧ P.PosDef ∧ 0 < ε ∧ 0 < C₁ ∧ 0 < C₂ ∧
        (∀ (m_w : ℝ → ℝ) (x₁ x₂ : ℝ → (Fin 3 → ℝ)) (t : ℝ),
          HasDerivAt x₁ (Dynamics.lureField A B C h (rollLureDisturbance m_w) t (x₁ t)) t →
          HasDerivAt x₂ (Dynamics.lureField A B C h (rollLureDisturbance m_w) t (x₂ t)) t →
          ∃ V' : ℝ, HasDerivAt (fun s => quadraticStorage P 0 (x₁ s - x₂ s)) V' t ∧
            V' ≤ -ε * quadraticStorage P 0 (x₁ t - x₂ t)) ∧
        (∀ (m_w : ℝ → ℝ) (x₁ x₂ : ℝ → (Fin 3 → ℝ)) (t₀ t₁ : ℝ),
          t₀ ≤ t₁ → ContinuousOn x₁ (Icc t₀ t₁) → ContinuousOn x₂ (Icc t₀ t₁) →
          (∀ t ∈ Ioo t₀ t₁, HasDerivAt x₁
            (Dynamics.lureField A B C h (rollLureDisturbance m_w) t (x₁ t)) t) →
          (∀ t ∈ Ioo t₀ t₁, HasDerivAt x₂
            (Dynamics.lureField A B C h (rollLureDisturbance m_w) t (x₂ t)) t) →
          ∀ t ∈ Icc t₀ t₁,
            quadraticStorage P 0 (x₁ t - x₂ t) ≤
              Real.exp (-ε * (t - t₀)) * quadraticStorage P 0 (x₁ t₀ - x₂ t₀)) ∧
        (∀ (m_w₁ m_w₂ : ℝ → ℝ) (x₁ x₂ : ℝ → (Fin 3 → ℝ)) (t : ℝ),
          0 ≤ t → ContinuousOn x₁ (Icc 0 t) → ContinuousOn x₂ (Icc 0 t) →
          (∀ s ∈ Ioo 0 t, HasDerivAt x₁
            (Dynamics.lureField A B C h (rollLureDisturbance m_w₁) s (x₁ s)) s) →
          (∀ s ∈ Ioo 0 t, HasDerivAt x₂
            (Dynamics.lureField A B C h (rollLureDisturbance m_w₂) s (x₂ s)) s) →
          BddAbove ((fun s => |m_w₁ s - m_w₂ s|) '' Icc 0 t) →
          ‖x₁ t - x₂ t‖ ≤ C₁ * Real.exp (-ε * t) * ‖x₁ 0 - x₂ 0‖ +
            C₂ * sSup ((fun s => |m_w₁ s - m_w₂ s|) '' Icc 0 t)) ∧
        (∀ (m_w : ℝ → ℝ) (x : ℝ → (Fin 3 → ℝ)) (t : ℝ),
          0 ≤ t → ContinuousOn x (Icc 0 t) →
          (∀ s ∈ Ioo 0 t, HasDerivAt x
            (Dynamics.lureField A B C h (rollLureDisturbance m_w) s (x s)) s) →
          BddAbove ((fun s => |m_w s|) '' Icc 0 t) →
          ‖x t‖ ≤ C₁ * Real.exp (-ε * t) * ‖x 0‖ +
            C₂ * sSup ((fun s => |m_w s|) '' Icc 0 t)) ∧
        (∀ (x : ℝ → (Fin 3 → ℝ)),
          (∀ t, HasDerivAt x (Dynamics.lureField A B C h 0 t (x t)) t) →
          ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ C₁ * Real.exp (-ε * t) * ‖x 0‖) ∧
        (∀ (m_w : ℝ → ℝ) (T : ℝ),
          0 < T → Continuous m_w → Function.Periodic m_w T →
          ∃! xPer : ℝ → (Fin 3 → ℝ),
            ODE.IsNonautPeriodicODESol T (Dynamics.lureField A B C h (rollLureDisturbance m_w))
              xPer ∧
            ∀ x : ℝ → (Fin 3 → ℝ),
              (∀ t, HasDerivAt x
                (Dynamics.lureField A B C h (rollLureDisturbance m_w) t (x t)) t) →
              ∀ t : ℝ, 0 ≤ t → ‖x t - xPer t‖ ≤ C₁ * Real.exp (-ε * t) * ‖x 0 - xPer 0‖)) := by
  intro p hp
  have hparams : 0 < p.ω₀ ∧ 0 < p.ν_θ ∧ 0 < p.k₀₂ ∧
      (tunedKp, tunedKd) ∈ feasibleRollGainSet p.ω₀ p.dampingRate tunedC
        (maxTorqueSlope p.k₀₂ navisShipParticulars.finMaxRateRad) := by
    rcases hp with rfl | rfl
    · exact ⟨modelRollParams_pos.1, modelRollParams_pos.2.1, modelRollParams_pos.2.2,
        tunedGains_feasible_modelRollParams.2⟩
    · exact ⟨identifiedRollParams_pos.1, identifiedRollParams_pos.2.1,
        identifiedRollParams_pos.2.2, tunedGains_feasible_identifiedRollParams.2⟩
  rcases hparams with ⟨hω, hν, hk₀₂, hfeas⟩
  dsimp only
  have hn : 0 < p.dampingRate := dampingRate_pos_of_pos hω hν
  have hrate : 0 < navisShipParticulars.finMaxRateRad := navisShipParticulars_finMaxRateRad_pos
  have hkf : 0 < maxTorqueSlope p.k₀₂ navisShipParticulars.finMaxRateRad :=
    maxTorqueSlope_navis_pos hk₀₂
  have hfreq : ∀ ω : ℝ, 0 < (rollNegFreqResp p.ω₀ p.dampingRate tunedC tunedKp tunedKd ω).re +
      1 / maxTorqueSlope p.k₀₂ navisShipParticulars.finMaxRateRad :=
    (mem_feasibleRollGainSet_iff _ _ _ _ _).mp hfeas
  refine ⟨isHurwitzStable_rollLureA hω hn tunedC_pos tunedKp tunedKd, hkf,
    slopeRestricted_saturatedZeroSpeedTorque hk₀₂.le hrate.le, hfreq,
    closedLoopRollFin_incremental_stability_saturatedTorque hω hn tunedC_pos hk₀₂ hrate
      tunedKp tunedKd hfreq⟩

/-! ## 10-Harmonic Polyharmonic Wave Entrainment and Non-Vacuity Witnesses -/

/-- Concrete $10$-harmonic polyharmonic wave entrainment witness for the tuned Navis JSC roll
stabilizer: for any positive vessel mass $m$, gravity $g$, and roll inertia $J_{xx}$ with
metacentric height $h_\theta = 0.522\text{ m}$, the $10$-harmonic commensurate wave disturbance
$m_w(t) = M_w(t) / J_{xx}$ of period $T = 10\text{ s}$ is continuous, $10$-periodic, and
non-identically-zero ($m_w(0) > 0$), and for both `modelRollParams` and `identifiedRollParams`
the closed-loop system admits a unique globally exponentially attractive $10$-periodic response. -/
theorem tuned_navis_polyharmonic_wave_entrainment_witness {m g J_xx : ℝ}
    (hm : 0 < m) (hg : 0 < g) (hJ : 0 < J_xx) :
    let b : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1) ^ 2
    let ω : ℕ → ℝ := fun i => ((i : ℝ) + 1) * (2 * Real.pi / 10)
    let φ : ℕ → ℝ := fun _ => Real.pi / 2
    let m_w : ℝ → ℝ :=
      fun t => waveDisturbanceMoment m g navisShipParticulars.h_θ 10 b ω φ t / J_xx
    Continuous m_w ∧
    Function.Periodic m_w 10 ∧
    0 < m_w 0 ∧
    ∀ p ∈ ({modelRollParams, identifiedRollParams} : Set RollModelParams),
      let A := rollLureA p.ω₀ p.dampingRate tunedC tunedKp tunedKd
      let B := rollLureB
      let C := rollLureC tunedC tunedKp tunedKd
      let h := saturatedZeroSpeedTorque p.k₀₂ navisShipParticulars.finMaxRateRad
      ∃ C₁ ε : ℝ, 0 < C₁ ∧ 0 < ε ∧
        ∃! xPer : ℝ → (Fin 3 → ℝ),
          ODE.IsNonautPeriodicODESol 10 (Dynamics.lureField A B C h (rollLureDisturbance m_w))
            xPer ∧
          ∀ x : ℝ → (Fin 3 → ℝ),
            (∀ t, HasDerivAt x
              (Dynamics.lureField A B C h (rollLureDisturbance m_w) t (x t)) t) →
            ∀ t : ℝ, 0 ≤ t → ‖x t - xPer t‖ ≤ C₁ * Real.exp (-ε * t) * ‖x 0 - xPer 0‖ := by
  intro b ω φ m_w
  have hm_cont : Continuous m_w :=
    (continuous_waveDisturbanceMoment m g navisShipParticulars.h_θ 10 b ω φ).div_const J_xx
  have hm_per : Function.Periodic m_w 10 := by
    have hcomm : ∀ i ∈ Finset.range 10, ∃ k : ℤ, ω i * 10 = 2 * Real.pi * (k : ℝ) := by
      intro i _
      refine ⟨(i : ℤ) + 1, ?_⟩
      dsimp only [ω]
      push_cast
      ring
    have hM_per := periodic_waveDisturbanceMoment m g navisShipParticulars.h_θ 10 b ω φ 10 hcomm
    intro t
    dsimp only [m_w]
    rw [hM_per t]
  have hm0_pos : 0 < m_w 0 := by
    dsimp only [m_w]
    rw [waveDisturbanceMoment_def, effectiveSeaSlope_def]
    have hsum_pos : 0 < ∑ i ∈ Finset.range 10, b i * Real.sin (ω i * 0 + φ i) := by
      refine Finset.sum_pos (fun i _ => ?_) (by simp)
      dsimp only [b, φ]
      rw [mul_zero, zero_add, Real.sin_pi_div_two, mul_one]
      positivity
    have hhθ : 0 < navisShipParticulars.h_θ := navisShipParticulars_pos.2.2.2.2.2.2.2.1
    positivity
  refine ⟨hm_cont, hm_per, hm0_pos, fun p hp => ?_⟩
  obtain ⟨_, _, _, _, P, ε, C₁, C₂, _, _, hε, hC₁, _, _, _, _, _, _, hper⟩ :=
    tuned_navis_roll_stabilizer_incrementally_stable p hp
  exact ⟨C₁, ε, hC₁, hε, hper m_w 10 (by norm_num) hm_cont hm_per⟩

/-- Joint non-vacuity certificate confirming that the Navis JSC benchmark vessel parameters,
tuned controller gains, and saturated zero-speed drag rate-moment curve simultaneously satisfy
every hypothesis of `closedLoopRollFin_incremental_stability_saturatedTorque` with a concrete
nonzero control torque at half the maximum fin angular rate. -/
theorem navis_closedLoop_nonvacuity_witness :
    ∃ (p : RollModelParams) (ship : ShipParticulars) (c k_p k_d : ℝ),
      p = modelRollParams ∧
      ship = navisShipParticulars ∧
      c = tunedC ∧
      k_p = tunedKp ∧
      k_d = tunedKd ∧
      0 < p.ω₀ ∧
      0 < p.dampingRate ∧
      0 < c ∧
      0 < p.k₀₂ ∧
      0 < ship.finMaxRateRad ∧
      (rollLureA p.ω₀ p.dampingRate c k_p k_d).IsHurwitzStable ∧
      0 < maxTorqueSlope p.k₀₂ ship.finMaxRateRad ∧
      Dynamics.SlopeRestricted (maxTorqueSlope p.k₀₂ ship.finMaxRateRad)
        (saturatedZeroSpeedTorque p.k₀₂ ship.finMaxRateRad) ∧
      (∀ ω : ℝ, 0 < (rollNegFreqResp p.ω₀ p.dampingRate c k_p k_d ω).re +
        1 / maxTorqueSlope p.k₀₂ ship.finMaxRateRad) ∧
      saturatedZeroSpeedTorque p.k₀₂ ship.finMaxRateRad (ship.finMaxRateRad / 2) ≠ 0 := by
  have hω : 0 < modelRollParams.ω₀ := modelRollParams_pos.1
  have hn : 0 < modelRollParams.dampingRate :=
    dampingRate_pos_of_pos modelRollParams_pos.1 modelRollParams_pos.2.1
  have hk₀₂ : 0 < modelRollParams.k₀₂ := modelRollParams_pos.2.2
  have hrate : 0 < navisShipParticulars.finMaxRateRad := navisShipParticulars_finMaxRateRad_pos
  have hstab := tuned_navis_roll_stabilizer_incrementally_stable modelRollParams (by simp)
  have hne : saturatedZeroSpeedTorque modelRollParams.k₀₂ navisShipParticulars.finMaxRateRad
      (navisShipParticulars.finMaxRateRad / 2) ≠ 0 := by
    have habs : |navisShipParticulars.finMaxRateRad / 2| ≤ navisShipParticulars.finMaxRateRad := by
      rw [abs_of_pos (half_pos hrate)]
      linarith
    rw [saturatedZeroSpeedTorque_of_abs_le habs, unsatZeroSpeedTorque_def,
      abs_of_pos (half_pos hrate)]
    positivity
  exact ⟨modelRollParams, navisShipParticulars, tunedC, tunedKp, tunedKd,
    rfl, rfl, rfl, rfl, rfl, hω, hn, tunedC_pos, hk₀₂, hrate,
    hstab.1, hstab.2.1, hstab.2.2.1, hstab.2.2.2.1, hne⟩

end Papers.arxiv_2507_05867
