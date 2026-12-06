module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Pereira Rodrigues, Tiago Roux
   Oliveira, Miroslav Krstic, "Event-Triggered Source Seeking Control for Nonholonomic Systems",
   arXiv:2504.07797, https://arxiv.org/abs/2504.07797. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07797.Zeno

/-!
# Main Event-Triggered Source Seeking Theorem and Intended-Domain Witnesses

Main convergence and Zeno-exclusion theorem (**Theorem 1**, `thm:NETESC_4`) for the averaged
closed-loop event-triggered system (`(70)`–`(77)`), wired directly to
`avgGradientEstimate_exp_decay`, `state_error_exp_convergence`, and
`avgSystem_min_dwell_time_pos_outer_fin`, together with joint non-vacuity witnesses on the intended
domain constructed from exact `TauCeti.flowOfLipschitz` trajectories.

## Main declarations

- `theorem_1_eventTriggeredSourceSeeking`: combined exponential decay of `Ĝ_av`
  (`avgGradientEstimate_exp_decay`), averaged-pose neighborhood convergence
  (`state_error_exp_convergence`), and positive outer-regime minimum inter-event dwell time
  (`avgSystem_min_dwell_time_pos_outer_fin`).
- `intendedDomain_admissible_gain_witness`, `intendedDomain_staticTriggerSchedule_witness`,
  `intendedDomain_theorem_1_witness`: non-vacuity witnesses on genuine unicycle parameters and
  exact averaged closed-loop trajectories.

## Source correspondence

- `ROK_CDC2025_v1.tex`, Section 2 (`L533`–`L729`) and Section 3
  (`thm:NETESC_4`, `eq:normQ_thm`, `L736`–`L748`).

## Formalization Notes

- Incorporates the sharp gain bound (`README.md#formalization-notes` §3) and
  residual-excitation-bias outer-regime
  dwell condition (`README.md#formalization-notes` §4), and scopes convergence and Zeno exclusion
  strictly to the
  averaged event-triggered closed-loop system because the non-averaged ZOH feedback fails
  `eq:plotnikov` and `Definition 1` fails uniform dwell time (`Counterexamples.lean`,
  `README.md#formalization-notes`
  §§5–6).
-/

public section

open Filter MeasureTheory Set
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2504_07797

noncomputable section

/-! ### 1. Theorem 1: Event-Triggered Source Seeking Control (Averaged System) -/

/-- **Theorem 1 (`thm:NETESC_4`, `L736`–`L748`)**:
Under Assumptions 1–3 (`IsAdmissibleGain`), `0 < a₁, a₂, a₃`, `0 < ω₃`, `ω₁ = ω₂ = 2 ω₃`,
`0 < σ < 1`, `0 < α`, and a finite pre-residual-ball average static event-triggering prefix
`0 = t 0 < t 1 < … < t N` on `triggerError qAv t k` (with `qAv` solving
`avgGradientDynamicsRhs` continuously on `Ici 0`):
1. `qAv(t̄)` decays exponentially on `[0, t N]` (`ineq:hatGav_Vav_dynamic_7_pf4`,
   `avgGradientEstimate_exp_decay`);
2. the averaged pose offset `qAv (ω₃ * s) + ditherVector a₁ a₂ a₃ ω₁ ω₂ ω₃ s` converges
   exponentially to the `(1 + √(λ_max(P)/λ_min(P))) ((1 / 2) √(a₁² + a₂² + a₃²))` dither
   neighborhood (`eq:S_v2`, `L985`; simplifying to `≤ (3 / 2) a₃` when `a₁, a₂ ≤ a₃`) for all
   `s ≥ 0` with `ω₃ * s ≤ t N` (`eq:normQ_thm`, `state_error_exp_convergence`); and
3. for every step `k < N` in the outer regime `a₁ * ω₃ * |J₂(a₃)| ≤ η * ‖qAv (t k)‖`
   (`qAv (t k) ≠ 0`, `0 ≤ η < σ / α`), the averaged inter-event interval `t (k + 1) - t k` admits a
   uniform positive lower bound
   `τ_av = riccatiThresholdTau ((1/ω₃) (‖A - BK‖ + 1)) ((1/ω₃) (‖BK‖ + η)) ((σ/α - η)/(1 + η))`
   `> 0` precluding Zeno behavior (`avgSystem_min_dwell_time_pos_outer_fin`; global `[0, ∞)`
   schedules under `IsAdmissibleGain` are impossible by
   `erratum_avgSystem_no_global_staticTriggerSchedule`, and `eq:alpha`/`eq:plotnikov`/non-averaged
   Zeno are refuted in `Zeno.lean` and `Counterexamples.lean`). -/
theorem theorem_1_eventTriggeredSourceSeeking
    {a₁ a₂ a₃ ω₁ ω₂ ω₃ thetaStar σ α η : ℝ}
    (ha₁0 : 0 < a₁) (_ha₂0 : 0 < a₂) (_ha₃ : 0 < a₃)
    (hω₃ : 0 < ω₃) (hω₁ : ω₁ = 2 * ω₃) (hω₂ : ω₂ = 2 * ω₃)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hα : 0 < α)
    (hη0 : 0 ≤ η) (hη : η < σ / α)
    {K : Matrix (Fin 2) (Fin 3) ℝ} {P Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hadm : IsAdmissibleGain a₁ a₃ ω₃ thetaStar α K P Q)
    {qAv : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℕ → ℝ} {N : ℕ}
    (ht0 : t 0 = 0) (ht_mono : Monotone t)
    (ht_lt : ∀ k < N, t k < t (k + 1))
    (htrig : ∀ k < N, ∀ s ∈ Ico (t k) (t (k + 1)),
      0 ≤ triggerFunctional σ α a₁ a₃ ω₃ (qAv s) (triggerError qAv t k s))
    (hnext : ∀ k < N, t (k + 1) = sInf {s : ℝ | t k < s ∧
      triggerFunctional σ α a₁ a₃ ω₃ (qAv s) (triggerError qAv t k s) < 0})
    (hqAv_cont : ContinuousOn qAv (Ici 0))
    (hqAv_deriv : ∀ k < N, ∀ s ∈ Ico (t k) (t (k + 1)),
      HasDerivWithinAt qAv
        (avgGradientDynamicsRhs a₁ a₃ ω₃ thetaStar K (qAv s) (triggerError qAv t k s))
        (Ici s) s) :
    let hQsym : Q.IsSymm := hadm.2.choose
    let hPsym : P.IsSymm := hadm.2.choose_spec.2.choose
    let AclL := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
      (avgStateMatrix a₁ a₃ ω₃ thetaStar - avgInputMatrix a₃ thetaStar * K))
    let BKL := LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin (avgInputMatrix a₃ thetaStar * K))
    let τ_av : ℝ :=
      ODE.riccatiThresholdTau ((1 / ω₃) * (‖AclL‖ + 1)) ((1 / ω₃) * (‖BKL‖ + η))
        ((σ / α - η) / (1 + η))
    (∀ tBar ∈ Icc 0 (t N),
      ‖qAv tBar‖ ≤
        Real.exp (-((1 / (2 * ω₃)) * (minEigenvalue hQsym / maxEigenvalue hPsym) * (1 - σ)) *
          tBar) *
        Real.sqrt (maxEigenvalue hPsym / minEigenvalue hPsym) * ‖qAv 0‖) ∧
    (∀ s : ℝ, 0 ≤ s → ω₃ * s ≤ t N →
      ‖qAv (ω₃ * s) + ditherVector a₁ a₂ a₃ ω₁ ω₂ ω₃ s‖ ≤
        Real.exp (-((1 / 2 : ℝ) * (minEigenvalue hQsym / maxEigenvalue hPsym) * (1 - σ)) * s) *
          Real.sqrt (maxEigenvalue hPsym / minEigenvalue hPsym) *
            ‖qAv 0 + ditherVector a₁ a₂ a₃ ω₁ ω₂ ω₃ 0‖ +
        (1 + Real.sqrt (maxEigenvalue hPsym / minEigenvalue hPsym)) *
          ((1 / 2 : ℝ) * Real.sqrt (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2))) ∧
    (0 < τ_av ∧
      ∀ k < N, qAv (t k) ≠ 0 → a₁ * ω₃ * |Real.besselJ 2 a₃| ≤ η * ‖qAv (t k)‖ →
        τ_av ≤ t (k + 1) - t k) := by
  dsimp only
  obtain ⟨_, hQsym, hQpos, hPsym, hPpos, hlyap, halpha_strict⟩ := hadm
  refine ⟨fun tBar htBar ↦ avgGradientEstimate_exp_decay ha₁0.le hω₃ hσ1 hQsym hQpos hPsym hPpos
      hlyap halpha_strict.le ht0 ht_mono htrig (hqAv_cont.mono Icc_subset_Ici_self) hqAv_deriv
      htBar,
    fun s hs0 hsN ↦ state_error_exp_convergence ha₁0.le hω₃ hω₁ hω₂
      hσ1 hQsym hQpos hPsym hPpos hlyap halpha_strict.le ht0 ht_mono htrig
      (hqAv_cont.mono Icc_subset_Ici_self) hqAv_deriv hs0 hsN, ?_⟩
  exact avgSystem_min_dwell_time_pos_outer_fin ha₁0.le hω₃ hσ0 hα hη0 hη ht0 ht_mono ht_lt
    hnext hqAv_cont hqAv_deriv

/-! ### 2. Non-Vacuity Witnesses on the Intended Domain -/

/-- Non-vacuity witness showing `IsAdmissibleGain` is jointly satisfied on a genuine
non-degenerate unicycle parameter tuple (`a₁ = 1 > 0`, `a₃ = 1 > 0`, `ω₃ = 1 > 0`) with
nontrivial feedback gain `K` and constructive Lyapunov solution `P = Pᵀ > 0` for `Q = I₃`. -/
theorem intendedDomain_admissible_gain_witness :
    ∃ (a₁ a₃ ω₃ thetaStar α : ℝ) (K : Matrix (Fin 2) (Fin 3) ℝ)
      (P Q : Matrix (Fin 3) (Fin 3) ℝ),
      0 < a₁ ∧ 0 < a₃ ∧ 0 < ω₃ ∧ 0 < α ∧ IsAdmissibleGain a₁ a₃ ω₃ thetaStar α K P Q := by
  obtain ⟨α, P, hα_ge1, hadm⟩ := unit_admissible_gain
  exact ⟨1, 1, 1, 0, α, Matrix.of ![![1, 1, 0], ![-1, 1, 2]], P, 1, zero_lt_one, zero_lt_one,
    zero_lt_one, by linarith, hadm⟩

/-- Non-vacuity witness showing `StaticTriggerSchedule` is inhabited by the unbounded periodic
schedule `t k = k` under the pre-reset triggering functional `Ξ k s = 1 - (s - k)`. -/
theorem intendedDomain_staticTriggerSchedule_witness :
    Nonempty (StaticTriggerSchedule (fun (k : ℕ) (s : ℝ) ↦ 1 - (s - (k : ℝ)))) := by
  refine ⟨{
    t := fun k : ℕ ↦ (k : ℝ)
    t_zero := by simp
    strictMono := fun _ _ h ↦ Nat.cast_lt.mpr h
    tendsto_atTop := tendsto_natCast_atTop_atTop
    nonneg_on_interval := fun k s hs ↦ by
      have hlt : s < (k : ℝ) + 1 := by exact_mod_cast hs.2
      linarith
    next_event_eq := fun k ↦ by
      have hnonempty : {s : ℝ | (k : ℝ) < s ∧ 1 - (s - (k : ℝ)) < 0}.Nonempty :=
        ⟨(k : ℝ) + 2, by linarith, by linarith⟩
      have hge : ∀ s ∈ {s : ℝ | (k : ℝ) < s ∧ 1 - (s - (k : ℝ)) < 0},
          ((k + 1 : ℕ) : ℝ) ≤ s := by
        intro s hs
        push_cast
        linarith [hs.2]
      refine le_antisymm (le_csInf hnonempty hge) ?_
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hmem : ((k + 1 : ℕ) : ℝ) + ε ∈
          {s : ℝ | (k : ℝ) < s ∧ 1 - (s - (k : ℝ)) < 0} := by
        push_cast
        exact ⟨by linarith, by linarith⟩
      exact csInf_le ⟨((k + 1 : ℕ) : ℝ), hge⟩ hmem
  }⟩

private lemma exists_quad_growth_param {σ α R d0Norm d1Norm : ℝ}
    (hασ : 0 < α - σ) (hR : 0 ≤ R) (hσ : 0 ≤ σ) (hd0 : 0 ≤ d0Norm) (hd1 : 0 < d1Norm) :
    ∃ S₀ : ℝ, 0 < S₀ ∧ S₀ * d0Norm < (1 / 4 : ℝ) * S₀ ^ 2 * d1Norm ∧
      σ * R < (α - σ) * ((1 / 4 : ℝ) * S₀ ^ 2 * d1Norm) := by
  let a : ℝ := (4 * d0Norm + 1) / d1Norm
  let b : ℝ := (4 * σ * R + 1) / ((α - σ) * d1Norm)
  let S₀ : ℝ := 1 + a + b
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hS₀_ge1 : 1 ≤ S₀ := by dsimp [S₀]; linarith
  have hS₀_pos : 0 < S₀ := lt_of_lt_of_le zero_lt_one hS₀_ge1
  have hS₀_sq : S₀ ≤ S₀ ^ 2 := by nlinarith
  have ha_lt : a < S₀ := by dsimp [S₀]; linarith
  have hb_lt : b < S₀ := by dsimp [S₀]; linarith
  have h1_mul : 4 * d0Norm + 1 < S₀ * d1Norm := (div_lt_iff₀ hd1).mp ha_lt
  have h1 : S₀ * d0Norm < (1 / 4 : ℝ) * S₀ ^ 2 * d1Norm := by
    have hmul : S₀ * (4 * d0Norm + 1) < S₀ * (S₀ * d1Norm) :=
      mul_lt_mul_of_pos_left h1_mul hS₀_pos
    linarith
  have hden2 : 0 < (α - σ) * d1Norm := mul_pos hασ hd1
  have h2_mul : 4 * σ * R + 1 < S₀ * ((α - σ) * d1Norm) := (div_lt_iff₀ hden2).mp hb_lt
  have h2_sq : S₀ * ((α - σ) * d1Norm) ≤ S₀ ^ 2 * ((α - σ) * d1Norm) :=
    mul_le_mul_of_nonneg_right hS₀_sq hden2.le
  have h2 : σ * R < (α - σ) * ((1 / 4 : ℝ) * S₀ ^ 2 * d1Norm) := by
    linarith
  exact ⟨S₀, hS₀_pos, h1, h2⟩

private lemma witness_avg_traj {α : ℝ} (hα_ge1 : 1 ≤ α) :
    let K : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![-1, 1, 2]]
    let σ : ℝ := 1 / 2
    let η : ℝ := 1 / (4 * α)
    ∃ (qAv : ℝ → EuclideanSpace ℝ (Fin 3)) (t1 : ℝ),
      0 < t1 ∧
      Continuous qAv ∧
      (∀ s ∈ Ico 0 t1, 0 ≤ triggerFunctional σ α 1 1 1 (qAv s) (qAv 0 - qAv s)) ∧
      t1 = sInf {s : ℝ | 0 < s ∧ triggerFunctional σ α 1 1 1 (qAv s) (qAv 0 - qAv s) < 0} ∧
      (∀ s : ℝ, HasDerivWithinAt qAv
        (avgGradientDynamicsRhs 1 1 1 0 K (qAv s) (qAv 0 - qAv s)) (Ici s) s) ∧
      qAv 0 ≠ 0 ∧
      (1 : ℝ) * 1 * |Real.besselJ 2 1| ≤ η * ‖qAv 0‖ := by
  dsimp only
  have hα_pos : 0 < α := by linarith
  let K : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![-1, 1, 2]]
  let σ : ℝ := 1 / 2
  let η : ℝ := 1 / (4 * α)
  have hσ0 : 0 < σ := by norm_num
  have hJ2_pos : 0 < Real.besselJ 2 1 := besselJ_two_one_pos
  have hJ2_le : |Real.besselJ 2 1| ≤ 1 := Real.abs_besselJ_natCast_le_one 2 1
  have hcos_p : Real.cos (2 * (0 : ℝ) + Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 2 * (0 : ℝ) + Real.pi / 4 = Real.pi / 4 by ring, Real.cos_pi_div_four]
  let R : ℝ := 4 * α + ‖avgDisturbance 1 1 1 0‖ + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let g0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 R
  have hg0_norm : ‖g0‖ = R := by
    simp [g0, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hR_pos]
  let Mlin : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (avgStateMatrix 1 1 1 0))
  let BK := avgInputMatrix 1 0 * K
  let BKL : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin BK)
  let c0 : EuclideanSpace ℝ (Fin 3) := -(BKL g0) + avgDisturbance 1 1 1 0
  let vf : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun g ↦ avgGradientDynamicsRhs 1 1 1 0 K g (g0 - g)
  have hvf_eq : ∀ g : EuclideanSpace ℝ (Fin 3), vf g = Mlin g + c0 := by
    intro g
    ext i
    simp only [vf, avgGradientDynamicsRhs_apply, div_one, one_smul, Mlin, BKL, BK, c0,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, Matrix.sub_apply]
    ring
  let Lvf : NNReal := ‖Mlin‖₊
  have hvf_lip : LipschitzWith Lvf vf := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [dist_eq_norm, dist_eq_norm, hvf_eq x, hvf_eq y]
    have hsub : (Mlin x + c0) - (Mlin y + c0) = Mlin (x - y) := by
      rw [map_sub]; abel
    rw [hsub]
    simpa [Lvf, mul_comm] using Mlin.le_opNorm (x - y)
  let qAv : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ TauCeti.flowOfLipschitz vf hvf_lip s g0
  have hqAv0 : qAv 0 = g0 := by simp [qAv]
  have hqAv_cont : Continuous qAv :=
    continuous_iff_continuousAt.mpr fun s ↦
      (TauCeti.hasDerivAt_flowOfLipschitz hvf_lip g0 s).continuousAt
  have hMlin_apply_two : ∀ x : EuclideanSpace ℝ (Fin 3), Mlin x 2 = 0 := by
    intro x
    simp only [Mlin, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, avgStateMatrix_apply]
    ring
  have hMlin_of_two_zero : ∀ x : EuclideanSpace ℝ (Fin 3), x 2 = 0 → Mlin x = 0 := by
    intro x hx2
    ext i
    fin_cases i <;>
      simp only [Mlin, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three, avgStateMatrix_apply, PiLp.zero_apply, hx2] <;>
      ring
  have hMlin_sq : ∀ x : EuclideanSpace ℝ (Fin 3), Mlin (Mlin x) = 0 :=
    fun x ↦ hMlin_of_two_zero (Mlin x) (hMlin_apply_two x)
  let d0 : EuclideanSpace ℝ (Fin 3) := Mlin g0 + c0
  let d1 : EuclideanSpace ℝ (Fin 3) := Mlin c0
  have hMlin_d0 : Mlin d0 = d1 := by
    dsimp [d0, d1]
    rw [map_add, hMlin_sq, zero_add]
  have hMlin_d1 : Mlin d1 = 0 := by
    dsimp [d1]; exact hMlin_sq c0
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ (g0 + s • d0) + ((1 / 2 : ℝ) * s ^ 2) • d1
  have hγ_deriv : ∀ τ : ℝ, HasDerivAt γ (vf (γ τ)) τ := by
    intro τ
    have h1 : HasDerivAt (fun τ : ℝ ↦ τ • d0) ((1 : ℝ) • d0) τ :=
      (hasDerivAt_id τ).smul_const d0
    have h2 : HasDerivAt (fun τ : ℝ ↦ ((1 / 2 : ℝ) * τ ^ 2) • d1)
        (((1 / 2 : ℝ) * (2 * τ ^ 1)) • d1) τ :=
      (((hasDerivAt_pow 2 τ).const_mul (1 / 2 : ℝ)).smul_const d1)
    have hsum : HasDerivAt γ ((1 : ℝ) • d0 + ((1 / 2 : ℝ) * (2 * τ ^ 1)) • d1) τ :=
      (h1.const_add g0).add h2
    have hderiv_eq : ((1 : ℝ) • d0 + ((1 / 2 : ℝ) * (2 * τ ^ 1)) • d1) = vf (γ τ) := by
      rw [hvf_eq (γ τ)]
      dsimp [γ]
      rw [map_add, map_add, map_smul, map_smul, hMlin_d0, hMlin_d1, smul_zero, add_zero]
      have hid1 : (1 : ℝ) • d0 = d0 := one_smul ℝ d0
      have hid2 : (1 / 2 : ℝ) * (2 * τ ^ 1) = τ := by ring
      rw [hid1, hid2]
      dsimp [d0]
      abel
    rwa [hderiv_eq] at hsum
  have hqAv_eq : ∀ s : ℝ, qAv s = (g0 + s • d0) + ((1 / 2 : ℝ) * s ^ 2) • d1 := by
    intro s
    have heq := (TauCeti.eq_flowOfLipschitz hvf_lip hγ_deriv s).symm
    have hγ0 : γ 0 = g0 := by simp [γ]
    simpa [qAv, γ, hγ0] using heq
  have hBK20 : BK 2 0 = -1 := by
    simp only [BK, Matrix.mul_apply, Fin.sum_univ_two, avgInputMatrix_apply, K, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hBK21 : BK 2 1 = 1 := by
    simp only [BK, Matrix.mul_apply, Fin.sum_univ_two, avgInputMatrix_apply, K, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hBK22 : BK 2 2 = 2 := by
    simp only [BK, Matrix.mul_apply, Fin.sum_univ_two, avgInputMatrix_apply, K, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_fin_one]
    norm_num
  have hg0_coord : g0 0 = 0 ∧ g0 1 = 0 ∧ g0 2 = R := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [g0]
  have hc0_two : c0 2 = -(2 * R) := by
    simp only [c0, BKL, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, PiLp.add_apply, PiLp.neg_apply,
      avgDisturbance_apply_two, Fin.isValue]
    rw [hg0_coord.1, hg0_coord.2.1, hg0_coord.2.2, hBK20, hBK21, hBK22]
    norm_num
  have hd1_norm : 0 < ‖d1‖ := by
    rw [norm_pos_iff]
    intro hd1_zero
    have h0 : d1 0 = 0 := by simp [hd1_zero]
    have h0_eval : d1 0 =
        (Real.sqrt 2 / 2) * Real.cos (2 * (0 : ℝ) + Real.pi / 4) * Real.besselJ 2 1 *
          (-(2 * R)) := by
      change (Mlin c0) 0 = _
      simp only [Mlin, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, avgStateMatrix_apply]
      rw [hc0_two]
      ring
    rw [h0_eval, hcos_p] at h0
    have hpos_coef : 0 < (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) * Real.besselJ 2 1 := by positivity
    have hR0 : -(2 * R) = 0 := by
      rcases mul_eq_zero.mp h0 with hleft | hR
      · linarith
      · exact hR
    linarith [hR_pos]
  let Ξ : ℝ → ℝ := fun s ↦ triggerFunctional σ α 1 1 1 (qAv s) (g0 - qAv s)
  have hΞ_cont : Continuous Ξ := by
    have hq_sub : Continuous (fun s ↦ g0 - qAv s) := continuous_const.sub hqAv_cont
    have hnorm1 : Continuous (fun s ↦ σ * ‖qAv s‖) := continuous_const.mul hqAv_cont.norm
    have hnorm2 : Continuous (fun s ↦ α * (‖g0 - qAv s‖ + 1 * 1 * |Real.besselJ 2 1|)) :=
      continuous_const.mul (hq_sub.norm.add continuous_const)
    exact hnorm1.sub hnorm2
  have houter0 : (1 : ℝ) * 1 * |Real.besselJ 2 1| ≤ η * R := by
    have h2 : 4 * α ≤ R := by dsimp [R]; linarith [norm_nonneg (avgDisturbance 1 1 1 0)]
    have h3 : 1 ≤ η * R := by
      have hdiv : 1 ≤ R / (4 * α) := (one_le_div (by positivity)).mpr h2
      have hηR : η * R = R / (4 * α) := by dsimp [η]; ring
      linarith
    linarith
  have hΞ0_pos : 0 < Ξ 0 := by
    change 0 < σ * ‖qAv 0‖ - α * (‖g0 - qAv 0‖ + 1 * 1 * |Real.besselJ 2 1|)
    rw [hqAv0, sub_self, norm_zero, zero_add, hg0_norm]
    have hmul : α * (1 * 1 * |Real.besselJ 2 1|) ≤ α * (η * R) :=
      mul_le_mul_of_nonneg_left houter0 hα_pos.le
    have hη_eq : α * (η * R) = (1 / 4 : ℝ) * R := by
      dsimp [η]; field_simp [hα_pos.ne']
    dsimp [σ]
    linarith
  have hS_nonempty : {s : ℝ | 0 < s ∧ Ξ s < 0}.Nonempty := by
    have hασ : 0 < α - σ := by dsimp [σ]; linarith
    obtain ⟨S₀, hS₀_pos, hhalf, hbig_base⟩ := exists_quad_growth_param hασ hR_pos.le hσ0.le
      (norm_nonneg d0) hd1_norm
    have hdiff_sub : qAv S₀ - g0 = S₀ • d0 + ((1 / 2 : ℝ) * S₀ ^ 2) • d1 := by
      rw [hqAv_eq S₀]
      abel
    have hdiff_norm : (1 / 4 : ℝ) * S₀ ^ 2 * ‖d1‖ ≤ ‖g0 - qAv S₀‖ := by
      rw [norm_sub_rev, hdiff_sub]
      have hrev := norm_sub_norm_le (((1 / 2 : ℝ) * S₀ ^ 2) • d1) (-(S₀ • d0))
      have hsub_eq : ((1 / 2 : ℝ) * S₀ ^ 2) • d1 - (-(S₀ • d0)) =
          S₀ • d0 + ((1 / 2 : ℝ) * S₀ ^ 2) • d1 := by abel
      rw [hsub_eq, norm_neg] at hrev
      have hn1 : ‖((1 / 2 : ℝ) * S₀ ^ 2) • d1‖ = (1 / 2 : ℝ) * S₀ ^ 2 * ‖d1‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hn2 : ‖S₀ • d0‖ = S₀ * ‖d0‖ := by
        rw [norm_smul, Real.norm_of_nonneg hS₀_pos.le]
      rw [hn1, hn2] at hrev
      linarith
    have hbig : σ * R < (α - σ) * ‖g0 - qAv S₀‖ :=
      lt_of_lt_of_le hbig_base (mul_le_mul_of_nonneg_left hdiff_norm hασ.le)
    have hq_tri : ‖qAv S₀‖ ≤ R + ‖g0 - qAv S₀‖ := by
      calc ‖qAv S₀‖ = ‖g0 - (g0 - qAv S₀)‖ := by abel_nf
        _ ≤ ‖g0‖ + ‖g0 - qAv S₀‖ := norm_sub_le _ _
        _ = R + ‖g0 - qAv S₀‖ := by rw [hg0_norm]
    refine ⟨S₀, hS₀_pos, ?_⟩
    change σ * ‖qAv S₀‖ - α * (‖g0 - qAv S₀‖ + 1 * 1 * |Real.besselJ 2 1|) < 0
    have hσq : σ * ‖qAv S₀‖ ≤ σ * (R + ‖g0 - qAv S₀‖) :=
      mul_le_mul_of_nonneg_left hq_tri hσ0.le
    have hbias_nn : 0 ≤ α * (1 * 1 * |Real.besselJ 2 1|) := by positivity
    linarith
  let t1 : ℝ := sInf {s : ℝ | 0 < s ∧ Ξ s < 0}
  have hbdd : BddBelow {s : ℝ | 0 < s ∧ Ξ s < 0} := ⟨0, fun _ hs ↦ hs.1.le⟩
  have hΞ_ev : ∀ᶠ s in nhds (0 : ℝ), 0 < Ξ s :=
    hΞ_cont.continuousAt.eventually (Ioi_mem_nhds hΞ0_pos)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hΞ_ev
  have ht1_pos : 0 < t1 := by
    have hmin_pos : 0 < δ / 2 := by linarith
    refine lt_of_lt_of_le hmin_pos (le_csInf hS_nonempty fun s hs ↦ ?_)
    by_contra hlt
    push Not at hlt
    have hdist : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      linarith
    linarith [hδ hdist, hs.2]
  have hΞ_nonneg : ∀ s ∈ Ico 0 t1, 0 ≤ Ξ s := by
    intro s hs
    by_contra hneg
    push Not at hneg
    rcases hs.1.eq_or_lt with rfl | hs_pos
    · linarith [hΞ0_pos]
    · have hle : t1 ≤ s := csInf_le hbdd ⟨hs_pos, hneg⟩
      linarith [hs.2]
  refine ⟨qAv, t1, ht1_pos, hqAv_cont, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hqAv0] using hΞ_nonneg
  · simp only [hqAv0]; rfl
  · intro s
    have hd := (TauCeti.hasDerivAt_flowOfLipschitz hvf_lip g0 s).hasDerivWithinAt (s := Ici s)
    simpa only [vf, hqAv0] using hd
  · rw [hqAv0]
    intro hg0_zero
    have hnorm0 : ‖g0‖ = 0 := by rw [hg0_zero, norm_zero]
    linarith [hg0_norm, hR_pos]
  · rw [hqAv0, hg0_norm]
    exact houter0

/-- Joint intended-domain non-vacuity witness for `theorem_1_eventTriggeredSourceSeeking`:
constructs non-degenerate parameters `a₁ = a₂ = a₃ = 1 > 0`, `ω₃ = 1 > 0`, `ω₁ = ω₂ = 2`,
`θ* = 0`, `σ = 1 / 2`, `η = 1 / (4 α)`, nontrivial feedback gain `K` with `A - B K` Hurwitz
(`IsAdmissibleGain`), and an exact Lipschitz ODE trajectory `qAv` solving `avgGradientDynamicsRhs`
(`TauCeti.flowOfLipschitz`) with `N = 1`, `0 < t 1`, `0 ≤ Ξ(qAv s, qAv 0 - qAv s)` on `[0, t 1)`,
`t 1 = sInf {s > 0 | Ξ(qAv s, qAv 0 - qAv s) < 0}`, and `qAv 0` in the outer regime
`a₁ * ω₃ * |J₂(a₃)| ≤ η * ‖qAv 0‖` with `qAv 0 ≠ 0`. -/
theorem intendedDomain_theorem_1_witness :
    ∃ (a₁ a₂ a₃ ω₁ ω₂ ω₃ thetaStar σ α η : ℝ)
      (K : Matrix (Fin 2) (Fin 3) ℝ) (P Q : Matrix (Fin 3) (Fin 3) ℝ)
      (qAv : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℕ → ℝ) (N : ℕ),
      0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ 0 < ω₃ ∧ ω₁ = 2 * ω₃ ∧ ω₂ = 2 * ω₃ ∧
      0 < σ ∧ σ < 1 ∧ 0 < α ∧ 0 ≤ η ∧ η < σ / α ∧
      IsAdmissibleGain a₁ a₃ ω₃ thetaStar α K P Q ∧
      t 0 = 0 ∧ Monotone t ∧ (∀ k < N, t k < t (k + 1)) ∧
      (∀ k < N, ∀ s ∈ Ico (t k) (t (k + 1)),
        0 ≤ triggerFunctional σ α a₁ a₃ ω₃ (qAv s) (triggerError qAv t k s)) ∧
      (∀ k < N, t (k + 1) = sInf {s : ℝ | t k < s ∧
        triggerFunctional σ α a₁ a₃ ω₃ (qAv s) (triggerError qAv t k s) < 0}) ∧
      ContinuousOn qAv (Ici 0) ∧
      (∀ k < N, ∀ s ∈ Ico (t k) (t (k + 1)),
        HasDerivWithinAt qAv
          (avgGradientDynamicsRhs a₁ a₃ ω₃ thetaStar K (qAv s) (triggerError qAv t k s))
          (Ici s) s) ∧
      (0 < N ∧ qAv (t 0) ≠ 0 ∧ a₁ * ω₃ * |Real.besselJ 2 a₃| ≤ η * ‖qAv (t 0)‖) := by
  let K : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![-1, 1, 2]]
  obtain ⟨α, P, hα_ge1, hadm⟩ := unit_admissible_gain
  have hα_pos : 0 < α := by linarith
  let σ : ℝ := 1 / 2
  let η : ℝ := 1 / (4 * α)
  have hσ0 : 0 < σ := by norm_num
  have hσ1 : σ < 1 := by norm_num
  have hη0 : 0 ≤ η := by positivity
  have hη : η < σ / α := by
    dsimp [σ, η]
    rw [lt_div_iff₀ hα_pos]
    have h : (1 / (4 * α)) * α = 1 / 4 := by field_simp [hα_pos.ne']
    linarith
  obtain ⟨qAv, t1, ht1_pos, hqAv_cont, hΞ_nonneg, ht1_eq_sInf, hqAv_deriv, hqAv0_ne, houter0⟩ :=
    witness_avg_traj hα_ge1
  let t : ℕ → ℝ := fun k ↦ (k : ℝ) * t1
  have ht0 : t 0 = 0 := by simp [t]
  have ht_mono : Monotone t :=
    fun i j hij ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) ht1_pos.le
  have ht1_eq : t 1 = t1 := by simp [t]
  refine ⟨1, 1, 1, 2, 2, 1, 0, σ, α, η, K, P, 1, qAv, t, 1, ?_⟩
  refine ⟨zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, by norm_num,
    by norm_num, hσ0, hσ1, hα_pos, hη0, hη, hadm, ht0, ht_mono,
    ?_, ?_, ?_, hqAv_cont.continuousOn, ?_, zero_lt_one, ?_, ?_⟩
  · intro k hk
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    simpa [t] using ht1_pos
  · intro k hk s hs
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    simp only [triggerError_apply, ht0]
    rw [ht0, ht1_eq] at hs
    exact hΞ_nonneg s hs
  · intro k hk
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    simpa only [ht0, ht1_eq, triggerError_apply] using ht1_eq_sInf
  · intro k hk s _
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    simp only [triggerError_apply, ht0]
    exact hqAv_deriv s
  · rw [ht0]
    exact hqAv0_ne
  · rw [ht0]
    exact houter0

end

end Papers.arxiv_2504_07797
