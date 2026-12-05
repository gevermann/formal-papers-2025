module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumit Roy, "A mathematical model to predict
   growth and treatment for UPS cancer", arXiv:2512.21620 (v3),
   https://arxiv.org/abs/2512.21620. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2512_21620.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Postoperative Recovery Dynamics and Biomarker-Driven Phase Transition

This module formalizes the postoperative recovery analysis in Sections 4.1, 4.2, and 4.3 of
Sumit Roy, *A mathematical model to predict growth and treatment for UPS cancer*
(`arXiv:2512.21620v3`, `FINAL_afterreview2_unmarked_.tex`, equations `(4.1)`–`(4.7)`):

1. **Inflammatory phase solution and extinction/regression thresholds (Section 4.1)**:
   Using the Bernoulli cube-root substitution `W(t) = V(t)^{1/3}`, we verify that
   `inflammatorySol r kappa Vres` solves `dV/dt = r V - κ V^{2/3}` whenever `W(t) ≥ 0`, establish
   uniqueness of positive solutions on `[0, T)`, prove strict monotonic decay and finite-time
   extinction at `T_ext = (3 / |r|) ln(1 + |r| V_res^{1/3} / κ)` when `r < 0`, and prove that
   for `r > 0`, `V_threshold = (κ / r)^3` is an unstable threshold: trajectories below it regress
   to zero in finite time `(3 / r) ln(κ / (κ - r V_res^{1/3}))`, while super-threshold
   trajectories stay strictly positive, solve `(4.1)` for all `t ≥ 0`, increase strictly on
   `[0, ∞)`, and diverge to `+∞`.
2. **Proliferative phase equilibrium, attraction, and stability (Section 4.2, `(4.4)`)**:
   For `G(V) = r_p V (1 - V / K) - γ V^{3/4} + η V^{1/2}` with `r_p, K, γ, η > 0` and `G(K) < 0`,
   we prove `lim_{V → 0⁺} G(V) / V = +∞` and obtain a positive equilibrium `V_c ∈ (0, K)` via the
   Intermediate Value Theorem. In `v3` (`FINAL_afterreview2_unmarked_.tex:757-821`), the authors
   removed the earlier false uniqueness/global-attraction claim and added the hypothesis
   `G'(V_c) < 0`, **but** lines 771–772 and 810–819 still state the erroneous sign
   `+ (1/2) r_p (1 - V_c / K)` in `α = -G'(V_c)` (and `- (1/2) r_p (1 - V_c / K)` in `G'(V_c)`).
   We establish the exact root derivative identities
   `f'(V_c) = -r_p / K - (1/4) γ V_c^{-5/4} + (r_p / (2 V_c))(1 - V_c / K)` and
   `J = G'(V_c) = -r_p V_c / K - (1/4) γ V_c^{-1/4} + (1/2) r_p (1 - V_c / K)`, prove that
   `-G'(V_c)` is strictly smaller than the source formula whenever `V_c ∈ (0, K)`
   (`proliferative_linearizedRate_strict_lt_source_formula`), and exhibit the concrete `v3`
   counterexample `(r_p, K, γ, η) = (1, 1, 1, 17/64)` at `V_c = 1/16` satisfying `G(1) < 0`,
   `G(1/16) = 0`, and `G'(1/16) = -3/32 < 0` yet `-G'(1/16) = 3/32 ≠ 33/32`
   (`proliferative_v3_alpha_formula_counterexample`). We also retain the local exponential
   stability theorem under `G'(V_c) < 0`, the sufficient global attraction regime
   `γ ≤ 2 η K^{-1/4}`, and the multi-equilibrium witness `(1, 1, 19/32, 1/16)`.
3. **Biomarker-driven phase transition and 10%–90% transition width (Section 4.3)**:
   We verify the first-order IL-6 kinetics `dc/dt = β - μ c` and its asymptotic convergence
   `c(t) → β / μ` as `t → +∞`, prove `[0, 1]` bounds and `C^∞` regularity of the composite
   Hill–logistic switch `φ(t)` and hybrid vector field `(1 - φ(t)) G_inf(V) + φ(t) G_pro(V)` on
   `[0, ∞) × (0, ∞)` (`contDiffOn_hybridRecoveryRhs_ups`), and prove that `t_{10} = t_0 - (ln 9)/k`
   and `t_{90} = t_0 + (ln 9)/k` uniquely attain `1/10` and `9/10`, giving `Δt = 2 (ln 9) / k` with
   `4.394 / k < Δt < 4.395 / k` for `k > 0`.

## Main declarations

* `inflammatoryExtinctionTime`, `inflammatoryThreshold`, `inflammatory_immune_clearance`,
  `strictAntiOn_inflammatorySol_subthreshold`, `strictMonoOn_inflammatorySol_superthreshold`:
  finite-time extinction, sub-threshold regression, and super-threshold growth in Section 4.1.
* `proliferative_exists_equilibrium`, `deriv_proliferativePerCapita_of_eq_zero`,
  `deriv_proliferativeRhs_of_eq_zero`, `proliferative_unique_and_global_attracting`,
  `proliferative_locally_exp_stable`, `proliferative_multiple_equilibria_witness`,
  `proliferative_linearizedRate_strict_lt_source_formula`,
  `proliferative_v3_alpha_formula_counterexample`: equilibrium, attraction, stability, sign
  refutation of the `v3` `α` formula, and multi-equilibrium sharpness in Section 4.2.
* `hasDerivAt_biomarkerSol_ode`, `tendsto_biomarkerSol_atTop`, `compositeSwitch_mem_Icc`,
  `contDiffOn_compositeSwitch`, `contDiffOn_hybridRecoveryRhs_ups`, `logisticTransitionWidth_eq`,
  `logisticTransitionWidth_bounds`: biomarker kinetics, switch/hybrid regularity, and transition
  width in Section 4.3.

## Source correspondence

* Theorem 4.1, Theorem 4.2, and Theorem 4.3, equations `(4.1)`–`(4.7)`, in Sections 4.1–4.3 of
  `FINAL_afterreview2_unmarked_.tex` (`arXiv:2512.21620v3`).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_21620

open Filter Set Topology
open scoped ContDiff intervalIntegral

/-! ### Section 4.1: Inflammatory Phase Solution -/

/-- Finite extinction time `T_ext = (3 / |r|) ln(1 + |r| V_res^{1/3} / κ)` in the immune-dominated
postoperative inflammatory phase (`r < 0`). -/
def inflammatoryExtinctionTime (r kappa Vres : ℝ) : ℝ :=
  (3 / |r|) * Real.log (1 + |r| * Vres ^ ((1 : ℝ) / 3) / kappa)

/-- Defining formula for `inflammatoryExtinctionTime`. -/
lemma inflammatoryExtinctionTime_def (r kappa Vres : ℝ) :
    inflammatoryExtinctionTime r kappa Vres =
      (3 / |r|) * Real.log (1 + |r| * Vres ^ ((1 : ℝ) / 3) / kappa) := by
  rfl

/-- Unstable equilibrium volume threshold `V_threshold = (κ / r)^3` in the postoperative
inflammatory phase when `r > 0`. -/
def inflammatoryThreshold (r kappa : ℝ) : ℝ :=
  (kappa / r) ^ 3

/-- Defining formula for `inflammatoryThreshold`. -/
lemma inflammatoryThreshold_def (r kappa : ℝ) :
    inflammatoryThreshold r kappa = (kappa / r) ^ 3 := by
  rfl

/-- At `t = 0`, the cube-root linear solution equals `V_res^{1/3}`. -/
lemma inflammatoryCubeRootSol_zero (r kappa Vres : ℝ) :
    inflammatoryCubeRootSol r kappa Vres 0 = Vres ^ ((1 : ℝ) / 3) := by
  simp only [inflammatoryCubeRootSol_apply, mul_zero, zero_div, Real.exp_zero, mul_one,
    sub_add_cancel]

/-- At `t = 0`, for `V_res ≥ 0`, the inflammatory volume trajectory equals `V_res`. -/
lemma inflammatorySol_zero (r kappa : ℝ) {Vres : ℝ} (hVres : 0 ≤ Vres) :
    inflammatorySol r kappa Vres 0 = Vres := by
  simp only [inflammatorySol_apply, inflammatoryCubeRootSol_zero]
  rw [← Real.rpow_mul_natCast hVres]; norm_num

/-- The cube-root substitution `W(t) = inflammatoryCubeRootSol r kappa Vres t` satisfies the
linear non-homogeneous ODE `dW/dt = (r / 3) W - κ / 3` whenever `r ≠ 0`. -/
lemma hasDerivAt_inflammatoryCubeRootSol {r : ℝ} (hr : r ≠ 0) (kappa Vres t : ℝ) :
    HasDerivAt (inflammatoryCubeRootSol r kappa Vres)
      ((r / 3) * inflammatoryCubeRootSol r kappa Vres t - kappa / 3) t := by
  have hlin : HasDerivAt (fun s ↦ r * s / 3) (r / 3) t := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using
      ((hasDerivAt_id t).const_mul r).div_const 3
  have hsum := ((hlin.exp).const_mul (Vres ^ ((1 : ℝ) / 3) - kappa / r)).add_const (kappa / r)
  have hcancel : r * (kappa / r) = kappa := mul_div_cancel₀ kappa hr
  refine (hsum.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  · simp only [inflammatoryCubeRootSol_apply]
    calc (Vres ^ ((1 : ℝ) / 3) - kappa / r) * (Real.exp (r * t / 3) * (r / 3))
        = (r / 3) * ((Vres ^ ((1 : ℝ) / 3) - kappa / r) * Real.exp (r * t / 3)) +
            (r * (kappa / r) - kappa) / 3 := by rw [hcancel]; ring
      _ = (r / 3) * ((Vres ^ ((1 : ℝ) / 3) - kappa / r) * Real.exp (r * t / 3) + kappa / r) -
            kappa / 3 := by ring
  · simp only [inflammatoryCubeRootSol_apply]

/-- Whenever `r ≠ 0` and `W(t) = inflammatoryCubeRootSol r kappa Vres t ≥ 0`,
`V(t) = inflammatorySol r kappa Vres t` solves the inflammatory phase ODE
`dV/dt = r V - κ V^{2/3}` at `t`. -/
lemma hasDerivAt_inflammatorySol {r : ℝ} (hr : r ≠ 0) (kappa Vres t : ℝ)
    (hW : 0 ≤ inflammatoryCubeRootSol r kappa Vres t) :
    HasDerivAt (inflammatorySol r kappa Vres)
      (inflammatoryRhs r kappa (inflammatorySol r kappa Vres t)) t := by
  have hcube_rpow : ((inflammatoryCubeRootSol r kappa Vres t) ^ 3) ^ ((2 : ℝ) / 3) =
      (inflammatoryCubeRootSol r kappa Vres t) ^ 2 := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hW]; norm_num
  refine ((hasDerivAt_inflammatoryCubeRootSol hr kappa Vres t).pow 3).congr_deriv ?_
  simp only [inflammatoryRhs_apply, inflammatorySol_apply, hcube_rpow]; ring

/-- The inflammatory phase right-hand side is `C¹` on `(0, ∞)`. -/
lemma contDiffOn_inflammatoryRhs (r kappa : ℝ) :
    ContDiffOn ℝ 1 (inflammatoryRhs r kappa) (Set.Ioi 0) := by
  have h1 : ContDiffOn ℝ 1 (fun V : ℝ ↦ r * V) (Set.Ioi 0) :=
    (contDiff_const.mul contDiff_id).contDiffOn
  have h2 : ContDiffOn ℝ 1 (fun V : ℝ ↦ kappa * V ^ ((2 : ℝ) / 3)) (Set.Ioi 0) :=
    contDiffOn_const.mul (ContDiffOn.rpow_const_of_ne contDiffOn_id (fun _ hx ↦ ne_of_gt hx))
  convert h1.sub h2 using 1; ext V; simp only [inflammatoryRhs_apply]

/-- Uniqueness of positive solutions to the inflammatory phase ODE on `[0, T)`: any solution
`V` starting at `Vres` and remaining strictly positive on `[0, T)` coincides with
`inflammatorySol r kappa Vres` on `[0, T)`. -/
lemma eqOn_Ico_inflammatorySol_of_pos {r : ℝ} (hr : r ≠ 0) (kappa Vres T : ℝ)
    {V : ℝ → ℝ} (hV0 : V 0 = Vres)
    (hVsol : ∀ t ∈ Set.Ico 0 T,
      0 < V t ∧ HasDerivWithinAt V (inflammatoryRhs r kappa (V t)) (Set.Ici 0) t) :
    Set.EqOn V (inflammatorySol r kappa Vres) (Set.Ico 0 T) := by
  intro t ht
  let W₁ : ℝ → ℝ := fun s ↦ (V s) ^ ((1 : ℝ) / 3)
  let W₂ : ℝ → ℝ := inflammatoryCubeRootSol r kappa Vres
  let E : ℝ → ℝ := fun s ↦ (W₁ s - W₂ s) ^ 2
  have hV_cont : ContinuousOn V (Set.Icc 0 t) := fun s hs ↦
    ((hVsol s ⟨hs.1, hs.2.trans_lt ht.2⟩).2.continuousWithinAt).mono Set.Icc_subset_Ici_self
  have hW₁_cont : ContinuousOn W₁ (Set.Icc 0 t) :=
    hV_cont.rpow_const (fun s hs ↦ Or.inl (hVsol s ⟨hs.1, hs.2.trans_lt ht.2⟩).1.ne')
  have hW₂_cont : ContinuousOn W₂ (Set.Icc 0 t) := fun s _ ↦
    (hasDerivAt_inflammatoryCubeRootSol hr kappa Vres s).continuousAt.continuousWithinAt
  have hE_cont : ContinuousOn E (Set.Icc 0 t) := (hW₁_cont.sub hW₂_cont).pow 2
  have hE_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt E ((2 * (r / 3)) * E s) s := by
    intro s hs
    have hs_Ico : s ∈ Set.Ico 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hVs_pos := (hVsol s hs_Ico).1
    have hVs : HasDerivAt V (inflammatoryRhs r kappa (V s)) s :=
      (hVsol s hs_Ico).2.hasDerivAt (mem_of_superset (Ioi_mem_nhds hs.1) Ioi_subset_Ici_self)
    have hW₁s : HasDerivAt W₁ ((r / 3) * W₁ s - kappa / 3) s := by
      have hcomp := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 3) (Or.inl hVs_pos.ne')).comp s hVs
      have hp1 : (V s) ^ ((1 : ℝ) / 3 - 1) * V s = W₁ s := by
        calc (V s) ^ ((1 : ℝ) / 3 - 1) * V s
            = (V s) ^ ((1 : ℝ) / 3 - 1) * (V s) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (V s) ^ (((1 : ℝ) / 3 - 1) + 1) := (Real.rpow_add hVs_pos _ _).symm
          _ = (V s) ^ ((1 : ℝ) / 3) := by ring_nf
      have hp2 : (V s) ^ ((1 : ℝ) / 3 - 1) * (V s) ^ ((2 : ℝ) / 3) = 1 := by
        rw [← Real.rpow_add hVs_pos]; norm_num
      refine hcomp.congr_deriv ?_
      simp only [inflammatoryRhs_apply]
      calc (1 / 3 : ℝ) * (V s) ^ ((1 : ℝ) / 3 - 1) * (r * V s - kappa * (V s) ^ ((2 : ℝ) / 3))
          = (r / 3) * ((V s) ^ ((1 : ℝ) / 3 - 1) * V s) -
              (kappa / 3) * ((V s) ^ ((1 : ℝ) / 3 - 1) * (V s) ^ ((2 : ℝ) / 3)) := by ring
        _ = (r / 3) * W₁ s - kappa / 3 := by rw [hp1, hp2]; ring
    have hdiff := (hW₁s.sub (hasDerivAt_inflammatoryCubeRootSol hr kappa Vres s)).pow 2
    refine hdiff.congr_deriv ?_
    simp only [Pi.sub_apply, Nat.cast_ofNat, E]; ring
  have hE0 : E 0 = 0 := by
    simp only [E, W₁, W₂, hV0, inflammatoryCubeRootSol_zero, sub_self, sq_eq_zero_iff]
  have hEt := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE_cont
    (fun s hs ↦ (hE_deriv s hs).differentiableAt) hE0 (fun _ _ ↦ sq_nonneg _)
    (fun s hs ↦ by rw [(hE_deriv s hs).deriv]) (right_mem_Icc.mpr ht.1)
  have hW_eq : (V t) ^ ((1 : ℝ) / 3) = inflammatoryCubeRootSol r kappa Vres t :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp hEt)
  calc V t = ((V t) ^ ((1 : ℝ) / 3)) ^ 3 := by
        rw [← Real.rpow_mul_natCast (hVsol t ht).1.le]; norm_num
    _ = inflammatorySol r kappa Vres t := by simp only [inflammatorySol_apply, hW_eq]

/-- For `r < 0`, `κ > 0`, and `V_res > 0`, the finite extinction time `T_ext` is positive. -/
lemma inflammatoryExtinctionTime_pos {r kappa Vres : ℝ} (hr : r < 0) (hkappa : 0 < kappa)
    (hVres : 0 < Vres) :
    0 < inflammatoryExtinctionTime r kappa Vres := by
  rw [inflammatoryExtinctionTime_def]
  have habs : 0 < |r| := abs_pos.mpr hr.ne
  have hpow : 0 < Vres ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hVres _
  have harg : 1 < 1 + |r| * Vres ^ ((1 : ℝ) / 3) / kappa := by
    have : 0 < |r| * Vres ^ ((1 : ℝ) / 3) / kappa := by positivity
    linarith
  exact mul_pos (div_pos (by norm_num) habs) (Real.log_pos harg)

/-- Rewriting `inflammatoryCubeRootSol` in terms of `|r| = -r` when `r < 0`. -/
lemma inflammatoryCubeRootSol_eq_of_neg {r : ℝ} (hr : r < 0) (kappa Vres t : ℝ) :
    inflammatoryCubeRootSol r kappa Vres t =
      (Vres ^ ((1 : ℝ) / 3) + kappa / |r|) * Real.exp (-|r| * t / 3) - kappa / |r| := by
  simp only [inflammatoryCubeRootSol_apply, abs_of_neg hr]
  rw [div_neg, show -(-r) * t / 3 = r * t / 3 by ring]; ring

/-- When `r < 0`, `κ > 0`, and `V_res ≥ 0`, the cube-root trajectory vanishes at `T_ext`. -/
lemma inflammatoryCubeRootSol_extinction {r kappa Vres : ℝ} (hr : r < 0) (hkappa : 0 < kappa)
    (hVres : 0 ≤ Vres) :
    inflammatoryCubeRootSol r kappa Vres (inflammatoryExtinctionTime r kappa Vres) = 0 := by
  rw [inflammatoryCubeRootSol_eq_of_neg hr, inflammatoryExtinctionTime_def]
  have habs : 0 < |r| := abs_pos.mpr hr.ne
  have hpow : 0 ≤ Vres ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hVres _
  have harg_pos : 0 < 1 + |r| * Vres ^ ((1 : ℝ) / 3) / kappa := by positivity
  have hexp_arg : -|r| * ((3 / |r|) * Real.log (1 + |r| * Vres ^ ((1 : ℝ) / 3) / kappa)) / 3 =
      -Real.log (1 + |r| * Vres ^ ((1 : ℝ) / 3) / kappa) := by field_simp [habs.ne']
  rw [hexp_arg, Real.exp_neg, Real.exp_log harg_pos]
  field_simp [habs.ne', hkappa.ne', harg_pos.ne']; ring

/-- When `r < 0`, `κ > 0`, and `V_res ≥ 0`, the tumor volume trajectory reaches `0` at `T_ext`. -/
lemma inflammatorySol_extinction {r kappa Vres : ℝ} (hr : r < 0) (hkappa : 0 < kappa)
    (hVres : 0 ≤ Vres) :
    inflammatorySol r kappa Vres (inflammatoryExtinctionTime r kappa Vres) = 0 := by
  simp only [inflammatorySol_apply, inflammatoryCubeRootSol_extinction hr hkappa hVres]; norm_num

/-- When `r < 0`, `κ > 0`, and `V_res ≥ 0`, `inflammatoryCubeRootSol` is strictly decreasing
on `ℝ`. -/
lemma strictAnti_inflammatoryCubeRootSol_of_neg {r kappa Vres : ℝ} (hr : r < 0)
    (hkappa : 0 < kappa) (hVres : 0 ≤ Vres) :
    StrictAnti (inflammatoryCubeRootSol r kappa Vres) := by
  intro t₁ t₂ ht
  rw [inflammatoryCubeRootSol_eq_of_neg hr, inflammatoryCubeRootSol_eq_of_neg hr]
  have habs : 0 < |r| := abs_pos.mpr hr.ne
  have hpow : 0 ≤ Vres ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hVres _
  have hcoeff : 0 < Vres ^ ((1 : ℝ) / 3) + kappa / |r| := by positivity
  have hexp : Real.exp (-|r| * t₂ / 3) < Real.exp (-|r| * t₁ / 3) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  linarith [mul_lt_mul_of_pos_left hexp hcoeff]

/-- When `r < 0`, `κ > 0`, and `V_res ≥ 0`, `inflammatorySol` is strictly decreasing on
`[0, T_ext]`. -/
lemma strictAntiOn_inflammatorySol_of_neg {r kappa Vres : ℝ} (hr : r < 0)
    (hkappa : 0 < kappa) (hVres : 0 ≤ Vres) :
    StrictAntiOn (inflammatorySol r kappa Vres)
      (Set.Icc 0 (inflammatoryExtinctionTime r kappa Vres)) := by
  intro t₁ _ t₂ _ ht
  simp only [inflammatorySol_apply]
  exact Odd.strictMono_pow (by decide : Odd 3)
    (strictAnti_inflammatoryCubeRootSol_of_neg hr hkappa hVres ht)

/-- For `r < 0`, `κ > 0`, and `V_res ≥ 0`, `inflammatoryCubeRootSol` is strictly positive on
`[0, T_ext)`. -/
lemma inflammatoryCubeRootSol_pos_of_lt_extinction {r kappa Vres t : ℝ} (hr : r < 0)
    (hkappa : 0 < kappa) (hVres : 0 ≤ Vres)
    (ht : t < inflammatoryExtinctionTime r kappa Vres) :
    0 < inflammatoryCubeRootSol r kappa Vres t :=
  (inflammatoryCubeRootSol_extinction hr hkappa hVres).symm.trans_lt
    (strictAnti_inflammatoryCubeRootSol_of_neg hr hkappa hVres ht)

/-- Complete immune-dominated inflammatory regime (`r < 0`, `κ > 0`, `V_res > 0`):
the extinction time `T_ext` is positive, `inflammatorySol` solves the inflammatory ODE on
`[0, T_ext)`, is strictly decreasing on `[0, T_ext]`, and converges to `0` at `T_ext`. -/
theorem inflammatory_immune_clearance {r kappa Vres : ℝ} (hr : r < 0) (hkappa : 0 < kappa)
    (hVres : 0 < Vres) :
    let Text := inflammatoryExtinctionTime r kappa Vres
    0 < Text ∧
    inflammatorySol r kappa Vres 0 = Vres ∧
    (∀ t ∈ Set.Ico 0 Text,
      0 < inflammatorySol r kappa Vres t ∧
      HasDerivAt (inflammatorySol r kappa Vres)
        (inflammatoryRhs r kappa (inflammatorySol r kappa Vres t)) t) ∧
    StrictAntiOn (inflammatorySol r kappa Vres) (Set.Icc 0 Text) ∧
    inflammatorySol r kappa Vres Text = 0 ∧
    Filter.Tendsto (inflammatorySol r kappa Vres) (nhds Text) (nhds 0) := by
  intro Text
  refine ⟨inflammatoryExtinctionTime_pos hr hkappa hVres,
    inflammatorySol_zero r kappa hVres.le, fun t ht ↦ ?_,
    strictAntiOn_inflammatorySol_of_neg hr hkappa hVres.le,
    inflammatorySol_extinction hr hkappa hVres.le, ?_⟩
  · have hWpos := inflammatoryCubeRootSol_pos_of_lt_extinction hr hkappa hVres.le ht.2
    exact ⟨by simp only [inflammatorySol_apply]; exact pow_pos hWpos 3,
      hasDerivAt_inflammatorySol hr.ne kappa Vres t hWpos.le⟩
  · rw [← inflammatorySol_extinction hr hkappa hVres.le]
    refine Continuous.tendsto ?_ Text
    have hWcont : Continuous (inflammatoryCubeRootSol r kappa Vres) := by
      rw [inflammatoryCubeRootSol_def]; fun_prop
    rw [inflammatorySol_def]; exact hWcont.pow 3

/-- When `r > 0` and `κ > 0`, the inflammatory threshold `V_threshold = (κ / r)^3` is positive. -/
lemma inflammatoryThreshold_pos {r kappa : ℝ} (hr : 0 < r) (hkappa : 0 < kappa) :
    0 < inflammatoryThreshold r kappa := by
  rw [inflammatoryThreshold_def]; positivity

/-- When `r > 0` and `κ > 0`, `V_threshold = (κ / r)^3` is an equilibrium of the inflammatory
phase ODE. -/
lemma inflammatoryRhs_inflammatoryThreshold {r kappa : ℝ} (hr : 0 < r) (hkappa : 0 < kappa) :
    inflammatoryRhs r kappa (inflammatoryThreshold r kappa) = 0 := by
  rw [inflammatoryThreshold_def, inflammatoryRhs_apply]
  have hrpow : ((kappa / r) ^ 3) ^ ((2 : ℝ) / 3) = (kappa / r) ^ 2 := by
    rw [← Real.rpow_natCast (kappa / r) 3, ← Real.rpow_mul (div_nonneg hkappa.le hr.le)]; norm_num
  rw [hrpow]; field_simp [hr.ne']; ring

/-- When `r > 0`, `κ > 0`, and `0 < V_res < V_threshold`, hypoxic cell death dominates positive
net growth: `inflammatorySol` solves the inflammatory ODE on `[0, T_reg)`, decreases strictly
on `[0, T_reg]`, and vanishes at `T_reg = (3 / r) ln(κ / (κ - r V_res^{1/3})) > 0`. -/
theorem strictAntiOn_inflammatorySol_subthreshold {r kappa Vres : ℝ} (hr : 0 < r)
    (hkappa : 0 < kappa) (hVres : 0 < Vres) (hlt : Vres < inflammatoryThreshold r kappa) :
    let Treg := (3 / r) * Real.log (kappa / (kappa - r * Vres ^ ((1 : ℝ) / 3)))
    0 < Treg ∧
    (∀ t ∈ Set.Ico 0 Treg,
      0 < inflammatorySol r kappa Vres t ∧
      HasDerivAt (inflammatorySol r kappa Vres)
        (inflammatoryRhs r kappa (inflammatorySol r kappa Vres t)) t) ∧
    StrictAntiOn (inflammatorySol r kappa Vres) (Set.Icc 0 Treg) ∧
    inflammatorySol r kappa Vres Treg = 0 := by
  intro Treg
  rw [inflammatoryThreshold_def] at hlt
  have hpow_lt : Vres ^ ((1 : ℝ) / 3) < kappa / r := by
    by_contra hge; push Not at hge
    have hcub := pow_le_pow_left₀ (div_nonneg hkappa.le hr.le) hge 3
    rw [← Real.rpow_mul_natCast hVres.le] at hcub; norm_num at hcub; linarith
  have hcoeff_neg : Vres ^ ((1 : ℝ) / 3) - kappa / r < 0 := sub_neg.mpr hpow_lt
  have hpow_pos : 0 < Vres ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hVres _
  have hden_pos : 0 < kappa - r * Vres ^ ((1 : ℝ) / 3) := by
    have := (lt_div_iff₀' hr).mp hpow_lt; linarith
  have hratio_gt : 1 < kappa / (kappa - r * Vres ^ ((1 : ℝ) / 3)) := by
    rw [one_lt_div hden_pos]; linarith [mul_pos hr hpow_pos]
  have hW_anti : StrictAnti (inflammatoryCubeRootSol r kappa Vres) := by
    intro t₁ t₂ ht
    simp only [inflammatoryCubeRootSol_apply]
    have hexp := Real.exp_lt_exp.mpr (show r * t₁ / 3 < r * t₂ / 3 by nlinarith)
    linarith [mul_lt_mul_of_neg_left hexp hcoeff_neg]
  have hW_Treg : inflammatoryCubeRootSol r kappa Vres Treg = 0 := by
    simp only [inflammatoryCubeRootSol_apply, Treg]
    have hexp_arg :
        r * ((3 / r) * Real.log (kappa / (kappa - r * Vres ^ ((1 : ℝ) / 3)))) / 3 =
          Real.log (kappa / (kappa - r * Vres ^ ((1 : ℝ) / 3))) := by field_simp [hr.ne']
    rw [hexp_arg, Real.exp_log (zero_lt_one.trans hratio_gt)]
    have hden' : kappa - Vres ^ ((1 : ℝ) / 3) * r ≠ 0 := by linarith
    field_simp [hr.ne', hden']; ring
  refine ⟨mul_pos (div_pos (by norm_num) hr) (Real.log_pos hratio_gt), fun t ht ↦ ?_,
    fun t₁ _ t₂ _ ht ↦ ?_, ?_⟩
  · have hWpos : 0 < inflammatoryCubeRootSol r kappa Vres t := hW_Treg.symm.trans_lt (hW_anti ht.2)
    exact ⟨by simp only [inflammatorySol_apply]; exact pow_pos hWpos 3,
      hasDerivAt_inflammatorySol hr.ne' kappa Vres t hWpos.le⟩
  · simp only [inflammatorySol_apply]; exact Odd.strictMono_pow (by decide : Odd 3) (hW_anti ht)
  · simp only [inflammatorySol_apply, hW_Treg]; norm_num

/-- When `r > 0`, `κ > 0`, and `V_threshold < V_res`, net inflammatory growth dominates hypoxia:
`inflammatorySol` stays strictly positive and solves `(4.1)` for all `t ≥ 0`, is strictly
increasing on `[0, ∞)`, and diverges to `+∞` as `t → +∞`, justifying that `V_threshold` is an
unstable threshold. -/
theorem strictMonoOn_inflammatorySol_superthreshold {r kappa Vres : ℝ} (hr : 0 < r)
    (hkappa : 0 < kappa) (hgt : inflammatoryThreshold r kappa < Vres) :
    (∀ t ≥ 0,
      0 < inflammatorySol r kappa Vres t ∧
      HasDerivAt (inflammatorySol r kappa Vres)
        (inflammatoryRhs r kappa (inflammatorySol r kappa Vres t)) t) ∧
    StrictMonoOn (inflammatorySol r kappa Vres) (Set.Ici 0) ∧
    Filter.Tendsto (inflammatorySol r kappa Vres) Filter.atTop Filter.atTop := by
  have hVres : 0 < Vres := (inflammatoryThreshold_pos hr hkappa).trans hgt
  rw [inflammatoryThreshold_def] at hgt
  have hpow_gt : kappa / r < Vres ^ ((1 : ℝ) / 3) := by
    by_contra hle; push Not at hle
    have hcub := pow_le_pow_left₀ (Real.rpow_nonneg hVres.le _) hle 3
    rw [← Real.rpow_mul_natCast hVres.le] at hcub; norm_num at hcub; linarith
  have hcoeff_pos : 0 < Vres ^ ((1 : ℝ) / 3) - kappa / r := sub_pos.mpr hpow_gt
  have hW_pos : ∀ t : ℝ, 0 < inflammatoryCubeRootSol r kappa Vres t := fun t ↦ by
    simp only [inflammatoryCubeRootSol_apply]
    have hexp : 0 < Real.exp (r * t / 3) := Real.exp_pos _
    have hkr : 0 < kappa / r := div_pos hkappa hr
    positivity
  have hW_mono : StrictMono (inflammatoryCubeRootSol r kappa Vres) := by
    intro t₁ t₂ ht
    simp only [inflammatoryCubeRootSol_apply]
    have hexp := Real.exp_lt_exp.mpr (show r * t₁ / 3 < r * t₂ / 3 by nlinarith)
    linarith [mul_lt_mul_of_pos_left hexp hcoeff_pos]
  have hW_atTop :
      Filter.Tendsto (inflammatoryCubeRootSol r kappa Vres) Filter.atTop Filter.atTop := by
    rw [inflammatoryCubeRootSol_def, Filter.tendsto_atTop]
    intro B
    have hlin : Filter.Tendsto (fun t : ℝ ↦ r * t / 3) Filter.atTop Filter.atTop :=
      (Filter.tendsto_id.const_mul_atTop hr).atTop_div_const (by norm_num)
    have hexp := Filter.Tendsto.const_mul_atTop hcoeff_pos (Real.tendsto_exp_atTop.comp hlin)
    filter_upwards [Filter.tendsto_atTop.mp hexp (B - kappa / r)] with t ht
    dsimp only [Function.comp_apply] at ht
    linarith
  refine ⟨fun t _ ↦ ⟨by simp only [inflammatorySol_apply]; exact pow_pos (hW_pos t) 3,
      hasDerivAt_inflammatorySol hr.ne' kappa Vres t (hW_pos t).le⟩,
    fun t₁ _ t₂ _ ht ↦ ?_, ?_⟩
  · simp only [inflammatorySol_apply]; exact Odd.strictMono_pow (by decide : Odd 3) (hW_mono ht)
  · rw [inflammatorySol_def]; exact (Filter.tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hW_atTop

/-! ### Section 4.2: Asymptotic Stability of the Proliferative Phase -/

/-- When `K > 0` and `G(K) < 0`, the per-capita growth rate `f(K) = G(K) / K` is negative. -/
lemma proliferativePerCapita_K_neg {rp K gamma eta : ℝ} (hK : 0 < K)
    (hGK : proliferativeRhs rp K gamma eta K < 0) :
    proliferativePerCapita rp K gamma eta K < 0 := by
  rw [proliferativeRhs_eq_mul_perCapita rp K gamma eta hK] at hGK
  exact (mul_neg_iff.mp hGK).resolve_right (fun h ↦ not_lt.mpr hK.le h.1) |>.2

/-- As `V → 0⁺`, the angiogenic term `η V^{-1/2}` dominates `-γ V^{-1/4}`, so the per-capita
proliferative growth rate diverges to `+∞`. -/
lemma tendsto_proliferativePerCapita_nhdsGT_zero {rp K gamma eta : ℝ} (hrp : 0 < rp)
    (hK : 0 < K) (heta : 0 < eta) :
    Filter.Tendsto (proliferativePerCapita rp K gamma eta) (nhdsWithin 0 (Set.Ioi 0))
      Filter.atTop := by
  rw [Filter.tendsto_atTop]; intro B
  let W0 : ℝ := max 1 ((gamma + max B 0) / eta)
  have hW0_ge1 : 1 ≤ W0 := le_max_left _ _
  have hW0_pos : 0 < W0 := zero_lt_one.trans_le hW0_ge1
  let delta : ℝ := min K ((1 / W0) ^ 4)
  rw [(nhdsWithin_hasBasis Metric.nhds_basis_ball (Set.Ioi (0 : ℝ))).eventually_iff]
  refine ⟨delta, lt_min hK (pow_pos (one_div_pos.mpr hW0_pos) 4), fun V hV ↦ ?_⟩
  have hV_pos : 0 < V := hV.2
  have hV_dist : V < delta := by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hV_pos] using hV.1
  have hVK : V < K := hV_dist.trans_le (min_le_left _ _)
  have hV_bound : V < (1 / W0) ^ 4 := hV_dist.trans_le (min_le_right _ _)
  let u : ℝ := V ^ ((1 : ℝ) / 4)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hV_pos _
  have hu_lt : u < 1 / W0 := by
    by_contra hge; push Not at hge
    have hpow4 := pow_le_pow_left₀ (one_div_nonneg.mpr hW0_pos.le) hge 4
    have hu4 : u ^ 4 = V := by dsimp [u]; rw [← Real.rpow_mul_natCast hV_pos.le]; norm_num
    linarith
  let w : ℝ := u⁻¹
  have hw_gt : W0 < w := (lt_inv_comm₀ hW0_pos hu_pos).mpr (by simpa [one_div] using hu_lt)
  have hw_ge1 : 1 ≤ w := hW0_ge1.trans hw_gt.le
  have hrpow14 : V ^ (-(1 : ℝ) / 4) = w := by
    rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring, Real.rpow_neg hV_pos.le]
  have hrpow12 : V ^ (-(1 : ℝ) / 2) = w ^ 2 := by
    rw [show -(1 : ℝ) / 2 = (-((1 : ℝ) / 4)) * 2 by ring, Real.rpow_mul hV_pos.le,
      Real.rpow_neg hV_pos.le]; norm_cast
  have hlog_nonneg : 0 ≤ rp * (1 - V / K) :=
    mul_nonneg hrp.le (sub_nonneg.mpr ((div_lt_one hK).mpr hVK).le)
  have hlin_ge : max B 0 ≤ eta * w - gamma := by
    have h2 : gamma + max B 0 ≤ eta * W0 := (div_le_iff₀' heta).mp (le_max_right _ _)
    linarith [mul_lt_mul_of_pos_left hw_gt heta]
  have hquad : B ≤ eta * w ^ 2 - gamma * w := by
    have hnonneg : 0 ≤ eta * w - gamma := (le_max_right B 0).trans hlin_ge
    calc B ≤ 1 * (eta * w - gamma) := by linarith [le_max_left B 0]
      _ ≤ w * (eta * w - gamma) := mul_le_mul_of_nonneg_right hw_ge1 hnonneg
      _ = eta * w ^ 2 - gamma * w := by ring
  simp only [proliferativePerCapita_apply, hrpow14, hrpow12]; linarith

/-- Helper extracting a point `a ∈ (0, b)` where `B ≤ f a` from `lim_{V → 0⁺} f(V) = +∞`. -/
private lemma exists_pos_lt_of_tendsto_nhdsGT_atTop {f : ℝ → ℝ}
    (hlim : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop) {b : ℝ} (hb : 0 < b)
    (B : ℝ) :
    ∃ a ∈ Set.Ioo 0 b, B ≤ f a := by
  obtain ⟨delta, hdelta, hball⟩ :=
    (nhdsWithin_hasBasis Metric.nhds_basis_ball (Set.Ioi (0 : ℝ))).eventually_iff.mp
      (Filter.tendsto_atTop.mp hlim B)
  let a : ℝ := min (b / 2) (delta / 2)
  have ha_pos : 0 < a := lt_min (half_pos hb) (half_pos hdelta)
  have ha_lt_b : a < b := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hb)
  have ha_dist : a < delta := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hdelta)
  refine ⟨a, ⟨ha_pos, ha_lt_b⟩, hball ⟨?_, ha_pos⟩⟩
  simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ha_pos] using ha_dist

/-- The per-capita proliferative growth rate is continuous on `(0, ∞)`. -/
lemma continuousOn_proliferativePerCapita (rp K gamma eta : ℝ) :
    ContinuousOn (proliferativePerCapita rp K gamma eta) (Set.Ioi 0) := by
  have h1 : ContinuousOn (fun V : ℝ ↦ rp * (1 - V / K)) (Set.Ioi 0) := by fun_prop
  have h2 : ContinuousOn (fun V : ℝ ↦ gamma * V ^ (-(1 : ℝ) / 4)) (Set.Ioi 0) :=
    continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id (fun _ hx ↦ Or.inl (ne_of_gt hx)))
  have h3 : ContinuousOn (fun V : ℝ ↦ eta * V ^ (-(1 : ℝ) / 2)) (Set.Ioi 0) :=
    continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id (fun _ hx ↦ Or.inl (ne_of_gt hx)))
  convert (h1.sub h2).add h3 using 1; ext V; simp only [Pi.add_apply, Pi.sub_apply,
    proliferativePerCapita_apply]

/-- Existence of a positive equilibrium `V_c ∈ (0, K)` for the proliferative phase ODE whenever
`r_p, K, γ, η > 0` and `G(K) < 0`. -/
theorem proliferative_exists_equilibrium {rp K gamma eta : ℝ} (hrp : 0 < rp) (hK : 0 < K)
    (heta : 0 < eta) (hGK : proliferativeRhs rp K gamma eta K < 0) :
    ∃ Vc ∈ Set.Ioo 0 K,
      proliferativePerCapita rp K gamma eta Vc = 0 ∧
      proliferativeRhs rp K gamma eta Vc = 0 := by
  have hfK := proliferativePerCapita_K_neg hK hGK
  obtain ⟨a, ha_Ioo, hfa_ge⟩ := exists_pos_lt_of_tendsto_nhdsGT_atTop
    (tendsto_proliferativePerCapita_nhdsGT_zero hrp hK heta) hK 1
  have hcont : ContinuousOn (proliferativePerCapita rp K gamma eta) (Set.Icc a K) :=
    (continuousOn_proliferativePerCapita rp K gamma eta).mono
      (fun _ hx ↦ lt_of_lt_of_le ha_Ioo.1 hx.1)
  obtain ⟨Vc, hVc_Icc, hVc_zero⟩ :=
    intermediate_value_Icc' ha_Ioo.2.le hcont ⟨hfK.le, (zero_lt_one.trans_le hfa_ge).le⟩
  have hVc_Ioo : Vc ∈ Set.Ioo 0 K :=
    ⟨lt_of_lt_of_le ha_Ioo.1 hVc_Icc.1,
      lt_of_le_of_ne hVc_Icc.2 (fun h ↦ by linarith [h ▸ hVc_zero])⟩
  exact ⟨Vc, hVc_Ioo, hVc_zero,
    by rw [proliferativeRhs_eq_mul_perCapita rp K gamma eta hVc_Ioo.1, hVc_zero, mul_zero]⟩

/-- Exact derivative of the per-capita proliferative growth rate `f(V)` at any positive root
`f(V) = 0`. -/
lemma deriv_proliferativePerCapita_of_eq_zero {rp K gamma eta V : ℝ} (hV : 0 < V)
    (hroot : proliferativePerCapita rp K gamma eta V = 0) :
    deriv (proliferativePerCapita rp K gamma eta) V =
      -rp / K - ((1 : ℝ) / 4) * gamma * V ^ (-(5 : ℝ) / 4) +
        (rp / (2 * V)) * (1 - V / K) := by
  rw [(hasDerivAt_proliferativePerCapita hV).deriv]
  have heta_eq : eta * V ^ (-(1 : ℝ) / 2) = gamma * V ^ (-(1 : ℝ) / 4) - rp * (1 - V / K) := by
    simp only [proliferativePerCapita_apply] at hroot; linarith
  have hpow1 : V ^ (-(1 : ℝ) / 2) * V⁻¹ = V ^ (-(3 : ℝ) / 2) := by
    rw [← Real.rpow_neg_one V, ← Real.rpow_add hV]; norm_num
  have hpow2 : V ^ (-(1 : ℝ) / 4) * V⁻¹ = V ^ (-(5 : ℝ) / 4) := by
    rw [← Real.rpow_neg_one V, ← Real.rpow_add hV]; norm_num
  have hsub : ((1 : ℝ) / 2) * eta * V ^ (-(3 : ℝ) / 2) =
      ((1 : ℝ) / 2) * gamma * V ^ (-(5 : ℝ) / 4) - (rp / (2 * V)) * (1 - V / K) := by
    calc ((1 : ℝ) / 2) * eta * V ^ (-(3 : ℝ) / 2)
        = (((1 : ℝ) / 2) * V⁻¹) * (eta * V ^ (-(1 : ℝ) / 2)) := by rw [← hpow1]; ring
      _ = (((1 : ℝ) / 2) * V⁻¹) * (gamma * V ^ (-(1 : ℝ) / 4) - rp * (1 - V / K)) := by
            rw [heta_eq]
      _ = ((1 : ℝ) / 2) * gamma * (V ^ (-(1 : ℝ) / 4) * V⁻¹) -
            (rp / (2 * V)) * (1 - V / K) := by field_simp [hV.ne']
      _ = ((1 : ℝ) / 2) * gamma * V ^ (-(5 : ℝ) / 4) - (rp / (2 * V)) * (1 - V / K) := by
            rw [hpow2]
  linarith

/-- Exact Jacobian `J = G'(V)` of the proliferative phase vector field at any positive root
`f(V) = 0`. -/
lemma deriv_proliferativeRhs_of_eq_zero {rp K gamma eta V : ℝ} (hV : 0 < V)
    (hroot : proliferativePerCapita rp K gamma eta V = 0) :
    deriv (proliferativeRhs rp K gamma eta) V =
      -rp * V / K - ((1 : ℝ) / 4) * gamma * V ^ (-(1 : ℝ) / 4) +
        ((1 : ℝ) / 2) * rp * (1 - V / K) := by
  rw [(hasDerivAt_proliferativeRhs hV).deriv, hroot, zero_add]
  have hf' := deriv_proliferativePerCapita_of_eq_zero hV hroot
  rw [(hasDerivAt_proliferativePerCapita hV).deriv] at hf'
  rw [hf']
  have hpow : V * V ^ (-(5 : ℝ) / 4) = V ^ (-(1 : ℝ) / 4) := by
    calc V * V ^ (-(5 : ℝ) / 4) = V ^ (1 : ℝ) * V ^ (-(5 : ℝ) / 4) := by rw [Real.rpow_one]
      _ = V ^ ((1 : ℝ) + -(5 : ℝ) / 4) := (Real.rpow_add hV _ _).symm
      _ = V ^ (-(1 : ℝ) / 4) := by norm_num
  calc V * (-rp / K - ((1 : ℝ) / 4) * gamma * V ^ (-(5 : ℝ) / 4) + (rp / (2 * V)) * (1 - V / K))
      = -rp * V / K - ((1 : ℝ) / 4) * gamma * (V * V ^ (-(5 : ℝ) / 4)) +
          ((1 : ℝ) / 2) * rp * (1 - V / K) := by field_simp [hV.ne']
    _ = -rp * V / K - ((1 : ℝ) / 4) * gamma * V ^ (-(1 : ℝ) / 4) +
          ((1 : ℝ) / 2) * rp * (1 - V / K) := by rw [hpow]

/-- Exact comparison with the `v3` source formula for `α = -G'(V_c)`: for every positive
equilibrium `V_c ∈ (0, K)` with `r_p, K > 0`, the true decay rate `-G'(V_c)` is strictly smaller
than `r_p V_c / K + (1/4) γ V_c^{-1/4} + (1/2) r_p (1 - V_c / K)` (in fact it equals the same
expression with `- (1/2) r_p (1 - V_c / K)`). -/
theorem proliferative_linearizedRate_strict_lt_source_formula {rp K : ℝ} (hrp : 0 < rp)
    (hK : 0 < K) (gamma eta : ℝ) {Vc : ℝ} (hVc : Vc ∈ Set.Ioo 0 K)
    (hroot : proliferativePerCapita rp K gamma eta Vc = 0) :
    -deriv (proliferativeRhs rp K gamma eta) Vc <
      rp * Vc / K + (1 / 4 : ℝ) * gamma * Vc ^ (-(1 : ℝ) / 4) +
        (1 / 2 : ℝ) * rp * (1 - Vc / K) := by
  have hJ := deriv_proliferativeRhs_of_eq_zero hVc.1 hroot
  have hneg : -rp * Vc / K = -(rp * Vc / K) := by ring
  have hsub : 0 < 1 - Vc / K := sub_pos.mpr ((div_lt_one hK).mpr hVc.2)
  have hpos : 0 < (1 / 2 : ℝ) * rp * (1 - Vc / K) := mul_pos (mul_pos (by norm_num) hrp) hsub
  linarith

/-- At any equilibrium `V ≥ K / 3`, the Jacobian `G'(V)` is strictly negative. -/
lemma deriv_proliferativeRhs_neg_of_third_le {rp K gamma eta V : ℝ} (hrp : 0 < rp) (hK : 0 < K)
    (hgamma : 0 < gamma) (hV_lo : K / 3 ≤ V)
    (hroot : proliferativePerCapita rp K gamma eta V = 0) :
    deriv (proliferativeRhs rp K gamma eta) V < 0 := by
  have hV : 0 < V := lt_of_lt_of_le (by positivity) hV_lo
  rw [deriv_proliferativeRhs_of_eq_zero hV hroot]
  have hgam_pos : 0 < ((1 : ℝ) / 4) * gamma * V ^ (-(1 : ℝ) / 4) := by
    have := Real.rpow_pos_of_pos hV (-(1 : ℝ) / 4); positivity
  have hlin : ((1 : ℝ) / 2) * rp * (1 - V / K) ≤ rp * V / K := by
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 2 * K by positivity)
    rw [show (2 * K) * (((1 : ℝ) / 2) * rp * (1 - V / K)) = rp * (K - V) by field_simp [hK.ne'],
      show (2 * K) * (rp * V / K) = 2 * rp * V by field_simp [hK.ne']]
    nlinarith
  have hneg_div : -rp * V / K = -(rp * V / K) := by ring
  linarith

/-- Pointwise negative derivative of `proliferativePerCapita` on `(0, K)` when
`γ ≤ 2 η K^{-1/4}`. -/
private lemma deriv_proliferativePerCapita_neg_of_reg {rp K gamma eta V : ℝ} (hrp : 0 < rp)
    (hK : 0 < K) (heta : 0 < eta) (hreg : gamma ≤ 2 * eta * K ^ (-(1 : ℝ) / 4))
    (hV : V ∈ Set.Ioo 0 K) :
    deriv (proliferativePerCapita rp K gamma eta) V < 0 := by
  rw [(hasDerivAt_proliferativePerCapita hV.1).deriv]
  have hV_pow_gt := Real.rpow_lt_rpow_of_neg hV.1 hV.2 (by norm_num : (-(1 : ℝ) / 4) < 0)
  have hbracket : gamma - 2 * eta * V ^ (-(1 : ℝ) / 4) < 0 := by
    linarith [mul_lt_mul_of_pos_left hV_pow_gt (by positivity : 0 < 2 * eta)]
  have hpow : V ^ (-(5 : ℝ) / 4) * V ^ (-(1 : ℝ) / 4) = V ^ (-(3 : ℝ) / 2) := by
    rw [← Real.rpow_add hV.1]; norm_num
  have hsplit : ((1 : ℝ) / 4) * gamma * V ^ (-(5 : ℝ) / 4) -
      ((1 : ℝ) / 2) * eta * V ^ (-(3 : ℝ) / 2) =
      ((1 : ℝ) / 4) * V ^ (-(5 : ℝ) / 4) * (gamma - 2 * eta * V ^ (-(1 : ℝ) / 4)) := by
    rw [← hpow]; ring
  have hpow54 : 0 < V ^ (-(5 : ℝ) / 4) := Real.rpow_pos_of_pos hV.1 _
  have hterm : ((1 : ℝ) / 4) * V ^ (-(5 : ℝ) / 4) * (gamma - 2 * eta * V ^ (-(1 : ℝ) / 4)) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hbracket
  have hrpK : 0 < rp / K := div_pos hrp hK
  have hneg_div : -rp / K = -(rp / K) := by ring
  linarith

/-- Under the monotonicity condition `γ ≤ 2 η K^{-1/4}`, the per-capita proliferative growth rate
is strictly decreasing on `(0, K]`. -/
lemma strictAntiOn_proliferativePerCapita_of_reg {rp K gamma eta : ℝ} (hrp : 0 < rp)
    (hK : 0 < K) (heta : 0 < eta) (hreg : gamma ≤ 2 * eta * K ^ (-(1 : ℝ) / 4)) :
    StrictAntiOn (proliferativePerCapita rp K gamma eta) (Set.Ioc 0 K) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 K)
    ((continuousOn_proliferativePerCapita rp K gamma eta).mono Set.Ioc_subset_Ioi_self) ?_
  intro V hV; rw [interior_Ioc] at hV
  exact deriv_proliferativePerCapita_neg_of_reg hrp hK heta hreg hV

/-- Scalar barrier comparison on `[0, t]` via the Mean Value Theorem. -/
private lemma le_of_hasDerivAt_nonpos_of_gt {y y' : ℝ → ℝ} {t B : ℝ} (ht : 0 ≤ t)
    (hy : ContinuousOn y (Set.Icc 0 t)) (hyd : ∀ s ∈ Set.Ioo 0 t, HasDerivAt y (y' s) s)
    (hy0 : y 0 ≤ B) (hdec : ∀ s ∈ Set.Ioo 0 t, B < y s → y' s ≤ 0) :
    y t ≤ B := by
  by_contra hnot
  have hyt : B < y t := not_le.mp hnot
  let S : Set ℝ := {s ∈ Set.Icc 0 t | y s ≤ B}
  have hS : IsClosed S := hy.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hmem : sSup S ∈ S := hS.csSup_mem ⟨0, ⟨le_rfl, ht⟩, hy0⟩ ⟨t, fun _ hs ↦ hs.1.2⟩
  have hlt : sSup S < t := lt_of_le_of_ne hmem.1.2 (fun h ↦ by linarith [h ▸ hmem.2])
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope y y' hlt
    (hy.mono (Set.Icc_subset_Icc_left hmem.1.1))
    (fun s hs ↦ hyd s ⟨hmem.1.1.trans_lt hs.1, hs.2⟩)
  have hBc : B < y c := by
    by_contra hle
    exact (not_le_of_gt hc.1)
      (le_csSup ⟨t, fun _ h ↦ h.1.2⟩ ⟨⟨hmem.1.1.trans hc.1.le, hc.2.le⟩, not_lt.mp hle⟩)
  have hpos : 0 < (y t - y (sSup S)) / (t - sSup S) :=
    div_pos (by linarith [hmem.2]) (sub_pos.mpr hlt)
  linarith [hdec c ⟨hmem.1.1.trans_lt hc.1, hc.2⟩ hBc]

/-- Forward invariance of `[min (V 0) Vc, max (V 0) Vc] ⊆ (0, K)` for any trajectory starting
in `(0, K)` when `G > 0` on `(0, Vc)` and `G < 0` on `(Vc, K)`. -/
private lemma proliferative_traj_mem_Icc_min_max {rp K gamma eta Vc : ℝ}
    (hVc : Vc ∈ Set.Ioo 0 K)
    (hG_pos : ∀ x ∈ Set.Ioo 0 Vc, 0 < proliferativeRhs rp K gamma eta x)
    (hG_neg : ∀ x ∈ Set.Ioo Vc K, proliferativeRhs rp K gamma eta x < 0)
    {V : ℝ → ℝ} (hV0 : V 0 ∈ Set.Ioo 0 K)
    (hVsol : ∀ t ≥ 0, HasDerivAt V (proliferativeRhs rp K gamma eta (V t)) t) :
    ∀ t ≥ 0, V t ∈ Set.Icc (min (V 0) Vc) (max (V 0) Vc) := by
  let a : ℝ := min (V 0) Vc
  let b : ℝ := max (V 0) Vc
  have ha_pos : 0 < a := lt_min hV0.1 hVc.1
  have hb_lt_K : b < K := max_lt hV0.2 hVc.2
  have hV_cont : ContinuousOn V (Set.Ici 0) :=
    fun t ht ↦ (hVsol t ht).continuousAt.continuousWithinAt
  let eps : ℝ := min (a / 2) ((K - b) / 2)
  have heps_pos : 0 < eps := lt_min (half_pos ha_pos) (half_pos (sub_pos.mpr hb_lt_K))
  have ha_eps_pos : 0 < a - eps := by linarith [min_le_left (a / 2) ((K - b) / 2)]
  have hb_eps_lt_K : b + eps < K := by linarith [min_le_right (a / 2) ((K - b) / 2)]
  have hno_escape : ∀ t ≥ 0, V t ∈ Set.Ioo (a - eps) (b + eps) := by
    by_contra hnot; push Not at hnot
    let S : Set ℝ := {t ∈ Set.Ici (0 : ℝ) | V t ≤ a - eps ∨ b + eps ≤ V t}
    have hS : IsClosed S :=
      hV_cont.preimage_isClosed_of_isClosed isClosed_Ici (isClosed_Iic.union isClosed_Ici)
    obtain ⟨t₀, ht₀_nn, ht₀_out⟩ := hnot
    have ht₀_mem : t₀ ∈ S := ⟨ht₀_nn, by
      by_cases hle : V t₀ ≤ a - eps
      · exact Or.inl hle
      · exact Or.inr (by by_contra hlt; exact ht₀_out ⟨not_le.mp hle, not_le.mp hlt⟩)⟩
    let tstar : ℝ := sInf S
    have htstar_mem : tstar ∈ S := hS.csInf_mem ⟨t₀, ht₀_mem⟩ ⟨0, fun _ h ↦ h.1⟩
    have hIoo_tstar : ∀ s ∈ Set.Ioo 0 tstar, V s ∈ Set.Ioo 0 K := fun s hs ↦ by
      have hs_not : s ∉ S := notMem_of_lt_csInf hs.2 ⟨0, fun _ h ↦ h.1⟩
      have hnot_or : ¬ (V s ≤ a - eps ∨ b + eps ≤ V s) := fun h ↦ hs_not ⟨hs.1.le, h⟩
      push Not at hnot_or
      exact ⟨ha_eps_pos.trans hnot_or.1, hnot_or.2.trans hb_eps_lt_K⟩
    have hub := le_of_hasDerivAt_nonpos_of_gt htstar_mem.1 (hV_cont.mono Set.Icc_subset_Ici_self)
      (fun s hs ↦ hVsol s hs.1.le) (le_max_left _ _) (fun s hs hgt ↦
        (hG_neg (V s) ⟨(le_max_right _ _).trans_lt hgt, (hIoo_tstar s hs).2⟩).le)
    have hlb := le_of_hasDerivAt_nonpos_of_gt (y := fun r ↦ -V r) (B := -a) htstar_mem.1
      (hV_cont.neg.mono Set.Icc_subset_Ici_self) (fun s hs ↦ (hVsol s hs.1.le).neg)
      (neg_le_neg (min_le_left _ _)) (fun s hs hgt ↦ by
        have hpos := hG_pos (V s) ⟨(hIoo_tstar s hs).1,
          lt_of_lt_of_le (by linarith) (min_le_right _ _)⟩
        linarith)
    rcases htstar_mem.2 with h1 | h2 <;> linarith
  have hIoo_all : ∀ t ≥ 0, V t ∈ Set.Ioo 0 K := fun t ht ↦
    ⟨ha_eps_pos.trans (hno_escape t ht).1, (hno_escape t ht).2.trans hb_eps_lt_K⟩
  intro t ht
  have hub := le_of_hasDerivAt_nonpos_of_gt ht (hV_cont.mono Set.Icc_subset_Ici_self)
    (fun s hs ↦ hVsol s hs.1.le) (le_max_left _ _) (fun s hs hgt ↦
      (hG_neg (V s) ⟨(le_max_right _ _).trans_lt hgt, (hIoo_all s hs.1.le).2⟩).le)
  have hlb := le_of_hasDerivAt_nonpos_of_gt (y := fun r ↦ -V r) (B := -a) ht
    (hV_cont.neg.mono Set.Icc_subset_Ici_self) (fun s hs ↦ (hVsol s hs.1.le).neg)
    (neg_le_neg (min_le_left _ _)) (fun s hs hgt ↦ by
      have hpos := hG_pos (V s) ⟨(hIoo_all s hs.1.le).1,
        lt_of_lt_of_le (by linarith) (min_le_right _ _)⟩
      linarith)
  exact ⟨by linarith, hub⟩

/-- Linearization bound near an equilibrium `G(Vc) = 0`: for any `eps > 0`, there is `δ > 0`
such that `|x - Vc| < δ` implies `(x - Vc) * G x ≤ (J + eps) * (x - Vc) ^ 2`. -/
private lemma local_dissipative_of_hasDerivAt {G : ℝ → ℝ} {Vc J eps : ℝ} (hGVc : G Vc = 0)
    (hdG : HasDerivAt G J Vc) (heps : 0 < eps) :
    ∃ delta > 0, ∀ x, |x - Vc| < delta → (x - Vc) * G x ≤ (J + eps) * (x - Vc) ^ 2 := by
  have ho := hdG.isLittleO
  rw [Asymptotics.isLittleO_iff] at ho
  obtain ⟨delta, hdelta, hball⟩ := Metric.eventually_nhds_iff.mp (ho heps)
  refine ⟨delta, hdelta, fun x hx ↦ ?_⟩
  have hrem : |G x - J * (x - Vc)| ≤ eps * |x - Vc| := by
    have h1 := hball (y := x) (by rwa [Real.dist_eq])
    simpa only [hGVc, sub_zero, smul_eq_mul, mul_comm (x - Vc) J, Real.norm_eq_abs] using h1
  have hprod_rem : (x - Vc) * (G x - J * (x - Vc)) ≤ eps * (x - Vc) ^ 2 := by
    calc (x - Vc) * (G x - J * (x - Vc)) ≤ |(x - Vc) * (G x - J * (x - Vc))| := le_abs_self _
      _ = |x - Vc| * |G x - J * (x - Vc)| := abs_mul _ _
      _ ≤ |x - Vc| * (eps * |x - Vc|) := mul_le_mul_of_nonneg_left hrem (abs_nonneg _)
      _ = eps * (x - Vc) ^ 2 := by rw [← sq_abs]; ring
  have hdecomp : (x - Vc) * G x = J * (x - Vc) ^ 2 + (x - Vc) * (G x - J * (x - Vc)) := by ring
  nlinarith [sq_nonneg (x - Vc)]

/-- Exponential contraction `|V t - Vc| ≤ |V 0 - Vc| e^{-c t}` from a quadratic dissipation
inequality `(V s - Vc) * G (V s) ≤ -c * (V s - Vc)^2`. -/
private lemma abs_sub_le_exp_of_dissipative {G V : ℝ → ℝ} {Vc c : ℝ}
    (hVsol : ∀ t ≥ 0, HasDerivAt V (G (V t)) t)
    (hdiss : ∀ s ≥ 0, (V s - Vc) * G (V s) ≤ -c * (V s - Vc) ^ 2) :
    ∀ t ≥ 0, |V t - Vc| ≤ |V 0 - Vc| * Real.exp (-c * t) := by
  let W : ℝ → ℝ := fun s ↦ (V s - Vc) ^ 2
  have hV_cont : ContinuousOn V (Set.Ici 0) :=
    fun t ht ↦ (hVsol t ht).continuousAt.continuousWithinAt
  have hW_cont : ContinuousOn W (Set.Ici 0) := (hV_cont.sub continuousOn_const).pow 2
  have hW_deriv : ∀ s ≥ 0, HasDerivAt W (2 * (V s - Vc) * G (V s)) s := fun s hs ↦ by
    convert ((hVsol s hs).sub_const Vc).pow 2 using 1; simp only [Nat.cast_ofNat]; ring
  intro t ht
  have hcomp := TauCeti.le_mul_exp_integral_of_deriv_le_mul (q := fun _ ↦ -2 * c) ht
    (hW_cont.mono Set.Icc_subset_Ici_self) continuousOn_const intervalIntegrable_const
    (fun s hs ↦ hW_deriv s hs.1.le) (fun s hs ↦ by dsimp [W]; linarith [hdiss s hs.1.le])
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hcomp
  have hexp_eq : Real.exp (t * (-2 * c)) = (Real.exp (-c * t)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hexp_eq] at hcomp
  exact le_of_sq_le_sq (by simpa only [W, sq_abs, mul_pow] using hcomp) (by positivity)

/-- Global exponential contraction toward `V_c` on any compact subinterval `[a, b] ⊆ (0, K)`
containing `V_c` when `J = G'(V_c) < 0` and `(x - V_c) G(x) < 0` for `x ∈ [a, b] \ {V_c}`. -/
private lemma proliferative_tendsto_of_trap_Icc {rp K gamma eta Vc a b : ℝ}
    (hVc : Vc ∈ Set.Ioo 0 K) (ha : 0 < a) (hb : b < K)
    (hfVc : proliferativePerCapita rp K gamma eta Vc = 0)
    (hJ_neg : deriv (proliferativeRhs rp K gamma eta) Vc < 0)
    (hG_pos : ∀ x ∈ Set.Ioo 0 Vc, 0 < proliferativeRhs rp K gamma eta x)
    (hG_neg : ∀ x ∈ Set.Ioo Vc K, proliferativeRhs rp K gamma eta x < 0)
    {V : ℝ → ℝ} (htrap : ∀ t ≥ 0, V t ∈ Set.Icc a b)
    (hVsol : ∀ t ≥ 0, HasDerivAt V (proliferativeRhs rp K gamma eta (V t)) t) :
    Filter.Tendsto V Filter.atTop (nhds Vc) := by
  let G := proliferativeRhs rp K gamma eta
  let J := deriv G Vc
  have hGVc : G Vc = 0 := by
    change proliferativeRhs rp K gamma eta Vc = 0
    rw [proliferativeRhs_eq_mul_perCapita rp K gamma eta hVc.1, hfVc, mul_zero]
  have hdG : HasDerivAt G J Vc := by
    dsimp [J, G]; rw [(hasDerivAt_proliferativeRhs hVc.1).deriv]
    exact hasDerivAt_proliferativeRhs hVc.1
  have hJ_abs : |J| = -J := abs_of_neg hJ_neg
  have hJ_half_pos : 0 < |J| / 2 := by linarith
  obtain ⟨δ, hδ_pos, hnear_raw⟩ := local_dissipative_of_hasDerivAt hGVc hdG hJ_half_pos
  have hnear : ∀ x, |x - Vc| < δ → (x - Vc) * G x ≤ -(|J| / 2) * (x - Vc) ^ 2 := fun x hx ↦ by
    have h1 := hnear_raw x hx
    rw [show J + |J| / 2 = -(|J| / 2) by linarith] at h1
    exact h1
  have hG_cont : ContinuousOn G (Set.Ioi 0) :=
    (continuousOn_id.mul (continuousOn_proliferativePerCapita rp K gamma eta)).congr
      (fun x hx ↦ proliferativeRhs_eq_mul_perCapita rp K gamma eta hx)
  let Kfar : Set ℝ := Set.Icc a b ∩ (Metric.ball Vc δ)ᶜ
  have hexists_rate : ∃ c > 0, ∀ x ∈ Set.Icc a b, (x - Vc) * G x ≤ -c * (x - Vc) ^ 2 := by
    by_cases hne : Kfar.Nonempty
    · let phi : ℝ → ℝ := fun x ↦ -((x - Vc) * G x) / (x - Vc) ^ 2
      have hKfar_ne_Vc : ∀ x ∈ Kfar, x - Vc ≠ 0 := fun x hx hzero ↦
        hx.2 (by rw [Metric.mem_ball, Real.dist_eq, hzero, abs_zero]; exact hδ_pos)
      have hphi_cont : ContinuousOn phi Kfar :=
        (((continuousOn_id.sub continuousOn_const).mul
          (hG_cont.mono fun x (hx : x ∈ Kfar) ↦ lt_of_lt_of_le ha hx.1.1)).neg).div
          ((continuousOn_id.sub continuousOn_const).pow 2)
          (fun x hx ↦ pow_ne_zero 2 (hKfar_ne_Vc x hx))
      obtain ⟨xmin, hxmin_mem, hxmin_min⟩ :=
        (isCompact_Icc.inter_right Metric.isOpen_ball.isClosed_compl).exists_isMinOn hne hphi_cont
      have hxmin_Ioo : xmin ∈ Set.Ioo 0 K :=
        ⟨lt_of_lt_of_le ha hxmin_mem.1.1, lt_of_le_of_lt hxmin_mem.1.2 hb⟩
      have hxmin_prod_neg : (xmin - Vc) * G xmin < 0 := by
        rcases lt_or_gt_of_ne (sub_ne_zero.mp (hKfar_ne_Vc xmin hxmin_mem)) with hlt | hgt
        · exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (hG_pos xmin ⟨hxmin_Ioo.1, hlt⟩)
        · exact mul_neg_of_pos_of_neg (sub_pos.mpr hgt) (hG_neg xmin ⟨hgt, hxmin_Ioo.2⟩)
      have hm_pos : 0 < phi xmin :=
        div_pos (neg_pos.mpr hxmin_prod_neg) (sq_pos_of_ne_zero (hKfar_ne_Vc xmin hxmin_mem))
      refine ⟨min (|J| / 2) (phi xmin), lt_min hJ_half_pos hm_pos, fun x hx ↦ ?_⟩
      by_cases hball_x : x ∈ Metric.ball Vc δ
      · rw [Metric.mem_ball, Real.dist_eq] at hball_x
        have h1 := hnear x hball_x
        have h2 : min (|J| / 2) (phi xmin) ≤ |J| / 2 := min_le_left _ _
        nlinarith [sq_nonneg (x - Vc)]
      · have hx_far : x ∈ Kfar := ⟨hx, hball_x⟩
        have hprod_le : (x - Vc) * G x ≤ -phi xmin * (x - Vc) ^ 2 := by
          have := (le_div_iff₀ (sq_pos_of_ne_zero (hKfar_ne_Vc x hx_far))).mp (hxmin_min hx_far)
          linarith
        have h2 : min (|J| / 2) (phi xmin) ≤ phi xmin := min_le_right _ _
        nlinarith [sq_nonneg (x - Vc)]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨|J| / 2, hJ_half_pos, fun x hx ↦ hnear x ?_⟩
      have hball_x : x ∈ Metric.ball Vc δ := by
        by_contra hnot; have : x ∈ Kfar := ⟨hx, hnot⟩; rw [hne] at this; exact this
      rwa [Metric.mem_ball, Real.dist_eq] at hball_x
  obtain ⟨c, hc_pos, hc_bound⟩ := hexists_rate
  have hW_exp := abs_sub_le_exp_of_dissipative hVsol (fun s hs ↦ hc_bound (V s) (htrap s hs))
  rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [Real.norm_eq_abs]
  have htend_exp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc_pos))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using htend_exp.const_mul |V 0 - Vc|)
    (eventually_ge_atTop 0 |>.mono fun t _ ↦ abs_nonneg _)
    (eventually_ge_atTop 0 |>.mono fun t ht ↦ hW_exp t ht)

/-- Uniqueness and global asymptotic attraction on `Ω = (0, K)` under `G(K) < 0` and
`γ ≤ 2 η K^{-1/4}`: there exists a unique equilibrium `V_c ∈ (0, K)`, `G(V) > 0` on `(0, V_c)`,
`G(V) < 0` on `(V_c, K)`, and every solution starting in `(0, K)` stays in `(0, K)` and
converges to `V_c` as `t → +∞`. -/
theorem proliferative_unique_and_global_attracting {rp K gamma eta : ℝ} (hrp : 0 < rp)
    (hK : 0 < K) (heta : 0 < eta)
    (hGK : proliferativeRhs rp K gamma eta K < 0)
    (hreg : gamma ≤ 2 * eta * K ^ (-(1 : ℝ) / 4)) :
    ∃! Vc, Vc ∈ Set.Ioo 0 K ∧ proliferativeRhs rp K gamma eta Vc = 0 ∧
      (∀ V ∈ Set.Ioo 0 Vc, 0 < proliferativeRhs rp K gamma eta V) ∧
      (∀ V ∈ Set.Ioo Vc K, proliferativeRhs rp K gamma eta V < 0) ∧
      ∀ V : ℝ → ℝ, V 0 ∈ Set.Ioo 0 K →
        (∀ t ≥ 0, HasDerivAt V (proliferativeRhs rp K gamma eta (V t)) t) →
        (∀ t ≥ 0, V t ∈ Set.Ioo 0 K) ∧ Filter.Tendsto V Filter.atTop (nhds Vc) := by
  obtain ⟨Vc, hVc_Ioo, hfVc, hGVc⟩ := proliferative_exists_equilibrium hrp hK heta hGK
  have hanti := strictAntiOn_proliferativePerCapita_of_reg hrp hK heta hreg
  have hG_pos_left : ∀ x ∈ Set.Ioo 0 Vc, 0 < proliferativeRhs rp K gamma eta x := fun x hx ↦ by
    rw [proliferativeRhs_eq_mul_perCapita rp K gamma eta hx.1]
    exact mul_pos hx.1 (by
      rw [← hfVc]; exact hanti ⟨hx.1, hx.2.le.trans hVc_Ioo.2.le⟩ ⟨hVc_Ioo.1, hVc_Ioo.2.le⟩ hx.2)
  have hG_neg_right : ∀ x ∈ Set.Ioo Vc K, proliferativeRhs rp K gamma eta x < 0 := fun x hx ↦ by
    rw [proliferativeRhs_eq_mul_perCapita rp K gamma eta (hVc_Ioo.1.trans hx.1)]
    exact mul_neg_of_pos_of_neg (hVc_Ioo.1.trans hx.1) (by
      rw [← hfVc]; exact hanti ⟨hVc_Ioo.1, hVc_Ioo.2.le⟩ ⟨hVc_Ioo.1.trans hx.1, hx.2.le⟩ hx.1)
  have hJ_neg : deriv (proliferativeRhs rp K gamma eta) Vc < 0 := by
    rw [(hasDerivAt_proliferativeRhs hVc_Ioo.1).deriv, hfVc, zero_add]
    have hf' := deriv_proliferativePerCapita_neg_of_reg hrp hK heta hreg hVc_Ioo
    rw [(hasDerivAt_proliferativePerCapita hVc_Ioo.1).deriv] at hf'
    exact mul_neg_of_pos_of_neg hVc_Ioo.1 hf'
  refine ⟨Vc, ⟨hVc_Ioo, hGVc, hG_pos_left, hG_neg_right, fun V hV0 hVsol ↦ ?_⟩, ?_⟩
  · have htrap := proliferative_traj_mem_Icc_min_max hVc_Ioo hG_pos_left hG_neg_right hV0 hVsol
    exact ⟨fun t ht ↦ ⟨lt_of_lt_of_le (lt_min hV0.1 hVc_Ioo.1) (htrap t ht).1,
      lt_of_le_of_lt (htrap t ht).2 (max_lt hV0.2 hVc_Ioo.2)⟩,
      proliferative_tendsto_of_trap_Icc hVc_Ioo (lt_min hV0.1 hVc_Ioo.1)
        (max_lt hV0.2 hVc_Ioo.2) hfVc hJ_neg hG_pos_left hG_neg_right htrap hVsol⟩
  · intro Vc' ⟨hVc'_Ioo, hGVc', _⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hG_pos_left Vc' ⟨hVc'_Ioo.1, hlt⟩]
    · linarith [hG_neg_right Vc' ⟨hgt, hVc'_Ioo.2⟩]

/-- Local exponential stability of any equilibrium `V_c ∈ (0, K)` with negative Jacobian
`J = G'(V_c) < 0` (which holds automatically whenever `K / 3 ≤ V_c` or `γ ≤ 2 η K^{-1/4}`):
letting `α = -J = r_p V_c / K + (1/4) γ V_c^{-1/4} - (1/2) r_p (1 - V_c / K) > 0`, for every
`α_tilde ∈ (0, α)` there exists `δ > 0` such that `|V 0 - V_c| < δ` implies
`|V t - V_c| ≤ |V 0 - V_c| e^{-α_tilde t}` for all `t ≥ 0`. -/
theorem proliferative_locally_exp_stable {rp K gamma eta Vc : ℝ} (hVc : Vc ∈ Set.Ioo 0 K)
    (hfVc : proliferativePerCapita rp K gamma eta Vc = 0)
    {alpha_tilde : ℝ} (halpha_pos : 0 < alpha_tilde)
    (halpha_lt : alpha_tilde < -deriv (proliferativeRhs rp K gamma eta) Vc) :
    ∃ delta > 0, ∀ V : ℝ → ℝ, |V 0 - Vc| < delta →
      (∀ t ≥ 0, HasDerivAt V (proliferativeRhs rp K gamma eta (V t)) t) →
      ∀ t ≥ 0, |V t - Vc| ≤ |V 0 - Vc| * Real.exp (-alpha_tilde * t) := by
  let G := proliferativeRhs rp K gamma eta
  let J := deriv G Vc
  have hGVc : G Vc = 0 := by
    change proliferativeRhs rp K gamma eta Vc = 0
    rw [proliferativeRhs_eq_mul_perCapita rp K gamma eta hVc.1, hfVc, mul_zero]
  have hdG : HasDerivAt G J Vc := by
    dsimp [J, G]; rw [(hasDerivAt_proliferativeRhs hVc.1).deriv]
    exact hasDerivAt_proliferativeRhs hVc.1
  obtain ⟨δ₁, hδ₁_pos, hnear_raw⟩ :=
    local_dissipative_of_hasDerivAt hGVc hdG (sub_pos.mpr halpha_lt)
  let delta : ℝ := min (δ₁ / 2) (min (Vc / 2) ((K - Vc) / 2))
  have hdelta_pos : 0 < delta :=
    lt_min (half_pos hδ₁_pos) (lt_min (half_pos hVc.1) (half_pos (sub_pos.mpr hVc.2)))
  have hlocal_diss : ∀ x, |x - Vc| ≤ delta → (x - Vc) * G x ≤ -alpha_tilde * (x - Vc) ^ 2 := by
    intro x hx
    have hx_lt_δ₁ : |x - Vc| < δ₁ :=
      lt_of_le_of_lt (hx.trans (min_le_left _ _)) (half_lt_self hδ₁_pos)
    have h1 := hnear_raw x hx_lt_δ₁
    rwa [show J + (-J - alpha_tilde) = -alpha_tilde by ring] at h1
  refine ⟨delta, hdelta_pos, fun V hV0 hVsol ↦ ?_⟩
  let W : ℝ → ℝ := fun s ↦ (V s - Vc) ^ 2
  have hV_cont : ContinuousOn V (Set.Ici 0) :=
    fun t ht ↦ (hVsol t ht).continuousAt.continuousWithinAt
  have hW_cont : ContinuousOn W (Set.Ici 0) := (hV_cont.sub continuousOn_const).pow 2
  have hW_deriv : ∀ s ≥ 0, HasDerivAt W (2 * (V s - Vc) * G (V s)) s := fun s hs ↦ by
    convert ((hVsol s hs).sub_const Vc).pow 2 using 1; simp only [Nat.cast_ofNat]; ring
  have hW0_lt : W 0 < delta ^ 2 := by
    dsimp [W]; rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg (V 0 - Vc)]) hV0
  have hstay : ∀ t ≥ 0, |V t - Vc| ≤ delta := by
    by_contra hnot; push Not at hnot
    let S : Set ℝ := {t ∈ Set.Ici (0 : ℝ) | delta ^ 2 ≤ W t}
    have hS : IsClosed S := hW_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
    obtain ⟨t₀, ht₀_nn, ht₀_gt⟩ := hnot
    have ht₀_mem : t₀ ∈ S := ⟨ht₀_nn, by
      dsimp [W]; rw [← sq_abs (V t₀ - Vc)]; exact pow_le_pow_left₀ hdelta_pos.le ht₀_gt.le 2⟩
    let tstar : ℝ := sInf S
    have htstar_mem : tstar ∈ S := hS.csInf_mem ⟨t₀, ht₀_mem⟩ ⟨0, fun _ h ↦ h.1⟩
    have htstar_pos : 0 < tstar :=
      lt_of_le_of_ne htstar_mem.1 (fun h ↦ by linarith [h ▸ htstar_mem.2, hW0_lt])
    have hbefore : ∀ s ∈ Set.Ico 0 tstar, |V s - Vc| ≤ delta := fun s hs ↦ by
      have hW_lt : W s < delta ^ 2 :=
        not_le.mp (fun h ↦ notMem_of_lt_csInf hs.2 ⟨0, fun _ h ↦ h.1⟩ ⟨hs.1, h⟩)
      dsimp [W] at hW_lt; rw [← sq_abs] at hW_lt; nlinarith [abs_nonneg (V s - Vc), hdelta_pos]
    have hle_Icc : ∀ s ∈ Set.Icc 0 tstar, |V s - Vc| ≤ delta := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · have htend : Filter.Tendsto (fun r ↦ |V r - Vc|) (nhdsWithin tstar (Set.Iio tstar))
            (nhds |V tstar - Vc|) :=
          ((hVsol tstar htstar_mem.1).continuousAt.sub continuousAt_const).abs.continuousWithinAt
        exact le_of_tendsto htend
          (mem_of_superset (Ioo_mem_nhdsLT htstar_pos) fun r hr ↦ hbefore r ⟨hr.1.le, hr.2⟩)
      · exact hbefore s ⟨hs.1, hlt⟩
    have hanti : AntitoneOn W (Set.Icc 0 tstar) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 tstar)
        (hW_cont.mono Set.Icc_subset_Ici_self) (f' := fun s ↦ 2 * (V s - Vc) * G (V s))
        (fun s hs ↦ by
          rw [interior_Icc] at hs; exact (hW_deriv s (Ioo_subset_Icc_self hs).1).hasDerivWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          have h1 := hlocal_diss (V s) (hle_Icc s (Ioo_subset_Icc_self hs))
          nlinarith [sq_nonneg (V s - Vc)])
    linarith [hanti ⟨le_rfl, htstar_pos.le⟩ ⟨htstar_pos.le, le_rfl⟩ htstar_pos.le, htstar_mem.2,
      hW0_lt]
  exact abs_sub_le_exp_of_dissipative hVsol (fun s hs ↦ hlocal_diss (V s) (hstay s hs))

/-- Counterexample refuting the `v3` linearized decay-rate formula
(`FINAL_afterreview2_unmarked_.tex:771-772, 810-819`): for `(r_p, K, γ, η) = (1, 1, 1, 17/64)`
and `V_c = 1/16`, all hypotheses of Theorem 4.2 hold (`r_p, K, γ, η > 0`, `G(1) < 0`,
`V_c ∈ (0, 1)`, `G(V_c) = 0`, and `G'(V_c) = -3/32 < 0`), yet the true decay rate is
`-G'(1/16) = 3/32`, strictly different from `33/32` given by the source formula
`r_p V_c / K + (1/4) γ V_c^{-1/4} + (1/2) r_p (1 - V_c / K)`. -/
theorem proliferative_v3_alpha_formula_counterexample :
    proliferativeRhs 1 1 1 (17 / 64) 1 < 0 ∧
    (1 / 16 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
    proliferativeRhs 1 1 1 (17 / 64) (1 / 16) = 0 ∧
    deriv (proliferativeRhs 1 1 1 (17 / 64)) (1 / 16) = -3 / 32 ∧
    deriv (proliferativeRhs 1 1 1 (17 / 64)) (1 / 16) < 0 ∧
    -deriv (proliferativeRhs 1 1 1 (17 / 64)) (1 / 16) = 3 / 32 ∧
    (1 : ℝ) * (1 / 16) / 1 + (1 / 4 : ℝ) * 1 * (1 / 16 : ℝ) ^ (-(1 : ℝ) / 4) +
        (1 / 2 : ℝ) * 1 * (1 - (1 / 16 : ℝ) / 1) = 33 / 32 ∧
    -deriv (proliferativeRhs 1 1 1 (17 / 64)) (1 / 16) ≠
      (1 : ℝ) * (1 / 16) / 1 + (1 / 4 : ℝ) * 1 * (1 / 16 : ℝ) ^ (-(1 : ℝ) / 4) +
        (1 / 2 : ℝ) * 1 * (1 - (1 / 16 : ℝ) / 1) := by
  have hGK : proliferativeRhs 1 1 1 (17 / 64) 1 < 0 := by
    simp only [proliferativeRhs_apply, Real.one_rpow]; norm_num
  have hpow16_14 : ((1 / 16 : ℝ)) ^ (-(1 : ℝ) / 4) = 2 := by
    have h16 : (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16, ← Real.rpow_natCast (1 / 2 : ℝ) 4, ← Real.rpow_mul (by norm_num)]; norm_num
  have hpow16_12 : ((1 / 16 : ℝ)) ^ (-(1 : ℝ) / 2) = 4 := by
    have h16 : (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16, ← Real.rpow_natCast (1 / 2 : ℝ) 4, ← Real.rpow_mul (by norm_num)]; norm_num
  have hf16 : proliferativePerCapita 1 1 1 (17 / 64) (1 / 16) = 0 := by
    simp only [proliferativePerCapita_apply, hpow16_14, hpow16_12]; norm_num
  have hG16 : proliferativeRhs 1 1 1 (17 / 64) (1 / 16) = 0 := by
    rw [proliferativeRhs_eq_mul_perCapita 1 1 1 (17 / 64) (by norm_num), hf16, mul_zero]
  have hderiv16 : deriv (proliferativeRhs 1 1 1 (17 / 64)) (1 / 16) = -3 / 32 := by
    rw [deriv_proliferativeRhs_of_eq_zero (by norm_num) hf16, hpow16_14]; norm_num
  have hsrc : (1 : ℝ) * (1 / 16) / 1 + (1 / 4 : ℝ) * 1 * (1 / 16 : ℝ) ^ (-(1 : ℝ) / 4) +
      (1 / 2 : ℝ) * 1 * (1 - (1 / 16 : ℝ) / 1) = 33 / 32 := by
    rw [hpow16_14]; norm_num
  refine ⟨hGK, ⟨by norm_num, by norm_num⟩, hG16, hderiv16, by linarith, by linarith, hsrc, ?_⟩
  rw [hderiv16, hsrc]; norm_num

/-- Sharpness witness for Section 4.2: for `(r_p, K, γ, η) = (1, 1, 19/32, 1/16)`, the boundary
condition `G(K) < 0` holds, `V_c = 1/16 ∈ (0, 1)` is an equilibrium with strictly positive
Jacobian `G'(1/16) = 7/64 > 0`, and there exists a second distinct equilibrium in `(0, 1)`. -/
theorem proliferative_multiple_equilibria_witness :
    proliferativeRhs 1 1 (19 / 32) (1 / 16) 1 < 0 ∧
    proliferativePerCapita 1 1 (19 / 32) (1 / 16) (1 / 16) = 0 ∧
    0 < deriv (proliferativeRhs 1 1 (19 / 32) (1 / 16)) (1 / 16) ∧
    ∃ V₁ ∈ Set.Ioo (0 : ℝ) 1, V₁ ≠ 1 / 16 ∧
      proliferativePerCapita 1 1 (19 / 32) (1 / 16) V₁ = 0 := by
  have hGK : proliferativeRhs 1 1 (19 / 32) (1 / 16) 1 < 0 := by
    simp only [proliferativeRhs_apply, Real.one_rpow]; norm_num
  have hpow16_14 : ((1 / 16 : ℝ)) ^ (-(1 : ℝ) / 4) = 2 := by
    have h16 : (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16, ← Real.rpow_natCast (1 / 2 : ℝ) 4, ← Real.rpow_mul (by norm_num)]; norm_num
  have hpow16_12 : ((1 / 16 : ℝ)) ^ (-(1 : ℝ) / 2) = 4 := by
    have h16 : (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16, ← Real.rpow_natCast (1 / 2 : ℝ) 4, ← Real.rpow_mul (by norm_num)]; norm_num
  have hf16 : proliferativePerCapita 1 1 (19 / 32) (1 / 16) (1 / 16) = 0 := by
    simp only [proliferativePerCapita_apply, hpow16_14, hpow16_12]; norm_num
  have hJ16 : 0 < deriv (proliferativeRhs 1 1 (19 / 32) (1 / 16)) (1 / 16) := by
    rw [deriv_proliferativeRhs_of_eq_zero (by norm_num) hf16, hpow16_14]; norm_num
  have hpow256_14 : ((1 / 256 : ℝ)) ^ (-(1 : ℝ) / 4) = 4 := by
    have h256 : (1 / 256 : ℝ) = (1 / 4 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h256, ← Real.rpow_natCast (1 / 4 : ℝ) 4, ← Real.rpow_mul (by norm_num)]; norm_num
  have hpow256_12 : ((1 / 256 : ℝ)) ^ (-(1 : ℝ) / 2) = 16 := by
    have h256 : (1 / 256 : ℝ) = (1 / 4 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h256, ← Real.rpow_natCast (1 / 4 : ℝ) 4, ← Real.rpow_mul (by norm_num)]; norm_num
  have hf256 : proliferativePerCapita 1 1 (19 / 32) (1 / 16) (1 / 256) < 0 := by
    simp only [proliferativePerCapita_apply, hpow256_14, hpow256_12]; norm_num
  obtain ⟨a, ha_Ioo, hfa_ge⟩ := exists_pos_lt_of_tendsto_nhdsGT_atTop
    (tendsto_proliferativePerCapita_nhdsGT_zero (rp := 1) (K := 1) (gamma := 19 / 32)
      (eta := 1 / 16) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num : (0 : ℝ) < 1 / 256) 1
  have hcont : ContinuousOn (proliferativePerCapita 1 1 (19 / 32) (1 / 16)) (Set.Icc a (1 / 256)) :=
    (continuousOn_proliferativePerCapita 1 1 (19 / 32) (1 / 16)).mono
      (fun _ hx ↦ lt_of_lt_of_le ha_Ioo.1 hx.1)
  obtain ⟨V₁, hV₁_Icc, hV₁_zero⟩ := intermediate_value_Icc' ha_Ioo.2.le hcont
    ⟨hf256.le, (zero_lt_one.trans_le hfa_ge).le⟩
  exact ⟨hGK, hf16, hJ16, V₁, ⟨lt_of_lt_of_le ha_Ioo.1 hV₁_Icc.1, by linarith [hV₁_Icc.2]⟩,
    by linarith [hV₁_Icc.2], hV₁_zero⟩

/-! ### Section 4.3: Biomarker-Driven Phase Transition -/

/-- At `t = 0`, the IL-6 biomarker trajectory equals the initial concentration `c₀`. -/
lemma biomarkerSol_zero (beta mu c0 : ℝ) :
    biomarkerSol beta mu c0 0 = c0 := by
  simp only [biomarkerSol_apply, mul_zero, Real.exp_zero, mul_one, add_sub_cancel]

/-- Whenever `μ ≠ 0`, `biomarkerSol beta mu c0` solves the first-order IL-6 kinetics ODE
`dc/dt = β - μ c` for all `t : ℝ`. -/
lemma hasDerivAt_biomarkerSol_ode {mu : ℝ} (hmu : mu ≠ 0) (beta c0 t : ℝ) :
    HasDerivAt (biomarkerSol beta mu c0) (beta - mu * biomarkerSol beta mu c0 t) t := by
  convert hasDerivAt_biomarkerSol beta mu c0 t using 1
  simp only [biomarkerSol_apply]
  have hcancel : mu * (beta / mu) = beta := mul_div_cancel₀ beta hmu
  calc
    beta - mu * (beta / mu + (c0 - beta / mu) * Real.exp (-mu * t))
        = (beta - mu * (beta / mu)) - mu * (c0 - beta / mu) * Real.exp (-mu * t) := by ring
    _ = -mu * (c0 - beta / mu) * Real.exp (-mu * t) := by rw [hcancel]; ring

/-- When `μ > 0`, the IL-6 biomarker concentration converges to the steady state `β / μ` as
`t → +∞`. -/
lemma tendsto_biomarkerSol_atTop {mu : ℝ} (hmu : 0 < mu) (beta c0 : ℝ) :
    Filter.Tendsto (biomarkerSol beta mu c0) Filter.atTop (nhds (beta / mu)) := by
  have htend_exp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-mu * t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hmu))
  have htend := (htend_exp.const_mul (c0 - beta / mu)).const_add (beta / mu)
  simpa only [biomarkerSol_def, mul_zero, add_zero] using htend

/-- For `β ≥ 0`, `μ > 0`, and `c₀ ≥ 0`, the IL-6 biomarker concentration remains nonnegative for all
`t ≥ 0`. -/
lemma biomarkerSol_nonneg {beta mu c0 t : ℝ} (hbeta : 0 ≤ beta) (hmu : 0 < mu) (hc0 : 0 ≤ c0)
    (ht : 0 ≤ t) :
    0 ≤ biomarkerSol beta mu c0 t := by
  simp only [biomarkerSol_apply]
  have hexp_le : Real.exp (-mu * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 : 0 ≤ (beta / mu) * (1 - Real.exp (-mu * t)) :=
    mul_nonneg (div_nonneg hbeta hmu.le) (sub_nonneg.mpr hexp_le)
  have h2 : 0 ≤ c0 * Real.exp (-mu * t) := mul_nonneg hc0 (Real.exp_pos _).le
  linarith

/-- When `β ≥ 0`, `μ > 0`, and `β / μ ≤ c₀`, the IL-6 biomarker concentration is nonnegative for
all `t : ℝ`. -/
lemma biomarkerSol_nonneg_of_ge_steady {beta mu c0 : ℝ} (hbeta : 0 ≤ beta) (hmu : 0 < mu)
    (hc0 : beta / mu ≤ c0) (t : ℝ) :
    0 ≤ biomarkerSol beta mu c0 t := by
  simp only [biomarkerSol_apply]
  have h1 : 0 ≤ beta / mu := div_nonneg hbeta hmu.le
  have h2 : 0 ≤ (c0 - beta / mu) * Real.exp (-mu * t) :=
    mul_nonneg (sub_nonneg.mpr hc0) (Real.exp_pos _).le
  linarith

/-- For `c ≥ 0` and `θ > 0`, the Hill gating factor lies in `[0, 1]`. -/
lemma hillSwitch_mem_Icc (n : ℕ) {theta c : ℝ} (htheta : 0 < theta) (hc : 0 ≤ c) :
    0 ≤ hillSwitch n theta c ∧ hillSwitch n theta c ≤ 1 := by
  simp only [hillSwitch_apply]
  have hcn : 0 ≤ c ^ n := pow_nonneg hc n
  have htn : 0 < theta ^ n := pow_pos htheta n
  have hden : 0 < c ^ n + theta ^ n := by linarith
  exact ⟨div_nonneg hcn hden.le, (div_le_one hden).mpr (by linarith)⟩

/-- For all `k, t₀, t : ℝ`, the temporal logistic switch takes values strictly in `(0, 1)`. -/
lemma logisticSwitch_mem_Ioo (k t0 t : ℝ) :
    0 < logisticSwitch k t0 t ∧ logisticSwitch k t0 t < 1 := by
  simp only [logisticSwitch_apply]
  have hexp : 0 < Real.exp (-k * (t - t0)) := Real.exp_pos _
  have hden : 0 < 1 + Real.exp (-k * (t - t0)) := by linarith
  exact ⟨one_div_pos.mpr hden, (div_lt_one hden).mpr (by linarith)⟩

/-- For `β ≥ 0`, `μ > 0`, `c₀ ≥ 0`, and `θ > 0`, the composite switching function `φ(t)` takes
values in `[0, 1]` for all `t ≥ 0`. -/
lemma compositeSwitch_mem_Icc (n : ℕ) {theta beta mu c0 : ℝ} (hbeta : 0 ≤ beta) (hmu : 0 < mu)
    (hc0 : 0 ≤ c0) (htheta : 0 < theta) (k t0 : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ compositeSwitch n theta beta mu c0 k t0 t ∧
      compositeSwitch n theta beta mu c0 k t0 t ≤ 1 := by
  simp only [compositeSwitch_apply]
  have hhill := hillSwitch_mem_Icc n htheta (biomarkerSol_nonneg hbeta hmu hc0 ht)
  have hlog := logisticSwitch_mem_Ioo k t0 t
  refine ⟨mul_nonneg hhill.1 hlog.1.le, ?_⟩
  calc
    hillSwitch n theta (biomarkerSol beta mu c0 t) * logisticSwitch k t0 t
        ≤ 1 * logisticSwitch k t0 t := mul_le_mul_of_nonneg_right hhill.2 hlog.1.le
    _ ≤ 1 := by linarith [hlog.2]

/-- When `β ≥ 0`, `μ > 0`, `β / μ ≤ c₀`, and `θ > 0`, the composite switching function `φ(t)`
takes values in `[0, 1]` for all `t : ℝ`. -/
lemma compositeSwitch_mem_Icc_of_ge_steady (n : ℕ) {theta beta mu c0 : ℝ} (hbeta : 0 ≤ beta)
    (hmu : 0 < mu) (hc0 : beta / mu ≤ c0) (htheta : 0 < theta) (k t0 t : ℝ) :
    0 ≤ compositeSwitch n theta beta mu c0 k t0 t ∧
      compositeSwitch n theta beta mu c0 k t0 t ≤ 1 := by
  simp only [compositeSwitch_apply]
  have hhill := hillSwitch_mem_Icc n htheta (biomarkerSol_nonneg_of_ge_steady hbeta hmu hc0 t)
  have hlog := logisticSwitch_mem_Ioo k t0 t
  refine ⟨mul_nonneg hhill.1 hlog.1.le, ?_⟩
  calc
    hillSwitch n theta (biomarkerSol beta mu c0 t) * logisticSwitch k t0 t
        ≤ 1 * logisticSwitch k t0 t := mul_le_mul_of_nonneg_right hhill.2 hlog.1.le
    _ ≤ 1 := by linarith [hlog.2]

/-- Smoothness (`C^∞`) of the IL-6 biomarker trajectory `biomarkerSol beta mu c0`. -/
private lemma contDiff_biomarkerSol (beta mu c0 : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (biomarkerSol beta mu c0) := by
  have : biomarkerSol beta mu c0 = fun t ↦ beta / mu + (c0 - beta / mu) * Real.exp (-mu * t) :=
    biomarkerSol_def beta mu c0
  rw [this]
  fun_prop

/-- Smoothness (`C^∞`) of the temporal logistic switch `logisticSwitch k t0`. -/
private lemma contDiff_logisticSwitch (k t0 : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (logisticSwitch k t0) := by
  have : logisticSwitch k t0 = fun t ↦ 1 / (1 + Real.exp (-k * (t - t0))) :=
    logisticSwitch_def k t0
  rw [this]
  refine contDiff_const.div (contDiff_const.add (Real.contDiff_exp.comp (by fun_prop))) ?_
  intro t
  linarith [Real.exp_pos (-k * (t - t0))]

/-- For `β ≥ 0`, `μ > 0`, `c₀ ≥ 0`, and `θ > 0`, the composite switching function `φ(t)` is
smooth (`C^∞`) on `[0, ∞)`. -/
lemma contDiffOn_compositeSwitch (n : ℕ) {theta beta mu c0 : ℝ} (hbeta : 0 ≤ beta) (hmu : 0 < mu)
    (hc0 : 0 ≤ c0) (htheta : 0 < theta) (k t0 : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (compositeSwitch n theta beta mu c0 k t0) (Set.Ici 0) := by
  have hc_cd := contDiff_biomarkerSol beta mu c0
  have hhill_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun t ↦ hillSwitch n theta (biomarkerSol beta mu c0 t)) (Set.Ici 0) := by
    have heq : (fun t ↦ hillSwitch n theta (biomarkerSol beta mu c0 t)) =
        fun t ↦ biomarkerSol beta mu c0 t ^ n / (biomarkerSol beta mu c0 t ^ n + theta ^ n) := by
      ext t
      simp only [hillSwitch_apply]
    rw [heq]
    refine (hc_cd.pow n).contDiffOn.div ((hc_cd.pow n).add contDiff_const).contDiffOn ?_
    intro t ht
    have hnn : 0 ≤ biomarkerSol beta mu c0 t ^ n :=
      pow_nonneg (biomarkerSol_nonneg hbeta hmu hc0 ht) n
    have hpos : 0 < theta ^ n := pow_pos htheta n
    linarith
  rw [compositeSwitch_def]
  exact hhill_cd.mul (contDiff_logisticSwitch k t0).contDiffOn

/-- When `β ≥ 0`, `μ > 0`, `β / μ ≤ c₀`, and `θ > 0`, the composite switching function `φ(t)` is
smooth (`C^∞`) on all of `ℝ`, and hence the blended hybrid recovery vector field
`(1 - φ(t)) G_inf(V) + φ(t) G_pro(V)` is `C^∞` whenever `G_inf` and `G_pro` are `C^∞`. -/
lemma contDiff_compositeSwitch_and_hybridRhs {Ginf Gpro : ℝ → ℝ}
    (hGinf : ContDiff ℝ (⊤ : ℕ∞) Ginf) (hGpro : ContDiff ℝ (⊤ : ℕ∞) Gpro)
    (n : ℕ) {theta beta mu c0 : ℝ} (hbeta : 0 ≤ beta) (hmu : 0 < mu)
    (hc0 : beta / mu ≤ c0) (htheta : 0 < theta) (k t0 : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (compositeSwitch n theta beta mu c0 k t0) ∧
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦
        hybridRecoveryRhs Ginf Gpro (compositeSwitch n theta beta mu c0 k t0) p.1 p.2) := by
  have hc_cd := contDiff_biomarkerSol beta mu c0
  have hhill_cd : ContDiff ℝ (⊤ : ℕ∞)
      (fun t ↦ hillSwitch n theta (biomarkerSol beta mu c0 t)) := by
    have heq : (fun t ↦ hillSwitch n theta (biomarkerSol beta mu c0 t)) =
        fun t ↦ biomarkerSol beta mu c0 t ^ n / (biomarkerSol beta mu c0 t ^ n + theta ^ n) := by
      ext t
      simp only [hillSwitch_apply]
    rw [heq]
    refine (hc_cd.pow n).div ((hc_cd.pow n).add contDiff_const) ?_
    intro t
    have hnn : 0 ≤ biomarkerSol beta mu c0 t ^ n :=
      pow_nonneg (biomarkerSol_nonneg_of_ge_steady hbeta hmu hc0 t) n
    have hpos : 0 < theta ^ n := pow_pos htheta n
    linarith
  have hphi_cd : ContDiff ℝ (⊤ : ℕ∞) (compositeSwitch n theta beta mu c0 k t0) := by
    rw [compositeSwitch_def]
    exact hhill_cd.mul (contDiff_logisticSwitch k t0)
  refine ⟨hphi_cd, ?_⟩
  have hhyb_eq :
      (fun p : ℝ × ℝ ↦
        hybridRecoveryRhs Ginf Gpro (compositeSwitch n theta beta mu c0 k t0) p.1 p.2) =
      fun p : ℝ × ℝ ↦
        (1 - compositeSwitch n theta beta mu c0 k t0 p.1) * Ginf p.2 +
          compositeSwitch n theta beta mu c0 k t0 p.1 * Gpro p.2 := by
    ext p
    simp only [hybridRecoveryRhs_apply]
  rw [hhyb_eq]
  have hphi_fst : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ compositeSwitch n theta beta mu c0 k t0 p.1) :=
    hphi_cd.comp contDiff_fst
  exact ((contDiff_const.sub hphi_fst).mul (hGinf.comp contDiff_snd)).add
    (hphi_fst.mul (hGpro.comp contDiff_snd))

/-- For `β ≥ 0`, `μ > 0`, `c₀ ≥ 0`, and `θ > 0`, the UPS hybrid recovery vector field
`(t, V) ↦ (1 - φ(t)) G_inf(V) + φ(t) G_pro(V)` instantiating `(4.5)`–`(4.6)` with
`G_inf = inflammatoryRhs r_inf kappa` and `G_pro = proliferativeRhs rp K gamma eta` is smooth
(`C^∞`) on `[0, ∞) × (0, ∞)`. -/
lemma contDiffOn_hybridRecoveryRhs_ups (r_inf kappa rp K gamma eta : ℝ) (n : ℕ)
    {theta beta mu c0 : ℝ} (hbeta : 0 ≤ beta) (hmu : 0 < mu) (hc0 : 0 ≤ c0)
    (htheta : 0 < theta) (k t0 : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦
        hybridRecoveryRhs (inflammatoryRhs r_inf kappa) (proliferativeRhs rp K gamma eta)
          (compositeSwitch n theta beta mu c0 k t0) p.1 p.2)
      (Set.Ici 0 ×ˢ Set.Ioi 0) := by
  have hphi : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ compositeSwitch n theta beta mu c0 k t0 p.1) (Set.Ici 0 ×ˢ Set.Ioi 0) :=
    (contDiffOn_compositeSwitch n hbeta hmu hc0 htheta k t0).comp contDiff_fst.contDiffOn
      (fun _ hp ↦ hp.1)
  have hinfV : ContDiffOn ℝ (⊤ : ℕ∞) (inflammatoryRhs r_inf kappa) (Set.Ioi 0) := by
    rw [inflammatoryRhs_def]
    exact (contDiffOn_const.mul contDiffOn_id).sub
      (contDiffOn_const.mul (ContDiffOn.rpow_const_of_ne contDiffOn_id (fun _ hx ↦ ne_of_gt hx)))
  have hproV : ContDiffOn ℝ (⊤ : ℕ∞) (proliferativeRhs rp K gamma eta) (Set.Ioi 0) := by
    rw [proliferativeRhs_def]
    have hlog : ContDiffOn ℝ (⊤ : ℕ∞) (fun V : ℝ ↦ rp * V * (1 - V / K)) (Set.Ioi 0) := by
      fun_prop
    have h34 : ContDiffOn ℝ (⊤ : ℕ∞) (fun V : ℝ ↦ gamma * V ^ ((3 : ℝ) / 4)) (Set.Ioi 0) :=
      contDiffOn_const.mul (ContDiffOn.rpow_const_of_ne contDiffOn_id (fun _ hx ↦ ne_of_gt hx))
    have h12 : ContDiffOn ℝ (⊤ : ℕ∞) (fun V : ℝ ↦ eta * V ^ ((1 : ℝ) / 2)) (Set.Ioi 0) :=
      contDiffOn_const.mul (ContDiffOn.rpow_const_of_ne contDiffOn_id (fun _ hx ↦ ne_of_gt hx))
    exact (hlog.sub h34).add h12
  have hinf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ inflammatoryRhs r_inf kappa p.2)
      (Set.Ici 0 ×ˢ Set.Ioi 0) :=
    hinfV.comp contDiff_snd.contDiffOn (fun _ hp ↦ hp.2)
  have hpro : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ proliferativeRhs rp K gamma eta p.2)
      (Set.Ici 0 ×ˢ Set.Ioi 0) :=
    hproV.comp contDiff_snd.contDiffOn (fun _ hp ↦ hp.2)
  have hhyb_eq :
      (fun p : ℝ × ℝ ↦
        hybridRecoveryRhs (inflammatoryRhs r_inf kappa) (proliferativeRhs rp K gamma eta)
          (compositeSwitch n theta beta mu c0 k t0) p.1 p.2) =
      fun p : ℝ × ℝ ↦
        (1 - compositeSwitch n theta beta mu c0 k t0 p.1) * inflammatoryRhs r_inf kappa p.2 +
          compositeSwitch n theta beta mu c0 k t0 p.1 * proliferativeRhs rp K gamma eta p.2 := by
    ext p; simp only [hybridRecoveryRhs_apply]
  rw [hhyb_eq]
  exact ((contDiffOn_const.sub hphi).mul hinf).add (hphi.mul hpro)

/-- Time `t_{10} = t₀ - (ln 9) / k` at which the temporal logistic switch reaches `10%` (`0.1`). -/
def logisticTime10 (k t0 : ℝ) : ℝ :=
  t0 - Real.log 9 / k

/-- Defining formula for `logisticTime10`. -/
lemma logisticTime10_def (k t0 : ℝ) :
    logisticTime10 k t0 = t0 - Real.log 9 / k := by
  rfl

/-- Time `t_{90} = t₀ + (ln 9) / k` at which the temporal logistic switch reaches `90%` (`0.9`). -/
def logisticTime90 (k t0 : ℝ) : ℝ :=
  t0 + Real.log 9 / k

/-- Defining formula for `logisticTime90`. -/
lemma logisticTime90_def (k t0 : ℝ) :
    logisticTime90 k t0 = t0 + Real.log 9 / k := by
  rfl

/-- For `k ≠ 0`, `logisticSwitch k t0 (logisticTime10 k t0) = 1 / 10`. -/
lemma logisticSwitch_time10 {k : ℝ} (hk : k ≠ 0) (t0 : ℝ) :
    logisticSwitch k t0 (logisticTime10 k t0) = (1 : ℝ) / 10 := by
  simp only [logisticSwitch_apply, logisticTime10_def]
  have harg : -k * ((t0 - Real.log 9 / k) - t0) = Real.log 9 := by
    field_simp [hk]
    ring
  rw [harg, Real.exp_log (by norm_num)]
  norm_num

/-- For `k ≠ 0`, `logisticSwitch k t0 (logisticTime90 k t0) = 9 / 10`. -/
lemma logisticSwitch_time90 {k : ℝ} (hk : k ≠ 0) (t0 : ℝ) :
    logisticSwitch k t0 (logisticTime90 k t0) = (9 : ℝ) / 10 := by
  simp only [logisticSwitch_apply, logisticTime90_def]
  have harg : -k * ((t0 + Real.log 9 / k) - t0) = -Real.log 9 := by
    field_simp [hk]
    ring
  rw [harg, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-- For `k > 0`, the temporal logistic switch is strictly increasing on `ℝ`. -/
lemma strictMono_logisticSwitch {k : ℝ} (hk : 0 < k) (t0 : ℝ) :
    StrictMono (logisticSwitch k t0) := by
  intro t₁ t₂ ht
  simp only [logisticSwitch_apply]
  have hexp : Real.exp (-k * (t₂ - t0)) < Real.exp (-k * (t₁ - t0)) := by
    apply Real.exp_lt_exp.mpr
    nlinarith
  have hden2 : 0 < 1 + Real.exp (-k * (t₂ - t0)) := by linarith [Real.exp_pos (-k * (t₂ - t0))]
  exact one_div_lt_one_div_of_lt hden2 (by linarith)

/-- For `k > 0`, `t_{10}` is the unique time at which `logisticSwitch k t0 t = 1 / 10`. -/
lemma logisticSwitch_eq_one_tenth_iff {k : ℝ} (hk : 0 < k) (t0 t : ℝ) :
    logisticSwitch k t0 t = (1 : ℝ) / 10 ↔ t = logisticTime10 k t0 := by
  constructor
  · intro h
    rw [← logisticSwitch_time10 hk.ne' t0] at h
    exact (strictMono_logisticSwitch hk t0).injective h
  · rintro rfl
    exact logisticSwitch_time10 hk.ne' t0

/-- For `k > 0`, `t_{90}` is the unique time at which `logisticSwitch k t0 t = 9 / 10`. -/
lemma logisticSwitch_eq_nine_tenths_iff {k : ℝ} (hk : 0 < k) (t0 t : ℝ) :
    logisticSwitch k t0 t = (9 : ℝ) / 10 ↔ t = logisticTime90 k t0 := by
  constructor
  · intro h
    rw [← logisticSwitch_time90 hk.ne' t0] at h
    exact (strictMono_logisticSwitch hk t0).injective h
  · rintro rfl
    exact logisticSwitch_time90 hk.ne' t0

/-- Exact 10%–90% temporal transition width `Δt = t_{90} - t_{10} = 2 (ln 9) / k`. -/
lemma logisticTransitionWidth_eq (k t0 : ℝ) :
    logisticTime90 k t0 - logisticTime10 k t0 = 2 * Real.log 9 / k := by
  simp only [logisticTime90_def, logisticTime10_def]
  ring

/-- Numerical bracket `4.394 / k < Δt < 4.395 / k` for the 10%–90% temporal transition width
when `k > 0`. -/
lemma logisticTransitionWidth_bounds {k : ℝ} (hk : 0 < k) (t0 : ℝ) :
    4.394 / k < logisticTime90 k t0 - logisticTime10 k t0 ∧
      logisticTime90 k t0 - logisticTime10 k t0 < 4.395 / k := by
  rw [logisticTransitionWidth_eq]
  have hlog9 : 2 * Real.log 9 = 4 * Real.log 3 := by
    have h9 : (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h9, Real.log_pow]
    ring
  have hlog3 := abs_sub_le_iff.mp Real.log_three_near_10
  have hnum_lo : (4.394 : ℝ) < 2 * Real.log 9 := by
    rw [hlog9]
    linarith
  have hnum_hi : 2 * Real.log 9 < (4.395 : ℝ) := by
    rw [hlog9]
    linarith
  exact ⟨div_lt_div_of_pos_right hnum_lo hk, div_lt_div_of_pos_right hnum_hi hk⟩

end Papers.arxiv_2512_21620
