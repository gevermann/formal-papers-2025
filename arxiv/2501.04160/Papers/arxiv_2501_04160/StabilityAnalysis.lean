module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cristian F. Nino, Omkar Sudhir Patil, Christopher D. Petersen, Sean Phillips, and Warren E. Dixon,
"Collaborative Spacecraft Servicing under Partial Feedback using Lyapunov-based Deep Neural
Networks", arXiv:2501.04160 (v1), https://arxiv.org/abs/2501.04160. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.LyapunovComparison
public import Papers.arxiv_2501_04160.DecayRateBounds

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Closed-Loop Exponential UUB Stability and Uniform Signal Boundedness

This module completes the main stability theorem and signal boundedness analysis of
`arXiv:2501.04160v1` (Section 5) for arbitrary `0 < k_1`:

- Barrier-enforced forward invariance of `\mathcal{D}`, exponential Lyapunov decay
  (`\label{eq:vsol}`), exponential uniformly ultimately bounded (UUB) state envelope
  (`\label{eq:solution-1}`), and asymptotic convergence to `\mathcal{U}`
  (`lyapunov_barrier_exp_bound`).
- **Theorem 1** (`closedLoop_exponential_uub_stability`, `\label{eq:solution-1}`, lines 897–911):
  under Assumptions 1–3, collective target trackability, positive decay rate `\lambda_3 > 0`,
  feasible domain bound
  `\chi > \sqrt{(\lambda_2/\lambda_1)(\delta/\lambda_3)}\sqrt{\lambda_2/\lambda_1 + 1}`,
  and initial error state `z(t_0) \in \mathcal{S}`, the trajectory satisfies `z(t) \in \mathcal{D}`
  and `\kappa_i(t) \in \Omega` for all `t \ge t_0` and converges exponentially to `\mathcal{U}`.
- Uniform boundedness of all closed-loop, observer, filter, control, and adaptive signals
  (`closedLoop_all_signals_bounded`, lines 1035–1059).

## Main declarations

- `lyapunov_barrier_exp_bound`
- `closedLoop_exponential_uub_stability`
- `closedLoop_all_signals_bounded`

## Source correspondence

- Section 5 (`\label{eq:vsol}`, `\label{eq:vsol-1}`, `\label{eq:solution}`, lines 993–1033):
  `lyapunov_barrier_exp_bound`.
- Section 5, Theorem 1 (`\label{eq:solution-1}`, lines 897–911):
  `closedLoop_exponential_uub_stability`.
- Section 5 (`lines 1035–1059`): `closedLoop_all_signals_bounded`.
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2501_04160

/-! ### 1. Barrier Invariance and Exponential UUB Envelope (`eq:vsol`–`eq:solution-1`) -/

section BarrierComparison

/-- Barrier-enforced forward invariance of `\mathcal{D}` and exponential UUB convergence
(`\label{eq:vsol}`–`\label{eq:solution-1}`, lines 993–1033): if `z(t_0) \in \mathcal{S}`,
`\lambda_1 \Vert z \Vert^2 \le V(z) \le \lambda_2 \Vert z \Vert^2`, and
`\dot{V}(z(t)) \le -(\lambda_3 / \lambda_2) V(z(t)) + \delta` whenever `z(t) \in \mathcal{D}`,
then `z(t) \in \mathcal{D}` for all `t \ge t_0`, `V(z(t))` satisfies `\label{eq:vsol}`,
`\Vert z(t) \Vert` satisfies `\label{eq:solution-1}`, and the UUB envelope tends to
`\sqrt{(\lambda_2 / \lambda_1)(\delta / \lambda_3)}` as `t \to \infty`. -/
theorem lyapunov_barrier_exp_bound {N p : ℕ} {lam1 lam2 lam3 δ χ t0 : ℝ}
    (h1 : 0 < lam1) (h12 : lam1 ≤ lam2) (h3 : 0 < lam3) (hδ : 0 < δ)
    (hfeas : FeasibleDomainBound lam1 lam2 lam3 δ χ)
    {z : ℝ → ClosedLoopState N p} {V V' : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Ici t0))
    (hV_deriv : ∀ t ≥ t0, HasDerivWithinAt V (V' t) (Ici t) t)
    (hV_low : ∀ t ≥ t0, lam1 * (z t).normSq ≤ V t)
    (hV_up : ∀ t ≥ t0, V t ≤ lam2 * (z t).normSq)
    (hV_ineq : ∀ t ≥ t0, z t ∈ localDomain χ → V' t ≤ -(lam3 / lam2) * V t + δ)
    (hz0 : z t0 ∈ stabilizingSet lam1 lam2 lam3 δ χ) :
    (∀ t ≥ t0, V t < lam1 * χ ^ 2) ∧
    (∀ t ≥ t0, z t ∈ localDomain χ) ∧
    (∀ t ≥ t0,
      V t ≤ V t0 * Real.exp (-(lam3 / lam2) * (t - t0)) +
        ((lam2 * δ) / lam3) * (1 - Real.exp (-(lam3 / lam2) * (t - t0)))) ∧
    (∀ t ≥ t0,
      (z t).norm ≤ Real.sqrt (lam2 / lam1) *
        Real.sqrt ((z t0).norm ^ 2 * Real.exp (-(lam3 / lam2) * (t - t0)) +
          (δ / lam3) * (1 - Real.exp (-(lam3 / lam2) * (t - t0))))) ∧
    Tendsto
      (fun t ↦ Real.sqrt (lam2 / lam1) *
        Real.sqrt ((z t0).norm ^ 2 * Real.exp (-(lam3 / lam2) * (t - t0)) +
          (δ / lam3) * (1 - Real.exp (-(lam3 / lam2) * (t - t0)))))
      atTop (𝓝 (Real.sqrt ((lam2 / lam1) * (δ / lam3)))) := by
  have h2 : 0 < lam2 := lt_of_lt_of_le h1 h12
  have hprod_nn : 0 ≤ Real.sqrt ((lam2 / lam1) * (δ / lam3)) * Real.sqrt (lam2 / lam1 + 1) := by
    positivity
  have hχ_pos : 0 < χ := lt_of_le_of_lt hprod_nn hfeas
  have hrad_pos : 0 < (lam1 / lam2) * χ ^ 2 - δ / lam3 :=
    lt_trans (by positivity) (hfeas.uub_lt_radicand h1 h12 h3 hδ)
  have hz0_sq : (z t0).normSq ≤ (lam1 / lam2) * χ ^ 2 - δ / lam3 := by
    have hsq := pow_le_pow_left₀ (z t0).norm_nonneg hz0 2
    rw [(z t0).sq_norm, Real.sq_sqrt hrad_pos.le] at hsq
    exact hsq
  have hVt0_lt : V t0 < lam1 * χ ^ 2 := by
    have hmul : lam2 * (z t0).normSq ≤ lam2 * ((lam1 / lam2) * χ ^ 2 - δ / lam3) :=
      mul_le_mul_of_nonneg_left hz0_sq h2.le
    have hid : lam2 * ((lam1 / lam2) * χ ^ 2 - δ / lam3) = lam1 * χ ^ 2 - (lam2 * δ) / lam3 := by
      field_simp [h2.ne', h3.ne']
    have hpos : 0 < (lam2 * δ) / lam3 := by positivity
    linarith [hV_up t0 le_rfl]
  have hsub_D : ∀ t ≥ t0, V t ≤ lam1 * χ ^ 2 → z t ∈ localDomain χ := by
    intro t ht hVt
    have hnsq : (z t).normSq ≤ χ ^ 2 := by
      have hmul := (hV_low t ht).trans hVt
      have hdiv := div_le_div_of_nonneg_right hmul h1.le
      rwa [mul_div_cancel_left₀ _ h1.ne', mul_div_cancel_left₀ _ h1.ne'] at hdiv
    have hnsqrt := Real.sqrt_le_sqrt hnsq
    rwa [Real.sqrt_sq hχ_pos.le] at hnsqrt
  have hsteady_lt : (lam2 * δ) / lam3 < lam1 * χ ^ 2 :=
    hfeas.steady_lyapunov_lt_barrier h1 h12 h3 hδ
  have hV_lt_all : ∀ t ≥ t0, V t < lam1 * χ ^ 2 := by
    intro t ht
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := {s ∈ Icc t0 t | lam1 * χ ^ 2 ≤ V s}
    have hS_closed : IsClosed S :=
      (hV_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let tstar := sInf S
    have hmem : tstar ∈ S :=
      hS_closed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hnot⟩ ⟨t0, fun _ hs ↦ hs.1.1⟩
    have ht0_lt_star : t0 < tstar :=
      lt_of_le_of_ne hmem.1.1 (fun h ↦ by linarith [h ▸ hmem.2])
    have hbelow : ∀ s ∈ Ico t0 tstar, V s < lam1 * χ ^ 2 := by
      intro s hs
      by_contra hge
      push Not at hge
      exact (not_le_of_gt hs.2)
        (csInf_le ⟨t0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hge⟩)
    have haff : ∀ s ∈ Ico t0 tstar,
        V s ≤ V t0 * Real.exp (-(lam3 / lam2) * (s - t0)) +
          (δ / (lam3 / lam2)) * (1 - Real.exp (-(lam3 / lam2) * (s - t0))) := by
      intro s hs
      refine ODE.le_affine_exp_of_hasDerivWithinAt_le_Ico (div_pos h3 h2)
        (hV_cont.mono (fun _ hr ↦ hr.1))
        (fun r hr ↦ hV_deriv r hr.1)
        (fun r hr ↦ hV_ineq r hr.1 (hsub_D r hr.1 (hbelow r hr).le)) hs
    have hcont_at : ContinuousWithinAt V (Ico t0 tstar) tstar :=
      (hV_cont tstar hmem.1.1).mono (fun _ hs ↦ hs.1)
    have hne : (𝓝[Ico t0 tstar] tstar).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT ht0_lt_star]
      infer_instance
    have hlim_rhs : Tendsto
        (fun s ↦ V t0 * Real.exp (-(lam3 / lam2) * (s - t0)) +
          (δ / (lam3 / lam2)) * (1 - Real.exp (-(lam3 / lam2) * (s - t0))))
        (𝓝[Ico t0 tstar] tstar)
        (𝓝 (V t0 * Real.exp (-(lam3 / lam2) * (tstar - t0)) +
          (δ / (lam3 / lam2)) * (1 - Real.exp (-(lam3 / lam2) * (tstar - t0))))) :=
      ((tendsto_const_nhds.mul
        ((Real.continuous_exp.tendsto _).comp
          (tendsto_const_nhds.mul (tendsto_id.sub tendsto_const_nhds)))).add
        (tendsto_const_nhds.mul (tendsto_const_nhds.sub
          ((Real.continuous_exp.tendsto _).comp
            (tendsto_const_nhds.mul (tendsto_id.sub tendsto_const_nhds)))))).mono_left
        nhdsWithin_le_nhds
    have hVstar_le :
        V tstar ≤ V t0 * Real.exp (-(lam3 / lam2) * (tstar - t0)) +
          (δ / (lam3 / lam2)) * (1 - Real.exp (-(lam3 / lam2) * (tstar - t0))) :=
      le_of_tendsto_of_tendsto hcont_at hlim_rhs (eventually_nhdsWithin_of_forall haff)
    have hexp_pos : 0 < Real.exp (-(lam3 / lam2) * (tstar - t0)) := Real.exp_pos _
    have hexp_le_one : Real.exp (-(lam3 / lam2) * (tstar - t0)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ (lam3 / lam2) * (tstar - t0) :=
        mul_nonneg (div_pos h3 h2).le (sub_nonneg.mpr hmem.1.1)
      linarith
    have hdiv_eq : δ / (lam3 / lam2) = (lam2 * δ) / lam3 := by field_simp [h2.ne', h3.ne']
    have hconv_lt :
        V t0 * Real.exp (-(lam3 / lam2) * (tstar - t0)) +
          ((lam2 * δ) / lam3) * (1 - Real.exp (-(lam3 / lam2) * (tstar - t0))) <
        lam1 * χ ^ 2 := by
      have hterm1 :
          V t0 * Real.exp (-(lam3 / lam2) * (tstar - t0)) <
            (lam1 * χ ^ 2) * Real.exp (-(lam3 / lam2) * (tstar - t0)) :=
        mul_lt_mul_of_pos_right hVt0_lt hexp_pos
      have hterm2 :
          ((lam2 * δ) / lam3) * (1 - Real.exp (-(lam3 / lam2) * (tstar - t0))) ≤
            (lam1 * χ ^ 2) * (1 - Real.exp (-(lam3 / lam2) * (tstar - t0))) :=
        mul_le_mul_of_nonneg_right hsteady_lt.le (sub_nonneg.mpr hexp_le_one)
      linarith
    rw [hdiv_eq] at hVstar_le
    linarith [hmem.2]
  have hz_in_D : ∀ t ≥ t0, z t ∈ localDomain χ := fun t ht ↦ hsub_D t ht (hV_lt_all t ht).le
  have hV_exp : ∀ t ≥ t0,
      V t ≤ V t0 * Real.exp (-(lam3 / lam2) * (t - t0)) +
        ((lam2 * δ) / lam3) * (1 - Real.exp (-(lam3 / lam2) * (t - t0))) := by
    intro t ht
    have h1' := ODE.le_affine_exp_of_hasDerivWithinAt_le (div_pos h3 h2) hV_cont
      (fun s hs ↦ hV_deriv s hs) (fun s hs ↦ hV_ineq s hs (hz_in_D s hs)) ht
    have hdiv_eq : δ / (lam3 / lam2) = (lam2 * δ) / lam3 := by field_simp [h2.ne', h3.ne']
    rwa [hdiv_eq] at h1'
  have hz_exp : ∀ t ≥ t0,
      (z t).norm ≤ Real.sqrt (lam2 / lam1) *
        Real.sqrt ((z t0).norm ^ 2 * Real.exp (-(lam3 / lam2) * (t - t0)) +
          (δ / lam3) * (1 - Real.exp (-(lam3 / lam2) * (t - t0)))) := by
    intro t ht
    have hexp_nn : 0 ≤ Real.exp (-(lam3 / lam2) * (t - t0)) := Real.exp_nonneg _
    have hexp_le_one : Real.exp (-(lam3 / lam2) * (t - t0)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ (lam3 / lam2) * (t - t0) :=
        mul_nonneg (div_pos h3 h2).le (sub_nonneg.mpr ht)
      linarith
    have hVt0_up : V t0 ≤ lam2 * (z t0).norm ^ 2 := by
      simpa only [(z t0).sq_norm] using hV_up t0 le_rfl
    have hVt_low : lam1 * (z t).norm ^ 2 ≤ V t := by
      simpa only [(z t).sq_norm] using hV_low t ht
    have hbound :
        lam1 * (z t).norm ^ 2 ≤
          lam2 * ((z t0).norm ^ 2 * Real.exp (-(lam3 / lam2) * (t - t0)) +
            (δ / lam3) * (1 - Real.exp (-(lam3 / lam2) * (t - t0)))) := by
      calc lam1 * (z t).norm ^ 2 ≤ V t := hVt_low
        _ ≤ V t0 * Real.exp (-(lam3 / lam2) * (t - t0)) +
              ((lam2 * δ) / lam3) * (1 - Real.exp (-(lam3 / lam2) * (t - t0))) := hV_exp t ht
        _ ≤ (lam2 * (z t0).norm ^ 2) * Real.exp (-(lam3 / lam2) * (t - t0)) +
              ((lam2 * δ) / lam3) * (1 - Real.exp (-(lam3 / lam2) * (t - t0))) := by gcongr
        _ = lam2 * ((z t0).norm ^ 2 * Real.exp (-(lam3 / lam2) * (t - t0)) +
              (δ / lam3) * (1 - Real.exp (-(lam3 / lam2) * (t - t0)))) := by ring
    have hdiv :
        (z t).norm ^ 2 ≤
          (lam2 / lam1) * ((z t0).norm ^ 2 * Real.exp (-(lam3 / lam2) * (t - t0)) +
            (δ / lam3) * (1 - Real.exp (-(lam3 / lam2) * (t - t0)))) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h1]
      linarith
    have hsqrt := Real.sqrt_le_sqrt hdiv
    rw [Real.sqrt_sq (z t).norm_nonneg, Real.sqrt_mul (div_pos h2 h1).le] at hsqrt
    exact hsqrt
  have htendsto :
      Tendsto
        (fun t ↦ Real.sqrt (lam2 / lam1) *
          Real.sqrt ((z t0).norm ^ 2 * Real.exp (-(lam3 / lam2) * (t - t0)) +
            (δ / lam3) * (1 - Real.exp (-(lam3 / lam2) * (t - t0)))))
        atTop (𝓝 (Real.sqrt ((lam2 / lam1) * (δ / lam3)))) := by
    have hμ : 0 < lam3 / lam2 := div_pos h3 h2
    have harg : Tendsto (fun t ↦ -(lam3 / lam2) * (t - t0)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ)
        (tendsto_atTop_add_const_right atTop (-t0) tendsto_id)
    have hexp0 : Tendsto (fun t ↦ Real.exp (-(lam3 / lam2) * (t - t0))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp harg
    have hinner :
        Tendsto
          (fun t ↦ (z t0).norm ^ 2 * Real.exp (-(lam3 / lam2) * (t - t0)) +
            (δ / lam3) * (1 - Real.exp (-(lam3 / lam2) * (t - t0))))
          atTop (𝓝 ((z t0).norm ^ 2 * 0 + (δ / lam3) * (1 - 0))) :=
      (tendsto_const_nhds.mul hexp0).add (tendsto_const_nhds.mul (tendsto_const_nhds.sub hexp0))
    have hlim_eq :
        Real.sqrt (lam2 / lam1) * Real.sqrt ((z t0).norm ^ 2 * 0 + (δ / lam3) * (1 - 0)) =
          Real.sqrt ((lam2 / lam1) * (δ / lam3)) := by
      simp only [mul_zero, sub_zero, mul_one, zero_add]
      rw [← Real.sqrt_mul (div_pos h2 h1).le]
    rw [← hlim_eq]
    exact tendsto_const_nhds.mul (hinner.sqrt)
  exact ⟨hV_lt_all, hz_in_D, hV_exp, hz_exp, htendsto⟩

end BarrierComparison

/-! ### 2. Main Closed-Loop Theorem (`Theorem 1`) and Signal Boundedness -/

section MainTheorem

private lemma sum_norm_mul_norm_le {N : ℕ} (a c : Fin N → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, 0 ≤ c i) :
    (∑ i : Fin N, a i * c i) ≤
      Real.sqrt (∑ i : Fin N, a i ^ 2) * Real.sqrt (∑ i : Fin N, c i ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N)) a c
  have hsqrt := Real.sqrt_le_sqrt hcs
  have hsum_nn : 0 ≤ ∑ i : Fin N, a i * c i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (hc i)
  have ha2_nn : 0 ≤ ∑ i : Fin N, a i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.sqrt_sq hsum_nn, Real.sqrt_mul ha2_nn] at hsqrt
  exact hsqrt

private lemma paramInteraction_inner_comm {N p : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (x y : EuclideanSpace ℝ (Fin N × Fin p)) :
    ⟪y, (paramInteractionMatrix G p).toEuclideanLin x⟫_ℝ =
      ⟪x, (paramInteractionMatrix G p).toEuclideanLin y⟫_ℝ := by
  have hsymm := (isSymm_paramInteractionMatrix G p).eq
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply]
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm]

private lemma paramInteraction_inner_nonneg {N p : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (x : EuclideanSpace ℝ (Fin N × Fin p)) :
    0 ≤ ⟪x, (paramInteractionMatrix G p).toEuclideanLin x⟫_ℝ := by
  have hpsd := (posSemidef_paramInteractionMatrix G p).dotProduct_mulVec_nonneg x.ofLp
  rw [star_trivial] at hpsd
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply]
  rwa [dotProduct_comm]

private lemma paramInteraction_cross_term_le {N p : ℕ} [NeZero N] [NeZero p]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {k6 θbar : ℝ} (hk6 : 0 ≤ k6)
    (θtilde θstar : Fin N → EuclideanSpace ℝ (Fin p))
    (hθstar : ∀ i, ‖θstar i‖ ≤ θbar) :
    k6 * ⟪stackP θtilde, (paramInteractionMatrix G p).toEuclideanLin (stackP θstar)⟫_ℝ -
        k6 * ⟪stackP θtilde, (paramInteractionMatrix G p).toEuclideanLin (stackP θtilde)⟫_ℝ ≤
      -(1 / 2 : ℝ) * k6 * minEigParamInteraction G p * ‖stackP θtilde‖ ^ 2 +
        (1 / 2 : ℝ) * k6 * ((N : ℝ) * θbar ^ 2) * maxEigParamInteraction G p := by
  set lamJMin := minEigParamInteraction G p
  set lamJMax := maxEigParamInteraction G p
  have hlamJMin_pos : 0 < lamJMin := minEigParamInteraction_pos G p
  have hlamJMax_nn : 0 ≤ lamJMax :=
    hlamJMin_pos.le.trans (minEigParamInteraction_le_maxEigParamInteraction G p)
  have hθs_sq : ‖stackP θstar‖ ^ 2 ≤ (N : ℝ) * θbar ^ 2 := by
    rw [norm_sq_stackP]
    calc ∑ i : Fin N, ‖θstar i‖ ^ 2
        ≤ ∑ _i : Fin N, θbar ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hθstar i) 2
      _ = (N : ℝ) * θbar ^ 2 := by simp
  have hlin :
      ⟪stackP θtilde - stackP θstar,
          (paramInteractionMatrix G p).toEuclideanLin (stackP θtilde - stackP θstar)⟫_ℝ =
        ⟪stackP θtilde, (paramInteractionMatrix G p).toEuclideanLin (stackP θtilde)⟫_ℝ -
          2 * ⟪stackP θtilde, (paramInteractionMatrix G p).toEuclideanLin (stackP θstar)⟫_ℝ +
          ⟪stackP θstar, (paramInteractionMatrix G p).toEuclideanLin (stackP θstar)⟫_ℝ := by
    have hsym_ip := paramInteraction_inner_comm G (stackP θtilde) (stackP θstar)
    simp only [map_sub, inner_sub_left, inner_sub_right]
    linarith
  have hpsd := paramInteraction_inner_nonneg G (stackP θtilde - stackP θstar)
  have htilde_low :
      lamJMin * ‖stackP θtilde‖ ^ 2 ≤
        ⟪stackP θtilde, (paramInteractionMatrix G p).toEuclideanLin (stackP θtilde)⟫_ℝ :=
    (paramInteractionMatrix_rayleigh_sandwich G p (stackP θtilde)).1
  have hstar_up :
      ⟪stackP θstar, (paramInteractionMatrix G p).toEuclideanLin (stackP θstar)⟫_ℝ ≤
        lamJMax * ((N : ℝ) * θbar ^ 2) :=
    (paramInteractionMatrix_rayleigh_sandwich G p (stackP θstar)).2.trans
      (mul_le_mul_of_nonneg_left hθs_sq hlamJMax_nn)
  have h1' :
      ⟪stackP θtilde, (paramInteractionMatrix G p).toEuclideanLin (stackP θstar)⟫_ℝ -
          ⟪stackP θtilde, (paramInteractionMatrix G p).toEuclideanLin (stackP θtilde)⟫_ℝ ≤
        -(1 / 2 : ℝ) * lamJMin * ‖stackP θtilde‖ ^ 2 +
          (1 / 2 : ℝ) * ((N : ℝ) * θbar ^ 2) * lamJMax := by
    linarith only [hlin, hpsd, htilde_low, hstar_up]
  have h2' := mul_le_mul_of_nonneg_left h1' hk6
  linarith only [h2']

private lemma norm_stack3_le_sum_norm {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ‖stack3 x‖ ≤ ∑ i : Fin N, ‖x i‖ := by
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  rw [norm_sq_stack3]
  change ∑ i ∈ (Finset.univ : Finset (Fin N)), ‖x i‖ ^ 2 ≤
    (∑ i ∈ (Finset.univ : Finset (Fin N)), ‖x i‖) ^ 2
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hs_nn : 0 ≤ ∑ i ∈ s, ‖x i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have ha_nn : 0 ≤ ‖x a‖ := norm_nonneg _
    nlinarith

private lemma dPhi_coupling_term_le {N p : ℕ} [NeZero N]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {b : Fin N → ℝ} (hb : ∀ i, 0 ≤ b i)
    {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    {DΦ : Fin N → EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {LPhi k1 k3 : ℝ} (hLPhi : 0 ≤ LPhi) (hk1 : 0 ≤ k1) (hk3 : 0 ≤ k3)
    (hDΦ : ∀ i, ‖DΦ i‖ ≤ LPhi)
    (q0 q0dot : ℝ → EuclideanSpace ℝ (Fin 3))
    (q qdot ηhat ζhat ρ : Fin N → ℝ → EuclideanSpace ℝ (Fin 3))
    (θtilde : Fin N → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    let e := stack3 fun i ↦ trackingError (q0 t) (q i t)
    let r := stack3 fun i ↦ (q0dot t - qdot i t) + k1 • trackingError (q0 t) (q i t)
    let ηtilde := stack3 fun i ↦ relPosError G b C (q0 t) (fun j ↦ q j t) i - ηhat i t
    let rtilde := stack3 fun i ↦
      (relPosError G b C (q0dot t) (fun j ↦ qdot j t) i - ζhat i t) +
        k3 • (relPosError G b C (q0 t) (fun j ↦ q j t) i - ηhat i t) + ρ i t
    let ρv := stack3 fun i ↦ ρ i t
    let lamHBar := maxEigInteraction G b C
    (∑ i : Fin N, ⟪θtilde i, (DΦ i).adjoint (unstack3 r i)⟫_ℝ) +
        (-∑ i : Fin N,
          ⟪θtilde i, (DΦ i).adjoint (ζhat i t + k1 • relPosError G b C (q0 t)
            (fun j ↦ q j t) i)⟫_ℝ) ≤
      LPhi * ‖stackP θtilde‖ *
        (‖r‖ + (k1 * lamHBar * ‖e‖ + lamHBar * ‖r‖ + k3 * ‖ηtilde‖ + ‖rtilde‖ + ‖ρv‖) +
          k1 * lamHBar * ‖e‖) := by
  dsimp only
  set e := stack3 fun i ↦ trackingError (q0 t) (q i t)
  set r := stack3 fun i ↦ (q0dot t - qdot i t) + k1 • trackingError (q0 t) (q i t)
  set ηtilde := stack3 fun i ↦ relPosError G b C (q0 t) (fun j ↦ q j t) i - ηhat i t
  set rtilde := stack3 fun i ↦
    (relPosError G b C (q0dot t) (fun j ↦ qdot j t) i - ζhat i t) +
      k3 • (relPosError G b C (q0 t) (fun j ↦ q j t) i - ηhat i t) + ρ i t
  set ρv := stack3 fun i ↦ ρ i t
  set lamHBar := maxEigInteraction G b C
  have hsum_combine :
      (∑ i : Fin N, ⟪θtilde i, (DΦ i).adjoint (unstack3 r i)⟫_ℝ) +
        (-∑ i : Fin N,
          ⟪θtilde i, (DΦ i).adjoint (ζhat i t + k1 • relPosError G b C (q0 t)
            (fun j ↦ q j t) i)⟫_ℝ) ≤
      LPhi * ∑ i : Fin N, ‖θtilde i‖ *
        (‖unstack3 r i‖ + ‖ζhat i t‖ + k1 * ‖relPosError G b C (q0 t) (fun j ↦ q j t) i‖) := by
    rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1' : ⟪θtilde i, (DΦ i).adjoint (unstack3 r i)⟫_ℝ ≤
        LPhi * ‖θtilde i‖ * ‖unstack3 r i‖ := by
      have ha : ‖(DΦ i).adjoint (unstack3 r i)‖ ≤ LPhi * ‖unstack3 r i‖ := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        have hadj : ‖(DΦ i).adjoint‖ = ‖DΦ i‖ :=
          LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (DΦ i)
        rw [hadj]
        exact mul_le_mul_of_nonneg_right (hDΦ i) (norm_nonneg _)
      calc ⟪θtilde i, (DΦ i).adjoint (unstack3 r i)⟫_ℝ
          ≤ ‖θtilde i‖ * ‖(DΦ i).adjoint (unstack3 r i)‖ := real_inner_le_norm _ _
        _ ≤ ‖θtilde i‖ * (LPhi * ‖unstack3 r i‖) :=
            mul_le_mul_of_nonneg_left ha (norm_nonneg _)
        _ = LPhi * ‖θtilde i‖ * ‖unstack3 r i‖ := by ring
    have h2' :
        -⟪θtilde i, (DΦ i).adjoint
            (ζhat i t + k1 • relPosError G b C (q0 t) (fun j ↦ q j t) i)⟫_ℝ ≤
          LPhi * ‖θtilde i‖ *
            (‖ζhat i t‖ + k1 * ‖relPosError G b C (q0 t) (fun j ↦ q j t) i‖) := by
      have ha :
          ‖(DΦ i).adjoint (ζhat i t + k1 • relPosError G b C (q0 t)
              (fun j ↦ q j t) i)‖ ≤
            LPhi * (‖ζhat i t‖ + k1 * ‖relPosError G b C (q0 t) (fun j ↦ q j t) i‖) := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        have hadj : ‖(DΦ i).adjoint‖ = ‖DΦ i‖ :=
          LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (DΦ i)
        rw [hadj]
        refine mul_le_mul (hDΦ i) ?_ (norm_nonneg _) hLPhi
        calc ‖ζhat i t + k1 • relPosError G b C (q0 t) (fun j ↦ q j t) i‖
            ≤ ‖ζhat i t‖ + ‖k1 • relPosError G b C (q0 t) (fun j ↦ q j t) i‖ := norm_add_le _ _
          _ = ‖ζhat i t‖ + k1 * ‖relPosError G b C (q0 t) (fun j ↦ q j t) i‖ := by
              rw [norm_smul, Real.norm_of_nonneg hk1]
      calc -⟪θtilde i, (DΦ i).adjoint
              (ζhat i t + k1 • relPosError G b C (q0 t) (fun j ↦ q j t) i)⟫_ℝ
          ≤ ‖θtilde i‖ * ‖(DΦ i).adjoint
              (ζhat i t + k1 • relPosError G b C (q0 t) (fun j ↦ q j t) i)‖ :=
            (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
        _ ≤ ‖θtilde i‖ *
              (LPhi * (‖ζhat i t‖ + k1 * ‖relPosError G b C (q0 t) (fun j ↦ q j t) i‖)) :=
            mul_le_mul_of_nonneg_left ha (norm_nonneg _)
        _ = LPhi * ‖θtilde i‖ *
              (‖ζhat i t‖ + k1 * ‖relPosError G b C (q0 t) (fun j ↦ q j t) i‖) := by ring
    linarith only [h1', h2']
  have hθ_sq : Real.sqrt (∑ i : Fin N, ‖θtilde i‖ ^ 2) = ‖stackP θtilde‖ := by
    rw [← norm_sq_stackP, Real.sqrt_sq (norm_nonneg _)]
  have hcs1 :
      (∑ i : Fin N, ‖θtilde i‖ * ‖unstack3 r i‖) ≤ ‖stackP θtilde‖ * ‖r‖ := by
    have h1' := sum_norm_mul_norm_le (fun i ↦ ‖θtilde i‖) (fun i ↦ ‖unstack3 r i‖)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    have hr_sq : Real.sqrt (∑ i : Fin N, ‖unstack3 r i‖ ^ 2) = ‖r‖ := by
      have h := norm_sq_stack3 (unstack3 r)
      rw [stack3_unstack3] at h
      rw [← h, Real.sqrt_sq (norm_nonneg _)]
    rwa [hθ_sq, hr_sq] at h1'
  have hcs2 :
      (∑ i : Fin N, ‖θtilde i‖ * ‖ζhat i t‖) ≤ ‖stackP θtilde‖ * ‖stack3 (fun j ↦ ζhat j t)‖ := by
    have h1' := sum_norm_mul_norm_le (fun i ↦ ‖θtilde i‖) (fun i ↦ ‖ζhat i t‖)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    have hζ_sq : Real.sqrt (∑ i : Fin N, ‖ζhat i t‖ ^ 2) = ‖stack3 (fun j ↦ ζhat j t)‖ := by
      rw [← norm_sq_stack3, Real.sqrt_sq (norm_nonneg _)]
    rwa [hθ_sq, hζ_sq] at h1'
  have hcs3 :
      (∑ i : Fin N, ‖θtilde i‖ * ‖relPosError G b C (q0 t) (fun j ↦ q j t) i‖) ≤
        ‖stackP θtilde‖ * ‖stack3 (relPosError G b C (q0 t) (fun j ↦ q j t))‖ := by
    have h1' := sum_norm_mul_norm_le (fun i ↦ ‖θtilde i‖)
      (fun i ↦ ‖relPosError G b C (q0 t) (fun j ↦ q j t) i‖)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    have hη_sq : Real.sqrt (∑ i : Fin N, ‖relPosError G b C (q0 t) (fun j ↦ q j t) i‖ ^ 2) =
        ‖stack3 (relPosError G b C (q0 t) (fun j ↦ q j t))‖ := by
      rw [← norm_sq_stack3, Real.sqrt_sq (norm_nonneg _)]
    rwa [hθ_sq, hη_sq] at h1'
  have hcs_sum :
      (∑ i : Fin N, ‖θtilde i‖ *
        (‖unstack3 r i‖ + ‖ζhat i t‖ + k1 * ‖relPosError G b C (q0 t) (fun j ↦ q j t) i‖)) ≤
      ‖stackP θtilde‖ *
        (‖r‖ + ‖stack3 (fun j ↦ ζhat j t)‖ +
          k1 * ‖stack3 (relPosError G b C (q0 t) (fun j ↦ q j t))‖) := by
    have hsplit :
        (∑ i : Fin N, ‖θtilde i‖ *
          (‖unstack3 r i‖ + ‖ζhat i t‖ + k1 * ‖relPosError G b C (q0 t) (fun j ↦ q j t) i‖)) =
        (∑ i : Fin N, ‖θtilde i‖ * ‖unstack3 r i‖) +
          (∑ i : Fin N, ‖θtilde i‖ * ‖ζhat i t‖) +
          k1 * (∑ i : Fin N, ‖θtilde i‖ * ‖relPosError G b C (q0 t) (fun j ↦ q j t) i‖) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsplit]
    have hk1_hcs3 := mul_le_mul_of_nonneg_left hcs3 hk1
    linarith only [hcs1, hcs2, hk1_hcs3]
  have hζ_bd : ‖stack3 (fun j ↦ ζhat j t)‖ ≤
      k1 * lamHBar * ‖e‖ + lamHBar * ‖r‖ + k3 * ‖ηtilde‖ + ‖rtilde‖ + ‖ρv‖ :=
    norm_stack3_ζhat_le G hb C hk1 hk3 (q0 t) (q0dot t)
      (fun j ↦ q j t) (fun j ↦ qdot j t) (fun j ↦ ηhat j t) (fun j ↦ ζhat j t) (fun j ↦ ρ j t)
  have hη_bd : k1 * ‖stack3 (relPosError G b C (q0 t) (fun j ↦ q j t))‖ ≤
      k1 * lamHBar * ‖e‖ := by
    have h1 := mul_le_mul_of_nonneg_left
      (norm_stack3_relPosError_le G hb C (q0 t) (fun j ↦ q j t)) hk1
    linarith only [h1]
  calc _ ≤ LPhi * ∑ i : Fin N, ‖θtilde i‖ *
          (‖unstack3 r i‖ + ‖ζhat i t‖ + k1 * ‖relPosError G b C (q0 t) (fun j ↦ q j t) i‖) :=
        hsum_combine
    _ ≤ LPhi * (‖stackP θtilde‖ *
          (‖r‖ + ‖stack3 (fun j ↦ ζhat j t)‖ +
            k1 * ‖stack3 (relPosError G b C (q0 t) (fun j ↦ q j t))‖)) :=
        mul_le_mul_of_nonneg_left hcs_sum hLPhi
    _ ≤ LPhi * (‖stackP θtilde‖ *
          (‖r‖ + (k1 * lamHBar * ‖e‖ + lamHBar * ‖r‖ + k3 * ‖ηtilde‖ + ‖rtilde‖ + ‖ρv‖) +
            k1 * lamHBar * ‖e‖)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) hLPhi
        linarith only [hζ_bd, hη_bd]
    _ = _ := by ring

private lemma norm_θhat_le_of_closedLoop {N p : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → ℝ) {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    {Γ : Fin N → Matrix (Fin p) (Fin p) ℝ} (hΓ : ∀ i, (Γ i).PosDef)
    (DΦ : Fin N → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin p) →
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
    {θbar eps : ℝ} (hθbar : 0 < θbar) (heps : 0 < eps) (k1 : ℝ) {k6 t0 : ℝ}
    (q0 : ℝ → EuclideanSpace ℝ (Fin 3))
    (q ζhat : Fin N → ℝ → EuclideanSpace ℝ (Fin 3))
    (θhat : Fin N → ℝ → EuclideanSpace ℝ (Fin p))
    (hθhat_init : ∀ i, ‖θhat i t0‖ ≤ Real.sqrt (1 + eps) * θbar)
    (hθhat : ∀ i, ∀ t ≥ t0,
      let ηs := relPosError G b C (q0 t) (fun j ↦ q j t) i
      let κs := pack6 ηs (ζhat i t)
      let τi := (DΦ i κs (θhat i t)).adjoint (ζhat i t + k1 • ηs) -
        k6 • (θhat i t - ∑ j ∈ G.neighborFinset i, (θhat j t - θhat i t))
      HasDerivAt (θhat i) (krsticProj (Γ i) θbar eps τi (θhat i t)) t) :
    ∀ i, ∀ t ≥ t0, ‖θhat i t‖ ≤ Real.sqrt (1 + eps) * θbar := by
  intro i t ht
  let τf : ℝ → EuclideanSpace ℝ (Fin p) := fun s ↦
    (DΦ i (pack6 (relPosError G b C (q0 s) (fun j ↦ q j s) i) (ζhat i s))
      (θhat i s)).adjoint
        (ζhat i s + k1 • relPosError G b C (q0 s) (fun j ↦ q j s) i) -
      k6 • (θhat i s - ∑ j ∈ G.neighborFinset i, (θhat j s - θhat i s))
  have hcont : ContinuousOn (θhat i) (Ici t0) :=
    fun s hs ↦ (hθhat i s hs).continuousAt.continuousWithinAt
  have hderiv : ∀ s ∈ Ici t0,
      HasDerivWithinAt (θhat i) (krsticProj (Γ i) θbar eps (τf s) (θhat i s)) (Ici s) s :=
    fun s hs ↦ (hθhat i s hs).hasDerivWithinAt
  exact norm_le_of_hasDerivWithinAt_krsticProj (hΓ i) hθbar heps hcont hderiv (hθhat_init i) ht

/-- **Theorem 1** (`\label{eq:solution-1}`, `main.tex` lines 897–911):
Under Assumptions 1–3, connected communication graph `G`, collective target trackability
`IsTrackable b C`, gain condition `\lambda_3 > 0` (`0 < k_1`), and feasible domain bound
`\chi > \sqrt{(\lambda_2/\lambda_1)(\delta/\lambda_3)}\sqrt{\lambda_2/\lambda_1 + 1}`,
any closed-loop trajectory initialized in `z(t_0) \in \mathcal{S}` and
`\Vert \hat{\theta}_i(t_0) \Vert \le \sqrt{1+\varepsilon}\,\overline{\theta}` remains in the
compact domain `\mathcal{D}` for all `t \ge t_0`, keeps every Lb-DNN input `\kappa_i(t)` inside
the UAT compact ball `\Omega = \overline{B}(0, \Upsilon)`, satisfies the exponential Lyapunov
bound (`\label{eq:vsol}`) and exponential UUB norm bound (`\label{eq:solution-1}`), and converges
asymptotically to the UUB ball `\mathcal{U}`. -/
theorem closedLoop_exponential_uub_stability {N p : ℕ} [NeZero N] [NeZero p]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hG : G.Connected)
    {b : Fin N → ℝ} (hb : ∀ i, 0 ≤ b i)
    {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    (htrack : IsTrackable b C)
    {Γ : Fin N → Matrix (Fin p) (Fin p) ℝ} (hΓ : ∀ i, (Γ i).PosDef)
    {lamInvMin lamInvMax : ℝ} (hlamInvMin : 0 < lamInvMin)
    (hlow_Γ : ∀ i, lamInvMin ≤
      ((hΓ i).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩)⁻¹)
    (hhigh_Γ : ∀ i,
      ((hΓ i).isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin p) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)⁻¹ ≤ lamInvMax)
    (f0 : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3))
    (f : Fin N → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3))
    (g : Fin N → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (gInv : Fin N → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (hg_inv : ∀ i qv, g i qv * gInv i qv = 1)
    (ω : ℝ → EuclideanSpace ℝ (Fin 3))
    (Φ : Fin N → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin 3))
    (DΦ : Fin N → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin p) →
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
    (θstar : Fin N → EuclideanSpace ℝ (Fin p))
    (ε : Fin N → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3))
    (R1 : Fin N → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3))
    (happrox : ∀ i κ θhat,
      f0 κ - f i κ =
        Φ i κ θhat + DΦ i κ θhat (θstar i - θhat) + R1 i (θstar i - θhat) κ + ε i κ)
    {q0Bar q0DotBar ωBar θbar εbar M LPhi DConst eps k1 k2 k3 k4 k5 k6 χ t0 : ℝ}
    {LNN : NNReal}
    (hf0 : LipschitzOnWith LNN f0
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6))
        (max (upsilonRadius (maxEigInteraction G b C) k1 k3 χ)
          (q0Bar + q0DotBar + (k1 + 2) * χ))))
    (hf : ∀ i, LipschitzOnWith LNN (f i)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6))
        (max (upsilonRadius (maxEigInteraction G b C) k1 k3 χ)
          (q0Bar + q0DotBar + (k1 + 2) * χ))))
    (hθbar : 0 < θbar) (hM : 0 ≤ M) (hLPhi : 0 ≤ LPhi) (heps : 0 < eps)
    (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 ≤ k3) (hk4 : 0 < k4) (hk6 : 0 ≤ k6)
    (hθstar : IdealWeightsBounded θbar θstar)
    {q0 q0dot : ℝ → EuclideanSpace ℝ (Fin 3)}
    {q qdot ηhat ζhat ρ : Fin N → ℝ → EuclideanSpace ℝ (Fin 3)}
    {θhat : Fin N → ℝ → EuclideanSpace ℝ (Fin p)}
    (htarg_bd : TargetBounded q0Bar q0DotBar q0 q0dot t0)
    (hdist_bd : DisturbanceBounded ωBar ω t0)
    (hθhat_init : ∀ i, ‖θhat i t0‖ ≤ Real.sqrt (1 + eps) * θbar)
    (hR1_bd : ∀ i κ θtilde,
      ‖κ‖ ≤ upsilonRadius (maxEigInteraction G b C) k1 k3 χ →
        ‖θstar i - θtilde‖ ≤ Real.sqrt (1 + eps) * θbar →
          ‖R1 i θtilde κ‖ ≤ (M / 2) * ‖θtilde‖ ^ 2)
    (hε_bd : ∀ i κ,
      ‖κ‖ ≤ upsilonRadius (maxEigInteraction G b C) k1 k3 χ → ‖ε i κ‖ ≤ εbar)
    (hDΦ_bd : ∀ i κ th,
      ‖κ‖ ≤ upsilonRadius (maxEigInteraction G b C) k1 k3 χ →
        ‖th‖ ≤ Real.sqrt (1 + eps) * θbar → ‖DΦ i κ th‖ ≤ LPhi)
    (hh_bd : ∀ κ : Fin N → EuclideanSpace ℝ (Fin 6),
      (∀ i, ‖κ i‖ ≤ upsilonRadius (maxEigInteraction G b C) k1 k3 χ) →
        ‖stack3 fun i ↦ f0 (κ i) - f i (κ i)‖ ≤ DConst)
    (htarg : ∀ t ≥ t0, TargetDynamics f0 q0 q0dot t)
    (hserv : ∀ i, ∀ t ≥ t0, ServicerDynamics (f i) (g i) ω (q i) (qdot i)
      (fun s ↦
        let ηs := relPosError G b C (q0 s) (fun j ↦ q j s) i
        let ηtildes := ηs - ηhat i s
        let κs := pack6 ηs (ζhat i s)
        distributedController (gInv i (q i s)) (Φ i κs (θhat i s)) k1 k2 k3
          ηs (ζhat i s) ηtildes (ρ i s)) t)
    (hobs : ∀ t ≥ t0, DistributedObserver G b C g k3 k4 k5 q
      (fun i s ↦ relPosError G b C (q0 s) (fun j ↦ q j s) i) ηhat ζhat ρ
      (fun i s ↦
        let ηs := relPosError G b C (q0 s) (fun j ↦ q j s) i
        let ηtildes := ηs - ηhat i s
        let κs := pack6 ηs (ζhat i s)
        distributedController (gInv i (q i s)) (Φ i κs (θhat i s)) k1 k2 k3
          ηs (ζhat i s) ηtildes (ρ i s)) t)
    (hρ : ∀ i, ∀ t ≥ t0,
      let ηs := fun j s ↦ relPosError G b C (q0 s) (fun l ↦ q l s) j
      let ηdots := fun j s ↦ relPosError G b C (q0dot s) (fun l ↦ qdot l s) j
      let ηtildes := fun j s ↦ ηs j s - ηhat j s
      let rtildes := fun j s ↦ (ηdots j s - ζhat j s) + k3 • ηtildes j s + ρ j s
      HasDerivAt (ρ i) (ηtildes i t - (k3 + k4) • rtildes i t - k5 • ρ i t) t)
    (hθhat : ∀ i, ∀ t ≥ t0,
      let ηs := relPosError G b C (q0 t) (fun j ↦ q j t) i
      let κs := pack6 ηs (ζhat i t)
      let τi := (DΦ i κs (θhat i t)).adjoint (ζhat i t + k1 • ηs) -
        k6 • (θhat i t - ∑ j ∈ G.neighborFinset i, (θhat j t - θhat i t))
      HasDerivAt (θhat i) (krsticProj (Γ i) θbar eps τi (θhat i t)) t) :
    let L : ℝ := (LNN : ℝ)
    let lamHMin := minEigInteraction G b C
    let lamHBar := maxEigInteraction G b C
    let lamJMin := minEigParamInteraction G p
    let lamJMax := maxEigParamInteraction G p
    let lam1 := (1 / 2 : ℝ) * min 1 lamInvMin
    let lam2 := (1 / 2 : ℝ) * max 1 lamInvMax
    let α1 := alpha1Rate k1 L N lamHBar LPhi
    let α2 := alpha2Rate k1 k2 k3 L N lamHMin lamHBar LPhi
    let α3 := alpha3Rate k3 L N lamHBar LPhi
    let α4 := alpha4Rate k1 k2 k3 k4 L N lamHBar LPhi
    let α5 := alpha5Rate k5 L N lamHBar LPhi
    let α6 := alpha6Rate k1 k3 k6 lamHBar lamJMin LPhi
    let lam3 := minDecayRate α1 α2 α3 α4 α5 α6
    let deltaBar := (N : ℝ) * ((M / 2) * (1 + Real.sqrt (1 + eps)) ^ 2 * θbar ^ 2 + εbar)
    let δ := uubDisturbanceBound k2 k4 k6 L N q0Bar q0DotBar ωBar θbar deltaBar DConst
      lamHMin lamHBar lamJMax
    let z := closedLoopStateOfTraj G b C θstar k1 k3 q0 q0dot q qdot ηhat ζhat ρ θhat
    0 < lam3 →
    FeasibleDomainBound lam1 lam2 lam3 δ χ →
    z t0 ∈ stabilizingSet lam1 lam2 lam3 δ χ →
    (∀ t ≥ t0, z t ∈ localDomain χ) ∧
    (∀ t ≥ t0, ∀ i : Fin N,
      pack6 (relPosError G b C (q0 t) (fun j ↦ q j t) i) (ζhat i t) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) (upsilonRadius lamHBar k1 k3 χ)) ∧
    (∀ t ≥ t0,
      lyapunovV Γ (z t) ≤ lyapunovV Γ (z t0) * Real.exp (-(lam3 / lam2) * (t - t0)) +
        ((lam2 * δ) / lam3) * (1 - Real.exp (-(lam3 / lam2) * (t - t0)))) ∧
    (∀ t ≥ t0,
      (z t).norm ≤ Real.sqrt (lam2 / lam1) *
        Real.sqrt ((z t0).norm ^ 2 * Real.exp (-(lam3 / lam2) * (t - t0)) +
          (δ / lam3) * (1 - Real.exp (-(lam3 / lam2) * (t - t0))))) ∧
    Tendsto
      (fun t ↦ Real.sqrt (lam2 / lam1) *
        Real.sqrt ((z t0).norm ^ 2 * Real.exp (-(lam3 / lam2) * (t - t0)) +
          (δ / lam3) * (1 - Real.exp (-(lam3 / lam2) * (t - t0)))))
      atTop (𝓝 (Real.sqrt ((lam2 / lam1) * (δ / lam3)))) := by
  dsimp only
  intro hlam3_pos hfeas hz0
  have hθhat_bd : ∀ i, ∀ t ≥ t0, ‖θhat i t‖ ≤ Real.sqrt (1 + eps) * θbar :=
    norm_θhat_le_of_closedLoop G b C hΓ DΦ hθbar heps k1 q0 q ζhat θhat hθhat_init hθhat
  set L : ℝ := (LNN : ℝ)
  set lamHMin := minEigInteraction G b C
  set lamHBar := maxEigInteraction G b C
  set lamJMin := minEigParamInteraction G p
  set lamJMax := maxEigParamInteraction G p
  set lam1 := (1 / 2 : ℝ) * min 1 lamInvMin
  set lam2 := (1 / 2 : ℝ) * max 1 lamInvMax
  set α1 := alpha1Rate k1 L N lamHBar LPhi
  set α2 := alpha2Rate k1 k2 k3 L N lamHMin lamHBar LPhi
  set α3 := alpha3Rate k3 L N lamHBar LPhi
  set α4 := alpha4Rate k1 k2 k3 k4 L N lamHBar LPhi
  set α5 := alpha5Rate k5 L N lamHBar LPhi
  set α6 := alpha6Rate k1 k3 k6 lamHBar lamJMin LPhi
  set lam3 := minDecayRate α1 α2 α3 α4 α5 α6
  set deltaBar := (N : ℝ) * ((M / 2) * (1 + Real.sqrt (1 + eps)) ^ 2 * θbar ^ 2 + εbar)
  set δ := uubDisturbanceBound k2 k4 k6 L N q0Bar q0DotBar ωBar θbar deltaBar DConst
    lamHMin lamHBar lamJMax
  set z := closedLoopStateOfTraj G b C θstar k1 k3 q0 q0dot q qdot ηhat ζhat ρ θhat
  have hlamHMin_pos : 0 < lamHMin := minEigInteraction_pos G hG hb C htrack
  have hlamHBar_nn : 0 ≤ lamHBar :=
    (le_of_lt hlamHMin_pos).trans (minEigInteraction_le_maxEigInteraction G b C)
  have hlamJMin_pos : 0 < lamJMin := minEigParamInteraction_pos G p
  have hlamJMax_nn : 0 ≤ lamJMax :=
    (le_of_lt hlamJMin_pos).trans (minEigParamInteraction_le_maxEigParamInteraction G p)
  have hlam1_pos : 0 < lam1 := by dsimp [lam1]; positivity
  have hlam1_le_lam2 : lam1 ≤ lam2 := by
    dsimp [lam1, lam2]
    have hmin_le : min (1 : ℝ) lamInvMin ≤ 1 := min_le_left _ _
    have hle_max : (1 : ℝ) ≤ max 1 lamInvMax := le_max_left _ _
    linarith only [hmin_le, hle_max]
  have hlam2_pos : 0 < lam2 := lt_of_lt_of_le hlam1_pos hlam1_le_lam2
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    rw [uubDisturbanceBound_def]
    have h1 : 0 ≤ (deltaBar + (N : ℝ) * ωBar + 2 * L * (N : ℝ) ^ 2 * (q0Bar + q0DotBar)) ^ 2 /
        (lamHMin * k2) := by positivity
    have h2 : 0 ≤ (lamHBar * DConst + 2 * L * (N : ℝ) ^ 2 * lamHBar * (q0Bar + q0DotBar) +
        (N : ℝ) * ωBar * lamHBar) ^ 2 / (2 * k4) := by positivity
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    have hlamJMax_pos : 0 < lamJMax := lt_of_lt_of_le hlamJMin_pos
      (minEigParamInteraction_le_maxEigParamInteraction G p)
    have hk6_pos : 0 < k6 := by
      have ha6_pos : 0 < α6 := by
        have h1' : lam3 ≤ (1 / 2 : ℝ) * α6 := by
          rw [show lam3 = minDecayRate α1 α2 α3 α4 α5 α6 from rfl, minDecayRate_def]
          linarith only [min_le_right (min (min α1 α2) (min α3 α4)) (min α5 α6),
            min_le_right α5 α6]
        linarith only [hlam3_pos, h1']
      dsimp [α6] at ha6_pos
      rw [alpha6Rate_def] at ha6_pos
      have hk6_mul : 0 < k6 * lamJMin := by
        have hrest : 0 ≤ LPhi * (k3 + (2 * k1 + 1) * lamHBar + 3) := by positivity
        linarith only [ha6_pos, hrest]
      exact pos_of_mul_pos_left hk6_mul hlamJMin_pos.le
    have h3_pos : 0 < k6 * ((N : ℝ) * θbar ^ 2) * lamJMax := by positivity
    linarith only [h1, h2, h3_pos]
  have hχ_pos : 0 < χ := by
    have hprod_nn : 0 ≤ Real.sqrt ((lam2 / lam1) * (δ / lam3)) * Real.sqrt (lam2 / lam1 + 1) := by
      positivity
    exact lt_of_le_of_lt hprod_nn hfeas
  have hV_deriv_all : ∀ t ≥ t0,
      HasDerivAt (fun s ↦ lyapunovV Γ (z s))
        (lyapunovVDerivRHS G b C Γ f0 f ω DΦ θstar ε R1 θbar eps k1 k2 k3 k4 k5 k6
          q0 q0dot q qdot ηhat ζhat ρ θhat t) t := fun t ht ↦
    lyapunovV_hasDerivAt G b C (fun i ↦ (hΓ i).isHermitian) f0 f g gInv hg_inv ω Φ DΦ θstar
      ε R1 happrox θbar eps k1 k2 k3 k4 k5 k6 (htarg t ht) (fun i ↦ hserv i t ht) (hobs t ht)
      (fun i ↦ hρ i t ht) (fun i ↦ hθhat i t ht)
  have hV_cont : ContinuousOn (fun s ↦ lyapunovV Γ (z s)) (Ici t0) :=
    fun t ht ↦ (hV_deriv_all t ht).continuousAt.continuousWithinAt
  have hV_low : ∀ t ≥ t0, lam1 * (z t).normSq ≤ lyapunovV Γ (z t) :=
    fun t _ ↦ (lyapunovV_rayleigh_sandwich hΓ hlow_Γ hhigh_Γ (z t)).1
  have hV_up : ∀ t ≥ t0, lyapunovV Γ (z t) ≤ lam2 * (z t).normSq :=
    fun t _ ↦ (lyapunovV_rayleigh_sandwich hΓ hlow_Γ hhigh_Γ (z t)).2
  have hκ_in_ball : ∀ t ≥ t0, z t ∈ localDomain χ → ∀ i : Fin N,
      ‖pack6 (relPosError G b C (q0 t) (fun j ↦ q j t) i) (ζhat i t)‖ ≤
        upsilonRadius lamHBar k1 k3 χ := by
    intro t _ hzD i
    exact norm_pack6_η_ζhat_le_upsilonRadius G hb C θstar hk1.le hk3
      (q0 t) (q0dot t) (fun j ↦ q j t) (fun j ↦ qdot j t) (fun j ↦ ηhat j t)
      (fun j ↦ ζhat j t) (fun j ↦ ρ j t) (fun j ↦ θhat j t) hzD i
  have hV_ineq : ∀ t ≥ t0, z t ∈ localDomain χ →
      lyapunovVDerivRHS G b C Γ f0 f ω DΦ θstar ε R1 θbar eps k1 k2 k3 k4 k5 k6
        q0 q0dot q qdot ηhat ζhat ρ θhat t ≤ -(lam3 / lam2) * lyapunovV Γ (z t) + δ := by
    intro t ht hzD
    rw [lyapunovVDerivRHS_def]
    dsimp only
    set κ := fun i ↦ pack6 (relPosError G b C (q0 t) (fun j ↦ q j t) i) (ζhat i t)
    set h := stack3 fun i ↦ f0 (κ i) - f i (κ i)
    set ftilde := stack3 fun i ↦
      f0 (pack6 (q0 t) (q0dot t)) - f0 (κ i) + f i (κ i) - f i (pack6 (q i t) (qdot i t))
    set Δ := stack3 fun i ↦ R1 i ((z t).θtilde i) (κ i) + ε i (κ i)
    have hr_quad :
        -k2 * ⟪(z t).r, (interactionMatrix G b C).toEuclideanLin (z t).r⟫_ℝ ≤
          -k2 * lamHMin * ‖(z t).r‖ ^ 2 := by
      have hray := (interactionMatrix_rayleigh_sandwich G b C (z t).r).1
      nlinarith only [hk2, hray]
    have hproj := ensemble_krsticProj_ineq G hΓ hθbar heps hθstar.2
      (fun i ↦ DΦ i (κ i) (θhat i t)) k1 k6
      (fun i ↦ relPosError G b C (q0 t) (fun j ↦ q j t) i)
      (fun i ↦ ζhat i t) (fun i ↦ θhat i t)
    have hJ_cross :
        k6 * ⟪stackP (z t).θtilde,
            (paramInteractionMatrix G p).toEuclideanLin (stackP θstar)⟫_ℝ -
          k6 * ⟪stackP (z t).θtilde,
            (paramInteractionMatrix G p).toEuclideanLin (stackP (z t).θtilde)⟫_ℝ ≤
          -(1 / 2 : ℝ) * k6 * lamJMin * ‖stackP (z t).θtilde‖ ^ 2 +
            (1 / 2 : ℝ) * k6 * ((N : ℝ) * θbar ^ 2) * lamJMax :=
      paramInteraction_cross_term_le G hk6 (z t).θtilde θstar hθstar.2
    have hDΦ_term := dPhi_coupling_term_le G hb C hLPhi hk1.le hk3
      (fun i ↦ hDΦ_bd i (κ i) (θhat i t) (hκ_in_ball t ht hzD i) (hθhat_bd i t ht))
      q0 q0dot q qdot ηhat ζhat ρ (z t).θtilde t
    dsimp only at hDΦ_term hproj
    have hDΦ_term' :
        (∑ i : Fin N, ⟪(z t).θtilde i, (DΦ i (κ i) (θhat i t)).adjoint (unstack3 (z t).r i)⟫_ℝ) +
            (-∑ i : Fin N,
              ⟪(z t).θtilde i,
                (DΦ i (κ i) (θhat i t)).adjoint
                  (ζhat i t + k1 • relPosError G b C (q0 t) (fun j ↦ q j t) i)⟫_ℝ) ≤
          LPhi * ‖stackP (z t).θtilde‖ *
            (‖(z t).r‖ + (k1 * lamHBar * ‖(z t).e‖ + lamHBar * ‖(z t).r‖ +
              k3 * ‖(z t).ηtilde‖ + ‖(z t).rtilde‖ + ‖(z t).ρ‖) +
              k1 * lamHBar * ‖(z t).e‖) := by
      change (∑ i : Fin N, ⟪(z t).θtilde i, (DΦ i (κ i) (θhat i t)).adjoint
          (unstack3 (z t).r i)⟫_ℝ) +
          (-∑ i : Fin N,
            ⟪(z t).θtilde i,
              (DΦ i (κ i) (θhat i t)).adjoint
                (ζhat i t + k1 • relPosError G b C (q0 t) (fun j ↦ q j t) i)⟫_ℝ) ≤
        LPhi * ‖stackP (z t).θtilde‖ *
          (‖(z t).r‖ + (k1 * maxEigInteraction G b C * ‖(z t).e‖ +
            maxEigInteraction G b C * ‖(z t).r‖ + k3 * ‖(z t).ηtilde‖ +
            ‖(z t).rtilde‖ + ‖(z t).ρ‖) + k1 * maxEigInteraction G b C * ‖(z t).e‖)
      exact hDΦ_term
    have hproj' :
        (-∑ i : Fin N,
            ⟪(z t).θtilde i,
              (Γ i)⁻¹.toEuclideanLin
                (krsticProj (Γ i) θbar eps
                  ((DΦ i (κ i) (θhat i t)).adjoint
                      (ζhat i t + k1 • relPosError G b C (q0 t) (fun j ↦ q j t) i) -
                    k6 • (θhat i t - ∑ j ∈ G.neighborFinset i, (θhat j t - θhat i t)))
                  (θhat i t))⟫_ℝ) ≤
          (-∑ i : Fin N,
              ⟪(z t).θtilde i,
                (DΦ i (κ i) (θhat i t)).adjoint
                  (ζhat i t + k1 • relPosError G b C (q0 t) (fun j ↦ q j t) i)⟫_ℝ) +
            k6 * ⟪stackP (z t).θtilde,
              (paramInteractionMatrix G p).toEuclideanLin (stackP θstar)⟫_ℝ -
            k6 * ⟪stackP (z t).θtilde,
              (paramInteractionMatrix G p).toEuclideanLin (stackP (z t).θtilde)⟫_ℝ :=
      hproj
    have hω_bd : ‖stack3 (fun _ : Fin N ↦ ω t)‖ ≤ (N : ℝ) * ωBar := by
      calc ‖stack3 (fun _ : Fin N ↦ ω t)‖
          ≤ ∑ _i : Fin N, ‖ω t‖ := norm_stack3_le_sum_norm _
        _ ≤ ∑ _i : Fin N, ωBar := Finset.sum_le_sum fun _ _ ↦ hdist_bd.2 t ht
        _ = (N : ℝ) * ωBar := by simp
    have hftilde_bd :
        ‖ftilde‖ ≤
          L * (N : ℝ) * ((1 + k1) * (2 * lamHBar + 1) * ‖(z t).e‖ +
            (2 * lamHBar + 1) * ‖(z t).r‖ + 2 * k3 * ‖(z t).ηtilde‖ +
            2 * ‖(z t).rtilde‖ + 2 * ‖(z t).ρ‖ + 2 * (N : ℝ) * (q0Bar + q0DotBar)) := by
      set R : ℝ := max (upsilonRadius lamHBar k1 k3 χ) (q0Bar + q0DotBar + (k1 + 2) * χ)
      have hq0_t : ‖q0 t‖ ≤ q0Bar := (htarg_bd.2.2 t ht).1
      have hq0d_t : ‖q0dot t‖ ≤ q0DotBar := (htarg_bd.2.2 t ht).2
      have hq0_ball : pack6 (q0 t) (q0dot t) ∈ Metric.closedBall 0 R := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hk12_nn : 0 ≤ (k1 + 2) * χ := by positivity
        have hR : q0Bar + q0DotBar ≤ R :=
          (by linarith [hk12_nn] : q0Bar + q0DotBar ≤ q0Bar + q0DotBar + (k1 + 2) * χ).trans
            (le_max_right _ _)
        linarith only [norm_pack6_le_add (q0 t) (q0dot t), hq0_t, hq0d_t, hR]
      have hκ_ball : ∀ i : Fin N, κ i ∈ Metric.closedBall 0 R := fun i ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hκ_in_ball t ht hzD i).trans (le_max_left _ _)
      have hq_ball : ∀ i : Fin N, pack6 (q i t) (qdot i t) ∈ Metric.closedBall 0 R := fun i ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hei : ‖trackingError (q0 t) (q i t)‖ ≤ χ := by
          have h1' : ‖unstack3 (z t).e i‖ ≤ ‖(z t).e‖ := norm_unstack3_le (z t).e i
          have h2' : unstack3 (z t).e i = trackingError (q0 t) (q i t) := by simp [z]
          exact (h2' ▸ h1').trans ((z t).norm_e_le.trans hzD)
        have hri : ‖(q0dot t - qdot i t) + k1 • trackingError (q0 t) (q i t)‖ ≤ χ := by
          have h1' : ‖unstack3 (z t).r i‖ ≤ ‖(z t).r‖ := norm_unstack3_le (z t).r i
          have h2' : unstack3 (z t).r i =
              (q0dot t - qdot i t) + k1 • trackingError (q0 t) (q i t) := by simp [z]
          exact (h2' ▸ h1').trans ((z t).norm_r_le.trans hzD)
        have hqi : ‖q i t‖ ≤ q0Bar + χ := by
          rw [show q i t = q0 t - trackingError (q0 t) (q i t) from by rw [trackingError_def]; abel]
          exact (norm_sub_le _ _).trans (add_le_add hq0_t hei)
        have hqdi : ‖qdot i t‖ ≤ q0DotBar + (k1 + 1) * χ := by
          rw [show qdot i t = q0dot t + k1 • trackingError (q0 t) (q i t) -
              ((q0dot t - qdot i t) + k1 • trackingError (q0 t) (q i t)) from by abel]
          have hns := norm_sub_le (q0dot t + k1 • trackingError (q0 t) (q i t))
            ((q0dot t - qdot i t) + k1 • trackingError (q0 t) (q i t))
          have hna := norm_add_le (q0dot t) (k1 • trackingError (q0 t) (q i t))
          have hsmul : ‖k1 • trackingError (q0 t) (q i t)‖ ≤ k1 * χ := by
            rw [norm_smul, Real.norm_of_nonneg hk1.le]
            exact mul_le_mul_of_nonneg_left hei hk1.le
          linarith only [hns, hna, hsmul, hq0d_t, hri]
        have hk12_eq : q0Bar + χ + (q0DotBar + (k1 + 1) * χ) = q0Bar + q0DotBar + (k1 + 2) * χ :=
          by ring
        linarith only [norm_pack6_le_add (q i t) (qdot i t), hqi, hqdi, hk12_eq,
          le_max_right (upsilonRadius lamHBar k1 k3 χ) (q0Bar + q0DotBar + (k1 + 2) * χ)]
      exact norm_stack3_ftilde_le_on_ball G hb C hf0 hf hk1.le hk3 hq0_t hq0d_t
        (fun j ↦ q j t) (fun j ↦ qdot j t) (fun j ↦ ηhat j t) (fun j ↦ ζhat j t)
        (fun j ↦ ρ j t) hq0_ball hκ_ball hq_ball
    have hrtilde_term :
        ⟪(z t).rtilde, (interactionMatrix G b C).toEuclideanLin
          (h - stack3 (fun _ ↦ ω t) + ftilde)⟫_ℝ ≤
        lamHBar * ‖(z t).rtilde‖ *
          (DConst +
            L * (N : ℝ) * ((1 + k1) * (2 * lamHBar + 1) * ‖(z t).e‖ +
              (2 * lamHBar + 1) * ‖(z t).r‖ + 2 * k3 * ‖(z t).ηtilde‖ +
              2 * ‖(z t).rtilde‖ + 2 * ‖(z t).ρ‖ + 2 * (N : ℝ) * (q0Bar + q0DotBar)) +
            (N : ℝ) * ωBar) := by
      have hh_norm : ‖h‖ ≤ DConst := hh_bd κ (hκ_in_ball t ht hzD)
      have hvec : ‖h - stack3 (fun _ ↦ ω t) + ftilde‖ ≤
          DConst + (N : ℝ) * ωBar + ‖ftilde‖ := by
        calc ‖h - stack3 (fun _ ↦ ω t) + ftilde‖
            ≤ ‖h - stack3 (fun _ ↦ ω t)‖ + ‖ftilde‖ := norm_add_le _ _
          _ ≤ ‖h‖ + ‖stack3 (fun _ ↦ ω t)‖ + ‖ftilde‖ := by gcongr; exact norm_sub_le _ _
          _ ≤ DConst + (N : ℝ) * ωBar + ‖ftilde‖ := by linarith only [hh_norm, hω_bd]
      calc ⟪(z t).rtilde, (interactionMatrix G b C).toEuclideanLin
              (h - stack3 (fun _ ↦ ω t) + ftilde)⟫_ℝ
          ≤ ‖(z t).rtilde‖ *
              ‖(interactionMatrix G b C).toEuclideanLin (h - stack3 (fun _ ↦ ω t) + ftilde)‖ :=
            real_inner_le_norm _ _
        _ ≤ ‖(z t).rtilde‖ * (lamHBar * ‖h - stack3 (fun _ ↦ ω t) + ftilde‖) :=
            mul_le_mul_of_nonneg_left
              (norm_interactionMatrix_toEuclideanLin_le G hb C _) (norm_nonneg _)
        _ ≤ ‖(z t).rtilde‖ * (lamHBar *
              (DConst +
                L * (N : ℝ) * ((1 + k1) * (2 * lamHBar + 1) * ‖(z t).e‖ +
                  (2 * lamHBar + 1) * ‖(z t).r‖ + 2 * k3 * ‖(z t).ηtilde‖ +
                  2 * ‖(z t).rtilde‖ + 2 * ‖(z t).ρ‖ + 2 * (N : ℝ) * (q0Bar + q0DotBar)) +
                (N : ℝ) * ωBar)) := by
            gcongr
            linarith only [hvec, hftilde_bd]
        _ = _ := by ring
    have hr_term :
        ⟪(z t).r, Δ - stack3 (fun _ ↦ ω t) + ftilde⟫_ℝ ≤
          ‖(z t).r‖ *
            (deltaBar + (N : ℝ) * ωBar +
              L * (N : ℝ) * ((1 + k1) * (2 * lamHBar + 1) * ‖(z t).e‖ +
                (2 * lamHBar + 1) * ‖(z t).r‖ + 2 * k3 * ‖(z t).ηtilde‖ +
                2 * ‖(z t).rtilde‖ + 2 * ‖(z t).ρ‖ + 2 * (N : ℝ) * (q0Bar + q0DotBar))) := by
      have hΔ_norm : ‖Δ‖ ≤ deltaBar := by
        calc ‖Δ‖ ≤ ∑ i : Fin N, ‖R1 i ((z t).θtilde i) (κ i) + ε i (κ i)‖ :=
              norm_stack3_le_sum_norm _
          _ ≤ ∑ _i : Fin N, ((M / 2) * (1 + Real.sqrt (1 + eps)) ^ 2 * θbar ^ 2 + εbar) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hθt_i : ‖(z t).θtilde i‖ ≤ (1 + Real.sqrt (1 + eps)) * θbar := by
                calc ‖θstar i - θhat i t‖ ≤ ‖θstar i‖ + ‖θhat i t‖ := norm_sub_le _ _
                  _ ≤ θbar + Real.sqrt (1 + eps) * θbar :=
                        add_le_add (hθstar.2 i) (hθhat_bd i t ht)
                  _ = (1 + Real.sqrt (1 + eps)) * θbar := by ring
              have hθt_sq : ‖(z t).θtilde i‖ ^ 2 ≤
                  (1 + Real.sqrt (1 + eps)) ^ 2 * θbar ^ 2 := by
                have h1' := pow_le_pow_left₀ (norm_nonneg _) hθt_i 2
                rwa [mul_pow] at h1'
              calc ‖R1 i ((z t).θtilde i) (κ i) + ε i (κ i)‖
                  ≤ ‖R1 i ((z t).θtilde i) (κ i)‖ + ‖ε i (κ i)‖ := norm_add_le _ _
                _ ≤ (M / 2) * ‖(z t).θtilde i‖ ^ 2 + εbar :=
                      add_le_add
                        (hR1_bd i (κ i) ((z t).θtilde i) (hκ_in_ball t ht hzD i)
                          (by
                            have hsub : θstar i - (z t).θtilde i = θhat i t := by
                              simp [z]
                            rw [hsub]
                            exact hθhat_bd i t ht))
                        (hε_bd i (κ i) (hκ_in_ball t ht hzD i))
                _ ≤ (M / 2) * ((1 + Real.sqrt (1 + eps)) ^ 2 * θbar ^ 2) + εbar := by gcongr
                _ = (M / 2) * (1 + Real.sqrt (1 + eps)) ^ 2 * θbar ^ 2 + εbar := by ring
          _ = deltaBar := by
              simp only [deltaBar, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
      have hvec : ‖Δ - stack3 (fun _ ↦ ω t) + ftilde‖ ≤
          deltaBar + (N : ℝ) * ωBar + ‖ftilde‖ := by
        calc ‖Δ - stack3 (fun _ ↦ ω t) + ftilde‖
            ≤ ‖Δ - stack3 (fun _ ↦ ω t)‖ + ‖ftilde‖ := norm_add_le _ _
          _ ≤ ‖Δ‖ + ‖stack3 (fun _ ↦ ω t)‖ + ‖ftilde‖ := by gcongr; exact norm_sub_le _ _
          _ ≤ deltaBar + (N : ℝ) * ωBar + ‖ftilde‖ := by linarith only [hΔ_norm, hω_bd]
      calc ⟪(z t).r, Δ - stack3 (fun _ ↦ ω t) + ftilde⟫_ℝ
          ≤ ‖(z t).r‖ * ‖Δ - stack3 (fun _ ↦ ω t) + ftilde‖ := real_inner_le_norm _ _
        _ ≤ ‖(z t).r‖ * (deltaBar + (N : ℝ) * ωBar +
              L * (N : ℝ) * ((1 + k1) * (2 * lamHBar + 1) * ‖(z t).e‖ +
                (2 * lamHBar + 1) * ‖(z t).r‖ + 2 * k3 * ‖(z t).ηtilde‖ +
                2 * ‖(z t).rtilde‖ + 2 * ‖(z t).ρ‖ + 2 * (N : ℝ) * (q0Bar + q0DotBar))) := by
            gcongr
            linarith only [hvec, hftilde_bd]
    have hrrt : k2 * ⟪(z t).r, (z t).rtilde⟫_ℝ ≤ k2 * ‖(z t).r‖ * ‖(z t).rtilde‖ := by
      have hcs := real_inner_le_norm (z t).r (z t).rtilde
      nlinarith only [hk2, hcs]
    have hre_le :
        (1 - k1 ^ 2) * ⟪(z t).r, (z t).e⟫_ℝ ≤ |1 - k1 ^ 2| * (‖(z t).e‖ * ‖(z t).r‖) := by
      have h1 : (1 - k1 ^ 2) * ⟪(z t).r, (z t).e⟫_ℝ ≤
          |(1 - k1 ^ 2) * ⟪(z t).r, (z t).e⟫_ℝ| := le_abs_self _
      have h2 : |(1 - k1 ^ 2) * ⟪(z t).r, (z t).e⟫_ℝ| =
          |1 - k1 ^ 2| * |⟪(z t).r, (z t).e⟫_ℝ| := abs_mul _ _
      have h3 : |⟪(z t).r, (z t).e⟫_ℝ| ≤ ‖(z t).e‖ * ‖(z t).r‖ := by
        rw [real_inner_comm]
        exact abs_real_inner_le_norm _ _
      exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
    have hVdot_le :
        -k1 * ‖(z t).e‖ ^ 2 -
          k2 * ⟪(z t).r, (interactionMatrix G b C).toEuclideanLin (z t).r⟫_ℝ -
          k3 * ‖(z t).ηtilde‖ ^ 2 - k4 * ‖(z t).rtilde‖ ^ 2 - k5 * ‖(z t).ρ‖ ^ 2 +
          (1 - k1 ^ 2) * ⟪(z t).r, (z t).e⟫_ℝ + k2 * ⟪(z t).r, (z t).rtilde⟫_ℝ +
          k1 * ‖(z t).r‖ ^ 2 +
          (∑ i : Fin N, ⟪(z t).θtilde i, (DΦ i (κ i) (θhat i t)).adjoint (unstack3 (z t).r i)⟫_ℝ) +
          ⟪(z t).rtilde, (interactionMatrix G b C).toEuclideanLin
            (h - stack3 (fun _ ↦ ω t) + ftilde)⟫_ℝ +
          ⟪(z t).r, Δ - stack3 (fun _ ↦ ω t) + ftilde⟫_ℝ -
          ∑ i : Fin N,
            ⟪(z t).θtilde i, (Γ i)⁻¹.toEuclideanLin
              (krsticProj (Γ i) θbar eps
                ((DΦ i (κ i) (θhat i t)).adjoint
                  (ζhat i t + k1 • relPosError G b C (q0 t) (fun j ↦ q j t) i) -
                  k6 • (θhat i t - ∑ j ∈ G.neighborFinset i, (θhat j t - θhat i t)))
                (θhat i t))⟫_ℝ ≤
        -k1 * ‖(z t).e‖ ^ 2 - k2 * lamHMin * ‖(z t).r‖ ^ 2 - k3 * ‖(z t).ηtilde‖ ^ 2 -
          k4 * ‖(z t).rtilde‖ ^ 2 - k5 * ‖(z t).ρ‖ ^ 2 -
          (1 / 2 : ℝ) * k6 * lamJMin * ‖stackP (z t).θtilde‖ ^ 2 +
          (1 / 2 : ℝ) * k6 * ((N : ℝ) * θbar ^ 2) * lamJMax +
          (1 - k1 ^ 2) * ⟪(z t).r, (z t).e⟫_ℝ + k2 * ‖(z t).r‖ * ‖(z t).rtilde‖ +
          k1 * ‖(z t).r‖ ^ 2 +
          LPhi * ‖stackP (z t).θtilde‖ *
            (‖(z t).r‖ + (k1 * lamHBar * ‖(z t).e‖ + lamHBar * ‖(z t).r‖ +
              k3 * ‖(z t).ηtilde‖ + ‖(z t).rtilde‖ + ‖(z t).ρ‖) +
              k1 * lamHBar * ‖(z t).e‖) +
          lamHBar * ‖(z t).rtilde‖ *
            (DConst +
              L * (N : ℝ) * ((1 + k1) * (2 * lamHBar + 1) * ‖(z t).e‖ +
                (2 * lamHBar + 1) * ‖(z t).r‖ + 2 * k3 * ‖(z t).ηtilde‖ +
                2 * ‖(z t).rtilde‖ + 2 * ‖(z t).ρ‖ + 2 * (N : ℝ) * (q0Bar + q0DotBar)) +
              (N : ℝ) * ωBar) +
          ‖(z t).r‖ *
            (deltaBar + (N : ℝ) * ωBar +
              L * (N : ℝ) * ((1 + k1) * (2 * lamHBar + 1) * ‖(z t).e‖ +
                (2 * lamHBar + 1) * ‖(z t).r‖ + 2 * k3 * ‖(z t).ηtilde‖ +
                2 * ‖(z t).rtilde‖ + 2 * ‖(z t).ρ‖ + 2 * (N : ℝ) * (q0Bar + q0DotBar))) := by
      linarith only [hr_quad, hrrt, hproj', hJ_cross, hDΦ_term', hrtilde_term, hr_term]
    have hV_up' : lyapunovV Γ (z t) ≤
        lam2 * (‖(z t).e‖ ^ 2 + ‖(z t).r‖ ^ 2 + ‖(z t).ηtilde‖ ^ 2 +
          ‖(z t).rtilde‖ ^ 2 + ‖(z t).ρ‖ ^ 2 + ‖stackP (z t).θtilde‖ ^ 2) := by
      have h1' := hV_up t ht
      rw [ClosedLoopState.normSq_def] at h1'
      rwa [← norm_sq_stackP] at h1'
    exact (lyapunovV_deriv_le_affine hk1 hk2 hk3 hk4 hk6 LNN.coe_nonneg (Nat.cast_nonneg N)
      hlamHMin_pos hlamHBar_nn hlamJMax_nn hLPhi hlam2_pos hre_le hV_up' hVdot_le
      hlam3_pos.le).2
  have hmain := lyapunov_barrier_exp_bound hlam1_pos hlam1_le_lam2 hlam3_pos hδ_pos hfeas
    hV_cont (fun t ht ↦ (hV_deriv_all t ht).hasDerivWithinAt) hV_low hV_up hV_ineq hz0
  exact ⟨hmain.2.1,
    fun t ht i ↦ by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hκ_in_ball t ht (hmain.2.1 t ht) i,
    hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2⟩

private lemma norm_pinningBlock_toEuclideanLin_le {N : ℕ} [NeZero N]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] {b : Fin N → ℝ} (hb : ∀ i, 0 ≤ b i)
    {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ) (i : Fin N)
    (w : EuclideanSpace ℝ (Fin 3)) :
    ‖b i • (((C i)ᵀ * C i).toEuclideanLin w)‖ ≤ maxEigInteraction G b C * ‖w‖ := by
  let lamHBar := maxEigInteraction G b C
  have hlamHBar_nn : 0 ≤ lamHBar :=
    (posSemidef_interactionMatrix G hb C).eigenvalues₀_nonneg _
  let A : Matrix (Fin 3) (Fin 3) ℝ := b i • ((C i)ᵀ * C i)
  have hA_herm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hA_psd : A.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA_herm fun x ↦ ?_
    rw [star_trivial]
    have hquad : x ⬝ᵥ (A *ᵥ x) = b i * ∑ r : Fin (m i), (C i *ᵥ x) r ^ 2 := by
      have hgram : x ⬝ᵥ (((C i)ᵀ * C i) *ᵥ x) = ∑ r : Fin (m i), (C i *ᵥ x) r ^ 2 := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        simp [dotProduct, sq]
      rw [show A *ᵥ x = b i • (((C i)ᵀ * C i) *ᵥ x) from Matrix.smul_mulVec _ _ _,
        dotProduct_smul, smul_eq_mul, hgram]
    rw [hquad]
    exact mul_nonneg (hb i) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hA_rayleigh : ∀ v : EuclideanSpace ℝ (Fin 3),
      ⟪v, A.toEuclideanLin v⟫_ℝ ≤ lamHBar * ‖v‖ ^ 2 := by
    intro v
    let sv : EuclideanSpace ℝ (Fin N × Fin 3) := stack3 fun j ↦ if j = i then v else 0
    have hsv_norm : ‖sv‖ = ‖v‖ := by
      refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
      rw [norm_sq_stack3, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have hAv_eq : ⟪v, A.toEuclideanLin v⟫_ℝ = b i * ∑ r : Fin (m i), (C i *ᵥ v.ofLp) r ^ 2 := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply]
      rw [dotProduct_comm]
      have hgram : v.ofLp ⬝ᵥ (((C i)ᵀ * C i) *ᵥ v.ofLp) =
          ∑ r : Fin (m i), (C i *ᵥ v.ofLp) r ^ 2 := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        simp [dotProduct, sq]
      rw [show A *ᵥ v.ofLp = b i • (((C i)ᵀ * C i) *ᵥ v.ofLp) from Matrix.smul_mulVec _ _ _,
        dotProduct_smul, smul_eq_mul, hgram]
    have hsv_quad :
        ⟪sv, (interactionMatrix G b C).toEuclideanLin sv⟫_ℝ =
          (1 / 2 : ℝ) * ∑ k : Fin N, ∑ j ∈ G.neighborFinset k, ∑ a : Fin 3,
            (sv.ofLp (k, a) - sv.ofLp (j, a)) ^ 2 +
          ∑ k : Fin N, b k * ∑ r : Fin (m k), (C k *ᵥ fun a ↦ sv.ofLp (k, a)) r ^ 2 := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply]
      rw [dotProduct_comm]
      exact dotProduct_interactionMatrix_mulVec G b C sv.ofLp
    have hle_sv :
        ⟪v, A.toEuclideanLin v⟫_ℝ ≤ ⟪sv, (interactionMatrix G b C).toEuclideanLin sv⟫_ℝ := by
      rw [hAv_eq, hsv_quad]
      have hlap_nn :
          0 ≤ (1 / 2 : ℝ) * ∑ k : Fin N, ∑ j ∈ G.neighborFinset k, ∑ a : Fin 3,
            (sv.ofLp (k, a) - sv.ofLp (j, a)) ^ 2 := by positivity
      have hvi : (fun a : Fin 3 ↦ sv.ofLp (i, a)) = v.ofLp := by
        ext a
        change stack3 (fun j ↦ if j = i then v else 0) (i, a) = v a
        rw [stack3_apply]
        simp
      have hsingle :
          b i * ∑ r : Fin (m i), (C i *ᵥ v.ofLp) r ^ 2 ≤
            ∑ k : Fin N, b k * ∑ r : Fin (m k), (C k *ᵥ fun a ↦ sv.ofLp (k, a)) r ^ 2 := by
        have hsum :
            b i * ∑ r : Fin (m i), (C i *ᵥ fun a ↦ sv.ofLp (i, a)) r ^ 2 ≤
              ∑ k : Fin N, b k * ∑ r : Fin (m k), (C k *ᵥ fun a ↦ sv.ofLp (k, a)) r ^ 2 :=
          Finset.single_le_sum
            (f := fun k : Fin N ↦ b k * ∑ r : Fin (m k), (C k *ᵥ fun a ↦ sv.ofLp (k, a)) r ^ 2)
            (fun k _ ↦ mul_nonneg (hb k) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
            (Finset.mem_univ i)
        simpa only [hvi] using hsum
      linarith only [hlap_nn, hsingle]
    have hup_sv := (interactionMatrix_rayleigh_sandwich G b C sv).2
    rw [hsv_norm] at hup_sv
    exact hle_sv.trans hup_sv
  have hmax_eig : hA_herm.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ lamHBar := by
    let idx0 : Fin (Fintype.card (Fin 3)) := ⟨0, Fintype.card_pos⟩
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))
    let v : EuclideanSpace ℝ (Fin 3) := hA_herm.eigenvectorBasis (e idx0)
    have hv_norm : ‖v‖ = 1 := hA_herm.eigenvectorBasis.orthonormal.1 (e idx0)
    have heig_eq : hA_herm.eigenvalues₀ idx0 = hA_herm.eigenvalues (e idx0) :=
      (Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hA_herm idx0).symm
    have hmul : A.toEuclideanLin v = hA_herm.eigenvalues₀ idx0 • v := by
      ext a
      rw [heig_eq]
      exact congrFun (hA_herm.mulVec_eigenvectorBasis (e idx0)) a
    have hinner : ⟪v, A.toEuclideanLin v⟫_ℝ = hA_herm.eigenvalues₀ idx0 := by
      rw [hmul, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
    have hrb := hA_rayleigh v
    rw [hinner, hv_norm, one_pow, mul_one] at hrb
    exact hrb
  have hA_norm := hA_psd.norm_toEuclideanLin_le_eigenvalues₀_zero_mul_norm w
  have hA_w_norm : ‖A.toEuclideanLin w‖ ≤ lamHBar * ‖w‖ :=
    hA_norm.trans (mul_le_mul_of_nonneg_right hmax_eig (norm_nonneg w))
  have hA_eq : b i • (((C i)ᵀ * C i).toEuclideanLin w) = A.toEuclideanLin w := by
    ext a
    simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [hA_eq]
  exact hA_w_norm

/-- **Uniform Signal Boundedness (`main.tex` lines 1035–1059)**:
Whenever `z(t) \in \mathcal{D}` for all `t \ge t_0` (as guaranteed by
`closedLoop_exponential_uub_stability`), the target is bounded, `\Vert \hat{\theta}_i(t_0) \Vert`
`\le \sqrt{1 + \varepsilon}\overline{\theta}`, `\hat{\theta}_i` obeys the smooth Krstic
projection ODE, and `g_i`, `g_i^{-1}`, `\Phi_i`, `D_\theta \Phi_i` are bounded on the compact
domain, every closed-loop error, observer state, filter state `\rho_i`, control input `u_i(t)`,
weight estimate `\hat{\theta}_i(t)`, and observer/adaptation derivative (`\dot{\hat{\eta}}_i`,
`\dot{\hat{\zeta}}_i`, `\dot{\hat{\theta}}_i`) remains uniformly bounded for all `t \ge t_0`. -/
theorem closedLoop_all_signals_bounded {N p : ℕ} [NeZero N] [NeZero p]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] {b : Fin N → ℝ} (hb : ∀ i, 0 ≤ b i)
    {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    {Γ : Fin N → Matrix (Fin p) (Fin p) ℝ} (hΓ : ∀ i, (Γ i).PosDef)
    (g : Fin N → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (gInv : Fin N → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (Φ : Fin N → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin 3))
    (DΦ : Fin N → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin p) →
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
    (θstar : Fin N → EuclideanSpace ℝ (Fin p))
    {q0Bar q0DotBar θbar eps k1 k2 k3 k4 k5 k6 χ gBar gInvBar PhiBar LPhi lamΓMin lamΓMax
      t0 : ℝ}
    (hk1 : 0 ≤ k1) (hk2 : 0 < k2) (hk3 : 0 ≤ k3) (hk6 : 0 ≤ k6) (hgBar : 0 ≤ gBar)
    (hθbar : 0 < θbar) (heps : 0 < eps) (hLPhi : 0 ≤ LPhi) (hlamΓMin : 0 < lamΓMin)
    (hΓ_low : ∀ i, lamΓMin ≤ (hΓ i).isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin p) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
    (hΓ_high : ∀ i, (hΓ i).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ lamΓMax)
    {q0 q0dot : ℝ → EuclideanSpace ℝ (Fin 3)}
    {q qdot ηhat ζhat ρ : Fin N → ℝ → EuclideanSpace ℝ (Fin 3)}
    {θhat : Fin N → ℝ → EuclideanSpace ℝ (Fin p)}
    (htarg_bd : TargetBounded q0Bar q0DotBar q0 q0dot t0)
    (hθhat_init : ∀ i, ‖θhat i t0‖ ≤ Real.sqrt (1 + eps) * θbar)
    (hθhat : ∀ i, ∀ t ≥ t0,
      let ηs := relPosError G b C (q0 t) (fun j ↦ q j t) i
      let κs := pack6 ηs (ζhat i t)
      let τi := (DΦ i κs (θhat i t)).adjoint (ζhat i t + k1 • ηs) -
        k6 • (θhat i t - ∑ j ∈ G.neighborFinset i, (θhat j t - θhat i t))
      HasDerivAt (θhat i) (krsticProj (Γ i) θbar eps τi (θhat i t)) t)
    (hg_bd : ∀ i qv, ‖qv‖ ≤ q0Bar + χ →
      ‖(g i qv).toEuclideanLin.toContinuousLinearMap‖ ≤ gBar)
    (hgInv_bd : ∀ i qv, ‖qv‖ ≤ q0Bar + χ →
      ‖(gInv i qv).toEuclideanLin.toContinuousLinearMap‖ ≤ gInvBar)
    (hPhi_bd : ∀ i κ th,
      ‖κ‖ ≤ upsilonRadius (maxEigInteraction G b C) k1 k3 χ →
        ‖th‖ ≤ Real.sqrt (1 + eps) * θbar → ‖Φ i κ th‖ ≤ PhiBar)
    (hDΦ_bd : ∀ i κ th,
      ‖κ‖ ≤ upsilonRadius (maxEigInteraction G b C) k1 k3 χ →
        ‖th‖ ≤ Real.sqrt (1 + eps) * θbar → ‖DΦ i κ th‖ ≤ LPhi)
    (hz_in_D : ∀ t ≥ t0,
      closedLoopStateOfTraj G b C θstar k1 k3 q0 q0dot q qdot ηhat ζhat ρ θhat t ∈
        localDomain χ) :
    let lamHBar := maxEigInteraction G b C
    let uBar := gInvBar * (PhiBar + k2 * (((2 * k1 + 1) * lamHBar + 2 * k3 + 3) * χ))
    let θdotBar := (1 + lamΓMax / lamΓMin) * lamΓMax *
      (LPhi * (((2 * k1 + 1) * lamHBar + k3 + 2) * χ) +
        k6 * (1 + 2 * (N : ℝ)) * (Real.sqrt (1 + eps) * θbar))
    ∀ t ≥ t0, ∀ i : Fin N,
      let η := fun j s ↦ relPosError G b C (q0 s) (fun l ↦ q l s) j
      let u := fun j s ↦ distributedController (gInv j (q j s))
        (Φ j (pack6 (η j s) (ζhat j s)) (θhat j s))
        k1 k2 k3 (η j s) (ζhat j s) (η j s - ηhat j s) (ρ j s)
      let τ := (DΦ i (pack6 (η i t) (ζhat i t)) (θhat i t)).adjoint
          (ζhat i t + k1 • η i t) -
        k6 • (θhat i t - ∑ j ∈ G.neighborFinset i, (θhat j t - θhat i t))
      ‖η i t‖ ≤ lamHBar * χ ∧
      ‖ζhat i t‖ ≤ (lamHBar * (k1 + 1) + k3 + 2) * χ ∧
      ‖ηhat i t‖ ≤ (lamHBar + 1) * χ ∧
      ‖ρ i t‖ ≤ χ ∧
      ‖q i t‖ ≤ q0Bar + χ ∧
      ‖qdot i t‖ ≤ q0DotBar + (k1 + 1) * χ ∧
      ‖θhat i t‖ ≤ Real.sqrt (1 + eps) * θbar ∧
      ‖u i t‖ ≤ uBar ∧
      ‖(∑ j ∈ G.neighborFinset i,
          ((g j (q j t)).toEuclideanLin (u j t) - (g i (q i t)).toEuclideanLin (u i t))) -
        b i • (((C i)ᵀ * C i).toEuclideanLin ((g i (q i t)).toEuclideanLin (u i t))) -
        (k3 ^ 2 - 2) • (η i t - ηhat i t) - (2 * k3 + k4 + k5) • ρ i t‖ ≤
        (2 * (N : ℝ) + lamHBar) * gBar * uBar + (|k3 ^ 2 - 2| + |2 * k3 + k4 + k5|) * χ ∧
      ‖krsticProj (Γ i) θbar eps τ (θhat i t)‖ ≤ θdotBar := by
  dsimp only
  intro t ht i
  have hθhat_bd : ∀ j, ∀ s ≥ t0, ‖θhat j s‖ ≤ Real.sqrt (1 + eps) * θbar :=
    norm_θhat_le_of_closedLoop G b C hΓ DΦ hθbar heps k1 q0 q ζhat θhat hθhat_init hθhat
  set z := closedLoopStateOfTraj G b C θstar k1 k3 q0 q0dot q qdot ηhat ζhat ρ θhat t
  set lamHBar := maxEigInteraction G b C
  set η : Fin N → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun j s ↦ relPosError G b C (q0 s) (fun l ↦ q l s) j
  set u : Fin N → ℝ → EuclideanSpace ℝ (Fin 3) := fun j s ↦
    distributedController (gInv j (q j s))
      (Φ j (pack6 (η j s) (ζhat j s)) (θhat j s))
      k1 k2 k3 (η j s) (ζhat j s) (η j s - ηhat j s) (ρ j s)
  have hzD : z.norm ≤ χ := hz_in_D t ht
  have hlamH_nn : 0 ≤ lamHBar := (posSemidef_interactionMatrix G hb C).eigenvalues₀_nonneg _
  have he : ‖z.e‖ ≤ χ := z.norm_e_le.trans hzD
  have hr : ‖z.r‖ ≤ χ := z.norm_r_le.trans hzD
  have hηt : ‖z.ηtilde‖ ≤ χ := z.norm_ηtilde_le.trans hzD
  have hrt : ‖z.rtilde‖ ≤ χ := z.norm_rtilde_le.trans hzD
  have hρ : ‖z.ρ‖ ≤ χ := z.norm_ρ_le.trans hzD
  have hη_all : ∀ j : Fin N, ‖η j t‖ ≤ lamHBar * χ := fun j ↦ by
    have h1 : ‖η j t‖ ≤ ‖stack3 (fun l ↦ η l t)‖ := by
      simpa using norm_unstack3_le (stack3 (fun l ↦ η l t)) j
    have h2 : ‖stack3 (fun l ↦ η l t)‖ ≤ lamHBar * ‖z.e‖ :=
      norm_stack3_relPosError_le G hb C (q0 t) (fun l ↦ q l t)
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left he hlamH_nn))
  have hζ_all : ∀ j : Fin N, ‖ζhat j t‖ ≤ (lamHBar * (k1 + 1) + k3 + 2) * χ := fun j ↦ by
    have h1 : ‖ζhat j t‖ ≤ ‖stack3 (fun l ↦ ζhat l t)‖ := by
      simpa using norm_unstack3_le (stack3 (fun l ↦ ζhat l t)) j
    have h2 := norm_stack3_ζhat_le G hb C hk1 hk3 (q0 t) (q0dot t)
      (fun l ↦ q l t) (fun l ↦ qdot l t) (fun l ↦ ηhat l t) (fun l ↦ ζhat l t) (fun l ↦ ρ l t)
    dsimp only at h2
    have hm1 : k1 * lamHBar * ‖z.e‖ ≤ k1 * lamHBar * χ :=
      mul_le_mul_of_nonneg_left he (mul_nonneg hk1 hlamH_nn)
    have hm2 : lamHBar * ‖z.r‖ ≤ lamHBar * χ := mul_le_mul_of_nonneg_left hr hlamH_nn
    have hm3 : k3 * ‖z.ηtilde‖ ≤ k3 * χ := mul_le_mul_of_nonneg_left hηt hk3
    calc ‖ζhat j t‖ ≤ ‖stack3 (fun l ↦ ζhat l t)‖ := h1
      _ ≤ k1 * lamHBar * ‖z.e‖ + lamHBar * ‖z.r‖ + k3 * ‖z.ηtilde‖ + ‖z.rtilde‖ + ‖z.ρ‖ := h2
      _ ≤ k1 * lamHBar * χ + lamHBar * χ + k3 * χ + χ + χ := by linarith
      _ = (lamHBar * (k1 + 1) + k3 + 2) * χ := by ring
  have hκ_all : ∀ j : Fin N, ‖pack6 (η j t) (ζhat j t)‖ ≤ upsilonRadius lamHBar k1 k3 χ := fun j ↦
    norm_pack6_η_ζhat_le_upsilonRadius G hb C θstar hk1 hk3
      (q0 t) (q0dot t) (fun l ↦ q l t) (fun l ↦ qdot l t) (fun l ↦ ηhat l t)
      (fun l ↦ ζhat l t) (fun l ↦ ρ l t) (fun l ↦ θhat l t) hzD j
  have hq_all : ∀ j : Fin N, ‖q j t‖ ≤ q0Bar + χ := fun j ↦ by
    have hej : ‖trackingError (q0 t) (q j t)‖ ≤ χ := by
      have h1' : ‖unstack3 z.e j‖ ≤ ‖z.e‖ := norm_unstack3_le z.e j
      have h2' : unstack3 z.e j = trackingError (q0 t) (q j t) := by simp [z]
      exact (h2' ▸ h1').trans he
    have hsub : q j t = q0 t - trackingError (q0 t) (q j t) := by rw [trackingError_def]; abel
    rw [hsub]
    exact (norm_sub_le _ _).trans (add_le_add (htarg_bd.2.2 t ht).1 hej)
  have hqdoti : ‖qdot i t‖ ≤ q0DotBar + (k1 + 1) * χ := by
    have hei : ‖trackingError (q0 t) (q i t)‖ ≤ χ := by
      have h1' : ‖unstack3 z.e i‖ ≤ ‖z.e‖ := norm_unstack3_le z.e i
      have h2' : unstack3 z.e i = trackingError (q0 t) (q i t) := by simp [z]
      exact (h2' ▸ h1').trans he
    have hri : ‖(q0dot t - qdot i t) + k1 • trackingError (q0 t) (q i t)‖ ≤ χ := by
      have h1' : ‖unstack3 z.r i‖ ≤ ‖z.r‖ := norm_unstack3_le z.r i
      have h2' :
          unstack3 z.r i = (q0dot t - qdot i t) + k1 • trackingError (q0 t) (q i t) := by
        simp [z]
      exact (h2' ▸ h1').trans hr
    rw [show qdot i t = q0dot t + k1 • trackingError (q0 t) (q i t) -
        ((q0dot t - qdot i t) + k1 • trackingError (q0 t) (q i t)) from by abel]
    have hns := norm_sub_le (q0dot t + k1 • trackingError (q0 t) (q i t))
      ((q0dot t - qdot i t) + k1 • trackingError (q0 t) (q i t))
    have hna := norm_add_le (q0dot t) (k1 • trackingError (q0 t) (q i t))
    have hsmul : ‖k1 • trackingError (q0 t) (q i t)‖ ≤ k1 * χ := by
      rw [norm_smul, Real.norm_of_nonneg hk1]
      exact mul_le_mul_of_nonneg_left hei hk1
    linarith only [hns, hna, hsmul, hri, (htarg_bd.2.2 t ht).2]
  have hηti : ∀ j : Fin N, ‖η j t - ηhat j t‖ ≤ χ := fun j ↦ by
    have h1' : ‖unstack3 z.ηtilde j‖ ≤ ‖z.ηtilde‖ := norm_unstack3_le z.ηtilde j
    have h2' : unstack3 z.ηtilde j = η j t - ηhat j t := by simp [z, η]
    exact (h2' ▸ h1').trans hηt
  have hηhat_i : ‖ηhat i t‖ ≤ (lamHBar + 1) * χ := by
    rw [show ηhat i t = η i t - (η i t - ηhat i t) from by abel]
    calc ‖η i t - (η i t - ηhat i t)‖ ≤ ‖η i t‖ + ‖η i t - ηhat i t‖ := norm_sub_le _ _
      _ ≤ lamHBar * χ + χ := add_le_add (hη_all i) (hηti i)
      _ = (lamHBar + 1) * χ := by ring
  have hρi : ∀ j : Fin N, ‖ρ j t‖ ≤ χ := fun j ↦ by
    have h1' : ‖unstack3 z.ρ j‖ ≤ ‖z.ρ‖ := norm_unstack3_le z.ρ j
    have h2' : unstack3 z.ρ j = ρ j t := by simp [z]
    exact (h2' ▸ h1').trans hρ
  have hu_all : ∀ j : Fin N,
      ‖u j t‖ ≤ gInvBar * (PhiBar + k2 * (((2 * k1 + 1) * lamHBar + 2 * k3 + 3) * χ)) := by
    intro j
    dsimp only [u]
    rw [distributedController_def]
    have hcomb :
        ‖k1 • η j t + ζhat j t - k3 • (η j t - ηhat j t) - ρ j t‖ ≤
          ((2 * k1 + 1) * lamHBar + 2 * k3 + 3) * χ := by
      calc ‖k1 • η j t + ζhat j t - k3 • (η j t - ηhat j t) - ρ j t‖
          ≤ ‖k1 • η j t + ζhat j t - k3 • (η j t - ηhat j t)‖ + ‖ρ j t‖ :=
            norm_sub_le _ _
        _ ≤ ‖k1 • η j t + ζhat j t‖ + ‖k3 • (η j t - ηhat j t)‖ + ‖ρ j t‖ := by
            gcongr; exact norm_sub_le _ _
        _ ≤ ‖k1 • η j t‖ + ‖ζhat j t‖ + ‖k3 • (η j t - ηhat j t)‖ + ‖ρ j t‖ := by
            gcongr; exact norm_add_le _ _
        _ = k1 * ‖η j t‖ + ‖ζhat j t‖ + k3 * ‖η j t - ηhat j t‖ + ‖ρ j t‖ := by
            rw [norm_smul, Real.norm_of_nonneg hk1, norm_smul, Real.norm_of_nonneg hk3]
        _ ≤ k1 * (lamHBar * χ) + (lamHBar * (k1 + 1) + k3 + 2) * χ + k3 * χ + χ := by
            linarith [mul_le_mul_of_nonneg_left (hη_all j) hk1, hζ_all j,
              mul_le_mul_of_nonneg_left (hηti j) hk3, hρi j]
        _ = ((2 * k1 + 1) * lamHBar + 2 * k3 + 3) * χ := by ring
    have hgInvBar_nn : 0 ≤ gInvBar :=
      (norm_nonneg _).trans (hgInv_bd j (q j t) (hq_all j))
    have hPhi_j : ‖Φ j (pack6 (η j t) (ζhat j t)) (θhat j t)‖ ≤ PhiBar :=
      hPhi_bd j _ (θhat j t) (hκ_all j) (hθhat_bd j t ht)
    have hPhiBar_nn : 0 ≤ PhiBar := (norm_nonneg _).trans hPhi_j
    calc ‖(gInv j (q j t)).toEuclideanLin (Φ j (pack6 (η j t) (ζhat j t)) (θhat j t) +
            k2 • (k1 • η j t + ζhat j t - k3 • (η j t - ηhat j t) - ρ j t))‖
        ≤ ‖(gInv j (q j t)).toEuclideanLin.toContinuousLinearMap‖ *
            ‖Φ j (pack6 (η j t) (ζhat j t)) (θhat j t) +
              k2 • (k1 • η j t + ζhat j t - k3 • (η j t - ηhat j t) - ρ j t)‖ :=
          ContinuousLinearMap.le_opNorm
            ((gInv j (q j t)).toEuclideanLin.toContinuousLinearMap) _
      _ ≤ gInvBar *
            (‖Φ j (pack6 (η j t) (ζhat j t)) (θhat j t)‖ +
              ‖k2 • (k1 • η j t + ζhat j t - k3 • (η j t - ηhat j t) - ρ j t)‖) :=
          mul_le_mul (hgInv_bd j (q j t) (hq_all j)) (norm_add_le _ _)
            (norm_nonneg _) hgInvBar_nn
      _ ≤ gInvBar * (PhiBar + k2 * (((2 * k1 + 1) * lamHBar + 2 * k3 + 3) * χ)) := by
          rw [norm_smul, Real.norm_of_nonneg hk2.le]
          gcongr
  set uBar := gInvBar * (PhiBar + k2 * (((2 * k1 + 1) * lamHBar + 2 * k3 + 3) * χ))
  have hgu_all : ∀ j : Fin N, ‖(g j (q j t)).toEuclideanLin (u j t)‖ ≤ gBar * uBar := fun j ↦ by
    calc _ ≤ ‖(g j (q j t)).toEuclideanLin.toContinuousLinearMap‖ * ‖u j t‖ :=
          ContinuousLinearMap.le_opNorm ((g j (q j t)).toEuclideanLin.toContinuousLinearMap) _
      _ ≤ gBar * uBar := mul_le_mul (hg_bd j (q j t) (hq_all j)) (hu_all j) (norm_nonneg _) hgBar
  have hζ_rhs :
      ‖(∑ j ∈ G.neighborFinset i,
          ((g j (q j t)).toEuclideanLin (u j t) - (g i (q i t)).toEuclideanLin (u i t))) -
        b i • (((C i)ᵀ * C i).toEuclideanLin ((g i (q i t)).toEuclideanLin (u i t))) -
        (k3 ^ 2 - 2) • (η i t - ηhat i t) - (2 * k3 + k4 + k5) • ρ i t‖ ≤
        (2 * (N : ℝ) + lamHBar) * gBar * uBar +
          (|k3 ^ 2 - 2| + |2 * k3 + k4 + k5|) * χ := by
    have hsum_nb :
        ‖∑ j ∈ G.neighborFinset i,
          ((g j (q j t)).toEuclideanLin (u j t) - (g i (q i t)).toEuclideanLin (u i t))‖ ≤
        2 * (N : ℝ) * gBar * uBar := by
      calc _ ≤ ∑ j ∈ G.neighborFinset i,
              ‖(g j (q j t)).toEuclideanLin (u j t) - (g i (q i t)).toEuclideanLin (u i t)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _j ∈ G.neighborFinset i, (2 * gBar * uBar) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have h1' := hgu_all j
            have h2' := hgu_all i
            exact (norm_sub_le _ _).trans (by linarith)
        _ = ((G.neighborFinset i).card : ℝ) * (2 * gBar * uBar) := by simp
        _ ≤ (N : ℝ) * (2 * gBar * uBar) := by
            have hgu_nn : 0 ≤ 2 * gBar * uBar := by
              have h0 := (norm_nonneg _).trans (hgu_all i)
              linarith
            have hcard : ((G.neighborFinset i).card : ℝ) ≤ (N : ℝ) := by
              exact_mod_cast (G.neighborFinset i).card_le_univ.trans_eq (Fintype.card_fin N)
            exact mul_le_mul_of_nonneg_right hcard hgu_nn
        _ = 2 * (N : ℝ) * gBar * uBar := by ring
    have hpin_term :
        ‖b i • (((C i)ᵀ * C i).toEuclideanLin ((g i (q i t)).toEuclideanLin (u i t)))‖ ≤
          lamHBar * gBar * uBar := by
      refine (norm_pinningBlock_toEuclideanLin_le G hb C i _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hgu_all i) hlamH_nn
    have hη_term : ‖(k3 ^ 2 - 2) • (η i t - ηhat i t)‖ ≤ |k3 ^ 2 - 2| * χ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hηti i) (abs_nonneg _)
    have hρ_term : ‖(2 * k3 + k4 + k5) • ρ i t‖ ≤ |2 * k3 + k4 + k5| * χ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hρi i) (abs_nonneg _)
    calc _ ≤ ‖∑ j ∈ G.neighborFinset i,
                ((g j (q j t)).toEuclideanLin (u j t) - (g i (q i t)).toEuclideanLin (u i t))‖ +
            ‖b i • (((C i)ᵀ * C i).toEuclideanLin ((g i (q i t)).toEuclideanLin (u i t)))‖ +
            ‖(k3 ^ 2 - 2) • (η i t - ηhat i t)‖ + ‖(2 * k3 + k4 + k5) • ρ i t‖ := by
          calc _ ≤ _ + ‖(2 * k3 + k4 + k5) • ρ i t‖ := norm_sub_le _ _
            _ ≤ _ + ‖(k3 ^ 2 - 2) • (η i t - ηhat i t)‖ + ‖(2 * k3 + k4 + k5) • ρ i t‖ := by
                gcongr; exact norm_sub_le _ _
            _ ≤ _ := by gcongr; exact norm_sub_le _ _
      _ ≤ 2 * (N : ℝ) * gBar * uBar + lamHBar * gBar * uBar +
            |k3 ^ 2 - 2| * χ + |2 * k3 + k4 + k5| * χ := by linarith
      _ = (2 * (N : ℝ) + lamHBar) * gBar * uBar + (|k3 ^ 2 - 2| + |2 * k3 + k4 + k5|) * χ := by
          ring
  set τi := (DΦ i (pack6 (η i t) (ζhat i t)) (θhat i t)).adjoint (ζhat i t + k1 • η i t) -
    k6 • (θhat i t - ∑ j ∈ G.neighborFinset i, (θhat j t - θhat i t))
  have hθdot : ‖krsticProj (Γ i) θbar eps τi (θhat i t)‖ ≤
      (1 + lamΓMax / lamΓMin) * lamΓMax *
        (LPhi * (((2 * k1 + 1) * lamHBar + k3 + 2) * χ) +
          k6 * (1 + 2 * (N : ℝ)) * (Real.sqrt (1 + eps) * θbar)) := by
    have hproj := norm_krsticProj_le (hΓ i) hθbar heps τi (θhat i t)
    dsimp only at hproj
    set lamMin_i := (hΓ i).isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin p) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    set lamMax_i := (hΓ i).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    have hlamMin_i_pos : 0 < lamMin_i := lt_of_lt_of_le hlamΓMin (hΓ_low i)
    have hlamMax_i_nn : 0 ≤ lamMax_i :=
      hlamMin_i_pos.le.trans ((hΓ i).isHermitian.eigenvalues₀_antitone (Fin.zero_le _))
    have hlamΓMax_nn : 0 ≤ lamΓMax := hlamMax_i_nn.trans (hΓ_high i)
    have hratio : 1 + lamMax_i / lamMin_i ≤ 1 + lamΓMax / lamΓMin := by
      gcongr
      · exact hΓ_high i
      · exact hΓ_low i
    have hΓτ : ‖(Γ i).toEuclideanLin τi‖ ≤ lamΓMax * ‖τi‖ :=
      ((hΓ i).posSemidef.norm_toEuclideanLin_le_eigenvalues₀_zero_mul_norm τi).trans
        (mul_le_mul_of_nonneg_right (hΓ_high i) (norm_nonneg _))
    have hτ : ‖τi‖ ≤ LPhi * (((2 * k1 + 1) * lamHBar + k3 + 2) * χ) +
        k6 * (1 + 2 * (N : ℝ)) * (Real.sqrt (1 + eps) * θbar) := by
      have hDΦ_norm : ‖(DΦ i (pack6 (η i t) (ζhat i t)) (θhat i t)).adjoint‖ ≤ LPhi := by
        rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint]
        exact hDΦ_bd i _ (θhat i t) (hκ_all i) (hθhat_bd i t ht)
      have hvec1 : ‖ζhat i t + k1 • η i t‖ ≤ ((2 * k1 + 1) * lamHBar + k3 + 2) * χ := by
        calc ‖ζhat i t + k1 • η i t‖
            ≤ ‖ζhat i t‖ + ‖k1 • η i t‖ := norm_add_le _ _
          _ = ‖ζhat i t‖ + k1 * ‖η i t‖ := by rw [norm_smul, Real.norm_of_nonneg hk1]
          _ ≤ (lamHBar * (k1 + 1) + k3 + 2) * χ + k1 * (lamHBar * χ) :=
              add_le_add (hζ_all i) (mul_le_mul_of_nonneg_left (hη_all i) hk1)
          _ = ((2 * k1 + 1) * lamHBar + k3 + 2) * χ := by ring
      have hterm1 :
          ‖(DΦ i (pack6 (η i t) (ζhat i t)) (θhat i t)).adjoint
              (ζhat i t + k1 • η i t)‖ ≤
            LPhi * (((2 * k1 + 1) * lamHBar + k3 + 2) * χ) :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hDΦ_norm hvec1 (norm_nonneg _) hLPhi)
      have hsum_θ : ‖θhat i t - ∑ j ∈ G.neighborFinset i, (θhat j t - θhat i t)‖ ≤
          (1 + 2 * (N : ℝ)) * (Real.sqrt (1 + eps) * θbar) := by
        set Rθ := Real.sqrt (1 + eps) * θbar
        have hsum_nb :
            ‖∑ j ∈ G.neighborFinset i, (θhat j t - θhat i t)‖ ≤ 2 * (N : ℝ) * Rθ := by
          calc _ ≤ ∑ j ∈ G.neighborFinset i, ‖θhat j t - θhat i t‖ := norm_sum_le _ _
            _ ≤ ∑ _j ∈ G.neighborFinset i, (2 * Rθ) := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                have h1 := hθhat_bd j t ht
                have h2 := hθhat_bd i t ht
                exact (norm_sub_le _ _).trans (by linarith)
            _ = ((G.neighborFinset i).card : ℝ) * (2 * Rθ) := by simp
            _ ≤ (N : ℝ) * (2 * Rθ) := by
                have hRθ_nn : 0 ≤ 2 * Rθ := by
                  have h0 := (norm_nonneg (θhat i t)).trans (hθhat_bd i t ht)
                  linarith
                have hcard : ((G.neighborFinset i).card : ℝ) ≤ (N : ℝ) := by
                  exact_mod_cast (G.neighborFinset i).card_le_univ.trans_eq (Fintype.card_fin N)
                exact mul_le_mul_of_nonneg_right hcard hRθ_nn
            _ = 2 * (N : ℝ) * Rθ := by ring
        calc ‖θhat i t - ∑ j ∈ G.neighborFinset i, (θhat j t - θhat i t)‖
            ≤ ‖θhat i t‖ + ‖∑ j ∈ G.neighborFinset i, (θhat j t - θhat i t)‖ := norm_sub_le _ _
          _ ≤ Rθ + 2 * (N : ℝ) * Rθ := add_le_add (hθhat_bd i t ht) hsum_nb
          _ = (1 + 2 * (N : ℝ)) * Rθ := by ring
      have hterm2 : ‖k6 • (θhat i t - ∑ j ∈ G.neighborFinset i, (θhat j t - θhat i t))‖ ≤
          k6 * (1 + 2 * (N : ℝ)) * (Real.sqrt (1 + eps) * θbar) := by
        rw [norm_smul, Real.norm_of_nonneg hk6, mul_assoc]
        exact mul_le_mul_of_nonneg_left hsum_θ hk6
      exact (norm_sub_le _ _).trans (add_le_add hterm1 hterm2)
    have hprod : (1 + lamMax_i / lamMin_i) * ‖(Γ i).toEuclideanLin τi‖ ≤
        (1 + lamΓMax / lamΓMin) * (lamΓMax *
          (LPhi * (((2 * k1 + 1) * lamHBar + k3 + 2) * χ) +
            k6 * (1 + 2 * (N : ℝ)) * (Real.sqrt (1 + eps) * θbar))) :=
      mul_le_mul hratio (hΓτ.trans (mul_le_mul_of_nonneg_left hτ hlamΓMax_nn))
        (norm_nonneg _) (by positivity)
    exact hproj.trans (by linarith only [hprod])
  exact ⟨hη_all i, hζ_all i, hηhat_i, hρi i, hq_all i, hqdoti, hθhat_bd i t ht,
    hu_all i, hζ_rhs, hθdot⟩

end MainTheorem

end Papers.arxiv_2501_04160
