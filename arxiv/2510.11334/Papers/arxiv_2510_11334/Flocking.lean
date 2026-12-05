module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ancona, Mohamed Bentaibi, Francesco
   Rossi, "Exponential convergence of multiagent systems with lack of connection",
   arXiv:2510.11334, https://arxiv.org/abs/2510.11334. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Metric
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Papers.arxiv_2510_11334.Defs
public import Papers.arxiv_2510_11334.MainResult

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2510_11334.WellPosedness

/-!
# Second-Order Cucker–Smale Flocking and Velocity Alignment Under Lack of Connection

This module formalizes the second-order Cucker–Smale multiagent theory in Lean with standard
axioms for `PE1st2ndArxiv.tex`, establishing position diameter
growth bounds, step-by-step velocity diameter contraction under recurring $(T, \mu)$-connectivity
with a globally reachable node, sufficient tail conditions for unconditional velocity alignment
and flocking, and the sharp exponent thresholds for the classical Cucker–Smale kernel
$\phi_\beta(r) = (1 + r^2)^{-\beta}$.

## Main declarations

* `IsSecondOrderSol.shift`, `IsSecondOrderSol.posDiam_add_le`, `IsSecondOrderSol.posDiam_le`,
  `IsSecondOrderSol.posDiam_period_sum_le`: time-shift invariance and linear position-diameter
  growth bounds $D_X(t_0 + t) \le D_X(t_0) + t\,D_V(t_0)$ for second-order Carathéodory
  trajectories.
* `flockingStepRate`, `flockingStepRate_eq_nonlinearRateSharp`, `flockingDecayConst`,
  `theorem3_velDiam_step_repaired`, `theorem3_velDiam_prod_repaired`: state-dependent period
  contraction factor $C(n\tau)$ and repaired step-by-step velocity diameter estimate at period
  $\tau = d^* T$.
* `theorem3_paper_tau_counterexample`: standing-assumption counterexample showing that the printed
  rescaled period $\tau = d^* T / \phi(0)$ in `\eqref{e-stimaV}` can fail at $n = 0$ when
  $\phi(0) > 1$.
* `theorem3_alignment_of_nonneg`, `theorem3_alignment`: unconditional velocity alignment
  ($D_V(t) \to 0$ and `Aligns v`) whenever $\phi(r)^{d^*}$ is non-integrable at $+\infty$.
* `theorem3_flocking_of_eventually_ge`, `theorem3_flocking_of_seq_limit`,
  `theorem3_flocking_of_seq_limit_repaired`, `theorem3_flocking_of_tendsto_atTop`: unconditional
  flocking (`Flocks x v`) under sequential and continuous asymptotic lower bounds on
  $r\,\phi(r)^{d^*}$ (including verbatim validity of the sequential threshold with the printed
  $\tau = d^* T / \phi(0)$).
* `cuckerSmaleKernel`, `isCuckerSmaleKernel_cuckerSmaleKernel`, `cuckerSmale_alignment`,
  `cuckerSmale_flocking`, `exists_three_agent_planar_cuckerSmale_flocking_witness`: classical
  Cucker–Smale communication kernel $\phi_\beta(r) = (1 + r^2)^{-\beta}$, alignment for
  $\beta \le \frac{1}{2 d^*}$, flocking for $\beta < \frac{1}{2 d^*}$, and a non-degenerate
  three-agent planar sparse-connectivity witness.

## Source correspondence

* `PE1st2ndArxiv.tex`:
  * Section 1, Theorem 3 (`\label{t-main2}`, `\eqref{e-ODE-2nd}`, `\label{hyp:Lip2}`,
    `\eqref{e-stimaV}`, lines 227–266): second-order velocity contraction, unconditional alignment,
    and unconditional flocking.
  * Section 1, Remark 1 (lines 267–269): Cucker–Smale kernel $\phi(r) = (1 + r^2)^{-\beta}$ with
    alignment threshold $\beta \le \frac{1}{2 d^*}$ and flocking threshold
    $\beta < \frac{1}{2 d^*}$.
  * Section 4.3, Proposition 10 (`\label{p-2nd}`, `\eqref{e-DX}`, `\eqref{e-DV}`,
    `\eqref{e-DX-dyn}`, lines 729–757) and proof of Theorem 3 (`\eqref{e-V2}`, `\eqref{e-raabe}`,
    `\eqref{e-raabe-L0}`, lines 759–803). Note that Statements 1–3 of Proposition 10
    (`existsUnique_secondOrderSol`, `IsSecondOrderSol.velSupportHull_subset`, and
    `IsSecondOrderSol.velDiam_antitone`) are established in `WellPosedness.lean`.

## Formalization notes

* **Statement discrepancy in Theorem 3 (Eq. (15), lines 250–252 of
  `arXiv:2510.11334v1`)**: The step-by-step velocity contraction Eq. (15) inherits the
  same time-rescaling convention $\tau = d^* T / \phi(0)$ from Corollary 2. When
  $\phi(0) > 1$ and the $(T, \mu)$-connectivity arcs are active only on the second half of each
  window $[k T, (k + 1) T]$, all interactions vanish on $[0, \tau]$ so $D_V(\tau) = D_V(0) >
  C(0)\,D_V(0)$ (`theorem3_paper_tau_counterexample`). Replacing the period by the unrescaled
  graph-length window $\tau = d^* T$ restores Eq. (15) unconditionally
  (`theorem3_velDiam_step_repaired`). Moreover, both asymptotic bullets of Theorem 3 — alignment
  under non-integrability of $\phi^{d^*}$ (`theorem3_alignment`) and flocking under the sequential
  or continuous asymptotic condition (`theorem3_flocking_of_seq_limit`,
  `theorem3_flocking_of_tendsto_atTop`) — hold verbatim as stated in the paper, including with the
  printed parameter $\tau = d^* T / \phi(0)$ inside the sequential limit condition.
-/

@[expose] public section

open Filter Function MeasureTheory Relation Set
open scoped NNReal Topology

namespace Papers.arxiv_2510_11334

/-! ### Time-shift invariance and position diameter growth -/

section SecondOrderProperties

private lemma fl_ac_comp_add_left {X : Type*} [PseudoMetricSpace X]
    {f : ℝ → X} {t₀ a b : ℝ} (hf : AbsolutelyContinuousOnInterval f (t₀ + a) (t₀ + b)) :
    AbsolutelyContinuousOnInterval (fun t ↦ f (t₀ + t)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := hf ε hε
  refine ⟨δ, hδ, fun E hE hsum ↦ ?_⟩
  let E' : ℕ × (ℕ → ℝ × ℝ) := (E.1, fun k ↦ (t₀ + (E.2 k).1, t₀ + (E.2 k).2))
  have hmem_uIcc {s : ℝ} (hs : s ∈ uIcc a b) : t₀ + s ∈ uIcc (t₀ + a) (t₀ + b) := by
    simp only [uIcc, mem_Icc] at hs ⊢; exact ⟨by grind, by grind⟩
  have hE' : E' ∈ AbsolutelyContinuousOnInterval.disjWithin (t₀ + a) (t₀ + b) := by
    refine ⟨fun k hk ↦ ⟨hmem_uIcc (hE.1 k hk).1, hmem_uIcc (hE.1 k hk).2⟩, ?_⟩
    intro k₁ hk₁ k₂ hk₂ hne
    change Disjoint (uIoc (E'.2 k₁).1 (E'.2 k₁).2) (uIoc (E'.2 k₂).1 (E'.2 k₂).2)
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have hsub {p q : ℝ} (hz : z ∈ uIoc (t₀ + p) (t₀ + q)) : z - t₀ ∈ uIoc p q := by
      simp only [uIoc, mem_Ioc] at hz ⊢; exact ⟨by grind, by grind⟩
    exact Set.disjoint_left.mp (hE.2 hk₁ hk₂ hne) (hsub hz₁) (hsub hz₂)
  exact H E' hE' (by simpa [E', dist_add_left] using hsum)


/-- Time-shift invariance of `IsSecondOrderSol` by any nonnegative offset $t_0 \ge 0$. -/
theorem IsSecondOrderSol.shift {N d : ℕ} {phi : ℝ → ℝ} {M : Fin N → Fin N → ℝ → ℝ}
    {x v : ℝ → Fin N → Euc d} (hsol : IsSecondOrderSol phi M x v) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    IsSecondOrderSol phi (fun i j s ↦ M i j (t₀ + s)) (fun s ↦ x (t₀ + s))
      (fun s ↦ v (t₀ + s)) := by
  obtain ⟨hac, hd⟩ := (isSecondOrderSol_def phi M x v).mp hsol
  rw [isSecondOrderSol_def]
  refine ⟨fun a b ha hab i ↦ ⟨fl_ac_comp_add_left (hac (t₀ + a) (t₀ + b)
      (add_nonneg ht₀ ha) (by linarith) i).1,
    fl_ac_comp_add_left (hac (t₀ + a) (t₀ + b) (add_nonneg ht₀ ha) (by linarith) i).2⟩, ?_⟩
  have hpre : (fun s ↦ t₀ + s) ⁻¹' Ici t₀ = Ici (0 : ℝ) := by ext s; simp [mem_Ici]
  have hmp : MeasurePreserving (fun s ↦ t₀ + s)
      (volume.restrict (Ici 0)) (volume.restrict (Ici t₀)) := by
    have h := (measurePreserving_add_left (volume : Measure ℝ) t₀).restrict_preimage
      (s := Ici t₀) measurableSet_Ici
    rwa [hpre] at h
  have hae := ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr ht₀) hd
  filter_upwards [hmp.quasiMeasurePreserving.ae hae] with s hs i
  have hinner : HasDerivAt (fun r ↦ t₀ + r) 1 s := by simpa using (hasDerivAt_id s).const_add t₀
  refine ⟨((hs i).1.scomp s hinner).congr_deriv (one_smul ℝ _), ?_⟩
  refine ((hs i).2.scomp s hinner).congr_deriv ?_
  rw [one_smul, secondOrderVelRHS_def, secondOrderVelRHS_def]

/-- Linear position-diameter growth estimate $D_X(t_0 + t) \le D_X(t_0) + t\,D_V(t_0)$ for all
$t_0 \ge 0$ and $t \ge 0$ along any second-order Carathéodory trajectory. -/
theorem IsSecondOrderSol.posDiam_add_le {N d : ℕ} {phi : ℝ → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} {x v : ℝ → Fin N → Euc d}
    (hM : IsBoundedWeights M) (hphi : IsCuckerSmaleKernel phi)
    (hsol : IsSecondOrderSol phi M x v) {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : 0 ≤ t) :
    posDiam (x (t₀ + t)) ≤ posDiam (x t₀) + t * velDiam (v t₀) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [posDiam_def, stateDiam_eq_zero_of_le_one]
  · rw [posDiam_def, stateDiam_le_iff hN]
    intro i j
    have hM' := hM.shift ht₀
    have hsol' := hsol.shift ht₀
    obtain ⟨hcont', hint'⟩ :=
      (isSecondOrderSol_iff_integral hM' hphi.continuousOn
        (fun s ↦ x (t₀ + s)) (fun s ↦ v (t₀ + s))).mp hsol'
    have hvi : IntervalIntegrable (fun r ↦ v (t₀ + r) i) volume 0 t :=
      ((hcont' i).2.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
    have hvj : IntervalIntegrable (fun r ↦ v (t₀ + r) j) volume 0 t :=
      ((hcont' j).2.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
    have hxi := (hint' t ht i).1
    have hxj := (hint' t ht j).1
    rw [add_zero] at hxi hxj
    have hdiff : x (t₀ + t) i - x (t₀ + t) j =
        (x t₀ i - x t₀ j) + ∫ r in (0 : ℝ)..t, (v (t₀ + r) i - v (t₀ + r) j) := by
      rw [hxi, hxj, intervalIntegral.integral_sub hvi hvj]; abel
    have hint_norm : ‖∫ r in (0 : ℝ)..t, (v (t₀ + r) i - v (t₀ + r) j)‖ ≤
        velDiam (v t₀) * |t - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ ?_
      rw [uIoc_of_le ht] at hr
      calc ‖v (t₀ + r) i - v (t₀ + r) j‖
        _ ≤ velDiam (v (t₀ + r)) := by rw [velDiam_def]; exact norm_sub_le_stateDiam _ i j
        _ ≤ velDiam (v t₀) := hsol.velDiam_antitone hM hphi ht₀ (by linarith [hr.1])
    rw [sub_zero, abs_of_nonneg ht, mul_comm] at hint_norm
    rw [hdiff]
    calc ‖(x t₀ i - x t₀ j) + ∫ r in (0 : ℝ)..t, (v (t₀ + r) i - v (t₀ + r) j)‖
      _ ≤ ‖x t₀ i - x t₀ j‖ + ‖∫ r in (0 : ℝ)..t, (v (t₀ + r) i - v (t₀ + r) j)‖ :=
          norm_add_le _ _
      _ ≤ posDiam (x t₀) + t * velDiam (v t₀) := by
          gcongr
          rw [posDiam_def]; exact norm_sub_le_stateDiam (x t₀) i j

/-- Position diameter growth bound $D_X(t) \le D_X(0) + t\,D_V(0)$ from initial time $t_0 = 0$. -/
theorem IsSecondOrderSol.posDiam_le {N d : ℕ} {phi : ℝ → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} {x v : ℝ → Fin N → Euc d}
    (hM : IsBoundedWeights M) (hphi : IsCuckerSmaleKernel phi)
    (hsol : IsSecondOrderSol phi M x v) {t : ℝ} (ht : 0 ≤ t) :
    posDiam (x t) ≤ posDiam (x 0) + t * velDiam (v 0) := by
  simpa only [zero_add] using hsol.posDiam_add_le hM hphi le_rfl ht

/-- Iterated position diameter bound across $n$ periods of length $\tau \ge 0$:
$D_X(n\tau) \le D_X(0) + \tau \sum_{j=0}^{n-1} D_V(j\tau)$. -/
theorem IsSecondOrderSol.posDiam_period_sum_le {N d : ℕ} {phi : ℝ → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} {x v : ℝ → Fin N → Euc d}
    (hM : IsBoundedWeights M) (hphi : IsCuckerSmaleKernel phi)
    (hsol : IsSecondOrderSol phi M x v) {τ : ℝ} (hτ : 0 ≤ τ) (n : ℕ) :
    posDiam (x ((n : ℝ) * τ)) ≤
      posDiam (x 0) + τ * ∑ j ∈ Finset.range n, velDiam (v ((j : ℝ) * τ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := hsol.posDiam_add_le hM hphi (t₀ := (n : ℝ) * τ) (t := τ)
      (mul_nonneg (Nat.cast_nonneg n) hτ) hτ
    rw [show (n : ℝ) * τ + τ = ((n + 1 : ℕ) : ℝ) * τ by push_cast; ring] at hstep
    rw [Finset.sum_range_succ, mul_add]
    linarith

end SecondOrderProperties

/-! ### Step-by-step velocity contraction and rescaled-period counterexample -/

section StepContractionAndCounterexample

/-- State-dependent single-period velocity diameter contraction factor
$C(n\tau) := 1 - \frac{1}{2}\left(\frac{\phi(D_0 + (n+1)\tau V_0)\mu T}{N +
\phi(D_0 + (n+1)\tau V_0)\mu T}\right)^{d^*} \exp\left(-2\frac{N-1}{N} d^* T \phi(0)\right)$. -/
noncomputable def flockingStepRate (N dStar : ℕ) (T μ : ℝ) (phi : ℝ → ℝ)
    (D₀ V₀ τ : ℝ) (n : ℕ) : ℝ :=
  1 - (1 / 2) *
    ((phi (D₀ + ((n + 1 : ℕ) : ℝ) * τ * V₀) * μ * T) /
      ((N : ℝ) + phi (D₀ + ((n + 1 : ℕ) : ℝ) * τ * V₀) * μ * T)) ^ dStar *
    Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * (dStar : ℝ) * T * phi 0)

/-- Definitional unfolding of `flockingStepRate`. -/
theorem flockingStepRate_def (N dStar : ℕ) (T μ : ℝ) (phi : ℝ → ℝ)
    (D₀ V₀ τ : ℝ) (n : ℕ) :
    flockingStepRate N dStar T μ phi D₀ V₀ τ n =
      1 - (1 / 2) *
        ((phi (D₀ + ((n + 1 : ℕ) : ℝ) * τ * V₀) * μ * T) /
          ((N : ℝ) + phi (D₀ + ((n + 1 : ℕ) : ℝ) * τ * V₀) * μ * T)) ^ dStar *
        Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * (dStar : ℝ) * T * phi 0) := rfl

/-- Exact identification of `flockingStepRate` with `nonlinearRateSharp` evaluated at local lower
bound $\underline{m}_n = \phi(D_0 + (n + 1)\tau V_0)$ and global upper bound
$\overline{m} = \phi(0)$. -/
theorem flockingStepRate_eq_nonlinearRateSharp (N dStar : ℕ) (T μ : ℝ) (phi : ℝ → ℝ)
    (D₀ V₀ τ : ℝ) (n : ℕ) :
    flockingStepRate N dStar T μ phi D₀ V₀ τ n =
      nonlinearRateSharp N dStar T μ (phi (D₀ + ((n + 1 : ℕ) : ℝ) * τ * V₀)) (phi 0) := by
  rw [flockingStepRate_def, nonlinearRateSharp_def]

/-- Strict positivity of `flockingStepRate` for $N \ge 1$, $T > 0$, $\mu > 0$,
`IsCuckerSmaleKernel phi`, and nonnegative parameters $D_0, V_0, \tau \ge 0$. -/
theorem flockingStepRate_pos {N : ℕ} (hN : 1 ≤ N) (dStar : ℕ) {T μ : ℝ}
    (hT : 0 < T) (hμ : 0 < μ) {phi : ℝ → ℝ} (hphi : IsCuckerSmaleKernel phi)
    {D₀ V₀ τ : ℝ} (hD₀ : 0 ≤ D₀) (hV₀ : 0 ≤ V₀) (hτ : 0 ≤ τ) (n : ℕ) :
    0 < flockingStepRate N dStar T μ phi D₀ V₀ τ n := by
  rw [flockingStepRate_eq_nonlinearRateSharp]
  have hphi_iff := (isCuckerSmaleKernel_iff phi).mp hphi
  exact nonlinearRateSharp_pos hN dStar hT hμ
    (hphi_iff.2.1 _ (by positivity)) (hphi_iff.2.1 0 le_rfl)

/-- Strict contractivity `flockingStepRate < 1` for $N \ge 1$, $T > 0$, $\mu > 0$,
`IsCuckerSmaleKernel phi`, and nonnegative parameters $D_0, V_0, \tau \ge 0$. -/
theorem flockingStepRate_lt_one {N : ℕ} (hN : 1 ≤ N) (dStar : ℕ) {T μ : ℝ}
    (hT : 0 < T) (hμ : 0 < μ) {phi : ℝ → ℝ} (hphi : IsCuckerSmaleKernel phi)
    {D₀ V₀ τ : ℝ} (hD₀ : 0 ≤ D₀) (hV₀ : 0 ≤ V₀) (hτ : 0 ≤ τ) (n : ℕ) :
    flockingStepRate N dStar T μ phi D₀ V₀ τ n < 1 := by
  rw [flockingStepRate_eq_nonlinearRateSharp]
  have hphi_iff := (isCuckerSmaleKernel_iff phi).mp hphi
  exact nonlinearRateSharp_lt_one hN dStar hT hμ
    (hphi_iff.2.1 _ (by positivity)) (hphi_iff.2.1 0 le_rfl)

/-- Time-independent exponential decay coefficient
$K_0 := \frac{1}{2}\left(\frac{\mu T}{N + \phi(0)\mu T}\right)^{d^*}
\exp\left(-2\frac{N-1}{N} d^* T \phi(0)\right)$ governing velocity alignment and flocking. -/
noncomputable def flockingDecayConst (N dStar : ℕ) (T μ phi0 : ℝ) : ℝ :=
  (1 / 2) * (μ * T / ((N : ℝ) + phi0 * μ * T)) ^ dStar *
    Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * (dStar : ℝ) * T * phi0)

/-- Definitional unfolding of `flockingDecayConst`. -/
theorem flockingDecayConst_def (N dStar : ℕ) (T μ phi0 : ℝ) :
    flockingDecayConst N dStar T μ phi0 =
      (1 / 2) * (μ * T / ((N : ℝ) + phi0 * μ * T)) ^ dStar *
        Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * (dStar : ℝ) * T * phi0) := rfl

/-- Strict positivity of `flockingDecayConst` when $N \ge 1$, $T > 0$, $\mu > 0$, and
$\phi_0 > 0$. -/
theorem flockingDecayConst_pos {N : ℕ} (hN : 1 ≤ N) (dStar : ℕ) {T μ phi0 : ℝ}
    (hT : 0 < T) (hμ : 0 < μ) (hphi0 : 0 < phi0) :
    0 < flockingDecayConst N dStar T μ phi0 := by
  rw [flockingDecayConst_def]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  positivity

/-- Upper bound `flockingStepRate ≤ exp(-flockingDecayConst * phi(...)^dStar)` valid for all
nonnegative parameters $D_0, V_0, \tau \ge 0$ and $n \in \mathbb{N}$. -/
theorem flockingStepRate_le_exp {N : ℕ} (hN : 1 ≤ N) (dStar : ℕ) {T μ : ℝ}
    (hT : 0 < T) (hμ : 0 < μ) {phi : ℝ → ℝ} (hphi : IsCuckerSmaleKernel phi)
    {D₀ V₀ τ : ℝ} (hD₀ : 0 ≤ D₀) (hV₀ : 0 ≤ V₀) (hτ : 0 ≤ τ) (n : ℕ) :
    flockingStepRate N dStar T μ phi D₀ V₀ τ n ≤
      Real.exp (-(flockingDecayConst N dStar T μ (phi 0) *
        phi (D₀ + ((n + 1 : ℕ) : ℝ) * τ * V₀) ^ dStar)) := by
  let r := D₀ + ((n + 1 : ℕ) : ℝ) * τ * V₀
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hphi_iff := (isCuckerSmaleKernel_iff phi).mp hphi
  have hpr_pos : 0 < phi r := hphi_iff.2.1 r hr
  have hp0_pos : 0 < phi 0 := hphi_iff.2.1 0 le_rfl
  have hpr_le : phi r ≤ phi 0 := hphi.phi_le_zero_val hr
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hden1 : 0 < (N : ℝ) + phi r * μ * T := by positivity
  have hden_le : (N : ℝ) + phi r * μ * T ≤ (N : ℝ) + phi 0 * μ * T := by
    have hmul : phi r * (μ * T) ≤ phi 0 * (μ * T) :=
      mul_le_mul_of_nonneg_right hpr_le (by positivity)
    linarith
  have hquot : phi r * (μ * T / ((N : ℝ) + phi 0 * μ * T)) ≤
      (phi r * μ * T) / ((N : ℝ) + phi r * μ * T) := by
    rw [show phi r * (μ * T / ((N : ℝ) + phi 0 * μ * T)) =
      (phi r * μ * T) / ((N : ℝ) + phi 0 * μ * T) by ring]
    exact div_le_div_of_nonneg_left (by positivity) hden1 hden_le
  have hpow : phi r ^ dStar * (μ * T / ((N : ℝ) + phi 0 * μ * T)) ^ dStar ≤
      ((phi r * μ * T) / ((N : ℝ) + phi r * μ * T)) ^ dStar := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hquot dStar
  have hprod : flockingDecayConst N dStar T μ (phi 0) * phi r ^ dStar ≤
      (1 / 2) * ((phi r * μ * T) / ((N : ℝ) + phi r * μ * T)) ^ dStar *
        Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * (dStar : ℝ) * T * phi 0) := by
    rw [flockingDecayConst_def]
    calc (1 / 2) * (μ * T / ((N : ℝ) + phi 0 * μ * T)) ^ dStar *
          Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * (dStar : ℝ) * T * phi 0) * phi r ^ dStar
      _ = (1 / 2) * (phi r ^ dStar * (μ * T / ((N : ℝ) + phi 0 * μ * T)) ^ dStar) *
          Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * (dStar : ℝ) * T * phi 0) := by ring
      _ ≤ (1 / 2) * ((phi r * μ * T) / ((N : ℝ) + phi r * μ * T)) ^ dStar *
          Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * (dStar : ℝ) * T * phi 0) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
            (Real.exp_nonneg _)
  change flockingStepRate N dStar T μ phi D₀ V₀ τ n ≤
    Real.exp (-(flockingDecayConst N dStar T μ (phi 0) * phi r ^ dStar))
  rw [flockingStepRate_def]
  have hexp := Real.add_one_le_exp (-(flockingDecayConst N dStar T μ (phi 0) * phi r ^ dStar))
  linarith

private lemma secondOrderSol_vel_effective_linear {N d : ℕ} {phi : ℝ → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} {x v : ℝ → Fin N → Euc d}
    (hM : IsBoundedWeights M) (hphi : IsCuckerSmaleKernel phi)
    (hsol : IsSecondOrderSol phi M x v) :
    let Mtilde : Fin N → Fin N → ℝ → ℝ := fun i j s ↦ M i j s * phi ‖x s i - x s j‖
    (∀ i j, AEStronglyMeasurable (Mtilde i j) (volume.restrict (Ici 0))) ∧
      IsLinearSol Mtilde v := by
  intro Mtilde
  obtain ⟨hcont, _⟩ := (isSecondOrderSol_iff_integral hM hphi.continuousOn x v).mp hsol
  refine ⟨fun i j ↦ ?_, ?_⟩
  · have hcp : ContinuousOn (fun s ↦ phi ‖x s i - x s j‖) (Ici 0) :=
      hphi.continuousOn.comp (((hcont i).1.sub (hcont j).1).norm) fun _ _ ↦ norm_nonneg _
    exact (hM.aestronglyMeasurable i j).mul (hcp.aestronglyMeasurable measurableSet_Ici)
  · obtain ⟨hac, hderiv⟩ := (isSecondOrderSol_def phi M x v).mp hsol
    rw [isLinearSol_def]
    refine ⟨fun a b ha hab i ↦ (hac a b ha hab i).2, ?_⟩
    filter_upwards [hderiv] with t ht i
    refine (ht i).2.congr_deriv ?_
    rw [secondOrderVelRHS_def, linearRHS_def]

/-- Repaired step-by-step velocity diameter contraction over periods of length $\tau = d^* T$:
for all $n \in \mathbb{N}$, $D_V((n + 1)\tau) \le C(n\tau)\,D_V(n\tau)$. -/
theorem theorem3_velDiam_step_repaired {N d : ℕ} {phi : ℝ → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} {x v : ℝ → Fin N → Euc d}
    {T μ : ℝ} {GStar : Digraph (Fin N)} {I : Fin N}
    (hT : 0 < T) (hμ : 0 < μ) (hM : IsBoundedWeights M) (hphi : IsCuckerSmaleKernel phi)
    (hsol : IsSecondOrderSol phi M x v) (hReach : IsGloballyReachable GStar I)
    (hG : ∀ k : ℕ, GStar ≤ connGraph M T μ ((k : ℝ) * T)) (n : ℕ) :
    let dStar := graphLength GStar I
    let τ := (dStar : ℝ) * T
    velDiam (v (((n + 1 : ℕ) : ℝ) * τ)) ≤
      flockingStepRate N dStar T μ phi (posDiam (x 0)) (velDiam (v 0)) τ n *
        velDiam (v ((n : ℝ) * τ)) := by
  have hN : 1 ≤ N := I.pos
  let dStar := graphLength GStar I
  let τ := (dStar : ℝ) * T
  let t₀ : ℝ := (n : ℝ) * τ
  have ht₀ : 0 ≤ t₀ := by dsimp only [t₀, τ]; positivity
  let Rn : ℝ := posDiam (x 0) + ((n + 1 : ℕ) : ℝ) * τ * velDiam (v 0)
  have hD0 : 0 ≤ posDiam (x 0) := by rw [posDiam_def]; exact stateDiam_nonneg (x 0)
  have hV0 : 0 ≤ velDiam (v 0) := by rw [velDiam_def]; exact stateDiam_nonneg (v 0)
  have hRn : 0 ≤ Rn := by dsimp only [Rn, τ]; positivity
  have hphi_iff := (isCuckerSmaleKernel_iff phi).mp hphi
  have hmUnder : 0 < phi Rn := hphi_iff.2.1 Rn hRn
  have hmle : phi Rn ≤ phi 0 := hphi.phi_le_zero_val hRn
  obtain ⟨hMt_meas, hMt_sol⟩ := secondOrderSol_vel_effective_linear hM hphi hsol
  have hG_step : ∀ m : ℕ, m < dStar → GStar ≤ connGraph M T μ (t₀ + (m : ℝ) * T) := fun m _ ↦ by
    rw [show t₀ + (m : ℝ) * T = ((n * dStar + m : ℕ) : ℝ) * T by
      dsimp only [t₀, τ]; push_cast; ring]
    exact hG (n * dStar + m)
  have hbnd : ∀ i j, ∀ s ∈ Icc t₀ (t₀ + τ),
      phi Rn * M i j s ≤ M i j s * phi ‖x s i - x s j‖ ∧
        M i j s * phi ‖x s i - x s j‖ ≤ phi 0 := by
    intro i j s hs
    have hs_nn : 0 ≤ s := ht₀.trans hs.1
    have hs_ub : s ≤ ((n + 1 : ℕ) : ℝ) * τ := by
      calc s ≤ t₀ + τ := hs.2
        _ = ((n + 1 : ℕ) : ℝ) * τ := by dsimp only [t₀]; push_cast; ring
    have hdist_le : ‖x s i - x s j‖ ≤ Rn := by
      calc ‖x s i - x s j‖
        _ ≤ posDiam (x s) := by rw [posDiam_def]; exact norm_sub_le_stateDiam (x s) i j
        _ ≤ posDiam (x 0) + s * velDiam (v 0) := hsol.posDiam_le hM hphi hs_nn
        _ ≤ posDiam (x 0) + ((n + 1 : ℕ) : ℝ) * τ * velDiam (v 0) :=
            add_le_add_right (mul_le_mul_of_nonneg_right hs_ub hV0) _
    have hphi_lo : phi Rn ≤ phi ‖x s i - x s j‖ :=
      hphi_iff.2.2 (norm_nonneg _) hRn hdist_le
    have hphi_hi : phi ‖x s i - x s j‖ ≤ phi 0 := hphi.phi_le_zero_val (norm_nonneg _)
    have hphi_nn : 0 ≤ phi ‖x s i - x s j‖ := (hphi_iff.2.1 _ (norm_nonneg _)).le
    exact ⟨(mul_le_mul_of_nonneg_right hphi_lo (hM.nonneg i j hs_nn)).trans_eq (mul_comm _ _),
      (mul_le_mul_of_nonneg_right (hM.le_one i j hs_nn) hphi_nn).trans
        (by rw [one_mul]; exact hphi_hi)⟩
  have hstep := firstOrder_period_contraction_of_bounds hN hT hμ hmUnder hmle ht₀ hM
    hMt_meas hMt_sol hReach hG_step hbnd
  rw [show t₀ + (graphLength GStar I : ℝ) * T = ((n + 1 : ℕ) : ℝ) * τ by
    dsimp only [t₀, τ]; push_cast; ring] at hstep
  change velDiam (v (((n + 1 : ℕ) : ℝ) * τ)) ≤
    flockingStepRate N dStar T μ phi (posDiam (x 0)) (velDiam (v 0)) τ n *
      velDiam (v ((n : ℝ) * τ))
  rw [velDiam_def, velDiam_def, flockingStepRate_eq_nonlinearRateSharp]
  exact hstep

/-- Cumulative velocity diameter contraction across $n$ periods of length $\tau = d^* T$:
$D_V(n\tau) \le \left(\prod_{k=0}^{n-1} C(k\tau)\right) D_V(0)$. -/
theorem theorem3_velDiam_prod_repaired {N d : ℕ} {phi : ℝ → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} {x v : ℝ → Fin N → Euc d}
    {T μ : ℝ} {GStar : Digraph (Fin N)} {I : Fin N}
    (hT : 0 < T) (hμ : 0 < μ) (hM : IsBoundedWeights M) (hphi : IsCuckerSmaleKernel phi)
    (hsol : IsSecondOrderSol phi M x v) (hReach : IsGloballyReachable GStar I)
    (hG : ∀ k : ℕ, GStar ≤ connGraph M T μ ((k : ℝ) * T)) (n : ℕ) :
    let dStar := graphLength GStar I
    let τ := (dStar : ℝ) * T
    velDiam (v ((n : ℝ) * τ)) ≤
      (∏ k ∈ Finset.range n,
        flockingStepRate N dStar T μ phi (posDiam (x 0)) (velDiam (v 0)) τ k) *
      velDiam (v 0) := by
  let dStar := graphLength GStar I
  let τ := (dStar : ℝ) * T
  have hD0 : 0 ≤ posDiam (x 0) := by rw [posDiam_def]; exact stateDiam_nonneg (x 0)
  have hV0 : 0 ≤ velDiam (v 0) := by rw [velDiam_def]; exact stateDiam_nonneg (v 0)
  have hτ : 0 ≤ τ := by dsimp only [τ]; positivity
  change velDiam (v ((n : ℝ) * τ)) ≤
    (∏ k ∈ Finset.range n,
      flockingStepRate N dStar T μ phi (posDiam (x 0)) (velDiam (v 0)) τ k) * velDiam (v 0)
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := theorem3_velDiam_step_repaired hT hμ hM hphi hsol hReach hG n
    have hpos := (flockingStepRate_pos I.pos dStar hT hμ hphi hD0 hV0 hτ n).le
    calc velDiam (v (((n + 1 : ℕ) : ℝ) * τ))
      _ ≤ flockingStepRate N dStar T μ phi (posDiam (x 0)) (velDiam (v 0)) τ n *
            velDiam (v ((n : ℝ) * τ)) := hstep
      _ ≤ flockingStepRate N dStar T μ phi (posDiam (x 0)) (velDiam (v 0)) τ n *
            ((∏ k ∈ Finset.range n,
              flockingStepRate N dStar T μ phi (posDiam (x 0)) (velDiam (v 0)) τ k) *
            velDiam (v 0)) := mul_le_mul_of_nonneg_left ih hpos
      _ = (∏ k ∈ Finset.range (n + 1),
            flockingStepRate N dStar T μ phi (posDiam (x 0)) (velDiam (v 0)) τ k) *
          velDiam (v 0) := by rw [Finset.prod_range_succ]; ring

/-- Standing-assumption counterexample to the printed rescaled period $\tau = d^* T / \phi(0)$:
for $N = 2$, $d = 1$, constant kernel $\phi \equiv 2$, $T = 1$, $\mu = 1 / 2$, and $1$-periodic
connection active on $(k + 1/2, k + 1)$, every standing hypothesis holds with $d^* = 1$ and
$\tau_{\mathrm{paper}} = d^* T / \phi(0) = 1 / 2$, yet at $n = 0$ the velocities remain constant on
$[0, 1 / 2]$ so $D_V((0 + 1)\tau_{\mathrm{paper}}) = 1 > C(0)\,D_V(0)$. -/
theorem theorem3_paper_tau_counterexample :
    ∃ (phi : ℝ → ℝ) (M : Fin 2 → Fin 2 → ℝ → ℝ)
      (GStar : Digraph (Fin 2)) (I : Fin 2)
      (x v : ℝ → Fin 2 → Euc 1),
      let T : ℝ := 1
      let μ : ℝ := 1 / 2
      let dStar : ℕ := graphLength GStar I
      let τ_paper : ℝ := (dStar : ℝ) * T / phi 0
      IsBoundedWeights M ∧ IsCuckerSmaleKernel phi ∧ IsSecondOrderSol phi M x v ∧
        IsGloballyReachable GStar I ∧ (∀ k : ℕ, GStar ≤ connGraph M T μ ((k : ℝ) * T)) ∧
        dStar = 1 ∧ τ_paper = 1 / 2 ∧ velDiam (v 0) = 1 ∧
        velDiam (v (((0 + 1 : ℕ) : ℝ) * τ_paper)) = 1 ∧
        flockingStepRate 2 dStar T μ phi (posDiam (x 0)) (velDiam (v 0)) τ_paper 0 *
          velDiam (v ((0 : ℝ) * τ_paper)) <
          velDiam (v (((0 + 1 : ℕ) : ℝ) * τ_paper)) := by
  let phi : ℝ → ℝ := fun _ ↦ 2
  let M : Fin 2 → Fin 2 → ℝ → ℝ := fun i j s ↦
    if (i = 0 ∧ j = 1) ∧ (1 / 2 : ℝ) < Int.fract s then 1 else 0
  let GStar : Digraph (Fin 2) := { Adj := fun i j ↦ i = 0 ∧ j = 1 }
  let I : Fin 2 := 1
  let x₀ : Fin 2 → Euc 1 := 0
  let v₀ : Fin 2 → Euc 1 := fun i ↦ if i = 0 then 0 else EuclideanSpace.single 0 1
  have hM : IsBoundedWeights M := by
    rw [isBoundedWeights_iff]; intro i j; refine ⟨?_, fun _ _ ↦ ?_⟩
    · have hm : Measurable (M i j) := Measurable.ite
        ((MeasurableSet.const (i = 0 ∧ j = 1)).inter (measurable_fract measurableSet_Ioi))
        measurable_const measurable_const
      exact hm.aestronglyMeasurable
    · dsimp only [M]; split_ifs <;> simp
  have hphi : IsCuckerSmaleKernel phi := by
    rw [isCuckerSmaleKernel_iff]
    exact ⟨⟨0, (LipschitzWith.const 2).lipschitzOnWith⟩,
      fun _ _ ↦ by dsimp only [phi]; norm_num, fun _ _ _ _ _ ↦ le_rfl⟩
  obtain ⟨x, v, hsol, hx0, hv0, _⟩ := existsUnique_secondOrderSol hM hphi x₀ v₀
  have hReach : IsGloballyReachable GStar I := by
    rw [isGloballyReachable_iff]; intro i; fin_cases i
    · exact ReflTransGen.single ⟨rfl, rfl⟩
    · exact ReflTransGen.refl
  have hdStar : graphLength GStar I = 1 := by
    have hpos := graphLength_pos_of_two_le (by decide : 2 ≤ 2) hReach
    have hle := graphLength_le_sub_one hReach
    omega
  have hG : ∀ k : ℕ, GStar ≤ connGraph M 1 (1 / 2) ((k : ℝ) * 1) := by
    intro k i j hij; rcases hij with ⟨rfl, rfl⟩
    rw [connGraph_adj, mul_one, one_div_one, one_mul]
    have hshift : (∫ s in (k : ℝ)..((k : ℝ) + 1), M 0 1 s) = ∫ u in (0 : ℝ)..1, M 0 1 u := by
      have h1 := intervalIntegral.integral_comp_add_left (M 0 1) (k : ℝ) (a := 0) (b := 1)
      rw [add_zero] at h1; rw [← h1]
      exact intervalIntegral.integral_congr fun u _ ↦ by dsimp only [M]; rw [Int.fract_natCast_add]
    rw [hshift, intervalIntegral.integral_of_le zero_le_one]
    have hint_Ioc : IntegrableOn (M 0 1) (Ioc 0 1) :=
      (integrableOn_of_isBoundedWeights hM 0 1 le_rfl (b := 1)).mono_set Ioc_subset_Icc_self
    have hsub_set : Ioo (1 / 2 : ℝ) 1 ⊆ Ioc 0 1 := fun u hu ↦ ⟨by linarith [hu.1], hu.2.le⟩
    have hmono := setIntegral_mono_set hint_Ioc
      (ae_of_all _ fun u ↦ by dsimp only [M]; split_ifs <;> norm_num) hsub_set.eventuallySubset
    have h_on_Ioo : ∫ u in Ioo (1 / 2 : ℝ) 1, M 0 1 u = 1 / 2 := by
      have heq : EqOn (M 0 1) (fun _ ↦ (1 : ℝ)) (Ioo (1 / 2 : ℝ) 1) := fun u hu ↦ by
        have hfr : Int.fract u = u := Int.fract_eq_self.mpr ⟨by linarith [hu.1], hu.2⟩
        dsimp only [M]; rw [hfr]; exact ite_eq_left_iff.mpr fun h ↦ (h ⟨⟨rfl, rfl⟩, hu.1⟩).elim
      rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    linarith
  have hsingle_norm : ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : Euc 1)‖ = 1 := by simp
  have hdiam0 : velDiam v₀ = 1 := by
    rw [velDiam_def]
    refine le_antisymm ((stateDiam_le_iff (by decide) v₀ 1).mpr fun i j ↦ ?_) ?_
    · fin_cases i <;> fin_cases j <;> simp [v₀, norm_neg, hsingle_norm]
    · simpa [v₀, hsingle_norm] using norm_sub_le_stateDiam v₀ 1 0
  have hv_half : v (1 / 2) = v₀ := by
    obtain ⟨_, hv_int⟩ :=
      (isSecondOrderSol_iff_integral hM hphi.continuousOn x v).mp hsol
    funext i; rw [(hv_int (1 / 2) (by norm_num) i).2, hv0]
    have heq : ∀ s ∈ uIcc (0 : ℝ) (1 / 2), secondOrderVelRHS phi M s (x s) (v s) i = 0 :=
      fun s hs ↦ by
        rw [uIcc_of_le (by norm_num)] at hs
        have hfr : Int.fract s = s := Int.fract_eq_self.mpr ⟨hs.1, by linarith [hs.2]⟩
        rw [secondOrderVelRHS_def]
        have hM0 : ∀ j : Fin 2, M i j s = 0 := fun j ↦ by
          dsimp only [M]; rw [hfr]
          exact ite_eq_right_iff.mpr fun ⟨_, hgt⟩ ↦ (not_lt_of_ge hs.2 hgt).elim
        simp [hM0]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero, add_zero]
  have htau : (graphLength GStar I : ℝ) * 1 / phi 0 = 1 / 2 := by
    rw [hdStar]; dsimp only [phi]; norm_num
  have htau1 : (((0 + 1 : ℕ) : ℝ) * ((graphLength GStar I : ℝ) * 1 / phi 0)) = 1 / 2 := by
    rw [htau]; norm_num
  refine ⟨phi, M, GStar, I, x, v, hM, hphi, hsol, hReach, hG, hdStar, htau,
    by rw [hv0, hdiam0], by rw [htau1, hv_half, hdiam0], ?_⟩
  rw [zero_mul, htau1, hv_half, hv0, hdiam0, mul_one]
  have hD0 : 0 ≤ posDiam (x 0) := by rw [posDiam_def]; exact stateDiam_nonneg (x 0)
  exact flockingStepRate_lt_one (by decide) (graphLength GStar I) zero_lt_one (by norm_num)
    hphi hD0 (by norm_num) (by rw [htau]; norm_num) 0

end StepContractionAndCounterexample

/-! ### Unconditional alignment under non-integrable interaction tail -/

section Alignment

private lemma fl_sum_antitone_tendsto_atTop {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) (hg_nn : ∀ r ≥ 0, 0 ≤ g r)
    (hg_anti : AntitoneOn g (Ici 0))
    {R : ℝ} (hR : 0 ≤ R) (hnonint : ¬ IntegrableOn g (Ici R))
    {a h : ℝ} (ha : 0 ≤ a) (hh : 0 < h) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, g (a + ((k + 1 : ℕ) : ℝ) * h))
      atTop atTop := by
  let s : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, g (a + ((k + 1 : ℕ) : ℝ) * h)
  have hs_mono : Monotone s := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    dsimp only [s]; rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (hg_nn _ (by positivity))
  refine tendsto_atTop.mpr fun B ↦ ?_
  by_contra hnot
  rw [Filter.eventually_atTop] at hnot; push Not at hnot
  have hbdd : ∀ n : ℕ, s n ≤ B := fun n ↦ by
    obtain ⟨m, hnm, hlt⟩ := hnot n
    exact (hs_mono hnm).trans hlt.le
  let a₁ : ℝ := a + h
  have ha₁ : 0 ≤ a₁ := by dsimp only [a₁]; positivity
  let b : ℕ → ℝ := fun n ↦ a₁ + (n : ℝ) * h
  have hb_tend : Tendsto b atTop atTop := by
    dsimp only [b]
    exact tendsto_atTop_add_const_left _ a₁
      ((Tendsto.const_mul_atTop hh tendsto_natCast_atTop_atTop).congr fun n ↦ mul_comm h (n : ℝ))
  have hg_int_Ioc : ∀ n : ℕ, IntegrableOn g (Ioc a₁ (b n)) := fun n ↦ by
    have hsub1 : Ioc a₁ (b n) ⊆ Icc a₁ (b n) := Ioc_subset_Icc_self
    have hsub2 : Icc a₁ (b n) ⊆ Ici 0 := fun _ hx ↦ ha₁.trans hx.1
    exact ((hg_cont.mono hsub2).integrableOn_Icc).mono_set hsub1
  have hint_le : ∀ n : ℕ, (∫ x in a₁..(b n), ‖g x‖) ≤ h * s n := by
    intro n
    induction n with
    | zero =>
      dsimp only [b, s]
      simp
    | succ n ih =>
      have hbn : 0 ≤ b n := by dsimp only [b]; positivity
      have hbn_le : b n ≤ b (n + 1) := by dsimp only [b]; push_cast; linarith
      have hsub_a1 : Icc a₁ (b n) ⊆ Ici 0 := fun _ hx ↦ ha₁.trans hx.1
      have hsub_bn : Icc (b n) (b (n + 1)) ⊆ Ici 0 := fun _ hx ↦ hbn.trans hx.1
      have hi1 : IntervalIntegrable (fun x ↦ ‖g x‖) volume a₁ (b n) :=
        (hg_cont.norm.mono hsub_a1).intervalIntegrable_of_Icc
          (by dsimp only [b]; linarith [mul_nonneg (Nat.cast_nonneg n) hh.le])
      have hi2 : IntervalIntegrable (fun x ↦ ‖g x‖) volume (b n) (b (n + 1)) :=
        (hg_cont.norm.mono hsub_bn).intervalIntegrable_of_Icc hbn_le
      have hstep : (∫ x in (b n)..(b (n + 1)), ‖g x‖) ≤
          h * g (a + ((n + 1 : ℕ) : ℝ) * h) := by
        have hstep_norm := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := b n) (b := b (n + 1)) (f := fun x ↦ ‖g x‖)
          (C := g (a + ((n + 1 : ℕ) : ℝ) * h)) fun x hx ↦ by
            rw [uIoc_of_le hbn_le] at hx
            have hx0 : 0 ≤ x := hbn.trans hx.1.le
            rw [norm_norm, Real.norm_of_nonneg (hg_nn x hx0)]
            have hbn_eq : b n = a + ((n + 1 : ℕ) : ℝ) * h := by
              dsimp only [b, a₁]; push_cast; ring
            rw [← hbn_eq]
            exact hg_anti hbn hx0 hx.1.le
        have hlen : |b (n + 1) - b n| = h := by
          rw [show b (n + 1) - b n = h by dsimp only [b]; push_cast; ring, abs_of_pos hh]
        have hself : ∫ x in (b n)..(b (n + 1)), ‖g x‖ ≤
            ‖∫ x in (b n)..(b (n + 1)), ‖g x‖‖ := le_abs_self _
        rw [hlen, mul_comm] at hstep_norm
        exact hself.trans hstep_norm
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      dsimp only [s] at ih ⊢
      rw [Finset.sum_range_succ, mul_add]
      linarith
  have hint_Ioi : IntegrableOn g (Ioi a₁) :=
    integrableOn_Ioi_of_intervalIntegral_norm_bounded (h * B) a₁ hg_int_Ioc hb_tend
      (Eventually.of_forall fun n ↦
        (hint_le n).trans (mul_le_mul_of_nonneg_left (hbdd n) hh.le))
  have hint_Ici_a1 : IntegrableOn g (Ici a₁) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hint_Ioi
  have hsub_R : Icc R (max R a₁) ⊆ Ici 0 := fun _ hx ↦ hR.trans hx.1
  have hint_cpt : IntegrableOn g (Icc R (max R a₁)) :=
    (hg_cont.mono hsub_R).integrableOn_Icc
  have hint_R : IntegrableOn g (Ici R) := by
    refine (hint_cpt.union hint_Ici_a1).mono_set fun x hx ↦ ?_
    rcases le_or_gt x (max R a₁) with hle | hgt
    · exact Or.inl ⟨hx, hle⟩
    · exact Or.inr ((le_max_right R a₁).trans hgt.le)
  exact hnonint hint_R

/-- Unconditional velocity alignment for second-order Cucker–Smale systems when $\phi(r)^{d^*}$ is
not integrable on $[R, +\infty)$ for some $R \ge 0$. -/
theorem theorem3_alignment_of_nonneg {N d : ℕ} {phi : ℝ → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} {x v : ℝ → Fin N → Euc d}
    {T μ : ℝ} {GStar : Digraph (Fin N)} {I : Fin N}
    (hT : 0 < T) (hμ : 0 < μ) (hM : IsBoundedWeights M) (hphi : IsCuckerSmaleKernel phi)
    (hsol : IsSecondOrderSol phi M x v) (hReach : IsGloballyReachable GStar I)
    (hG : ∀ k : ℕ, GStar ≤ connGraph M T μ ((k : ℝ) * T))
    (hnonint : ∃ R ≥ 0, ¬ IntegrableOn (fun r ↦ phi r ^ graphLength GStar I) (Ici R)) :
    Tendsto (fun t ↦ velDiam (v t)) atTop (𝓝 0) ∧ Aligns v := by
  suffices hvd : Tendsto (fun t ↦ velDiam (v t)) atTop (𝓝 0) from
    ⟨hvd, (hsol.aligns_iff_tendsto_velDiam_zero hM hphi).mpr hvd⟩
  have hN1 : 1 ≤ N := I.pos
  by_cases hN2 : 2 ≤ N
  · have hV0_nn : 0 ≤ velDiam (v 0) := by rw [velDiam_def]; exact stateDiam_nonneg (v 0)
    rcases hV0_nn.eq_or_lt with hV0_zero | hV0_pos
    · refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hle := (hsol.velDiam_antitone hM hphi le_rfl ht).trans hV0_zero.symm.le
      have hnn : 0 ≤ velDiam (v t) := by rw [velDiam_def]; exact stateDiam_nonneg (v t)
      linarith
    · let dStar := graphLength GStar I
      have hdStar : 1 ≤ dStar := graphLength_pos_of_two_le hN2 hReach
      let τ : ℝ := (dStar : ℝ) * T
      have hτ : 0 < τ := mul_pos (Nat.cast_pos.mpr hdStar) hT
      let D₀ : ℝ := posDiam (x 0)
      let V₀ : ℝ := velDiam (v 0)
      have hD₀ : 0 ≤ D₀ := by dsimp only [D₀]; rw [posDiam_def]; exact stateDiam_nonneg (x 0)
      have hphi_iff := (isCuckerSmaleKernel_iff phi).mp hphi
      let K₀ : ℝ := flockingDecayConst N dStar T μ (phi 0)
      have hK₀ : 0 < K₀ := flockingDecayConst_pos hN1 dStar hT hμ (hphi_iff.2.1 0 le_rfl)
      let g : ℝ → ℝ := fun r ↦ phi r ^ dStar
      let s : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, g (D₀ + ((k + 1 : ℕ) : ℝ) * (τ * V₀))
      have hdisc_le : ∀ n : ℕ, velDiam (v ((n : ℝ) * τ)) ≤ Real.exp (-(K₀ * s n)) * V₀ := by
        intro n
        induction n with
        | zero => simp [s, V₀]
        | succ n ih =>
          have hstep := theorem3_velDiam_step_repaired hT hμ hM hphi hsol hReach hG n
          have hrate_nn :=
            (flockingStepRate_pos hN1 dStar hT hμ hphi hD₀ hV0_pos.le hτ.le n).le
          have hexp_le :=
            flockingStepRate_le_exp hN1 dStar hT hμ hphi hD₀ hV0_pos.le hτ.le n
          calc velDiam (v (((n + 1 : ℕ) : ℝ) * τ))
            _ ≤ flockingStepRate N dStar T μ phi D₀ V₀ τ n * velDiam (v ((n : ℝ) * τ)) := hstep
            _ ≤ flockingStepRate N dStar T μ phi D₀ V₀ τ n * (Real.exp (-(K₀ * s n)) * V₀) :=
                mul_le_mul_of_nonneg_left ih hrate_nn
            _ ≤ Real.exp (-(K₀ * phi (D₀ + ((n + 1 : ℕ) : ℝ) * τ * V₀) ^ dStar)) *
                  (Real.exp (-(K₀ * s n)) * V₀) :=
                mul_le_mul_of_nonneg_right hexp_le (by positivity)
            _ = Real.exp (-(K₀ * s (n + 1))) * V₀ := by
                dsimp only [s, g]
                rw [Finset.sum_range_succ, ← mul_assoc, ← Real.exp_add,
                  mul_assoc ((n + 1 : ℕ) : ℝ) τ V₀]
                congr 2; ring
      obtain ⟨R, hR, hR_nonint⟩ := hnonint
      have hs_top : Tendsto s atTop atTop :=
        fl_sum_antitone_tendsto_atTop (hphi.continuousOn.pow dStar)
          (fun r hr ↦ pow_nonneg (hphi_iff.2.1 r hr).le dStar)
          (fun r₁ hr₁ r₂ hr₂ hle ↦
            pow_le_pow_left₀ (hphi_iff.2.1 r₂ hr₂).le (hphi_iff.2.2 hr₁ hr₂ hle) dStar)
          hR hR_nonint hD₀ (mul_pos hτ hV0_pos)
      have hexp_zero : Tendsto (fun n : ℕ ↦ Real.exp (-(K₀ * s n)) * V₀) atTop (𝓝 0) := by
        have hks : Tendsto (fun n : ℕ ↦ -(K₀ * s n)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hK₀ hs_top)
        simpa using (Real.tendsto_exp_atBot.comp hks).mul_const V₀
      have hfl : Tendsto (fun u : ℝ ↦ ⌊u⌋₊) atTop atTop :=
        tendsto_atTop.mpr fun n ↦ (eventually_ge_atTop (n : ℝ)).mono fun _ hu ↦ Nat.le_floor hu
      refine squeeze_zero'
        ((eventually_ge_atTop (0 : ℝ)).mono fun t _ ↦ by
          rw [velDiam_def]; exact stateDiam_nonneg (v t))
        ?_ (hexp_zero.comp (hfl.comp (tendsto_id.atTop_div_const hτ)))
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hle_t : (⌊t / τ⌋₊ : ℝ) * τ ≤ t :=
        (le_div_iff₀ hτ).mp (Nat.floor_le (div_nonneg ht hτ.le))
      exact (hsol.velDiam_antitone hM hphi (by positivity) hle_t).trans (hdisc_le ⌊t / τ⌋₊)
  · rw [show (fun t ↦ velDiam (v t)) = fun _ ↦ 0 from funext fun t ↦ by
      rw [velDiam_def]; exact stateDiam_eq_zero_of_le_one (by omega) (v t)]
    exact tendsto_const_nhds

/-- Unconditional velocity alignment for second-order Cucker–Smale systems when $\phi(r)^{d^*}$ is
non-integrable on $[R, +\infty)$ for some $R > 0$. -/
theorem theorem3_alignment {N d : ℕ} {phi : ℝ → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} {x v : ℝ → Fin N → Euc d}
    {T μ : ℝ} {GStar : Digraph (Fin N)} {I : Fin N}
    (hT : 0 < T) (hμ : 0 < μ) (hM : IsBoundedWeights M) (hphi : IsCuckerSmaleKernel phi)
    (hsol : IsSecondOrderSol phi M x v) (hReach : IsGloballyReachable GStar I)
    (hG : ∀ k : ℕ, GStar ≤ connGraph M T μ ((k : ℝ) * T))
    (hnonint : ∃ R > 0, ¬ IntegrableOn (fun r ↦ phi r ^ graphLength GStar I) (Ici R)) :
    Tendsto (fun t ↦ velDiam (v t)) atTop (𝓝 0) ∧ Aligns v := by
  obtain ⟨R, hR, h⟩ := hnonint
  exact theorem3_alignment_of_nonneg hT hμ hM hphi hsol hReach hG ⟨R, hR.le, h⟩

end Alignment

/-! ### Unconditional flocking under asymptotic tail conditions -/

section Flocking

private lemma fl_not_integrableOn_of_nat_mul_ge {g : ℝ → ℝ}
    (hg_anti : AntitoneOn g (Ici 0))
    {α₀ L₁ : ℝ} (hα₀ : 0 < α₀) (hL₁ : 0 < L₁) {M₀ : ℕ}
    (hM₀ : ∀ m ≥ M₀, L₁ ≤ (m : ℝ) * g ((m : ℝ) * α₀)) :
    ¬ IntegrableOn g (Ici α₀) := by
  intro hint
  let a : ℝ := max α₀ ((M₀ : ℝ) * α₀)
  have ha_ge : α₀ ≤ a := le_max_left _ _
  have hint_Ioi : IntegrableOn g (Ioi a) :=
    hint.mono_set (fun r hr ↦ ha_ge.trans (mem_Ioi.mp hr).le)
  have hinv_int : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Ioi a) := by
    refine (hint_Ioi.const_mul (2 / (L₁ * α₀))).mono' measurable_inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [mem_Ioi] at hr
    have hr_pos : 0 < r := hα₀.trans_le (ha_ge.trans hr.le)
    have hq_gt_one : 1 < r / α₀ := (one_lt_div hα₀).mpr (ha_ge.trans_lt hr)
    have hq_gt_M0 : (M₀ : ℝ) < r / α₀ :=
      (lt_div_iff₀ hα₀).mpr ((le_max_right α₀ ((M₀ : ℝ) * α₀)).trans_lt hr)
    let m : ℕ := ⌊r / α₀⌋₊ + 1
    have hm_M0 : M₀ ≤ m := (Nat.le_floor hq_gt_M0.le).trans (Nat.le_succ _)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by dsimp only [m]; positivity
    have hr_le_m : r ≤ (m : ℝ) * α₀ :=
      ((div_lt_iff₀ hα₀).mp (by dsimp only [m]; exact_mod_cast Nat.lt_floor_add_one (r / α₀))).le
    have hg_ge : L₁ / (m : ℝ) ≤ g r := by
      have h1 : L₁ / (m : ℝ) ≤ g ((m : ℝ) * α₀) :=
        (div_le_iff₀ hm_pos).mpr ((mul_comm (g _) (m : ℝ)).trans_ge (hM₀ m hm_M0))
      exact h1.trans (hg_anti (mem_Ici.mpr hr_pos.le) (mem_Ici.mpr (by positivity)) hr_le_m)
    have hm_le : (m : ℝ) ≤ (2 / α₀) * r := by
      have hfl_le : (⌊r / α₀⌋₊ : ℝ) ≤ r / α₀ := Nat.floor_le (by positivity)
      calc (m : ℝ) = (⌊r / α₀⌋₊ : ℝ) + 1 := by dsimp only [m]; push_cast; rfl
        _ ≤ r / α₀ + r / α₀ := by linarith
        _ = (2 / α₀) * r := by ring
    have hinv_le : r⁻¹ ≤ (2 / (L₁ * α₀)) * g r := by
      calc r⁻¹ = ((L₁ * α₀) / 2) * (2 / (L₁ * α₀) * r⁻¹) := by field_simp [hL₁.ne', hα₀.ne']
        _ = (2 / (L₁ * α₀)) * (L₁ / ((2 / α₀) * r)) := by
            field_simp [hL₁.ne', hα₀.ne', hr_pos.ne']
        _ ≤ (2 / (L₁ * α₀)) * (L₁ / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hL₁.le hm_pos hm_le)
              (by positivity)
        _ ≤ (2 / (L₁ * α₀)) * g r := mul_le_mul_of_nonneg_left hg_ge (by positivity)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    exact hinv_le
  exact not_integrableOn_Ioi_inv hinv_int

private lemma fl_exp_neg_two_div_le_sq (n : ℕ) :
    Real.exp (-(2 / ((n + 1 : ℕ) : ℝ))) ≤ (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) ^ 2 := by
  let a : ℝ := ((n + 1 : ℕ) : ℝ)
  have ha : 0 < a := by dsimp only [a]; positivity
  have h1 : 1 + 1 / a = ((n + 2 : ℕ) : ℝ) / a := by
    dsimp only [a]; field_simp [ha.ne']; push_cast; ring
  have hexp : ((n + 2 : ℕ) : ℝ) / a ≤ Real.exp (1 / a) := by
    have h := Real.add_one_le_exp (1 / a)
    linarith [h1]
  have hinv : Real.exp (-(1 / a)) ≤ a / ((n + 2 : ℕ) : ℝ) := by
    rw [Real.exp_neg, ← one_div]
    refine (div_le_div_iff₀ (Real.exp_pos _) (by positivity)).mpr ?_
    rw [one_mul, mul_comm a]
    simpa [div_mul_eq_mul_div, mul_div_cancel₀ _ ha.ne'] using
      mul_le_mul_of_nonneg_right hexp ha.le
  calc Real.exp (-(2 / a))
    _ = Real.exp (-(1 / a)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    _ ≤ (a / ((n + 2 : ℕ) : ℝ)) ^ 2 := pow_le_pow_left₀ (Real.exp_nonneg _) hinv 2

private lemma fl_sum_inv_sq_le_two (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 / ((j + 1 : ℕ) : ℝ) ^ 2) ≤ 2 := by
  rcases n with _ | m
  · simp
  · have htail : ∀ k : ℕ,
        ∑ i ∈ Finset.range k, (1 / ((i + 2 : ℕ) : ℝ) ^ 2) ≤ 1 - 1 / ((k + 1 : ℕ) : ℝ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        have hterm : 1 / ((k + 2 : ℕ) : ℝ) ^ 2 ≤
            1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) := by
          have hdiff : 1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) =
              1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
            field_simp [hk1.ne', hk2.ne']; push_cast; ring
          rw [hdiff]
          refine one_div_le_one_div_of_le (mul_pos hk1 hk2) ?_
          have hle : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
          nlinarith
        linarith
    rw [Finset.sum_range_succ']
    have h0 : 1 / ((0 + 1 : ℕ) : ℝ) ^ 2 = 1 := by norm_num
    have hnn : 0 ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
    have ht := htail m
    simp only [show ∀ i : ℕ, (i + 1 + 1 : ℕ) = i + 2 from fun _ ↦ rfl]
    linarith

private lemma fl_shifted_velDiam_tail_bound {N d : ℕ} (hN1 : 1 ≤ N)
    {GStar : Digraph (Fin N)} {I : Fin N} (hdStar : 1 ≤ graphLength GStar I)
    {phi : ℝ → ℝ} {M' : Fin N → Fin N → ℝ → ℝ} {x' v' : ℝ → Fin N → Euc d}
    {T μ α₀ L₁ K₀ : ℝ} (K M₀ : ℕ)
    (hT : 0 < T) (hμ : 0 < μ) (hM' : IsBoundedWeights M') (hphi : IsCuckerSmaleKernel phi)
    (hsol' : IsSecondOrderSol phi M' x' v') (hReach : IsGloballyReachable GStar I)
    (hG' : ∀ k : ℕ, GStar ≤ connGraph M' T μ ((k : ℝ) * T))
    (hα₀ : 0 < α₀) (hL₁ : 0 < L₁)
    (hM₀ : ∀ n ≥ M₀, L₁ ≤ (n : ℝ) * phi ((n : ℝ) * α₀) ^ graphLength GStar I)
    (hK1 : 1 ≤ K) (hKL : 2 ≤ K₀ * (K : ℝ) * L₁)
    (hK₀_eq : K₀ = flockingDecayConst N (graphLength GStar I) T μ (phi 0))
    (hV'_le : velDiam (v' 0) ≤ α₀ / (6 * (K : ℝ) * ((graphLength GStar I : ℝ) * T))) :
    let τ : ℝ := (graphLength GStar I : ℝ) * T
    ∃ C₀ ≥ 0, ∀ j : ℕ, velDiam (v' ((j : ℝ) * τ)) ≤ C₀ * (1 / ((j + 1 : ℕ) : ℝ) ^ 2) := by
  intro τ
  let dStar := graphLength GStar I
  have hτ : 0 < τ := mul_pos (Nat.cast_pos.mpr hdStar) hT
  have hphi_iff := (isCuckerSmaleKernel_iff phi).mp hphi
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hK₀ : 0 < K₀ := hK₀_eq ▸ flockingDecayConst_pos hN1 dStar hT hμ (hphi_iff.2.1 0 le_rfl)
  let D' : ℝ := posDiam (x' 0)
  let V' : ℝ := velDiam (v' 0)
  have hD' : 0 ≤ D' := by dsimp only [D']; rw [posDiam_def]; exact stateDiam_nonneg (x' 0)
  have hV' : 0 ≤ V' := by dsimp only [V']; rw [velDiam_def]; exact stateDiam_nonneg (v' 0)
  obtain ⟨N_D, hN_D⟩ := exists_nat_ge (6 * (K : ℝ) * D' / α₀)
  let N₂ : ℕ := max (max (2 * K) (2 * K * M₀)) N_D
  have hstep_sq : ∀ n ≥ N₂,
      velDiam (v' (((n + 1 : ℕ) : ℝ) * τ)) ≤
        (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) ^ 2 * velDiam (v' ((n : ℝ) * τ)) := by
    intro n hn
    have hn_2K : 2 * K ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
    have hn_M0 : 2 * K * M₀ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
    have hn_D : 6 * (K : ℝ) * D' / α₀ ≤ (n : ℝ) :=
      hN_D.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 2 ≤ n := by omega
      positivity
    let m : ℕ := n / (2 * K) + 1
    have hm_M0 : M₀ ≤ m := by
      have hdiv : M₀ ≤ n / (2 * K) :=
        (Nat.le_div_iff_mul_le (by omega : 0 < 2 * K)).mpr (by linarith)
      omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by dsimp only [m]; positivity
    have hm_ub : (m : ℝ) ≤ (n : ℝ) / (K : ℝ) := by
      have hmul_r : ((n / (2 * K) : ℕ) : ℝ) * (2 * (K : ℝ)) ≤ (n : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self n (2 * K)
      have hdiv_r : ((n / (2 * K) : ℕ) : ℝ) ≤ (n : ℝ) / (2 * (K : ℝ)) :=
        (le_div_iff₀ (by positivity)).mpr hmul_r
      have hone_r : 1 ≤ (n : ℝ) / (2 * (K : ℝ)) :=
        (one_le_div (by positivity)).mpr (by exact_mod_cast hn_2K)
      calc (m : ℝ) = ((n / (2 * K) : ℕ) : ℝ) + 1 := by dsimp only [m]; push_cast; rfl
        _ ≤ (n : ℝ) / (2 * (K : ℝ)) + (n : ℝ) / (2 * (K : ℝ)) := add_le_add hdiv_r hone_r
        _ = (n : ℝ) / (K : ℝ) := by ring
    have hm_lb : (n : ℝ) / (2 * (K : ℝ)) ≤ (m : ℝ) := by
      have hlt : n < m * (2 * K) := by
        dsimp only [m]
        have h1 := Nat.div_add_mod n (2 * K)
        have h2 : n % (2 * K) < 2 * K := Nat.mod_lt n (by omega)
        have heq : (n / (2 * K) + 1) * (2 * K) = 2 * K * (n / (2 * K)) + 2 * K := by ring
        linarith
      exact (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hlt.le)
    let rn : ℝ := D' + ((n + 1 : ℕ) : ℝ) * τ * V'
    have hrn_nn : 0 ≤ rn := by dsimp only [rn]; positivity
    have hrn_le : rn ≤ (m : ℝ) * α₀ := by
      have hD'_le : D' ≤ ((n : ℝ) / (6 * (K : ℝ))) * α₀ := by
        have h1 := (div_le_iff₀ hα₀).mp hn_D
        calc D' = (6 * (K : ℝ) * D') / (6 * (K : ℝ)) := by field_simp [hK_pos.ne']
          _ ≤ ((n : ℝ) * α₀) / (6 * (K : ℝ)) := div_le_div_of_nonneg_right h1 (by positivity)
          _ = ((n : ℝ) / (6 * (K : ℝ))) * α₀ := by ring
      have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ 2 * n)
      have hτV' : τ * V' ≤ α₀ / (6 * (K : ℝ)) := by
        calc τ * V' ≤ τ * (α₀ / (6 * (K : ℝ) * τ)) := mul_le_mul_of_nonneg_left hV'_le hτ.le
          _ = α₀ / (6 * (K : ℝ)) := by field_simp [hτ.ne', hK_pos.ne']
      have hterm2 : ((n + 1 : ℕ) : ℝ) * τ * V' ≤ (2 * (n : ℝ) / (6 * (K : ℝ))) * α₀ := by
        calc ((n + 1 : ℕ) : ℝ) * τ * V' = ((n + 1 : ℕ) : ℝ) * (τ * V') := by ring
          _ ≤ (2 * (n : ℝ)) * (α₀ / (6 * (K : ℝ))) :=
              mul_le_mul hn1_le hτV' (by positivity) (by positivity)
          _ = (2 * (n : ℝ) / (6 * (K : ℝ))) * α₀ := by ring
      calc rn = D' + ((n + 1 : ℕ) : ℝ) * τ * V' := rfl
        _ ≤ ((n : ℝ) / (6 * (K : ℝ))) * α₀ + (2 * (n : ℝ) / (6 * (K : ℝ))) * α₀ :=
            add_le_add hD'_le hterm2
        _ = ((n : ℝ) / (2 * (K : ℝ))) * α₀ := by ring
        _ ≤ (m : ℝ) * α₀ := mul_le_mul_of_nonneg_right hm_lb hα₀.le
    have hKphi_ge : 2 / ((n + 1 : ℕ) : ℝ) ≤ K₀ * phi rn ^ dStar := by
      have hphi_m : L₁ / (m : ℝ) ≤ phi rn ^ dStar := by
        have h1 : L₁ / (m : ℝ) ≤ phi ((m : ℝ) * α₀) ^ dStar :=
          (div_le_iff₀ hm_pos).mpr ((mul_comm _ (m : ℝ)).trans_ge (hM₀ m hm_M0))
        exact h1.trans (pow_le_pow_left₀ (hphi_iff.2.1 _ (by positivity)).le
          (hphi_iff.2.2 (mem_Ici.mpr hrn_nn) (mem_Ici.mpr (by positivity)) hrn_le) dStar)
      calc 2 / ((n + 1 : ℕ) : ℝ)
        _ ≤ 2 / (n : ℝ) :=
            div_le_div_of_nonneg_left zero_le_two hn_pos (by exact_mod_cast Nat.le_succ n)
        _ ≤ (K₀ * (K : ℝ) * L₁) / (n : ℝ) := div_le_div_of_nonneg_right hKL hn_pos.le
        _ = (K₀ * L₁) / ((n : ℝ) / (K : ℝ)) := by field_simp [hK_pos.ne']
        _ ≤ (K₀ * L₁) / (m : ℝ) := div_le_div_of_nonneg_left (by positivity) hm_pos hm_ub
        _ = K₀ * (L₁ / (m : ℝ)) := by ring
        _ ≤ K₀ * phi rn ^ dStar := mul_le_mul_of_nonneg_left hphi_m hK₀.le
    have hstep := theorem3_velDiam_step_repaired hT hμ hM' hphi hsol' hReach hG' n
    have hexp1 := hK₀_eq ▸ flockingStepRate_le_exp hN1 dStar hT hμ hphi hD' hV' hτ.le n
    have hexp2 : Real.exp (-(K₀ * phi rn ^ dStar)) ≤ (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) ^ 2 :=
      (Real.exp_le_exp.mpr (neg_le_neg hKphi_ge)).trans (fl_exp_neg_two_div_le_sq n)
    have hvd_nn : 0 ≤ velDiam (v' ((n : ℝ) * τ)) := by rw [velDiam_def]; exact stateDiam_nonneg _
    exact hstep.trans (mul_le_mul_of_nonneg_right (hexp1.trans hexp2) hvd_nn)
  let C₀ : ℝ := ((N₂ + 1 : ℕ) : ℝ) ^ 2 * V'
  refine ⟨C₀, by dsimp only [C₀]; positivity, fun j ↦ ?_⟩
  have htail_inv : ∀ k : ℕ,
      ((N₂ + k + 1 : ℕ) : ℝ) ^ 2 * velDiam (v' (((N₂ + k : ℕ) : ℝ) * τ)) ≤ C₀ := by
    intro k; induction k with
    | zero =>
      simp only [add_zero]
      exact mul_le_mul_of_nonneg_left
        (hsol'.velDiam_antitone hM' hphi le_rfl (mul_nonneg (Nat.cast_nonneg N₂) hτ.le))
        (by positivity)
    | succ k ih =>
      let n := N₂ + k
      have hn2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have hst := hstep_sq n (Nat.le_add_right N₂ k)
      have hmul : ((n + 2 : ℕ) : ℝ) ^ 2 * velDiam (v' (((n + 1 : ℕ) : ℝ) * τ)) ≤
          ((n + 1 : ℕ) : ℝ) ^ 2 * velDiam (v' ((n : ℝ) * τ)) := by
        calc ((n + 2 : ℕ) : ℝ) ^ 2 * velDiam (v' (((n + 1 : ℕ) : ℝ) * τ))
          _ ≤ ((n + 2 : ℕ) : ℝ) ^ 2 *
                ((((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) ^ 2 * velDiam (v' ((n : ℝ) * τ))) :=
              mul_le_mul_of_nonneg_left hst (by positivity)
          _ = ((n + 1 : ℕ) : ℝ) ^ 2 * velDiam (v' ((n : ℝ) * τ)) := by field_simp [hn2.ne']
      simpa only [n, Nat.add_assoc] using hmul.trans ih
  have hj1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) ^ 2 := by positivity
  suffices hmul : ((j + 1 : ℕ) : ℝ) ^ 2 * velDiam (v' ((j : ℝ) * τ)) ≤ C₀ by
    calc velDiam (v' ((j : ℝ) * τ))
      _ = (((j + 1 : ℕ) : ℝ) ^ 2 * velDiam (v' ((j : ℝ) * τ))) / ((j + 1 : ℕ) : ℝ) ^ 2 := by
          field_simp [hj1.ne']
      _ ≤ C₀ / ((j + 1 : ℕ) : ℝ) ^ 2 := div_le_div_of_nonneg_right hmul hj1.le
      _ = C₀ * (1 / ((j + 1 : ℕ) : ℝ) ^ 2) := by ring
  rcases le_or_gt j N₂ with hj_le | hj_gt
  · have hv_le := hsol'.velDiam_antitone hM' hphi le_rfl (mul_nonneg (Nat.cast_nonneg j) hτ.le)
    have hsq_le : ((j + 1 : ℕ) : ℝ) ^ 2 ≤ ((N₂ + 1 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hj_le 1) 2
    exact mul_le_mul hsq_le hv_le (by rw [velDiam_def]; exact stateDiam_nonneg _) (by positivity)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj_gt.le
    exact htail_inv k

/-- General sufficient condition for unconditional flocking: if $\mathcal{D}_V(0) > 0$ implies a
positive lower bound $c \le n\,\phi(n\alpha_0)^{d^*}$ for some $\alpha_0 > 0$ and $c > 0$,
flocking (`Flocks x v`) occurs. -/
theorem theorem3_flocking_of_eventually_ge {N d : ℕ} {phi : ℝ → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} {x v : ℝ → Fin N → Euc d}
    {T μ : ℝ} {GStar : Digraph (Fin N)} {I : Fin N}
    (hT : 0 < T) (hμ : 0 < μ) (hM : IsBoundedWeights M) (hphi : IsCuckerSmaleKernel phi)
    (hsol : IsSecondOrderSol phi M x v) (hReach : IsGloballyReachable GStar I)
    (hG : ∀ k : ℕ, GStar ≤ connGraph M T μ ((k : ℝ) * T))
    (hev : 0 < velDiam (v 0) → ∃ α₀ > 0, ∃ c > 0,
      ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ) * phi ((n : ℝ) * α₀) ^ graphLength GStar I) :
    Flocks x v := by
  have hN1 : 1 ≤ N := I.pos
  by_cases hN2 : 2 ≤ N
  · have hV0_nn : 0 ≤ velDiam (v 0) := by rw [velDiam_def]; exact stateDiam_nonneg (v 0)
    rcases hV0_nn.eq_or_lt with hV0_zero | hV0_pos
    · have hvd0 : Tendsto (fun t ↦ velDiam (v t)) atTop (𝓝 0) := by
        refine tendsto_nhds_of_eventually_eq ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have hle := (hsol.velDiam_antitone hM hphi le_rfl ht).trans hV0_zero.symm.le
        have hnn : 0 ≤ velDiam (v t) := by rw [velDiam_def]; exact stateDiam_nonneg (v t)
        linarith
      refine (flocks_iff_posDiam_bdd x v).mpr
        ⟨(hsol.aligns_iff_tendsto_velDiam_zero hM hphi).mpr hvd0, posDiam (x 0), fun t ht ↦ ?_⟩
      simpa [← hV0_zero] using hsol.posDiam_le hM hphi ht
    · obtain ⟨α₀, hα₀, L₁, hL₁, hev_n⟩ := hev hV0_pos
      obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hev_n
      let dStar := graphLength GStar I
      have hdStar : 1 ≤ dStar := graphLength_pos_of_two_le hN2 hReach
      have hphi_iff := (isCuckerSmaleKernel_iff phi).mp hphi
      have hnonint : ¬ IntegrableOn (fun r ↦ phi r ^ dStar) (Ici α₀) :=
        fl_not_integrableOn_of_nat_mul_ge
          (fun r₁ hr₁ r₂ hr₂ hle ↦
            pow_le_pow_left₀ (hphi_iff.2.1 r₂ hr₂).le (hphi_iff.2.2 hr₁ hr₂ hle) dStar)
          hα₀ hL₁ hM₀
      obtain ⟨hvd_zero, hAlign⟩ :=
        theorem3_alignment_of_nonneg hT hμ hM hphi hsol hReach hG ⟨α₀, hα₀.le, hnonint⟩
      let τ : ℝ := (dStar : ℝ) * T
      have hτ : 0 < τ := mul_pos (Nat.cast_pos.mpr hdStar) hT
      let K₀ : ℝ := flockingDecayConst N dStar T μ (phi 0)
      have hK₀ : 0 < K₀ := flockingDecayConst_pos hN1 dStar hT hμ (hphi_iff.2.1 0 le_rfl)
      obtain ⟨K', hK'⟩ := exists_nat_ge (2 / (K₀ * L₁))
      let K : ℕ := max K' 1
      have hK1 : 1 ≤ K := le_max_right K' 1
      have hKL : 2 ≤ K₀ * (K : ℝ) * L₁ := by
        have hK_ge : 2 / (K₀ * L₁) ≤ (K : ℝ) := hK'.trans (Nat.cast_le.mpr (le_max_left K' 1))
        calc 2 = (2 / (K₀ * L₁)) * (K₀ * L₁) := by field_simp [hK₀.ne', hL₁.ne']
          _ ≤ (K : ℝ) * (K₀ * L₁) := mul_le_mul_of_nonneg_right hK_ge (by positivity)
          _ = K₀ * (K : ℝ) * L₁ := by ring
      have hvd_seq : Tendsto (fun k : ℕ ↦ velDiam (v ((k : ℝ) * τ))) atTop (𝓝 0) :=
        hvd_zero.comp ((Tendsto.const_mul_atTop hτ tendsto_natCast_atTop_atTop).congr
          fun k ↦ mul_comm τ (k : ℝ))
      have hε : 0 < α₀ / (6 * (K : ℝ) * τ) := by positivity
      obtain ⟨k₀, hk₀⟩ := (hvd_seq.eventually (Iic_mem_nhds hε)).exists
      let t₀ : ℝ := (k₀ : ℝ) * τ
      have ht₀ : 0 ≤ t₀ := by dsimp only [t₀]; positivity
      let M' : Fin N → Fin N → ℝ → ℝ := fun i j s ↦ M i j (t₀ + s)
      let x' : ℝ → Fin N → Euc d := fun s ↦ x (t₀ + s)
      let v' : ℝ → Fin N → Euc d := fun s ↦ v (t₀ + s)
      have hM' : IsBoundedWeights M' := hM.shift ht₀
      have hsol' : IsSecondOrderSol phi M' x' v' := hsol.shift ht₀
      have hG' : ∀ k : ℕ, GStar ≤ connGraph M' T μ ((k : ℝ) * T) := fun k ↦ by
        rw [connGraph_shift, show t₀ + (k : ℝ) * T = ((k₀ * dStar + k : ℕ) : ℝ) * T by
          dsimp only [t₀, τ]; push_cast; ring]
        exact hG (k₀ * dStar + k)
      obtain ⟨C₀, hC₀_nn, hvd'_bound⟩ := fl_shifted_velDiam_tail_bound hN1 hdStar K M₀ hT hμ
        hM' hphi hsol' hReach hG' hα₀ hL₁ hM₀ hK1 hKL rfl (by dsimp only [v']; rwa [add_zero])
      let D' : ℝ := posDiam (x' 0)
      let V' : ℝ := velDiam (v' 0)
      have hpd'_bdd : ∀ s ≥ 0, posDiam (x' s) ≤ D' + 2 * τ * C₀ + τ * V' := fun s hs ↦ by
        let n : ℕ := ⌊s / τ⌋₊
        have hnt_le : (n : ℝ) * τ ≤ s := (le_div_iff₀ hτ).mp (Nat.floor_le (div_nonneg hs hτ.le))
        have hs_lt : s < (n : ℝ) * τ + τ := by
          have hlt := (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one (s / τ))
          linarith
        let r : ℝ := s - (n : ℝ) * τ
        have hsum_le : ∑ j ∈ Finset.range n, velDiam (v' ((j : ℝ) * τ)) ≤ 2 * C₀ := by
          calc ∑ j ∈ Finset.range n, velDiam (v' ((j : ℝ) * τ))
            _ ≤ ∑ j ∈ Finset.range n, C₀ * (1 / ((j + 1 : ℕ) : ℝ) ^ 2) :=
                Finset.sum_le_sum fun j _ ↦ hvd'_bound j
            _ = C₀ * ∑ j ∈ Finset.range n, (1 / ((j + 1 : ℕ) : ℝ) ^ 2) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ C₀ * 2 := mul_le_mul_of_nonneg_left (fl_sum_inv_sq_le_two n) hC₀_nn
            _ = 2 * C₀ := by ring
        have hstep1 := hsol'.posDiam_period_sum_le hM' hphi hτ.le n
        have hstep2 := hsol'.posDiam_add_le hM' hphi (t₀ := (n : ℝ) * τ) (t := r)
          (by positivity) (sub_nonneg.mpr hnt_le)
        rw [show (n : ℝ) * τ + r = s by dsimp only [r]; ring] at hstep2
        have hrV : r * velDiam (v' ((n : ℝ) * τ)) ≤ τ * V' :=
          mul_le_mul (by dsimp only [r]; linarith)
            (hsol'.velDiam_antitone hM' hphi le_rfl (by positivity))
            (by rw [velDiam_def]; exact stateDiam_nonneg _) hτ.le
        linarith [mul_le_mul_of_nonneg_left hsum_le hτ.le]
      refine (flocks_iff_posDiam_bdd x v).mpr
        ⟨hAlign, max (posDiam (x 0) + t₀ * velDiam (v 0)) (D' + 2 * τ * C₀ + τ * V'),
          fun t ht ↦ ?_⟩
      rcases le_or_gt t t₀ with htt₀ | htt₀
      · refine (hsol.posDiam_le hM hphi ht).trans ((add_le_add_right
          (mul_le_mul_of_nonneg_right htt₀ hV0_pos.le) _).trans (le_max_left _ _))
      · rw [show x t = x' (t - t₀) by dsimp only [x']; rw [add_sub_cancel]]
        exact (hpd'_bdd (t - t₀) (sub_nonneg.mpr htt₀.le)).trans (le_max_right _ _)
  · have hvd0 : Tendsto (fun t ↦ velDiam (v t)) atTop (𝓝 0) := by
      rw [show (fun t ↦ velDiam (v t)) = fun _ ↦ 0 from funext fun t ↦ by
        rw [velDiam_def]; exact stateDiam_eq_zero_of_le_one (by omega) (v t)]
      exact tendsto_const_nhds
    refine (flocks_iff_posDiam_bdd x v).mpr
      ⟨(hsol.aligns_iff_tendsto_velDiam_zero hM hphi).mpr hvd0, 0, fun t _ ↦ ?_⟩
    rw [posDiam_def, stateDiam_eq_zero_of_le_one (by omega) (x t)]

/-- Unconditional flocking under the verbatim sequential limit condition with
$\tau_{\mathrm{paper}} := d^* T / \phi(0)$: if
$\lim_{n \to +\infty} n\,\phi(n\tau_{\mathrm{paper}} D_V(0))^{d^*} = L >
\exp\left(2\frac{N-1}{N} d^* T \phi(0)\right)\left(\frac{N}{\mu T}\right)^{d^*}$,
then `Flocks x v` holds. -/
theorem theorem3_flocking_of_seq_limit {N d : ℕ} {phi : ℝ → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} {x v : ℝ → Fin N → Euc d}
    {T μ L : ℝ} {GStar : Digraph (Fin N)} {I : Fin N}
    (hT : 0 < T) (hμ : 0 < μ) (hM : IsBoundedWeights M) (hphi : IsCuckerSmaleKernel phi)
    (hsol : IsSecondOrderSol phi M x v) (hReach : IsGloballyReachable GStar I)
    (hG : ∀ k : ℕ, GStar ≤ connGraph M T μ ((k : ℝ) * T))
    (hL : Real.exp (2 * (((N : ℝ) - 1) / (N : ℝ)) * (graphLength GStar I : ℝ) * T * phi 0) *
      ((N : ℝ) / (μ * T)) ^ graphLength GStar I < L)
    (hlim : Tendsto (fun n : ℕ ↦
      (n : ℝ) * phi ((n : ℝ) * ((graphLength GStar I : ℝ) * T / phi 0) *
        velDiam (v 0)) ^ graphLength GStar I) atTop (𝓝 L)) :
    Flocks x v := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr I.pos
  have hL_pos : 0 < L := lt_of_le_of_lt (by positivity) hL
  by_cases hN2 : 2 ≤ N
  · refine theorem3_flocking_of_eventually_ge hT hμ hM hphi hsol hReach hG fun hV0 ↦ ?_
    have hdStar : 1 ≤ graphLength GStar I := graphLength_pos_of_two_le hN2 hReach
    have hphi0 : 0 < phi 0 := ((isCuckerSmaleKernel_iff phi).mp hphi).2.1 0 le_rfl
    let α₀ : ℝ := ((graphLength GStar I : ℝ) * T / phi 0) * velDiam (v 0)
    have hα₀ : 0 < α₀ := by
      dsimp only [α₀]
      have hd_pos : (0 : ℝ) < (graphLength GStar I : ℝ) := Nat.cast_pos.mpr hdStar
      positivity
    refine ⟨α₀, hα₀, L / 2, half_pos hL_pos, ?_⟩
    simpa only [α₀, mul_assoc] using hlim.eventually (Ici_mem_nhds (half_lt_self hL_pos))
  · exact theorem3_flocking_of_eventually_ge hT hμ hM hphi hsol hReach hG fun hV0 ↦ by
      rw [velDiam_def, stateDiam_eq_zero_of_le_one (by omega)] at hV0
      exact (lt_irrefl 0 hV0).elim

/-- Unconditional flocking under the sequential limit condition evaluated at the unrescaled period
$\tau := d^* T$. -/
theorem theorem3_flocking_of_seq_limit_repaired {N d : ℕ} {phi : ℝ → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} {x v : ℝ → Fin N → Euc d}
    {T μ L : ℝ} {GStar : Digraph (Fin N)} {I : Fin N}
    (hT : 0 < T) (hμ : 0 < μ) (hM : IsBoundedWeights M) (hphi : IsCuckerSmaleKernel phi)
    (hsol : IsSecondOrderSol phi M x v) (hReach : IsGloballyReachable GStar I)
    (hG : ∀ k : ℕ, GStar ≤ connGraph M T μ ((k : ℝ) * T))
    (hL : Real.exp (2 * (((N : ℝ) - 1) / (N : ℝ)) * (graphLength GStar I : ℝ) * T * phi 0) *
      ((N : ℝ) / (μ * T)) ^ graphLength GStar I < L)
    (hlim : Tendsto (fun n : ℕ ↦
      (n : ℝ) * phi ((n : ℝ) * ((graphLength GStar I : ℝ) * T) *
        velDiam (v 0)) ^ graphLength GStar I) atTop (𝓝 L)) :
    Flocks x v := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr I.pos
  have hL_pos : 0 < L := lt_of_le_of_lt (by positivity) hL
  by_cases hN2 : 2 ≤ N
  · refine theorem3_flocking_of_eventually_ge hT hμ hM hphi hsol hReach hG fun hV0 ↦ ?_
    have hdStar : 1 ≤ graphLength GStar I := graphLength_pos_of_two_le hN2 hReach
    let α₀ : ℝ := ((graphLength GStar I : ℝ) * T) * velDiam (v 0)
    have hα₀ : 0 < α₀ := by
      dsimp only [α₀]
      have hd_pos : (0 : ℝ) < (graphLength GStar I : ℝ) := Nat.cast_pos.mpr hdStar
      positivity
    refine ⟨α₀, hα₀, L / 2, half_pos hL_pos, ?_⟩
    simpa only [α₀, mul_assoc] using hlim.eventually (Ici_mem_nhds (half_lt_self hL_pos))
  · exact theorem3_flocking_of_eventually_ge hT hμ hM hphi hsol hReach hG fun hV0 ↦ by
      rw [velDiam_def, stateDiam_eq_zero_of_le_one (by omega)] at hV0
      exact (lt_irrefl 0 hV0).elim

/-- Unconditional flocking when $\lim_{r \to +\infty} r\,\phi(r)^{d^*} = +\infty$. -/
theorem theorem3_flocking_of_tendsto_atTop {N d : ℕ} {phi : ℝ → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} {x v : ℝ → Fin N → Euc d}
    {T μ : ℝ} {GStar : Digraph (Fin N)} {I : Fin N}
    (hT : 0 < T) (hμ : 0 < μ) (hM : IsBoundedWeights M) (hphi : IsCuckerSmaleKernel phi)
    (hsol : IsSecondOrderSol phi M x v) (hReach : IsGloballyReachable GStar I)
    (hG : ∀ k : ℕ, GStar ≤ connGraph M T μ ((k : ℝ) * T))
    (hlim : Tendsto (fun r : ℝ ↦ r * phi r ^ graphLength GStar I) atTop atTop) :
    Flocks x v := by
  refine theorem3_flocking_of_eventually_ge hT hμ hM hphi hsol hReach hG fun _ ↦
    ⟨1, zero_lt_one, 1, zero_lt_one, ?_⟩
  simpa only [Function.comp_apply, mul_one] using
    (hlim.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (1 : ℝ))

end Flocking

/-! ### Classical Cucker–Smale kernel and sharp exponent thresholds -/

section CuckerSmaleModel

/-- Classical Cucker–Smale radial communication kernel $\phi_\beta(r) := (1 + r^2)^{-\beta}$. -/
noncomputable def cuckerSmaleKernel (β r : ℝ) : ℝ :=
  (1 + r ^ 2) ^ (-β)

/-- Definitional unfolding of `cuckerSmaleKernel`. -/
theorem cuckerSmaleKernel_def (β r : ℝ) :
    cuckerSmaleKernel β r = (1 + r ^ 2) ^ (-β) := rfl

/-- Evaluation of `cuckerSmaleKernel` at the origin: $\phi_\beta(0) = 1$. -/
@[simp, grind =]
theorem cuckerSmaleKernel_zero (β : ℝ) : cuckerSmaleKernel β 0 = 1 := by
  simp [cuckerSmaleKernel_def]

/-- For every $\beta \ge 0$, `cuckerSmaleKernel β` satisfies `IsCuckerSmaleKernel` (globally
Lipschitz on $[0, +\infty)$, strictly positive, and nonincreasing). -/
theorem isCuckerSmaleKernel_cuckerSmaleKernel {β : ℝ} (hβ : 0 ≤ β) :
    IsCuckerSmaleKernel (cuckerSmaleKernel β) := by
  rw [isCuckerSmaleKernel_iff]
  have hderiv : ∀ r : ℝ,
      HasDerivAt (cuckerSmaleKernel β) ((-β) * (1 + r ^ 2) ^ (-β - 1) * (2 * r)) r := fun r ↦ by
    have hg : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).const_add 1
    have hpos : 1 + r ^ 2 ≠ 0 := by positivity
    rw [funext (cuckerSmaleKernel_def β)]
    exact (hg.rpow_const (Or.inl hpos)).congr_deriv (by ring)
  have hLip : LipschitzWith (⟨β, hβ⟩ : ℝ≥0) (cuckerSmaleKernel β) := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun r ↦ (hderiv r).differentiableAt) fun r ↦ ?_
    change ‖deriv (cuckerSmaleKernel β) r‖ ≤ β
    rw [(hderiv r).deriv, Real.norm_eq_abs]
    have h1r : 0 < 1 + r ^ 2 := by positivity
    have hpow_nn : 0 ≤ (1 + r ^ 2) ^ (-β - 1) := Real.rpow_nonneg h1r.le _
    have h2r : 2 * |r| ≤ 1 + r ^ 2 := by nlinarith [sq_nonneg (|r| - 1), sq_abs r]
    have hpow_le_one : (1 + r ^ 2) ^ (-β) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [sq_nonneg r])
        (neg_nonpos.mpr hβ)
    calc |(-β) * (1 + r ^ 2) ^ (-β - 1) * (2 * r)|
      _ = β * (1 + r ^ 2) ^ (-β - 1) * (2 * |r|) := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hβ, abs_of_nonneg hpow_nn,
            abs_mul, abs_of_pos zero_lt_two]
      _ ≤ β * (1 + r ^ 2) ^ (-β - 1) * (1 + r ^ 2) :=
          mul_le_mul_of_nonneg_left h2r (mul_nonneg hβ hpow_nn)
      _ = β * (1 + r ^ 2) ^ (-β) := by
          rw [mul_assoc, ← Real.rpow_add_one h1r.ne', show -β - 1 + 1 = -β by ring]
      _ ≤ β * 1 := mul_le_mul_of_nonneg_left hpow_le_one hβ
      _ = β := mul_one β
  refine ⟨⟨⟨β, hβ⟩, hLip.lipschitzOnWith⟩, fun r _ ↦ ?_, fun r₁ hr₁ r₂ _ hle ↦ ?_⟩
  · rw [cuckerSmaleKernel_def]; exact Real.rpow_pos_of_pos (by positivity) (-β)
  · rw [cuckerSmaleKernel_def, cuckerSmaleKernel_def]
    have hsq : r₁ ^ 2 ≤ r₂ ^ 2 := sq_le_sq' (by linarith [mem_Ici.mp hr₁]) hle
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr hβ)

private lemma cuckerSmaleKernel_pow_ge_on_Ici_one {β : ℝ} (hβ : 0 ≤ β) (dStar : ℕ)
    {r : ℝ} (hr : 1 ≤ r) :
    (2 : ℝ) ^ (-2 * β * (dStar : ℝ)) * r ^ (-2 * β * (dStar : ℝ)) ≤
      cuckerSmaleKernel β r ^ dStar := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have h1r : 0 < 1 + r ^ 2 := by positivity
  have h1r_le : 1 + r ^ 2 ≤ (2 * r) ^ 2 := by nlinarith
  have hexp_np : (-β) * (dStar : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (Nat.cast_nonneg dStar)
  rw [cuckerSmaleKernel_def, ← Real.rpow_natCast, ← Real.rpow_mul h1r.le]
  calc (2 : ℝ) ^ (-2 * β * (dStar : ℝ)) * r ^ (-2 * β * (dStar : ℝ))
    _ = (2 * r) ^ (-2 * β * (dStar : ℝ)) :=
        (Real.mul_rpow zero_le_two hr_pos.le).symm
    _ = ((2 * r) ^ (2 : ℝ)) ^ ((-β) * (dStar : ℝ)) := by
        rw [← Real.rpow_mul (by positivity)]; congr 1; ring
    _ = ((2 * r) ^ 2) ^ ((-β) * (dStar : ℝ)) := by rw [Real.rpow_two]
    _ ≤ (1 + r ^ 2) ^ ((-β) * (dStar : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos h1r h1r_le hexp_np

/-- Non-integrability of `r ↦ cuckerSmaleKernel β r ^ dStar` on $[R, +\infty)$ whenever
$0 \le \beta \le \frac{1}{2 d^*}$ and $1 \le d^*$. -/
theorem not_integrableOn_cuckerSmaleKernel_pow {β : ℝ} (hβ : 0 ≤ β) {dStar : ℕ}
    (hdStar : 1 ≤ dStar) (hβ_le : β ≤ 1 / (2 * (dStar : ℝ))) (R : ℝ) :
    ¬ IntegrableOn (fun r ↦ cuckerSmaleKernel β r ^ dStar) (Ici R) := by
  intro hint
  let a : ℝ := max R 1
  have ha1 : 1 ≤ a := le_max_right R 1
  have hint_Ioi : IntegrableOn (fun r ↦ cuckerSmaleKernel β r ^ dStar) (Ioi a) :=
    hint.mono_set fun r hr ↦ (le_max_left R 1).trans (mem_Ioi.mp hr).le
  let c₀ : ℝ := (2 : ℝ) ^ (-2 * β * (dStar : ℝ))
  have hc₀ : 0 < c₀ := Real.rpow_pos_of_pos zero_lt_two _
  have hd_pos : (0 : ℝ) < (dStar : ℝ) := Nat.cast_pos.mpr hdStar
  have hs_ge : -1 ≤ -2 * β * (dStar : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hβ_le (by positivity : 0 ≤ 2 * (dStar : ℝ))
    rw [one_div_mul_cancel (by positivity)] at hmul
    linarith
  have hrpow_int : IntegrableOn (fun r : ℝ ↦ r ^ (-2 * β * (dStar : ℝ))) (Ioi a) := by
    refine (hint_Ioi.const_mul c₀⁻¹).mono' ?_ ?_
    · exact ((continuousOn_id' (Ioi a)).rpow_const fun r hr ↦
        Or.inl (zero_lt_one.trans_le (ha1.trans (mem_Ioi.mp hr).le)).ne').aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr1 : 1 ≤ r := ha1.trans (mem_Ioi.mp hr).le
      have hr_nn : 0 ≤ r := zero_le_one.trans hr1
      have hge := cuckerSmaleKernel_pow_ge_on_Ici_one hβ dStar hr1
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hr_nn _)]
      calc r ^ (-2 * β * (dStar : ℝ))
        _ = c₀⁻¹ * (c₀ * r ^ (-2 * β * (dStar : ℝ))) := by field_simp [hc₀.ne']
        _ ≤ c₀⁻¹ * cuckerSmaleKernel β r ^ dStar :=
            mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hc₀.le)
  exact not_integrableOn_Ioi_rpow_of_neg_one_le hs_ge hrpow_int

/-- Divergence $\lim_{r \to +\infty} r\,\phi_\beta(r)^{d^*} = +\infty$ whenever
$0 \le \beta < \frac{1}{2 d^*}$ and $1 \le d^*$. -/
theorem tendsto_mul_cuckerSmaleKernel_pow_atTop {β : ℝ} (hβ : 0 ≤ β) {dStar : ℕ}
    (hdStar : 1 ≤ dStar) (hβ_lt : β < 1 / (2 * (dStar : ℝ))) :
    Tendsto (fun r : ℝ ↦ r * cuckerSmaleKernel β r ^ dStar) atTop atTop := by
  have hd_pos : (0 : ℝ) < (dStar : ℝ) := Nat.cast_pos.mpr hdStar
  let p : ℝ := 1 - 2 * β * (dStar : ℝ)
  have hp : 0 < p := by
    have hmul := mul_lt_mul_of_pos_right hβ_lt (by positivity : 0 < 2 * (dStar : ℝ))
    rw [one_div_mul_cancel (by positivity)] at hmul
    dsimp only [p]; linarith
  let c₀ : ℝ := (2 : ℝ) ^ (-2 * β * (dStar : ℝ))
  have hc₀ : 0 < c₀ := Real.rpow_pos_of_pos zero_lt_two _
  have htop : Tendsto (fun r : ℝ ↦ c₀ * r ^ p) atTop atTop :=
    Tendsto.const_mul_atTop hc₀ (tendsto_rpow_atTop hp)
  refine tendsto_atTop_mono' atTop ?_ htop
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hge := cuckerSmaleKernel_pow_ge_on_Ici_one hβ dStar hr
  calc c₀ * r ^ p = c₀ * (r ^ (1 : ℝ) * r ^ (-2 * β * (dStar : ℝ))) := by
        rw [← Real.rpow_add hr_pos]; dsimp only [p]; ring_nf
    _ = r * (c₀ * r ^ (-2 * β * (dStar : ℝ))) := by rw [Real.rpow_one]; ring
    _ ≤ r * cuckerSmaleKernel β r ^ dStar := mul_le_mul_of_nonneg_left hge hr_pos.le

/-- Unconditional alignment for the Cucker–Smale model $\phi_\beta(r) = (1 + r^2)^{-\beta}$ under
recurring $(T, \mu)$-connectivity with graph length $d^* \ge 1$ whenever
$0 \le \beta \le \frac{1}{2 d^*}$. -/
theorem cuckerSmale_alignment {N d : ℕ} {β : ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} {x v : ℝ → Fin N → Euc d}
    {T μ : ℝ} {GStar : Digraph (Fin N)} {I : Fin N}
    (hT : 0 < T) (hμ : 0 < μ) (hM : IsBoundedWeights M) (hβ : 0 ≤ β)
    (hsol : IsSecondOrderSol (cuckerSmaleKernel β) M x v)
    (hReach : IsGloballyReachable GStar I)
    (hG : ∀ k : ℕ, GStar ≤ connGraph M T μ ((k : ℝ) * T))
    (hdStar : 1 ≤ graphLength GStar I)
    (hβ_le : β ≤ 1 / (2 * (graphLength GStar I : ℝ))) :
    Tendsto (fun t ↦ velDiam (v t)) atTop (𝓝 0) ∧ Aligns v :=
  theorem3_alignment hT hμ hM (isCuckerSmaleKernel_cuckerSmaleKernel hβ) hsol hReach hG
    ⟨1, zero_lt_one, not_integrableOn_cuckerSmaleKernel_pow hβ hdStar hβ_le 1⟩

/-- Unconditional flocking for the Cucker–Smale model $\phi_\beta(r) = (1 + r^2)^{-\beta}$ under
recurring $(T, \mu)$-connectivity with graph length $d^* \ge 1$ whenever
$0 \le \beta < \frac{1}{2 d^*}$. -/
theorem cuckerSmale_flocking {N d : ℕ} {β : ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} {x v : ℝ → Fin N → Euc d}
    {T μ : ℝ} {GStar : Digraph (Fin N)} {I : Fin N}
    (hT : 0 < T) (hμ : 0 < μ) (hM : IsBoundedWeights M) (hβ : 0 ≤ β)
    (hsol : IsSecondOrderSol (cuckerSmaleKernel β) M x v)
    (hReach : IsGloballyReachable GStar I)
    (hG : ∀ k : ℕ, GStar ≤ connGraph M T μ ((k : ℝ) * T))
    (hdStar : 1 ≤ graphLength GStar I)
    (hβ_lt : β < 1 / (2 * (graphLength GStar I : ℝ))) :
    Flocks x v :=
  theorem3_flocking_of_tendsto_atTop hT hμ hM (isCuckerSmaleKernel_cuckerSmaleKernel hβ)
    hsol hReach hG (tendsto_mul_cuckerSmaleKernel_pow_atTop hβ hdStar hβ_lt)

/-- Non-degenerate three-agent planar Cucker–Smale flocking witness ($N = 3$, $d = 2$) with sparse
directed path connectivity $0 \to 1 \to 2$ ($M_{02} \equiv 0$, $d^* = 2$), non-constant algebraic
decay exponent $\beta = 1 / 8 \in (0, \frac{1}{2 d^*})$, and positive initial position and velocity
diameters simultaneously inhabiting all hypotheses and conclusions of the second-order alignment and
flocking theorems. -/
theorem exists_three_agent_planar_cuckerSmale_flocking_witness :
    ∃ (M : Fin 3 → Fin 3 → ℝ → ℝ) (GStar : Digraph (Fin 3)) (I : Fin 3)
      (x v : ℝ → Fin 3 → Euc 2),
      let β : ℝ := 1 / 8
      IsBoundedWeights M ∧ M 0 2 = (fun _ ↦ 0) ∧
        IsCuckerSmaleKernel (cuckerSmaleKernel β) ∧
        IsSecondOrderSol (cuckerSmaleKernel β) M x v ∧
        IsGloballyReachable GStar I ∧ (∀ k : ℕ, GStar ≤ connGraph M 1 1 ((k : ℝ) * 1)) ∧
        graphLength GStar I = 2 ∧ 0 < posDiam (x 0) ∧ 0 < velDiam (v 0) ∧
        Tendsto (fun t ↦ velDiam (v t)) atTop (𝓝 0) ∧ Flocks x v := by
  let β : ℝ := 1 / 8
  let M : Fin 3 → Fin 3 → ℝ → ℝ := fun i j _ ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1 else 0
  let GStar : Digraph (Fin 3) := { Adj := fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) }
  let I : Fin 3 := 2
  let x₀ : Fin 3 → Euc 2 := fun i ↦
    if i = 0 then 0 else if i = 1 then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1
  let v₀ : Fin 3 → Euc 2 := fun i ↦
    if i = 0 then EuclideanSpace.single 0 1 else if i = 1 then EuclideanSpace.single 1 1 else 0
  have hM : IsBoundedWeights M := by
    rw [isBoundedWeights_iff]; intro i j; refine ⟨aestronglyMeasurable_const, fun _ _ ↦ ?_⟩
    dsimp only [M]; split_ifs <;> simp
  have hM02 : M 0 2 = fun _ ↦ 0 := by ext t; simp [M]
  have hβ : 0 ≤ β := by dsimp only [β]; norm_num
  have hphi : IsCuckerSmaleKernel (cuckerSmaleKernel β) := isCuckerSmaleKernel_cuckerSmaleKernel hβ
  obtain ⟨x, v, hsol, hx0, hv0, _⟩ := existsUnique_secondOrderSol hM hphi x₀ v₀
  have hReach : IsGloballyReachable GStar I := by
    rw [isGloballyReachable_iff]; intro i; fin_cases i
    · exact ReflTransGen.head (b := (1 : Fin 3)) (Or.inl ⟨rfl, rfl⟩)
        (ReflTransGen.single (Or.inr ⟨rfl, rfl⟩))
    · exact ReflTransGen.single (Or.inr ⟨rfl, rfl⟩)
    · exact ReflTransGen.refl
  have hG : ∀ k : ℕ, GStar ≤ connGraph M 1 1 ((k : ℝ) * 1) := by
    intro k i j hij; rw [connGraph_adj]
    have hM1 : M i j = fun _ ↦ (1 : ℝ) := funext fun _ ↦ by
      dsimp only [M]; exact ite_eq_left_iff.mpr fun h ↦ (h hij).elim
    rw [hM1]; simp [intervalIntegral.integral_const]
  have hdStar : graphLength GStar I = 2 := by
    have hle : graphLength GStar I ≤ 2 := graphLength_le_sub_one hReach
    obtain ⟨k, seq, hseq0, hseqlast, hk, _, hadj⟩ :=
      exists_path_of_isGloballyReachable hReach (0 : Fin 3)
    have hk2 : 2 ≤ k := by
      by_contra hlt; interval_cases k
      · exact absurd (congrArg Fin.val (hseq0.symm.trans hseqlast)) (by decide)
      · have hadj0 : GStar.Adj (seq 0) (seq 1) := hadj 0
        rw [hseq0, show seq 1 = I from hseqlast] at hadj0
        rcases hadj0 with ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd (congrArg Fin.val h) (by decide)
    have hge : 2 ≤ graphLength GStar I :=
      hk2.trans (hk ▸ nodeDist_def GStar 0 I ▸ nodeDist_le_graphLength GStar I 0)
    omega
  have hx_pos : 0 < posDiam x₀ := by
    rw [posDiam_def]
    have h10 : ‖x₀ 1 - x₀ 0‖ = 1 := by
      have hs : x₀ 1 - x₀ 0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by dsimp only [x₀]; simp
      rw [hs]; simp
    exact zero_lt_one.trans_le (h10 ▸ norm_sub_le_stateDiam x₀ 1 0)
  have hv_pos : 0 < velDiam v₀ := by
    rw [velDiam_def]
    have h02 : ‖v₀ 0 - v₀ 2‖ = 1 := by
      have hs : v₀ 0 - v₀ 2 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by dsimp only [v₀]; simp
      rw [hs]; simp
    exact zero_lt_one.trans_le (h02 ▸ norm_sub_le_stateDiam v₀ 0 2)
  have hβ_lt : β < 1 / (2 * (graphLength GStar I : ℝ)) := by
    rw [hdStar]; dsimp only [β]; norm_num
  have hfl : Flocks x v :=
    cuckerSmale_flocking zero_lt_one zero_lt_one hM hβ hsol hReach hG (by omega) hβ_lt
  have hvd0 : Tendsto (fun t ↦ velDiam (v t)) atTop (𝓝 0) :=
    ((flocks_def x v).mp hfl).1.tendsto_velDiam_zero
  exact ⟨M, GStar, I, x, v, hM, hM02, hphi, hsol, hReach, hG, hdStar,
    hx0.symm ▸ hx_pos, hv0.symm ▸ hv_pos, hvd0, hfl⟩

end CuckerSmaleModel

end Papers.arxiv_2510_11334
