module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarui Zhang, Hao Xu, Chongjun Ouyang,
   Qiuyun Zou, Hongwen Yang, "Uplink Sum Rate Maximization for Pinching Antenna-Assisted
   Multiuser MISO", arXiv:2504.16577 (v1), https://arxiv.org/abs/2504.16577v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Fractional.QuadBall
public import Papers.arxiv_2504_16577.PositionOptimization

/-!
# Parallel MMSE-nSIC Fractional Programming and Block Coordinate Descent

Formalization of Section III-B (parallel MMSE-nSIC fractional programming transforms,
pinching-antenna position optimization with exact coordinate derivative, closed-form user power
optimization, Algorithm 2 block coordinate descent monotone convergence, and non-vacuity on
`simulationPass`) of Jiarui Zhang, Hao Xu, Chongjun Ouyang, Qiuyun Zou, and Hongwen Yang,
*"Uplink Sum-Rate Maximization for Pinching Antenna-Assisted Multiuser MISO Communications"*,
arXiv:2504.16577v1, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_16577

open Matrix Complex Filter Topology PaperLib
open scoped BigOperators ComplexOrder Matrix

variable {N M : ℕ}

/-! ### Section 1: MMSE-nSIC Lemma 1 & Lemma 2 (Lagrangian Dual & Quadratic Transforms) -/

section Lemma1Nsic

variable {P : UplinkPass N M} {xPa : Fin N → ℝ} {p alpha : Fin M → ℝ}

private theorem power_nonneg_of_feasible_nsic (h : IsFeasibleAllocation P xPa p) :
    ∀ m, 0 ≤ p m := ((isFeasibleAllocation_iff P xPa p).mp h).2.nonneg

private theorem continuousAt_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) 0) : ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun x ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Auxiliary MMSE-nSIC signal-to-total-covariance ratio $\mathcal{A}_m^{\mathrm{nsic}}$. -/
noncomputable def nsicMseTerm (P : UplinkPass N M) (xPa : Fin N → ℝ) (p : Fin M → ℝ)
    (m : Fin M) : ℝ :=
  p m * quadInvTerm (fullCovarianceMatrix P xPa p) (effectiveChannel P xPa m)
/-- Definitional unfolding of `nsicMseTerm`. -/
theorem nsicMseTerm_def (P : UplinkPass N M) (xPa : Fin N → ℝ) (p : Fin M → ℝ) (m : Fin M) :
    nsicMseTerm P xPa p m =
      p m * quadInvTerm (fullCovarianceMatrix P xPa p) (effectiveChannel P xPa m) := by rfl

/-- Optimal Lagrangian auxiliary variable $\alpha_m^{\dagger,\mathrm{nsic}}$ under MMSE-nSIC. -/
noncomputable def optimalAlphaNsic (P : UplinkPass N M) (xPa : Fin N → ℝ) (p : Fin M → ℝ)
    (m : Fin M) : ℝ := nsicSinr P xPa p m
/-- Definitional unfolding of `optimalAlphaNsic`. -/
theorem optimalAlphaNsic_def (P : UplinkPass N M) (xPa : Fin N → ℝ) (p : Fin M → ℝ) (m : Fin M) :
    optimalAlphaNsic P xPa p m = nsicSinr P xPa p m := by rfl
/-- Under $\sigma > 0$ and nonnegative powers, $\alpha_m^{\dagger,\mathrm{nsic}} \ge 0$. -/
theorem optimalAlphaNsic_nonneg (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m) (m : Fin M) :
    0 ≤ optimalAlphaNsic P xPa p m := nsicSinr_nonneg P xPa p m hsigma hp
/-- Under `AdmissiblePass`, nonnegative powers, and $p_m > 0$,
$\alpha_m^{\dagger,\mathrm{nsic}} > 0$. -/
theorem optimalAlphaNsic_pos (hP : AdmissiblePass P) (hp : ∀ i, 0 ≤ p i)
    {m : Fin M} (hpm : 0 < p m) : 0 < optimalAlphaNsic P xPa p m := by
  rw [optimalAlphaNsic_def]; exact nsicSinr_pos hP xPa p m hp hpm

/-- Transformed Lagrangian dual objective $\mathcal{F}_1^{\mathrm{nsic}}$ for MMSE-nSIC. -/
noncomputable def f1ObjectiveNsic (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (p alpha : Fin M → ℝ) : ℝ :=
  (∑ m : Fin M, Real.log (1 + alpha m)) - (∑ m : Fin M, alpha m) +
    ∑ m : Fin M, (1 + alpha m) * nsicMseTerm P xPa p m
/-- Definitional unfolding of `f1ObjectiveNsic`. -/
theorem f1ObjectiveNsic_def (P : UplinkPass N M) (xPa : Fin N → ℝ) (p alpha : Fin M → ℝ) :
    f1ObjectiveNsic P xPa p alpha = (∑ m : Fin M, Real.log (1 + alpha m)) -
      (∑ m : Fin M, alpha m) + ∑ m : Fin M, (1 + alpha m) * nsicMseTerm P xPa p m := by rfl

/-- Woodbury identity $\mathcal{A}_m^{\mathrm{nsic}} =
\alpha_m^{\dagger,\mathrm{nsic}} / (1 + \alpha_m^{\dagger,\mathrm{nsic}})$. -/
theorem nsicMseTerm_eq_optimalAlphaNsic_div (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m)
    (m : Fin M) :
    nsicMseTerm P xPa p m = optimalAlphaNsic P xPa p m / (1 + optimalAlphaNsic P xPa p m) := by
  rw [nsicMseTerm_def, fullCovarianceMatrix_eq_add_rankOne P xPa p m,
    optimalAlphaNsic_def, nsicSinr_def]
  exact quadInvTerm_add_rankOneChannel
    (nsicInterferenceMatrix_posDef P xPa p m hsigma hp) (hp m) (effectiveChannel P xPa m)
/-- Under $\sigma > 0$ and nonnegative powers, $\mathcal{A}_m^{\mathrm{nsic}} \ge 0$. -/
theorem nsicMseTerm_nonneg (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m) (m : Fin M) :
    0 ≤ nsicMseTerm P xPa p m := by
  have h0 := optimalAlphaNsic_nonneg (xPa := xPa) hsigma hp m
  rw [nsicMseTerm_eq_optimalAlphaNsic_div hsigma hp m]; exact div_nonneg h0 (by linarith)
/-- Under $\sigma > 0$ and nonnegative powers, $\mathcal{A}_m^{\mathrm{nsic}} < 1$. -/
theorem nsicMseTerm_lt_one (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m) (m : Fin M) :
    nsicMseTerm P xPa p m < 1 := by
  have h0 := optimalAlphaNsic_nonneg (xPa := xPa) hsigma hp m
  rw [nsicMseTerm_eq_optimalAlphaNsic_div hsigma hp m, div_lt_iff₀ (by linarith)]; linarith
/-- Inverse Woodbury identity $\alpha_m^{\dagger,\mathrm{nsic}} =
\mathcal{A}_m^{\mathrm{nsic}} / (1 - \mathcal{A}_m^{\mathrm{nsic}})$. -/
theorem optimalAlphaNsic_eq_nsicMseTerm_div (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m)
    (m : Fin M) :
    optimalAlphaNsic P xPa p m = nsicMseTerm P xPa p m / (1 - nsicMseTerm P xPa p m) := by
  have hpos : 0 < 1 + optimalAlphaNsic P xPa p m := by
    linarith [optimalAlphaNsic_nonneg (xPa := xPa) hsigma hp m]
  rw [nsicMseTerm_eq_optimalAlphaNsic_div hsigma hp m,
    show 1 - optimalAlphaNsic P xPa p m / (1 + optimalAlphaNsic P xPa p m) =
      (1 + optimalAlphaNsic P xPa p m)⁻¹ by field_simp [hpos.ne']; ring,
    div_inv_eq_mul, div_mul_cancel₀ _ hpos.ne']

/-- Bridge from `f1ObjectiveNsic` to `Optimization.FractionalProgramming.lagrangianDualObj`. -/
theorem f1ObjectiveNsic_eq_lagrangianDualObj (hsigma : 0 < P.sigma) (hp : ∀ i, 0 ≤ p i) :
    f1ObjectiveNsic P xPa p alpha = Optimization.FractionalProgramming.lagrangianDualObj
        (fun _ ↦ 1) (nsicSinr P xPa p) (fun _ ↦ 1) alpha := by
  rw [f1ObjectiveNsic_def, Optimization.FractionalProgramming.lagrangianDualObj_def]
  simp only [one_mul]; congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [nsicMseTerm_eq_optimalAlphaNsic_div hsigma hp m, optimalAlphaNsic_def,
    add_comm (nsicSinr P xPa p m) 1, mul_div_assoc]
/-- Substituting $\bm{\alpha}^{\dagger,\mathrm{nsic}}$ into $\mathcal{F}_1^{\mathrm{nsic}}$
recovers $\mathcal{R}_{\mathrm{nsic}}$. -/
theorem f1ObjectiveNsic_optimalAlphaNsic (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m) :
    f1ObjectiveNsic P xPa p (optimalAlphaNsic P xPa p) = sumRateNsic P xPa p := by
  rw [f1ObjectiveNsic_eq_lagrangianDualObj hsigma hp, sumRateNsic_def]
  simpa only [one_mul, div_one] using
    Optimization.FractionalProgramming.lagrangianDualObj_eq_of_eq (fun _ : Fin M ↦ (1 : ℝ))
      (fun m ↦ nsicSinr_nonneg P xPa p m hsigma hp) (fun _ ↦ zero_lt_one)
      (fun m ↦ by simp [optimalAlphaNsic_def])
/-- Upper bound $\mathcal{F}_1^{\mathrm{nsic}} \le \mathcal{R}_{\mathrm{nsic}}$ for
$\alpha_m > -1$. -/
theorem f1ObjectiveNsic_le_sumRateNsic (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m)
    (halpha : ∀ m, -1 < alpha m) : f1ObjectiveNsic P xPa p alpha ≤ sumRateNsic P xPa p := by
  rw [f1ObjectiveNsic_eq_lagrangianDualObj hsigma hp, sumRateNsic_def]
  simpa only [one_mul, div_one] using
    Optimization.FractionalProgramming.lagrangianDualObj_le (fun _ : Fin M ↦ zero_le_one)
      (fun m ↦ nsicSinr_nonneg P xPa p m hsigma hp) (fun _ ↦ zero_lt_one) halpha
/-- Equality characterization $\mathcal{F}_1^{\mathrm{nsic}} = \mathcal{R}_{\mathrm{nsic}} \iff
\bm{\alpha} = \bm{\alpha}^{\dagger,\mathrm{nsic}}$ for $\alpha_m > -1$. -/
theorem f1ObjectiveNsic_eq_sumRateNsic_iff (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m)
    (halpha : ∀ m, -1 < alpha m) :
    f1ObjectiveNsic P xPa p alpha = sumRateNsic P xPa p ↔ alpha = optimalAlphaNsic P xPa p := by
  rw [f1ObjectiveNsic_eq_lagrangianDualObj hsigma hp, sumRateNsic_def]
  have hiff := Optimization.FractionalProgramming.lagrangianDualObj_eq_iff
    (w := fun _ : Fin M ↦ 1) (a := nsicSinr P xPa p) (b := fun _ : Fin M ↦ 1) (γ := alpha)
    (fun _ ↦ zero_le_one) (fun m ↦ nsicSinr_nonneg P xPa p m hsigma hp)
    (fun _ ↦ zero_lt_one) halpha
  simp only [one_mul, div_one, zero_lt_one, forall_true_left] at hiff
  exact hiff.trans (by simp [optimalAlphaNsic_def, funext_iff])
/-- Maximum of $\mathcal{F}_1^{\mathrm{nsic}}$ over $\bm{\alpha} \ge 0$ equals
$\mathcal{R}_{\mathrm{nsic}}$. -/
theorem isGreatest_f1ObjectiveNsic_alpha (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m) :
    IsGreatest (f1ObjectiveNsic P xPa p '' {alpha : Fin M → ℝ | ∀ m, 0 ≤ alpha m})
      (sumRateNsic P xPa p) := by
  refine ⟨⟨optimalAlphaNsic P xPa p, fun m ↦ optimalAlphaNsic_nonneg hsigma hp m,
    f1ObjectiveNsic_optimalAlphaNsic hsigma hp⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩; exact f1ObjectiveNsic_le_sumRateNsic hsigma hp fun m ↦ by linarith [ha m]
/-- Equivalence between $\mathcal{P}_{\mathrm{nsic}}$ and $\mathcal{P}_1^{\mathrm{nsic}}$ over
$\alpha_m \ge 0$. -/
theorem lemma1Nsic_problem_equivalence (hsigma : 0 < P.sigma) (xPaStar : Fin N → ℝ)
    (pStar : Fin M → ℝ) :
    (IsFeasibleAllocation P xPaStar pStar ∧ ∀ xPa p, IsFeasibleAllocation P xPa p →
        sumRateNsic P xPa p ≤ sumRateNsic P xPaStar pStar) ↔
    (IsFeasibleAllocation P xPaStar pStar ∧
      ∀ xPa p (alpha : Fin M → ℝ), IsFeasibleAllocation P xPa p → (∀ m, 0 ≤ alpha m) →
        f1ObjectiveNsic P xPa p alpha ≤
          f1ObjectiveNsic P xPaStar pStar (optimalAlphaNsic P xPaStar pStar)) := by
  refine ⟨fun ⟨hfeasStar, hopt⟩ ↦ ⟨hfeasStar, fun xPa p alpha hfeas halpha ↦ ?_⟩,
    fun ⟨hfeasStar, hopt⟩ ↦ ⟨hfeasStar, fun xPa p hfeas ↦ ?_⟩⟩
  · rw [f1ObjectiveNsic_optimalAlphaNsic hsigma (power_nonneg_of_feasible_nsic hfeasStar)]
    exact (f1ObjectiveNsic_le_sumRateNsic hsigma (power_nonneg_of_feasible_nsic hfeas)
      (fun m ↦ by linarith [halpha m])).trans (hopt xPa p hfeas)
  · have hle := hopt xPa p (optimalAlphaNsic P xPa p) hfeas
      (fun m ↦ optimalAlphaNsic_nonneg hsigma (power_nonneg_of_feasible_nsic hfeas) m)
    rwa [f1ObjectiveNsic_optimalAlphaNsic hsigma (power_nonneg_of_feasible_nsic hfeas),
      f1ObjectiveNsic_optimalAlphaNsic hsigma (power_nonneg_of_feasible_nsic hfeasStar)] at hle
/-- Exact supremum value equality between $\mathcal{P}_1^{\mathrm{nsic}}$ over strict
$\alpha_m > 0$ and $\mathcal{P}_{\mathrm{nsic}}$. -/
theorem sSup_f1ObjectiveNsic_pos_eq_sSup_sumRateNsic (hP : AdmissiblePass P) :
    sSup {r : ℝ | ∃ xPa p alpha, IsFeasibleAllocation P xPa p ∧ (∀ m, 0 < alpha m) ∧
        r = f1ObjectiveNsic P xPa p alpha} =
      sSup {r : ℝ | ∃ xPa p, IsFeasibleAllocation P xPa p ∧ r = sumRateNsic P xPa p} := by
  let S1 : Set ℝ := {r : ℝ | ∃ xPa p alpha, IsFeasibleAllocation P xPa p ∧
    (∀ m, 0 < alpha m) ∧ r = f1ObjectiveNsic P xPa p alpha}
  let S0 : Set ℝ := {r : ℝ | ∃ xPa p, IsFeasibleAllocation P xPa p ∧ r = sumRateNsic P xPa p}
  obtain ⟨⟨x0, p0⟩, h0⟩ := nonempty_feasibleAllocation P hP.Dx_nonneg hP.Pmax_nonneg
  have hS1_ne : S1.Nonempty :=
    ⟨f1ObjectiveNsic P x0 p0 (fun _ ↦ 1), x0, p0, fun _ ↦ 1, h0, fun _ ↦ zero_lt_one, rfl⟩
  have hS0_ne : S0.Nonempty := ⟨sumRateNsic P x0 p0, x0, p0, h0, rfl⟩
  have hS0_bdd : BddAbove S0 := ⟨sumRateUpperBound P, fun _ ⟨x, q, h, hr⟩ ↦ hr ▸
    sumRateNsic_le_sumRateUpperBound P x ((isFeasibleAllocation_iff P x q).mp h).2 hP.hsigma hP.hd⟩
  have hS1_bdd : BddAbove S1 := ⟨sumRateUpperBound P, fun _ ⟨x, q, α, h, hα, hr⟩ ↦ hr ▸
    (f1ObjectiveNsic_le_sumRateNsic hP.hsigma (power_nonneg_of_feasible_nsic h)
      (fun m ↦ by linarith [hα m])).trans
      (sumRateNsic_le_sumRateUpperBound P x
        ((isFeasibleAllocation_iff P x q).mp h).2 hP.hsigma hP.hd)⟩
  refine le_antisymm (csSup_le hS1_ne fun _ ⟨x, q, α, h, hα, hr⟩ ↦ hr ▸
    (f1ObjectiveNsic_le_sumRateNsic hP.hsigma (power_nonneg_of_feasible_nsic h)
      (fun m ↦ by linarith [hα m])).trans (le_csSup hS0_bdd ⟨x, q, h, rfl⟩))
    (csSup_le hS0_ne fun _ ⟨x, q, h, hr⟩ ↦ ?_)
  subst hr; have hq := power_nonneg_of_feasible_nsic h
  let g : ℝ → ℝ := fun ε ↦ (∑ m : Fin M, Real.log (1 + (optimalAlphaNsic P x q m + ε))) -
    (∑ m : Fin M, (optimalAlphaNsic P x q m + ε)) +
    ∑ m : Fin M, (1 + (optimalAlphaNsic P x q m + ε)) * nsicMseTerm P x q m
  have hg_eq : ∀ ε, g ε = f1ObjectiveNsic P x q (fun m ↦ optimalAlphaNsic P x q m + ε) :=
    fun ε ↦ (f1ObjectiveNsic_def P x q _).symm
  have hg_cont : ContinuousAt g 0 := by
    refine ContinuousAt.add (ContinuousAt.sub ?_ ?_) ?_
    · refine continuousAt_finset_sum_zero Finset.univ fun m _ ↦ ContinuousAt.log
        (continuous_const.add (continuous_const.add continuous_id)).continuousAt ?_
      simp only [add_zero]; linarith [optimalAlphaNsic_nonneg (xPa := x) hP.hsigma hq m]
    · exact continuousAt_finset_sum_zero Finset.univ fun m _ ↦
        (continuous_const.add continuous_id).continuousAt
    · exact continuousAt_finset_sum_zero Finset.univ fun m _ ↦
        ((continuous_const.add (continuous_const.add continuous_id)).mul
          continuous_const).continuousAt
  have hg0 : g 0 = sumRateNsic P x q := by
    rw [hg_eq 0]; simp only [add_zero]; exact f1ObjectiveNsic_optimalAlphaNsic hP.hsigma hq
  have hg_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), g ε ≤ sSup S1 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact le_csSup hS1_bdd ⟨x, q, fun m ↦ optimalAlphaNsic P x q m + ε, h,
      fun m ↦ by linarith [optimalAlphaNsic_nonneg (xPa := x) hP.hsigma hq m, Set.mem_Ioi.mp hε],
      hg_eq ε⟩
  rw [← hg0]; exact le_of_tendsto (hg_cont.tendsto.mono_left nhdsWithin_le_nhds) hg_ev

end Lemma1Nsic

section Lemma2Nsic

variable {P : UplinkPass N M} {xPa : Fin N → ℝ} {p alpha : Fin M → ℝ}

/-- Per-user quadratic transform term in $\mathcal{F}_2^{\mathrm{nsic}}$. -/
noncomputable def f2QuadTermNsic (P : UplinkPass N M) (xPa : Fin N → ℝ) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (m : Fin M) : ℝ :=
  2 * Real.sqrt (1 + alpha m) *
      ((star (beta m) ⬝ᵥ effectiveChannel P xPa m) * (Real.sqrt (p m) : ℂ)).re -
    (star (beta m) ⬝ᵥ (fullCovarianceMatrix P xPa p) *ᵥ (beta m)).re
/-- Definitional unfolding of `f2QuadTermNsic`. -/
theorem f2QuadTermNsic_def (P : UplinkPass N M) (xPa : Fin N → ℝ) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (m : Fin M) : f2QuadTermNsic P xPa p alpha beta m =
      2 * Real.sqrt (1 + alpha m) * ((star (beta m) ⬝ᵥ effectiveChannel P xPa m) *
        (Real.sqrt (p m) : ℂ)).re -
      (star (beta m) ⬝ᵥ (fullCovarianceMatrix P xPa p) *ᵥ (beta m)).re := by rfl

/-- Transformed objective $\mathcal{F}_2^{\mathrm{nsic}}$ for MMSE-nSIC. -/
noncomputable def f2ObjectiveNsic (P : UplinkPass N M) (xPa : Fin N → ℝ) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) : ℝ :=
  (∑ m : Fin M, Real.log (1 + alpha m)) - (∑ m : Fin M, alpha m) +
    ∑ m : Fin M, f2QuadTermNsic P xPa p alpha beta m
/-- Definitional unfolding of `f2ObjectiveNsic`. -/
theorem f2ObjectiveNsic_def (P : UplinkPass N M) (xPa : Fin N → ℝ) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) : f2ObjectiveNsic P xPa p alpha beta = (∑ m : Fin M,
      Real.log (1 + alpha m)) - (∑ m : Fin M, alpha m) +
      ∑ m : Fin M, f2QuadTermNsic P xPa p alpha beta m := by rfl

/-- Closed-form optimal auxiliary receive combiner vector $\bm{\beta}_m^{\dagger,\mathrm{nsic}}$. -/
noncomputable def optimalBetaNsic (P : UplinkPass N M) (xPa : Fin N → ℝ) (p alpha : Fin M → ℝ)
    (m : Fin M) : Fin N → ℂ :=
  ((Real.sqrt (1 + alpha m) * Real.sqrt (p m) : ℝ) : ℂ) •
    ((fullCovarianceMatrix P xPa p)⁻¹ *ᵥ effectiveChannel P xPa m)
/-- Definitional unfolding of `optimalBetaNsic`. -/
theorem optimalBetaNsic_def (P : UplinkPass N M) (xPa : Fin N → ℝ) (p alpha : Fin M → ℝ)
    (m : Fin M) : optimalBetaNsic P xPa p alpha m = ((Real.sqrt (1 + alpha m) *
      Real.sqrt (p m) : ℝ) : ℂ) • ((fullCovarianceMatrix P xPa p)⁻¹ *ᵥ
      effectiveChannel P xPa m) := by rfl

/-- Completion of the square for the $m$-th quadratic transform term `f2QuadTermNsic`. -/
theorem f2QuadTermNsic_eq_sub_quadForm (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m)
    (halpha : ∀ m, -1 ≤ alpha m) (beta : Fin M → Fin N → ℂ) (m : Fin M) :
    f2QuadTermNsic P xPa p alpha beta m = (1 + alpha m) * nsicMseTerm P xPa p m -
        (star (beta m - optimalBetaNsic P xPa p alpha m) ⬝ᵥ
          (fullCovarianceMatrix P xPa p) *ᵥ (beta m - optimalBetaNsic P xPa p alpha m)).re := by
  have hre : 2 * Real.sqrt (1 + alpha m) *
      ((star (beta m) ⬝ᵥ effectiveChannel P xPa m) * (Real.sqrt (p m) : ℂ)).re =
      2 * (Real.sqrt (1 + alpha m) * Real.sqrt (p m)) *
        (star (beta m) ⬝ᵥ effectiveChannel P xPa m).re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; ring
  have hsq : (Real.sqrt (1 + alpha m) * Real.sqrt (p m)) ^ 2 *
      quadInvTerm (fullCovarianceMatrix P xPa p) (effectiveChannel P xPa m) =
      (1 + alpha m) * nsicMseTerm P xPa p m := by
    rw [mul_pow, Real.sq_sqrt (by linarith [halpha m]), Real.sq_sqrt (hp m), nsicMseTerm_def,
      mul_assoc]
  rw [f2QuadTermNsic_def, hre, hermitian_completion_of_square
    (fullCovarianceMatrix_posDef P xPa p hsigma hp)
    (Real.sqrt (1 + alpha m) * Real.sqrt (p m)) (effectiveChannel P xPa m) (beta m), hsq,
    optimalBetaNsic_def]
/-- Evaluating `f2QuadTermNsic` at `optimalBetaNsic` recovers
$(1 + \alpha_m)\mathcal{A}_m^{\mathrm{nsic}}$. -/
theorem f2QuadTermNsic_optimalBetaNsic (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m)
    (halpha : ∀ m, -1 ≤ alpha m) (m : Fin M) :
    f2QuadTermNsic P xPa p alpha (optimalBetaNsic P xPa p alpha) m =
      (1 + alpha m) * nsicMseTerm P xPa p m := by
  rw [f2QuadTermNsic_eq_sub_quadForm hsigma hp halpha (optimalBetaNsic P xPa p alpha) m]; simp
/-- Pointwise upper bound on `f2QuadTermNsic`. -/
theorem f2QuadTermNsic_le (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m)
    (halpha : ∀ m, -1 ≤ alpha m) (beta : Fin M → Fin N → ℂ) (m : Fin M) :
    f2QuadTermNsic P xPa p alpha beta m ≤ (1 + alpha m) * nsicMseTerm P xPa p m := by
  rw [f2QuadTermNsic_eq_sub_quadForm hsigma hp halpha beta m]
  linarith [quadForm_re_nonneg (fullCovarianceMatrix_posDef P xPa p hsigma hp).posSemidef
    (beta m - optimalBetaNsic P xPa p alpha m)]
/-- Pointwise equality characterization for `f2QuadTermNsic`. -/
theorem f2QuadTermNsic_eq_iff (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m)
    (halpha : ∀ m, -1 ≤ alpha m) (beta : Fin M → Fin N → ℂ) (m : Fin M) :
    f2QuadTermNsic P xPa p alpha beta m = (1 + alpha m) * nsicMseTerm P xPa p m ↔
      beta m = optimalBetaNsic P xPa p alpha m := by
  rw [f2QuadTermNsic_eq_sub_quadForm hsigma hp halpha beta m, sub_eq_self,
    posDef_quadForm_eq_zero_iff (fullCovarianceMatrix_posDef P xPa p hsigma hp), sub_eq_zero]

/-- Substituting $\bm{\beta}^{\dagger,\mathrm{nsic}}$ into $\mathcal{F}_2^{\mathrm{nsic}}$
recovers $\mathcal{F}_1^{\mathrm{nsic}}$. -/
theorem f2ObjectiveNsic_optimalBetaNsic (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m)
    (halpha : ∀ m, -1 ≤ alpha m) :
    f2ObjectiveNsic P xPa p alpha (optimalBetaNsic P xPa p alpha) =
      f1ObjectiveNsic P xPa p alpha := by
  rw [f2ObjectiveNsic_def, f1ObjectiveNsic_def]; congr 1
  exact Finset.sum_congr rfl fun m _ ↦ f2QuadTermNsic_optimalBetaNsic hsigma hp halpha m
/-- For any $\bm{\beta}$ and $\alpha_m \ge -1$,
$\mathcal{F}_2^{\mathrm{nsic}} \le \mathcal{F}_1^{\mathrm{nsic}}$. -/
theorem f2ObjectiveNsic_le_f1ObjectiveNsic (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m)
    (halpha : ∀ m, -1 ≤ alpha m) (beta : Fin M → Fin N → ℂ) :
    f2ObjectiveNsic P xPa p alpha beta ≤ f1ObjectiveNsic P xPa p alpha := by
  rw [f2ObjectiveNsic_def, f1ObjectiveNsic_def]; gcongr with m _
  exact f2QuadTermNsic_le hsigma hp halpha beta m
/-- Equivalence $\mathcal{F}_2^{\mathrm{nsic}} = \mathcal{F}_1^{\mathrm{nsic}} \iff
\bm{\beta} = \bm{\beta}^{\dagger,\mathrm{nsic}}$. -/
theorem f2ObjectiveNsic_eq_f1ObjectiveNsic_iff (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m)
    (halpha : ∀ m, -1 ≤ alpha m) (beta : Fin M → Fin N → ℂ) :
    f2ObjectiveNsic P xPa p alpha beta = f1ObjectiveNsic P xPa p alpha ↔
      beta = optimalBetaNsic P xPa p alpha := by
  refine ⟨fun heq ↦ ?_, by rintro rfl; exact f2ObjectiveNsic_optimalBetaNsic hsigma hp halpha⟩
  rw [f2ObjectiveNsic_def, f1ObjectiveNsic_def, add_right_inj] at heq
  have ht := (Finset.sum_eq_sum_iff_of_le fun m _ ↦
    f2QuadTermNsic_le hsigma hp halpha beta m).mp heq
  ext m n; exact congrFun ((f2QuadTermNsic_eq_iff hsigma hp halpha beta m).mp
    (ht m (Finset.mem_univ m))) n
/-- $\mathcal{F}_2^{\mathrm{nsic}}$ at
$(\bm{\alpha}^{\dagger,\mathrm{nsic}}, \bm{\beta}^{\dagger,\mathrm{nsic}})$ equals
$\mathcal{R}_{\mathrm{nsic}}$. -/
theorem f2ObjectiveNsic_optimalAlphaNsic_optimalBetaNsic (hsigma : 0 < P.sigma)
    (hp : ∀ m, 0 ≤ p m) : f2ObjectiveNsic P xPa p (optimalAlphaNsic P xPa p)
      (optimalBetaNsic P xPa p (optimalAlphaNsic P xPa p)) = sumRateNsic P xPa p := by
  rw [f2ObjectiveNsic_optimalBetaNsic hsigma hp
      (fun m ↦ by linarith [optimalAlphaNsic_nonneg (xPa := xPa) hsigma hp m]),
    f1ObjectiveNsic_optimalAlphaNsic hsigma hp]
/-- For any $\alpha_m > -1$ and $\bm{\beta}$,
$\mathcal{F}_2^{\mathrm{nsic}} \le \mathcal{R}_{\mathrm{nsic}}$. -/
theorem f2ObjectiveNsic_le_sumRateNsic (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m)
    (halpha : ∀ m, -1 < alpha m) (beta : Fin M → Fin N → ℂ) :
    f2ObjectiveNsic P xPa p alpha beta ≤ sumRateNsic P xPa p :=
  (f2ObjectiveNsic_le_f1ObjectiveNsic hsigma hp (fun m ↦ (halpha m).le) beta).trans
    (f1ObjectiveNsic_le_sumRateNsic hsigma hp halpha)
/-- Joint equality characterization for $\mathcal{F}_2^{\mathrm{nsic}}$ and
$\mathcal{R}_{\mathrm{nsic}}$. -/
theorem f2ObjectiveNsic_eq_sumRateNsic_iff (hsigma : 0 < P.sigma) (hp : ∀ m, 0 ≤ p m)
    (halpha : ∀ m, -1 < alpha m) (beta : Fin M → Fin N → ℂ) :
    f2ObjectiveNsic P xPa p alpha beta = sumRateNsic P xPa p ↔
      alpha = optimalAlphaNsic P xPa p ∧
        beta = optimalBetaNsic P xPa p (optimalAlphaNsic P xPa p) := by
  have hle1 := f2ObjectiveNsic_le_f1ObjectiveNsic (xPa := xPa) hsigma hp
    (fun m ↦ (halpha m).le) beta
  have hle2 := f1ObjectiveNsic_le_sumRateNsic (xPa := xPa) hsigma hp halpha
  refine ⟨fun heq ↦ ?_, fun ⟨h1, h2⟩ ↦ by
    rw [h1, h2]; exact f2ObjectiveNsic_optimalAlphaNsic_optimalBetaNsic hsigma hp⟩
  have hα := (f1ObjectiveNsic_eq_sumRateNsic_iff (xPa := xPa) hsigma hp halpha).mp (by linarith)
  exact ⟨hα, hα ▸ (f2ObjectiveNsic_eq_f1ObjectiveNsic_iff (xPa := xPa) hsigma hp
    (fun m ↦ (halpha m).le) beta).mp (by linarith)⟩
/-- Equivalence between $\mathcal{P}_1^{\mathrm{nsic}}$ and $\mathcal{P}_2^{\mathrm{nsic}}$
over $\alpha_m \ge 0$. -/
theorem lemma2Nsic_problem_equivalence (hsigma : 0 < P.sigma) (xPaStar : Fin N → ℝ)
    (pStar alphaStar : Fin M → ℝ) (halphaStar : ∀ m, 0 ≤ alphaStar m) :
    (IsFeasibleAllocation P xPaStar pStar ∧
      ∀ xPa p (alpha : Fin M → ℝ), IsFeasibleAllocation P xPa p → (∀ m, 0 ≤ alpha m) →
        f1ObjectiveNsic P xPa p alpha ≤ f1ObjectiveNsic P xPaStar pStar alphaStar) ↔
    (IsFeasibleAllocation P xPaStar pStar ∧
      ∀ xPa p (alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ),
        IsFeasibleAllocation P xPa p → (∀ m, 0 ≤ alpha m) →
          f2ObjectiveNsic P xPa p alpha beta ≤ f2ObjectiveNsic P xPaStar pStar alphaStar
            (optimalBetaNsic P xPaStar pStar alphaStar)) := by
  have hα_le : ∀ m, -1 ≤ alphaStar m := fun m ↦ by linarith [halphaStar m]
  refine ⟨fun ⟨hfeasStar, hopt⟩ ↦ ⟨hfeasStar, fun xPa p alpha beta hfeas halpha ↦ ?_⟩,
    fun ⟨hfeasStar, hopt⟩ ↦ ⟨hfeasStar, fun xPa p alpha hfeas halpha ↦ ?_⟩⟩
  · rw [f2ObjectiveNsic_optimalBetaNsic hsigma (power_nonneg_of_feasible_nsic hfeasStar) hα_le]
    exact (f2ObjectiveNsic_le_f1ObjectiveNsic hsigma (power_nonneg_of_feasible_nsic hfeas)
      (fun m ↦ by linarith [halpha m]) beta).trans (hopt xPa p alpha hfeas halpha)
  · have hle := hopt xPa p alpha (optimalBetaNsic P xPa p alpha) hfeas halpha
    rwa [f2ObjectiveNsic_optimalBetaNsic hsigma (power_nonneg_of_feasible_nsic hfeas)
        (fun m ↦ by linarith [halpha m]),
      f2ObjectiveNsic_optimalBetaNsic hsigma (power_nonneg_of_feasible_nsic hfeasStar) hα_le] at hle
/-- Equivalence between $\mathcal{P}_{\mathrm{nsic}}$ and $\mathcal{P}_2^{\mathrm{nsic}}$
over $\alpha_m \ge 0$. -/
theorem pnsic_p2_problem_equivalence (hsigma : 0 < P.sigma) (xPaStar : Fin N → ℝ)
    (pStar : Fin M → ℝ) :
    (IsFeasibleAllocation P xPaStar pStar ∧ ∀ xPa p, IsFeasibleAllocation P xPa p →
        sumRateNsic P xPa p ≤ sumRateNsic P xPaStar pStar) ↔
    (IsFeasibleAllocation P xPaStar pStar ∧
      ∀ xPa p (alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ),
        IsFeasibleAllocation P xPa p → (∀ m, 0 ≤ alpha m) →
          f2ObjectiveNsic P xPa p alpha beta ≤
            f2ObjectiveNsic P xPaStar pStar (optimalAlphaNsic P xPaStar pStar)
              (optimalBetaNsic P xPaStar pStar (optimalAlphaNsic P xPaStar pStar))) := by
  refine ⟨fun ⟨hfeasStar, hopt⟩ ↦ ⟨hfeasStar, fun xPa p alpha beta hfeas halpha ↦ ?_⟩,
    fun ⟨hfeasStar, hopt⟩ ↦ ⟨hfeasStar, fun xPa p hfeas ↦ ?_⟩⟩
  · rw [f2ObjectiveNsic_optimalAlphaNsic_optimalBetaNsic hsigma
      (power_nonneg_of_feasible_nsic hfeasStar)]
    exact (f2ObjectiveNsic_le_sumRateNsic hsigma (power_nonneg_of_feasible_nsic hfeas)
      (fun m ↦ by linarith [halpha m]) beta).trans (hopt xPa p hfeas)
  · have hle := hopt xPa p (optimalAlphaNsic P xPa p)
      (optimalBetaNsic P xPa p (optimalAlphaNsic P xPa p))
      hfeas (fun m ↦ optimalAlphaNsic_nonneg hsigma (power_nonneg_of_feasible_nsic hfeas) m)
    rwa [f2ObjectiveNsic_optimalAlphaNsic_optimalBetaNsic hsigma
        (power_nonneg_of_feasible_nsic hfeas),
      f2ObjectiveNsic_optimalAlphaNsic_optimalBetaNsic hsigma
        (power_nonneg_of_feasible_nsic hfeasStar)] at hle
/-- Exact supremum value equality between $\mathcal{P}_2^{\mathrm{nsic}}$ over strict
$\alpha_m > 0$ and $\mathcal{P}_{\mathrm{nsic}}$. -/
theorem sSup_f2ObjectiveNsic_pos_eq_sSup_sumRateNsic (hP : AdmissiblePass P) :
    sSup {r : ℝ | ∃ xPa p alpha beta, IsFeasibleAllocation P xPa p ∧ (∀ m, 0 < alpha m) ∧
        r = f2ObjectiveNsic P xPa p alpha beta} =
      sSup {r : ℝ | ∃ xPa p, IsFeasibleAllocation P xPa p ∧ r = sumRateNsic P xPa p} := by
  let S2 : Set ℝ := {r : ℝ | ∃ xPa p alpha beta, IsFeasibleAllocation P xPa p ∧
    (∀ m, 0 < alpha m) ∧ r = f2ObjectiveNsic P xPa p alpha beta}
  let S1 : Set ℝ := {r : ℝ | ∃ xPa p alpha, IsFeasibleAllocation P xPa p ∧
    (∀ m, 0 < alpha m) ∧ r = f1ObjectiveNsic P xPa p alpha}
  let S0 : Set ℝ := {r : ℝ | ∃ xPa p, IsFeasibleAllocation P xPa p ∧ r = sumRateNsic P xPa p}
  obtain ⟨⟨x0, p0⟩, h0⟩ := nonempty_feasibleAllocation P hP.Dx_nonneg hP.Pmax_nonneg
  have hS1_ne : S1.Nonempty :=
    ⟨f1ObjectiveNsic P x0 p0 (fun _ ↦ 1), x0, p0, fun _ ↦ 1, h0, fun _ ↦ zero_lt_one, rfl⟩
  have hS0_bdd : BddAbove S0 := ⟨sumRateUpperBound P, fun _ ⟨x, q, h, hr⟩ ↦ hr ▸
    sumRateNsic_le_sumRateUpperBound P x ((isFeasibleAllocation_iff P x q).mp h).2 hP.hsigma hP.hd⟩
  have hS2_bdd : BddAbove S2 := ⟨sumRateUpperBound P, fun _ ⟨x, q, α, β, h, hα, hr⟩ ↦ hr ▸
    (f2ObjectiveNsic_le_sumRateNsic hP.hsigma (power_nonneg_of_feasible_nsic h)
      (fun m ↦ by linarith [hα m]) β).trans
      (sumRateNsic_le_sumRateUpperBound P x
        ((isFeasibleAllocation_iff P x q).mp h).2 hP.hsigma hP.hd)⟩
  have hsub : S1 ⊆ S2 := fun _ ⟨x, q, α, h, hα, hr⟩ ↦ ⟨x, q, α, optimalBetaNsic P x q α, h, hα,
    hr ▸ (f2ObjectiveNsic_optimalBetaNsic hP.hsigma (power_nonneg_of_feasible_nsic h)
      (fun m ↦ by linarith [hα m])).symm⟩
  refine le_antisymm (csSup_le (hS1_ne.mono hsub) fun _ ⟨x, q, α, β, h, hα, hr⟩ ↦ hr ▸
    (f2ObjectiveNsic_le_sumRateNsic hP.hsigma (power_nonneg_of_feasible_nsic h)
      (fun m ↦ by linarith [hα m]) β).trans (le_csSup hS0_bdd ⟨x, q, h, rfl⟩)) ?_
  rw [← sSup_f1ObjectiveNsic_pos_eq_sSup_sumRateNsic hP]
  exact csSup_le_csSup hS2_bdd hS1_ne hsub

end Lemma2Nsic

/-! ### Section 2: MMSE-nSIC PA Position Subproblem, Coordinate Derivative, & Algorithm 1 -/

/-- Objective function $f_1^{\mathrm{nsic}}(\bm{\Psi}^p)$ of the MMSE-nSIC PA position
subproblem. -/
noncomputable def f1PositionObjectiveNsic (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (xPa : Fin N → ℝ) : ℝ :=
  ∑ m : Fin M, (2 * Real.sqrt (1 + alpha m) *
        ((star (beta m) ⬝ᵥ effectiveChannel P xPa m) * (Real.sqrt (p m) : ℂ)).re -
      ∑ i : Fin M, p i * (star (beta m) ⬝ᵥ
          (rankOneChannel (effectiveChannel P xPa i)).mulVec (beta m)).re)
/-- Definitional unfolding of `f1PositionObjectiveNsic`. -/
theorem f1PositionObjectiveNsic_def (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (xPa : Fin N → ℝ) :
    f1PositionObjectiveNsic P p alpha beta xPa = ∑ m : Fin M, (2 * Real.sqrt (1 + alpha m) *
        ((star (beta m) ⬝ᵥ effectiveChannel P xPa m) * (Real.sqrt (p m) : ℂ)).re -
      ∑ i : Fin M, p i * (star (beta m) ⬝ᵥ
          (rankOneChannel (effectiveChannel P xPa i)).mulVec (beta m)).re) := by rfl
/-- Decomposition of $\mathcal{F}_2^{\mathrm{nsic}}$ into a $\bm{\Psi}^p$-independent constant
and `f1PositionObjectiveNsic`. -/
theorem f2ObjectiveNsic_eq_const_add_f1PositionObjectiveNsic (P : UplinkPass N M)
    (xPa : Fin N → ℝ) (p alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ) :
    f2ObjectiveNsic P xPa p alpha beta =
      ((∑ m : Fin M, Real.log (1 + alpha m)) - (∑ m : Fin M, alpha m) -
        P.sigma ^ 2 * ∑ m : Fin M, (star (beta m) ⬝ᵥ beta m).re) +
      f1PositionObjectiveNsic P p alpha beta xPa := by
  have hquad : ∀ m : Fin M,
      (star (beta m) ⬝ᵥ (fullCovarianceMatrix P xPa p).mulVec (beta m)).re =
        (∑ i : Fin M, p i * (star (beta m) ⬝ᵥ
            (rankOneChannel (effectiveChannel P xPa i)).mulVec (beta m)).re) +
        P.sigma ^ 2 * (star (beta m) ⬝ᵥ beta m).re := fun m ↦ by
    simp only [fullCovarianceMatrix_def, interferenceMatrix_def, Matrix.add_mulVec,
      Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_sum,
      dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp only [f2ObjectiveNsic_def, f2QuadTermNsic_def, f1PositionObjectiveNsic_def, hquad,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
/-- Equivalence of maximizing $\mathcal{F}_2^{\mathrm{nsic}}$ over feasible PA positions with
maximizing `f1PositionObjectiveNsic`. -/
theorem p3Nsic_subproblem_equivalence (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (xPaStar : Fin N → ℝ) :
    (IsFeasiblePosition P xPaStar ∧ ∀ xPa, IsFeasiblePosition P xPa →
        f2ObjectiveNsic P xPa p alpha beta ≤ f2ObjectiveNsic P xPaStar p alpha beta) ↔
    (IsFeasiblePosition P xPaStar ∧ ∀ xPa, IsFeasiblePosition P xPa →
        f1PositionObjectiveNsic P p alpha beta xPa ≤
          f1PositionObjectiveNsic P p alpha beta xPaStar) := by
  simp only [f2ObjectiveNsic_eq_const_add_f1PositionObjectiveNsic, add_le_add_iff_left]

/-- Componentwise expansion $f_2^{\mathrm{nsic}}(\bm{\Psi}^p)$ in terms of $C_{m,n}$. -/
noncomputable def f2PositionExpandedNsic (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (xPa : Fin N → ℝ) : ℝ :=
  ∑ m : Fin M, (2 * Real.sqrt (pathLossCoeff P) * Real.sqrt (1 + alpha m) * Real.sqrt (p m) *
        (∑ n : Fin N, star (beta m n) * unitChannel P xPa m n).re -
      ∑ i : Fin M, ∑ n : Fin N, ∑ n' : Fin N, pathLossCoeff P * p i *
        (star (beta m n) * beta m n' * unitChannel P xPa i n * star (unitChannel P xPa i n')).re)
/-- Definitional unfolding of `f2PositionExpandedNsic`. -/
theorem f2PositionExpandedNsic_def (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (xPa : Fin N → ℝ) :
    f2PositionExpandedNsic P p alpha beta xPa = ∑ m : Fin M, (2 * Real.sqrt (pathLossCoeff P) *
        Real.sqrt (1 + alpha m) * Real.sqrt (p m) *
        (∑ n : Fin N, star (beta m n) * unitChannel P xPa m n).re -
      ∑ i : Fin M, ∑ n : Fin N, ∑ n' : Fin N, pathLossCoeff P * p i *
        (star (beta m n) * beta m n' * unitChannel P xPa i n *
          star (unitChannel P xPa i n')).re) := by rfl
/-- Exact identity `f1PositionObjectiveNsic = f2PositionExpandedNsic`. -/
theorem f1PositionObjectiveNsic_eq_f2PositionExpandedNsic (P : UplinkPass N M)
    (p alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ) (xPa : Fin N → ℝ) :
    f1PositionObjectiveNsic P p alpha beta xPa = f2PositionExpandedNsic P p alpha beta xPa := by
  rw [f1PositionObjectiveNsic_def, f2PositionExpandedNsic_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; congr 1
  · have hlin : star (beta m) ⬝ᵥ effectiveChannel P xPa m = (Real.sqrt (pathLossCoeff P) : ℂ) *
          ∑ n : Fin N, star (beta m n) * unitChannel P xPa m n := by
      simp only [dotProduct, Pi.star_apply,
        effectiveChannel_eq_sqrt_pathLossCoeff_mul_unitChannel, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hlin]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
    ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmat : star (beta m) ⬝ᵥ (rankOneChannel (effectiveChannel P xPa i)).mulVec (beta m) =
        ((Real.sqrt (pathLossCoeff P) ^ 2 : ℝ) : ℂ) * ∑ n : Fin N, ∑ n' : Fin N,
            star (beta m n) * beta m n' *
              unitChannel P xPa i n * star (unitChannel P xPa i n') := by
      simp only [dotProduct, mulVec, rankOneChannel_apply, Pi.star_apply,
        effectiveChannel_eq_sqrt_pathLossCoeff_mul_unitChannel, star_mul', Complex.star_def,
        Complex.conj_ofReal, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun n' _ ↦ by push_cast; ring
    have hquad : (star (beta m) ⬝ᵥ (rankOneChannel (effectiveChannel P xPa i)).mulVec (beta m)).re =
        pathLossCoeff P * ∑ n : Fin N, ∑ n' : Fin N, (star (beta m n) * beta m n' *
            unitChannel P xPa i n * star (unitChannel P xPa i n')).re := by
      rw [hmat, Real.sq_sqrt (pathLossCoeff_nonneg P), Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
      congr 1; exact Finset.sum_congr rfl fun n _ ↦ Complex.re_sum _ _
    rw [hquad, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun n' _ ↦ by ring

private theorem hasDerivAt_unitChannel_coord_any_nsic (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (m : Fin M) (n n' : Fin N) (hd : 0 < P.d) :
    HasDerivAt (fun x : ℝ ↦ unitChannel P (Function.update xPa n x) m n')
      (if n' = n then unitChannelCoordDeriv P xPa m n else 0) (xPa n) := by
  by_cases h : n' = n
  · subst h; simpa using hasDerivAt_unitChannel_coord P xPa m n' hd
  · have hconst : (fun x : ℝ ↦ unitChannel P (Function.update xPa n x) m n') =
        fun _ : ℝ ↦ unitChannel P xPa m n' := by
      ext x; have hdist : userPaDist P (Function.update xPa n x) m n' = userPaDist P xPa m n' := by
        simp [userPaDist_eq_sqrt, h]
      simp [unitChannel_def, phaseShiftVec_apply, waveguidePhase_def, hdist, h]
    rw [hconst]; simp only [h, ↓reduceIte]; exact hasDerivAt_const (xPa n) _

/-- Exact partial derivative $\frac{\partial f_1^{\mathrm{nsic}}}{\partial x_n^p}$ with respect to
the $n$-th pinching-antenna coordinate $x_n^p$. -/
noncomputable def f1PositionCoordDerivNsic (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (xPa : Fin N → ℝ) (n : Fin N) : ℝ :=
  ∑ m : Fin M, (2 * Real.sqrt (pathLossCoeff P) * Real.sqrt (1 + alpha m) * Real.sqrt (p m) *
        (star (beta m n) * unitChannelCoordDeriv P xPa m n).re -
      ∑ i : Fin M, pathLossCoeff P * p i *
        ((∑ n' : Fin N, (star (beta m n) * beta m n' *
            unitChannelCoordDeriv P xPa i n * star (unitChannel P xPa i n')).re) +
          (∑ n' : Fin N, (star (beta m n') * beta m n *
            unitChannel P xPa i n' * star (unitChannelCoordDeriv P xPa i n)).re)))
/-- Definitional unfolding of `f1PositionCoordDerivNsic`. -/
theorem f1PositionCoordDerivNsic_def (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (xPa : Fin N → ℝ) (n : Fin N) :
    f1PositionCoordDerivNsic P p alpha beta xPa n = ∑ m : Fin M, (2 * Real.sqrt (pathLossCoeff P) *
        Real.sqrt (1 + alpha m) * Real.sqrt (p m) *
        (star (beta m n) * unitChannelCoordDeriv P xPa m n).re -
      ∑ i : Fin M, pathLossCoeff P * p i *
        ((∑ n' : Fin N, (star (beta m n) * beta m n' *
            unitChannelCoordDeriv P xPa i n * star (unitChannel P xPa i n')).re) +
          (∑ n' : Fin N, (star (beta m n') * beta m n *
            unitChannel P xPa i n' * star (unitChannelCoordDeriv P xPa i n)).re))) := by rfl
/-- Exact coordinate derivative of $x \mapsto f_1^{\mathrm{nsic}}(\mathrm{Function.update}\
xPa\ n\ x)$ at $x_n^p$ whenever $d > 0$. -/
theorem hasDerivAt_f1PositionObjectiveNsic_coord (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (xPa : Fin N → ℝ) (n : Fin N) (hd : 0 < P.d) :
    HasDerivAt (fun x ↦ f1PositionObjectiveNsic P p alpha beta (Function.update xPa n x))
      (f1PositionCoordDerivNsic P p alpha beta xPa n) (xPa n) := by
  have hfun : (fun x : ℝ ↦ f1PositionObjectiveNsic P p alpha beta (Function.update xPa n x)) =
      fun x : ℝ ↦ f2PositionExpandedNsic P p alpha beta (Function.update xPa n x) :=
    funext fun x ↦ f1PositionObjectiveNsic_eq_f2PositionExpandedNsic P p alpha beta _
  rw [hfun, f1PositionCoordDerivNsic_def]; simp only [f2PositionExpandedNsic_def]
  refine HasDerivAt.fun_sum fun m _ ↦ ?_
  have hsum : HasDerivAt
      (fun x : ℝ ↦ ∑ n' : Fin N, star (beta m n') * unitChannel P (Function.update xPa n x) m n')
      (star (beta m n) * unitChannelCoordDeriv P xPa m n) (xPa n) := by
    convert HasDerivAt.fun_sum (fun n' (_ : n' ∈ Finset.univ) ↦
      (hasDerivAt_unitChannel_coord_any_nsic P xPa m n n' hd).const_mul (star (beta m n'))) using 1
    simp [mul_ite]
  have hre : HasDerivAt (fun x : ℝ ↦
        (∑ n' : Fin N, star (beta m n') * unitChannel P (Function.update xPa n x) m n').re)
      (star (beta m n) * unitChannelCoordDeriv P xPa m n).re (xPa n) :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt (xPa n) hsum
  refine (hre.const_mul _).sub (HasDerivAt.fun_sum fun i _ ↦ ?_)
  have hinner (n1 n2 : Fin N) : HasDerivAt (fun x : ℝ ↦ pathLossCoeff P * p i *
        (star (beta m n1) * beta m n2 * unitChannel P (Function.update xPa n x) i n1 *
          star (unitChannel P (Function.update xPa n x) i n2)).re)
      (pathLossCoeff P * p i * ((if n1 = n then
            (star (beta m n) * beta m n2 * unitChannelCoordDeriv P xPa i n *
              star (unitChannel P xPa i n2)).re else 0) +
         (if n2 = n then (star (beta m n1) * beta m n * unitChannel P xPa i n1 *
              star (unitChannelCoordDeriv P xPa i n)).re else 0))) (xPa n) := by
    have h1 := (hasDerivAt_unitChannel_coord_any_nsic P xPa i n n1 hd).const_mul
      (star (beta m n1) * beta m n2)
    have h2 : HasDerivAt (fun x : ℝ ↦ star (unitChannel P (Function.update xPa n x) i n2))
        (star (if n2 = n then unitChannelCoordDeriv P xPa i n else 0)) (xPa n) :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (xPa n)
        (hasDerivAt_unitChannel_coord_any_nsic P xPa i n n2 hd)
    have hre' : HasDerivAt (fun x : ℝ ↦ (star (beta m n1) * beta m n2 *
          unitChannel P (Function.update xPa n x) i n1 *
          star (unitChannel P (Function.update xPa n x) i n2)).re) _ (xPa n) :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt (xPa n) (h1.mul h2)
    convert hre'.const_mul (pathLossCoeff P * p i) using 2
    by_cases hn1 : n1 = n <;> by_cases hn2 : n2 = n <;>
      simp [hn1, hn2, Function.update_eq_self]
  convert HasDerivAt.fun_sum (fun n1 (_ : n1 ∈ Finset.univ) ↦
    HasDerivAt.fun_sum (fun n2 (_ : n2 ∈ Finset.univ) ↦ hinner n1 n2)) using 1
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]; congr 1; congr 1
  · rw [Finset.sum_comm]; simp
  · simp

/-- Backtracking line-search coordinate update in Algorithm 1 for MMSE-nSIC PA positions. -/
noncomputable def gdCoordStepNsic (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (l0 lMin : ℝ) (numTrials : ℕ) (n : Fin N)
    (xPa : Fin N → ℝ) : Fin N → ℝ :=
  match numTrials with
  | 0 => xPa
  | k + 1 =>
    let xNew := xPa n + l0 * f1PositionCoordDerivNsic P p alpha beta xPa n
    let xPaNew := Function.update xPa n xNew
    if lMin ≤ l0 ∧ (-P.Dx ≤ xNew ∧ xNew ≤ P.Dx) ∧
        f1PositionObjectiveNsic P p alpha beta xPa <
          f1PositionObjectiveNsic P p alpha beta xPaNew then
      xPaNew
    else gdCoordStepNsic P p alpha beta (l0 / 3) lMin k n xPa
/-- Base case (`numTrials = 0`) of `gdCoordStepNsic`. -/
@[simp, grind =] theorem gdCoordStepNsic_zero (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (l0 lMin : ℝ) (n : Fin N) (xPa : Fin N → ℝ) :
    gdCoordStepNsic P p alpha beta l0 lMin 0 n xPa = xPa := by rfl
/-- Inductive step (`numTrials = k + 1`) of `gdCoordStepNsic`. -/
theorem gdCoordStepNsic_succ (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (l0 lMin : ℝ) (k : ℕ) (n : Fin N) (xPa : Fin N → ℝ) :
    gdCoordStepNsic P p alpha beta l0 lMin (k + 1) n xPa =
      let xNew := xPa n + l0 * f1PositionCoordDerivNsic P p alpha beta xPa n
      let xPaNew := Function.update xPa n xNew
      if lMin ≤ l0 ∧ (-P.Dx ≤ xNew ∧ xNew ≤ P.Dx) ∧
          f1PositionObjectiveNsic P p alpha beta xPa <
            f1PositionObjectiveNsic P p alpha beta xPaNew then
        xPaNew
      else gdCoordStepNsic P p alpha beta (l0 / 3) lMin k n xPa := by rfl
/-- Full $N$-waveguide sweep of Algorithm 1 for MMSE-nSIC PA positions. -/
noncomputable def gdPositionSweepNsic (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (l0 lMin : ℝ) (numTrials : ℕ) (xPa : Fin N → ℝ) : Fin N → ℝ :=
  Fin.foldl N (fun x n ↦ gdCoordStepNsic P p alpha beta l0 lMin numTrials n x) xPa
/-- Definitional unfolding of `gdPositionSweepNsic`. -/
theorem gdPositionSweepNsic_def (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (l0 lMin : ℝ) (numTrials : ℕ) (xPa : Fin N → ℝ) :
    gdPositionSweepNsic P p alpha beta l0 lMin numTrials xPa =
      Fin.foldl N (fun x n ↦ gdCoordStepNsic P p alpha beta l0 lMin numTrials n x) xPa := by rfl
/-- `T` outer iterations of Algorithm 1's `Repeat` loop for MMSE-nSIC PA positions. -/
noncomputable def gdPositionRunNsic (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (l0 lMin : ℝ) (numTrials T : ℕ) (xPa : Fin N → ℝ) : Fin N → ℝ :=
  (gdPositionSweepNsic P p alpha beta l0 lMin numTrials)^[T] xPa
/-- Definitional unfolding of `gdPositionRunNsic`. -/
theorem gdPositionRunNsic_def (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (l0 lMin : ℝ) (numTrials T : ℕ) (xPa : Fin N → ℝ) :
    gdPositionRunNsic P p alpha beta l0 lMin numTrials T xPa =
      (gdPositionSweepNsic P p alpha beta l0 lMin numTrials)^[T] xPa := by rfl
/-- Zero outer iterations of `gdPositionRunNsic` return the initial PA position vector. -/
@[simp, grind =] theorem gdPositionRunNsic_zero (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (l0 lMin : ℝ) (numTrials : ℕ) (xPa : Fin N → ℝ) :
    gdPositionRunNsic P p alpha beta l0 lMin numTrials 0 xPa = xPa := by rfl
/-- One additional outer iteration of `gdPositionRunNsic` applies `gdPositionSweepNsic`. -/
theorem gdPositionRunNsic_succ (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (l0 lMin : ℝ) (numTrials T : ℕ) (xPa : Fin N → ℝ) :
    gdPositionRunNsic P p alpha beta l0 lMin numTrials (T + 1) xPa =
      gdPositionSweepNsic P p alpha beta l0 lMin numTrials
        (gdPositionRunNsic P p alpha beta l0 lMin numTrials T xPa) :=
  Function.iterate_succ_apply' _ T xPa

/-- Every backtracking coordinate update in MMSE-nSIC Algorithm 1 preserves PA feasibility. -/
theorem isFeasiblePosition_gdCoordStepNsic (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (l0 lMin : ℝ) (numTrials : ℕ) (n : Fin N)
    {xPa : Fin N → ℝ} (hxPa : IsFeasiblePosition P xPa) :
    IsFeasiblePosition P (gdCoordStepNsic P p alpha beta l0 lMin numTrials n xPa) := by
  induction numTrials generalizing l0 with
  | zero => exact hxPa
  | succ k ih =>
    rw [gdCoordStepNsic_succ]; dsimp only; split_ifs with h
    · rw [isFeasiblePosition_iff] at hxPa ⊢; intro n'; by_cases hn' : n' = n
      · subst hn'; simp only [Function.update_self]; exact h.2.1
      · simp only [Function.update_of_ne hn']; exact hxPa n'
    · exact ih (l0 / 3)
/-- Every backtracking coordinate update monotonically increases or preserves
`f1PositionObjectiveNsic`. -/
theorem f1PositionObjectiveNsic_le_gdCoordStepNsic (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (l0 lMin : ℝ) (numTrials : ℕ) (n : Fin N) (xPa : Fin N → ℝ) :
    f1PositionObjectiveNsic P p alpha beta xPa ≤ f1PositionObjectiveNsic P p alpha beta
        (gdCoordStepNsic P p alpha beta l0 lMin numTrials n xPa) := by
  induction numTrials generalizing l0 with
  | zero => exact le_rfl
  | succ k ih =>
    rw [gdCoordStepNsic_succ]; dsimp only; split_ifs with h
    · exact h.2.2.le
    · exact ih (l0 / 3)
private theorem foldl_invariant_nsic {α : Type*} (Q : α → Prop) (k : ℕ) (step : α → Fin k → α)
    (hstep : ∀ x n, Q x → Q (step x n)) (x0 : α) (hx0 : Q x0) : Q (Fin.foldl k step x0) := by
  induction k generalizing x0 with
  | zero => simpa [Fin.foldl_zero] using hx0
  | succ k ih =>
    rw [Fin.foldl_succ]
    exact ih (fun x i ↦ step x i.succ) (fun x i hx ↦ hstep x i.succ hx) (step x0 0)
      (hstep x0 0 hx0)
/-- A full $N$-waveguide sweep of MMSE-nSIC Algorithm 1 preserves PA position feasibility. -/
theorem isFeasiblePosition_gdPositionSweepNsic (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (l0 lMin : ℝ) (numTrials : ℕ)
    {xPa : Fin N → ℝ} (hxPa : IsFeasiblePosition P xPa) :
    IsFeasiblePosition P (gdPositionSweepNsic P p alpha beta l0 lMin numTrials xPa) := by
  rw [gdPositionSweepNsic_def]
  exact foldl_invariant_nsic (IsFeasiblePosition P) N
    (fun x n ↦ gdCoordStepNsic P p alpha beta l0 lMin numTrials n x)
    (fun _ n hx ↦ isFeasiblePosition_gdCoordStepNsic P p alpha beta l0 lMin numTrials n hx)
    xPa hxPa
/-- A full $N$-waveguide sweep monotonically increases or preserves `f1PositionObjectiveNsic`. -/
theorem f1PositionObjectiveNsic_le_gdPositionSweepNsic (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (l0 lMin : ℝ) (numTrials : ℕ) (xPa : Fin N → ℝ) :
    f1PositionObjectiveNsic P p alpha beta xPa ≤ f1PositionObjectiveNsic P p alpha beta
        (gdPositionSweepNsic P p alpha beta l0 lMin numTrials xPa) := by
  rw [gdPositionSweepNsic_def]
  refine foldl_invariant_nsic (fun x ↦ f1PositionObjectiveNsic P p alpha beta xPa ≤
    f1PositionObjectiveNsic P p alpha beta x) N
    (fun x n ↦ gdCoordStepNsic P p alpha beta l0 lMin numTrials n x) ?_ xPa le_rfl
  intro x n hle
  exact hle.trans (f1PositionObjectiveNsic_le_gdCoordStepNsic P p alpha beta l0 lMin numTrials n x)
/-- A full $N$-waveguide sweep monotonically increases or preserves `f2ObjectiveNsic`. -/
theorem f2ObjectiveNsic_le_gdPositionSweepNsic (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (l0 lMin : ℝ) (numTrials : ℕ) (xPa : Fin N → ℝ) :
    f2ObjectiveNsic P xPa p alpha beta ≤ f2ObjectiveNsic P
        (gdPositionSweepNsic P p alpha beta l0 lMin numTrials xPa) p alpha beta := by
  rw [f2ObjectiveNsic_eq_const_add_f1PositionObjectiveNsic P xPa,
    f2ObjectiveNsic_eq_const_add_f1PositionObjectiveNsic P (gdPositionSweepNsic _ _ _ _ _ _ _ _)]
  gcongr; exact f1PositionObjectiveNsic_le_gdPositionSweepNsic P p alpha beta l0 lMin numTrials xPa
/-- `T` outer iterations of MMSE-nSIC Algorithm 1 preserve PA position feasibility. -/
theorem isFeasiblePosition_gdPositionRunNsic (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (l0 lMin : ℝ) (numTrials T : ℕ)
    {xPa : Fin N → ℝ} (hxPa : IsFeasiblePosition P xPa) :
    IsFeasiblePosition P (gdPositionRunNsic P p alpha beta l0 lMin numTrials T xPa) := by
  induction T with
  | zero => exact hxPa
  | succ T ih =>
    rw [gdPositionRunNsic_succ]
    exact isFeasiblePosition_gdPositionSweepNsic P p alpha beta l0 lMin numTrials ih
/-- `T` outer iterations of MMSE-nSIC Algorithm 1 monotonically increase or preserve
`f1PositionObjectiveNsic`. -/
theorem f1PositionObjectiveNsic_le_gdPositionRunNsic (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (l0 lMin : ℝ) (numTrials T : ℕ) (xPa : Fin N → ℝ) :
    f1PositionObjectiveNsic P p alpha beta xPa ≤ f1PositionObjectiveNsic P p alpha beta
        (gdPositionRunNsic P p alpha beta l0 lMin numTrials T xPa) := by
  induction T with
  | zero => exact le_rfl
  | succ T ih =>
    rw [gdPositionRunNsic_succ]
    exact ih.trans
      (f1PositionObjectiveNsic_le_gdPositionSweepNsic P p alpha beta l0 lMin numTrials _)
/-- `T` outer iterations of MMSE-nSIC Algorithm 1 monotonically increase or preserve
`f2ObjectiveNsic`. -/
theorem f2ObjectiveNsic_le_gdPositionRunNsic (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (l0 lMin : ℝ) (numTrials T : ℕ) (xPa : Fin N → ℝ) :
    f2ObjectiveNsic P xPa p alpha beta ≤ f2ObjectiveNsic P
        (gdPositionRunNsic P p alpha beta l0 lMin numTrials T xPa) p alpha beta := by
  rw [f2ObjectiveNsic_eq_const_add_f1PositionObjectiveNsic P xPa,
    f2ObjectiveNsic_eq_const_add_f1PositionObjectiveNsic P (gdPositionRunNsic _ _ _ _ _ _ _ _ _)]
  gcongr; exact f1PositionObjectiveNsic_le_gdPositionRunNsic P p alpha beta l0 lMin numTrials T xPa

/-! ### Section 3: MMSE-nSIC Power Subproblem & Algorithm 2 BCD Convergence -/

/-- Quadratic power coefficient $B_m^{\mathrm{nsic}} =
\sum_{i=1}^M \|\bm{\beta}_i^{\mathsf{H}}\mathbf{g}_m\|^2$ under MMSE-nSIC. -/
noncomputable def powerCoeffBNsic (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (beta : Fin M → Fin N → ℂ) (m : Fin M) : ℝ :=
  ∑ i : Fin M, ‖star (beta i) ⬝ᵥ effectiveChannel P xPa m‖ ^ 2
/-- Definitional unfolding of `powerCoeffBNsic`. -/
theorem powerCoeffBNsic_def (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (beta : Fin M → Fin N → ℂ) (m : Fin M) : powerCoeffBNsic P xPa beta m =
      ∑ i : Fin M, ‖star (beta i) ⬝ᵥ effectiveChannel P xPa m‖ ^ 2 := by rfl
/-- The MMSE-nSIC quadratic power coefficient $B_m^{\mathrm{nsic}}$ is always nonnegative. -/
theorem powerCoeffBNsic_nonneg (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (beta : Fin M → Fin N → ℂ) (m : Fin M) : 0 ≤ powerCoeffBNsic P xPa beta m :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- The $i = m$ term $\|\bm{\beta}_m^{\mathsf{H}}\mathbf{g}_m\|^2$ is bounded above by
$B_m^{\mathrm{nsic}}$. -/
theorem norm_sq_le_powerCoeffBNsic (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (beta : Fin M → Fin N → ℂ) (m : Fin M) :
    ‖star (beta m) ⬝ᵥ effectiveChannel P xPa m‖ ^ 2 ≤ powerCoeffBNsic P xPa beta m :=
  Finset.single_le_sum (f := fun i : Fin M ↦ ‖star (beta i) ⬝ᵥ effectiveChannel P xPa m‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ m)

/-- Total MMSE-nSIC power subproblem objective $f_3^{\mathrm{nsic}}(\mathbf{P})$. -/
noncomputable def f3PowerObjectiveNsic (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ) (p : Fin M → ℝ) : ℝ :=
  ∑ m : Fin M, (p m * powerCoeffBNsic P xPa beta m -
    2 * (Real.sqrt (1 + alpha m) * (star (beta m) ⬝ᵥ effectiveChannel P xPa m).re) *
      Real.sqrt (p m))
/-- Definitional unfolding of `f3PowerObjectiveNsic`. -/
theorem f3PowerObjectiveNsic_def (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ) (p : Fin M → ℝ) :
    f3PowerObjectiveNsic P xPa alpha beta p = ∑ m : Fin M, (p m * powerCoeffBNsic P xPa beta m -
      2 * (Real.sqrt (1 + alpha m) * (star (beta m) ⬝ᵥ effectiveChannel P xPa m).re) *
        Real.sqrt (p m)) := by rfl
/-- Separable decomposition of $\mathcal{F}_2^{\mathrm{nsic}}$ with respect to user powers. -/
theorem f2ObjectiveNsic_eq_const_sub_f3PowerObjectiveNsic (P : UplinkPass N M)
    (xPa : Fin N → ℝ) (p alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ) :
    f2ObjectiveNsic P xPa p alpha beta =
      ((∑ m : Fin M, Real.log (1 + alpha m)) - (∑ m : Fin M, alpha m) -
        P.sigma ^ 2 * ∑ m : Fin M, (star (beta m) ⬝ᵥ beta m).re) -
      f3PowerObjectiveNsic P xPa alpha beta p := by
  rw [f2ObjectiveNsic_eq_const_add_f1PositionObjectiveNsic, f1PositionObjectiveNsic_def,
    f3PowerObjectiveNsic_def]
  have hlin (m : Fin M) : 2 * Real.sqrt (1 + alpha m) *
        ((star (beta m) ⬝ᵥ effectiveChannel P xPa m) * (Real.sqrt (p m) : ℂ)).re =
      2 * (Real.sqrt (1 + alpha m) * (star (beta m) ⬝ᵥ effectiveChannel P xPa m).re) *
        Real.sqrt (p m) := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; ring
  have hquad_term (m i : Fin M) :
      (star (beta m) ⬝ᵥ (rankOneChannel (effectiveChannel P xPa i)).mulVec (beta m)).re =
        ‖star (beta m) ⬝ᵥ effectiveChannel P xPa i‖ ^ 2 := by
    rw [re_star_dotProduct_rankOneChannel_mulVec,
      ← norm_star (star (effectiveChannel P xPa i) ⬝ᵥ _), star_dotProduct, star_star]
  have hswap : (∑ m : Fin M, ∑ i : Fin M, p i * ‖star (beta m) ⬝ᵥ effectiveChannel P xPa i‖ ^ 2) =
      ∑ m : Fin M, p m * powerCoeffBNsic P xPa beta m := by
    simp only [powerCoeffBNsic_def, Finset.mul_sum]; exact Finset.sum_comm
  simp only [hlin, hquad_term, Finset.sum_sub_distrib, hswap]; ring

/-- Guarded closed-form optimal transmit power $p_m^{\dagger,\mathrm{nsic}}$ under MMSE-nSIC. -/
noncomputable def optimalPowerNsic (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ) (m : Fin M) : ℝ :=
  if powerCoeffBNsic P xPa beta m = 0 then 0
  else min P.Pmax
    ((max 0 (Real.sqrt (1 + alpha m) * (star (beta m) ⬝ᵥ effectiveChannel P xPa m).re)) ^ 2 /
      (powerCoeffBNsic P xPa beta m) ^ 2)
/-- Definitional unfolding of `optimalPowerNsic`. -/
theorem optimalPowerNsic_def (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ) (m : Fin M) :
    optimalPowerNsic P xPa alpha beta m = if powerCoeffBNsic P xPa beta m = 0 then 0
      else min P.Pmax ((max 0 (Real.sqrt (1 + alpha m) *
        (star (beta m) ⬝ᵥ effectiveChannel P xPa m).re)) ^ 2 /
        (powerCoeffBNsic P xPa beta m) ^ 2) := by rfl
/-- When $B_m^{\mathrm{nsic}} > 0$ and
$0 \le \sqrt{1+\alpha_m}\Re(\bm{\beta}_m^{\mathsf{H}}\mathbf{g}_m)$, `optimalPowerNsic` equals
the literal Eq. (15) closed-form power allocation. -/
theorem optimalPowerNsic_eq_eq15 (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ) (m : Fin M)
    (hB : 0 < powerCoeffBNsic P xPa beta m)
    (ha : 0 ≤ Real.sqrt (1 + alpha m) * (star (beta m) ⬝ᵥ effectiveChannel P xPa m).re) :
    optimalPowerNsic P xPa alpha beta m = min P.Pmax ((Real.sqrt (1 + alpha m) *
        (star (beta m) ⬝ᵥ effectiveChannel P xPa m).re) ^ 2 /
        (powerCoeffBNsic P xPa beta m) ^ 2) := by
  rw [optimalPowerNsic_def]; split_ifs with h
  · exact (hB.ne' h).elim
  · rw [max_eq_right ha]
/-- Feasibility of `optimalPowerNsic` whenever $P_{\max} \ge 0$. -/
theorem isFeasiblePower_optimalPowerNsic (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ) (hPmax : 0 ≤ P.Pmax) :
    IsFeasiblePower P (optimalPowerNsic P xPa alpha beta) := by
  rw [isFeasiblePower_iff]; intro m; rw [optimalPowerNsic_def]; split_ifs
  · exact ⟨le_rfl, hPmax⟩
  · simp only [le_min_iff, min_le_iff]
    exact ⟨⟨hPmax, div_nonneg (sq_nonneg _) (sq_nonneg _)⟩, Or.inl le_rfl⟩

private lemma sqrt_optimalPowerNsic_eq_boxQuadMax (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ) (m : Fin M) :
    Real.sqrt (optimalPowerNsic P xPa alpha beta m) =
      Optimization.FractionalProgramming.boxQuadMax (powerCoeffBNsic P xPa beta m)
        (Real.sqrt (1 + alpha m) * (star (beta m) ⬝ᵥ effectiveChannel P xPa m).re)
        (Real.sqrt P.Pmax) := by
  have hu : 0 ≤ Real.sqrt P.Pmax := Real.sqrt_nonneg P.Pmax
  rw [optimalPowerNsic_def]; split_ifs with ha0
  · have hnorm_le := norm_sq_le_powerCoeffBNsic P xPa beta m; rw [ha0] at hnorm_le
    have hnorm0 : ‖star (beta m) ⬝ᵥ effectiveChannel P xPa m‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hnorm_le (sq_nonneg _))
    have hb0 : Real.sqrt (1 + alpha m) * (star (beta m) ⬝ᵥ effectiveChannel P xPa m).re = 0 := by
      simp [norm_eq_zero.mp hnorm0]
    rw [ha0, hb0, Optimization.FractionalProgramming.boxQuadMax_zero_zero hu, Real.sqrt_zero]
  · have ha_pos : 0 < powerCoeffBNsic P xPa beta m :=
      lt_of_le_of_ne (powerCoeffBNsic_nonneg P xPa beta m) (Ne.symm ha0)
    rw [Optimization.FractionalProgramming.boxQuadMax_def]
    let b : ℝ := Real.sqrt (1 + alpha m) * (star (beta m) ⬝ᵥ effectiveChannel P xPa m).re
    let r : ℝ := max 0 (b / powerCoeffBNsic P xPa beta m)
    have hr : 0 ≤ r := le_max_left 0 _
    have hmax_div : (max 0 b) / powerCoeffBNsic P xPa beta m = r := by
      rcases le_total 0 b with hb | hb
      · rw [max_eq_right hb]; exact (max_eq_right (div_nonneg hb ha_pos.le)).symm
      · rw [max_eq_left hb, zero_div]
        exact (max_eq_left (div_nonpos_of_nonpos_of_nonneg hb ha_pos.le)).symm
    have hpow : (max 0 b) ^ 2 / (powerCoeffBNsic P xPa beta m) ^ 2 = r ^ 2 := by
      rw [← div_pow, hmax_div]
    change Real.sqrt (min P.Pmax ((max 0 b) ^ 2 / (powerCoeffBNsic P xPa beta m) ^ 2)) =
      min (Real.sqrt P.Pmax) r
    rw [hpow]; rcases le_total P.Pmax (r ^ 2) with hle | hle
    · rw [min_eq_left hle, min_eq_left ((Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq hr))]
    · rw [min_eq_right hle, min_eq_right ((Real.sqrt_sq hr).symm.trans_le (Real.sqrt_le_sqrt hle)),
        Real.sqrt_sq hr]

/-- Global optimality of `optimalPowerNsic` over all feasible power allocations
`IsFeasiblePower P p` and ALL receive combiners `beta`, proved via
`Optimization.FractionalProgramming.isMaxOn_boxQuadMax_of_nonneg`. -/
theorem le_f2ObjectiveNsic_optimalPowerNsic (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ) {p : Fin M → ℝ} (hp : IsFeasiblePower P p) :
    f2ObjectiveNsic P xPa p alpha beta ≤
      f2ObjectiveNsic P xPa (optimalPowerNsic P xPa alpha beta) alpha beta := by
  by_cases hM : M = 0
  · subst hM
    rw [f2ObjectiveNsic_eq_const_sub_f3PowerObjectiveNsic P xPa p,
      f2ObjectiveNsic_eq_const_sub_f3PowerObjectiveNsic P xPa (optimalPowerNsic P xPa alpha beta),
      f3PowerObjectiveNsic_def, f3PowerObjectiveNsic_def]
    simp
  · have hm0 : Fin M := ⟨0, Nat.pos_of_ne_zero hM⟩
    have hPmax : 0 ≤ P.Pmax := (hp.nonneg hm0).trans (hp.le_Pmax hm0)
    have hu : 0 ≤ Real.sqrt P.Pmax := Real.sqrt_nonneg P.Pmax
    have hpStar := isFeasiblePower_optimalPowerNsic P xPa alpha beta hPmax
    have hterm : ∀ m : Fin M,
        2 * (Real.sqrt (1 + alpha m) * (star (beta m) ⬝ᵥ effectiveChannel P xPa m).re) *
            Real.sqrt (p m) - p m * powerCoeffBNsic P xPa beta m ≤
        2 * (Real.sqrt (1 + alpha m) * (star (beta m) ⬝ᵥ effectiveChannel P xPa m).re) *
            Real.sqrt (optimalPowerNsic P xPa alpha beta m) -
          optimalPowerNsic P xPa alpha beta m * powerCoeffBNsic P xPa beta m := by
      intro m
      have hab : 0 < powerCoeffBNsic P xPa beta m ∨ (powerCoeffBNsic P xPa beta m = 0 ∧
          Real.sqrt (1 + alpha m) * (star (beta m) ⬝ᵥ effectiveChannel P xPa m).re = 0) := by
        rcases eq_or_lt_of_le (powerCoeffBNsic_nonneg P xPa beta m) with ha0 | ha_pos
        · refine Or.inr ⟨ha0.symm, ?_⟩
          have hnorm_le := norm_sq_le_powerCoeffBNsic P xPa beta m; rw [← ha0] at hnorm_le
          have hnorm0 : ‖star (beta m) ⬝ᵥ effectiveChannel P xPa m‖ = 0 :=
            sq_eq_zero_iff.mp (le_antisymm hnorm_le (sq_nonneg _))
          simp [norm_eq_zero.mp hnorm0]
        · exact Or.inl ha_pos
      have hmax := Optimization.FractionalProgramming.isMaxOn_boxQuadMax_of_nonneg hab hu
      have hle := hmax ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt (hp.le_Pmax m)⟩
      dsimp only [Set.mem_ofPred_eq] at hle
      rw [← sqrt_optimalPowerNsic_eq_boxQuadMax P xPa alpha beta m,
        Real.sq_sqrt (hp.nonneg m), Real.sq_sqrt (hpStar.nonneg m)] at hle
      linarith
    rw [f2ObjectiveNsic_eq_const_sub_f3PowerObjectiveNsic P xPa p,
      f2ObjectiveNsic_eq_const_sub_f3PowerObjectiveNsic P xPa (optimalPowerNsic P xPa alpha beta),
      f3PowerObjectiveNsic_def, f3PowerObjectiveNsic_def]
    linarith [Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ show
      optimalPowerNsic P xPa alpha beta m * powerCoeffBNsic P xPa beta m - 2 * (Real.sqrt
        (1 + alpha m) * (star (beta m) ⬝ᵥ effectiveChannel P xPa m).re) * Real.sqrt
        (optimalPowerNsic P xPa alpha beta m) ≤ p m * powerCoeffBNsic P xPa beta m - 2 * (Real.sqrt
        (1 + alpha m) * (star (beta m) ⬝ᵥ effectiveChannel P xPa m).re) * Real.sqrt (p m) by
      linarith [hterm m]]

/-- One full iteration of Algorithm 2 for solving $\mathcal{P}_{\mathrm{nsic}}$ in Section III-B
order: (1) update $\bm{\alpha}, \bm{\beta}$, (2) update PA positions via `gdPositionRunNsic`,
(3) update user transmit powers via `optimalPowerNsic`. -/
noncomputable def bcdStepNsic (P : UplinkPass N M) (l0 lMin : ℝ) (numTrials gdIters : ℕ)
    (cfg : (Fin N → ℝ) × (Fin M → ℝ)) : (Fin N → ℝ) × (Fin M → ℝ) :=
  let xPa := cfg.1; let p := cfg.2
  let alpha := optimalAlphaNsic P xPa p; let beta := optimalBetaNsic P xPa p alpha
  let xPaNext := gdPositionRunNsic P p alpha beta l0 lMin numTrials gdIters xPa
  (xPaNext, optimalPowerNsic P xPaNext alpha beta)
/-- Definitional unfolding of `bcdStepNsic`. -/
theorem bcdStepNsic_def (P : UplinkPass N M) (l0 lMin : ℝ) (numTrials gdIters : ℕ)
    (cfg : (Fin N → ℝ) × (Fin M → ℝ)) : bcdStepNsic P l0 lMin numTrials gdIters cfg =
      let xPa := cfg.1; let p := cfg.2
      let alpha := optimalAlphaNsic P xPa p; let beta := optimalBetaNsic P xPa p alpha
      let xPaNext := gdPositionRunNsic P p alpha beta l0 lMin numTrials gdIters xPa
      (xPaNext, optimalPowerNsic P xPaNext alpha beta) := by rfl
/-- Sequence of iterates generated by Algorithm 2 for $\mathcal{P}_{\mathrm{nsic}}$. -/
noncomputable def bcdTrajectoryNsic (P : UplinkPass N M) (l0 lMin : ℝ)
    (numTrials gdIters : ℕ) (xPa0 : Fin N → ℝ) (p0 : Fin M → ℝ) :
    ℕ → (Fin N → ℝ) × (Fin M → ℝ)
  | 0 => (xPa0, p0)
  | j + 1 => bcdStepNsic P l0 lMin numTrials gdIters
      (bcdTrajectoryNsic P l0 lMin numTrials gdIters xPa0 p0 j)
/-- Base case (`j = 0`) of `bcdTrajectoryNsic`. -/
@[simp, grind =] theorem bcdTrajectoryNsic_zero (P : UplinkPass N M) (l0 lMin : ℝ)
    (numTrials gdIters : ℕ) (xPa0 : Fin N → ℝ) (p0 : Fin M → ℝ) :
    bcdTrajectoryNsic P l0 lMin numTrials gdIters xPa0 p0 0 = (xPa0, p0) := by rfl
/-- Inductive step (`j + 1`) of `bcdTrajectoryNsic`. -/
theorem bcdTrajectoryNsic_succ (P : UplinkPass N M) (l0 lMin : ℝ) (numTrials gdIters : ℕ)
    (xPa0 : Fin N → ℝ) (p0 : Fin M → ℝ) (j : ℕ) :
    bcdTrajectoryNsic P l0 lMin numTrials gdIters xPa0 p0 (j + 1) =
      bcdStepNsic P l0 lMin numTrials gdIters
        (bcdTrajectoryNsic P l0 lMin numTrials gdIters xPa0 p0 j) := by rfl

/-- One iteration of MMSE-nSIC Algorithm 2 preserves joint feasibility `IsFeasibleAllocation P`. -/
theorem isFeasibleAllocation_bcdStepNsic (P : UplinkPass N M) (l0 lMin : ℝ)
    (numTrials gdIters : ℕ) {cfg : (Fin N → ℝ) × (Fin M → ℝ)}
    (hcfg : IsFeasibleAllocation P cfg.1 cfg.2) (hPmax : 0 ≤ P.Pmax) :
    IsFeasibleAllocation P (bcdStepNsic P l0 lMin numTrials gdIters cfg).1
      (bcdStepNsic P l0 lMin numTrials gdIters cfg).2 := by
  rcases (isFeasibleAllocation_iff P _ _).mp hcfg with ⟨hx, _⟩
  rw [bcdStepNsic_def]; dsimp only
  exact (isFeasibleAllocation_iff P _ _).mpr
    ⟨isFeasiblePosition_gdPositionRunNsic P _ _ _ l0 lMin numTrials gdIters hx,
      isFeasiblePower_optimalPowerNsic P _ _ _ hPmax⟩
/-- Every iterate of MMSE-nSIC Algorithm 2 is jointly feasible (`IsFeasibleAllocation P`). -/
theorem isFeasibleAllocation_bcdTrajectoryNsic (P : UplinkPass N M) (l0 lMin : ℝ)
    (numTrials gdIters : ℕ) {xPa0 : Fin N → ℝ} {p0 : Fin M → ℝ}
    (h0 : IsFeasibleAllocation P xPa0 p0) (hPmax : 0 ≤ P.Pmax) (j : ℕ) :
    IsFeasibleAllocation P (bcdTrajectoryNsic P l0 lMin numTrials gdIters xPa0 p0 j).1
      (bcdTrajectoryNsic P l0 lMin numTrials gdIters xPa0 p0 j).2 := by
  induction j with
  | zero => exact h0
  | succ j ih =>
    rw [bcdTrajectoryNsic_succ]
    exact isFeasibleAllocation_bcdStepNsic P l0 lMin numTrials gdIters ih hPmax
/-- Exact monotone ascent chain for one iteration of MMSE-nSIC Algorithm 2. -/
theorem bcd_convergence_chain_nsic (P : UplinkPass N M) (l0 lMin : ℝ)
    (numTrials gdIters : ℕ) {cfg : (Fin N → ℝ) × (Fin M → ℝ)}
    (hsigma : 0 < P.sigma) (hPmax : 0 ≤ P.Pmax)
    (hcfg : IsFeasibleAllocation P cfg.1 cfg.2) :
    let xPa := cfg.1; let p := cfg.2
    let alpha := optimalAlphaNsic P xPa p; let beta := optimalBetaNsic P xPa p alpha
    let next := bcdStepNsic P l0 lMin numTrials gdIters cfg
    let xPaNext := next.1; let pNext := next.2
    let alphaNext := optimalAlphaNsic P xPaNext pNext
    let betaNext := optimalBetaNsic P xPaNext pNext alphaNext
    sumRateNsic P xPa p = f2ObjectiveNsic P xPa p alpha beta ∧
      f2ObjectiveNsic P xPa p alpha beta ≤ f2ObjectiveNsic P xPaNext pNext alpha beta ∧
      f2ObjectiveNsic P xPaNext pNext alpha beta ≤
        f2ObjectiveNsic P xPaNext pNext alphaNext betaNext ∧
      f2ObjectiveNsic P xPaNext pNext alphaNext betaNext = sumRateNsic P xPaNext pNext := by
  intro xPa p alpha beta next xPaNext pNext alphaNext betaNext
  have hp := ((isFeasibleAllocation_iff P _ _).mp hcfg).2
  have hnext := isFeasibleAllocation_bcdStepNsic P l0 lMin numTrials gdIters hcfg hPmax
  have hpNext := ((isFeasibleAllocation_iff P _ _).mp hnext).2
  have heq1 : sumRateNsic P xPa p = f2ObjectiveNsic P xPa p alpha beta :=
    (f2ObjectiveNsic_optimalAlphaNsic_optimalBetaNsic hsigma hp.nonneg).symm
  have hle_x : f2ObjectiveNsic P xPa p alpha beta ≤ f2ObjectiveNsic P xPaNext p alpha beta :=
    f2ObjectiveNsic_le_gdPositionRunNsic P p alpha beta l0 lMin numTrials gdIters xPa
  have hle_p : f2ObjectiveNsic P xPaNext p alpha beta ≤
    f2ObjectiveNsic P xPaNext pNext alpha beta :=
    le_f2ObjectiveNsic_optimalPowerNsic P xPaNext alpha beta hp
  have heq2 : f2ObjectiveNsic P xPaNext pNext alphaNext betaNext = sumRateNsic P xPaNext pNext :=
    f2ObjectiveNsic_optimalAlphaNsic_optimalBetaNsic hsigma hpNext.nonneg
  have hle_ab : f2ObjectiveNsic P xPaNext pNext alpha beta ≤
      f2ObjectiveNsic P xPaNext pNext alphaNext betaNext := by
    rw [heq2]; exact f2ObjectiveNsic_le_sumRateNsic hsigma hpNext.nonneg
      (fun m ↦ by linarith [optimalAlphaNsic_nonneg (xPa := xPa) hsigma hp.nonneg m]) beta
  exact ⟨heq1, hle_x.trans hle_p, hle_ab, heq2⟩
/-- One iteration of MMSE-nSIC Algorithm 2 monotonically increases or preserves
$\mathcal{R}_{\mathrm{nsic}}$. -/
theorem sumRateNsic_le_bcdStepNsic (P : UplinkPass N M) (l0 lMin : ℝ)
    (numTrials gdIters : ℕ) {cfg : (Fin N → ℝ) × (Fin M → ℝ)}
    (hsigma : 0 < P.sigma) (hPmax : 0 ≤ P.Pmax)
    (hcfg : IsFeasibleAllocation P cfg.1 cfg.2) :
    sumRateNsic P cfg.1 cfg.2 ≤ sumRateNsic P (bcdStepNsic P l0 lMin numTrials gdIters cfg).1
        (bcdStepNsic P l0 lMin numTrials gdIters cfg).2 := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    bcd_convergence_chain_nsic P l0 lMin numTrials gdIters hsigma hPmax hcfg
  linarith
/-- The MMSE-nSIC sum-rate sequence generated by Algorithm 2 is monotonically non-decreasing. -/
theorem bcdTrajectoryNsic_sumRateNsic_monotone (P : UplinkPass N M) (l0 lMin : ℝ)
    (numTrials gdIters : ℕ) {xPa0 : Fin N → ℝ} {p0 : Fin M → ℝ}
    (hsigma : 0 < P.sigma) (hPmax : 0 ≤ P.Pmax) (h0 : IsFeasibleAllocation P xPa0 p0) :
    Monotone (fun j ↦ sumRateNsic P
      (bcdTrajectoryNsic P l0 lMin numTrials gdIters xPa0 p0 j).1
      (bcdTrajectoryNsic P l0 lMin numTrials gdIters xPa0 p0 j).2) :=
  monotone_nat_of_le_succ fun j ↦
    sumRateNsic_le_bcdStepNsic P l0 lMin numTrials gdIters hsigma hPmax
      (isFeasibleAllocation_bcdTrajectoryNsic P l0 lMin numTrials gdIters h0 hPmax j)
/-- Convergence theorem for Algorithm 2 under MMSE-nSIC (Section III-B): the sum-rate sequence
is monotone non-decreasing, bounded above by `sumRateUpperBound P`, and converges to a finite
limit $R_{\mathrm{nsic}}^\star \in \mathbb{R}$. -/
theorem bcdTrajectoryNsic_sumRateNsic_converges (P : UplinkPass N M) (l0 lMin : ℝ)
    (numTrials gdIters : ℕ) {xPa0 : Fin N → ℝ} {p0 : Fin M → ℝ}
    (hsigma : 0 < P.sigma) (hd : 0 < P.d) (hPmax : 0 ≤ P.Pmax)
    (h0 : IsFeasibleAllocation P xPa0 p0) :
    ∃ RStar : ℝ, Filter.Tendsto (fun j ↦ sumRateNsic P
        (bcdTrajectoryNsic P l0 lMin numTrials gdIters xPa0 p0 j).1
        (bcdTrajectoryNsic P l0 lMin numTrials gdIters xPa0 p0 j).2)
        Filter.atTop (nhds RStar) := by
  let rSeq : ℕ → ℝ := fun j ↦ sumRateNsic P
    (bcdTrajectoryNsic P l0 lMin numTrials gdIters xPa0 p0 j).1
    (bcdTrajectoryNsic P l0 lMin numTrials gdIters xPa0 p0 j).2
  have hmono : Monotone rSeq :=
    bcdTrajectoryNsic_sumRateNsic_monotone P l0 lMin numTrials gdIters hsigma hPmax h0
  have hbdd : BddAbove (Set.range rSeq) := by
    refine ⟨sumRateUpperBound P, ?_⟩; rintro _ ⟨j, rfl⟩
    exact sumRateNsic_le_sumRateUpperBound P _
      ((isFeasibleAllocation_iff P _ _).mp
        (isFeasibleAllocation_bcdTrajectoryNsic P l0 lMin numTrials gdIters h0 hPmax j)).2
      hsigma hd
  exact ⟨⨆ j, rSeq j, tendsto_atTop_ciSup hmono hbdd⟩

/-- Unconditional intended-domain non-vacuity witness on the Section IV benchmark `simulationPass`
($N = 4, M = 4$). -/
theorem simulationPass_bcdNsic_nonvacuity :
    let xPa0 : Fin 4 → ℝ := conventionalX 4
    let p0 : Fin 4 → ℝ := fun _ ↦ simulationPass.Pmax
    let alpha0 := optimalAlphaNsic simulationPass xPa0 p0
    let beta0 := optimalBetaNsic simulationPass xPa0 p0 alpha0
    let traj := bcdTrajectoryNsic simulationPass 1 (1 / 9) 3 1 xPa0 p0
    IsFeasibleAllocation simulationPass xPa0 p0 ∧
      (∀ m, 0 < optimalAlphaNsic simulationPass xPa0 p0 m) ∧
      (∀ m, 0 < powerCoeffBNsic simulationPass xPa0 beta0 m) ∧
      (∀ j, IsFeasibleAllocation simulationPass (traj j).1 (traj j).2) ∧
      0 < sumRateNsic simulationPass xPa0 p0 ∧
      Monotone (fun j ↦ sumRateNsic simulationPass (traj j).1 (traj j).2) ∧
      ∃ RStar : ℝ, 0 < RStar ∧ RStar ≤ sumRateUpperBound simulationPass ∧
        Filter.Tendsto (fun j ↦ sumRateNsic simulationPass (traj j).1 (traj j).2)
          Filter.atTop (nhds RStar) := by
  intro xPa0 p0 alpha0 beta0 traj
  have hAdm := admissiblePass_simulationPass
  have h0 : IsFeasibleAllocation simulationPass xPa0 p0 :=
    isFeasibleAllocation_conventional_maxPower simulationPass hAdm.Dx_nonneg hAdm.Pmax_nonneg
  have hp0 := ((isFeasibleAllocation_iff simulationPass xPa0 p0).mp h0).2
  have hα_pos : ∀ m, 0 < optimalAlphaNsic simulationPass xPa0 p0 m :=
    fun m ↦ optimalAlphaNsic_pos hAdm hp0.nonneg hAdm.hPmax
  have hB_pos : ∀ m, 0 < powerCoeffBNsic simulationPass xPa0 beta0 m := by
    intro m
    have hq_pos : 0 < quadInvTerm (fullCovarianceMatrix simulationPass xPa0 p0)
        (effectiveChannel simulationPass xPa0 m) :=
      quadInvTerm_pos (fullCovarianceMatrix_posDef simulationPass xPa0 p0 hAdm.hsigma hp0.nonneg)
        (effectiveChannel_ne_zero hAdm xPa0 m)
    have hHerm := (fullCovarianceMatrix_posDef simulationPass xPa0 p0
      hAdm.hsigma hp0.nonneg).inv.isHermitian
    have hdot_re : (star (beta0 m) ⬝ᵥ effectiveChannel simulationPass xPa0 m).re =
        Real.sqrt (1 + alpha0 m) * Real.sqrt (p0 m) *
          quadInvTerm (fullCovarianceMatrix simulationPass xPa0 p0)
            (effectiveChannel simulationPass xPa0 m) := by
      dsimp only [beta0]
      rw [optimalBetaNsic_def, star_smul, smul_dotProduct, RCLike.star_def, Complex.conj_ofReal,
        smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Matrix.star_mulVec, hHerm.eq, ← Matrix.dotProduct_mulVec, quadInvTerm_def]
    have hre_pos : 0 < (star (beta0 m) ⬝ᵥ effectiveChannel simulationPass xPa0 m).re := by
      rw [hdot_re]
      have h1 : 0 < Real.sqrt (1 + alpha0 m) := Real.sqrt_pos.mpr (by linarith [hα_pos m])
      have h2 : 0 < Real.sqrt (p0 m) := Real.sqrt_pos.mpr hAdm.hPmax
      positivity
    have hne : star (beta0 m) ⬝ᵥ effectiveChannel simulationPass xPa0 m ≠ 0 :=
      fun h ↦ hre_pos.ne' (by rw [h, Complex.zero_re])
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hne))
      (norm_sq_le_powerCoeffBNsic simulationPass xPa0 beta0 m)
  have hrate_pos : 0 < sumRateNsic simulationPass xPa0 p0 := by
    rw [sumRateNsic_def]
    refine Finset.sum_pos (fun m _ ↦ Real.log_pos ?_) Finset.univ_nonempty
    have hm := hα_pos m; rw [optimalAlphaNsic_def] at hm; linarith
  have hfeas_traj :=
    isFeasibleAllocation_bcdTrajectoryNsic simulationPass 1 (1 / 9) 3 1 h0 hAdm.Pmax_nonneg
  have hmono := bcdTrajectoryNsic_sumRateNsic_monotone simulationPass 1 (1 / 9) 3 1
    hAdm.hsigma hAdm.Pmax_nonneg h0
  obtain ⟨RStar, hconv⟩ := bcdTrajectoryNsic_sumRateNsic_converges simulationPass 1 (1 / 9) 3 1
    hAdm.hsigma hAdm.hd hAdm.Pmax_nonneg h0
  have hRStar_pos : 0 < RStar := by
    have hle : sumRateNsic simulationPass xPa0 p0 ≤ RStar := by
      simpa only [traj, bcdTrajectoryNsic_zero] using hmono.ge_of_tendsto hconv 0
    linarith
  have hRStar_ub : RStar ≤ sumRateUpperBound simulationPass :=
    le_of_tendsto hconv (Filter.Eventually.of_forall fun j ↦
      sumRateNsic_le_sumRateUpperBound simulationPass _
        ((isFeasibleAllocation_iff simulationPass _ _).mp (hfeas_traj j)).2
        hAdm.hsigma hAdm.hd)
  exact ⟨h0, hα_pos, hB_pos, hfeas_traj, hrate_pos, hmono, RStar, hRStar_pos, hRStar_ub, hconv⟩

end Papers.arxiv_2504_16577
