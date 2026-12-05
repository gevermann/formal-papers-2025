module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Pilipenko, Vadym Tkachenko,
   "Explosion and implosion of birth-and-death continuous-time random walks", arXiv:2511.11076,
   https://arxiv.org/abs/2511.11076. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11076.ExplosionLaplace
public import Papers.arxiv_2511_11076.ScaleAndRecurrence

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Two-Barrier Hitting Laplace Transforms and Dirichlet–Poisson Green's Formula

Formalization of the two-barrier exit Laplace transform defects
`F_i^{l,r} = 1 - E_i e^{-σ_l ∧ σ_r}`, their first-step system `\eqref{eqn: system for F^lr}`,
and the two-barrier Dirichlet–Poisson system `\eqref{eqn: system for G^lr}` from Section 5.4
(`\label{implosion proof}`) of Pilipenko and Tkachenko (`arXiv:2511.11076`), together with the
closed-form Green's kernel representation, expected cumulative-profit formula, and visit-profit
weights `y_j = ν_j (u_j - u_l)`.

## Main declarations

* `twoBarrierHitTime`, `twoBarrierLaplace`, `twoBarrierLaplaceDefect`,
  `hitTimeLaplace_le_twoBarrierLaplace`.
* `twoBarrierLaplace_eq_one_of_eq_left`, `twoBarrierLaplace_eq_one_of_eq_right`,
  `twoBarrierLaplace_step`, `twoBarrierLaplaceDefect_{left,right,step}`.
* `twoBarrierGreensKernel`, `weightedSpeedMeasure`, `twoBarrierPoissonSum`,
  `twoBarrierPoissonSum_satisfies_system`, `twoBarrierSystem_{unique,mono}`,
  `twoBarrierLaplaceDefect_le_twoBarrierPoissonSum`,
  `twoBarrierPoissonSum_mul_le_twoBarrierLaplaceDefect`.
* `twoBarrierPoissonSum_eq_expected_profit`, `visitProfitWeight`,
  `visitProfitWeight_eq_sum_scaleStep`,
  `twoBarrierPoissonSum_jumpLaplaceDefect_eq_sum_visitProfitWeight`.

## Source correspondence

`Pilipenko-Tkachenko-arXiv.tex` (Section 5.4,
`\label{implosion proof}`, lines 686–746).

-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2511_11076

/-! ### 1. Two-Barrier Hitting Time and Laplace Transform Defect -/

/-- Minimum continuous hitting time `σ_l ∧ σ_r` of the two barriers `l` and `r`. -/
noncomputable def twoBarrierHitTime (l r : ℕ) (ω : CanonicalCtrwSpace) : ℝ≥0∞ :=
  min (canonicalCtrwHitTime l ω) (canonicalCtrwHitTime r ω)

/-- Definitional expansion of `twoBarrierHitTime`. -/
theorem twoBarrierHitTime_def (l r : ℕ) (ω : CanonicalCtrwSpace) :
    twoBarrierHitTime l r ω = min (canonicalCtrwHitTime l ω) (canonicalCtrwHitTime r ω) := (rfl)

/-- Two-barrier Laplace transform `E_i e^{-(σ_l ∧ σ_r)}` starting from state `i`. -/
noncomputable def twoBarrierLaplace (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ)
    (l r i : ℕ) : ℝ :=
  ∫ ω, ennrealExpNeg (twoBarrierHitTime l r ω)
    ∂(canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus)

/-- Definitional expansion of `twoBarrierLaplace`. -/
theorem twoBarrierLaplace_def (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ) (l r i : ℕ) :
    twoBarrierLaplace p μPlus μMinus l r i =
      ∫ ω, ennrealExpNeg (twoBarrierHitTime l r ω)
        ∂(canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus) := (rfl)

/-- Two-barrier Laplace transform defect `F_i^{l,r} = 1 - E_i e^{-(σ_l ∧ σ_r)}`. -/
noncomputable def twoBarrierLaplaceDefect (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ)
    (l r i : ℕ) : ℝ :=
  1 - twoBarrierLaplace p μPlus μMinus l r i

/-- Definitional expansion of `twoBarrierLaplaceDefect`. -/
theorem twoBarrierLaplaceDefect_def (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ) (l r i : ℕ) :
    twoBarrierLaplaceDefect p μPlus μMinus l r i =
      1 - twoBarrierLaplace p μPlus μMinus l r i := (rfl)

theorem twoBarrierHitTime_le_left (l r : ℕ) (ω : CanonicalCtrwSpace) :
    twoBarrierHitTime l r ω ≤ canonicalCtrwHitTime l ω := min_le_left _ _

theorem twoBarrierHitTime_le_right (l r : ℕ) (ω : CanonicalCtrwSpace) :
    twoBarrierHitTime l r ω ≤ canonicalCtrwHitTime r ω := min_le_right _ _

private lemma integrable_ennrealExpNeg_twoBarrierHitTime {ν₀ : Measure ℕ}
    [IsProbabilityMeasure ν₀] {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (l r : ℕ) :
    Integrable (fun ω ↦ ennrealExpNeg (twoBarrierHitTime l r ω))
      (canonicalCtrwMeasure ν₀ p μPlus μMinus) := by
  have := hμ.1; have := hμ.2.1
  refine integrable_ennrealExpNeg_of_aemeasurable (((measurable_canonicalCtrwHitTimeMeas l).min
    (measurable_canonicalCtrwHitTimeMeas r)).aemeasurable.congr ?_)
  filter_upwards [ae_canonicalCtrwHitTime_eq_meas_of_wait hμ l,
    ae_canonicalCtrwHitTime_eq_meas_of_wait hμ r] with ω hl hr
  rw [twoBarrierHitTime_def, hl, hr]

theorem twoBarrierLaplace_nonneg {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ} (l r i : ℕ) :
    0 ≤ twoBarrierLaplace p μPlus μMinus l r i :=
  integral_nonneg fun ω ↦ ennrealExpNeg_nonneg (twoBarrierHitTime l r ω)

theorem twoBarrierLaplace_le_one {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (l r i : ℕ) :
    twoBarrierLaplace p μPlus μMinus l r i ≤ 1 := by
  have := hμ.1; have := hμ.2.1; rw [twoBarrierLaplace_def]
  refine (integral_mono_ae (integrable_ennrealExpNeg_twoBarrierHitTime hμ l r)
    (integrable_const 1) (Filter.Eventually.of_forall fun ω ↦ ennrealExpNeg_le_one _)).trans ?_
  rw [integral_const, probReal_univ, one_smul]

theorem twoBarrierLaplaceDefect_nonneg {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (l r i : ℕ) :
    0 ≤ twoBarrierLaplaceDefect p μPlus μMinus l r i := by
  rw [twoBarrierLaplaceDefect_def]; linarith [twoBarrierLaplace_le_one (p := p) hμ l r i]

theorem twoBarrierLaplaceDefect_le_one {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    (l r i : ℕ) : twoBarrierLaplaceDefect p μPlus μMinus l r i ≤ 1 := by
  rw [twoBarrierLaplaceDefect_def]
  linarith [twoBarrierLaplace_nonneg (p := p) (μPlus := μPlus) (μMinus := μMinus) l r i]

/-- Single-barrier comparison `f_i^l ≤ E_i e^{-(σ_l ∧ σ_r)}` (equivalently `F_i^{l,r} ≤ F_i^l`). -/
theorem hitTimeLaplace_le_twoBarrierLaplace {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (l r i : ℕ) :
    hitTimeLaplace p μPlus μMinus l i ≤ twoBarrierLaplace p μPlus μMinus l r i := by
  rw [hitTimeLaplace_def, twoBarrierLaplace_def]
  exact integral_mono_ae (integrable_ennrealExpNeg_hitTime hμ l)
    (integrable_ennrealExpNeg_twoBarrierHitTime hμ l r)
    (Filter.Eventually.of_forall fun ω ↦ ennrealExpNeg_anti (twoBarrierHitTime_le_left l r ω))

/-! ### 2. First-Step System `\eqref{eqn: system for F^lr}` -/

private lemma twoBarrierLaplace_eq_one_of_mem {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (l r i : ℕ) (hi : i = l ∨ i = r) :
    twoBarrierLaplace p μPlus μMinus l r i = 1 := by
  have := hμ.1; have := hμ.2.1
  have hae : ∀ᵐ ω ∂canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus,
      ennrealExpNeg (twoBarrierHitTime l r ω) = 1 := by
    filter_upwards [ae_canonicalCtrw_eval_zero p μPlus μMinus i,
      ae_canonicalCtrw_tau_pos hμ] with ω h0 hpos
    have hhit_zero : ∀ n : ℕ, i = n → canonicalCtrwHitTime n ω = 0 := fun n hn ↦ by
      have hstep : chainHitStep canonicalChain n ω = 0 :=
        le_antisymm (sInf_le ⟨0, rfl, hn ▸ h0⟩) bot_le
      rw [canonicalCtrwHitTime_def, ctrwHitTime_eq_jumpTime_chainHitStep hpos n, hstep]
      simp [ctrwJumpTime_def]
    rw [twoBarrierHitTime_def]; rcases hi with rfl | rfl <;> simp [hhit_zero i rfl]
  rw [twoBarrierLaplace_def, integral_congr_ae hae, integral_const, probReal_univ, one_smul]

theorem twoBarrierLaplace_eq_one_of_eq_left {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (l r : ℕ) :
    twoBarrierLaplace p μPlus μMinus l r l = 1 :=
  twoBarrierLaplace_eq_one_of_mem hμ l r l (Or.inl rfl)

theorem twoBarrierLaplace_eq_one_of_eq_right {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (l r : ℕ) :
    twoBarrierLaplace p μPlus μMinus l r r = 1 :=
  twoBarrierLaplace_eq_one_of_mem hμ l r r (Or.inr rfl)

/-- Interior first-step equation for `twoBarrierLaplace` when `l < i < r`. -/
theorem twoBarrierLaplace_step {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus)
    {l r i : ℕ} (hli : l < i) (hir : i < r) :
    twoBarrierLaplace p μPlus μMinus l r i =
      p i * rightWaitLaplace μPlus i * twoBarrierLaplace p μPlus μMinus l r (i + 1) +
        (1 - p i) * leftWaitLaplace μMinus i * twoBarrierLaplace p μPlus μMinus l r (i - 1) := by
  have := hμ.1; have := hμ.2.1
  let w : ℕ → ℝ → ℝ → ℝ := fun y t₁ t₂ ↦
    if y = i + 1 then Real.exp (-max 0 t₁) else Real.exp (-max 0 t₂)
  let H : CanonicalCtrwSpace → ℝ := fun ω ↦
    ennrealExpNeg (min (canonicalCtrwHitTimeMeas l ω) (canonicalCtrwHitTimeMeas r ω))
  have hw_meas : Measurable (fun q : ℕ × ℝ × ℝ ↦ w q.1 q.2.1 q.2.2) :=
    Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      (Real.measurable_exp.comp (measurable_const.max (measurable_fst.comp measurable_snd)).neg)
      (Real.measurable_exp.comp (measurable_const.max (measurable_snd.comp measurable_snd)).neg)
  have hw_bdd : ∀ y t₁ t₂, |w y t₁ t₂| ≤ 1 := fun y t₁ t₂ ↦ by
    dsimp only [w]; split_ifs <;> exact (abs_of_pos (Real.exp_pos _)).trans_le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left _ _)))
  have hH_meas : Measurable H := measurable_ennrealExpNeg.comp
    ((measurable_canonicalCtrwHitTimeMeas l).min (measurable_canonicalCtrwHitTimeMeas r))
  have hH_bdd : ∀ ω, |H ω| ≤ 1 := fun ω ↦
    (abs_of_nonneg (ennrealExpNeg_nonneg _)).trans_le (ennrealExpNeg_le_one _)
  have hae : ∀ᵐ ω ∂canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus,
      ennrealExpNeg (twoBarrierHitTime l r ω) =
        w (canonicalChain 1 ω) (canonicalTauPlus i 0 ω) (canonicalTauMinus i 0 ω) *
          H (shiftOneCtrw ω) := by
    filter_upwards [ae_canonicalCtrw_eval_zero p μPlus μMinus i,
      ae_canonicalCtrw_tau_pos hμ] with ω h0 hpos
    rw [twoBarrierHitTime_def,
      canonicalHitTime_eq_step_add_shift (by change ω.1 0 ≠ l; omega) hpos,
      canonicalHitTime_eq_step_add_shift (by change ω.1 0 ≠ r; omega) hpos,
      min_add_add_left, ennrealExpNeg_add]
    have hexp0 : ennrealExpNeg (ENNReal.ofReal
        (ctrwStepDuration canonicalChain canonicalTauPlus canonicalTauMinus 0 ω)) =
        w (canonicalChain 1 ω) (canonicalTauPlus i 0 ω) (canonicalTauMinus i 0 ω) := by
      rw [ennrealExpNeg_ofReal (ctrwStepDuration_pos (X := canonicalChain) hpos 0).le]
      simp only [ctrwStepDuration_def, canonicalChain_def, h0, zero_add]
      dsimp only [w]; split_ifs
      · rw [max_eq_right (hpos i 0).1.le]
      · rw [max_eq_right (hpos i 0).2.le]
    have hpos_s : ∀ j k : ℕ, 0 < canonicalTauPlus j k (shiftOneCtrw ω) ∧
        0 < canonicalTauMinus j k (shiftOneCtrw ω) := fun j k ↦ by
      simpa only [canonicalTauPlus_def, canonicalTauMinus_def, shiftOneCtrw_def]
        using hpos j (k + 1)
    rw [hexp0, canonicalCtrwHitTime_eq_meas_of_pos hpos_s,
      canonicalCtrwHitTime_eq_meas_of_pos hpos_s]
  have hfirst : twoBarrierLaplace p μPlus μMinus l r i =
      ∫ y, (if y = i + 1 then rightWaitLaplace μPlus i else leftWaitLaplace μMinus i) *
        twoBarrierLaplace p μPlus μMinus l r y ∂(birthDeathKernel p i) := by
    rw [twoBarrierLaplace_def, integral_congr_ae hae,
      integral_step_mul_shiftOneCtrw hμ i hw_meas zero_le_one hw_bdd hH_meas hH_bdd]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
    have h_hit : (∫ ω', H ω' ∂(canonicalCtrwMeasure (Measure.dirac y) p μPlus μMinus)) =
        twoBarrierLaplace p μPlus μMinus l r y := by
      rw [twoBarrierLaplace_def]; refine integral_congr_ae ?_
      filter_upwards [ae_canonicalCtrwHitTime_eq_meas_of_wait (ν₀ := Measure.dirac y) (p := p) hμ l,
        ae_canonicalCtrwHitTime_eq_meas_of_wait (ν₀ := Measure.dirac y) (p := p) hμ r]
        with ω' hl' hr'
      dsimp only [H]; rw [twoBarrierHitTime_def, hl', hr']
    have hae_max : ∀ {μ : Measure ℝ} [IsProbabilityMeasure μ], μ (Ioi 0) = 1 →
        (∫ t : ℝ, Real.exp (-max 0 t) ∂μ) = ∫ t : ℝ, Real.exp (-t) ∂μ := fun h1 ↦
      integral_congr_ae <| by
        filter_upwards [ae_iff.mpr ((prob_compl_eq_zero_iff measurableSet_Ioi).mpr h1)] with t ht
        rw [max_eq_right (by simpa using ht : 0 < t).le]
    rw [h_hit]; congr 1
    by_cases hy : y = i + 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h, rightWaitLaplace_def, ← hae_max (hμ.2.2.1 i)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
        simp [w, hy, integral_const, probReal_univ])
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy, leftWaitLaplace_def, ← hae_max (hμ.2.2.2 i)]
      simp_rw [show ∀ t₁ : ℝ, (∫ t₂, w y t₁ t₂ ∂(μMinus i)) =
        ∫ t₂, Real.exp (-max 0 t₂) ∂(μMinus i) from fun _ ↦ by simp [w, hy],
        integral_const, probReal_univ, one_smul]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  obtain ⟨hp0, hp1⟩ := hp.2 (m + 1) (by omega)
  rw [hfirst, integral_birthDeathKernel_succ_of_nonneg_of_le_one hp0.le hp1.le]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, ite_true, show m ≠ m + 2 by omega, ite_false]
  ring

/-- Left boundary condition `F_l^{l,r} = 0` in `\eqref{eqn: system for F^lr}`. -/
theorem twoBarrierLaplaceDefect_left {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (l r : ℕ) :
    twoBarrierLaplaceDefect p μPlus μMinus l r l = 0 := by
  rw [twoBarrierLaplaceDefect_def, twoBarrierLaplace_eq_one_of_eq_left hμ l r, sub_self]

/-- Right boundary condition `F_r^{l,r} = 0` in `\eqref{eqn: system for F^lr}`. -/
theorem twoBarrierLaplaceDefect_right {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (l r : ℕ) :
    twoBarrierLaplaceDefect p μPlus μMinus l r r = 0 := by
  rw [twoBarrierLaplaceDefect_def, twoBarrierLaplace_eq_one_of_eq_right hμ l r, sub_self]

/-- Interior first-step defect equation `\eqref{eqn: system for F^lr}` for `l < i < r`. -/
theorem twoBarrierLaplaceDefect_step {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus)
    {l r i : ℕ} (hli : l < i) (hir : i < r) :
    twoBarrierLaplaceDefect p μPlus μMinus l r i =
      p i * rightWaitDefect μPlus i * (1 - twoBarrierLaplaceDefect p μPlus μMinus l r (i + 1)) +
        (1 - p i) * leftWaitDefect μMinus i *
          (1 - twoBarrierLaplaceDefect p μPlus μMinus l r (i - 1)) +
        p i * twoBarrierLaplaceDefect p μPlus μMinus l r (i + 1) +
        (1 - p i) * twoBarrierLaplaceDefect p μPlus μMinus l r (i - 1) := by
  rw [twoBarrierLaplaceDefect_def, twoBarrierLaplaceDefect_def, twoBarrierLaplaceDefect_def,
    rightWaitDefect_def, leftWaitDefect_def, twoBarrierLaplace_step hp hμ hli hir]; ring

/-! ### 3. Two-Barrier Green's Kernel and Dirichlet–Poisson System `\eqref{eqn: system for G^lr}` -/

/-- Discrete two-barrier Green's kernel
`((u_{min i j} - u_l) * (u_r - u_{max i j})) / (u_r - u_l)` on `[l, r]`. -/
noncomputable def twoBarrierGreensKernel (p : ℕ → ℝ) (l r j i : ℕ) : ℝ :=
  ((canonicalScale p (min i j) - canonicalScale p l) *
    (canonicalScale p r - canonicalScale p (max i j))) /
    (canonicalScale p r - canonicalScale p l)

/-- Definitional expansion of `twoBarrierGreensKernel`. -/
theorem twoBarrierGreensKernel_def (p : ℕ → ℝ) (l r j i : ℕ) :
    twoBarrierGreensKernel p l r j i =
      ((canonicalScale p (min i j) - canonicalScale p l) *
        (canonicalScale p r - canonicalScale p (max i j))) /
        (canonicalScale p r - canonicalScale p l) := (rfl)

/-- General speed-measure weights `A_j (p_1 ⋯ p_{j-1}) / (q_1 ⋯ q_j)` for a source `A`. -/
noncomputable def weightedSpeedMeasure (p A : ℕ → ℝ) (j : ℕ) : ℝ :=
  A j * ((∏ m ∈ Finset.Icc 1 (j - 1), p m) / (∏ m ∈ Finset.Icc 1 j, (1 - p m)))

/-- Definitional expansion of `weightedSpeedMeasure`. -/
theorem weightedSpeedMeasure_def (p A : ℕ → ℝ) (j : ℕ) :
    weightedSpeedMeasure p A j =
      A j * ((∏ m ∈ Finset.Icc 1 (j - 1), p m) / (∏ m ∈ Finset.Icc 1 j, (1 - p m))) := (rfl)

@[simp]
theorem weightedSpeedMeasure_jumpLaplaceDefect (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ)
    (j : ℕ) :
    weightedSpeedMeasure p (jumpLaplaceDefect p μPlus μMinus) j =
      speedMeasure p μPlus μMinus j := by
  rw [weightedSpeedMeasure_def, speedMeasure_def]

/-- Closed-form two-barrier Poisson sum `G_i^{l,r}(A)` against `twoBarrierGreensKernel`. -/
noncomputable def twoBarrierPoissonSum (p A : ℕ → ℝ) (l r i : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ioo l r, weightedSpeedMeasure p A j * twoBarrierGreensKernel p l r j i

/-- Definitional expansion of `twoBarrierPoissonSum`. -/
theorem twoBarrierPoissonSum_def (p A : ℕ → ℝ) (l r i : ℕ) :
    twoBarrierPoissonSum p A l r i =
      ∑ j ∈ Finset.Ioo l r, weightedSpeedMeasure p A j * twoBarrierGreensKernel p l r j i := (rfl)

private lemma weightedSpeedMeasure_coeff_nonneg {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    (j : ℕ) : 0 ≤ (∏ m ∈ Finset.Icc 1 (j - 1), p m) / (∏ m ∈ Finset.Icc 1 j, (1 - p m)) :=
  div_nonneg (Finset.prod_nonneg fun m hm ↦ (hp.2 m (Finset.mem_Icc.mp hm).1).1.le)
    (Finset.prod_nonneg fun m hm ↦ sub_nonneg.mpr (hp.2 m (Finset.mem_Icc.mp hm).1).2.le)

theorem twoBarrierGreensKernel_nonneg {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {l r j i : ℕ} (hli : l ≤ i) (hir : i ≤ r) (hlj : l < j) (hjr : j < r) :
    0 ≤ twoBarrierGreensKernel p l r j i := by
  have hmono := (canonicalScale_strictMono hp).monotone
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr (hmono (le_min hli hlj.le)))
      (sub_nonneg.mpr (hmono (max_le hir hjr.le))))
    (sub_pos.mpr (canonicalScale_strictMono hp (hlj.trans hjr))).le

theorem twoBarrierGreensKernel_le_scale_sub {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {l r j i : ℕ} (hli : l ≤ i) (hir : i ≤ r) (hlj : l < j) (hjr : j < r) :
    twoBarrierGreensKernel p l r j i ≤ canonicalScale p j - canonicalScale p l := by
  rw [twoBarrierGreensKernel_def]
  have hmono := (canonicalScale_strictMono hp).monotone
  have h1 := sub_nonneg.mpr (hmono (le_min hli hlj.le))
  have h1_le := sub_le_sub_right (hmono (min_le_right i j)) (canonicalScale p l)
  have hD := sub_pos.mpr (canonicalScale_strictMono hp (hlj.trans hjr))
  exact (div_le_div_of_nonneg_right (mul_le_mul h1_le
    (sub_le_sub_left (hmono (le_trans hli (le_max_left i j))) (canonicalScale p r))
    (sub_nonneg.mpr (hmono (max_le hir hjr.le))) (h1.trans h1_le)) hD.le).trans_eq
    (mul_div_cancel_right₀ _ hD.ne')

private lemma weightedSpeedMeasure_mul_one_sub_scaleStep {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    (A : ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) :
    weightedSpeedMeasure p A i * ((1 - p i) * scaleStep p (i - 1)) = A i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, weightedSpeedMeasure_def, Nat.add_sub_cancel,
    scaleStep_def, birthDeathScaleStep_def, Finset.prod_div_distrib,
    Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]
  have hp_ne : (∏ k ∈ Finset.Icc 1 m, p k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦ (hp.2 k (Finset.mem_Icc.mp hk).1).1.ne'
  have hq_ne : (∏ k ∈ Finset.Icc 1 m, (1 - p k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦ sub_ne_zero.mpr (hp.2 k (Finset.mem_Icc.mp hk).1).2.ne'
  field_simp [hp_ne, hq_ne, sub_ne_zero.mpr (hp.2 (m + 1) (by omega)).2.ne']

private lemma twoBarrierGreensKernel_laplacian_eq {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {l r j i : ℕ} (hlr : l < r) (hli : l < i) (hir : i < r) (hlj : l < j) (hjr : j < r) :
    twoBarrierGreensKernel p l r j i - p i * twoBarrierGreensKernel p l r j (i + 1) -
        (1 - p i) * twoBarrierGreensKernel p l r j (i - 1) =
      if j = i then (1 - p i) * scaleStep p (i - 1) else 0 := by
  have hD_ne : (canonicalScale p r - canonicalScale p l) ≠ 0 :=
    (sub_pos.mpr (canonicalScale_strictMono hp hlr)).ne'
  have hharm : p i * canonicalScale p (i + 1) + (1 - p i) * canonicalScale p (i - 1) =
      canonicalScale p i := by
    simp_rw [canonicalScale_def]
    exact birthDeathScale_harmonic (hp.2 i (by omega)).1.ne' (by omega)
  rw [twoBarrierGreensKernel_def, twoBarrierGreensKernel_def, twoBarrierGreensKernel_def]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij.ne', min_eq_left hij.le, max_eq_right hij.le,
      min_eq_left (by omega : i + 1 ≤ j), max_eq_right (by omega : i + 1 ≤ j),
      min_eq_left (by omega : i - 1 ≤ j), max_eq_right (by omega : i - 1 ≤ j)]
    field_simp [hD_ne]; rw [← hharm]; ring
  · simp only [↓reduceIte, min_self, max_self, min_eq_right (Nat.le_succ i),
      max_eq_left (Nat.le_succ i), min_eq_left (Nat.sub_le i 1), max_eq_right (Nat.sub_le i 1)]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    have hstep_rel : p (m + 1) * scaleStep p (m + 1) = (1 - p (m + 1)) * scaleStep p m := by
      rw [scaleStep_succ]; field_simp [(hp.2 (m + 1) (by omega)).1.ne']
    field_simp [hD_ne]
    rw [canonicalScale_succ p (m + 1),
      show canonicalScale p m = canonicalScale p (m + 1) - scaleStep p m from by
        rw [canonicalScale_succ p m]; ring]
    linear_combination (canonicalScale p (m + 1) - canonicalScale p l) * hstep_rel
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji.ne, min_eq_right hji.le, max_eq_left hji.le,
      min_eq_right (by omega : j ≤ i + 1), max_eq_left (by omega : j ≤ i + 1),
      min_eq_right (by omega : j ≤ i - 1), max_eq_left (by omega : j ≤ i - 1)]
    field_simp [hD_ne]; rw [← hharm]; ring

/-- Existence: `twoBarrierPoissonSum p A l r` solves the two-barrier Dirichlet–Poisson system
`\eqref{eqn: system for G^lr}`. -/
theorem twoBarrierPoissonSum_satisfies_system {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    (A : ℕ → ℝ) {l r : ℕ} (hlr : l < r) :
    twoBarrierPoissonSum p A l r l = 0 ∧ twoBarrierPoissonSum p A l r r = 0 ∧
      (∀ i, l < i → i < r → twoBarrierPoissonSum p A l r i =
        A i + p i * twoBarrierPoissonSum p A l r (i + 1) +
          (1 - p i) * twoBarrierPoissonSum p A l r (i - 1)) := by
  refine ⟨Finset.sum_eq_zero fun j hj ↦ ?_, Finset.sum_eq_zero fun j hj ↦ ?_, fun i hli hir ↦ ?_⟩
  · rw [twoBarrierGreensKernel_def, min_eq_left (Finset.mem_Ioo.mp hj).1.le, sub_self,
      zero_mul, zero_div, mul_zero]
  · rw [twoBarrierGreensKernel_def, max_eq_left (Finset.mem_Ioo.mp hj).2.le, sub_self,
      mul_zero, zero_div, mul_zero]
  · suffices hsum : twoBarrierPoissonSum p A l r i - p i * twoBarrierPoissonSum p A l r (i + 1) -
        (1 - p i) * twoBarrierPoissonSum p A l r (i - 1) = A i by linarith
    simp_rw [twoBarrierPoissonSum_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ j ∈ Finset.Ioo l r,
        weightedSpeedMeasure p A j * twoBarrierGreensKernel p l r j i -
          p i * (weightedSpeedMeasure p A j * twoBarrierGreensKernel p l r j (i + 1)) -
          (1 - p i) * (weightedSpeedMeasure p A j * twoBarrierGreensKernel p l r j (i - 1)) =
        if j = i then A i else 0 := fun j hj ↦ by
      obtain ⟨hlj, hjr⟩ := Finset.mem_Ioo.mp hj
      rw [mul_left_comm (p i), mul_left_comm (1 - p i), ← mul_sub, ← mul_sub,
        twoBarrierGreensKernel_laplacian_eq hp hlr hli hir hlj hjr]
      split_ifs with hji
      · subst hji; exact weightedSpeedMeasure_mul_one_sub_scaleStep hp A (by omega)
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single_of_mem i
      (Finset.mem_Ioo.mpr ⟨hli, hir⟩) (fun j _ hji ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hji)]
    simp

private lemma twoBarrierHarmonic_le_zero {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {l r : ℕ} (hlr : l < r) {d : ℕ → ℝ} (hdl : d l = 0) (hdr : d r = 0)
    (hd : ∀ i, l < i → i < r → d i = p i * d (i + 1) + (1 - p i) * d (i - 1)) :
    ∀ i, l ≤ i → i ≤ r → d i ≤ 0 := by
  let S := Finset.Icc l r
  have hS : S.Nonempty := ⟨l, Finset.mem_Icc.mpr ⟨le_rfl, hlr.le⟩⟩
  let M := S.sup' hS d
  have hM_le : M ≤ 0 := by
    by_contra! hM_pos
    let T := S.filter fun k ↦ d k = M
    have hT : T.Nonempty := let ⟨k₀, hk₀S, hk₀⟩ := Finset.exists_mem_eq_sup' hS d
      ⟨k₀, Finset.mem_filter.mpr ⟨hk₀S, hk₀.symm⟩⟩
    let k := T.min' hT
    have hdk : d k = M := (Finset.mem_filter.mp (Finset.min'_mem T hT)).2
    obtain ⟨hlk, hkr⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem T hT)).1
    have hlk' : l < k := lt_of_le_of_ne hlk fun h ↦ by linarith [h ▸ hdk, hdl]
    have hkr' : k < r := lt_of_le_of_ne hkr fun h ↦ by linarith [h ▸ hdk, hdr]
    have hprev : k - 1 ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hprev_lt : d (k - 1) < M := lt_of_le_of_ne (Finset.le_sup' d hprev) fun h ↦
      Nat.not_le_of_gt (by omega : k - 1 < k)
        (Finset.min'_le T _ (Finset.mem_filter.mpr ⟨hprev, h⟩))
    have hnext_le : d (k + 1) ≤ M := Finset.le_sup' d (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    obtain ⟨hp0, hp1⟩ := hp.2 k (by omega)
    have hstep := hd k hlk' hkr'; nlinarith
  exact fun i hli hir ↦ (Finset.le_sup' d (Finset.mem_Icc.mpr ⟨hli, hir⟩)).trans hM_le

/-- Uniqueness for the two-barrier Dirichlet–Poisson system `\eqref{eqn: system for G^lr}` on
`[l, r]`. -/
theorem twoBarrierSystem_unique {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    (A : ℕ → ℝ) (l r : ℕ) {y : ℕ → ℝ} (hyl : y l = 0) (hyr : y r = 0)
    (hy : ∀ i, l < i → i < r → y i = A i + p i * y (i + 1) + (1 - p i) * y (i - 1))
    {i : ℕ} (hli : l ≤ i) (hir : i ≤ r) :
    y i = twoBarrierPoissonSum p A l r i := by
  rcases lt_or_ge l r with hlr | hrl
  · obtain ⟨hGl, hGr, hG⟩ := twoBarrierPoissonSum_satisfies_system hp A hlr
    let d : ℕ → ℝ := fun k ↦ y k - twoBarrierPoissonSum p A l r k
    have hd : ∀ k, l < k → k < r → d k = p k * d (k + 1) + (1 - p k) * d (k - 1) :=
      fun k hlk hkr ↦ by have := hy k hlk hkr; have := hG k hlk hkr; dsimp only [d]; linarith
    have h0 : d l = 0 ∧ d r = 0 := ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
    have hpos_d : d i ≤ 0 := twoBarrierHarmonic_le_zero hp hlr h0.1 h0.2 hd i hli hir
    have hneg_d : -d i ≤ 0 := twoBarrierHarmonic_le_zero hp hlr (d := fun k ↦ -d k)
      (by simp [h0.1]) (by simp [h0.2])
      (fun k hlk hkr ↦ by rw [hd k hlk hkr]; ring) i hli hir
    exact sub_eq_zero.mp (le_antisymm hpos_d (by linarith))
  · have hil : i = l := by omega
    rw [hil, hyl, twoBarrierPoissonSum_def, Finset.Ioo_eq_empty (not_lt.mpr hrl), Finset.sum_empty]

/-- Comparison principle for two-barrier Dirichlet–Poisson systems on `[l, r]`. -/
theorem twoBarrierSystem_mono {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {A₁ A₂ : ℕ → ℝ} (l r : ℕ) {y₁ y₂ : ℕ → ℝ}
    (hy₁l : y₁ l = 0) (hy₁r : y₁ r = 0)
    (hy₁ : ∀ i, l < i → i < r → y₁ i = A₁ i + p i * y₁ (i + 1) + (1 - p i) * y₁ (i - 1))
    (hy₂l : y₂ l = 0) (hy₂r : y₂ r = 0)
    (hy₂ : ∀ i, l < i → i < r → y₂ i = A₂ i + p i * y₂ (i + 1) + (1 - p i) * y₂ (i - 1))
    (hA : ∀ i, l < i → i < r → A₁ i ≤ A₂ i) {i : ℕ} (hli : l ≤ i) (hir : i ≤ r) :
    y₁ i ≤ y₂ i := by
  rw [twoBarrierSystem_unique hp A₁ l r hy₁l hy₁r hy₁ hli hir,
    twoBarrierSystem_unique hp A₂ l r hy₂l hy₂r hy₂ hli hir,
    twoBarrierPoissonSum_def, twoBarrierPoissonSum_def]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  obtain ⟨hlj, hjr⟩ := Finset.mem_Ioo.mp hj
  rw [weightedSpeedMeasure_def, weightedSpeedMeasure_def]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hA j hlj hjr) (weightedSpeedMeasure_coeff_nonneg hp j))
    (twoBarrierGreensKernel_nonneg hp hli hir hlj hjr)

private lemma jumpLaplaceDefect_eq_waitDefect_combo {p : ℕ → ℝ}
    {μPlus μMinus : ℕ → Measure ℝ} (i : ℕ) :
    jumpLaplaceDefect p μPlus μMinus i =
      p i * rightWaitDefect μPlus i + (1 - p i) * leftWaitDefect μMinus i := by
  rw [jumpLaplaceDefect_eq_convex, rightWaitDefect_def, rightWaitLaplace_def,
    leftWaitDefect_def, leftWaitLaplace_def]

private lemma waitDefect_nonneg {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (k : ℕ) :
    0 ≤ rightWaitDefect μPlus k ∧ 0 ≤ leftWaitDefect μMinus k := by
  rw [rightWaitDefect_def, leftWaitDefect_def]
  exact ⟨by linarith [rightWaitLaplace_pos_and_lt_one hμ k],
    by linarith [leftWaitLaplace_pos_and_lt_one hμ k]⟩

/-- Upper comparison `F_i^{l,r} ≤ G_i^{l,r}` on `[l, r]`. -/
theorem twoBarrierLaplaceDefect_le_twoBarrierPoissonSum {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus)
    {l r i : ℕ} (hli : l ≤ i) (hir : i ≤ r) :
    twoBarrierLaplaceDefect p μPlus μMinus l r i ≤
      twoBarrierPoissonSum p (jumpLaplaceDefect p μPlus μMinus) l r i := by
  rcases lt_or_ge l r with hlr | hrl
  · obtain ⟨hGl, hGr, hG⟩ :=
      twoBarrierPoissonSum_satisfies_system hp (jumpLaplaceDefect p μPlus μMinus) hlr
    refine twoBarrierSystem_mono hp (A₂ := jumpLaplaceDefect p μPlus μMinus) l r
      (twoBarrierLaplaceDefect_left hμ l r) (twoBarrierLaplaceDefect_right hμ l r)
      (fun k hlk hkr ↦ twoBarrierLaplaceDefect_step hp hμ hlk hkr)
      hGl hGr hG (fun k hlk hkr ↦ ?_) hli hir
    have hp_k := hp.2 k (by omega)
    obtain ⟨hwp, hwm⟩ := waitDefect_nonneg hμ k
    rw [jumpLaplaceDefect_eq_waitDefect_combo k]
    nlinarith [mul_nonneg hp_k.1.le hwp, mul_nonneg (sub_nonneg.mpr hp_k.2.le) hwm,
      twoBarrierLaplaceDefect_nonneg (p := p) hμ l r (k + 1),
      twoBarrierLaplaceDefect_nonneg (p := p) hμ l r (k - 1)]
  · have hil : i = l := by omega
    rw [hil, twoBarrierLaplaceDefect_left hμ l r, twoBarrierPoissonSum_def,
      Finset.Ioo_eq_empty (not_lt.mpr hrl), Finset.sum_empty]

/-- Lower comparison `c * G_i^{l,r} ≤ F_i^{l,r}` on `[l, r]` whenever `c ≤ 1 - F_k^{l,r}` on
`[l, r]`. -/
theorem twoBarrierPoissonSum_mul_le_twoBarrierLaplaceDefect {p : ℕ → ℝ}
    (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) {l r i : ℕ} {c : ℝ}
    (hc : ∀ k ∈ Finset.Icc l r, c ≤ 1 - twoBarrierLaplaceDefect p μPlus μMinus l r k)
    (hli : l ≤ i) (hir : i ≤ r) :
    c * twoBarrierPoissonSum p (jumpLaplaceDefect p μPlus μMinus) l r i ≤
      twoBarrierLaplaceDefect p μPlus μMinus l r i := by
  rcases lt_or_ge l r with hlr | hrl
  · let A₁ : ℕ → ℝ := fun k ↦ c * jumpLaplaceDefect p μPlus μMinus k
    have hsmul : ∀ m, twoBarrierPoissonSum p A₁ l r m =
        c * twoBarrierPoissonSum p (jumpLaplaceDefect p μPlus μMinus) l r m := fun m ↦ by
      simp_rw [twoBarrierPoissonSum_def, weightedSpeedMeasure_def, A₁, mul_assoc, ← Finset.mul_sum]
    obtain ⟨hGl, hGr, hG⟩ := twoBarrierPoissonSum_satisfies_system hp A₁ hlr
    rw [← hsmul i]
    refine twoBarrierSystem_mono hp (A₁ := A₁) l r hGl hGr hG
      (twoBarrierLaplaceDefect_left hμ l r) (twoBarrierLaplaceDefect_right hμ l r)
      (fun k hlk hkr ↦ twoBarrierLaplaceDefect_step hp hμ hlk hkr) (fun k hlk hkr ↦ ?_) hli hir
    have hp_k := hp.2 k (by omega)
    obtain ⟨hwp, hwm⟩ := waitDefect_nonneg hμ k
    change c * jumpLaplaceDefect p μPlus μMinus k ≤ _
    rw [jumpLaplaceDefect_eq_waitDefect_combo k]
    nlinarith [mul_nonneg hp_k.1.le hwp, mul_nonneg (sub_nonneg.mpr hp_k.2.le) hwm,
      hc (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
      hc (k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
  · have hil : i = l := by omega
    rw [hil, twoBarrierLaplaceDefect_left hμ l r, twoBarrierPoissonSum_def,
      Finset.Ioo_eq_empty (not_lt.mpr hrl), Finset.sum_empty, mul_zero]

/-! ### 4. Probabilistic Representation of `G_i^{l,r}` -/

private lemma ae_markovChainLaw_nearestNeighbor {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    (ν₀ : Measure ℕ) :
    ∀ᵐ u ∂markovChainLaw ν₀ (birthDeathKernel p), IsNearestNeighborPath u := by
  rw [ae_iff]
  refine measure_mono_null (fun u hu ↦ ?_)
    (measure_iUnion_null (s := fun j : ℕ ↦
      {u : ℕ → ℕ | ¬(u (j + 1) = u j + 1 ∨ u (j + 1) + 1 = u j)}) fun j ↦ ?_)
  · rw [mem_ofPred_eq, isNearestNeighborPath_def] at hu
    simp only [not_forall, mem_iUnion, mem_ofPred_eq] at hu ⊢; exact hu
  · rw [show {u : ℕ → ℕ | ¬(u (j + 1) = u j + 1 ∨ u (j + 1) + 1 = u j)} =
        (fun x : ℕ → ℕ ↦ (x j, x (j + 1))) ⁻¹' {ab : ℕ × ℕ | ¬(ab.2 = ab.1 + 1 ∨ ab.2 + 1 = ab.1)}
        from rfl,
      ← Measure.map_apply (by fun_prop) MeasurableSet.of_discrete,
      TauCeti.Probability.markovChainLaw_map_pair_succ,
      Measure.compProd_apply MeasurableSet.of_discrete]
    have hker : ∀ a : ℕ, birthDeathKernel p a
        (Prod.mk a ⁻¹' {ab : ℕ × ℕ | ¬(ab.2 = ab.1 + 1 ∨ ab.2 + 1 = ab.1)}) = 0 := fun a ↦ by
      rcases a with _ | m
      · rw [birthDeathKernel_zero, Measure.dirac_apply' _ MeasurableSet.of_discrete]; simp
      · obtain ⟨h0, h1⟩ := hp.2 (m + 1) (by omega)
        rw [birthDeathKernel_succ_of_nonneg_of_le_one h0.le h1.le]; simp
    rw [lintegral_congr hker, lintegral_zero]

private lemma hittingAfter_zero_eq_one_add_shift_pair {l r : ℕ} {ω : ℕ → ℕ}
    (h0 : ω 0 ∉ ({l, r} : Set ℕ)) :
    hittingAfter (fun m w ↦ w m) ({l, r} : Set ℕ) 0 ω =
      1 + hittingAfter (fun m w ↦ w m) ({l, r} : Set ℕ) 0 (shift ℕ ω) := by
  let τ : (ℕ → ℕ) → WithTop ℕ := hittingAfter (fun m w ↦ w m) ({l, r} : Set ℕ) 0
  have hpos : (0 : WithTop ℕ) < τ ω := by
    by_contra! hle
    obtain ⟨j, ⟨_, hj0⟩, hjA⟩ := (hittingAfter_le_iff (i := 0)).mp (hle : _ ≤ WithTop.some 0)
    exact h0 ((by omega : j = 0) ▸ hjA)
  apply WithTop.eq_of_forall_le_coe_iff; rintro (_ | k)
  · exact iff_of_false (not_le_of_gt hpos) (by cases τ (shift ℕ ω) <;> simp)
  · have h1 : 1 + τ (shift ℕ ω) ≤ ((k + 1 : ℕ) : WithTop ℕ) ↔
        τ (shift ℕ ω) ≤ (k : WithTop ℕ) := by
      cases τ (shift ℕ ω) with
      | top => simp
      | coe j =>
        change WithTop.some (1 + j) ≤ WithTop.some (k + 1) ↔ WithTop.some j ≤ WithTop.some k
        rw [WithTop.coe_le_coe, WithTop.coe_le_coe]; omega
    refine Iff.trans ?_ h1.symm
    change τ ω ≤ WithTop.some (k + 1) ↔ τ (shift ℕ ω) ≤ WithTop.some k
    rw [hittingAfter_le_iff (i := k + 1), hittingAfter_le_iff (i := k)]
    refine ⟨fun ⟨j, ⟨_, hjk⟩, hjA⟩ ↦ ?_, fun ⟨j, ⟨_, hjk⟩, hjA⟩ ↦
      ⟨j + 1, ⟨Nat.zero_le _, by omega⟩, by simpa [shift_apply] using hjA⟩⟩
    rcases eq_or_ne j 0 with rfl | hj0
    · exact absurd hjA h0
    · exact ⟨j - 1, ⟨Nat.zero_le _, by omega⟩,
        by simpa [shift_apply, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)] using hjA⟩

private lemma ae_hittingAfter_pair_ne_top {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {l r y : ℕ} (hly : l ≤ y) (hyr : y ≤ r) (hlr : l < r) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac y) (birthDeathKernel p),
      hittingAfter (fun m w ↦ w m) ({l, r} : Set ℕ) 0 ω ≠ ⊤ := by
  rw [ae_iff, show {a : ℕ → ℕ | ¬hittingAfter (fun m w ↦ w m) ({l, r} : Set ℕ) 0 a ≠ ⊤} =
      {ω | hittingAfter (fun m w ↦ w m) ({l, r} : Set ℕ) 0 ω ≠ ⊤}ᶜ by ext; simp,
    prob_compl_eq_zero_iff (measurableSet_hittingAfter_coord_ne_top MeasurableSet.of_discrete 0)]
  exact birthDeathKernel_hittingAfter_pair_ne_top hp.1 hp.2 hly hyr hlr

/-- Probabilistic representation of `G_i^{l,r}` as expected cumulative profit prior to hitting
`{l, r}`. -/
theorem twoBarrierPoissonSum_eq_expected_profit {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {A : ℕ → ℝ} (hA : 0 ≤ A) {l r i : ℕ} (hli : l ≤ i) (hir : i ≤ r) (hlr : l < r) :
    twoBarrierPoissonSum p A l r i =
      ∫ ω, (∑ k ∈ Finset.range
          ((hittingAfter (fun m w ↦ w m) ({l, r} : Set ℕ) 0 ω).untopD 0), A (ω k))
        ∂(markovChainLaw (Measure.dirac i) (birthDeathKernel p)) := by
  let κ := birthDeathKernel p
  let P (x : ℕ) := markovChainLaw (Measure.dirac x) κ
  let τ : (ℕ → ℕ) → WithTop ℕ := hittingAfter (fun m w ↦ w m) ({l, r} : Set ℕ) 0
  have hτ_meas : Measurable τ :=
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
      MeasurableSet.of_discrete).measurable'
  let Atrunc : ℕ → ℝ := fun j ↦ if l < j ∧ j < r then A j else 0
  have hAt_nn : ∀ j, 0 ≤ Atrunc j := fun j ↦ by dsimp [Atrunc]; split_ifs; exacts [hA j, le_rfl]
  let M_A : ℝ := ∑ j ∈ Finset.Ioo l r, A j
  have hMA_nn : 0 ≤ M_A := Finset.sum_nonneg fun m _ ↦ hA m
  have hAt_le : ∀ j, Atrunc j ≤ M_A := fun j ↦ by
    dsimp [Atrunc]; split_ifs with hj
    · exact Finset.single_le_sum (fun m _ ↦ hA m) (Finset.mem_Ioo.mpr hj)
    · exact hMA_nn
  let H : ℕ → (ℕ → ℕ) → ℝ := fun m ω ↦
    ∑ k ∈ Finset.range (min m ((τ ω).untopD 0)), Atrunc (ω k)
  let Hfull : (ℕ → ℕ) → ℝ := fun ω ↦ ∑ k ∈ Finset.range ((τ ω).untopD 0), Atrunc (ω k)
  have hsum_meas : ∀ g : (ℕ → ℕ) → ℕ, Measurable g →
      Measurable fun ω ↦ ∑ k ∈ Finset.range (g ω), Atrunc (ω k) := fun g hg ↦
    (measurable_from_prod_countable_right
      (f := fun q : ℕ × (ℕ → ℕ) ↦ ∑ k ∈ Finset.range q.1, Atrunc (q.2 k)) fun n ↦
        Finset.measurable_sum (Finset.range n) fun k _ ↦
          (Measurable.of_discrete : Measurable Atrunc).comp (measurable_pi_apply k)).comp
      (hg.prodMk measurable_id)
  have hH_meas : ∀ m, Measurable (H m) := fun m ↦
    hsum_meas _ ((measurable_of_countable fun t : WithTop ℕ ↦ min m (t.untopD 0)).comp hτ_meas)
  have hH_nn : ∀ m ω, 0 ≤ H m ω := fun m ω ↦ Finset.sum_nonneg fun k _ ↦ hAt_nn (ω k)
  have hH_int : ∀ (m : ℕ) (μ : Measure (ℕ → ℕ)) [IsProbabilityMeasure μ], Integrable (H m) μ :=
    fun m μ _ ↦ Integrable.of_bound (hH_meas m).aestronglyMeasurable ((m : ℝ) * M_A) <|
      Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hH_nn m ω)]
        exact (Finset.sum_le_sum fun _ _ ↦ hAt_le _).trans <| by
          simpa [mul_comm] using mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (min_le_left m _)) hMA_nn
  let v : ℕ → ℕ → ℝ := fun m x ↦ ∫ ω, H m ω ∂(P x)
  have hv_bdry : ∀ m x, x = l ∨ x = r → v m x = 0 := fun m x hx ↦ by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (κ := κ) x] with ω hω0
    have h0 : τ ω = 0 := le_bot_iff.mp (hittingAfter_le_of_mem le_rfl (by simp [hω0, hx]))
    dsimp only [H]; simp [h0]
  have hv_step : ∀ m x, l < x → x < r →
      v (m + 1) x = A x + p x * v m (x + 1) + (1 - p x) * v m (x - 1) := by
    intro m x hlx hxr
    obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
    rw [Nat.succ_eq_add_one] at hk_eq; subst hk_eq
    obtain ⟨hp0, hp1⟩ := hp.2 (k + 1) (by omega)
    have hmap : Measure.map ((shift ℕ)^[1]) (P (k + 1)) = (κ (k + 1)).bind κ.markovChainKernel := by
      rw [Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind κ.measurable,
        Measure.markovChainLaw_eq_comp]
    have hae_fin : ∀ᵐ ω ∂(P (k + 1)), τ (shift ℕ ω) ≠ ⊤ := by
      have htop : MeasurableSet {ω : ℕ → ℕ | τ ω = ⊤} :=
        (measurableSet_singleton (⊤ : WithTop ℕ)).preimage hτ_meas
      rw [ae_iff, show {ω | ¬τ (shift ℕ ω) ≠ ⊤} = (shift ℕ)^[1] ⁻¹' {ω | τ ω = ⊤} by ext; simp,
        ← Measure.map_apply (measurable_shift_iterate 1) htop, hmap,
        Measure.bind_apply htop κ.markovChainKernel.measurable.aemeasurable]
      simp_rw [Kernel.markovChainKernel_apply]
      have hnull : ∀ y, l ≤ y → y ≤ r → P y {ω | τ ω = ⊤} = 0 := fun y hly hyr ↦ by
        simpa [ae_iff] using ae_hittingAfter_pair_ne_top hp hly hyr hlr
      rw [lintegral_birthDeathKernel_succ_of_nonneg_of_le_one hp0.le hp1.le,
        hnull (k + 2) (by omega) (by omega), hnull k (by omega) (by omega)]; simp
    have hae_eq : ∀ᵐ ω ∂(P (k + 1)), H (m + 1) ω = A (k + 1) + H m ((shift ℕ)^[1] ω) := by
      filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (κ := κ) (k + 1),
        hae_fin] with ω hω0 hfin
      have hstep_τ := hittingAfter_zero_eq_one_add_shift_pair (l := l) (r := r) (ω := ω)
        (by simp [hω0]; omega)
      have hmin : min (m + 1) ((τ ω).untopD 0) = 1 + min m ((τ (shift ℕ ω)).untopD 0) := by
        dsimp only [τ] at hfin ⊢
        cases hτs : hittingAfter (fun m w ↦ w m) {l, r} 0 (shift ℕ ω) with
        | top => exact absurd hτs hfin
        | coe t => rw [hstep_τ, hτs]; change min (m + 1) (1 + t) = 1 + min m t; omega
      have hAt_x : Atrunc (ω 0) = A (k + 1) := by
        rw [hω0]; exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hlx, hxr⟩ h
      dsimp only [H]
      rw [hmin, Nat.add_comm 1, Finset.sum_range_succ', hAt_x, add_comm, Function.iterate_one]; rfl
    have : IsProbabilityMeasure ((κ (k + 1)).bind κ.markovChainKernel) := hmap ▸ inferInstance
    have hshift_int : Integrable (fun ω ↦ H m ((shift ℕ)^[1] ω)) (P (k + 1)) :=
      (hmap ▸ hH_int m ((κ (k + 1)).bind κ.markovChainKernel)).comp_measurable
        (measurable_shift_iterate 1)
    suffices hv_eq : v (m + 1) (k + 1) =
        A (k + 1) + p (k + 1) * v m (k + 2) + (1 - p (k + 1)) * v m k by
      simpa [Nat.add_sub_cancel, show k + 1 + 1 = k + 2 from by omega] using hv_eq
    dsimp only [v]
    rw [integral_congr_ae hae_eq, integral_add (integrable_const _) hshift_int, integral_const,
      probReal_univ, one_smul, ← integral_map (measurable_shift_iterate 1).aemeasurable
        (hH_meas m).aestronglyMeasurable, hmap,
      Measure.integral_bind κ.markovChainKernel.measurable.aemeasurable
        (hH_int m ((κ (k + 1)).bind κ.markovChainKernel)),
      integral_birthDeathKernel_succ_of_nonneg_of_le_one hp0.le hp1.le]
    simp_rw [Kernel.markovChainKernel_apply]; ring
  obtain ⟨hGl, hGr, hG⟩ := twoBarrierPoissonSum_satisfies_system hp A hlr
  have hv_le_G : ∀ m x, l ≤ x → x ≤ r → v m x ≤ twoBarrierPoissonSum p A l r x := by
    intro m; induction m with
    | zero =>
      intro x hlx hxr
      rw [show v 0 x = 0 from by dsimp only [v, H]; simp]
      exact Finset.sum_nonneg fun j hj ↦ by
        obtain ⟨hlj, hjr⟩ := Finset.mem_Ioo.mp hj; rw [weightedSpeedMeasure_def]
        exact mul_nonneg (mul_nonneg (hA j) (weightedSpeedMeasure_coeff_nonneg hp j))
          (twoBarrierGreensKernel_nonneg hp hlx hxr hlj hjr)
    | succ m ih =>
      intro x hlx hxr
      rcases eq_or_lt_of_le hlx with hxl | hlx'
      · rw [← hxl, hv_bdry (m + 1) l (Or.inl rfl), hGl]
      · rcases eq_or_lt_of_le hxr with hxr_eq | hxr'
        · rw [hxr_eq, hv_bdry (m + 1) r (Or.inr rfl), hGr]
        · rw [hv_step m x hlx' hxr', hG x hlx' hxr']
          obtain ⟨hp0, hp1⟩ := hp.2 x (by omega)
          nlinarith [ih (x + 1) (by omega) (by omega), ih (x - 1) (by omega) (by omega)]
  have hHfull_meas : Measurable Hfull :=
    hsum_meas (fun ω ↦ (τ ω).untopD 0) ((measurable_of_countable _).comp hτ_meas)
  have hHfull_nn : ∀ ω, 0 ≤ Hfull ω := fun ω ↦ Finset.sum_nonneg fun k _ ↦ hAt_nn (ω k)
  have hH_le_full : ∀ m ω, H m ω ≤ Hfull ω := fun m ω ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_right _ _))
      fun k _ _ ↦ hAt_nn (ω k)
  have hHfull_int : ∀ x, l ≤ x → x ≤ r → Integrable Hfull (P x) := fun x hlx hxr ↦ by
    refine ⟨hHfull_meas.aestronglyMeasurable, ?_⟩; rw [hasFiniteIntegral_def]
    have heq_enorm : (fun ω ↦ ‖Hfull ω‖ₑ) = fun ω ↦ ⨆ m : ℕ, ENNReal.ofReal (H m ω) := by
      ext ω; rw [Real.eNorm_eq_ofReal (hHfull_nn ω)]
      exact le_antisymm (le_iSup_of_le ((τ ω).untopD 0) (by dsimp only [H, Hfull]; rw [min_self]))
        (iSup_le fun m ↦ ENNReal.ofReal_le_ofReal (hH_le_full m ω))
    rw [heq_enorm, lintegral_iSup (fun m ↦ (hH_meas m).ennreal_ofReal)
      (fun a b hab ω ↦ ENNReal.ofReal_le_ofReal (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (min_le_min_right _ hab)) fun k _ _ ↦ hAt_nn (ω k)))]
    refine lt_of_le_of_lt (iSup_le fun m ↦ ?_)
      (ENNReal.ofReal_lt_top (r := twoBarrierPoissonSum p A l r x))
    rw [← ofReal_integral_eq_lintegral_ofReal (hH_int m _) (Filter.Eventually.of_forall (hH_nn m))]
    exact ENNReal.ofReal_le_ofReal (hv_le_G m x hlx hxr)
  let vlim : ℕ → ℝ := fun x ↦ ∫ ω, Hfull ω ∂(P x)
  have hv_tend : ∀ x, l ≤ x → x ≤ r → Tendsto (fun m ↦ v m x) atTop (𝓝 (vlim x)) :=
    fun x hlx hxr ↦ tendsto_integral_of_dominated_convergence Hfull
      (fun m ↦ (hH_meas m).aestronglyMeasurable) (hHfull_int x hlx hxr)
      (fun m ↦ Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hH_nn m ω)]; exact hH_le_full m ω)
      (Filter.Eventually.of_forall fun ω ↦ tendsto_atTop_of_eventually_const fun m hm ↦ by
        dsimp only [H, Hfull]; rw [min_eq_right hm])
  have hvlim_l : vlim l = 0 := tendsto_nhds_unique (hv_tend l le_rfl hlr.le)
    (by simp_rw [hv_bdry _ l (Or.inl rfl)]; exact tendsto_const_nhds)
  have hvlim_r : vlim r = 0 := tendsto_nhds_unique (hv_tend r hlr.le le_rfl)
    (by simp_rw [hv_bdry _ r (Or.inr rfl)]; exact tendsto_const_nhds)
  have hvlim_step : ∀ x, l < x → x < r →
      vlim x = A x + p x * vlim (x + 1) + (1 - p x) * vlim (x - 1) := fun x hlx hxr ↦ by
    have hlhs := (hv_tend x hlx.le hxr.le).comp (tendsto_add_atTop_nat 1)
    have hrhs := ((tendsto_const_nhds (x := A x)).add
      ((hv_tend (x + 1) (by omega) (by omega)).const_mul (p x))).add
      ((hv_tend (x - 1) (by omega) (by omega)).const_mul (1 - p x))
    exact tendsto_nhds_unique (hlhs.congr fun m ↦ hv_step m x hlx hxr)
      (by simpa [mul_comm] using hrhs)
  rw [← twoBarrierSystem_unique hp A l r hvlim_l hvlim_r hvlim_step hli hir]
  dsimp only [vlim]; refine integral_congr_ae ?_
  filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (κ := κ) i,
    ae_markovChainLaw_nearestNeighbor hp (Measure.dirac i),
    ae_hittingAfter_pair_ne_top hp hli hir hlr] with ω hω0 hnn hfin
  by_cases hi_bdry : i = l ∨ i = r
  · have h0 : τ ω = 0 := le_bot_iff.mp (hittingAfter_le_of_mem le_rfl (by simp [hω0, hi_bdry]))
    dsimp only [τ] at h0; dsimp only [Hfull, τ]; simp [h0]
  · have hli' : l < i := lt_of_le_of_ne hli fun h ↦ hi_bdry (Or.inl h.symm)
    have hir' : i < r := lt_of_le_of_ne hir fun h ↦ hi_bdry (Or.inr h)
    dsimp only [Hfull]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < (τ ω).untopD 0 := Finset.mem_range.mp hk
    have hnot_hit : ∀ j ≤ k, ω j ∉ ({l, r} : Set ℕ) := fun j hjk hj ↦ by
      have hle_j : τ ω ≤ (j : WithTop ℕ) :=
        hittingAfter_le_of_mem (u := fun m (w : ℕ → ℕ) ↦ w m) (Nat.zero_le j) hj
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfin
      dsimp only [τ] at hle_j hk_lt
      have htj : t ≤ j := by simpa [← ht] using hle_j
      rw [← ht, WithTop.untopD_coe] at hk_lt; omega
    have hnn' := (isNearestNeighborPath_iff _).mp hnn
    have hkl : l < ω k := by
      by_contra! hle
      obtain ⟨j, hjk, hj⟩ := nearestNeighbor_intermediate hnn' (Or.inl ⟨hle, hω0 ▸ hli'.le⟩) rfl
      exact hnot_hit j hjk (Or.inl hj)
    have hkr : ω k < r := by
      by_contra! hge
      obtain ⟨j, hjk, hj⟩ := nearestNeighbor_intermediate hnn' (Or.inr ⟨hω0 ▸ hir'.le, hge⟩) rfl
      exact hnot_hit j hjk (Or.inr hj)
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hkl, hkr⟩ h

/-! ### 5. Visit Profit Weights and Single-Barrier Kernel Decomposition -/

/-- Visit-profit weight `y_j = ν_j (u_j - u_l)` for `l < j`. -/
noncomputable def visitProfitWeight (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ)
    (l j : ℕ) : ℝ :=
  speedMeasure p μPlus μMinus j * (canonicalScale p j - canonicalScale p l)

/-- Definitional expansion of `visitProfitWeight`. -/
theorem visitProfitWeight_def (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ) (l j : ℕ) :
    visitProfitWeight p μPlus μMinus l j =
      speedMeasure p μPlus μMinus j * (canonicalScale p j - canonicalScale p l) := (rfl)

/-- Scale-increment expansion `y_j = ν_j ∑_{k=l}^{j-1} δ_k` for `l ≤ j`. -/
theorem visitProfitWeight_eq_sum_scaleStep (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ)
    {l j : ℕ} (hlj : l ≤ j) :
    visitProfitWeight p μPlus μMinus l j =
      speedMeasure p μPlus μMinus j * ∑ k ∈ Finset.Ico l j, scaleStep p k := by
  rw [visitProfitWeight_def]
  simp_rw [canonicalScale_def, birthDeathScale_def, ← scaleStep_def]
  rw [Finset.sum_Ico_eq_sub _ hlj]

/-- Single-barrier probability factorization of `G_i^{l,r}` in terms of `visitProfitWeight`. -/
theorem twoBarrierPoissonSum_jumpLaplaceDefect_eq_sum_visitProfitWeight
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) (μPlus μMinus : ℕ → Measure ℝ) (l r i : ℕ) :
    twoBarrierPoissonSum p (jumpLaplaceDefect p μPlus μMinus) l r i =
      ∑ j ∈ Finset.Ioo l r, visitProfitWeight p μPlus μMinus l j *
        ((canonicalScale p (min i j) - canonicalScale p l) /
          (canonicalScale p j - canonicalScale p l)) *
        ((canonicalScale p r - canonicalScale p (max i j)) /
          (canonicalScale p r - canonicalScale p l)) := by
  rw [twoBarrierPoissonSum_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hlj, _⟩ := Finset.mem_Ioo.mp hj
  have hjl_ne : (canonicalScale p j - canonicalScale p l) ≠ 0 :=
    (sub_pos.mpr (canonicalScale_strictMono hp hlj)).ne'
  rw [weightedSpeedMeasure_jumpLaplaceDefect, visitProfitWeight_def, twoBarrierGreensKernel_def]
  field_simp [hjl_ne]

end Papers.arxiv_2511_11076
