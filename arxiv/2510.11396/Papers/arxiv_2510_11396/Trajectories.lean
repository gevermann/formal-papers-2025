module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Bouhmady, Othman Cherkaoui Dekkaki,
   "Hamilton-Jacobi Reachability for Viability Analysis of Constrained Waste-to-Energy Systems
   under Adversarial Uncertainty", arXiv:2510.11396, https://arxiv.org/abs/2510.11396, DOI:
   https://doi.org/10.1016/j.ejcon.2026.101501. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11396.Defs
public import TauCeti.Analysis.ODE.Caratheodory

import PaperLib.Optimization.Control.TrajectoryCompactness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Waste-to-Energy Carathéodory Trajectories, Positivity, A Priori Bounds, and Weak Continuity

Nonlinear Carathéodory ODE well-posedness and solution theory for the three-dimensional WtE
control system of Bouhmady and Cherkaoui Dekkaki (`arXiv:2510.11396`, Sections 2 and 3.1).

## Main declarations (all inside `namespace Papers.arxiv_2510_11396`)

- **General nonlinear Carathéodory ODE well-posedness**:
  `exists_caratheodory_sol_on_Icc_of_lipschitz`, `eqOn_caratheodory_sol_of_lipschitz`.
- **Exact WtE Carathéodory trajectories**:
  `wteTraj`, `wteTraj_def`, `wteTraj_self`, `continuousOn_wteTraj`, `wteTraj_eq_picard`,
  `eqOn_wteTraj_of_picard`, `wteTraj_congr_ae`, `wteTraj_trans`,
  `hasDerivAt_wteTraj_of_continuousAt`.
- **Variation of constants, positivity, and a priori bounds**:
  `wteTraj_one_eq_variation`, `wteTraj_one_nonneg`, `wteTraj_one_le`, `wteTraj_zero_nonneg`,
  `wteTrajBound`, `wteTrajBound_def`, `wteTrajBound_nonneg`, `wteTrajBound_mono`,
  `wteDomainTrajBound`, `wteDomainTrajBound_def`, `wteDomainTrajBound_nonneg`, `norm_wteTraj_le`,
  `norm_wteTraj_le_domain`.
- **Clamped WtE trajectories and bounded coincidence**:
  `wteClampedTraj`, `wteClampedTraj_def`, `wteClampedTraj_self`, `continuousOn_wteClampedTraj`,
  `wteClampedTraj_eq_picard`, `eqOn_wteClampedTraj_of_picard`, `wteClampedTraj_congr_ae`,
  `wteClampedTraj_trans`, `norm_wteClampedTraj_sub_le_of_init`,
  `norm_wteClampedTraj_time_sub_le`, `wteClampedTraj_eq_wteTraj_of_bound`.
- **Weak-$*$ $L^\infty$ control continuity and concrete trajectory witness**:
  `tendstoUniformlyOn_wteTraj_of_weak`, `table2Params_wteTraj_witness`.

## Source correspondence

Formalizes trajectory existence, uniqueness, positivity, and continuity underlying
`elsarticle-template-num.tex`:
- Section 2: exact Carathéodory trajectories
  `wteTraj` for measurable controls `u ∈ 𝒰` and disturbances `η ∈ 𝒜`, positivity of `x(t)` and
  `K(t)`, and explicit a priori bounds.
- Section 3.1: clamped Lipschitz trajectories `wteClampedTraj` under (A1),
  continuous dependence on initial states, time Lipschitz continuity, coincidence with `wteTraj`
  on bounded balls, and uniform convergence under weak-$*$ $L^\infty$ control convergence.

## Formalization Notes

- In Section 3.1, assumption (A1) describes $f$ as uniformly Lipschitz with linear growth; due to
  the bilinear term $q K x$, $f$ is locally Lipschitz and globally well-posed on $\mathbb{R}^3$
  via its upper-triangular cascade (`wteTraj`), while global uniform Lipschitz and sensitivity
  bounds hold for `wteClampedTraj` and coincide with `wteTraj` when `wteTrajBound p T ‖y‖ ≤ R`.
- While $x(t) \ge 0$ and $K(t) \ge 0$ are preserved from nonnegative initial states, cumulative
  energy $E(t)$ may become negative when $x(t)$ is small due to $-\alpha_K K(t)$.
-/

@[expose] public section

namespace Papers.arxiv_2510_11396

open Filter Function MeasureTheory Set
open scoped Nat NNReal Topology

/-! ### 1. General Nonlinear Carathéodory ODE Well-Posedness on `[a, b]` -/

section CaratheodoryNonlinear

variable {E : Type*} [NormedAddCommGroup E]

private lemma integrableOn_nl_Icc {g : ℝ → E → E} {a b M : ℝ} (hab : a ≤ b)
    (hg_meas : ∀ y : C(Icc a b, E),
      AEStronglyMeasurable (fun s ↦ g s (IccExtend hab y s)) (volume.restrict (Ioo a b)))
    (hg_bdd : ∀ᵐ s ∂volume.restrict (Ioo a b), ∀ x : E, ‖g s x‖ ≤ M) (y : C(Icc a b, E)) :
    IntegrableOn (fun s ↦ g s (IccExtend hab y s)) (Icc a b) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioo]
  refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := max M 0)).mono' (hg_meas y) ?_
  filter_upwards [hg_bdd] with s hs; exact (hs _).trans (le_max_left M 0)

variable [NormedSpace ℝ E]

private noncomputable def nlNext {g : ℝ → E → E} {a b M : ℝ} (hab : a ≤ b)
    (hg_meas : ∀ y : C(Icc a b, E),
      AEStronglyMeasurable (fun s ↦ g s (IccExtend hab y s)) (volume.restrict (Ioo a b)))
    (hg_bdd : ∀ᵐ s ∂volume.restrict (Ioo a b), ∀ x : E, ‖g s x‖ ≤ M)
    (z₀ : E) (y : C(Icc a b, E)) : C(Icc a b, E) where
  toFun t := ODE.picard g a z₀ (IccExtend hab y) t
  continuous_toFun := by
    have hI : IntegrableOn (fun s ↦ g s (IccExtend hab y s)) (uIcc a b) := by
      rw [uIcc_of_le hab]; exact integrableOn_nl_Icc hab hg_meas hg_bdd y
    have h := intervalIntegral.continuousOn_primitive_interval hI
    rw [uIcc_of_le hab] at h
    exact (continuousOn_const.add h).comp_continuous continuous_subtype_val Subtype.prop

private lemma dist_iterate_nlNext_apply_le {g : ℝ → E → E} {a b M : ℝ} {L : ℝ≥0} (hab : a ≤ b)
    (hg_meas : ∀ y : C(Icc a b, E),
      AEStronglyMeasurable (fun s ↦ g s (IccExtend hab y s)) (volume.restrict (Ioo a b)))
    (hg_bdd : ∀ᵐ s ∂volume.restrict (Ioo a b), ∀ x : E, ‖g s x‖ ≤ M)
    (hg_lip : ∀ᵐ s ∂volume.restrict (Ioo a b), LipschitzWith L (g s))
    (z₀ : E) (n : ℕ) (y z : C(Icc a b, E)) (t : Icc a b) :
    dist ((nlNext hab hg_meas hg_bdd z₀)^[n] y t) ((nlNext hab hg_meas hg_bdd z₀)^[n] z t) ≤
      ((L : ℝ) * (t - a)) ^ n / n ! * dist y z := by
  induction n generalizing t with
  | zero => simpa using ContinuousMap.dist_apply_le_dist (f := y) (g := z) t
  | succ n ih =>
    set Y := (nlNext hab hg_meas hg_bdd z₀)^[n] y
    set Z := (nlNext hab hg_meas hg_bdd z₀)^[n] z
    have hint : ∀ W : C(Icc a b, E),
        IntervalIntegrable (fun s ↦ g s (IccExtend hab W s)) volume a t := fun W ↦
      (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr
        ((integrableOn_nl_Icc hab hg_meas hg_bdd W).mono_set (Icc_subset_Icc_right t.2.2))
    have hLae : ∀ᵐ s, s ∈ Ioc a b → LipschitzWith L (g s) := by
      rwa [← ae_restrict_iff' measurableSet_Ioc, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    rw [iterate_succ_apply', iterate_succ_apply', dist_eq_norm]
    change ‖ODE.picard g a z₀ (IccExtend hab Y) t - ODE.picard g a z₀ (IccExtend hab Z) t‖ ≤ _
    rw [ODE.picard_apply, ODE.picard_apply, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (hint Y) (hint Z)]
    calc ‖∫ s in a..(t : ℝ), (g s (IccExtend hab Y s) - g s (IccExtend hab Z s))‖
        ≤ ∫ s in a..(t : ℝ), (L : ℝ) * (((L : ℝ) * (s - a)) ^ n / n ! * dist y z) := by
          refine intervalIntegral.norm_integral_le_of_norm_le t.2.1 ?_
            (Continuous.intervalIntegrable (by fun_prop) _ _)
          filter_upwards [hLae] with s hs hst
          have hs' : s ∈ Icc a b := ⟨hst.1.le, hst.2.trans t.2.2⟩
          rw [IccExtend_of_mem hab _ hs', IccExtend_of_mem hab _ hs', ← dist_eq_norm]
          exact ((hs ⟨hst.1, hst.2.trans t.2.2⟩).dist_le_mul _ _).trans
            (mul_le_mul_of_nonneg_left (ih ⟨s, hs'⟩) L.2)
      _ = ((L : ℝ) * (t - a)) ^ (n + 1) / (n + 1)! * dist y z := by
          have hmul : ∫ s in a..(t : ℝ), (L : ℝ) * (((L : ℝ) * (s - a)) ^ n / n ! * dist y z) =
              (L : ℝ) ^ (n + 1) * dist y z / n ! * ∫ s in a..(t : ℝ), (s - a) ^ n := by
            rw [← intervalIntegral.integral_const_mul]; congr 1; ext s; rw [mul_pow, pow_succ]; ring
          rw [hmul, intervalIntegral.integral_comp_sub_right (fun s ↦ s ^ n), integral_pow,
            sub_self, zero_pow n.succ_ne_zero, sub_zero, Nat.factorial_succ, mul_pow]
          push_cast; field_simp

private lemma exists_contractingWith_iterate_nlNext {g : ℝ → E → E} {a b M : ℝ} {L : ℝ≥0}
    (hab : a ≤ b)
    (hg_meas : ∀ y : C(Icc a b, E),
      AEStronglyMeasurable (fun s ↦ g s (IccExtend hab y s)) (volume.restrict (Ioo a b)))
    (hg_bdd : ∀ᵐ s ∂volume.restrict (Ioo a b), ∀ x : E, ‖g s x‖ ≤ M)
    (hg_lip : ∀ᵐ s ∂volume.restrict (Ioo a b), LipschitzWith L (g s)) (z₀ : E) :
    ∃ (n : ℕ) (C : ℝ≥0), ContractingWith C (nlNext hab hg_meas hg_bdd z₀)^[n] := by
  obtain ⟨n, hn⟩ := FloorSemiring.tendsto_pow_div_factorial_atTop ((L : ℝ) * (b - a))
    |>.eventually (gt_mem_nhds zero_lt_one) |>.exists
  have h₀ : 0 ≤ ((L : ℝ) * (b - a)) ^ n / n ! := by
    have : 0 ≤ b - a := sub_nonneg.mpr hab; positivity
  refine ⟨n, (((L : ℝ) * (b - a)) ^ n / n !).toNNReal, Real.toNNReal_lt_one.mpr hn,
    LipschitzWith.of_dist_le_mul fun y z ↦ ?_⟩
  rw [Real.coe_toNNReal _ h₀, ContinuousMap.dist_le (by positivity)]; intro t
  refine (dist_iterate_nlNext_apply_le hab hg_meas hg_bdd hg_lip z₀ n y z t).trans ?_
  have h₁ : 0 ≤ (L : ℝ) * (t - a) := mul_nonneg L.2 (sub_nonneg.mpr t.2.1)
  have h₂ : (L : ℝ) * (t - a) ≤ (L : ℝ) * (b - a) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right t.2.2 a) L.2
  gcongr

private lemma isFixedPt_nlNext {g : ℝ → E → E} {a b M : ℝ} (hab : a ≤ b)
    (hg_meas : ∀ y : C(Icc a b, E),
      AEStronglyMeasurable (fun s ↦ g s (IccExtend hab y s)) (volume.restrict (Ioo a b)))
    (hg_bdd : ∀ᵐ s ∂volume.restrict (Ioo a b), ∀ x : E, ‖g s x‖ ≤ M)
    {z₀ : E} {z : ℝ → E} (hz : ContinuousOn z (Icc a b))
    (h : ∀ t ∈ Icc a b, z t = ODE.picard g a z₀ z t) :
    IsFixedPt (nlNext hab hg_meas hg_bdd z₀) ⟨(Icc a b).domRestrict z, hz.domRestrict⟩ := by
  ext t
  change ODE.picard g a z₀ (IccExtend hab
    (⟨(Icc a b).domRestrict z, hz.domRestrict⟩ : C(Icc a b, E))) t = z t
  rw [h t t.2, ODE.picard_apply, ODE.picard_apply]
  congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
  simp [IccExtend_of_mem hab _ (uIcc_subset_Icc ⟨le_rfl, hab⟩ t.2 hs)]

/-- **Carathéodory existence theorem for globally Lipschitz measurable vector fields on `[a, b]`.**
Given `a ≤ b` and `g : ℝ → E → E` on a Banach space `E` such that `s ↦ g s (y s)` is
a.e. strongly measurable on `(a, b)` for every continuous curve `y` on `[a, b]`, `‖g s x‖ ≤ M`
a.e. on `(a, b)`, and `g s` is uniformly `L`-Lipschitz a.e. on `(a, b)`, there exists a continuous
curve `z` on `[a, b]` with `z a = z₀` solving the Picard integral equation on `[a, b]`. -/
theorem exists_caratheodory_sol_on_Icc_of_lipschitz [CompleteSpace E]
    {g : ℝ → E → E} {a b M : ℝ} {L : ℝ≥0} (hab : a ≤ b)
    (hg_meas : ∀ y : C(Icc a b, E),
      AEStronglyMeasurable (fun s ↦ g s (IccExtend hab y s)) (volume.restrict (Ioo a b)))
    (hg_bdd : ∀ᵐ s ∂volume.restrict (Ioo a b), ∀ x : E, ‖g s x‖ ≤ M)
    (hg_lip : ∀ᵐ s ∂volume.restrict (Ioo a b), LipschitzWith L (g s)) (z₀ : E) :
    ∃ z : ℝ → E, ContinuousOn z (Icc a b) ∧ z a = z₀ ∧
      ∀ t ∈ Icc a b, z t = ODE.picard g a z₀ z t := by
  obtain ⟨_, _, hC⟩ := exists_contractingWith_iterate_nlNext hab hg_meas hg_bdd hg_lip z₀
  obtain ⟨y, hy⟩ : ∃ y, IsFixedPt (nlNext hab hg_meas hg_bdd z₀) y :=
    ⟨_, hC.isFixedPt_fixedPoint_iterate⟩
  have hsol : ∀ t ∈ Icc a b, IccExtend hab y t = ODE.picard g a z₀ (IccExtend hab y) t := by
    intro t ht; rw [IccExtend_of_mem hab _ ht]; (conv_lhs => rw [← hy]); rfl
  exact ⟨IccExtend hab y, y.continuous.Icc_extend'.continuousOn,
    by simpa using hsol a (left_mem_Icc.mpr hab), hsol⟩

/-- **Carathéodory uniqueness theorem for globally Lipschitz measurable vector fields on
`[a, b]`.** Any two curves continuous on `[a, b]` solving `z t = ODE.picard g a z₀ z t` on
`[a, b]` coincide on `[a, b]`. -/
theorem eqOn_caratheodory_sol_of_lipschitz {g : ℝ → E → E} {a b M : ℝ} {L : ℝ≥0} (hab : a ≤ b)
    (hg_meas : ∀ y : C(Icc a b, E),
      AEStronglyMeasurable (fun s ↦ g s (IccExtend hab y s)) (volume.restrict (Ioo a b)))
    (hg_bdd : ∀ᵐ s ∂volume.restrict (Ioo a b), ∀ x : E, ‖g s x‖ ≤ M)
    (hg_lip : ∀ᵐ s ∂volume.restrict (Ioo a b), LipschitzWith L (g s))
    {z₀ : E} {z₁ z₂ : ℝ → E} (hz₁ : ContinuousOn z₁ (Icc a b)) (hz₂ : ContinuousOn z₂ (Icc a b))
    (h₁ : ∀ t ∈ Icc a b, z₁ t = ODE.picard g a z₀ z₁ t)
    (h₂ : ∀ t ∈ Icc a b, z₂ t = ODE.picard g a z₀ z₂ t) :
    EqOn z₁ z₂ (Icc a b) := by
  obtain ⟨n, _, hC⟩ := exists_contractingWith_iterate_nlNext hab hg_meas hg_bdd hg_lip z₀
  have hfix := hC.fixedPoint_unique' ((isFixedPt_nlNext hab hg_meas hg_bdd hz₁ h₁).iterate n)
    ((isFixedPt_nlNext hab hg_meas hg_bdd hz₂ h₂).iterate n)
  exact fun t ht ↦ congr($hfix ⟨t, ht⟩)

end CaratheodoryNonlinear

/-! ### 2. Exact (Unclamped) WtE Carathéodory Trajectories -/

section Helpers

private lemma norm_state3_le_sum_abs (z : State3) : ‖z‖ ≤ |z 0| + |z 1| + |z 2| := by
  have hsq : ‖z‖ ^ 2 ≤ (|z 0| + |z 1| + |z 2|) ^ 2 := by
    conv_lhs => rw [state3_eq_mkState3 z]
    rw [norm_mkState3_sq]
    nlinarith [abs_nonneg (z 0), abs_nonneg (z 1), abs_nonneg (z 2),
      sq_abs (z 0), sq_abs (z 1), sq_abs (z 2)]
  exact (sq_le_sq₀ (norm_nonneg z) (by positivity)).mp hsq

private lemma continuousOn_coord {a b : ℝ} {z : ℝ → State3} (hz : ContinuousOn z (Icc a b))
    (i : Fin 3) : ContinuousOn (fun τ ↦ z τ i) (Icc a b) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp_continuousOn hz

private lemma intervalIntegral_state3_apply {f : ℝ → State3} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (i : Fin 3) :
    (∫ τ in a..b, f τ) i = ∫ τ in a..b, f τ i :=
  (ContinuousLinearMap.intervalIntegral_comp_comm
    (L := (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i : State3 →L[ℝ] ℝ)) hf).symm

private lemma intervalIntegrable_of_Icc_sub {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {t₀ s T : ℝ} (hs : s ∈ Icc t₀ T) (hg : IntegrableOn g (Icc t₀ T)) :
    IntervalIntegrable g volume t₀ s :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
    (hg.mono_set (Icc_subset_Icc_right hs.2))

private lemma control_mem_Icc (p : WteParams) {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) {u : ℝ → ℝ × ℝ}
    (hu : IsAdmissibleControl p u) {τ : ℝ} (hτ : τ ∈ Icc t₀ T) : u τ ∈ controlBox p :=
  ((isAdmissibleControl_iff p u).mp hu).2 τ (ht₀.trans hτ.1)

private lemma disturb_mem_Icc (p : WteParams) {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) {η : ℝ → ℝ}
    (hη : IsAdmissibleDisturb p η) {τ : ℝ} (hτ : τ ∈ Icc t₀ T) : η τ ∈ disturbBox p :=
  ((isAdmissibleDisturb_iff p η).mp hη).2 τ (ht₀.trans hτ.1)

private lemma control_fst_mem (p : WteParams) {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) {u : ℝ → ℝ × ℝ}
    (hu : IsAdmissibleControl p u) {τ : ℝ} (hτ : τ ∈ Icc t₀ T) : 0 ≤ (u τ).1 ∧ (u τ).1 ≤ p.qMax :=
  ((mem_controlBox_iff p (u τ)).mp (control_mem_Icc p ht₀ hu hτ)).1

private lemma control_snd_mem (p : WteParams) {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) {u : ℝ → ℝ × ℝ}
    (hu : IsAdmissibleControl p u) {τ : ℝ} (hτ : τ ∈ Icc t₀ T) : 0 ≤ (u τ).2 ∧ (u τ).2 ≤ p.IMax :=
  ((mem_controlBox_iff p (u τ)).mp (control_mem_Icc p ht₀ hu hτ)).2

private lemma disturb_bounds (p : WteParams) {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) {η : ℝ → ℝ}
    (hη : IsAdmissibleDisturb p η) {τ : ℝ} (hτ : τ ∈ Icc t₀ T) :
    p.etaMin ≤ η τ ∧ η τ ≤ p.etaMax :=
  (mem_disturbBox_iff p (η τ)).mp (disturb_mem_Icc p ht₀ hη hτ)

private lemma aesm_control_fst (p : WteParams) {u : ℝ → ℝ × ℝ} (hu : IsAdmissibleControl p u)
    (s : Set ℝ) : AEStronglyMeasurable (fun τ ↦ (u τ).1) (volume.restrict s) :=
  (measurable_fst.comp ((isAdmissibleControl_iff p u).mp hu).1).aestronglyMeasurable.restrict

private lemma aesm_control_snd (p : WteParams) {u : ℝ → ℝ × ℝ} (hu : IsAdmissibleControl p u)
    (s : Set ℝ) : AEStronglyMeasurable (fun τ ↦ (u τ).2) (volume.restrict s) :=
  (measurable_snd.comp ((isAdmissibleControl_iff p u).mp hu).1).aestronglyMeasurable.restrict

private lemma aesm_coord {a b : ℝ} {z : ℝ → State3} (hz : ContinuousOn z (Icc a b)) (i : Fin 3) :
    AEStronglyMeasurable (fun τ ↦ z τ i) (volume.restrict (Icc a b)) :=
  (continuousOn_coord hz i).aestronglyMeasurable measurableSet_Icc

private lemma integrableOn_control_snd (p : WteParams) {t₀ T : ℝ} (ht₀ : 0 ≤ t₀)
    {u : ℝ → ℝ × ℝ} (hu : IsAdmissibleControl p u) :
    IntegrableOn (fun τ ↦ (u τ).2) (Icc t₀ T) := by
  refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := p.IMax)).mono'
    (aesm_control_snd p hu (Icc t₀ T)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  have hb := control_snd_mem p ht₀ hu hτ; rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2

private lemma integrableOn_disturb (p : WteParams) {t₀ T : ℝ} (ht₀ : 0 ≤ t₀)
    {η : ℝ → ℝ} (hη : IsAdmissibleDisturb p η) : IntegrableOn η (Icc t₀ T) := by
  refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := p.etaMax)).mono'
    ((isAdmissibleDisturb_iff p η).mp hη).1.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  have hb := disturb_bounds p ht₀ hη hτ
  rw [Real.norm_eq_abs, abs_of_nonneg (p.etaMin_nonneg.trans hb.1)]; exact hb.2

private lemma integrableOn_wteField (p : WteParams) {t₀ T : ℝ} (ht₀ : 0 ≤ t₀)
    {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ} (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η)
    {z : ℝ → State3} (hz : ContinuousOn z (Icc t₀ T)) :
    IntegrableOn (fun τ ↦ wteField p (z τ) (η τ) (u τ)) (Icc t₀ T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  have hmeas : AEStronglyMeasurable (fun τ ↦ wteField p (z τ) (η τ) (u τ))
      (volume.restrict (Icc t₀ T)) :=
    (continuous_wteField p).comp_aestronglyMeasurable
      ((hz.aestronglyMeasurable measurableSet_Icc).prodMk
        (((isAdmissibleDisturb_iff p η).mp hη).1.aestronglyMeasurable.restrict.prodMk
          ((isAdmissibleControl_iff p u).mp hu).1.aestronglyMeasurable.restrict))
  refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := wteClampedBound p (max C 0))).mono'
    hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  have hle : ‖z τ‖ ≤ max C 0 := (hC τ hτ).trans (le_max_left C 0)
  rw [wteField_eq_wteClampedField_of_norm_le p (le_max_right C 0) hle]
  exact norm_wteClampedField_le p (le_max_right C 0) (z τ) (disturb_mem_Icc p ht₀ hη hτ)
    (control_mem_Icc p ht₀ hu hτ)

private lemma norm_integral_sub_le_const_mul_abs {a b C : ℝ} {g : ℝ → State3}
    (hg_int : IntegrableOn g (Icc a b)) (hg_b : ∀ τ ∈ Icc a b, ‖g τ‖ ≤ C) :
    ∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b,
      ‖(∫ τ in a..s₁, g τ) - (∫ τ in a..s₂, g τ)‖ ≤ C * |s₁ - s₂| := by
  have hle : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      ‖(∫ τ in a..y, g τ) - (∫ τ in a..x, g τ)‖ ≤ C * (y - x) := fun x hx y hy hxy ↦ by
    have h1 := intervalIntegrable_of_Icc_sub hx hg_int
    have h2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr
      (hg_int.mono_set (Icc_subset_Icc hx.1 hy.2))
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, add_sub_cancel_left]
    refine (intervalIntegral.norm_integral_le_of_norm_le hxy ?_ intervalIntegrable_const).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
    filter_upwards with τ hτ; exact hg_b τ ⟨hx.1.trans hτ.1.le, hτ.2.trans hy.2⟩
  intro s₁ hs₁ s₂ hs₂
  rcases le_total s₁ s₂ with h12 | h21
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)]; exact hle s₁ hs₁ s₂ hs₂ h12
  · rw [abs_of_nonneg (sub_nonneg.mpr h21)]; exact hle s₂ hs₂ s₁ hs₁ h21

private lemma integral_congr_ae_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t₀ T s : ℝ} (hs : s ∈ Icc t₀ T) {u₁ u₂ : ℝ → ℝ × ℝ} {η₁ η₂ : ℝ → ℝ}
    (hu_ae : u₁ =ᵐ[volume.restrict (Icc t₀ T)] u₂)
    (hη_ae : η₁ =ᵐ[volume.restrict (Icc t₀ T)] η₂) (F : ℝ → ℝ × ℝ → ℝ → E) :
    ∫ τ in t₀..s, F τ (u₁ τ) (η₁ τ) = ∫ τ in t₀..s, F τ (u₂ τ) (η₂ τ) := by
  refine intervalIntegral.integral_congr_ae ?_
  have hsub : Ioc t₀ s ⊆ Icc t₀ T := fun τ hτ ↦ ⟨hτ.1.le, hτ.2.trans hs.2⟩
  have hae := (ae_restrict_of_ae_restrict_of_subset hsub hu_ae).and
    (ae_restrict_of_ae_restrict_of_subset hsub hη_ae)
  rw [ae_restrict_iff' measurableSet_Ioc] at hae
  filter_upwards [hae] with τ hτ hmem
  rw [uIoc_of_le hs.1] at hmem; obtain ⟨h1, h2⟩ := hτ hmem; rw [h1, h2]

end Helpers

section WtETrajCascade

private lemma norm_smul_id_le (c : ℝ) : ‖c • ContinuousLinearMap.id ℝ ℝ‖ ≤ |c| :=
  ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg c) fun r ↦ by
    rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      Real.norm_eq_abs]

private lemma const_damping_op_hyp {c : ℝ} (hc : 0 < c) (s : Set ℝ) :
    AEStronglyMeasurable (fun _ : ℝ ↦ (-c) • ContinuousLinearMap.id ℝ ℝ) (volume.restrict s) ∧
      ∀ᵐ _ ∂volume.restrict s, ‖(-c) • ContinuousLinearMap.id ℝ ℝ‖ ≤ c :=
  ⟨aestronglyMeasurable_const, Eventually.of_forall fun _ ↦
    (norm_smul_id_le (-c)).trans_eq (by rw [abs_neg, abs_of_pos hc])⟩

private lemma x_cascade_op_hyp (p : WteParams) {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) {u : ℝ → ℝ × ℝ}
    (hu : IsAdmissibleControl p u) {K : ℝ → ℝ} (hK : ContinuousOn K (Icc t₀ T)) :
    ∃ Lx : ℝ, AEStronglyMeasurable
        (fun τ ↦ (-(p.beta + (u τ).1 * K τ)) • ContinuousLinearMap.id ℝ ℝ)
        (volume.restrict (Ioo t₀ T)) ∧
      ∀ᵐ τ ∂volume.restrict (Ioo t₀ T),
        ‖(-(p.beta + (u τ).1 * K τ)) • ContinuousLinearMap.id ℝ ℝ‖ ≤ Lx := by
  obtain ⟨CK, hCK⟩ := isCompact_Icc.exists_bound_of_continuousOn hK
  refine ⟨p.beta + p.qMax * max CK 0,
    (continuous_id.smul continuous_const).comp_aestronglyMeasurable
      (aestronglyMeasurable_const.add ((aesm_control_fst p hu (Ioo t₀ T)).mul
        ((hK.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo))).neg, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  have hq := control_fst_mem p ht₀ hu (Ioo_subset_Icc_self hτ)
  refine (norm_smul_id_le _).trans ?_
  rw [abs_neg]
  calc |p.beta + (u τ).1 * K τ| ≤ p.beta + (u τ).1 * |K τ| := by
        simpa only [abs_of_nonneg p.beta_nonneg, abs_mul, abs_of_nonneg hq.1] using
          abs_add_le p.beta ((u τ).1 * K τ)
    _ ≤ p.beta + p.qMax * max CK 0 := by
        gcongr
        · exact p.qMax_nonneg
        · exact hq.2
        · exact (hCK τ (Ioo_subset_Icc_self hτ)).trans (le_max_left CK 0)

private lemma E_cascade_inhom (p : WteParams) {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) {u : ℝ → ℝ × ℝ}
    (hu : IsAdmissibleControl p u) {K x : ℝ → ℝ}
    (hK : ContinuousOn K (Icc t₀ T)) (hx : ContinuousOn x (Icc t₀ T)) :
    IntegrableOn (fun τ ↦ p.mu * (u τ).1 * K τ * x τ - p.alphaK * K τ) (Ioo t₀ T) := by
  obtain ⟨CK, hCK⟩ := isCompact_Icc.exists_bound_of_continuousOn hK
  obtain ⟨Cx, hCx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx
  have hK_m : AEStronglyMeasurable K (volume.restrict (Ioo t₀ T)) :=
    (hK.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hx_m : AEStronglyMeasurable x (volume.restrict (Ioo t₀ T)) :=
    (hx.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hFE_m : AEStronglyMeasurable (fun τ ↦ p.mu * (u τ).1 * K τ * x τ - p.alphaK * K τ)
      (volume.restrict (Ioo t₀ T)) :=
    (((aestronglyMeasurable_const.mul (aesm_control_fst p hu (Ioo t₀ T))).mul hK_m).mul hx_m).sub
      (aestronglyMeasurable_const.mul hK_m)
  have hμ := p.mu_pos.le; have hαK := p.alphaK_nonneg; have hqM := p.qMax_nonneg
  have hCK0 : 0 ≤ max CK 0 := le_max_right CK 0; have hCx0 : 0 ≤ max Cx 0 := le_max_right Cx 0
  refine (integrableOn_const (hs := measure_Ioo_lt_top.ne)
    (C := p.mu * p.qMax * max CK 0 * max Cx 0 + p.alphaK * max CK 0)).mono' hFE_m ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  have hτ' := Ioo_subset_Icc_self hτ; have hq := control_fst_mem p ht₀ hu hτ'
  calc ‖p.mu * (u τ).1 * K τ * x τ - p.alphaK * K τ‖
      ≤ p.mu * (u τ).1 * |K τ| * |x τ| + p.alphaK * |K τ| := by
        refine (abs_sub _ _).trans_eq ?_
        simp only [abs_mul, abs_of_nonneg hμ, abs_of_nonneg hq.1, abs_of_nonneg hαK]
    _ ≤ p.mu * p.qMax * max CK 0 * max Cx 0 + p.alphaK * max CK 0 := by
        gcongr
        · exact hq.2
        · exact (hCK τ hτ').trans (le_max_left CK 0)
        · exact (hCx τ hτ').trans (le_max_left Cx 0)
        · exact (hCK τ hτ').trans (le_max_left CK 0)

private lemma wte_picard_coord_eq (p : WteParams) {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ T)
    (y : State3) {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η)
    {z : ℝ → State3} (hz : ContinuousOn z (Icc t₀ T))
    (hz_eq : ∀ s ∈ Icc t₀ T, z s = ODE.picard (fun τ w ↦ wteField p w (η τ) (u τ)) t₀ y z s)
    (i : Fin 3) {s : ℝ} (hs : s ∈ Icc t₀ T) :
    z s i = y i + ∫ τ in t₀..s, wteField p (z τ) (η τ) (u τ) i := by
  have hint := intervalIntegrable_iff.mpr ((integrableOn_wteField p ht₀ hu hη hz).mono_set
    (uIoc_subset_uIcc.trans (uIcc_subset_Icc (left_mem_Icc.mpr ht) hs)))
  have hi := congrArg (fun w : State3 ↦ w i) (hz_eq s hs)
  rwa [ODE.picard_apply, PiLp.add_apply, intervalIntegral_state3_apply hint i] at hi

private lemma exists_wteField_picard (p : WteParams) {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ T)
    (y : State3) {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η) :
    ∃ z : ℝ → State3, ContinuousOn z (Icc t₀ T) ∧ z t₀ = y ∧
      ∀ s ∈ Icc t₀ T, z s = ODE.picard (fun τ w ↦ wteField p w (η τ) (u τ)) t₀ y z s := by
  have h1 := const_damping_op_hyp p.gamma_pos (Ioo t₀ T)
  obtain ⟨K, hK_cont, hK₀, hK_eq⟩ := TauCeti.exists_continuousOn_eq_forall_mem_Icc_eq_picard
    h1.1 h1.2 ((integrableOn_control_snd p ht₀ hu).mono_set Ioo_subset_Icc_self) (y 1)
  obtain ⟨Lx, hx_m, hx_b⟩ := x_cascade_op_hyp p ht₀ hu hK_cont
  obtain ⟨x, hx_cont, hx₀, hx_eq⟩ := TauCeti.exists_continuousOn_eq_forall_mem_Icc_eq_picard
    hx_m hx_b ((integrableOn_disturb p ht₀ hη).mono_set Ioo_subset_Icc_self) (y 0)
  have h3 := const_damping_op_hyp p.alpha_pos (Ioo t₀ T)
  obtain ⟨E, hE_cont, hE₀, hE_eq⟩ := TauCeti.exists_continuousOn_eq_forall_mem_Icc_eq_picard
    h3.1 h3.2 (E_cascade_inhom p ht₀ hu hK_cont hx_cont) (y 2)
  let z : ℝ → State3 := fun τ ↦ mkState3 (x τ) (K τ) (E τ)
  have hz_cont : ContinuousOn z (Icc t₀ T) :=
    continuous_mkState3.comp_continuousOn (hx_cont.prodMk (hK_cont.prodMk hE_cont))
  refine ⟨z, hz_cont, by ext i; fin_cases i <;> simp [z, hx₀, hK₀, hE₀], fun s hs ↦ ?_⟩
  have hint := intervalIntegrable_iff.mpr ((integrableOn_wteField p ht₀ hu hη hz_cont).mono_set
    (uIoc_subset_uIcc.trans (uIcc_subset_Icc (left_mem_Icc.mpr ht) hs)))
  have h0 : x s = y 0 + ∫ τ in t₀..s, wteField p (z τ) (η τ) (u τ) 0 := by
    rw [hx_eq s hs, ODE.picard_apply]; congr 1
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [wteField_zero]; simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, z,
      mkState3_zero, mkState3_one]; ring
  have h1' : K s = y 1 + ∫ τ in t₀..s, wteField p (z τ) (η τ) (u τ) 1 := by
    rw [hK_eq s hs, ODE.picard_apply]; congr 1
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [wteField_one]; simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, z,
      mkState3_one]; ring
  have h2 : E s = y 2 + ∫ τ in t₀..s, wteField p (z τ) (η τ) (u τ) 2 := by
    rw [hE_eq s hs, ODE.picard_apply]; congr 1
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [wteField_two]; simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, z,
      mkState3_zero, mkState3_one, mkState3_two]; ring
  rw [ODE.picard_apply]; ext i; rw [PiLp.add_apply, intervalIntegral_state3_apply hint i]
  fin_cases i
  · exact h0
  · exact h1'
  · exact h2

private lemma eqOn_of_wteField_picard (p : WteParams) {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ T)
    (y : State3) {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η)
    {z₁ z₂ : ℝ → State3} (hz₁ : ContinuousOn z₁ (Icc t₀ T)) (hz₂ : ContinuousOn z₂ (Icc t₀ T))
    (h₁ : ∀ s ∈ Icc t₀ T, z₁ s = ODE.picard (fun τ w ↦ wteField p w (η τ) (u τ)) t₀ y z₁ s)
    (h₂ : ∀ s ∈ Icc t₀ T, z₂ s = ODE.picard (fun τ w ↦ wteField p w (η τ) (u τ)) t₀ y z₂ s) :
    EqOn z₁ z₂ (Icc t₀ T) := by
  have h1 := const_damping_op_hyp p.gamma_pos (Ioo t₀ T)
  have hK_eq : EqOn (fun τ ↦ z₁ τ 1) (fun τ ↦ z₂ τ 1) (Icc t₀ T) := by
    refine TauCeti.eqOn_of_forall_mem_Icc_eq_picard (x₀ := y 1) h1.1 h1.2
      ((integrableOn_control_snd p ht₀ hu).mono_set Ioo_subset_Icc_self)
      (continuousOn_coord hz₁ 1) (continuousOn_coord hz₂ 1) ?_ ?_
    · intro s hs; rw [ODE.picard_apply, wte_picard_coord_eq p ht₀ ht y hu hη hz₁ h₁ 1 hs]
      congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [wteField_one]; simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; ring
    · intro s hs; rw [ODE.picard_apply, wte_picard_coord_eq p ht₀ ht y hu hη hz₂ h₂ 1 hs]
      congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [wteField_one]; simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; ring
  obtain ⟨Lx, hx_m, hx_b⟩ := x_cascade_op_hyp p ht₀ hu (continuousOn_coord hz₁ 1)
  have hx_eq : EqOn (fun τ ↦ z₁ τ 0) (fun τ ↦ z₂ τ 0) (Icc t₀ T) := by
    refine TauCeti.eqOn_of_forall_mem_Icc_eq_picard (x₀ := y 0) hx_m hx_b
      ((integrableOn_disturb p ht₀ hη).mono_set Ioo_subset_Icc_self)
      (continuousOn_coord hz₁ 0) (continuousOn_coord hz₂ 0) ?_ ?_
    · intro s hs; rw [ODE.picard_apply, wte_picard_coord_eq p ht₀ ht y hu hη hz₁ h₁ 0 hs]
      congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [wteField_zero]; simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; ring
    · intro s hs; rw [ODE.picard_apply, wte_picard_coord_eq p ht₀ ht y hu hη hz₂ h₂ 0 hs]
      congr 1; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      have hKτ : z₁ τ 1 = z₂ τ 1 := hK_eq (uIcc_subset_Icc (left_mem_Icc.mpr ht) hs hτ)
      rw [wteField_zero, hKτ]; simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      ring
  have h3 := const_damping_op_hyp p.alpha_pos (Ioo t₀ T)
  have hE_eq : EqOn (fun τ ↦ z₁ τ 2) (fun τ ↦ z₂ τ 2) (Icc t₀ T) := by
    refine TauCeti.eqOn_of_forall_mem_Icc_eq_picard (x₀ := y 2) h3.1 h3.2
      (E_cascade_inhom p ht₀ hu (continuousOn_coord hz₁ 1) (continuousOn_coord hz₁ 0))
      (continuousOn_coord hz₁ 2) (continuousOn_coord hz₂ 2) ?_ ?_
    · intro s hs; rw [ODE.picard_apply, wte_picard_coord_eq p ht₀ ht y hu hη hz₁ h₁ 2 hs]
      congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [wteField_two]; simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; ring
    · intro s hs; rw [ODE.picard_apply, wte_picard_coord_eq p ht₀ ht y hu hη hz₂ h₂ 2 hs]
      congr 1; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      have hτ' := uIcc_subset_Icc (left_mem_Icc.mpr ht) hs hτ
      have hKτ : z₁ τ 1 = z₂ τ 1 := hK_eq hτ'; have hxτ : z₁ τ 0 = z₂ τ 0 := hx_eq hτ'
      rw [wteField_two, hKτ, hxτ]
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; ring
  intro s hs; ext i; fin_cases i
  · exact hx_eq hs
  · exact hK_eq hs
  · exact hE_eq hs

/-- Unique Carathéodory trajectory of the exact Waste-to-Energy dynamics `wteField` on `[t₀, T]`
starting at `y` under control `u` and disturbance `η`. -/
noncomputable def wteTraj (p : WteParams) (t₀ T : ℝ) (y : State3) (u : ℝ → ℝ × ℝ)
    (η : ℝ → ℝ) : ℝ → State3 :=
  @dite _ (∃ z : ℝ → State3, ContinuousOn z (Icc t₀ T) ∧ z t₀ = y ∧
      ∀ s ∈ Icc t₀ T, z s = ODE.picard (fun τ w ↦ wteField p w (η τ) (u τ)) t₀ y z s)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ fun _ ↦ y)

/-- Definitional formula for `wteTraj`. -/
theorem wteTraj_def (p : WteParams) (t₀ T : ℝ) (y : State3) (u : ℝ → ℝ × ℝ) (η : ℝ → ℝ) :
    wteTraj p t₀ T y u η =
      @dite _ (∃ z : ℝ → State3, ContinuousOn z (Icc t₀ T) ∧ z t₀ = y ∧
          ∀ s ∈ Icc t₀ T, z s = ODE.picard (fun τ w ↦ wteField p w (η τ) (u τ)) t₀ y z s)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ fun _ ↦ y) :=
  rfl

/-- Initial condition `wteTraj p t₀ T y u η t₀ = y`. -/
@[simp, grind =]
theorem wteTraj_self (p : WteParams) (t₀ T : ℝ) (y : State3) (u : ℝ → ℝ × ℝ) (η : ℝ → ℝ) :
    wteTraj p t₀ T y u η t₀ = y := by
  classical
  rw [wteTraj_def]; split_ifs with h
  · exact (Classical.choose_spec h).2.1
  · rfl

/-- Continuity of `wteTraj p t₀ T y u η` on `[t₀, T]`. -/
theorem continuousOn_wteTraj (p : WteParams) {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ T)
    (y : State3) {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η) :
    ContinuousOn (wteTraj p t₀ T y u η) (Icc t₀ T) := by
  have hex := exists_wteField_picard p ht₀ ht y hu hη
  rw [wteTraj_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact (Classical.choose_spec hex).1

/-- Picard integral equation satisfied by `wteTraj p t₀ T y u η` on `[t₀, T]`. -/
theorem wteTraj_eq_picard (p : WteParams) {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ T)
    (y : State3) {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η) :
    ∀ s ∈ Icc t₀ T,
      wteTraj p t₀ T y u η s =
        ODE.picard (fun τ w ↦ wteField p w (η τ) (u τ)) t₀ y (wteTraj p t₀ T y u η) s := by
  have hex := exists_wteField_picard p ht₀ ht y hu hη
  rw [wteTraj_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact (Classical.choose_spec hex).2.2

/-- Uniqueness of exact WtE Carathéodory trajectories on `[t₀, T]`. -/
theorem eqOn_wteTraj_of_picard (p : WteParams) {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ T)
    (y : State3) {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η)
    {z : ℝ → State3} (hz : ContinuousOn z (Icc t₀ T))
    (hz_eq : ∀ s ∈ Icc t₀ T, z s = ODE.picard (fun τ w ↦ wteField p w (η τ) (u τ)) t₀ y z s) :
    EqOn z (wteTraj p t₀ T y u η) (Icc t₀ T) :=
  eqOn_of_wteField_picard p ht₀ ht y hu hη hz (continuousOn_wteTraj p ht₀ ht y hu hη)
    hz_eq (wteTraj_eq_picard p ht₀ ht y hu hη)

/-- Almost-everywhere congruence of `wteTraj` with respect to controls and disturbances. -/
theorem wteTraj_congr_ae (p : WteParams) {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ T)
    (y : State3) {u₁ u₂ : ℝ → ℝ × ℝ} {η₁ η₂ : ℝ → ℝ}
    (hu₁ : IsAdmissibleControl p u₁) (hu₂ : IsAdmissibleControl p u₂)
    (hη₁ : IsAdmissibleDisturb p η₁) (hη₂ : IsAdmissibleDisturb p η₂)
    (hu_ae : u₁ =ᵐ[volume.restrict (Icc t₀ T)] u₂)
    (hη_ae : η₁ =ᵐ[volume.restrict (Icc t₀ T)] η₂) :
    EqOn (wteTraj p t₀ T y u₁ η₁) (wteTraj p t₀ T y u₂ η₂) (Icc t₀ T) := by
  refine eqOn_wteTraj_of_picard p ht₀ ht y hu₂ hη₂
    (continuousOn_wteTraj p ht₀ ht y hu₁ hη₁) fun s hs ↦ ?_
  rw [wteTraj_eq_picard p ht₀ ht y hu₁ hη₁ s hs, ODE.picard_apply, ODE.picard_apply]
  congr 1
  exact integral_congr_ae_pair hs hu_ae hη_ae
    (fun τ w η ↦ wteField p (wteTraj p t₀ T y u₁ η₁ τ) η w)

/-- Semigroup (flow concatenation) property of `wteTraj` on `0 ≤ t₀ ≤ t₁ ≤ T`. -/
theorem wteTraj_trans (p : WteParams) {t₀ t₁ T : ℝ} (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁)
    (ht₁ : t₁ ≤ T) (y : State3) {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η) :
    EqOn (wteTraj p t₁ T (wteTraj p t₀ T y u η t₁) u η)
      (wteTraj p t₀ T y u η) (Icc t₁ T) := by
  have ht := ht₀₁.trans ht₁
  have hz_cont := continuousOn_wteTraj p ht₀ ht y hu hη
  have hz_pic := wteTraj_eq_picard p ht₀ ht y hu hη
  have hint_all := integrableOn_wteField p ht₀ hu hη hz_cont
  refine (eqOn_wteTraj_of_picard p (ht₀.trans ht₀₁) ht₁ (wteTraj p t₀ T y u η t₁) hu hη
    (hz_cont.mono (Icc_subset_Icc_left ht₀₁)) fun s hs ↦ ?_).symm
  have h01 := intervalIntegrable_of_Icc_sub ⟨ht₀₁, ht₁⟩ hint_all
  have h1s := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
    (hint_all.mono_set (Icc_subset_Icc ht₀₁ hs.2))
  rw [ODE.picard_apply, hz_pic s ⟨ht₀₁.trans hs.1, hs.2⟩, hz_pic t₁ ⟨ht₀₁, ht₁⟩,
    ODE.picard_apply, ODE.picard_apply,
    ← intervalIntegral.integral_add_adjacent_intervals h01 h1s]
  abel

/-- Classical differentiability of `wteTraj` at any interior point `s ∈ (t₀, T)` where `u` and
`η` are continuous. -/
theorem hasDerivAt_wteTraj_of_continuousAt (p : WteParams) {t₀ T s : ℝ}
    (ht₀ : 0 ≤ t₀) (hs : s ∈ Ioo t₀ T) (y : State3) {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η)
    (huc : ContinuousAt u s) (hηc : ContinuousAt η s) :
    HasDerivAt (wteTraj p t₀ T y u η) (wteField p (wteTraj p t₀ T y u η s) (η s) (u s)) s := by
  have ht : t₀ ≤ T := (hs.1.trans hs.2).le
  let z := wteTraj p t₀ T y u η
  have hz_cont := continuousOn_wteTraj p ht₀ ht y hu hη
  have hz_pic := wteTraj_eq_picard p ht₀ ht y hu hη
  have hmeas_at := AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
    (integrableOn_wteField p ht₀ hu hη hz_cont).aestronglyMeasurable (Icc_mem_nhds hs.1 hs.2)
  have hcont_at : ContinuousAt (fun τ ↦ wteField p (z τ) (η τ) (u τ)) s :=
    (continuous_wteField p).continuousAt.comp
      ((hz_cont.continuousAt (Icc_mem_nhds hs.1 hs.2)).prodMk (hηc.prodMk huc))
  have hint_s := intervalIntegrable_of_Icc_sub (Ioo_subset_Icc_self hs)
    (integrableOn_wteField p ht₀ hu hη hz_cont)
  refine ((intervalIntegral.integral_hasDerivAt_right hint_s hmeas_at hcont_at).const_add y
    ).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hs.1 hs.2] with r hr
  simpa only [ODE.picard_apply] using hz_pic r hr

end WtETrajCascade

/-! ### 3. Variation-of-Constants, Positivity, and A Priori Bounds -/

section VariationPositivityAndBounds

private lemma scalar_linear_variation_of_constants {a b w₀ : ℝ} {c g w : ℝ → ℝ}
    (hab : a ≤ b) (hc : IntegrableOn c (Icc a b)) (hg : IntegrableOn g (Icc a b))
    (hw : ContinuousOn w (Icc a b))
    (heq : ∀ s ∈ Icc a b, w s = w₀ + ∫ τ in a..s, (g τ - c τ * w τ)) :
    ∀ s ∈ Icc a b,
      Real.exp (∫ τ in a..s, c τ) * w s = w₀ + ∫ τ in a..s, Real.exp (∫ σ in a..τ, c σ) * g τ := by
  have hc_i : IntervalIntegrable c volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hc
  have hcw_int : IntegrableOn (fun τ ↦ g τ - c τ * w τ) (Icc a b) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
    refine hg.sub ((hc.norm.mul_const (max M 0)).mono'
      (hc.aestronglyMeasurable.mul (hw.aestronglyMeasurable measurableSet_Icc)) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hM τ hτ).trans (le_max_left M 0)) (norm_nonneg _)
  have hcw_i : IntervalIntegrable (fun τ ↦ g τ - c τ * w τ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hcw_int
  let C : ℝ → ℝ := fun s ↦ ∫ τ in a..s, c τ
  have hC_ac : AbsolutelyContinuousOnInterval C a b :=
    hc_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hw_ac : AbsolutelyContinuousOnInterval w a b :=
    (((LipschitzWith.const w₀).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hcw_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)).congr
      fun s hs ↦ (heq s (uIcc_of_le hab ▸ hs)).symm
  have hprod_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (C s) * w s) a b :=
    (hC_ac.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt).mul hw_ac
  have hne_a : ∀ᵐ τ : ℝ, τ ≠ a := by simp [ae_iff, measure_singleton]
  have hne_b : ∀ᵐ τ : ℝ, τ ≠ b := by simp [ae_iff, measure_singleton]
  have hderiv_ae : ∀ᵐ τ, τ ∈ uIoc a b →
      HasDerivAt (fun s ↦ Real.exp (C s) * w s) (Real.exp (C τ) * g τ) τ := by
    filter_upwards [hc_i.ae_hasDerivAt_integral, hcw_i.ae_hasDerivAt_integral,
      hne_a, hne_b] with τ hτc hτw hτa hτb hmem
    have hτ : τ ∈ Icc a b := (uIcc_of_le hab) ▸ (uIoc_subset_uIcc hmem)
    have hdw : HasDerivAt w (g τ - c τ * w τ) τ := by
      refine ((hτw (uIcc_of_le hab ▸ hτ) a left_mem_uIcc).const_add w₀).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (hτ.1.lt_of_ne' hτa) (hτ.2.lt_of_ne hτb)] with r hr
      exact heq r (Ioo_subset_Icc_self hr)
    exact ((hτc (uIcc_of_le hab ▸ hτ) a left_mem_uIcc).exp.mul hdw).congr_deriv (by ring)
  intro s hs
  have hsub : uIcc a s ⊆ uIcc a b := by
    rw [uIcc_of_le hs.1, uIcc_of_le hab]; exact Icc_subset_Icc_right hs.2
  have hderiv_s : ∀ᵐ τ, τ ∈ uIoc a s →
      HasDerivAt (fun r ↦ Real.exp (C r) * w r) (Real.exp (C τ) * g τ) τ := by
    filter_upwards [hderiv_ae] with τ hτ hmem
    rw [uIoc_of_le hs.1] at hmem; exact hτ (uIoc_of_le hab ▸ ⟨hmem.1, hmem.2.trans hs.2⟩)
  have hftc := (hprod_ac.mono hsub).integral_eq_sub_of_ae_hasDerivAt hderiv_s
  have hwa : w a = w₀ := by simpa using heq a (left_mem_Icc.mpr hab)
  have hinit : Real.exp (C a) * w a = w₀ := by simp [C, hwa]
  linarith

private lemma scalar_const_damping_variation {a b w₀ c : ℝ} {g w : ℝ → ℝ}
    (hab : a ≤ b) (hg : IntegrableOn g (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (heq : ∀ s ∈ Icc a b, w s = w₀ + ∫ τ in a..s, (g τ - c * w τ)) :
    ∀ s ∈ Icc a b,
      w s = Real.exp (-c * (s - a)) * w₀ + ∫ τ in a..s, Real.exp (-c * (s - τ)) * g τ := by
  intro s hs
  have hvar := scalar_linear_variation_of_constants hab
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) hg hw heq s hs
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hvar
  have hmul := congrArg (fun r ↦ Real.exp (-(c * (s - a))) * r) hvar
  have hcancel : Real.exp (-(c * (s - a))) * (Real.exp ((s - a) * c) * w s) = w s := by
    rw [← mul_assoc, ← Real.exp_add, show -(c * (s - a)) + (s - a) * c = 0 by ring,
      Real.exp_zero, one_mul]
  have hmul_int : Real.exp (-(c * (s - a))) * (∫ τ in a..s, Real.exp ((τ - a) * c) * g τ) =
      ∫ τ in a..s, Real.exp (-c * (s - τ)) * g τ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hcancel, mul_add, hmul_int] at hmul; simpa only [neg_mul] using hmul

private lemma abs_le_of_scalar_const_damping {a b w₀ c M : ℝ} {g w : ℝ → ℝ}
    (hab : a ≤ b) (hc : 0 < c) (hM : 0 ≤ M) (hg : IntegrableOn g (Icc a b))
    (hg_b : ∀ τ ∈ Icc a b, |g τ| ≤ M) (hw : ContinuousOn w (Icc a b))
    (heq : ∀ s ∈ Icc a b, w s = w₀ + ∫ τ in a..s, (g τ - c * w τ)) :
    ∀ s ∈ Icc a b, |w s| ≤ |w₀| + M / c := by
  intro s hs
  rw [scalar_const_damping_variation hab hg hw heq s hs]
  have hexp_le : Real.exp (-c * (s - a)) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sub_nonneg.mpr hs.1))
  have hint_le : |∫ τ in a..s, Real.exp (-c * (s - τ)) * g τ| ≤ M / c := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le hs.1
      (g := fun τ ↦ Real.exp (-c * (s - τ)) * M) ?_
      (Continuous.intervalIntegrable (by fun_prop) _ _)).trans ?_
    · filter_upwards with τ hτ
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hg_b τ ⟨hτ.1.le, hτ.2.trans hs.2⟩) (Real.exp_nonneg _)
    · rw [intervalIntegral.integral_mul_const]
      have hd : ∀ τ, HasDerivAt (fun r ↦ Real.exp (-c * (s - r)) / c)
          (Real.exp (-c * (s - τ))) τ := fun τ ↦
        ((((hasDerivAt_id' τ).const_sub s).const_mul (-c)).congr_deriv (by ring)).exp.div_const c
          |>.congr_deriv (mul_div_cancel_right₀ _ hc.ne')
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ)
        (Continuous.intervalIntegrable (by fun_prop) _ _), sub_self, mul_zero, Real.exp_zero]
      have hle : 1 / c - Real.exp (-c * (s - a)) / c ≤ 1 / c := by
        linarith [div_nonneg (Real.exp_nonneg (-c * (s - a))) hc.le]
      exact (mul_le_mul_of_nonneg_right hle hM).trans_eq (by ring)
  calc |Real.exp (-c * (s - a)) * w₀ + ∫ τ in a..s, Real.exp (-c * (s - τ)) * g τ|
      ≤ Real.exp (-c * (s - a)) * |w₀| + |∫ τ in a..s, Real.exp (-c * (s - τ)) * g τ| := by
        refine (abs_add_le _ _).trans_eq ?_; rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    _ ≤ 1 * |w₀| + M / c := add_le_add (mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)) hint_le
    _ = |w₀| + M / c := by rw [one_mul]

/-- Exact variation-of-constants integral representation for the processing capital coordinate
`wteTraj p t₀ T y u η s 1`. -/
theorem wteTraj_one_eq_variation (p : WteParams) {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ T)
    (y : State3) {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η)
    {s : ℝ} (hs : s ∈ Icc t₀ T) :
    wteTraj p t₀ T y u η s 1 =
      Real.exp (-p.gamma * (s - t₀)) * y 1 +
        ∫ τ in t₀..s, Real.exp (-p.gamma * (s - τ)) * (u τ).2 := by
  have hz_cont := continuousOn_wteTraj p ht₀ ht y hu hη
  have hz_pic := wteTraj_eq_picard p ht₀ ht y hu hη
  refine scalar_const_damping_variation ht (integrableOn_control_snd p ht₀ hu)
    (continuousOn_coord hz_cont 1) (fun r hr ↦ by
      simpa only [wteField_one] using wte_picard_coord_eq p ht₀ ht y hu hη hz_cont hz_pic 1 hr)
    s hs

private lemma abs_wteTraj_one_le (p : WteParams) {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ T)
    (y : State3) {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η)
    {s : ℝ} (hs : s ∈ Icc t₀ T) :
    |wteTraj p t₀ T y u η s 1| ≤ |y 1| + p.IMax / p.gamma := by
  have hz_cont := continuousOn_wteTraj p ht₀ ht y hu hη
  have hz_pic := wteTraj_eq_picard p ht₀ ht y hu hη
  refine abs_le_of_scalar_const_damping ht p.gamma_pos p.IMax_nonneg
    (integrableOn_control_snd p ht₀ hu) (fun τ hτ ↦ ?_) (continuousOn_coord hz_cont 1)
    (fun r hr ↦ by
      simpa only [wteField_one] using wte_picard_coord_eq p ht₀ ht y hu hη hz_cont hz_pic 1 hr)
    s hs
  have hb := control_snd_mem p ht₀ hu hτ; rw [abs_of_nonneg hb.1]; exact hb.2

/-- Nonnegativity preservation for the capital stock coordinate `wteTraj p t₀ T y u η s 1`. -/
theorem wteTraj_one_nonneg (p : WteParams) {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ T)
    {y : State3} (hy1 : 0 ≤ y 1) {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η) :
    ∀ s ∈ Icc t₀ T, 0 ≤ wteTraj p t₀ T y u η s 1 := fun s hs ↦ by
  rw [wteTraj_one_eq_variation p ht₀ ht y hu hη hs]
  refine add_nonneg (mul_nonneg (Real.exp_nonneg _) hy1) ?_
  exact intervalIntegral.integral_nonneg hs.1 fun τ hτ ↦
    mul_nonneg (Real.exp_nonneg _) (control_snd_mem p ht₀ hu ⟨hτ.1, hτ.2.trans hs.2⟩).1

/-- Uniform upper bound `y 1 + p.IMax / p.gamma` on the capital stock coordinate when `0 ≤ y 1`. -/
theorem wteTraj_one_le (p : WteParams) {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ T)
    {y : State3} (hy1 : 0 ≤ y 1) {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η) :
    ∀ s ∈ Icc t₀ T, wteTraj p t₀ T y u η s 1 ≤ y 1 + p.IMax / p.gamma := fun s hs ↦ by
  have h1 := (abs_le.mp (abs_wteTraj_one_le p ht₀ ht y hu hη hs)).2
  rwa [abs_of_nonneg hy1] at h1

/-- Nonnegativity preservation for the waste stock coordinate `wteTraj p t₀ T y u η s 0`. -/
theorem wteTraj_zero_nonneg (p : WteParams) {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ T)
    {y : State3} (hy0 : 0 ≤ y 0) {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η) :
    ∀ s ∈ Icc t₀ T, 0 ≤ wteTraj p t₀ T y u η s 0 := fun s hs ↦ by
  let z := wteTraj p t₀ T y u η
  have hz_cont := continuousOn_wteTraj p ht₀ ht y hu hη
  have hz_pic := wteTraj_eq_picard p ht₀ ht y hu hη
  obtain ⟨CK, hCK⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_coord hz_cont 1)
  have hc_int : IntegrableOn (fun τ ↦ p.beta + (u τ).1 * z τ 1) (Icc t₀ T) := by
    refine (integrableOn_const (hs := measure_Icc_lt_top.ne)
      (C := p.beta + p.qMax * max CK 0)).mono'
      (aestronglyMeasurable_const.add ((aesm_control_fst p hu _).mul (aesm_coord hz_cont 1))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    have hq := control_fst_mem p ht₀ hu hτ
    calc |p.beta + (u τ).1 * z τ 1| ≤ p.beta + (u τ).1 * |z τ 1| := by
          simpa only [abs_of_nonneg p.beta_nonneg, abs_mul, abs_of_nonneg hq.1] using
            abs_add_le p.beta ((u τ).1 * z τ 1)
      _ ≤ p.beta + p.qMax * max CK 0 :=
          add_le_add le_rfl (mul_le_mul hq.2 ((hCK τ hτ).trans (le_max_left CK 0))
            (abs_nonneg _) p.qMax_nonneg)
  have hvar := scalar_linear_variation_of_constants ht hc_int (integrableOn_disturb p ht₀ hη)
    (continuousOn_coord hz_cont 0) (fun r hr ↦ by
      simpa only [wteField_zero] using wte_picard_coord_eq p ht₀ ht y hu hη hz_cont hz_pic 0 hr)
    s hs
  have hrhs : 0 ≤ y 0 + ∫ τ in t₀..s,
      Real.exp (∫ σ in t₀..τ, (p.beta + (u σ).1 * z σ 1)) * η τ :=
    add_nonneg hy0 (intervalIntegral.integral_nonneg hs.1 fun τ hτ ↦ mul_nonneg (Real.exp_nonneg _)
      (p.etaMin_nonneg.trans (disturb_bounds p ht₀ hη ⟨hτ.1, hτ.2.trans hs.2⟩).1))
  change Real.exp _ * wteTraj p t₀ T y u η s 0 = _ at hvar
  rw [← hvar] at hrhs
  exact nonneg_of_mul_nonneg_right hrhs (Real.exp_pos _)

/-- Explicit a priori norm bound for exact WtE trajectories on `[t₀, T]` starting from
`‖y‖ ≤ R₀`. -/
noncomputable def wteTrajBound (p : WteParams) (T R₀ : ℝ) : ℝ :=
  let R := max R₀ 0
  let Tpos := max T 0
  let bK := R + p.IMax / p.gamma
  let bx := Real.exp ((p.beta + p.qMax * bK) * Tpos) * (R + p.etaMax * Tpos)
  let bE := R + (p.mu * p.qMax * bK * bx + p.alphaK * bK) / p.alpha
  bx + bK + bE

/-- Definitional formula for `wteTrajBound`. -/
theorem wteTrajBound_def (p : WteParams) (T R₀ : ℝ) :
    wteTrajBound p T R₀ =
      let R := max R₀ 0
      let Tpos := max T 0
      let bK := R + p.IMax / p.gamma
      let bx := Real.exp ((p.beta + p.qMax * bK) * Tpos) * (R + p.etaMax * Tpos)
      let bE := R + (p.mu * p.qMax * bK * bx + p.alphaK * bK) / p.alpha
      bx + bK + bE :=
  rfl

/-- Nonnegativity of `wteTrajBound p T R₀`. -/
theorem wteTrajBound_nonneg (p : WteParams) (T R₀ : ℝ) : 0 ≤ wteTrajBound p T R₀ := by
  have := p.IMax_nonneg; have := p.gamma_pos; have := p.beta_nonneg
  have := p.qMax_nonneg; have := p.etaMax_nonneg; have := p.mu_pos
  have := p.alphaK_nonneg; have := p.alpha_pos
  rw [wteTrajBound_def]; positivity

/-- Monotonicity of `wteTrajBound p T R₀` in both `T` and `R₀`. -/
theorem wteTrajBound_mono (p : WteParams) {T₁ T₂ R₁ R₂ : ℝ} (hT : T₁ ≤ T₂) (hR : R₁ ≤ R₂) :
    wteTrajBound p T₁ R₁ ≤ wteTrajBound p T₂ R₂ := by
  rw [wteTrajBound_def, wteTrajBound_def]; dsimp only
  have hR' : max R₁ 0 ≤ max R₂ 0 := max_le_max hR le_rfl
  have hT' : max T₁ 0 ≤ max T₂ 0 := max_le_max hT le_rfl
  have hR₁ : 0 ≤ max R₁ 0 := le_max_right _ _; have hT₁ : 0 ≤ max T₁ 0 := le_max_right _ _
  have := p.IMax_nonneg; have := p.gamma_pos; have := p.beta_nonneg
  have := p.qMax_nonneg; have := p.etaMax_nonneg; have := p.mu_pos
  have := p.alphaK_nonneg; have := p.alpha_pos
  gcongr

/-- Explicit a priori norm bound for exact WtE trajectories starting in `feasibleDomain p`. -/
noncomputable def wteDomainTrajBound (p : WteParams) (T : ℝ) : ℝ :=
  wteTrajBound p T (p.xMax + p.KMax + p.EMax)

/-- Definitional formula for `wteDomainTrajBound`. -/
theorem wteDomainTrajBound_def (p : WteParams) (T : ℝ) :
    wteDomainTrajBound p T = wteTrajBound p T (p.xMax + p.KMax + p.EMax) :=
  rfl

/-- Nonnegativity of `wteDomainTrajBound p T`. -/
theorem wteDomainTrajBound_nonneg (p : WteParams) (T : ℝ) : 0 ≤ wteDomainTrajBound p T :=
  wteTrajBound_nonneg p T (p.xMax + p.KMax + p.EMax)

/-- Explicit uniform a priori norm bound `wteTrajBound p T R₀` on `[t₀, T]` for `‖y‖ ≤ R₀`. -/
theorem norm_wteTraj_le (p : WteParams) {t₀ T R₀ : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ T)
    {y : State3} (hy : ‖y‖ ≤ R₀) {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η) :
    ∀ s ∈ Icc t₀ T, ‖wteTraj p t₀ T y u η s‖ ≤ wteTrajBound p T R₀ := by
  have hR₀ : 0 ≤ R₀ := (norm_nonneg y).trans hy; have hT : 0 ≤ T := ht₀.trans ht
  let z := wteTraj p t₀ T y u η
  have hz_cont := continuousOn_wteTraj p ht₀ ht y hu hη
  have hz_pic := wteTraj_eq_picard p ht₀ ht y hu hη
  have hy_coord : ∀ i : Fin 3, |y i| ≤ R₀ := fun i ↦
    (show |y i| ≤ ‖y‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i).trans hy
  set bK := R₀ + p.IMax / p.gamma
  set bx := Real.exp ((p.beta + p.qMax * bK) * T) * (R₀ + p.etaMax * T)
  have hbK_nn : 0 ≤ bK := add_nonneg hR₀ (div_nonneg p.IMax_nonneg p.gamma_pos.le)
  have hbx_nn : 0 ≤ bx :=
    mul_nonneg (Real.exp_nonneg _) (add_nonneg hR₀ (mul_nonneg p.etaMax_nonneg hT))
  have hK_le : ∀ τ ∈ Icc t₀ T, |z τ 1| ≤ bK := fun τ hτ ↦
    (abs_wteTraj_one_le p ht₀ ht y hu hη hτ).trans (add_le_add (hy_coord 1) le_rfl)
  have hx_le : ∀ s ∈ Icc t₀ T, |z s 0| ≤ bx := by
    have hz0_cont : ContinuousOn (fun τ ↦ |z τ 0|) (Icc t₀ T) := (continuousOn_coord hz_cont 0).abs
    have hL_nn : 0 ≤ p.beta + p.qMax * bK :=
      add_nonneg p.beta_nonneg (mul_nonneg p.qMax_nonneg hbK_nn)
    have hgr : ∀ s ∈ Icc t₀ T, |z s 0| ≤ (R₀ + p.etaMax * T) +
        (p.beta + p.qMax * bK) * ∫ τ in t₀..s, |z τ 0| := fun s hs ↦ by
      have hz0_i := intervalIntegrable_of_Icc_sub hs hz0_cont.integrableOn_Icc
      have hint_le : |∫ τ in t₀..s, wteField p (z τ) (η τ) (u τ) 0| ≤
          p.etaMax * T + (p.beta + p.qMax * bK) * ∫ τ in t₀..s, |z τ 0| := by
        rw [← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le hs.1
          (g := fun τ ↦ p.etaMax + (p.beta + p.qMax * bK) * |z τ 0|) ?_
          (intervalIntegrable_const.add (hz0_i.const_mul _))).trans ?_
        · filter_upwards with τ hτ
          have hτ' : τ ∈ Icc t₀ T := ⟨hτ.1.le, hτ.2.trans hs.2⟩
          have hq := control_fst_mem p ht₀ hu hτ'; have hηb := disturb_bounds p ht₀ hη hτ'
          rw [Real.norm_eq_abs, wteField_zero]
          refine (abs_sub _ _).trans (add_le_add
            ((abs_of_nonneg (p.etaMin_nonneg.trans hηb.1)).symm ▸ hηb.2) (by
              rw [abs_mul]
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              have h1 : |p.beta + (u τ).1 * z τ 1| ≤ p.beta + (u τ).1 * |z τ 1| := by
                simpa only [abs_of_nonneg p.beta_nonneg, abs_mul, abs_of_nonneg hq.1] using
                  abs_add_le p.beta ((u τ).1 * z τ 1)
              exact h1.trans (add_le_add le_rfl (mul_le_mul hq.2 (hK_le τ hτ') (abs_nonneg _)
                p.qMax_nonneg))))
        · rw [intervalIntegral.integral_add intervalIntegrable_const (hz0_i.const_mul _),
            intervalIntegral.integral_const, smul_eq_mul, mul_comm (s - t₀),
            intervalIntegral.integral_const_mul]
          have := p.etaMax_nonneg; gcongr; linarith [ht₀, hs.2]
      calc |z s 0| = |y 0 + ∫ τ in t₀..s, wteField p (z τ) (η τ) (u τ) 0| := by
            rw [wte_picard_coord_eq p ht₀ ht y hu hη hz_cont hz_pic 0 hs]
        _ ≤ |y 0| + |∫ τ in t₀..s, wteField p (z τ) (η τ) (u τ) 0| := abs_add_le _ _
        _ ≤ (R₀ + p.etaMax * T) + (p.beta + p.qMax * bK) * ∫ τ in t₀..s, |z τ 0| := by
            linarith [hy_coord 0]
    intro s hs
    have hexp : Real.exp ((p.beta + p.qMax * bK) * (s - t₀)) ≤
        Real.exp ((p.beta + p.qMax * bK) * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht₀, hs.2]) hL_nn)
    exact (TauCeti.le_mul_exp_of_le_add_mul_integral hz0_cont hL_nn hgr s hs).trans
      ((mul_le_mul_of_nonneg_left hexp
        (add_nonneg hR₀ (mul_nonneg p.etaMax_nonneg hT))).trans_eq (mul_comm _ _))
  let gE : ℝ → ℝ := fun τ ↦ p.mu * (u τ).1 * z τ 1 * z τ 0 - p.alphaK * z τ 1
  set ME := p.mu * p.qMax * bK * bx + p.alphaK * bK
  have hgE_bdd : ∀ τ ∈ Icc t₀ T, |gE τ| ≤ ME := fun τ hτ ↦ by
    have hq := control_fst_mem p ht₀ hu hτ
    have hμ := p.mu_pos.le; have hαK := p.alphaK_nonneg; have hqM := p.qMax_nonneg
    dsimp only [ME]
    refine ((abs_sub _ _).trans_eq (by
      simp only [abs_mul, abs_of_nonneg hμ, abs_of_nonneg hq.1, abs_of_nonneg hαK])).trans
      (add_le_add (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hq.2 hμ) (hK_le τ hτ)
        (abs_nonneg _) (mul_nonneg hμ hqM)) (hx_le τ hτ) (abs_nonneg _)
        (mul_nonneg (mul_nonneg hμ hqM) hbK_nn)) (mul_le_mul_of_nonneg_left (hK_le τ hτ) hαK))
  have hgE_int : IntegrableOn gE (Icc t₀ T) := by
    have hgE_m : AEStronglyMeasurable gE (volume.restrict (Icc t₀ T)) :=
      (((aestronglyMeasurable_const.mul (aesm_control_fst p hu _)).mul (aesm_coord hz_cont 1)).mul
        (aesm_coord hz_cont 0)).sub (aestronglyMeasurable_const.mul (aesm_coord hz_cont 1))
    exact (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := ME)).mono' hgE_m
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ; exact hgE_bdd τ hτ)
  have hE_eq : ∀ r ∈ Icc t₀ T, z r 2 = y 2 + ∫ τ in t₀..r, (gE τ - p.alpha * z τ 2) :=
    fun r hr ↦ by
      rw [wte_picard_coord_eq p ht₀ ht y hu hη hz_cont hz_pic 2 hr]
      congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [wteField_two]; dsimp only [gE]; ring
  have hME_nn : 0 ≤ ME := by
    have := p.mu_pos.le; have := p.qMax_nonneg; have := p.alphaK_nonneg; dsimp only [ME]; positivity
  have hE_le : ∀ s ∈ Icc t₀ T, |z s 2| ≤ R₀ + ME / p.alpha := fun s hs ↦
    (abs_le_of_scalar_const_damping ht p.alpha_pos hME_nn hgE_int hgE_bdd
      (continuousOn_coord hz_cont 2) hE_eq s hs).trans (add_le_add (hy_coord 2) le_rfl)
  intro s hs; rw [wteTrajBound_def, max_eq_left hR₀, max_eq_left hT]
  exact (norm_state3_le_sum_abs (z s)).trans
    (add_le_add (add_le_add (hx_le s hs) (hK_le s hs)) (hE_le s hs))

/-- Explicit uniform a priori norm bound `wteDomainTrajBound p T` for trajectories starting in
`feasibleDomain p`. -/
theorem norm_wteTraj_le_domain (p : WteParams) {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ T)
    {y : State3} (hy : y ∈ feasibleDomain p) {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η) :
    ∀ s ∈ Icc t₀ T, ‖wteTraj p t₀ T y u η s‖ ≤ wteDomainTrajBound p T := by
  have hy_norm : ‖y‖ ≤ p.xMax + p.KMax + p.EMax := by
    have hD := (mem_feasibleDomain_iff p y).mp hy
    exact (norm_state3_le_sum_abs y).trans (add_le_add (add_le_add
      ((abs_of_nonneg hD.1.1).symm ▸ hD.1.2) ((abs_of_nonneg hD.2.1.1).symm ▸ hD.2.1.2))
      ((abs_of_nonneg hD.2.2.1).symm ▸ hD.2.2.2))
  rw [wteDomainTrajBound_def]; exact norm_wteTraj_le p ht₀ ht hy_norm hu hη

end VariationPositivityAndBounds

/-! ### 4. Clamped WtE Trajectories and Coincidence on Bounded Sets -/

section ClampedTrajectories

private lemma clamped_caratheodory_hypotheses (p : WteParams) {R : ℝ} (hR : 0 ≤ R)
    {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ T) {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η) :
    (∀ y : C(Icc t₀ T, State3), AEStronglyMeasurable
      (fun s ↦ wteClampedField p hR (IccExtend ht y s) (η s) (u s))
      (volume.restrict (Ioo t₀ T))) ∧
    (∀ᵐ s ∂volume.restrict (Ioo t₀ T), ∀ z : State3,
      ‖wteClampedField p hR z (η s) (u s)‖ ≤ wteClampedBound p R) ∧
    (∀ᵐ s ∂volume.restrict (Ioo t₀ T),
      LipschitzWith (wteClampedLipConst p R) (fun z ↦ wteClampedField p hR z (η s) (u s))) := by
  refine ⟨fun y ↦ ?_, ?_, ?_⟩
  · have hy_m : AEStronglyMeasurable (IccExtend ht y) (volume.restrict (Ioo t₀ T)) :=
      y.continuous.Icc_extend'.continuousOn.aestronglyMeasurable measurableSet_Ioo
    exact (continuous_wteClampedField p hR).comp_aestronglyMeasurable
      (hy_m.prodMk (((isAdmissibleDisturb_iff p η).mp hη).1.aestronglyMeasurable.restrict.prodMk
        ((isAdmissibleControl_iff p u).mp hu).1.aestronglyMeasurable.restrict))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs z
    exact norm_wteClampedField_le p hR z (disturb_mem_Icc p ht₀ hη (Ioo_subset_Icc_self hs))
      (control_mem_Icc p ht₀ hu (Ioo_subset_Icc_self hs))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact lipschitzWith_wteClampedField p hR (η s)
      (control_mem_Icc p ht₀ hu (Ioo_subset_Icc_self hs))

/-- Unique global Carathéodory trajectory of the clamped Lipschitz vector field
`wteClampedField p hR` on `[t₀, T]` starting at `y`. -/
noncomputable def wteClampedTraj (p : WteParams) {R : ℝ} (hR : 0 ≤ R) (t₀ T : ℝ)
    (y : State3) (u : ℝ → ℝ × ℝ) (η : ℝ → ℝ) : ℝ → State3 :=
  @dite _ (∃ z : ℝ → State3, ContinuousOn z (Icc t₀ T) ∧ z t₀ = y ∧
      ∀ s ∈ Icc t₀ T,
        z s = ODE.picard (fun τ w ↦ wteClampedField p hR w (η τ) (u τ)) t₀ y z s)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ fun _ ↦ y)

/-- Definitional formula for `wteClampedTraj`. -/
theorem wteClampedTraj_def (p : WteParams) {R : ℝ} (hR : 0 ≤ R) (t₀ T : ℝ)
    (y : State3) (u : ℝ → ℝ × ℝ) (η : ℝ → ℝ) :
    wteClampedTraj p hR t₀ T y u η =
      @dite _ (∃ z : ℝ → State3, ContinuousOn z (Icc t₀ T) ∧ z t₀ = y ∧
          ∀ s ∈ Icc t₀ T,
            z s = ODE.picard (fun τ w ↦ wteClampedField p hR w (η τ) (u τ)) t₀ y z s)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ fun _ ↦ y) :=
  rfl

/-- Initial condition `wteClampedTraj p hR t₀ T y u η t₀ = y`. -/
@[simp, grind =]
theorem wteClampedTraj_self (p : WteParams) {R : ℝ} (hR : 0 ≤ R) (t₀ T : ℝ)
    (y : State3) (u : ℝ → ℝ × ℝ) (η : ℝ → ℝ) :
    wteClampedTraj p hR t₀ T y u η t₀ = y := by
  classical
  rw [wteClampedTraj_def]; split_ifs with h
  · exact (Classical.choose_spec h).2.1
  · rfl

/-- Continuity of `wteClampedTraj p hR t₀ T y u η` on `[t₀, T]`. -/
theorem continuousOn_wteClampedTraj (p : WteParams) {R : ℝ} (hR : 0 ≤ R) {t₀ T : ℝ}
    (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ T) (y : State3) {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η) :
    ContinuousOn (wteClampedTraj p hR t₀ T y u η) (Icc t₀ T) := by
  obtain ⟨hm, hb, hl⟩ := clamped_caratheodory_hypotheses p hR ht₀ ht hu hη
  have hex := exists_caratheodory_sol_on_Icc_of_lipschitz ht hm hb hl y
  rw [wteClampedTraj_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact (Classical.choose_spec hex).1

/-- Picard integral equation satisfied by `wteClampedTraj p hR t₀ T y u η` on `[t₀, T]`. -/
theorem wteClampedTraj_eq_picard (p : WteParams) {R : ℝ} (hR : 0 ≤ R) {t₀ T : ℝ}
    (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ T) (y : State3) {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η) :
    ∀ s ∈ Icc t₀ T,
      wteClampedTraj p hR t₀ T y u η s =
        ODE.picard (fun τ w ↦ wteClampedField p hR w (η τ) (u τ)) t₀ y
          (wteClampedTraj p hR t₀ T y u η) s := by
  obtain ⟨hm, hb, hl⟩ := clamped_caratheodory_hypotheses p hR ht₀ ht hu hη
  have hex := exists_caratheodory_sol_on_Icc_of_lipschitz ht hm hb hl y
  rw [wteClampedTraj_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact (Classical.choose_spec hex).2.2

/-- Uniqueness of clamped WtE Carathéodory trajectories on `[t₀, T]`. -/
theorem eqOn_wteClampedTraj_of_picard (p : WteParams) {R : ℝ} (hR : 0 ≤ R) {t₀ T : ℝ}
    (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ T) (y : State3) {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η)
    {z : ℝ → State3} (hz : ContinuousOn z (Icc t₀ T))
    (hz_eq : ∀ s ∈ Icc t₀ T,
      z s = ODE.picard (fun τ w ↦ wteClampedField p hR w (η τ) (u τ)) t₀ y z s) :
    EqOn z (wteClampedTraj p hR t₀ T y u η) (Icc t₀ T) := by
  obtain ⟨hm, hb, hl⟩ := clamped_caratheodory_hypotheses p hR ht₀ ht hu hη
  exact eqOn_caratheodory_sol_of_lipschitz ht hm hb hl hz
    (continuousOn_wteClampedTraj p hR ht₀ ht y hu hη) hz_eq
    (wteClampedTraj_eq_picard p hR ht₀ ht y hu hη)

/-- Almost-everywhere congruence of `wteClampedTraj` with respect to controls and disturbances. -/
theorem wteClampedTraj_congr_ae (p : WteParams) {R : ℝ} (hR : 0 ≤ R) {t₀ T : ℝ}
    (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ T) (y : State3) {u₁ u₂ : ℝ → ℝ × ℝ} {η₁ η₂ : ℝ → ℝ}
    (hu₁ : IsAdmissibleControl p u₁) (hu₂ : IsAdmissibleControl p u₂)
    (hη₁ : IsAdmissibleDisturb p η₁) (hη₂ : IsAdmissibleDisturb p η₂)
    (hu_ae : u₁ =ᵐ[volume.restrict (Icc t₀ T)] u₂)
    (hη_ae : η₁ =ᵐ[volume.restrict (Icc t₀ T)] η₂) :
    EqOn (wteClampedTraj p hR t₀ T y u₁ η₁) (wteClampedTraj p hR t₀ T y u₂ η₂) (Icc t₀ T) := by
  refine eqOn_wteClampedTraj_of_picard p hR ht₀ ht y hu₂ hη₂
    (continuousOn_wteClampedTraj p hR ht₀ ht y hu₁ hη₁) fun s hs ↦ ?_
  rw [wteClampedTraj_eq_picard p hR ht₀ ht y hu₁ hη₁ s hs, ODE.picard_apply, ODE.picard_apply]
  congr 1
  exact integral_congr_ae_pair hs hu_ae hη_ae
    (fun τ w η ↦ wteClampedField p hR (wteClampedTraj p hR t₀ T y u₁ η₁ τ) η w)

private lemma integrableOn_wteClampedField (p : WteParams) {R : ℝ} (hR : 0 ≤ R) {t₀ T : ℝ}
    (ht₀ : 0 ≤ t₀) {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η)
    {z : ℝ → State3} (hz : ContinuousOn z (Icc t₀ T)) :
    IntegrableOn (fun τ ↦ wteClampedField p hR (z τ) (η τ) (u τ)) (Icc t₀ T) := by
  have hmeas : AEStronglyMeasurable (fun τ ↦ wteClampedField p hR (z τ) (η τ) (u τ))
      (volume.restrict (Icc t₀ T)) :=
    (continuous_wteClampedField p hR).comp_aestronglyMeasurable
      ((hz.aestronglyMeasurable measurableSet_Icc).prodMk
        (((isAdmissibleDisturb_iff p η).mp hη).1.aestronglyMeasurable.restrict.prodMk
          ((isAdmissibleControl_iff p u).mp hu).1.aestronglyMeasurable.restrict))
  refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := wteClampedBound p R)).mono'
    hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  exact norm_wteClampedField_le p hR (z τ) (disturb_mem_Icc p ht₀ hη hτ)
    (control_mem_Icc p ht₀ hu hτ)

/-- Semigroup (flow concatenation) property of `wteClampedTraj` on `0 ≤ t₀ ≤ t₁ ≤ T`. -/
theorem wteClampedTraj_trans (p : WteParams) {R : ℝ} (hR : 0 ≤ R) {t₀ t₁ T : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ ≤ T) (y : State3)
    {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η) :
    EqOn (wteClampedTraj p hR t₁ T (wteClampedTraj p hR t₀ T y u η t₁) u η)
      (wteClampedTraj p hR t₀ T y u η) (Icc t₁ T) := by
  have ht := ht₀₁.trans ht₁
  have hz_cont := continuousOn_wteClampedTraj p hR ht₀ ht y hu hη
  have hz_pic := wteClampedTraj_eq_picard p hR ht₀ ht y hu hη
  have hint_all := integrableOn_wteClampedField p hR ht₀ hu hη hz_cont
  refine (eqOn_wteClampedTraj_of_picard p hR (ht₀.trans ht₀₁) ht₁
    (wteClampedTraj p hR t₀ T y u η t₁) hu hη (hz_cont.mono (Icc_subset_Icc_left ht₀₁))
    fun s hs ↦ ?_).symm
  have h01 := intervalIntegrable_of_Icc_sub ⟨ht₀₁, ht₁⟩ hint_all
  have h1s := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
    (hint_all.mono_set (Icc_subset_Icc ht₀₁ hs.2))
  rw [ODE.picard_apply, hz_pic s ⟨ht₀₁.trans hs.1, hs.2⟩, hz_pic t₁ ⟨ht₀₁, ht₁⟩,
    ODE.picard_apply, ODE.picard_apply,
    ← intervalIntegral.integral_add_adjacent_intervals h01 h1s]
  abel

/-- Uniform exponential Lipschitz sensitivity of `wteClampedTraj` with respect to initial state. -/
theorem norm_wteClampedTraj_sub_le_of_init (p : WteParams) {R : ℝ} (hR : 0 ≤ R) {t₀ T : ℝ}
    (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ T) (y₁ y₂ : State3) {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η) :
    ∀ s ∈ Icc t₀ T,
      ‖wteClampedTraj p hR t₀ T y₁ u η s - wteClampedTraj p hR t₀ T y₂ u η s‖ ≤
        Real.exp ((wteClampedLipConst p R : ℝ) * (s - t₀)) * ‖y₁ - y₂‖ := by
  let z₁ := wteClampedTraj p hR t₀ T y₁ u η; let z₂ := wteClampedTraj p hR t₀ T y₂ u η
  have hz₁ := continuousOn_wteClampedTraj p hR ht₀ ht y₁ hu hη
  have hz₂ := continuousOn_wteClampedTraj p hR ht₀ ht y₂ hu hη
  have hp₁ := wteClampedTraj_eq_picard p hR ht₀ ht y₁ hu hη
  have hp₂ := wteClampedTraj_eq_picard p hR ht₀ ht y₂ hu hη
  have hi₁ := integrableOn_wteClampedField p hR ht₀ hu hη hz₁
  have hi₂ := integrableOn_wteClampedField p hR ht₀ hu hη hz₂
  let L := (wteClampedLipConst p R : ℝ)
  have hgr : ∀ s ∈ Icc t₀ T,
      ‖z₁ s - z₂ s‖ ≤ ‖y₁ - y₂‖ + L * ∫ τ in t₀..s, ‖z₁ τ - z₂ τ‖ := fun s hs ↦ by
    have hdiff : z₁ s - z₂ s = (y₁ - y₂) + ∫ τ in t₀..s,
        (wteClampedField p hR (z₁ τ) (η τ) (u τ) - wteClampedField p hR (z₂ τ) (η τ) (u τ)) := by
      change wteClampedTraj p hR t₀ T y₁ u η s - wteClampedTraj p hR t₀ T y₂ u η s = _
      rw [hp₁ s hs, hp₂ s hs, ODE.picard_apply, ODE.picard_apply, intervalIntegral.integral_sub
        (intervalIntegrable_of_Icc_sub hs hi₁) (intervalIntegrable_of_Icc_sub hs hi₂)]; abel
    have hnorm_int : IntervalIntegrable (fun τ ↦ L * ‖z₁ τ - z₂ τ‖) volume t₀ s :=
      intervalIntegrable_of_Icc_sub hs (continuousOn_const.mul (hz₁.sub hz₂).norm).integrableOn_Icc
    rw [hdiff]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    calc ‖∫ τ in t₀..s, (wteClampedField p hR (z₁ τ) (η τ) (u τ) -
            wteClampedField p hR (z₂ τ) (η τ) (u τ))‖
        ≤ ∫ τ in t₀..s, L * ‖z₁ τ - z₂ τ‖ := by
          refine intervalIntegral.norm_integral_le_of_norm_le hs.1 ?_ hnorm_int
          filter_upwards with τ hτ
          rw [← dist_eq_norm, ← dist_eq_norm]
          exact (lipschitzWith_wteClampedField p hR (η τ)
            (control_mem_Icc p ht₀ hu ⟨hτ.1.le, hτ.2.trans hs.2⟩)).dist_le_mul (z₁ τ) (z₂ τ)
      _ = L * ∫ τ in t₀..s, ‖z₁ τ - z₂ τ‖ := intervalIntegral.integral_const_mul _ _
  intro s hs
  exact (TauCeti.le_mul_exp_of_le_add_mul_integral (hz₁.sub hz₂).norm
    (wteClampedLipConst p R).2 hgr s hs).trans_eq (mul_comm _ _)

/-- Uniform time Lipschitz continuity of `wteClampedTraj` on `[t₀, T]`. -/
theorem norm_wteClampedTraj_time_sub_le (p : WteParams) {R : ℝ} (hR : 0 ≤ R) {t₀ T : ℝ}
    (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ T) (y : State3) {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η) :
    ∀ s₁ ∈ Icc t₀ T, ∀ s₂ ∈ Icc t₀ T,
      ‖wteClampedTraj p hR t₀ T y u η s₁ - wteClampedTraj p hR t₀ T y u η s₂‖ ≤
        wteClampedBound p R * |s₁ - s₂| := by
  have hz_cont := continuousOn_wteClampedTraj p hR ht₀ ht y hu hη
  have hz_pic := wteClampedTraj_eq_picard p hR ht₀ ht y hu hη
  have hbd := norm_integral_sub_le_const_mul_abs
    (integrableOn_wteClampedField p hR ht₀ hu hη hz_cont) fun τ hτ ↦
      norm_wteClampedField_le p hR _ (disturb_mem_Icc p ht₀ hη hτ) (control_mem_Icc p ht₀ hu hτ)
  intro s₁ hs₁ s₂ hs₂
  rw [hz_pic s₁ hs₁, hz_pic s₂ hs₂, ODE.picard_apply, ODE.picard_apply, add_sub_add_left_eq_sub]
  exact hbd s₁ hs₁ s₂ hs₂

/-- Exact coincidence of clamped and unclamped trajectories when `wteTrajBound p T ‖y‖ ≤ R`. -/
theorem wteClampedTraj_eq_wteTraj_of_bound (p : WteParams) {R : ℝ} (hR : 0 ≤ R) {t₀ T : ℝ}
    (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ T) (y : State3) {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η)
    (hbound : wteTrajBound p T ‖y‖ ≤ R) :
    EqOn (wteClampedTraj p hR t₀ T y u η) (wteTraj p t₀ T y u η) (Icc t₀ T) := by
  have hz_bdd := norm_wteTraj_le p ht₀ ht (y := y) le_rfl hu hη
  have hz_pic := wteTraj_eq_picard p ht₀ ht y hu hη
  refine (eqOn_wteClampedTraj_of_picard p hR ht₀ ht y hu hη
    (continuousOn_wteTraj p ht₀ ht y hu hη) fun s hs ↦ ?_).symm
  rw [hz_pic s hs, ODE.picard_apply, ODE.picard_apply]
  congr 1; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have hτ' : τ ∈ Icc t₀ T := uIcc_subset_Icc (left_mem_Icc.mpr ht) hs hτ
  exact wteField_eq_wteClampedField_of_norm_le p hR ((hz_bdd τ hτ').trans hbound) (η τ) (u τ)

end ClampedTrajectories

/-! ### 5. Weak-$*$ $L^\infty$ Continuity and Concrete Trajectory Witness -/

section WeakContinuityAndWitness

private lemma wteField_eq_affine_control (p : WteParams) (z : State3) (η : ℝ) (u : ℝ × ℝ) :
    wteField p z η u =
      mkState3 (η - p.beta * z 0) (-p.gamma * z 1) (-p.alpha * z 2 - p.alphaK * z 1) +
        u.1 • mkState3 (-(z 1 * z 0)) 0 (p.mu * z 1 * z 0) + u.2 • mkState3 0 1 0 := by
  ext i; fin_cases i
  · simp [wteField_zero]; ring
  · simp [wteField_one]; ring
  · simp [wteField_two]; ring

private lemma tendstoUniformlyOn_zero_of_lipschitz_of_tendsto {a b C : ℝ} (hC : 0 ≤ C)
    {e : ℕ → ℝ → State3}
    (hLip : ∀ n, ∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b, ‖e n s₁ - e n s₂‖ ≤ C * |s₁ - s₂|)
    (hpt : ∀ s ∈ Icc a b, Tendsto (fun n ↦ e n s) atTop (𝓝 0)) :
    TendstoUniformlyOn e (fun _ ↦ 0) atTop (Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  set r : ℝ := ε / (3 * (C + 1)); have hr : 0 < r := div_pos hε (by positivity)
  obtain ⟨S, hS_sub, hS_fin, hS_cov⟩ := isCompact_Icc.elim_finite_subcover_image
    (c := fun c : ℝ ↦ Metric.ball c r) (fun _ _ ↦ Metric.isOpen_ball) fun x hx ↦
      Set.mem_biUnion hx (Metric.mem_ball_self hr)
  have hS_ev : ∀ᶠ n in atTop, ∀ c ∈ S, ‖e n c‖ < ε / 3 :=
    hS_fin.eventually_all.mpr fun c hc ↦ by
      have ht := (hpt c (hS_sub hc)).norm
      rw [norm_zero] at ht; exact ht (gt_mem_nhds (div_pos hε three_pos))
  refine hS_ev.mono fun n hn s hs ↦ ?_
  obtain ⟨c, hcS, hsc⟩ := mem_iUnion₂.mp (hS_cov hs)
  have hdist_sc : |s - c| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hsc
  have hCr : C * r ≤ ε / 3 := by
    calc C * r ≤ (C + 1) * (ε / (3 * (C + 1))) := by dsimp only [r]; gcongr; linarith
      _ = ε / 3 := by field_simp
  rw [dist_comm, dist_zero_right]
  calc ‖e n s‖ = ‖(e n s - e n c) + e n c‖ := by abel_nf
    _ ≤ ‖e n s - e n c‖ + ‖e n c‖ := norm_add_le _ _
    _ ≤ C * |s - c| + ‖e n c‖ := add_le_add (hLip n s hs c (hS_sub hcS)) le_rfl
    _ < C * r + ε / 3 :=
        add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hdist_sc.le hC) (hn c hcS)
    _ < ε := by linarith

private lemma intervalIntegrable_smul_control {a b s R : ℝ} (ha : a ≤ s) (hs : s ≤ b)
    {w : ℝ → ℝ} {f : ℝ → State3}
    (hw_m : AEStronglyMeasurable w (volume.restrict (Icc a b)))
    (hw_b : ∀ᵐ τ ∂volume.restrict (Icc a b), |w τ| ≤ R) (hf : IntegrableOn f (Icc a b)) :
    IntervalIntegrable (fun τ ↦ w τ • f τ) volume a s := by
  have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs
  have hnorm : IntegrableOn (fun τ ↦ R * ‖f τ‖) (Icc a b) := hf.norm.const_mul R
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ha]
  refine (hnorm.mono_set hsub).mono'
    ((hw_m.smul hf.aestronglyMeasurable).mono_measure (Measure.restrict_mono hsub le_rfl)) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hw_b] with τ hτ
  rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hτ (norm_nonneg _)

private lemma tendsto_wte_weak_pt (p : WteParams) {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ T)
    {zLim : ℝ → State3} (hzLim_cont : ContinuousOn zLim (Icc t₀ T))
    {uSeq : ℕ → ℝ → ℝ × ℝ} {uLim : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (huSeq : ∀ n, IsAdmissibleControl p (uSeq n)) (huLim : IsAdmissibleControl p uLim)
    (hweak₁ : ∀ ψ : ℝ → ℝ, IntegrableOn ψ (Icc t₀ T) →
      Tendsto (fun n ↦ ∫ τ in t₀..T, (uSeq n τ).1 * ψ τ) atTop
        (𝓝 (∫ τ in t₀..T, (uLim τ).1 * ψ τ)))
    (hweak₂ : ∀ ψ : ℝ → ℝ, IntegrableOn ψ (Icc t₀ T) →
      Tendsto (fun n ↦ ∫ τ in t₀..T, (uSeq n τ).2 * ψ τ) atTop
        (𝓝 (∫ τ in t₀..T, (uLim τ).2 * ψ τ)))
    {s : ℝ} (hs : s ∈ Icc t₀ T) :
    Tendsto (fun n ↦ ∫ τ in t₀..s,
      (wteField p (zLim τ) (η τ) (uSeq n τ) - wteField p (zLim τ) (η τ) (uLim τ)))
      atTop (𝓝 0) := by
  let f₁ : ℝ → State3 := fun τ ↦ mkState3 (-(zLim τ 1 * zLim τ 0)) 0 (p.mu * zLim τ 1 * zLim τ 0)
  let f₂ : ℝ → State3 := fun _ ↦ mkState3 0 1 0
  have hf₁_int : IntegrableOn f₁ (Icc t₀ T) :=
    (continuous_mkState3.comp_continuousOn
      (((continuousOn_coord hzLim_cont 1).mul (continuousOn_coord hzLim_cont 0)).neg.prodMk
        (continuousOn_const.prodMk ((continuousOn_const.mul (continuousOn_coord hzLim_cont 1)).mul
          (continuousOn_coord hzLim_cont 0))))).integrableOn_Icc
  have hf₂_int : IntegrableOn f₂ (Icc t₀ T) := continuousOn_const.integrableOn_Icc
  have hq_b : ∀ v, IsAdmissibleControl p v →
      ∀ᵐ τ ∂volume.restrict (Icc t₀ T), |(v τ).1| ≤ p.qMax := fun v hv ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    have hq := control_fst_mem p ht₀ hv hτ; rw [abs_of_nonneg hq.1]; exact hq.2
  have hI_b : ∀ v, IsAdmissibleControl p v →
      ∀ᵐ τ ∂volume.restrict (Icc t₀ T), |(v τ).2| ≤ p.IMax := fun v hv ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    have hI := control_snd_mem p ht₀ hv hτ; rw [abs_of_nonneg hI.1]; exact hI.2
  have ht1 := Dynamics.tendsto_intervalIntegral_smul_of_tendsto_mul ht (left_mem_Icc.mpr ht) hs hs.1
    (fun n ↦ aesm_control_fst p (huSeq n) _) (fun n ↦ hq_b _ (huSeq n))
    (aesm_control_fst p huLim _) (hq_b _ huLim) hweak₁ hf₁_int
  have ht2 := Dynamics.tendsto_intervalIntegral_smul_of_tendsto_mul ht (left_mem_Icc.mpr ht) hs hs.1
    (fun n ↦ aesm_control_snd p (huSeq n) _) (fun n ↦ hI_b _ (huSeq n))
    (aesm_control_snd p huLim _) (hI_b _ huLim) hweak₂ hf₂_int
  have hcomb := (ht1.sub_const (∫ τ in t₀..s, (uLim τ).1 • f₁ τ)).add
    (ht2.sub_const (∫ τ in t₀..s, (uLim τ).2 • f₂ τ))
  simp only [sub_self, add_zero] at hcomb
  refine hcomb.congr fun n ↦ ?_
  have hi1 (v) (hv : IsAdmissibleControl p v) :
      IntervalIntegrable (fun τ ↦ (v τ).1 • f₁ τ) volume t₀ s :=
    intervalIntegrable_smul_control hs.1 hs.2 (aesm_control_fst p hv _) (hq_b v hv) hf₁_int
  have hi2 (v) (hv : IsAdmissibleControl p v) :
      IntervalIntegrable (fun τ ↦ (v τ).2 • f₂ τ) volume t₀ s :=
    intervalIntegrable_smul_control hs.1 hs.2 (aesm_control_snd p hv _) (hI_b v hv) hf₂_int
  rw [← intervalIntegral.integral_sub (hi1 _ (huSeq n)) (hi1 _ huLim),
    ← intervalIntegral.integral_sub (hi2 _ (huSeq n)) (hi2 _ huLim),
    ← intervalIntegral.integral_add ((hi1 _ (huSeq n)).sub (hi1 _ huLim))
      ((hi2 _ (huSeq n)).sub (hi2 _ huLim))]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  dsimp only [f₁, f₂]
  rw [wteField_eq_affine_control p (zLim τ) (η τ) (uSeq n τ),
    wteField_eq_affine_control p (zLim τ) (η τ) (uLim τ)]; abel

/-- **Weak-$*$ $L^\infty$ continuity of WtE trajectories**: if admissible controls `uSeq n`
converge weakly in `L¹([t₀, T])` to an admissible control `uLim` in both coordinates, then the
corresponding WtE trajectories converge uniformly on `[t₀, T]`. -/
theorem tendstoUniformlyOn_wteTraj_of_weak (p : WteParams) {t₀ T : ℝ}
    (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ T) (y : State3)
    {uSeq : ℕ → ℝ → ℝ × ℝ} {uLim : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (huSeq : ∀ n, IsAdmissibleControl p (uSeq n)) (huLim : IsAdmissibleControl p uLim)
    (hη : IsAdmissibleDisturb p η)
    (hweak₁ : ∀ ψ : ℝ → ℝ, IntegrableOn ψ (Icc t₀ T) →
      Tendsto (fun n ↦ ∫ τ in t₀..T, (uSeq n τ).1 * ψ τ) atTop
        (𝓝 (∫ τ in t₀..T, (uLim τ).1 * ψ τ)))
    (hweak₂ : ∀ ψ : ℝ → ℝ, IntegrableOn ψ (Icc t₀ T) →
      Tendsto (fun n ↦ ∫ τ in t₀..T, (uSeq n τ).2 * ψ τ) atTop
        (𝓝 (∫ τ in t₀..T, (uLim τ).2 * ψ τ))) :
    TendstoUniformlyOn (fun n ↦ wteTraj p t₀ T y (uSeq n) η)
      (wteTraj p t₀ T y uLim η) atTop (Icc t₀ T) := by
  set R : ℝ := wteTrajBound p T ‖y‖; have hR : 0 ≤ R := wteTrajBound_nonneg p T ‖y‖
  let zSeq (n : ℕ) := wteTraj p t₀ T y (uSeq n) η; let zLim := wteTraj p t₀ T y uLim η
  have hzSeq_cont := fun n ↦ continuousOn_wteTraj p ht₀ ht y (huSeq n) hη
  have hzLim_cont := continuousOn_wteTraj p ht₀ ht y huLim hη
  have hzSeq_bdd : ∀ n, ∀ τ ∈ Icc t₀ T, ‖zSeq n τ‖ ≤ R := fun n τ hτ ↦
    norm_wteTraj_le p ht₀ ht le_rfl (huSeq n) hη τ hτ
  have hzLim_bdd : ∀ τ ∈ Icc t₀ T, ‖zLim τ‖ ≤ R := fun τ hτ ↦
    norm_wteTraj_le p ht₀ ht le_rfl huLim hη τ hτ
  have hzSeq_int := fun n ↦ integrableOn_wteField p ht₀ (huSeq n) hη (hzSeq_cont n)
  have hzLim_int_seq := fun n ↦ integrableOn_wteField p ht₀ (huSeq n) hη hzLim_cont
  have hzLim_int := integrableOn_wteField p ht₀ huLim hη hzLim_cont
  let e : ℕ → ℝ → State3 := fun n s ↦
    ∫ τ in t₀..s, (wteField p (zLim τ) (η τ) (uSeq n τ) - wteField p (zLim τ) (η τ) (uLim τ))
  have he_lip : ∀ n, ∀ s₁ ∈ Icc t₀ T, ∀ s₂ ∈ Icc t₀ T,
      ‖e n s₁ - e n s₂‖ ≤ (2 * wteClampedBound p R) * |s₁ - s₂| := fun n ↦
    norm_integral_sub_le_const_mul_abs ((hzLim_int_seq n).sub hzLim_int) fun τ hτ ↦ by
      rw [wteField_eq_wteClampedField_of_norm_le p hR (hzLim_bdd τ hτ),
        wteField_eq_wteClampedField_of_norm_le p hR (hzLim_bdd τ hτ)]
      exact (norm_sub_le _ _).trans (by
        linarith [norm_wteClampedField_le p hR (zLim τ) (disturb_mem_Icc p ht₀ hη hτ)
            (control_mem_Icc p ht₀ (huSeq n) hτ),
          norm_wteClampedField_le p hR (zLim τ) (disturb_mem_Icc p ht₀ hη hτ)
            (control_mem_Icc p ht₀ huLim hτ)])
  have he_unif := tendstoUniformlyOn_zero_of_lipschitz_of_tendsto
    (mul_nonneg zero_le_two (wteClampedBound_nonneg p R)) he_lip
    (fun s hs ↦ tendsto_wte_weak_pt p ht₀ ht hzLim_cont huSeq huLim hweak₁ hweak₂ hs)
  rw [Metric.tendstoUniformlyOn_iff] at he_unif ⊢; intro ε hε
  let L := (wteClampedLipConst p R : ℝ)
  set δ : ℝ := ε / (2 * Real.exp (L * (T - t₀))); have hδ : 0 < δ := div_pos hε (by positivity)
  refine (he_unif δ hδ).mono fun n hn s hs ↦ ?_
  have hn' : ∀ τ ∈ Icc t₀ T, ‖e n τ‖ < δ := fun τ hτ ↦ by simpa only [dist_zero_left] using hn τ hτ
  have hgr : ∀ τ ∈ Icc t₀ T, ‖zSeq n τ - zLim τ‖ ≤ δ + L * ∫ σ in t₀..τ, ‖zSeq n σ - zLim σ‖ := by
    intro τ hτ
    have h1 := intervalIntegrable_of_Icc_sub hτ (hzSeq_int n)
    have h2 := intervalIntegrable_of_Icc_sub hτ (hzLim_int_seq n)
    have h3 := intervalIntegrable_of_Icc_sub hτ hzLim_int
    have hsplit : zSeq n τ - zLim τ =
        (∫ σ in t₀..τ, (wteField p (zSeq n σ) (η σ) (uSeq n σ) -
          wteField p (zLim σ) (η σ) (uSeq n σ))) + e n τ := by
      change wteTraj p t₀ T y (uSeq n) η τ - wteTraj p t₀ T y uLim η τ = _
      rw [wteTraj_eq_picard p ht₀ ht y (huSeq n) hη τ hτ,
        wteTraj_eq_picard p ht₀ ht y huLim hη τ hτ, ODE.picard_apply, ODE.picard_apply,
        add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub h1 h3]
      dsimp only [e, zSeq, zLim]; rw [← intervalIntegral.integral_add (h1.sub h2) (h2.sub h3)]
      exact intervalIntegral.integral_congr fun σ _ ↦ by abel
    have hnorm_int : IntervalIntegrable (fun σ ↦ L * ‖zSeq n σ - zLim σ‖) volume t₀ τ :=
      intervalIntegrable_of_Icc_sub hτ
        (continuousOn_const.mul ((hzSeq_cont n).sub hzLim_cont).norm).integrableOn_Icc
    have hbound_int : ‖∫ σ in t₀..τ, (wteField p (zSeq n σ) (η σ) (uSeq n σ) -
          wteField p (zLim σ) (η σ) (uSeq n σ))‖ ≤ L * ∫ σ in t₀..τ, ‖zSeq n σ - zLim σ‖ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.norm_integral_le_of_norm_le hτ.1 ?_ hnorm_int
      filter_upwards with σ hσ
      have hσ' : σ ∈ Icc t₀ T := ⟨hσ.1.le, hσ.2.trans hτ.2⟩
      rw [wteField_eq_wteClampedField_of_norm_le p hR (hzSeq_bdd n σ hσ'),
        wteField_eq_wteClampedField_of_norm_le p hR (hzLim_bdd σ hσ'),
        ← dist_eq_norm, ← dist_eq_norm]
      exact (lipschitzWith_wteClampedField p hR (η σ)
        (control_mem_Icc p ht₀ (huSeq n) hσ')).dist_le_mul (zSeq n σ) (zLim σ)
    rw [hsplit]; exact (norm_add_le _ _).trans (by linarith [hn' τ hτ])
  have hres := TauCeti.le_mul_exp_of_le_add_mul_integral ((hzSeq_cont n).sub hzLim_cont).norm
    (wteClampedLipConst p R).2 hgr s hs
  rw [dist_comm, dist_eq_norm]
  calc ‖zSeq n s - zLim s‖ ≤ δ * Real.exp (L * (s - t₀)) := hres
    _ ≤ δ * Real.exp (L * (T - t₀)) := by gcongr; exact hs.2
    _ = ε / 2 := by dsimp only [δ]; field_simp
    _ < ε := half_lt_self hε

private lemma hasDerivAt_mkState3 {x K E : ℝ → ℝ} {x' K' E' s : ℝ}
    (hx : HasDerivAt x x' s) (hK : HasDerivAt K K' s) (hE : HasDerivAt E E' s) :
    HasDerivAt (fun r ↦ mkState3 (x r) (K r) (E r)) (mkState3 x' K' E') s := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
  have he : (fun r ↦ mkState3 (x r) (K r) (E r)) = fun r ↦ e ![x r, K r, E r] := by
    ext r i; fin_cases i <;> rfl
  have hpi : HasDerivAt (fun r (i : Fin 3) ↦ ![x r, K r, E r] i) ![x', K', E'] s := by
    rw [hasDerivAt_pi]; intro i; fin_cases i <;> assumption
  rw [he]
  exact (e.hasFDerivAt.comp_hasDerivAt s hpi).congr_deriv (by ext i; fin_cases i <;> rfl)

/-- Concrete non-vacuity witness on `table2Params` matching the explicit exponential trajectory
under constant zero control `u = (0, 0)` and constant inflow `η = 25` from `(10, 5, 50)`. -/
theorem table2Params_wteTraj_witness {T : ℝ} (hT : 0 ≤ T) :
    let y := mkState3 10 5 50
    let u : ℝ → ℝ × ℝ := fun _ ↦ (0, 0)
    let η : ℝ → ℝ := fun _ ↦ 25
    let zExact : ℝ → State3 := fun s ↦
      mkState3 (125 - 115 * Real.exp (-0.2 * s)) (5 * Real.exp (-0.2 * s))
        ((50 - s) * Real.exp (-0.2 * s))
    (IsAdmissibleControl table2Params u ∧ IsAdmissibleDisturb table2Params η) ∧
      (∀ s ∈ Icc 0 T, wteTraj table2Params 0 T y u η s = zExact s) ∧
      (∀ s ∈ Icc 0 T, 0 ≤ wteTraj table2Params 0 T y u η s 0 ∧
        0 ≤ wteTraj table2Params 0 T y u η s 1 ∧
        ‖wteTraj table2Params 0 T y u η s‖ ≤ wteDomainTrajBound table2Params T) := by
  intro y u η zExact
  have hu : IsAdmissibleControl table2Params u :=
    isAdmissibleControl_const table2Params (zero_mem_controlBox table2Params)
  have hη : IsAdmissibleDisturb table2Params η := isAdmissibleDisturb_const table2Params (by
    rw [mem_disturbBox_iff]; have h1 : table2Params.etaMin = 22.5 := rfl
    have h2 : table2Params.etaMax = 27.5 := rfl; rw [h1, h2]; norm_num)
  have hzExact_cont : ContinuousOn zExact (Icc 0 T) :=
    (continuous_mkState3.comp (by fun_prop : Continuous fun s : ℝ ↦
      (125 - 115 * Real.exp (-0.2 * s),
        (5 * Real.exp (-0.2 * s), (50 - s) * Real.exp (-0.2 * s))))).continuousOn
  have hzExact_deriv : ∀ s, HasDerivAt zExact (wteField table2Params (zExact s) (η s) (u s)) s := by
    intro s
    have hβ : table2Params.beta = 0.2 := rfl; have hγ : table2Params.gamma = 0.2 := rfl
    have hα : table2Params.alpha = 0.2 := rfl; have hαK : table2Params.alphaK = 0.2 := rfl
    have hexp := ((hasDerivAt_id' s).const_mul (-0.2)).exp
    refine (hasDerivAt_mkState3
      (x' := 23 * Real.exp (-0.2 * s))
      (K' := -Real.exp (-0.2 * s))
      (E' := (-11 + 0.2 * s) * Real.exp (-0.2 * s))
      (((hexp.const_mul 115).const_sub 125).congr_deriv (by ring))
      ((hexp.const_mul 5).congr_deriv (by ring))
      ((((hasDerivAt_id' s).const_sub 50).mul hexp).congr_deriv (by ring))).congr_deriv ?_
    ext i; fin_cases i
    · change 23 * Real.exp (-0.2 * s) = wteField table2Params (zExact s) (η s) (u s) 0
      rw [wteField_zero, hβ]; change 23 * Real.exp (-0.2 * s) =
        25 - (0.2 + 0 * (5 * Real.exp (-0.2 * s))) * (125 - 115 * Real.exp (-0.2 * s)); ring
    · change -Real.exp (-0.2 * s) = wteField table2Params (zExact s) (η s) (u s) 1
      rw [wteField_one, hγ]; change -Real.exp (-0.2 * s) = 0 - 0.2 * (5 * Real.exp (-0.2 * s)); ring
    · change (-11 + 0.2 * s) * Real.exp (-0.2 * s) = wteField table2Params (zExact s) (η s) (u s) 2
      rw [wteField_two, hα, hαK]; change (-11 + 0.2 * s) * Real.exp (-0.2 * s) =
        table2Params.mu * 0 * (5 * Real.exp (-0.2 * s)) * (125 - 115 * Real.exp (-0.2 * s)) -
          0.2 * ((50 - s) * Real.exp (-0.2 * s)) - 0.2 * (5 * Real.exp (-0.2 * s)); ring
  have hzExact_eq : EqOn zExact (wteTraj table2Params 0 T y u η) (Icc 0 T) := by
    refine eqOn_wteTraj_of_picard table2Params le_rfl hT y hu hη hzExact_cont fun s hs ↦ ?_
    have hint := intervalIntegrable_of_Icc_sub hs
      (integrableOn_wteField table2Params le_rfl hu hη hzExact_cont)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hzExact_deriv τ) hint
    have hy0 : zExact 0 = y := by ext i; fin_cases i <;> simp [zExact, y]; norm_num
    rw [ODE.picard_apply, hftc, hy0]; abel
  have hyD : y ∈ feasibleDomain table2Params := by
    rw [mem_feasibleDomain_iff]
    have hxM : table2Params.xMax = 50 := rfl; have hKM : table2Params.KMax = 50 := rfl
    have hEM : table2Params.EMax = 50 := rfl
    simp only [y, mkState3_zero, mkState3_one, mkState3_two, hxM, hKM, hEM]; norm_num
  refine ⟨⟨hu, hη⟩, fun s hs ↦ (hzExact_eq hs).symm, fun s hs ↦ ⟨?_, ?_, ?_⟩⟩
  · exact wteTraj_zero_nonneg table2Params le_rfl hT
      (by dsimp only [y]; rw [mkState3_zero]; norm_num) hu hη s hs
  · exact wteTraj_one_nonneg table2Params le_rfl hT
      (by dsimp only [y]; rw [mkState3_one]; norm_num) hu hη s hs
  · exact norm_wteTraj_le_domain table2Params le_rfl hT hyD hu hη s hs

end WeakContinuityAndWitness

end Papers.arxiv_2510_11396
