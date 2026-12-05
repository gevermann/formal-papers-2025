module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nolbert Morales and Edward A. Turner, "Generalized Quasispecies Model with Time Delays and Periodic
Fluctuations in Replication", arXiv:2508.12424 (arXiv:2508.12424v1),
https://arxiv.org/abs/2508.12424. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2508_12424/README.md. -/

public import Papers.arxiv_2508_12424.SplitDelayOperators

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Parameter Envelopes, Open Boxes, and Averaged Algebraic System

Formalization of the mutation envelopes, open boxes, and time-averaged algebraic system in
Section 3 (`\label{sec:results}`) and `\eqref{App2}` of Nolbert Morales and Edward A. Turner,
*Generalized Quasispecies Model with Time Delays and Periodic Fluctuations in Replication*
(`arXiv:2508.12424v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`): `etaBound`, `nuBound`, `omegaBox`, `algEq0`, `algEq1`, `algMap`, `algDet`,
`literalAlgDet`, `exists_literalAlgDet_ne_algDet`, `algMapFDeriv`, `algRootSet`, `ConditionS`, and
`ConditionC`.
-/

public section

namespace Papers.arxiv_2508_12424

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Mutation bounds `η`, `ν` and open box `Ω_ε` -/

/-- Minimum mutation probability `η = min_{t ∈ [0, T]} {q(t), p(t)}`. -/
noncomputable def etaBound (T : ℝ) (q p : ℝ → ℝ) : ℝ :=
  min (sInf (q '' Icc 0 T)) (sInf (p '' Icc 0 T))

theorem etaBound_def (T : ℝ) (q p : ℝ → ℝ) :
    etaBound T q p = min (sInf (q '' Icc 0 T)) (sInf (p '' Icc 0 T)) := by rfl

/-- Maximum mutation probability `ν = max_{t ∈ [0, T]} {q(t), p(t)}`. -/
noncomputable def nuBound (T : ℝ) (q p : ℝ → ℝ) : ℝ :=
  max (sSup (q '' Icc 0 T)) (sSup (p '' Icc 0 T))

theorem nuBound_def (T : ℝ) (q p : ℝ → ℝ) :
    nuBound T q p = max (sSup (q '' Icc 0 T)) (sSup (p '' Icc 0 T)) := by rfl

private lemma continuous_periodic_mem_Icc_bounds {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_per : Function.Periodic g T) (t : ℝ) :
    sInf (g '' Icc 0 T) ≤ g t ∧ g t ≤ sSup (g '' Icc 0 T) := by
  let r : ℝ := Int.fract (t / T) * T
  have hr : r ∈ Icc 0 T := mem_Icc_of_Ico (Int.fract_div_mul_self_mem_Ico T t hT)
  have hcomp : IsCompact (g '' Icc 0 T) := isCompact_Icc.image hg_cont
  rw [← Int.fract_div_mul_self_add_zsmul_eq T t hT.ne', hg_per.zsmul ⌊t / T⌋ r]
  exact ⟨csInf_le hcomp.bddBelow ⟨r, hr, rfl⟩, le_csSup hcomp.bddAbove ⟨r, hr, rfl⟩⟩

theorem etaBound_le_q {T : ℝ} (hT : 0 < T) {q p : ℝ → ℝ}
    (hq_cont : Continuous q) (hq_per : Function.Periodic q T) (t : ℝ) :
    etaBound T q p ≤ q t := by
  rw [etaBound_def]
  exact (min_le_left _ _).trans (continuous_periodic_mem_Icc_bounds hT hq_cont hq_per t).1

theorem etaBound_le_p {T : ℝ} (hT : 0 < T) {q p : ℝ → ℝ}
    (hp_cont : Continuous p) (hp_per : Function.Periodic p T) (t : ℝ) :
    etaBound T q p ≤ p t := by
  rw [etaBound_def]
  exact (min_le_right _ _).trans (continuous_periodic_mem_Icc_bounds hT hp_cont hp_per t).1

theorem q_le_nuBound {T : ℝ} (hT : 0 < T) {q p : ℝ → ℝ}
    (hq_cont : Continuous q) (hq_per : Function.Periodic q T) (t : ℝ) :
    q t ≤ nuBound T q p := by
  rw [nuBound_def]
  exact (continuous_periodic_mem_Icc_bounds hT hq_cont hq_per t).2.trans (le_max_left _ _)

theorem p_le_nuBound {T : ℝ} (hT : 0 < T) {q p : ℝ → ℝ}
    (hp_cont : Continuous p) (hp_per : Function.Periodic p T) (t : ℝ) :
    p t ≤ nuBound T q p := by
  rw [nuBound_def]
  exact (continuous_periodic_mem_Icc_bounds hT hp_cont hp_per t).2.trans (le_max_right _ _)

theorem etaBound_le_nuBound {T : ℝ} (hT : 0 < T) {q p : ℝ → ℝ}
    (hq_cont : Continuous q) (hq_per : Function.Periodic q T) :
    etaBound T q p ≤ nuBound T q p :=
  (etaBound_le_q hT hq_cont hq_per 0).trans (q_le_nuBound hT hq_cont hq_per 0)

/-- Open rectangular domain `Ω_ε ⊂ C(AddCircle T, ℝ) × C(AddCircle T, ℝ)`. -/
def omegaBox (T : ℝ) (η ν ε : ℝ) : Set (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) :=
  {x | (∀ t, x.1 t ∈ Ioo (η - ε) (ν + ε)) ∧ (∀ t, x.2 t ∈ Ioo (1 - ν - ε) (1 - η + ε))}

theorem omegaBox_def (T η ν ε : ℝ) :
    omegaBox T η ν ε =
      {x | (∀ t, x.1 t ∈ Ioo (η - ε) (ν + ε)) ∧
        (∀ t, x.2 t ∈ Ioo (1 - ν - ε) (1 - η + ε))} := by rfl
@[simp] theorem mem_omegaBox_iff {T η ν ε : ℝ} (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) :
    x ∈ omegaBox T η ν ε ↔
      (∀ t, x.1 t ∈ Ioo (η - ε) (ν + ε)) ∧
        (∀ t, x.2 t ∈ Ioo (1 - ν - ε) (1 - η + ε)) := by rfl

private lemma isOpen_setOf_forall_mem_Ioo {T : ℝ} [Fact (0 < T)] (a b : ℝ) :
    IsOpen {θ : C(AddCircle T, ℝ) | ∀ t, θ t ∈ Ioo a b} := by
  by_cases hab : a < b
  · have hr : 0 < (b - a) / 2 := half_pos (sub_pos.mpr hab)
    have heq : {θ : C(AddCircle T, ℝ) | ∀ t, θ t ∈ Ioo a b} =
        Metric.ball (ContinuousMap.const (AddCircle T) ((a + b) / 2)) ((b - a) / 2) := by
      ext θ; simp only [Set.mem_ofPred_eq, Metric.mem_ball, ContinuousMap.dist_lt_iff hr,
        ContinuousMap.const_apply, Real.dist_eq, abs_sub_lt_iff]
      exact ⟨fun h t ↦ ⟨by linarith [(h t).2], by linarith [(h t).1]⟩,
        fun h t ↦ ⟨by linarith [(h t).2], by linarith [(h t).1]⟩⟩
    rw [heq]; exact Metric.isOpen_ball
  · have heq : {θ : C(AddCircle T, ℝ) | ∀ t, θ t ∈ Ioo a b} = ∅ := by
      ext θ; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h ↦ hab ((h 0).1.trans (h 0).2)
    rw [heq]; exact isOpen_empty

/-- `omegaBox T η ν ε` is open in `C(AddCircle T, ℝ) × C(AddCircle T, ℝ)`. -/
theorem isOpen_omegaBox {T : ℝ} [Fact (0 < T)] (η ν ε : ℝ) : IsOpen (omegaBox T η ν ε) := by
  rw [omegaBox_def]
  exact (isOpen_setOf_forall_mem_Ioo _ _).prod (isOpen_setOf_forall_mem_Ioo _ _)

/-- `omegaBox T η ν ε` is bounded in `C(AddCircle T, ℝ) × C(AddCircle T, ℝ)`. -/
theorem isBounded_omegaBox {T : ℝ} [Fact (0 < T)] (η ν ε : ℝ) :
    Bornology.IsBounded (omegaBox T η ν ε) := by
  refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr
    ⟨max (max |η - ε| |ν + ε|) (max |1 - ν - ε| |1 - η + ε|), fun x hx ↦ ?_⟩
  rw [mem_omegaBox_iff] at hx; rw [mem_closedBall_zero_iff, Prod.norm_def]
  have hb : ∀ a b : ℝ, ∀ θ : C(AddCircle T, ℝ), (∀ t, θ t ∈ Ioo a b) →
      ‖θ‖ ≤ max |a| |b| := fun a b θ hθ ↦
    (ContinuousMap.norm_le _ (le_trans (abs_nonneg _) (le_max_left _ _))).mpr fun t ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hθ t).1, neg_le_abs a, le_max_left |a| |b|],
        by linarith [(hθ t).2, le_abs_self b, le_max_right |a| |b|]⟩
  exact max_le ((hb _ _ x.1 hx.1).trans (le_max_left _ _))
    ((hb _ _ x.2 hx.2).trans (le_max_right _ _))

private lemma isClosed_setOf_forall_mem_Icc {T : ℝ} (a b : ℝ) :
    IsClosed {θ : C(AddCircle T, ℝ) | ∀ t, θ t ∈ Icc a b} := by
  have heq : {θ : C(AddCircle T, ℝ) | ∀ t, θ t ∈ Icc a b} =
      ⋂ t : AddCircle T, {θ : C(AddCircle T, ℝ) | θ t ∈ Icc a b} := by ext θ; simp
  rw [heq]; exact isClosed_iInter fun t ↦ isClosed_Icc.preimage (continuous_eval_const t)

/-- Points in `closure (omegaBox T η ν ε)` satisfy the closed box inequalities everywhere. -/
theorem mem_closure_omegaBox_imp {T η ν ε : ℝ} {x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)}
    (hx : x ∈ closure (omegaBox T η ν ε)) :
    (∀ t, x.1 t ∈ Icc (η - ε) (ν + ε)) ∧ (∀ t, x.2 t ∈ Icc (1 - ν - ε) (1 - η + ε)) := by
  exact closure_minimal
    (fun y hy ↦ by
      rw [mem_omegaBox_iff] at hy
      exact ⟨fun t ↦ Ioo_subset_Icc_self (hy.1 t), fun t ↦ Ioo_subset_Icc_self (hy.2 t)⟩)
    ((isClosed_setOf_forall_mem_Icc _ _).prod (isClosed_setOf_forall_mem_Icc _ _)) hx

/-- Points on `frontier (omegaBox T η ν ε)` lie in the closed box and attain at least one
boundary value. -/
theorem mem_frontier_omegaBox_imp {T : ℝ} [Fact (0 < T)] {η ν ε : ℝ}
    {x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)} (hx : x ∈ frontier (omegaBox T η ν ε)) :
    ((∀ t, x.1 t ∈ Icc (η - ε) (ν + ε)) ∧ (∀ t, x.2 t ∈ Icc (1 - ν - ε) (1 - η + ε))) ∧
      ((∃ t : AddCircle T, x.1 t = η - ε ∨ x.1 t = ν + ε) ∨
        (∃ t : AddCircle T, x.2 t = 1 - ν - ε ∨ x.2 t = 1 - η + ε)) := by
  have hcl := mem_closure_omegaBox_imp hx.1; refine ⟨hcl, ?_⟩
  have hnot : x ∉ omegaBox T η ν ε := by
    have h2 := hx.2; rwa [(isOpen_omegaBox η ν ε).interior_eq] at h2
  by_contra hnone; push Not at hnone
  exact hnot ((mem_omegaBox_iff x).mpr
    ⟨fun t ↦ ⟨lt_of_le_of_ne (hcl.1 t).1 (Ne.symm (hnone.1 t).1),
        lt_of_le_of_ne (hcl.1 t).2 (hnone.1 t).2⟩,
      fun t ↦ ⟨lt_of_le_of_ne (hcl.2 t).1 (Ne.symm (hnone.2 t).1),
        lt_of_le_of_ne (hcl.2 t).2 (hnone.2 t).2⟩⟩)

/-- Real-time (`periodicEval`) boundary attainment for `x ∈ frontier (omegaBox T η ν ε)`. -/
theorem mem_frontier_omegaBox_periodicEval_imp {T : ℝ} [Fact (0 < T)] {η ν ε : ℝ}
    {x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)} (hx : x ∈ frontier (omegaBox T η ν ε)) :
    ((∀ t, periodicEval x.1 t ∈ Icc (η - ε) (ν + ε)) ∧
      (∀ t, periodicEval x.2 t ∈ Icc (1 - ν - ε) (1 - η + ε))) ∧
      ((∃ t : ℝ, periodicEval x.1 t = η - ε ∨ periodicEval x.1 t = ν + ε) ∨
        (∃ t : ℝ, periodicEval x.2 t = 1 - ν - ε ∨ periodicEval x.2 t = 1 - η + ε)) := by
  obtain ⟨⟨h1, h2⟩, hbd⟩ := mem_frontier_omegaBox_imp hx
  refine ⟨⟨fun t ↦ h1 _, fun t ↦ h2 _⟩, ?_⟩
  rcases hbd with ⟨z, hz⟩ | ⟨z, hz⟩
  · obtain ⟨t, -, rfl⟩ := AddCircle.eq_coe_Ico (p := T) z; exact Or.inl ⟨t, hz⟩
  · obtain ⟨t, -, rfl⟩ := AddCircle.eq_coe_Ico (p := T) z; exact Or.inr ⟨t, hz⟩

theorem preimage_constPair_omegaBox {T η ν ε : ℝ} :
    (fun xy : ℝ × ℝ ↦ constPair (T := T) xy.1 xy.2) ⁻¹' omegaBox T η ν ε =
      Ioo (η - ε) (ν + ε) ×ˢ Ioo (1 - ν - ε) (1 - η + ε) := by
  ext ⟨a, b⟩
  simp only [mem_preimage, mem_omegaBox_iff, constPair_fst, constPair_snd,
    ContinuousMap.const_apply, forall_const, mem_prod]

/-! ### 2. Averaged algebraic system `\eqref{sist}` and `projQ` action on constant pairs -/

/-- First equation of the averaged algebraic system `\eqref{sist}`. -/
noncomputable def algEq0 (T : ℝ) (f₀ f₁ q p ψ : ℝ → ℝ) (x y : ℝ) : ℝ :=
  ODE.periodicAverage T (fun t ↦ q t * f₀ t) * ψ x +
    ODE.periodicAverage T (fun t ↦ p t * f₁ t) * ψ y -
    x * (ODE.periodicAverage T f₀ * ψ x + ODE.periodicAverage T f₁ * ψ y)

theorem algEq0_def (T : ℝ) (f₀ f₁ q p ψ : ℝ → ℝ) (x y : ℝ) :
    algEq0 T f₀ f₁ q p ψ x y =
      ODE.periodicAverage T (fun t ↦ q t * f₀ t) * ψ x +
        ODE.periodicAverage T (fun t ↦ p t * f₁ t) * ψ y -
        x * (ODE.periodicAverage T f₀ * ψ x + ODE.periodicAverage T f₁ * ψ y) := by rfl

/-- Second equation of the averaged algebraic system `\eqref{sist}`. -/
noncomputable def algEq1 (T : ℝ) (f₀ f₁ q p ψ : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (ODE.periodicAverage T f₀ - ODE.periodicAverage T (fun t ↦ q t * f₀ t)) * ψ x +
    (ODE.periodicAverage T f₁ - ODE.periodicAverage T (fun t ↦ p t * f₁ t)) * ψ y -
    y * (ODE.periodicAverage T f₀ * ψ x + ODE.periodicAverage T f₁ * ψ y)

theorem algEq1_def (T : ℝ) (f₀ f₁ q p ψ : ℝ → ℝ) (x y : ℝ) :
    algEq1 T f₀ f₁ q p ψ x y =
      (ODE.periodicAverage T f₀ - ODE.periodicAverage T (fun t ↦ q t * f₀ t)) * ψ x +
        (ODE.periodicAverage T f₁ - ODE.periodicAverage T (fun t ↦ p t * f₁ t)) * ψ y -
        y * (ODE.periodicAverage T f₀ * ψ x + ODE.periodicAverage T f₁ * ψ y) := by rfl

/-- Averaged algebraic map `(x, y) ↦ (algEq0 ..., algEq1 ...)` corresponding to `\eqref{sist}`. -/
noncomputable def algMap (T : ℝ) (f₀ f₁ q p ψ : ℝ → ℝ) (xy : ℝ × ℝ) : ℝ × ℝ :=
  (algEq0 T f₀ f₁ q p ψ xy.1 xy.2, algEq1 T f₀ f₁ q p ψ xy.1 xy.2)

theorem algMap_def (T : ℝ) (f₀ f₁ q p ψ : ℝ → ℝ) (xy : ℝ × ℝ) :
    algMap T f₀ f₁ q p ψ xy =
      (algEq0 T f₀ f₁ q p ψ xy.1 xy.2, algEq1 T f₀ f₁ q p ψ xy.1 xy.2) := by rfl
@[simp] theorem algMap_apply (T : ℝ) (f₀ f₁ q p ψ : ℝ → ℝ) (xy : ℝ × ℝ) :
    algMap T f₀ f₁ q p ψ xy =
      (algEq0 T f₀ f₁ q p ψ xy.1 xy.2, algEq1 T f₀ f₁ q p ψ xy.1 xy.2) := by rfl

private lemma periodicAverage_twoSpeciesRhsPair_const {T : ℝ}
    {f₀ f₁ q p : ℝ → ℝ} (hf₀c : Continuous f₀) (hf₁c : Continuous f₁)
    (hqc : Continuous q) (hpc : Continuous p) (g₀ g₁ x y : ℝ) :
    ODE.periodicAverage T (fun t ↦ f₀ t * q t * g₀ + f₁ t * p t * g₁ -
        x * (f₀ t * g₀ + f₁ t * g₁)) =
      ODE.periodicAverage T (fun t ↦ q t * f₀ t) * g₀ +
        ODE.periodicAverage T (fun t ↦ p t * f₁ t) * g₁ -
        x * (ODE.periodicAverage T f₀ * g₀ + ODE.periodicAverage T f₁ * g₁) ∧
      ODE.periodicAverage T (fun t ↦ f₀ t * (1 - q t) * g₀ + f₁ t * (1 - p t) * g₁ -
          y * (f₀ t * g₀ + f₁ t * g₁)) =
        (ODE.periodicAverage T f₀ - ODE.periodicAverage T (fun t ↦ q t * f₀ t)) * g₀ +
          (ODE.periodicAverage T f₁ - ODE.periodicAverage T (fun t ↦ p t * f₁ t)) * g₁ -
          y * (ODE.periodicAverage T f₀ * g₀ + ODE.periodicAverage T f₁ * g₁) := by
  have hi₀ := hf₀c.intervalIntegrable (μ := volume) 0 T
  have hi₁ := hf₁c.intervalIntegrable (μ := volume) 0 T
  have hiq : IntervalIntegrable (fun t ↦ q t * f₀ t) volume 0 T :=
    (hqc.mul hf₀c).intervalIntegrable (μ := volume) 0 T
  have hip : IntervalIntegrable (fun t ↦ p t * f₁ t) volume 0 T :=
    (hpc.mul hf₁c).intervalIntegrable (μ := volume) 0 T
  refine ⟨?_, ?_⟩
  · rw [show (fun t ↦ f₀ t * q t * g₀ + f₁ t * p t * g₁ - x * (f₀ t * g₀ + f₁ t * g₁)) =
        fun t ↦ (g₀ * (q t * f₀ t) + g₁ * (p t * f₁ t)) - (x * g₀ * f₀ t + x * g₁ * f₁ t) from
        funext fun t ↦ by ring,
      ODE.periodicAverage_sub ((hiq.const_mul g₀).add (hip.const_mul g₁))
        ((hi₀.const_mul _).add (hi₁.const_mul _)),
      ODE.periodicAverage_add (hiq.const_mul g₀) (hip.const_mul g₁),
      ODE.periodicAverage_add (hi₀.const_mul _) (hi₁.const_mul _)]
    simp only [ODE.periodicAverage_const_mul]; ring
  · rw [show (fun t ↦ f₀ t * (1 - q t) * g₀ + f₁ t * (1 - p t) * g₁ - y * (f₀ t * g₀ + f₁ t * g₁)) =
        fun t ↦ (g₀ * (f₀ t - q t * f₀ t) + g₁ * (f₁ t - p t * f₁ t)) -
          (y * g₀ * f₀ t + y * g₁ * f₁ t) from funext fun t ↦ by ring,
      ODE.periodicAverage_sub (((hi₀.sub hiq).const_mul g₀).add ((hi₁.sub hip).const_mul g₁))
        ((hi₀.const_mul _).add (hi₁.const_mul _)),
      ODE.periodicAverage_add ((hi₀.sub hiq).const_mul g₀) ((hi₁.sub hip).const_mul g₁),
      ODE.periodicAverage_add (hi₀.const_mul _) (hi₁.const_mul _),
      ODE.periodicAverage_const_mul, ODE.periodicAverage_const_mul,
      ODE.periodicAverage_const_mul, ODE.periodicAverage_const_mul,
      ODE.periodicAverage_sub hi₀ hiq, ODE.periodicAverage_sub hi₁ hip]
    ring

/-- Action of `projQ ∘ quasispeciesNemytskii` on constant pairs `(const x, const y)` in
`[0, 1] × [0, 1]`. -/
theorem projQ_quasispeciesNemytskii_constPair_of_mem_Icc (T : ℝ) [Fact (0 < T)]
    (f₀ f₁ q p : ℝ → ℝ) (hf₀c : Continuous f₀) (hf₀p : Function.Periodic f₀ T)
    (hf₁c : Continuous f₁) (hf₁p : Function.Periodic f₁ T) (hqc : Continuous q)
    (hqp : Function.Periodic q T) (hpc : Continuous p) (hpp : Function.Periodic p T)
    (τ₀ τ₁ ψ : ℝ → ℝ) (hτ₀c : Continuous τ₀) (hτ₀p : Function.Periodic τ₀ T)
    (hτ₁c : Continuous τ₁) (hτ₁p : Function.Periodic τ₁ T) (hψc : ContinuousOn ψ (Icc 0 1))
    {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    projQ (quasispeciesNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
        τ₀ τ₁ ψ hτ₀c hτ₀p hτ₁c hτ₁p hψc (constPair x y)) =
      constPair (algEq0 T f₀ f₁ q p ψ x y) (algEq1 T f₀ f₁ q p ψ x y) := by
  have havg := periodicAverage_twoSpeciesRhsPair_const (T := T) hf₀c hf₁c hqc hpc (ψ x) (ψ y) x y
  rw [projQ_apply, circleAvg_def, circleAvg_def,
    show periodicEval (quasispeciesNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
      τ₀ τ₁ ψ hτ₀c hτ₀p hτ₁c hτ₁p hψc (constPair x y)).1 =
      fun t ↦ f₀ t * q t * ψ x + f₁ t * p t * ψ y - x * (f₀ t * ψ x + f₁ t * ψ y) from
      funext fun t ↦ by
        rw [periodicEval_quasispeciesNemytskii_fst]
        simp only [periodicEval_apply, constPair_fst, constPair_snd, ContinuousMap.const_apply,
          projIcc_of_mem zero_le_one hx, projIcc_of_mem zero_le_one hy],
    show periodicEval (quasispeciesNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
      τ₀ τ₁ ψ hτ₀c hτ₀p hτ₁c hτ₁p hψc (constPair x y)).2 =
      fun t ↦ f₀ t * (1 - q t) * ψ x + f₁ t * (1 - p t) * ψ y - y * (f₀ t * ψ x + f₁ t * ψ y) from
      funext fun t ↦ by
        rw [periodicEval_quasispeciesNemytskii_snd]
        simp only [periodicEval_apply, constPair_fst, constPair_snd, ContinuousMap.const_apply,
          projIcc_of_mem zero_le_one hx, projIcc_of_mem zero_le_one hy],
    havg.1, havg.2]
  rfl

/-- Action of `projQ ∘ splitDelayLogisticNemytskii` on constant pairs `(const x, const y)`. -/
theorem projQ_splitDelayLogisticNemytskii_constPair (T : ℝ) [Fact (0 < T)]
    (f₀ f₁ q p : ℝ → ℝ) (hf₀c : Continuous f₀) (hf₀p : Function.Periodic f₀ T)
    (hf₁c : Continuous f₁) (hf₁p : Function.Periodic f₁ T) (hqc : Continuous q)
    (hqp : Function.Periodic q T) (hpc : Continuous p) (hpp : Function.Periodic p T)
    (τ₁₀ τ₂₀ τ₁₁ τ₂₁ : ℝ → ℝ) (hτ₁₀c : Continuous τ₁₀) (hτ₁₀p : Function.Periodic τ₁₀ T)
    (hτ₂₀c : Continuous τ₂₀) (hτ₂₀p : Function.Periodic τ₂₀ T) (hτ₁₁c : Continuous τ₁₁)
    (hτ₁₁p : Function.Periodic τ₁₁ T) (hτ₂₁c : Continuous τ₂₁) (hτ₂₁p : Function.Periodic τ₂₁ T)
    (x y : ℝ) :
    projQ (splitDelayLogisticNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
        τ₁₀ τ₂₀ τ₁₁ τ₂₁ hτ₁₀c hτ₁₀p hτ₂₀c hτ₂₀p hτ₁₁c hτ₁₁p hτ₂₁c hτ₂₁p (constPair x y)) =
      constPair (algEq0 T f₀ f₁ q p (fun u ↦ u * (1 - u)) x y)
        (algEq1 T f₀ f₁ q p (fun u ↦ u * (1 - u)) x y) := by
  have havg := periodicAverage_twoSpeciesRhsPair_const (T := T) hf₀c hf₁c hqc hpc
    (x * (1 - x)) (y * (1 - y)) x y
  rw [projQ_apply, circleAvg_def, circleAvg_def,
    show periodicEval (splitDelayLogisticNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
      τ₁₀ τ₂₀ τ₁₁ τ₂₁ hτ₁₀c hτ₁₀p hτ₂₀c hτ₂₀p hτ₁₁c hτ₁₁p hτ₂₁c hτ₂₁p (constPair x y)).1 =
      fun t ↦ f₀ t * q t * (x * (1 - x)) + f₁ t * p t * (y * (1 - y)) -
        x * (f₀ t * (x * (1 - x)) + f₁ t * (y * (1 - y))) from
      funext fun t ↦ by
        rw [periodicEval_splitDelayLogisticNemytskii_fst]
        simp only [twoSpeciesRhsPair_fst, periodicEval_apply, constPair_fst, constPair_snd,
          ContinuousMap.const_apply],
    show periodicEval (splitDelayLogisticNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
      τ₁₀ τ₂₀ τ₁₁ τ₂₁ hτ₁₀c hτ₁₀p hτ₂₀c hτ₂₀p hτ₁₁c hτ₁₁p hτ₂₁c hτ₂₁p (constPair x y)).2 =
      fun t ↦ f₀ t * (1 - q t) * (x * (1 - x)) + f₁ t * (1 - p t) * (y * (1 - y)) -
        y * (f₀ t * (x * (1 - x)) + f₁ t * (y * (1 - y))) from
      funext fun t ↦ by
        rw [periodicEval_splitDelayLogisticNemytskii_snd]
        simp only [twoSpeciesRhsPair_snd, periodicEval_apply, constPair_fst, constPair_snd,
          ContinuousMap.const_apply],
    havg.1, havg.2]
  rfl

/-! ### 3. Jacobian determinant `N`, Fréchet derivative of `-algMap`, `[S]`, and `[C]` -/

/-- Exact Jacobian determinant `\det D(QN)(x, y) = \det D(-QN)(x, y)` of `algMap`
(with `y * ψ' y` in the second diagonal factor). -/
noncomputable def algDet (T : ℝ) (f₀ f₁ q p ψ ψ' : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (ODE.periodicAverage T (fun t ↦ q t * f₀ t) * ψ' x -
      ODE.periodicAverage T f₀ * (ψ x + x * ψ' x) - ODE.periodicAverage T f₁ * ψ y) *
    ((ODE.periodicAverage T f₁ - ODE.periodicAverage T (fun t ↦ p t * f₁ t)) * ψ' y -
      ODE.periodicAverage T f₁ * (ψ y + y * ψ' y) - ODE.periodicAverage T f₀ * ψ x) -
    (ODE.periodicAverage T f₀ - ODE.periodicAverage T (fun t ↦ q t * f₀ t) -
        ODE.periodicAverage T f₀ * y) *
      (ODE.periodicAverage T (fun t ↦ p t * f₁ t) - ODE.periodicAverage T f₁ * x) *
      ψ' x * ψ' y

theorem algDet_def (T : ℝ) (f₀ f₁ q p ψ ψ' : ℝ → ℝ) (x y : ℝ) :
    algDet T f₀ f₁ q p ψ ψ' x y =
      (ODE.periodicAverage T (fun t ↦ q t * f₀ t) * ψ' x -
          ODE.periodicAverage T f₀ * (ψ x + x * ψ' x) - ODE.periodicAverage T f₁ * ψ y) *
        ((ODE.periodicAverage T f₁ - ODE.periodicAverage T (fun t ↦ p t * f₁ t)) * ψ' y -
          ODE.periodicAverage T f₁ * (ψ y + y * ψ' y) - ODE.periodicAverage T f₀ * ψ x) -
        (ODE.periodicAverage T f₀ - ODE.periodicAverage T (fun t ↦ q t * f₀ t) -
            ODE.periodicAverage T f₀ * y) *
          (ODE.periodicAverage T (fun t ↦ p t * f₁ t) - ODE.periodicAverage T f₁ * x) *
          ψ' x * ψ' y := by rfl

/-- Literal formula for `\mathcal{N}(x, y)` printed in `arXiv:2508.12424v1` (line 260),
with `y * ψ' x` in the second diagonal factor. -/
noncomputable def literalAlgDet (T : ℝ) (f₀ f₁ q p ψ ψ' : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (ODE.periodicAverage T (fun t ↦ q t * f₀ t) * ψ' x -
      ODE.periodicAverage T f₀ * (ψ x + x * ψ' x) - ODE.periodicAverage T f₁ * ψ y) *
    ((ODE.periodicAverage T f₁ - ODE.periodicAverage T (fun t ↦ p t * f₁ t)) * ψ' y -
      ODE.periodicAverage T f₁ * (ψ y + y * ψ' x) - ODE.periodicAverage T f₀ * ψ x) -
    (ODE.periodicAverage T f₀ - ODE.periodicAverage T (fun t ↦ q t * f₀ t) -
        ODE.periodicAverage T f₀ * y) *
      (ODE.periodicAverage T (fun t ↦ p t * f₁ t) - ODE.periodicAverage T f₁ * x) *
      ψ' x * ψ' y

theorem literalAlgDet_def (T : ℝ) (f₀ f₁ q p ψ ψ' : ℝ → ℝ) (x y : ℝ) :
    literalAlgDet T f₀ f₁ q p ψ ψ' x y =
      (ODE.periodicAverage T (fun t ↦ q t * f₀ t) * ψ' x -
          ODE.periodicAverage T f₀ * (ψ x + x * ψ' x) - ODE.periodicAverage T f₁ * ψ y) *
        ((ODE.periodicAverage T f₁ - ODE.periodicAverage T (fun t ↦ p t * f₁ t)) * ψ' y -
          ODE.periodicAverage T f₁ * (ψ y + y * ψ' x) - ODE.periodicAverage T f₀ * ψ x) -
        (ODE.periodicAverage T f₀ - ODE.periodicAverage T (fun t ↦ q t * f₀ t) -
            ODE.periodicAverage T f₀ * y) *
          (ODE.periodicAverage T (fun t ↦ p t * f₁ t) - ODE.periodicAverage T f₁ * x) *
          ψ' x * ψ' y := by rfl

/-- Explicit Fréchet derivative `D(algMap)` at `(x, y)` as `(ℝ × ℝ) →L[ℝ] (ℝ × ℝ)`. -/
noncomputable def algMapFDeriv (T : ℝ) (f₀ f₁ q p ψ ψ' : ℝ → ℝ) (x y : ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let a₀ := ODE.periodicAverage T f₀; let a₁ := ODE.periodicAverage T f₁
  let b₀ := ODE.periodicAverage T (fun t ↦ q t * f₀ t)
  let b₁ := ODE.periodicAverage T (fun t ↦ p t * f₁ t)
  ContinuousLinearMap.prod
    ((b₀ * ψ' x - a₀ * (ψ x + x * ψ' x) - a₁ * ψ y) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      ((b₁ - a₁ * x) * ψ' y) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (((a₀ - b₀ - a₀ * y) * ψ' x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      ((a₁ - b₁) * ψ' y - a₁ * (ψ y + y * ψ' y) - a₀ * ψ x) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem algMapFDeriv_def (T : ℝ) (f₀ f₁ q p ψ ψ' : ℝ → ℝ) (x y : ℝ) :
    algMapFDeriv T f₀ f₁ q p ψ ψ' x y =
      let a₀ := ODE.periodicAverage T f₀; let a₁ := ODE.periodicAverage T f₁
      let b₀ := ODE.periodicAverage T (fun t ↦ q t * f₀ t)
      let b₁ := ODE.periodicAverage T (fun t ↦ p t * f₁ t)
      ContinuousLinearMap.prod
        ((b₀ * ψ' x - a₀ * (ψ x + x * ψ' x) - a₁ * ψ y) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((b₁ - a₁ * x) * ψ' y) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (((a₀ - b₀ - a₀ * y) * ψ' x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((a₁ - b₁) * ψ' y - a₁ * (ψ y + y * ψ' y) - a₀ * ψ x) •
            ContinuousLinearMap.snd ℝ ℝ ℝ) := by rfl
@[simp] theorem algMapFDeriv_apply (T : ℝ) (f₀ f₁ q p ψ ψ' : ℝ → ℝ) (x y : ℝ) (v : ℝ × ℝ) :
    algMapFDeriv T f₀ f₁ q p ψ ψ' x y v =
      let a₀ := ODE.periodicAverage T f₀; let a₁ := ODE.periodicAverage T f₁
      let b₀ := ODE.periodicAverage T (fun t ↦ q t * f₀ t)
      let b₁ := ODE.periodicAverage T (fun t ↦ p t * f₁ t)
      ((b₀ * ψ' x - a₀ * (ψ x + x * ψ' x) - a₁ * ψ y) * v.1 + ((b₁ - a₁ * x) * ψ' y) * v.2,
       ((a₀ - b₀ - a₀ * y) * ψ' x) * v.1 +
        ((a₁ - b₁) * ψ' y - a₁ * (ψ y + y * ψ' y) - a₀ * ψ x) * v.2) := by rfl

/-- Fréchet differentiability of `algMap` at `(x, y)` with derivative `algMapFDeriv`. -/
theorem hasFDerivAt_algMap (T : ℝ) (f₀ f₁ q p ψ ψ' : ℝ → ℝ) {x y : ℝ}
    (hψx : HasDerivAt ψ (ψ' x) x) (hψy : HasDerivAt ψ (ψ' y) y) :
    HasFDerivAt (algMap T f₀ f₁ q p ψ) (algMapFDeriv T f₀ f₁ q p ψ ψ' x y) (x, y) := by
  let a₀ := ODE.periodicAverage T f₀; let a₁ := ODE.periodicAverage T f₁
  let b₀ := ODE.periodicAverage T (fun t ↦ q t * f₀ t)
  let b₁ := ODE.periodicAverage T (fun t ↦ p t * f₁ t)
  have h1 := hψx.comp_hasFDerivAt (x, y) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have h2 := hψy.comp_hasFDerivAt (x, y) (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hphi := (h1.const_mul a₀).add (h2.const_mul a₁)
  have hfst : HasFDerivAt (fun xy : ℝ × ℝ ↦ algEq0 T f₀ f₁ q p ψ xy.1 xy.2) _ (x, y) :=
    ((h1.const_mul b₀).add (h2.const_mul b₁)).sub (hasFDerivAt_fst.mul hphi)
  have hsnd : HasFDerivAt (fun xy : ℝ × ℝ ↦ algEq1 T f₀ f₁ q p ψ xy.1 xy.2) _ (x, y) :=
    ((h1.const_mul (a₀ - b₀)).add (h2.const_mul (a₁ - b₁))).sub (hasFDerivAt_snd.mul hphi)
  refine (hfst.prodMk hsnd).congr_fderiv ?_
  ext <;> simp [algMapFDeriv, a₀, a₁, b₀, b₁] <;> ring

/-- Fréchet differentiability of `-algMap` at `(x, y)` with derivative `-algMapFDeriv`. -/
theorem hasFDerivAt_neg_algMap (T : ℝ) (f₀ f₁ q p ψ ψ' : ℝ → ℝ) {x y : ℝ}
    (hψx : HasDerivAt ψ (ψ' x) x) (hψy : HasDerivAt ψ (ψ' y) y) :
    HasFDerivAt (fun xy : ℝ × ℝ ↦ -algMap T f₀ f₁ q p ψ xy)
      (-algMapFDeriv T f₀ f₁ q p ψ ψ' x y) (x, y) :=
  (hasFDerivAt_algMap T f₀ f₁ q p ψ ψ' hψx hψy).neg

private lemma det_prod_clm (D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    LinearMap.det D.toLinearMap =
      (D (1, 0)).1 * (D (0, 1)).2 - (D (0, 1)).1 * (D (1, 0)).2 := by
  let b := Module.Basis.finTwoProd ℝ
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp [b, LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
    Module.Basis.coe_finTwoProd_repr]

/-- Determinant of `algMapFDeriv` equals `algDet`. -/
theorem det_algMapFDeriv (T : ℝ) (f₀ f₁ q p ψ ψ' : ℝ → ℝ) (x y : ℝ) :
    LinearMap.det (algMapFDeriv T f₀ f₁ q p ψ ψ' x y).toLinearMap =
      algDet T f₀ f₁ q p ψ ψ' x y := by
  rw [det_prod_clm]; simp only [algMapFDeriv_apply, algDet_def]; ring

/-- Determinant of `-algMapFDeriv` equals `+algDet` since `det(-A) = det(A)` in `ℝ²`. -/
theorem det_negAlgMapFDeriv (T : ℝ) (f₀ f₁ q p ψ ψ' : ℝ → ℝ) (x y : ℝ) :
    LinearMap.det (-algMapFDeriv T f₀ f₁ q p ψ ψ' x y).toLinearMap =
      algDet T f₀ f₁ q p ψ ψ' x y := by
  rw [det_prod_clm]; simp only [neg_apply, Prod.fst_neg, Prod.snd_neg, neg_mul_neg]
  rw [← det_prod_clm]; exact det_algMapFDeriv T f₀ f₁ q p ψ ψ' x y

/-- Set of interior roots `(x, y) ∈ (0, 1) × (0, 1)` of `\eqref{sist}`. -/
def algRootSet (T : ℝ) (f₀ f₁ q p ψ : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {xy ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 | algMap T f₀ f₁ q p ψ xy = 0}

theorem algRootSet_def (T : ℝ) (f₀ f₁ q p ψ : ℝ → ℝ) :
    algRootSet T f₀ f₁ q p ψ =
      {xy ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 | algMap T f₀ f₁ q p ψ xy = 0} := by rfl
@[simp] theorem mem_algRootSet_iff {T : ℝ} {f₀ f₁ q p ψ : ℝ → ℝ} {xy : ℝ × ℝ} :
    xy ∈ algRootSet T f₀ f₁ q p ψ ↔
      xy ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∧ algMap T f₀ f₁ q p ψ xy = 0 := by rfl

/-- Condition `[S]`: `\eqref{sist}` admits at least one solution in `(0, 1) × (0, 1)`. -/
def ConditionS (T : ℝ) (f₀ f₁ q p ψ : ℝ → ℝ) : Prop :=
  ∃ xy ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, algMap T f₀ f₁ q p ψ xy = 0

theorem conditionS_def (T : ℝ) (f₀ f₁ q p ψ : ℝ → ℝ) :
    ConditionS T f₀ f₁ q p ψ =
      ∃ xy ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, algMap T f₀ f₁ q p ψ xy = 0 := by rfl
@[simp] theorem conditionS_iff (T : ℝ) (f₀ f₁ q p ψ : ℝ → ℝ) :
    ConditionS T f₀ f₁ q p ψ ↔ (algRootSet T f₀ f₁ q p ψ).Nonempty := by rfl

/-- Condition `[C]`: every root `(x, y) ∈ (0, 1)²` of `\eqref{sist}` satisfies `algDet ≠ 0`,
the root set is finite, and the sum of `sign (algDet ...)` over all such roots is nonzero. -/
def ConditionC (T : ℝ) (f₀ f₁ q p ψ ψ' : ℝ → ℝ) : Prop :=
  (∀ xy ∈ algRootSet T f₀ f₁ q p ψ, algDet T f₀ f₁ q p ψ ψ' xy.1 xy.2 ≠ 0) ∧
    ∃ hfin : (algRootSet T f₀ f₁ q p ψ).Finite,
      ∑ xy ∈ hfin.toFinset, (SignType.sign (algDet T f₀ f₁ q p ψ ψ' xy.1 xy.2) : ℤ) ≠ 0

theorem conditionC_def (T : ℝ) (f₀ f₁ q p ψ ψ' : ℝ → ℝ) :
    ConditionC T f₀ f₁ q p ψ ψ' =
      ((∀ xy ∈ algRootSet T f₀ f₁ q p ψ, algDet T f₀ f₁ q p ψ ψ' xy.1 xy.2 ≠ 0) ∧
        ∃ hfin : (algRootSet T f₀ f₁ q p ψ).Finite,
          ∑ xy ∈ hfin.toFinset,
            (SignType.sign (algDet T f₀ f₁ q p ψ ψ' xy.1 xy.2) : ℤ) ≠ 0) := by rfl
@[simp] theorem conditionC_iff (T : ℝ) (f₀ f₁ q p ψ ψ' : ℝ → ℝ) :
    ConditionC T f₀ f₁ q p ψ ψ' ↔
      (∀ xy ∈ algRootSet T f₀ f₁ q p ψ, algDet T f₀ f₁ q p ψ ψ' xy.1 xy.2 ≠ 0) ∧
        ∃ hfin : (algRootSet T f₀ f₁ q p ψ).Finite,
          ∑ xy ∈ hfin.toFinset,
            (SignType.sign (algDet T f₀ f₁ q p ψ ψ' xy.1 xy.2) : ℤ) ≠ 0 := by rfl

/-- Under `ConditionC`, any finiteness witness for `algRootSet` yields the nonzero signed sum. -/
theorem ConditionC.sum_sign_ne_zero {T : ℝ} {f₀ f₁ q p ψ ψ' : ℝ → ℝ}
    (hC : ConditionC T f₀ f₁ q p ψ ψ') (hfin : (algRootSet T f₀ f₁ q p ψ).Finite) :
    ∑ xy ∈ hfin.toFinset, (SignType.sign (algDet T f₀ f₁ q p ψ ψ' xy.1 xy.2) : ℤ) ≠ 0 := by
  obtain ⟨hfin', hsum⟩ := (conditionC_iff T f₀ f₁ q p ψ ψ').mp hC |>.2
  have heq : hfin.toFinset = hfin'.toFinset := by ext; simp
  rwa [heq]

/-- If `algRootSet` is a singleton `{xy₀}` and `algDet` is nonzero at `xy₀`, then `ConditionC`
holds. -/
theorem conditionC_of_unique_root {T : ℝ} {f₀ f₁ q p ψ ψ' : ℝ → ℝ} {xy₀ : ℝ × ℝ}
    (hroot : algRootSet T f₀ f₁ q p ψ = {xy₀})
    (hdet : algDet T f₀ f₁ q p ψ ψ' xy₀.1 xy₀.2 ≠ 0) :
    ConditionC T f₀ f₁ q p ψ ψ' := by
  rw [conditionC_iff]
  refine ⟨fun xy hxy ↦ ?_, ?_⟩
  · rw [hroot, mem_singleton_iff] at hxy; rwa [hxy]
  · have hfin : (algRootSet T f₀ f₁ q p ψ).Finite := by rw [hroot]; exact finite_singleton xy₀
    refine ⟨hfin, ?_⟩
    rw [show hfin.toFinset = {xy₀} from
      Finset.ext fun xy ↦ by simp [hroot], Finset.sum_singleton]
    rcases lt_trichotomy (algDet T f₀ f₁ q p ψ ψ' xy₀.1 xy₀.2) 0 with hneg | hzero | hpos
    · simp [sign_neg hneg]
    · exact (hdet hzero).elim
    · simp [sign_pos hpos]

/-- Explicit witness showing that the printed formula `literalAlgDet` in `arXiv:2508.12424v1`
(line 260, with `y * ψ'(x)`) differs from the exact Jacobian determinant `algDet` (with
`y * ψ'(y)`) at an interior root `(3/8, 5/8)` satisfying every standing hypothesis of Sections 2.2
and 3.1/3.2, `0 < η = 1/4 < ν = 3/4 < 1`, `ConditionS`, and `ConditionC`. -/
theorem exists_literalAlgDet_ne_algDet :
    let T : ℝ := 2 * Real.pi
    let f₀ : ℝ → ℝ := fun _ ↦ 1
    let f₁ : ℝ → ℝ := fun _ ↦ 1
    let q : ℝ → ℝ := fun t ↦ 1 / 2 + 1 / 4 * Real.sin t
    let p : ℝ → ℝ := fun _ ↦ 1 / 4
    let ψ : ℝ → ℝ := fun u ↦ u * (1 - u)
    let ψ' : ℝ → ℝ := fun u ↦ 1 - 2 * u
    let x : ℝ := 3 / 8
    let y : ℝ := 5 / 8
    0 < T ∧
      (∀ t, 0 < f₀ t) ∧ Continuous f₀ ∧ Function.Periodic f₀ T ∧
      (∀ t, 0 < f₁ t) ∧ Continuous f₁ ∧ Function.Periodic f₁ T ∧
      Continuous q ∧ Function.Periodic q T ∧ Continuous p ∧ Function.Periodic p T ∧
      (∀ t, twoSpeciesMatrix q p t ∈ Matrix.rowStochastic ℝ (Fin 2)) ∧
      ContinuousOn ψ (Icc 0 1) ∧ (∀ u ∈ Icc 0 1, ψ u ∈ Icc 0 1) ∧
      (∀ u ∈ Icc 0 1, ψ u = 0 ↔ u = 0 ∨ u = 1) ∧ (∀ u ∈ Ioo 0 1, 0 < ψ u) ∧
      (∀ u ∈ Ioo 0 1, HasDerivAt ψ (ψ' u) u) ∧
      etaBound T q p = 1 / 4 ∧ nuBound T q p = 3 / 4 ∧
      0 < etaBound T q p ∧ etaBound T q p < nuBound T q p ∧ nuBound T q p < 1 ∧
      (x, y) ∈ algRootSet T f₀ f₁ q p ψ ∧
      ConditionS T f₀ f₁ q p ψ ∧
      ConditionC T f₀ f₁ q p ψ ψ' ∧
      literalAlgDet T f₀ f₁ q p ψ ψ' x y ≠ algDet T f₀ f₁ q p ψ ψ' x y := by
  intro T f₀ f₁ q p ψ ψ' x y
  have hT : 0 < T := by dsimp only [T]; positivity
  have hne : (Icc (0 : ℝ) T).Nonempty := ⟨0, left_mem_Icc.mpr hT.le⟩
  have hqc : Continuous q := by dsimp only [q]; fun_prop
  have hq_Icc : ∀ t, q t ∈ Icc (1 / 4 : ℝ) (3 / 4) := fun t ↦ by
    dsimp only [q]
    exact ⟨by linarith [Real.neg_one_le_sin t], by linarith [Real.sin_le_one t]⟩
  have hsin_3pi2 : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have hq_inf : sInf (q '' Icc 0 T) = 1 / 4 := by
    refine le_antisymm ?_ (le_csInf ⟨q 0, ⟨0, left_mem_Icc.mpr hT.le, rfl⟩⟩ ?_)
    · exact csInf_le (isCompact_Icc.image hqc).bddBelow
        ⟨3 * Real.pi / 2, ⟨by positivity, by dsimp only [T]; linarith [Real.pi_pos]⟩, by
          dsimp only [q]; rw [hsin_3pi2]; norm_num⟩
    · rintro _ ⟨t, _, rfl⟩; exact (hq_Icc t).1
  have hq_sup : sSup (q '' Icc 0 T) = 3 / 4 := by
    refine le_antisymm (csSup_le ⟨q 0, ⟨0, left_mem_Icc.mpr hT.le, rfl⟩⟩ ?_) ?_
    · rintro _ ⟨t, _, rfl⟩; exact (hq_Icc t).2
    · exact le_csSup (isCompact_Icc.image hqc).bddAbove
        ⟨Real.pi / 2, ⟨by positivity, by dsimp only [T]; linarith [Real.pi_pos]⟩, by
          dsimp only [q]; rw [Real.sin_pi_div_two]; norm_num⟩
  have hp_inf : sInf (p '' Icc 0 T) = 1 / 4 := by
    rw [show p = fun _ ↦ (1 / 4 : ℝ) from rfl, hne.image_const, csInf_singleton]
  have hp_sup : sSup (p '' Icc 0 T) = 1 / 4 := by
    rw [show p = fun _ ↦ (1 / 4 : ℝ) from rfl, hne.image_const, csSup_singleton]
  have hη : etaBound T q p = 1 / 4 := by rw [etaBound_def, hq_inf, hp_inf, min_self]
  have hν : nuBound T q p = 3 / 4 := by rw [nuBound_def, hq_sup, hp_sup]; norm_num
  have ha₀ : ODE.periodicAverage T f₀ = 1 := ODE.periodicAverage_const hT.ne' 1
  have hb₁ : ODE.periodicAverage T (fun t ↦ p t * f₁ t) = 1 / 4 := by
    rw [show (fun t ↦ p t * f₁ t) = fun _ ↦ 1 / 4 from funext fun _ ↦ by dsimp only [p, f₁]; ring]
    exact ODE.periodicAverage_const hT.ne' (1 / 4)
  have hsin_int : ∫ t in (0 : ℝ)..T, Real.sin t = 0 := by
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ -Real.cos t)
      (f' := Real.sin) (a := 0) (b := T)
      (fun t _ ↦ (Real.hasDerivAt_cos t).neg.congr_deriv (neg_neg _))
      (Real.continuous_sin.intervalIntegrable 0 T)
    rw [hsub]
    dsimp only [T]
    rw [Real.cos_two_pi, Real.cos_zero]
    ring
  have hb₀ : ODE.periodicAverage T (fun t ↦ q t * f₀ t) = 1 / 2 := by
    rw [show (fun t ↦ q t * f₀ t) = fun t ↦ (1 / 2 : ℝ) + (1 / 4 : ℝ) * Real.sin t from
        funext fun t ↦ by dsimp only [q, f₀]; ring,
      ODE.periodicAverage_add (f := fun _ ↦ (1 / 2 : ℝ)) (g := fun t ↦ (1 / 4 : ℝ) * Real.sin t)
        (continuous_const.intervalIntegrable 0 T)
        ((continuous_const.mul Real.continuous_sin).intervalIntegrable 0 T),
      ODE.periodicAverage_const hT.ne' (1 / 2), ODE.periodicAverage_const_mul,
      ODE.periodicAverage_def, hsin_int, mul_zero, mul_zero, add_zero]
  have hroot : algRootSet T f₀ f₁ q p ψ = {(x, y)} := by
    ext ⟨u, v⟩
    rw [mem_algRootSet_iff, mem_singleton_iff]
    refine ⟨fun ⟨⟨hu, hv⟩, hmap⟩ ↦ ?_, fun huv ↦ ?_⟩
    · have h0 : algEq0 T f₀ f₁ q p ψ u v = 0 := by
        have := congrArg Prod.fst hmap; rwa [algMap_def] at this
      have h1 : algEq1 T f₀ f₁ q p ψ u v = 0 := by
        have := congrArg Prod.snd hmap; rwa [algMap_def] at this
      rw [algEq0_def, ha₀, hb₀, hb₁] at h0
      rw [algEq1_def, ha₀, hb₀, hb₁] at h1
      have hψu : 0 < ψ u := mul_pos hu.1 (sub_pos.mpr hu.2)
      have hψv : 0 < ψ v := mul_pos hv.1 (sub_pos.mpr hv.2)
      have hadd : (1 - (u + v)) * (ψ u + ψ v) = 0 := by linarith
      have huv_sum : u + v = 1 := by
        rcases mul_eq_zero.mp hadd with h1uv | hphi
        · linarith
        · exfalso; linarith [add_pos hψu hψv]
      have hψ_eq : ψ v = ψ u := by
        dsimp only [ψ]; rw [show v = 1 - u by linarith]; ring
      rw [hψ_eq] at h0
      have hfac : (3 / 4 - 2 * u) * ψ u = 0 := by linarith
      have hu_eq : u = x := by
        have hlin := (mul_eq_zero.mp hfac).resolve_right hψu.ne'
        dsimp only [x]; linarith
      have hv_eq : v = y := by dsimp only [x] at hu_eq; dsimp only [y]; linarith
      exact Prod.ext hu_eq hv_eq
    · rcases Prod.mk.inj huv with ⟨rfl, rfl⟩
      refine ⟨⟨by dsimp only [x]; norm_num, by dsimp only [y]; norm_num⟩, ?_⟩
      rw [algMap_def]; ext
      · change algEq0 T f₀ f₁ q p ψ x y = 0
        rw [algEq0_def, ha₀, hb₀, hb₁]; dsimp only [ψ, x, y]; norm_num
      · change algEq1 T f₀ f₁ q p ψ x y = 0
        rw [algEq1_def, ha₀, hb₀, hb₁]; dsimp only [ψ, x, y]; norm_num
  have hdet_ne : algDet T f₀ f₁ q p ψ ψ' x y ≠ 0 := by
    rw [algDet_def, ha₀, hb₀, hb₁]; dsimp only [ψ, ψ', x, y]; norm_num
  have hS : ConditionS T f₀ f₁ q p ψ := by
    rw [conditionS_iff, hroot]; exact singleton_nonempty _
  have hC : ConditionC T f₀ f₁ q p ψ ψ' := conditionC_of_unique_root hroot hdet_ne
  refine ⟨hT, fun _ ↦ zero_lt_one, continuous_const, fun _ ↦ rfl,
    fun _ ↦ zero_lt_one, continuous_const, fun _ ↦ rfl,
    hqc, fun t ↦ by simp [q, T], continuous_const, fun _ ↦ rfl,
    twoSpeciesMatrix_mem_rowStochastic
      (fun t ↦ ⟨by linarith [(hq_Icc t).1], by linarith [(hq_Icc t).2]⟩)
      (fun _ ↦ by change (1 / 4 : ℝ) ∈ Icc 0 1; norm_num),
    by dsimp only [ψ]; fun_prop,
    fun u hu ↦ ⟨mul_nonneg hu.1 (sub_nonneg.mpr hu.2), by nlinarith [hu.1, hu.2]⟩,
    fun u _ ↦ ⟨fun h ↦ (mul_eq_zero.mp (by simpa [ψ] using h)).imp_right (fun h1 ↦ by linarith),
      fun h ↦ by dsimp only [ψ]; rcases h with rfl | rfl <;> ring⟩,
    fun _ hu ↦ mul_pos hu.1 (sub_pos.mpr hu.2),
    fun u _ ↦ (((hasDerivAt_id u).fun_mul
      ((hasDerivAt_const u 1).fun_sub (hasDerivAt_id u)))).congr_deriv
      (by dsimp only [ψ', id_eq]; ring),
    hη, hν, by linarith, by linarith, by linarith,
    by rw [hroot]; exact mem_singleton (x, y), hS, hC, ?_⟩
  rw [literalAlgDet_def, algDet_def, ha₀, hb₀, hb₁]
  dsimp only [ψ, ψ', x, y]
  norm_num

end Papers.arxiv_2508_12424
