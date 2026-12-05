module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Alberto Cabada and Paula Cambeses-Franco, "Reflection equation with piecewise constant
   arguments", arXiv:2501.11652 (v2), https://arxiv.org/abs/2501.11652. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2501_11652.Defs
public import Papers.arxiv_2501_11652.PeriodicPiecewise

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.UniformSpace.Dini

/-!
# Monotone Method for Nonlinear Periodic Reflection Problems

Formalization of Section 6 (Theorems 6.3 and 6.4) of `arXiv:2501.11652v2`
(`Artigo-reflection-piecewise-periodico-v2.tex`, compiled lines 2232–2354) under standard Lean
axioms: Carathéodory nonlinearities (`IsCaratheodoryFun`), solutions and lower/upper solutions
(`IsNonlinearReflPieceSolution`, `IsLowerSolution`, `IsUpperSolution`) for Problem
`\label{promono}`, Carathéodory superposition measurability/integrability
(`ae_norm_le_of_isCaratheodoryFun`, `aestronglyMeasurable_caratheodory_comp`,
`integrableOn_caratheodory_comp`, `integrableOn_monotoneIterRHS`), the monotone integral operator
`monotoneIterOp` and iterates `monotoneIterSeq`, Green's comparison lemmas
(`eq_integral_reflPieceGreen_of_ac`, `nonneg_on_Icc_of_ac_ae_deriv_nonneg`,
`nonpos_on_Icc_of_ac_ae_deriv_nonneg`), and Dini uniform convergence to extremal solutions:
- `Papers.arxiv_2501_11652.monotoneMethod_of_nonneg`: Theorem 6.3 (`\label{teomono}`,
  `β ≤ α`, `\overline{H}_{m, M} ≥ 0`).
- `Papers.arxiv_2501_11652.monotoneMethod_of_nonpos`: Theorem 6.4 (`α ≤ β`,
  `\overline{H}_{m, M} ≤ 0`).

Source discrepancies: none in the theorem statements of Theorems 6.3 and 6.4 (display
`\label{aproxt}`
at line 2315 omits the reflection minus sign on `\gamma_i(s)`, and line 2328 writes `v_1 - v_2` in
the `M` term; both are routine typographical slips in the proof text).
-/

namespace Papers.arxiv_2501_11652

open MeasureTheory Set Filter Topology
open scoped Function

public section

/-! ### Section 6.1: Carathéodory nonlinearities and lower/upper solutions -/

/-- A function `f : ℝ → ℝ → ℝ → ℝ` is a Carathéodory function on `[-T, T]` if `(x, y) ↦ f t x y`
is continuous for a.e. `t ∈ [-T, T]`, `t ↦ f t x y` is measurable on `[-T, T]` for all `(x, y)`,
and `f` admits an integrable bound on every bounded rectangle `|x|, |y| < R`. -/
@[expose] def IsCaratheodoryFun (T : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ᵐ t ∂volume.restrict (Icc (-T) T), Continuous (fun p : ℝ × ℝ ↦ f t p.1 p.2)) ∧
  (∀ x y : ℝ, AEStronglyMeasurable (fun t ↦ f t x y) (volume.restrict (Icc (-T) T))) ∧
  (∀ R : ℝ, 0 < R → ∃ h : ℝ → ℝ, IntegrableOn h (Icc (-T) T) ∧
    ∀ x y : ℝ, |x| < R → |y| < R →
      ∀ᵐ t ∂volume.restrict (Icc (-T) T), |f t x y| ≤ h t)

/-- Definitional unfolding of `IsCaratheodoryFun`. -/
theorem isCaratheodoryFun_def (T : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    IsCaratheodoryFun T f ↔
      (∀ᵐ t ∂volume.restrict (Icc (-T) T), Continuous (fun p : ℝ × ℝ ↦ f t p.1 p.2)) ∧
      (∀ x y : ℝ, AEStronglyMeasurable (fun t ↦ f t x y) (volume.restrict (Icc (-T) T))) ∧
      (∀ R : ℝ, 0 < R → ∃ h : ℝ → ℝ, IntegrableOn h (Icc (-T) T) ∧
        ∀ x y : ℝ, |x| < R → |y| < R →
          ∀ᵐ t ∂volume.restrict (Icc (-T) T), |f t x y| ≤ h t) := Iff.rfl

/-- A function `v` is a solution of the nonlinear periodic reflection-piecewise problem
`v'(t) = f(t, v(-t), v([t]))` a.e. on `[-T, T]`, `v(T) = v(-T)`. -/
@[expose] def IsNonlinearReflPieceSolution (T : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (v : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval v (-T) T ∧
    (∀ᵐ t ∂volume.restrict (Icc (-T) T),
      HasDerivAt v (f t (v (-t)) (v (truncZero t))) t) ∧
    v T = v (-T)

/-- Definitional unfolding of `IsNonlinearReflPieceSolution`. -/
theorem isNonlinearReflPieceSolution_def (T : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (v : ℝ → ℝ) :
    IsNonlinearReflPieceSolution T f v ↔
      AbsolutelyContinuousOnInterval v (-T) T ∧
        (∀ᵐ t ∂volume.restrict (Icc (-T) T),
          HasDerivAt v (f t (v (-t)) (v (truncZero t))) t) ∧
        v T = v (-T) := Iff.rfl

/-- A function `α` is a lower solution of the nonlinear periodic reflection-piecewise problem if
`α ∈ AC([-T, T])`, `α'(t) ≥ f(t, α(-t), α([t]))` a.e. on `[-T, T]`, and `α(-T) = α(T)`. -/
@[expose] def IsLowerSolution (T : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (α : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval α (-T) T ∧
    (∀ᵐ t ∂volume.restrict (Icc (-T) T),
      ∃ d : ℝ, HasDerivAt α d t ∧ f t (α (-t)) (α (truncZero t)) ≤ d) ∧
    α (-T) = α T

/-- Definitional unfolding of `IsLowerSolution`. -/
theorem isLowerSolution_def (T : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (α : ℝ → ℝ) :
    IsLowerSolution T f α ↔
      AbsolutelyContinuousOnInterval α (-T) T ∧
        (∀ᵐ t ∂volume.restrict (Icc (-T) T),
          ∃ d : ℝ, HasDerivAt α d t ∧ f t (α (-t)) (α (truncZero t)) ≤ d) ∧
        α (-T) = α T := Iff.rfl

/-- A function `β` is an upper solution of the nonlinear periodic reflection-piecewise problem if
`β ∈ AC([-T, T])`, `β'(t) ≤ f(t, β(-t), β([t]))` a.e. on `[-T, T]`, and `β(-T) = β(T)`. -/
@[expose] def IsUpperSolution (T : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (β : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval β (-T) T ∧
    (∀ᵐ t ∂volume.restrict (Icc (-T) T),
      ∃ d : ℝ, HasDerivAt β d t ∧ d ≤ f t (β (-t)) (β (truncZero t))) ∧
    β (-T) = β T

/-- Definitional unfolding of `IsUpperSolution`. -/
theorem isUpperSolution_def (T : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (β : ℝ → ℝ) :
    IsUpperSolution T f β ↔
      AbsolutelyContinuousOnInterval β (-T) T ∧
        (∀ᵐ t ∂volume.restrict (Icc (-T) T),
          ∃ d : ℝ, HasDerivAt β d t ∧ d ≤ f t (β (-t)) (β (truncZero t))) ∧
        β (-T) = β T := Iff.rfl

private lemma ae_hasDerivAt_deriv_of_ac {T : ℝ} {v : ℝ → ℝ}
    (hv : AbsolutelyContinuousOnInterval v (-T) T) :
    ∀ᵐ t ∂volume.restrict (Icc (-T) T), HasDerivAt v (deriv v t) t := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hv.ae_differentiableAt] with t ht_diff ht
  exact (ht_diff (Icc_subset_uIcc ht)).hasDerivAt

/-- Equivalent derivative characterization of `IsLowerSolution`. -/
theorem isLowerSolution_iff_deriv (T : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (α : ℝ → ℝ) :
    IsLowerSolution T f α ↔
      AbsolutelyContinuousOnInterval α (-T) T ∧
        (∀ᵐ t ∂volume.restrict (Icc (-T) T),
          f t (α (-t)) (α (truncZero t)) ≤ deriv α t) ∧
        α (-T) = α T := by
  refine ⟨fun ⟨hac, hd, hper⟩ ↦ ⟨hac, ?_, hper⟩, fun ⟨hac, hd, hper⟩ ↦ ⟨hac, ?_, hper⟩⟩
  · filter_upwards [hd] with t ⟨d, hdt, hle⟩; exact hdt.deriv.symm ▸ hle
  · filter_upwards [ae_hasDerivAt_deriv_of_ac hac, hd] with t hdt hle
    exact ⟨deriv α t, hdt, hle⟩

/-- Equivalent derivative characterization of `IsUpperSolution`. -/
theorem isUpperSolution_iff_deriv (T : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (β : ℝ → ℝ) :
    IsUpperSolution T f β ↔
      AbsolutelyContinuousOnInterval β (-T) T ∧
        (∀ᵐ t ∂volume.restrict (Icc (-T) T),
          deriv β t ≤ f t (β (-t)) (β (truncZero t))) ∧
        β (-T) = β T := by
  refine ⟨fun ⟨hac, hd, hper⟩ ↦ ⟨hac, ?_, hper⟩, fun ⟨hac, hd, hper⟩ ↦ ⟨hac, ?_, hper⟩⟩
  · filter_upwards [hd] with t ⟨d, hdt, hle⟩; exact hdt.deriv.symm ▸ hle
  · filter_upwards [ae_hasDerivAt_deriv_of_ac hac, hd] with t hdt hle
    exact ⟨deriv β t, hdt, hle⟩

/-- Any solution of the nonlinear periodic reflection-piecewise problem is a lower solution. -/
theorem IsNonlinearReflPieceSolution.isLowerSolution {T : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    (hv : IsNonlinearReflPieceSolution T f v) : IsLowerSolution T f v := by
  refine ⟨hv.1, ?_, hv.2.2.symm⟩
  filter_upwards [hv.2.1] with t hdt
  exact ⟨f t (v (-t)) (v (truncZero t)), hdt, le_rfl⟩

/-- Any solution of the nonlinear periodic reflection-piecewise problem is an upper solution. -/
theorem IsNonlinearReflPieceSolution.isUpperSolution {T : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    (hv : IsNonlinearReflPieceSolution T f v) : IsUpperSolution T f v := by
  refine ⟨hv.1, ?_, hv.2.2.symm⟩
  filter_upwards [hv.2.1] with t hdt
  exact ⟨f t (v (-t)) (v (truncZero t)), hdt, le_rfl⟩

/-! ### Section 6.2: Carathéodory superposition and monotone operator `\mathcal{T}` -/

/-- Upgrading the `L¹` bound in `IsCaratheodoryFun` from quantifier order `∀ x y, ∀ᵐ t` to
`∀ᵐ t, ∀ x y` by continuity in `(x, y)` on `ℚ × ℚ`. -/
theorem ae_norm_le_of_isCaratheodoryFun {T : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : IsCaratheodoryFun T f) {R : ℝ} (hR : 0 < R) :
    ∃ h : ℝ → ℝ, IntegrableOn h (Icc (-T) T) ∧
      ∀ᵐ t ∂volume.restrict (Icc (-T) T),
        ∀ x y : ℝ, |x| < R → |y| < R → |f t x y| ≤ h t := by
  obtain ⟨h, hh_int, hh_bnd⟩ := hf.2.2 R hR
  refine ⟨h, hh_int, ?_⟩
  have hq : ∀ᵐ t ∂volume.restrict (Icc (-T) T),
      ∀ q r : ℚ, |(q : ℝ)| < R → |(r : ℝ)| < R → |f t q r| ≤ h t := by
    rw [ae_all_iff]; intro q; rw [ae_all_iff]; intro r
    by_cases hqR : |(q : ℝ)| < R
    · by_cases hrR : |(r : ℝ)| < R
      · filter_upwards [hh_bnd q r hqR hrR] with t ht _ _; exact ht
      · exact Eventually.of_forall fun _ _ hr' ↦ absurd hr' hrR
    · exact Eventually.of_forall fun _ hq' _ ↦ absurd hq' hqR
  filter_upwards [hf.1, hq] with t ht_cont ht_q x y hx hy
  by_contra! hgt
  have hU_open : IsOpen {p : ℝ × ℝ | |p.1| < R ∧ |p.2| < R ∧ h t < |f t p.1 p.2|} :=
    (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).inter
        (isOpen_lt continuous_const (continuous_abs.comp ht_cont)))
  have hU_nhds : {p : ℝ × ℝ | |p.1| < R ∧ |p.2| < R ∧ h t < |f t p.1 p.2|} ∈ 𝓝 (x, y) :=
    hU_open.mem_nhds ⟨hx, hy, hgt⟩
  rw [nhds_prod_eq] at hU_nhds
  obtain ⟨s₁, hs₁, s₂, hs₂, hsub⟩ := Filter.mem_prod_iff.mp hU_nhds
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.mem_nhds_iff.mp hs₁
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.mem_nhds_iff.mp hs₂
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - ε₁ < x + ε₁ by linarith)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show y - ε₂ < y + ε₂ by linarith)
  obtain ⟨hqR, hrR, hlt⟩ := hsub (mk_mem_prod
    (hball₁ (Metric.mem_ball.mpr (show dist (q : ℝ) x < ε₁ by
      rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith, by linarith⟩)))
    (hball₂ (Metric.mem_ball.mpr (show dist (r : ℝ) y < ε₂ by
      rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith, by linarith⟩))))
  exact not_lt_of_ge (ht_q q r hqR hrR) hlt

/-- Carathéodory superposition measurability: if `f` is Carathéodory on `[-T, T]` and `u, v` are
a.e. strongly measurable on `[-T, T]`, then `t ↦ f t (u t) (v t)` is a.e. strongly measurable
on `[-T, T]`. -/
theorem aestronglyMeasurable_caratheodory_comp {T : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    {u v : ℝ → ℝ} (hf : IsCaratheodoryFun T f)
    (hu : AEStronglyMeasurable u (volume.restrict (Icc (-T) T)))
    (hv : AEStronglyMeasurable v (volume.restrict (Icc (-T) T))) :
    AEStronglyMeasurable (fun t ↦ f t (u t) (v t)) (volume.restrict (Icc (-T) T)) := by
  let μ := volume.restrict (Icc (-T) T)
  have hu'_sm := hu.stronglyMeasurable_mk; have hv'_sm := hv.stronglyMeasurable_mk
  have hmeas_step : ∀ n : ℕ,
      AEStronglyMeasurable (fun t ↦ f t (hu'_sm.approx n t) (hv'_sm.approx n t)) μ := by
    intro n; let un := hu'_sm.approx n; let vn := hv'_sm.approx n
    rw [show (fun t ↦ f t (un t) (vn t)) = fun t ↦ ∑ x ∈ un.range, ∑ y ∈ vn.range,
        ({s | un s = x} ∩ {s | vn s = y}).indicator (fun s ↦ f s x y) t from by
      ext t
      refine Eq.symm ((Finset.sum_eq_single (un t)
        (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by simp [Set.indicator_of_notMem, Ne.symm hx])
        (fun hnot ↦ absurd (SimpleFunc.mem_range_self un t) hnot)).trans ?_)
      exact (Finset.sum_eq_single (vn t)
        (fun y _ hy ↦ by simp [Set.indicator_of_notMem, Ne.symm hy])
        (fun hnot ↦ absurd (SimpleFunc.mem_range_self vn t) hnot)).trans (by simp)]
    refine Finset.aestronglyMeasurable_fun_sum _ fun x _ ↦
      Finset.aestronglyMeasurable_fun_sum _ fun y _ ↦ (hf.2.1 x y).indicator
        ((un.stronglyMeasurable.measurable (measurableSet_singleton x)).inter
          (vn.stronglyMeasurable.measurable (measurableSet_singleton y)))
  have htend_ae : ∀ᵐ t ∂μ, Tendsto (fun n ↦ f t (hu'_sm.approx n t) (hv'_sm.approx n t))
      atTop (𝓝 (f t (u t) (v t))) := by
    filter_upwards [hf.1, hu.ae_eq_mk, hv.ae_eq_mk] with t ht_cont hut hvt
    have hp : Tendsto (fun n ↦ (hu'_sm.approx n t, hv'_sm.approx n t)) atTop (𝓝 (u t, v t)) := by
      rw [hut, hvt]; exact (hu'_sm.tendsto_approx t).prodMk_nhds (hv'_sm.tendsto_approx t)
    exact (ht_cont.tendsto (u t, v t)).comp hp
  exact aestronglyMeasurable_of_tendsto_ae atTop hmeas_step htend_ae

private lemma neg_mem_Icc {T t : ℝ} (ht : t ∈ Icc (-T) T) : -t ∈ Icc (-T) T :=
  ⟨by linarith [ht.2], by linarith [ht.1]⟩

private lemma truncZero_coe_mem_Icc {T t : ℝ} (ht : t ∈ Icc (-T) T) :
    (truncZero t : ℝ) ∈ Icc (-T) T :=
  pieceIndex_coe_mem_Icc ⟨truncZero t, truncZero_mem_Icc ht⟩

private lemma aesm_neg_Icc (T : ℝ) {γ : ℝ → ℝ}
    (hγ : AEStronglyMeasurable γ (volume.restrict (Icc (-T) T))) :
    AEStronglyMeasurable (fun t ↦ γ (-t)) (volume.restrict (Icc (-T) T)) := by
  have hpre : (fun t : ℝ ↦ -t) ⁻¹' Icc (-T) T = Icc (-T) T := by
    ext t; simp only [mem_preimage, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
    (s := Icc (-T) T) measurableSet_Icc
  rw [hpre] at hmp; exact hγ.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving

private lemma integrableOn_truncZero_comp' (T M : ℝ) (γ : ℝ → ℝ) :
    IntegrableOn (fun s ↦ M * γ (truncZero s)) (Icc (-T) T) := by
  rw [← iUnion_pieceInterval_eq_Icc T, integrableOn_finite_iUnion]; intro k
  exact (integrableOn_const (C := M * γ k.1) ((measure_mono
    (pieceInterval_subset_Icc T k.1)).trans_lt (measure_Icc_lt_top (μ := volume))).ne).congr_fun
      (fun s hs ↦ by simp [hs.2]) (measurableSet_pieceInterval T k.1)

/-- Carathéodory superposition integrability: if `f` is Carathéodory on `[-T, T]` and `γ` is
a.e. strongly measurable and bounded on `[-T, T]`, then `t ↦ f t (γ (-t)) (γ ([t]))` is
integrable on `[-T, T]`. -/
theorem integrableOn_caratheodory_comp {T : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {γ : ℝ → ℝ}
    (hf : IsCaratheodoryFun T f)
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (Icc (-T) T)))
    {R : ℝ} (hγ_bdd : ∀ t ∈ Icc (-T) T, |γ t| ≤ R) :
    IntegrableOn (fun t ↦ f t (γ (-t)) (γ (truncZero t))) (Icc (-T) T) := by
  have htr_meas : AEStronglyMeasurable (fun t ↦ γ (truncZero t)) (volume.restrict (Icc (-T) T)) :=
    ((measurable_of_countable (fun k : ℤ ↦ γ k)).comp
      measurable_truncZero).aestronglyMeasurable
  obtain ⟨h, hh_int, hh_bnd⟩ := ae_norm_le_of_isCaratheodoryFun hf
    (show 0 < max R 0 + 1 by positivity)
  refine hh_int.mono' (aestronglyMeasurable_caratheodory_comp hf
    (aesm_neg_Icc T hγ_meas) htr_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hh_bnd] with t ht ht_bnd
  rw [Real.norm_eq_abs]
  exact ht_bnd _ _ ((hγ_bdd (-t) (neg_mem_Icc ht)).trans_lt (by linarith [le_max_left R 0]))
    ((hγ_bdd (truncZero t) (truncZero_coe_mem_Icc ht)).trans_lt (by linarith [le_max_left R 0]))

/-- Integrability on `[-T, T]` of the linear-shift Carathéodory forcing
`t ↦ f t (γ (-t)) (γ ([t])) + m * γ (-t) + M * γ ([t])`. -/
theorem integrableOn_monotoneIterRHS {T m M : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {γ : ℝ → ℝ}
    (hf : IsCaratheodoryFun T f)
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (Icc (-T) T)))
    {R : ℝ} (hγ_bdd : ∀ t ∈ Icc (-T) T, |γ t| ≤ R) :
    IntegrableOn (fun t ↦ f t (γ (-t)) (γ (truncZero t)) + m * γ (-t) + M * γ (truncZero t))
      (Icc (-T) T) := by
  have hm_int : IntegrableOn (fun t ↦ m * γ (-t)) (Icc (-T) T) := by
    refine (integrableOn_const (C := |m| * max R 0) measure_Icc_lt_top.ne).mono'
      ((aesm_neg_Icc T hγ_meas).const_mul m) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left ((hγ_bdd (-t) (neg_mem_Icc ht)).trans (le_max_left R 0))
      (abs_nonneg m)
  exact ((integrableOn_caratheodory_comp hf hγ_meas hγ_bdd).add hm_int).add
    (integrableOn_truncZero_comp' T M γ)

/-- The monotone iteration operator `\mathcal{T}`:
`(\mathcal{T} γ)(t) = ∫_{-T}^T \overline{H}_{m, M}(t, s) [f(s, γ(-s), γ([s])) + m γ(-s)`
`+ M γ([s])] ds`. -/
@[expose] noncomputable def monotoneIterOp (T m M : ℝ) (f : ℝ → ℝ → ℝ → ℝ)
    (γ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (-T)..T, reflPieceGreen T m M t s *
    (f s (γ (-s)) (γ (truncZero s)) + m * γ (-s) + M * γ (truncZero s))

/-- Definitional unfolding of `monotoneIterOp`. -/
theorem monotoneIterOp_def (T m M : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (γ : ℝ → ℝ) (t : ℝ) :
    monotoneIterOp T m M f γ t =
      ∫ s in (-T)..T, reflPieceGreen T m M t s *
        (f s (γ (-s)) (γ (truncZero s)) + m * γ (-s) + M * γ (truncZero s)) := rfl

/-- Recursive sequence `γ_{n+1} = \mathcal{T} γ_n` starting from `γ_0`. -/
@[expose] noncomputable def monotoneIterSeq (T m M : ℝ) (f : ℝ → ℝ → ℝ → ℝ)
    (γ₀ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => γ₀
  | n + 1 => monotoneIterOp T m M f (monotoneIterSeq T m M f γ₀ n)

@[simp] theorem monotoneIterSeq_zero (T m M : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (γ₀ : ℝ → ℝ) :
    monotoneIterSeq T m M f γ₀ 0 = γ₀ := rfl

@[simp] theorem monotoneIterSeq_succ (T m M : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (γ₀ : ℝ → ℝ) (n : ℕ) :
    monotoneIterSeq T m M f γ₀ (n + 1) =
      monotoneIterOp T m M f (monotoneIterSeq T m M f γ₀ n) := rfl

/-- `monotoneIterOp T m M f γ` is the unique solution of the shifted linear periodic problem on
`[-T, T]`. -/
theorem isReflPiecewiseSolution_monotoneIterOp {T m M : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {γ : ℝ → ℝ}
    (hT : 0 < T) (hm : ∀ k : ℤ, m ≠ k * Real.pi / T)
    (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det) (hf : IsCaratheodoryFun T f)
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (Icc (-T) T)))
    {R : ℝ} (hγ_bdd : ∀ t ∈ Icc (-T) T, |γ t| ≤ R) :
    IsReflPiecewiseSolution T m M
      (fun s ↦ f s (γ (-s)) (γ (truncZero s)) + m * γ (-s) + M * γ (truncZero s))
      (monotoneIterOp T m M f γ) :=
  isReflPiecewiseSolution_integral hT hm hdet (integrableOn_monotoneIterRHS hf hγ_meas hγ_bdd)

/-- Every solution `u` of the nonlinear periodic reflection-piecewise problem is a fixed point of
`monotoneIterOp` on `[-T, T]`. -/
theorem monotoneIterOp_eq_self_of_isNonlinearReflPieceSolution {T m M : ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ} (hT : 0 < T) (hm : ∀ k : ℤ, m ≠ k * Real.pi / T)
    (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det) (hf : IsCaratheodoryFun T f)
    (hu : IsNonlinearReflPieceSolution T f u) :
    EqOn (monotoneIterOp T m M f u) u (Icc (-T) T) := by
  have hu_cont : ContinuousOn u (Icc (-T) T) := by
    have hc := hu.1.continuousOn; rwa [uIcc_of_le (by linarith)] at hc
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  have h_int := integrableOn_monotoneIterRHS (m := m) (M := M) hf
    (hu_cont.aestronglyMeasurable measurableSet_Icc) fun t ht ↦ by
      simpa only [Real.norm_eq_abs] using hR t ht
  have hu_lin : IsReflPiecewiseSolution T m M
      (fun s ↦ f s (u (-s)) (u (truncZero s)) + m * u (-s) + M * u (truncZero s)) u := by
    refine ⟨hu.1, ?_, hu.2.2⟩
    filter_upwards [hu.2.1] with t hdt
    exact hdt.congr_deriv (by ring)
  exact eqOn_of_isReflPiecewiseSolution hT hm hdet h_int
    (isReflPiecewiseSolution_integral hT hm hdet h_int) hu_lin

/-- Any bounded measurable fixed point of `monotoneIterOp` on `[-T, T]` solves the nonlinear
periodic reflection-piecewise problem. -/
theorem isNonlinearReflPieceSolution_of_monotoneIterOp_eq {T m M : ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ} (hT : 0 < T) (hm : ∀ k : ℤ, m ≠ k * Real.pi / T)
    (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det) (hf : IsCaratheodoryFun T f)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc (-T) T)))
    {R : ℝ} (hu_bdd : ∀ t ∈ Icc (-T) T, |u t| ≤ R)
    (hfix : EqOn u (monotoneIterOp T m M f u) (Icc (-T) T)) :
    IsNonlinearReflPieceSolution T f u := by
  have hv := isReflPiecewiseSolution_monotoneIterOp (m := m) (M := M) hT hm hdet hf hu_meas hu_bdd
  have hu_ac : AbsolutelyContinuousOnInterval u (-T) T :=
    hv.1.congr fun t ht ↦ by rw [uIcc_of_le (by linarith)] at ht; exact (hfix ht).symm
  have hT_mem : T ∈ Icc (-T) T := right_mem_Icc.mpr (by linarith)
  have hnT_mem : -T ∈ Icc (-T) T := left_mem_Icc.mpr (by linarith)
  have hu_per : u T = u (-T) := by rw [hfix hT_mem, hfix hnT_mem, hv.2.2]
  refine ⟨hu_ac, ?_, hu_per⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  have hne1 : ∀ᵐ t : ℝ, t ≠ -T := by simp [ae_iff, measure_singleton]
  have hne2 : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff, measure_singleton]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hv.2.1, hne1, hne2] with t hvt h1 h2 ht
  have hnb : u =ᶠ[𝓝 t] monotoneIterOp T m M f u := by
    filter_upwards [Ioo_mem_nhds (ht.1.lt_of_ne' h1) (ht.2.lt_of_ne h2)] with x hx
    exact hfix (Ioo_subset_Icc_self hx)
  refine ((hvt ht).congr_of_eventuallyEq hnb).congr_deriv ?_
  rw [← hfix (neg_mem_Icc ht), ← hfix (truncZero_coe_mem_Icc ht)]
  ring

/-! ### Section 6.3: Green's representation and comparison principles -/

private lemma finite_reflBreakSetAt' (T t : ℝ) : (reflBreakSetAt T t).Finite :=
  ((Set.finite_range (fun k : PieceIndex T ↦ (k.1 : ℝ))).subset
    (show reflBreakSet T ⊆ range (fun k : PieceIndex T ↦ (k.1 : ℝ)) from
      fun _ ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩)).union
    ((Set.finite_singleton t).union (Set.finite_singleton (-t)))

/-- Every `w ∈ AC([-T, T])` with `w T = w (-T)` satisfies the Green's representation
`w(t) = ∫_{-T}^T \overline{H}_{m, M}(t, s) [w'(s) + m w(-s) + M w([s])] ds`. -/
theorem eq_integral_reflPieceGreen_of_ac {T m M : ℝ} {w : ℝ → ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det)
    (hw_ac : AbsolutelyContinuousOnInterval w (-T) T) (hw_per : w T = w (-T)) :
    ∀ t ∈ Icc (-T) T, w t = ∫ s in (-T)..T, reflPieceGreen T m M t s *
      (deriv w s + m * w (-s) + M * w (truncZero s)) := by
  let hw_rhs : ℝ → ℝ := fun s ↦ deriv w s + m * w (-s) + M * w (truncZero s)
  have hw_cont : ContinuousOn w (Icc (-T) T) := by
    have hc := hw_ac.continuousOn; rwa [uIcc_of_le (by linarith)] at hc
  have hd_int : IntegrableOn (deriv w) (Icc (-T) T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le
      (by linarith)).mp hw_ac.intervalIntegrable_deriv
  have hm_int : IntegrableOn (fun s ↦ m * w (-s)) (Icc (-T) T) :=
    (continuousOn_const.mul
      (hw_cont.comp continuousOn_neg fun _ hs ↦ neg_mem_Icc hs)).integrableOn_Icc
  have hrhs_int : IntegrableOn hw_rhs (Icc (-T) T) :=
    (hd_int.add hm_int).add (integrableOn_truncZero_comp' T M w)
  have hw_sol : IsReflPiecewiseSolution T m M hw_rhs w := by
    refine ⟨hw_ac, ?_, hw_per⟩
    filter_upwards [ae_hasDerivAt_deriv_of_ac hw_ac] with t hdt
    exact hdt.congr_deriv (by simp only [hw_rhs]; ring)
  exact eqOn_of_isReflPiecewiseSolution hT hm hdet hrhs_int hw_sol
    (isReflPiecewiseSolution_integral hT hm hdet hrhs_int)

private lemma ae_notMem_reflBreakSetAt' (T t : ℝ) :
    ∀ᵐ s ∂volume.restrict (Icc (-T) T), s ∉ reflBreakSetAt T t :=
  ae_restrict_of_ae (mem_ae_iff.mpr (by
    rw [Set.compl_ofPred]; simp_rw [not_not]
    exact (finite_reflBreakSetAt' T t).measure_zero volume))

/-- Positivity comparison principle: if `\overline{H}_{m, M} ≥ 0` off `D_t`, `w ∈ AC([-T, T])`,
`w T = w (-T)`, and `w'(t) + m w(-t) + M w([t]) ≥ 0` a.e. on `[-T, T]`, then `0 ≤ w` on
`[-T, T]`. -/
theorem nonneg_on_Icc_of_ac_ae_deriv_nonneg {T m M : ℝ} {w : ℝ → ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det)
    (hH : ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ∉ reflBreakSetAt T t →
      0 ≤ reflPieceGreen T m M t s)
    (hw_ac : AbsolutelyContinuousOnInterval w (-T) T) (hw_per : w T = w (-T))
    (hw_ge : ∀ᵐ t ∂volume.restrict (Icc (-T) T),
      ∃ d : ℝ, HasDerivAt w d t ∧ 0 ≤ d + m * w (-t) + M * w (truncZero t)) :
    ∀ t ∈ Icc (-T) T, 0 ≤ w t := by
  intro t ht
  rw [eq_integral_reflPieceGreen_of_ac hT hm hdet hw_ac hw_per t ht,
    intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_notMem_reflBreakSetAt' T t, hw_ge]
    with s hs hsD ⟨d, hds, hge⟩
  change (0 : ℝ) ≤ reflPieceGreen T m M t s * (deriv w s + m * w (-s) + M * w (truncZero s))
  rw [hds.deriv]; exact mul_nonneg (hH t ht s hs hsD) hge

/-- Negativity comparison principle: if `\overline{H}_{m, M} ≤ 0` off `D_t`, `w ∈ AC([-T, T])`,
`w T = w (-T)`, and `w'(t) + m w(-t) + M w([t]) ≥ 0` a.e. on `[-T, T]`, then `w ≤ 0` on
`[-T, T]`. -/
theorem nonpos_on_Icc_of_ac_ae_deriv_nonneg {T m M : ℝ} {w : ℝ → ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det)
    (hH : ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ∉ reflBreakSetAt T t →
      reflPieceGreen T m M t s ≤ 0)
    (hw_ac : AbsolutelyContinuousOnInterval w (-T) T) (hw_per : w T = w (-T))
    (hw_ge : ∀ᵐ t ∂volume.restrict (Icc (-T) T),
      ∃ d : ℝ, HasDerivAt w d t ∧ 0 ≤ d + m * w (-t) + M * w (truncZero t)) :
    ∀ t ∈ Icc (-T) T, w t ≤ 0 := by
  intro t ht
  rw [eq_integral_reflPieceGreen_of_ac hT hm hdet hw_ac hw_per t ht,
    intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  refine integral_nonpos_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_notMem_reflBreakSetAt' T t, hw_ge]
    with s hs hsD ⟨d, hds, hge⟩
  change reflPieceGreen T m M t s * (deriv w s + m * w (-s) + M * w (truncZero s)) ≤ (0 : ℝ)
  rw [hds.deriv]; exact mul_nonpos_of_nonpos_of_nonneg (hH t ht s hs hsD) hge

private lemma continuousOn_of_ac {T : ℝ} {v : ℝ → ℝ} (hT : 0 < T)
    (hv : AbsolutelyContinuousOnInterval v (-T) T) : ContinuousOn v (Icc (-T) T) := by
  have hc := hv.continuousOn; rwa [uIcc_of_le (by linarith)] at hc

private lemma exists_bound_on_sector {T : ℝ} {lo hi : ℝ → ℝ}
    (hlo : ContinuousOn lo (Icc (-T) T)) (hhi : ContinuousOn hi (Icc (-T) T)) :
    ∃ R : ℝ, ∀ γ : ℝ → ℝ, (∀ t ∈ Icc (-T) T, lo t ≤ γ t ∧ γ t ≤ hi t) →
      ∀ t ∈ Icc (-T) T, |γ t| ≤ R := by
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hlo
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hhi
  refine ⟨max R₁ R₂, fun γ hγ t ht ↦ ?_⟩
  have h1 := hR₁ t ht; have h2 := hR₂ t ht; rw [Real.norm_eq_abs] at h1 h2
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h1).1, (hγ t ht).1, le_max_left R₁ R₂],
    by linarith [(abs_le.mp h2).2, (hγ t ht).2, le_max_right R₁ R₂]⟩

private lemma shift_sub_nonneg {T m M : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {u v γ₁ γ₂ : ℝ → ℝ}
    (hu_ac : AbsolutelyContinuousOnInterval u (-T) T)
    (hv_ac : AbsolutelyContinuousOnInterval v (-T) T)
    (hu_ge : ∀ᵐ t ∂volume.restrict (Icc (-T) T), ∃ du : ℝ, HasDerivAt u du t ∧
      f t (γ₁ (-t)) (γ₁ (truncZero t)) + m * γ₁ (-t) + M * γ₁ (truncZero t) ≤
        du + m * u (-t) + M * u (truncZero t))
    (hv_le : ∀ᵐ t ∂volume.restrict (Icc (-T) T), ∃ dv : ℝ, HasDerivAt v dv t ∧
      dv + m * v (-t) + M * v (truncZero t) ≤
        f t (γ₂ (-t)) (γ₂ (truncZero t)) + m * γ₂ (-t) + M * γ₂ (truncZero t))
    (hfg : ∀ᵐ t ∂volume.restrict (Icc (-T) T),
      0 ≤ f t (γ₁ (-t)) (γ₁ (truncZero t)) - f t (γ₂ (-t)) (γ₂ (truncZero t)) +
        m * (γ₁ (-t) - γ₂ (-t)) + M * (γ₁ (truncZero t) - γ₂ (truncZero t))) :
    AbsolutelyContinuousOnInterval (u - v) (-T) T ∧
      ∀ᵐ t ∂volume.restrict (Icc (-T) T), ∃ d : ℝ, HasDerivAt (u - v) d t ∧
        0 ≤ d + m * (u - v) (-t) + M * (u - v) (truncZero t) := by
  refine ⟨hu_ac.sub hv_ac, ?_⟩
  filter_upwards [hu_ge, hv_le, hfg] with t ⟨du, hdu, hge⟩ ⟨dv, hdv, hle⟩ hdiff
  exact ⟨du - dv, hdu.sub hdv, by simp only [Pi.sub_apply]; linarith⟩

private lemma lower_shift_ge {T m M : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {α : ℝ → ℝ}
    (hα : IsLowerSolution T f α) :
    ∀ᵐ t ∂volume.restrict (Icc (-T) T), ∃ d : ℝ, HasDerivAt α d t ∧
      f t (α (-t)) (α (truncZero t)) + m * α (-t) + M * α (truncZero t) ≤
        d + m * α (-t) + M * α (truncZero t) := by
  filter_upwards [hα.2.1] with t ⟨d, hd, hle⟩; exact ⟨d, hd, by linarith⟩

private lemma upper_shift_le {T m M : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {β : ℝ → ℝ}
    (hβ : IsUpperSolution T f β) :
    ∀ᵐ t ∂volume.restrict (Icc (-T) T), ∃ d : ℝ, HasDerivAt β d t ∧
      d + m * β (-t) + M * β (truncZero t) ≤
        f t (β (-t)) (β (truncZero t)) + m * β (-t) + M * β (truncZero t) := by
  filter_upwards [hβ.2.1] with t ⟨d, hd, hle⟩; exact ⟨d, hd, by linarith⟩

private lemma iterOp_shift {T m M : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {γ : ℝ → ℝ}
    (hsol : IsReflPiecewiseSolution T m M
      (fun s ↦ f s (γ (-s)) (γ (truncZero s)) + m * γ (-s) + M * γ (truncZero s))
      (monotoneIterOp T m M f γ)) :
    (∀ᵐ t ∂volume.restrict (Icc (-T) T), ∃ d : ℝ, HasDerivAt (monotoneIterOp T m M f γ) d t ∧
      f t (γ (-t)) (γ (truncZero t)) + m * γ (-t) + M * γ (truncZero t) ≤
        d + m * monotoneIterOp T m M f γ (-t) + M * monotoneIterOp T m M f γ (truncZero t)) ∧
    (∀ᵐ t ∂volume.restrict (Icc (-T) T), ∃ d : ℝ, HasDerivAt (monotoneIterOp T m M f γ) d t ∧
      d + m * monotoneIterOp T m M f γ (-t) + M * monotoneIterOp T m M f γ (truncZero t) ≤
        f t (γ (-t)) (γ (truncZero t)) + m * γ (-t) + M * γ (truncZero t)) :=
  ⟨by filter_upwards [hsol.2.1] with t hd; exact ⟨_, hd, by linarith⟩,
   by filter_upwards [hsol.2.1] with t hd; exact ⟨_, hd, by linarith⟩⟩

private lemma monotoneIterSeq_limit_conv {T m M : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    {γ₀ lo hi lim₀ : ℝ → ℝ} (hT : 0 < T) (hm : ∀ k : ℤ, m ≠ k * Real.pi / T)
    (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det) (hf : IsCaratheodoryFun T f)
    (hlo_cont : ContinuousOn lo (Icc (-T) T)) (hhi_cont : ContinuousOn hi (Icc (-T) T))
    (hseq_cont : ∀ n : ℕ, ContinuousOn (monotoneIterSeq T m M f γ₀ n) (Icc (-T) T))
    (hbnd : ∀ n : ℕ, ∀ t ∈ Icc (-T) T,
      lo t ≤ monotoneIterSeq T m M f γ₀ n t ∧ monotoneIterSeq T m M f γ₀ n t ≤ hi t)
    (hlim_sec : ∀ t ∈ Icc (-T) T, lo t ≤ lim₀ t ∧ lim₀ t ≤ hi t)
    (htend₀ : ∀ t ∈ Icc (-T) T,
      Tendsto (fun n ↦ monotoneIterSeq T m M f γ₀ n t) atTop (𝓝 (lim₀ t))) :
    let seq := monotoneIterSeq T m M f γ₀
    let lim := monotoneIterOp T m M f lim₀
    ContinuousOn lim (Icc (-T) T) ∧ IsNonlinearReflPieceSolution T f lim ∧
      (∀ t ∈ Icc (-T) T, Tendsto (fun n ↦ seq n t) atTop (𝓝 (lim t))) := by
  intro seq lim
  obtain ⟨R, hR⟩ := exists_bound_on_sector hlo_cont hhi_cont
  have hseq_bdd : ∀ n : ℕ, ∀ t ∈ Icc (-T) T, |seq n t| ≤ R := fun n ↦ hR (seq n) (hbnd n)
  let μ := volume.restrict (Icc (-T) T)
  have hlim₀_meas : AEStronglyMeasurable lim₀ μ := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ (hseq_cont n).aestronglyMeasurable measurableSet_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc htend₀)
  have hlim_sol := isReflPiecewiseSolution_monotoneIterOp (m := m) (M := M) hT hm hdet hf
    hlim₀_meas (hR lim₀ hlim_sec)
  obtain ⟨hR, hR_int, hR_bnd⟩ := ae_norm_le_of_isCaratheodoryFun hf
    (show 0 < max R 0 + 1 by positivity)
  obtain ⟨C, hC⟩ := abs_reflPieceGreen_le T m M
  have heq : EqOn lim lim₀ (Icc (-T) T) := by
    intro t ht
    let G : ℕ → ℝ → ℝ := fun n s ↦ reflPieceGreen T m M t s *
      (f s (seq n (-s)) (seq n (truncZero s)) + m * seq n (-s) + M * seq n (truncZero s))
    let G₀ : ℝ → ℝ := fun s ↦ reflPieceGreen T m M t s *
      (f s (lim₀ (-s)) (lim₀ (truncZero s)) + m * lim₀ (-s) + M * lim₀ (truncZero s))
    have hH_meas : AEStronglyMeasurable (reflPieceGreen T m M t) μ :=
      ((measurable_reflPieceGreen T m M).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict
    have hG_meas : ∀ n : ℕ, AEStronglyMeasurable (G n) μ := fun n ↦
      hH_meas.mul (integrableOn_monotoneIterRHS (m := m) (M := M) hf
        ((hseq_cont n).aestronglyMeasurable measurableSet_Icc) (hseq_bdd n)).aestronglyMeasurable
    let bound : ℝ → ℝ := fun s ↦ max C 0 * (hR s + (|m| + |M|) * max R 0)
    have hbound_int : Integrable bound μ :=
      (hR_int.add (integrableOn_const (C := (|m| + |M|) * max R 0)
        measure_Icc_lt_top.ne)).const_mul (max C 0)
    have hG_bnd : ∀ n : ℕ, ∀ᵐ s ∂μ, ‖G n s‖ ≤ bound s := fun n ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hR_bnd] with s hs hs_bnd
      rw [Real.norm_eq_abs, abs_mul]
      have hx := (hseq_bdd n (-s) (neg_mem_Icc hs)).trans (le_max_left R 0)
      have hy := (hseq_bdd n (truncZero s) (truncZero_coe_mem_Icc hs)).trans (le_max_left R 0)
      refine mul_le_mul ((hC t ht s hs).trans (le_max_left C 0))
        ((abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by
          simp only [abs_mul]
          linarith [hs_bnd _ _ (hx.trans_lt (by linarith)) (hy.trans_lt (by linarith)),
            mul_le_mul_of_nonneg_left hx (abs_nonneg m),
            mul_le_mul_of_nonneg_left hy (abs_nonneg M)])))
        (abs_nonneg _) (le_max_right C 0)
    have hG_lim : ∀ᵐ s ∂μ, Tendsto (fun n ↦ G n s) atTop (𝓝 (G₀ s)) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hf.1] with s hs hs_cont
      have h1 := htend₀ (-s) (neg_mem_Icc hs)
      have h2 := htend₀ (truncZero s) (truncZero_coe_mem_Icc hs)
      exact tendsto_const_nhds.mul
        ((((hs_cont.tendsto (lim₀ (-s), lim₀ (truncZero s))).comp (h1.prodMk_nhds h2)).add
          (tendsto_const_nhds.mul h1)).add (tendsto_const_nhds.mul h2))
    have ht_lim :=
      tendsto_integral_of_dominated_convergence bound hG_meas hbound_int hG_bnd hG_lim
    have ht_seq : Tendsto (fun n ↦ seq (n + 1) t) atTop (𝓝 (lim t)) := by
      rw [show lim t = ∫ s in Icc (-T) T, G₀ s by
        dsimp only [lim]; rw [monotoneIterOp_def,
          intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]]
      refine ht_lim.congr' (Eventually.of_forall fun n ↦ ?_)
      dsimp only [seq]; rw [monotoneIterSeq_succ, monotoneIterOp_def,
        intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    exact tendsto_nhds_unique ht_seq ((tendsto_add_atTop_iff_nat 1).mpr (htend₀ t ht))
  refine ⟨continuousOn_of_ac hT hlim_sol.1, ⟨hlim_sol.1, ?_, hlim_sol.2.2⟩, fun t ht ↦ ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc, hlim_sol.2.1] with t ht hdt
    refine hdt.congr_deriv ?_
    rw [← heq (neg_mem_Icc ht), ← heq (truncZero_coe_mem_Icc ht)]; ring
  · rw [heq ht]; exact htend₀ t ht

private lemma monotoneMethod_of_sector_mono {T m M : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {lo hi : ℝ → ℝ}
    (hT : 0 < T) (hm : ∀ k : ℤ, m ≠ k * Real.pi / T)
    (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det) (hf : IsCaratheodoryFun T f)
    (hlo_cont : ContinuousOn lo (Icc (-T) T)) (hhi_cont : ContinuousOn hi (Icc (-T) T))
    (hlohi : ∀ t ∈ Icc (-T) T, lo t ≤ hi t)
    (hlo_le_T : ∀ {γ : ℝ → ℝ}, AEStronglyMeasurable γ (volume.restrict (Icc (-T) T)) →
      (∀ t ∈ Icc (-T) T, lo t ≤ γ t ∧ γ t ≤ hi t) →
      ∀ t ∈ Icc (-T) T, lo t ≤ monotoneIterOp T m M f γ t)
    (hT_le_hi : ∀ {γ : ℝ → ℝ}, AEStronglyMeasurable γ (volume.restrict (Icc (-T) T)) →
      (∀ t ∈ Icc (-T) T, lo t ≤ γ t ∧ γ t ≤ hi t) →
      ∀ t ∈ Icc (-T) T, monotoneIterOp T m M f γ t ≤ hi t)
    (hT_mono : ∀ {γ₁ γ₂ : ℝ → ℝ},
      AEStronglyMeasurable γ₁ (volume.restrict (Icc (-T) T)) →
      AEStronglyMeasurable γ₂ (volume.restrict (Icc (-T) T)) →
      (∀ t ∈ Icc (-T) T, lo t ≤ γ₁ t ∧ γ₁ t ≤ hi t) →
      (∀ t ∈ Icc (-T) T, lo t ≤ γ₂ t ∧ γ₂ t ≤ hi t) →
      (∀ t ∈ Icc (-T) T, γ₁ t ≤ γ₂ t) →
      ∀ t ∈ Icc (-T) T, monotoneIterOp T m M f γ₁ t ≤ monotoneIterOp T m M f γ₂ t) :
    ∃ minSol maxSol : ℝ → ℝ, ∃ loSeq hiSeq : ℕ → ℝ → ℝ,
      loSeq 0 = lo ∧ hiSeq 0 = hi ∧
      (∀ n : ℕ, ∀ t ∈ Icc (-T) T,
        lo t ≤ loSeq n t ∧ loSeq n t ≤ loSeq (n + 1) t ∧
        loSeq (n + 1) t ≤ hiSeq (n + 1) t ∧ hiSeq (n + 1) t ≤ hiSeq n t ∧ hiSeq n t ≤ hi t) ∧
      TendstoUniformlyOn loSeq minSol atTop (Icc (-T) T) ∧
      TendstoUniformlyOn hiSeq maxSol atTop (Icc (-T) T) ∧
      IsNonlinearReflPieceSolution T f minSol ∧
      IsNonlinearReflPieceSolution T f maxSol ∧
      (∀ t ∈ Icc (-T) T, lo t ≤ minSol t ∧ minSol t ≤ maxSol t ∧ maxSol t ≤ hi t) ∧
      ∀ u : ℝ → ℝ, IsNonlinearReflPieceSolution T f u →
        (∀ t ∈ Icc (-T) T, lo t ≤ u t ∧ u t ≤ hi t) →
        ∀ t ∈ Icc (-T) T, minSol t ≤ u t ∧ u t ≤ maxSol t := by
  obtain ⟨R, hR⟩ := exists_bound_on_sector hlo_cont hhi_cont
  let loSeq := monotoneIterSeq T m M f lo
  let hiSeq := monotoneIterSeq T m M f hi
  let μ := volume.restrict (Icc (-T) T)
  have hmeas : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc (-T) T) → AEStronglyMeasurable g μ :=
    fun hc ↦ hc.aestronglyMeasurable measurableSet_Icc
  have hsec_sub : ∀ {g₁ g₂ : ℝ → ℝ},
      (∀ t ∈ Icc (-T) T, lo t ≤ g₁ t ∧ g₁ t ≤ g₂ t ∧ g₂ t ≤ hi t) →
      (∀ t ∈ Icc (-T) T, lo t ≤ g₁ t ∧ g₁ t ≤ hi t) ∧
      (∀ t ∈ Icc (-T) T, lo t ≤ g₂ t ∧ g₂ t ≤ hi t) := fun h ↦
    ⟨fun t ht ↦ ⟨(h t ht).1, (h t ht).2.1.trans (h t ht).2.2⟩,
      fun t ht ↦ ⟨(h t ht).1.trans (h t ht).2.1, (h t ht).2.2⟩⟩
  have hind : ∀ n : ℕ, ContinuousOn (loSeq n) (Icc (-T) T) ∧ ContinuousOn (hiSeq n) (Icc (-T) T) ∧
      (∀ t ∈ Icc (-T) T, lo t ≤ loSeq n t ∧ loSeq n t ≤ hiSeq n t ∧ hiSeq n t ≤ hi t) ∧
      (∀ t ∈ Icc (-T) T, loSeq n t ≤ loSeq (n + 1) t ∧
        loSeq (n + 1) t ≤ hiSeq (n + 1) t ∧ hiSeq (n + 1) t ≤ hiSeq n t) := by
    intro n; induction n with
    | zero =>
      have hsec0 : ∀ t ∈ Icc (-T) T, lo t ≤ lo t ∧ lo t ≤ hi t ∧ hi t ≤ hi t :=
        fun t ht ↦ ⟨le_rfl, hlohi t ht, le_rfl⟩
      obtain ⟨hlo_s, hhi_s⟩ := hsec_sub hsec0
      exact ⟨hlo_cont, hhi_cont, hsec0, fun t ht ↦
        ⟨hlo_le_T (hmeas hlo_cont) hlo_s t ht,
          hT_mono (hmeas hlo_cont) (hmeas hhi_cont) hlo_s hhi_s hlohi t ht,
          hT_le_hi (hmeas hhi_cont) hhi_s t ht⟩⟩
    | succ n ih =>
      rcases ih with ⟨hlo_nc, hhi_nc, hsec_n, hstep_n⟩
      obtain ⟨hlo_sn, hhi_sn⟩ := hsec_sub hsec_n
      have hlo1_c := continuousOn_of_ac hT (isReflPiecewiseSolution_monotoneIterOp (m := m)
        (M := M) hT hm hdet hf (hmeas hlo_nc) (hR (loSeq n) hlo_sn)).1
      have hhi1_c := continuousOn_of_ac hT (isReflPiecewiseSolution_monotoneIterOp (m := m)
        (M := M) hT hm hdet hf (hmeas hhi_nc) (hR (hiSeq n) hhi_sn)).1
      have hsec1 : ∀ t ∈ Icc (-T) T,
          lo t ≤ loSeq (n + 1) t ∧ loSeq (n + 1) t ≤ hiSeq (n + 1) t ∧ hiSeq (n + 1) t ≤ hi t :=
        fun t ht ↦ ⟨(hsec_n t ht).1.trans (hstep_n t ht).1, (hstep_n t ht).2.1,
          (hstep_n t ht).2.2.trans (hsec_n t ht).2.2⟩
      obtain ⟨hlo1_s, hhi1_s⟩ := hsec_sub hsec1
      exact ⟨hlo1_c, hhi1_c, hsec1, fun t ht ↦
        ⟨hT_mono (hmeas hlo_nc) (hmeas hlo1_c) hlo_sn hlo1_s (fun s hs ↦ (hstep_n s hs).1) t ht,
          hT_mono (hmeas hlo1_c) (hmeas hhi1_c) hlo1_s hhi1_s (fun s hs ↦ (hstep_n s hs).2.1)
            t ht,
          hT_mono (hmeas hhi1_c) (hmeas hhi_nc) hhi1_s hhi_sn (fun s hs ↦ (hstep_n s hs).2.2)
            t ht⟩⟩
  have hmin_bdd : ∀ t ∈ Icc (-T) T, BddAbove (range fun n ↦ loSeq n t) := fun t ht ↦
    ⟨hi t, Set.forall_mem_range.mpr fun n ↦ (hsec_sub (hind n).2.2.1).1 t ht |>.2⟩
  have hmax_bdd : ∀ t ∈ Icc (-T) T, BddBelow (range fun n ↦ hiSeq n t) := fun t ht ↦
    ⟨lo t, Set.forall_mem_range.mpr fun n ↦ (hsec_sub (hind n).2.2.1).2 t ht |>.1⟩
  obtain ⟨hmin_c, hmin_sol, hlo_tend⟩ := monotoneIterSeq_limit_conv hT hm hdet hf
    hlo_cont hhi_cont (fun n ↦ (hind n).1) (fun n ↦ (hsec_sub (hind n).2.2.1).1)
    (fun t ht ↦ ⟨((hind 0).2.2.1 t ht).1.trans (le_ciSup (hmin_bdd t ht) 0),
      ciSup_le fun n ↦ ((hsec_sub (hind n).2.2.1).1 t ht).2⟩)
    fun t ht ↦ tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n ↦ ((hind n).2.2.2 t ht).1)
      (hmin_bdd t ht)
  obtain ⟨hmax_c, hmax_sol, hhi_tend⟩ := monotoneIterSeq_limit_conv hT hm hdet hf
    hlo_cont hhi_cont (fun n ↦ (hind n).2.1) (fun n ↦ (hsec_sub (hind n).2.2.1).2)
    (fun t ht ↦ ⟨le_ciInf fun n ↦ ((hsec_sub (hind n).2.2.1).2 t ht).1,
      (ciInf_le (hmax_bdd t ht) 0).trans ((hind 0).2.2.1 t ht).2.2⟩)
    fun t ht ↦ tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n ↦ ((hind n).2.2.2 t ht).2.2)
      (hmax_bdd t ht)
  refine ⟨_, _, loSeq, hiSeq, rfl, rfl, fun n t ht ↦ ⟨((hind n).2.2.1 t ht).1,
      ((hind n).2.2.2 t ht).1, ((hind n).2.2.2 t ht).2.1, ((hind n).2.2.2 t ht).2.2,
      ((hind n).2.2.1 t ht).2.2⟩,
    Monotone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc (fun n ↦ (hind n).1)
      (fun t ht ↦ monotone_nat_of_le_succ fun n ↦ ((hind n).2.2.2 t ht).1) hmin_c hlo_tend,
    Antitone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc (fun n ↦ (hind n).2.1)
      (fun t ht ↦ antitone_nat_of_succ_le fun n ↦ ((hind n).2.2.2 t ht).2.2) hmax_c hhi_tend,
    hmin_sol, hmax_sol, fun t ht ↦ ⟨ge_of_tendsto (hlo_tend t ht) (Eventually.of_forall fun n ↦
        ((hind n).2.2.1 t ht).1),
      le_of_tendsto_of_tendsto (hlo_tend t ht) (hhi_tend t ht)
        (Eventually.of_forall fun n ↦ ((hind n).2.2.1 t ht).2.1),
      le_of_tendsto (hhi_tend t ht) (Eventually.of_forall fun n ↦ ((hind n).2.2.1 t ht).2.2)⟩,
    ?_⟩
  intro u hu hu_sec
  have hu_fix := monotoneIterOp_eq_self_of_isNonlinearReflPieceSolution (m := m) (M := M)
    hT hm hdet hf hu
  have hu_m := hmeas (continuousOn_of_ac hT hu.1)
  have hu_n : ∀ n : ℕ, ∀ t ∈ Icc (-T) T, loSeq n t ≤ u t ∧ u t ≤ hiSeq n t := by
    intro n; induction n with
    | zero => exact hu_sec
    | succ n ih =>
      obtain ⟨hlo_sn, hhi_sn⟩ := hsec_sub (hind n).2.2.1
      intro t ht; refine ⟨?_, ?_⟩
      · rw [← hu_fix ht]
        exact hT_mono (hmeas (hind n).1) hu_m hlo_sn hu_sec (fun s hs ↦ (ih s hs).1) t ht
      · rw [← hu_fix ht]
        exact hT_mono hu_m (hmeas (hind n).2.1) hu_sec hhi_sn (fun s hs ↦ (ih s hs).2) t ht
  exact fun t ht ↦
    ⟨le_of_tendsto (hlo_tend t ht) (Eventually.of_forall fun n ↦ (hu_n n t ht).1),
      ge_of_tendsto (hhi_tend t ht) (Eventually.of_forall fun n ↦ (hu_n n t ht).2)⟩

/-! ### Section 6.4: Main monotone method theorems -/

/-- Monotone iterative method for `β ≤ α` and `\overline{H}_{m, M} ≥ 0`. Constructs a
decreasing sequence `αSeq` starting at `α` and an increasing sequence `βSeq` starting at `β` that
converge uniformly on `[-T, T]` to the maximal and minimal solutions `φ` and `ψ` in `[β, α]` of
`v'(t) = f(t, v(-t), v([t]))`, `v(T) = v(-T)`. -/
theorem monotoneMethod_of_nonneg {T m M : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {α β : ℝ → ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det)
    (hH : ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ∉ reflBreakSetAt T t →
      0 ≤ reflPieceGreen T m M t s)
    (hf : IsCaratheodoryFun T f) (hα : IsLowerSolution T f α) (hβ : IsUpperSolution T f β)
    (hβα : ∀ t ∈ Icc (-T) T, β t ≤ α t)
    (hmono : ∀ᵐ t ∂volume.restrict (Icc (-T) T), ∀ x₁ x₂ y₁ y₂ : ℝ,
      β (-t) ≤ x₂ → x₂ ≤ x₁ → x₁ ≤ α (-t) →
      β (truncZero t) ≤ y₂ → y₂ ≤ y₁ → y₁ ≤ α (truncZero t) →
      -m * (x₁ - x₂) - M * (y₁ - y₂) ≤ f t x₁ y₁ - f t x₂ y₂) :
    ∃ φ ψ : ℝ → ℝ, ∃ αSeq βSeq : ℕ → ℝ → ℝ,
      αSeq 0 = α ∧ βSeq 0 = β ∧
      (∀ n : ℕ, ∀ t ∈ Icc (-T) T,
        β t ≤ βSeq n t ∧ βSeq n t ≤ βSeq (n + 1) t ∧
        βSeq (n + 1) t ≤ αSeq (n + 1) t ∧ αSeq (n + 1) t ≤ αSeq n t ∧ αSeq n t ≤ α t) ∧
      TendstoUniformlyOn αSeq φ atTop (Icc (-T) T) ∧
      TendstoUniformlyOn βSeq ψ atTop (Icc (-T) T) ∧
      IsNonlinearReflPieceSolution T f φ ∧
      IsNonlinearReflPieceSolution T f ψ ∧
      (∀ t ∈ Icc (-T) T, β t ≤ ψ t ∧ ψ t ≤ φ t ∧ φ t ≤ α t) ∧
      ∀ u : ℝ → ℝ, IsNonlinearReflPieceSolution T f u →
        (∀ t ∈ Icc (-T) T, β t ≤ u t ∧ u t ≤ α t) →
        ∀ t ∈ Icc (-T) T, ψ t ≤ u t ∧ u t ≤ φ t := by
  have hα_cont := continuousOn_of_ac hT hα.1
  have hβ_cont := continuousOn_of_ac hT hβ.1
  obtain ⟨R, hR⟩ := exists_bound_on_sector hβ_cont hα_cont
  have hcmp : ∀ {u v γ₁ γ₂ : ℝ → ℝ}, AbsolutelyContinuousOnInterval u (-T) T →
      AbsolutelyContinuousOnInterval v (-T) T → u T = u (-T) → v T = v (-T) →
      (∀ᵐ t ∂volume.restrict (Icc (-T) T), ∃ du : ℝ, HasDerivAt u du t ∧
        f t (γ₁ (-t)) (γ₁ (truncZero t)) + m * γ₁ (-t) + M * γ₁ (truncZero t) ≤
          du + m * u (-t) + M * u (truncZero t)) →
      (∀ᵐ t ∂volume.restrict (Icc (-T) T), ∃ dv : ℝ, HasDerivAt v dv t ∧
        dv + m * v (-t) + M * v (truncZero t) ≤
          f t (γ₂ (-t)) (γ₂ (truncZero t)) + m * γ₂ (-t) + M * γ₂ (truncZero t)) →
      (∀ t ∈ Icc (-T) T, β t ≤ γ₁ t ∧ γ₁ t ≤ α t) →
      (∀ t ∈ Icc (-T) T, β t ≤ γ₂ t ∧ γ₂ t ≤ α t) →
      (∀ t ∈ Icc (-T) T, γ₂ t ≤ γ₁ t) → ∀ t ∈ Icc (-T) T, v t ≤ u t :=
    fun {u v γ₁ γ₂} hu_ac hv_ac hu_p hv_p hu_g hv_l h1 h2 h21 ↦
      let ⟨hw_ac, hw_ge⟩ := shift_sub_nonneg hu_ac hv_ac hu_g hv_l (by
        filter_upwards [ae_restrict_mem measurableSet_Icc, hmono] with t ht hm_t
        have hnt := neg_mem_Icc ht; have htr := truncZero_coe_mem_Icc ht
        linarith [hm_t (γ₁ (-t)) (γ₂ (-t)) (γ₁ (truncZero t)) (γ₂ (truncZero t))
          (h2 (-t) hnt).1 (h21 (-t) hnt) (h1 (-t) hnt).2
          (h2 (truncZero t) htr).1 (h21 (truncZero t) htr) (h1 (truncZero t) htr).2])
      fun t ht ↦ sub_nonneg.mp (nonneg_on_Icc_of_ac_ae_deriv_nonneg hT hm hdet hH hw_ac
        (by simp [hu_p, hv_p]) hw_ge t ht)
  have hβ_le_T : ∀ {γ : ℝ → ℝ}, AEStronglyMeasurable γ (volume.restrict (Icc (-T) T)) →
      (∀ t ∈ Icc (-T) T, β t ≤ γ t ∧ γ t ≤ α t) →
      ∀ t ∈ Icc (-T) T, β t ≤ monotoneIterOp T m M f γ t := fun {γ} hmγ hsec ↦
    let hv := isReflPiecewiseSolution_monotoneIterOp (m := m) (M := M) hT hm hdet hf hmγ
      (hR _ hsec)
    hcmp hv.1 hβ.1 hv.2.2 hβ.2.2.symm (iterOp_shift hv).1 (upper_shift_le hβ) hsec
      (fun t ht ↦ ⟨le_rfl, hβα t ht⟩) fun t ht ↦ (hsec t ht).1
  have hT_le_α : ∀ {γ : ℝ → ℝ}, AEStronglyMeasurable γ (volume.restrict (Icc (-T) T)) →
      (∀ t ∈ Icc (-T) T, β t ≤ γ t ∧ γ t ≤ α t) →
      ∀ t ∈ Icc (-T) T, monotoneIterOp T m M f γ t ≤ α t := fun {γ} hmγ hsec ↦
    let hv := isReflPiecewiseSolution_monotoneIterOp (m := m) (M := M) hT hm hdet hf hmγ
      (hR _ hsec)
    hcmp hα.1 hv.1 hα.2.2.symm hv.2.2 (lower_shift_ge hα) (iterOp_shift hv).2
      (fun t ht ↦ ⟨hβα t ht, le_rfl⟩) hsec fun t ht ↦ (hsec t ht).2
  have hT_mono : ∀ {γ₁ γ₂ : ℝ → ℝ},
      AEStronglyMeasurable γ₁ (volume.restrict (Icc (-T) T)) →
      AEStronglyMeasurable γ₂ (volume.restrict (Icc (-T) T)) →
      (∀ t ∈ Icc (-T) T, β t ≤ γ₁ t ∧ γ₁ t ≤ α t) →
      (∀ t ∈ Icc (-T) T, β t ≤ γ₂ t ∧ γ₂ t ≤ α t) →
      (∀ t ∈ Icc (-T) T, γ₁ t ≤ γ₂ t) →
      ∀ t ∈ Icc (-T) T, monotoneIterOp T m M f γ₁ t ≤ monotoneIterOp T m M f γ₂ t :=
    fun hm1 hm2 h1 h2 h12 ↦
      let hv₁ := isReflPiecewiseSolution_monotoneIterOp (m := m) (M := M) hT hm hdet hf hm1
        (hR _ h1)
      let hv₂ := isReflPiecewiseSolution_monotoneIterOp (m := m) (M := M) hT hm hdet hf hm2
        (hR _ h2)
      hcmp hv₂.1 hv₁.1 hv₂.2.2 hv₁.2.2 (iterOp_shift hv₂).1 (iterOp_shift hv₁).2 h2 h1 h12
  obtain ⟨ψ, φ, βSeq, αSeq, hβ0, hα0, hord, hβ_u, hα_u, hψ_s, hφ_s, hψφ, hext⟩ :=
    monotoneMethod_of_sector_mono hT hm hdet hf hβ_cont hα_cont hβα hβ_le_T hT_le_α hT_mono
  exact ⟨φ, ψ, αSeq, βSeq, hα0, hβ0, hord, hα_u, hβ_u, hφ_s, hψ_s, hψφ, hext⟩

/-- Monotone iterative method for `α ≤ β` and `\overline{H}_{m, M} ≤ 0`. Constructs an
increasing sequence `αSeq` starting at `α` and a decreasing sequence `βSeq` starting at `β` that
converge uniformly on `[-T, T]` to the minimal and maximal solutions `φ` and `ψ` in `[α, β]` of
`v'(t) = f(t, v(-t), v([t]))`, `v(T) = v(-T)`. -/
theorem monotoneMethod_of_nonpos {T m M : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {α β : ℝ → ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det)
    (hH : ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ∉ reflBreakSetAt T t →
      reflPieceGreen T m M t s ≤ 0)
    (hf : IsCaratheodoryFun T f) (hα : IsLowerSolution T f α) (hβ : IsUpperSolution T f β)
    (hαβ : ∀ t ∈ Icc (-T) T, α t ≤ β t)
    (hmono : ∀ᵐ t ∂volume.restrict (Icc (-T) T), ∀ x₁ x₂ y₁ y₂ : ℝ,
      α (-t) ≤ x₂ → x₂ ≤ x₁ → x₁ ≤ β (-t) →
      α (truncZero t) ≤ y₂ → y₂ ≤ y₁ → y₁ ≤ β (truncZero t) →
      f t x₁ y₁ - f t x₂ y₂ ≤ -m * (x₁ - x₂) - M * (y₁ - y₂)) :
    ∃ φ ψ : ℝ → ℝ, ∃ αSeq βSeq : ℕ → ℝ → ℝ,
      αSeq 0 = α ∧ βSeq 0 = β ∧
      (∀ n : ℕ, ∀ t ∈ Icc (-T) T,
        α t ≤ αSeq n t ∧ αSeq n t ≤ αSeq (n + 1) t ∧
        αSeq (n + 1) t ≤ βSeq (n + 1) t ∧ βSeq (n + 1) t ≤ βSeq n t ∧ βSeq n t ≤ β t) ∧
      TendstoUniformlyOn αSeq φ atTop (Icc (-T) T) ∧
      TendstoUniformlyOn βSeq ψ atTop (Icc (-T) T) ∧
      IsNonlinearReflPieceSolution T f φ ∧
      IsNonlinearReflPieceSolution T f ψ ∧
      (∀ t ∈ Icc (-T) T, α t ≤ φ t ∧ φ t ≤ ψ t ∧ ψ t ≤ β t) ∧
      ∀ u : ℝ → ℝ, IsNonlinearReflPieceSolution T f u →
        (∀ t ∈ Icc (-T) T, α t ≤ u t ∧ u t ≤ β t) →
        ∀ t ∈ Icc (-T) T, φ t ≤ u t ∧ u t ≤ ψ t := by
  have hα_cont := continuousOn_of_ac hT hα.1
  have hβ_cont := continuousOn_of_ac hT hβ.1
  obtain ⟨R, hR⟩ := exists_bound_on_sector hα_cont hβ_cont
  have hcmp : ∀ {u v γ₁ γ₂ : ℝ → ℝ}, AbsolutelyContinuousOnInterval u (-T) T →
      AbsolutelyContinuousOnInterval v (-T) T → u T = u (-T) → v T = v (-T) →
      (∀ᵐ t ∂volume.restrict (Icc (-T) T), ∃ du : ℝ, HasDerivAt u du t ∧
        f t (γ₁ (-t)) (γ₁ (truncZero t)) + m * γ₁ (-t) + M * γ₁ (truncZero t) ≤
          du + m * u (-t) + M * u (truncZero t)) →
      (∀ᵐ t ∂volume.restrict (Icc (-T) T), ∃ dv : ℝ, HasDerivAt v dv t ∧
        dv + m * v (-t) + M * v (truncZero t) ≤
          f t (γ₂ (-t)) (γ₂ (truncZero t)) + m * γ₂ (-t) + M * γ₂ (truncZero t)) →
      (∀ t ∈ Icc (-T) T, α t ≤ γ₁ t ∧ γ₁ t ≤ β t) →
      (∀ t ∈ Icc (-T) T, α t ≤ γ₂ t ∧ γ₂ t ≤ β t) →
      (∀ t ∈ Icc (-T) T, γ₁ t ≤ γ₂ t) → ∀ t ∈ Icc (-T) T, u t ≤ v t :=
    fun {u v γ₁ γ₂} hu_ac hv_ac hu_p hv_p hu_g hv_l h1 h2 h12 ↦
      let ⟨hw_ac, hw_ge⟩ := shift_sub_nonneg hu_ac hv_ac hu_g hv_l (by
        filter_upwards [ae_restrict_mem measurableSet_Icc, hmono] with t ht hm_t
        have hnt := neg_mem_Icc ht; have htr := truncZero_coe_mem_Icc ht
        linarith [hm_t (γ₂ (-t)) (γ₁ (-t)) (γ₂ (truncZero t)) (γ₁ (truncZero t))
          (h1 (-t) hnt).1 (h12 (-t) hnt) (h2 (-t) hnt).2
          (h1 (truncZero t) htr).1 (h12 (truncZero t) htr) (h2 (truncZero t) htr).2])
      fun t ht ↦ sub_nonpos.mp (nonpos_on_Icc_of_ac_ae_deriv_nonneg hT hm hdet hH hw_ac
        (by simp [hu_p, hv_p]) hw_ge t ht)
  have hα_le_T : ∀ {γ : ℝ → ℝ}, AEStronglyMeasurable γ (volume.restrict (Icc (-T) T)) →
      (∀ t ∈ Icc (-T) T, α t ≤ γ t ∧ γ t ≤ β t) →
      ∀ t ∈ Icc (-T) T, α t ≤ monotoneIterOp T m M f γ t := fun {γ} hmγ hsec ↦
    let hv := isReflPiecewiseSolution_monotoneIterOp (m := m) (M := M) hT hm hdet hf hmγ
      (hR _ hsec)
    hcmp hα.1 hv.1 hα.2.2.symm hv.2.2 (lower_shift_ge hα) (iterOp_shift hv).2
      (fun t ht ↦ ⟨le_rfl, hαβ t ht⟩) hsec fun t ht ↦ (hsec t ht).1
  have hT_le_β : ∀ {γ : ℝ → ℝ}, AEStronglyMeasurable γ (volume.restrict (Icc (-T) T)) →
      (∀ t ∈ Icc (-T) T, α t ≤ γ t ∧ γ t ≤ β t) →
      ∀ t ∈ Icc (-T) T, monotoneIterOp T m M f γ t ≤ β t := fun {γ} hmγ hsec ↦
    let hv := isReflPiecewiseSolution_monotoneIterOp (m := m) (M := M) hT hm hdet hf hmγ
      (hR _ hsec)
    hcmp hv.1 hβ.1 hv.2.2 hβ.2.2.symm (iterOp_shift hv).1 (upper_shift_le hβ) hsec
      (fun t ht ↦ ⟨hαβ t ht, le_rfl⟩) fun t ht ↦ (hsec t ht).2
  have hT_mono : ∀ {γ₁ γ₂ : ℝ → ℝ},
      AEStronglyMeasurable γ₁ (volume.restrict (Icc (-T) T)) →
      AEStronglyMeasurable γ₂ (volume.restrict (Icc (-T) T)) →
      (∀ t ∈ Icc (-T) T, α t ≤ γ₁ t ∧ γ₁ t ≤ β t) →
      (∀ t ∈ Icc (-T) T, α t ≤ γ₂ t ∧ γ₂ t ≤ β t) →
      (∀ t ∈ Icc (-T) T, γ₁ t ≤ γ₂ t) →
      ∀ t ∈ Icc (-T) T, monotoneIterOp T m M f γ₁ t ≤ monotoneIterOp T m M f γ₂ t :=
    fun hm1 hm2 h1 h2 h12 ↦
      let hv₁ := isReflPiecewiseSolution_monotoneIterOp (m := m) (M := M) hT hm hdet hf hm1
        (hR _ h1)
      let hv₂ := isReflPiecewiseSolution_monotoneIterOp (m := m) (M := M) hT hm hdet hf hm2
        (hR _ h2)
      hcmp hv₁.1 hv₂.1 hv₁.2.2 hv₂.2.2 (iterOp_shift hv₁).1 (iterOp_shift hv₂).2 h1 h2 h12
  exact monotoneMethod_of_sector_mono hT hm hdet hf hα_cont hβ_cont hαβ hα_le_T hT_le_β hT_mono

end

end Papers.arxiv_2501_11652
