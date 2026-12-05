module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Pang, Jun Wang, "A new iterated
   Tikhonov regularization method for Fredholm integral equation of first kind",
   arXiv:2504.00209, https://arxiv.org/abs/2504.00209. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.HammersteinCollocation.Operators
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Concrete Fredholm Integral Equation Examples (Section 2.1 & Section 4)

Formalizes the two concrete Fredholm integral equations of the first kind analyzed in Pang and
Wang (`arXiv:2504.00209`):

1. **Section 2.1, Example 2.1 (`\label{one}`)**:
   `∫_{s ∈ [0, 1]} (1 + t * s) * exp(t * s) * x(s) ds = exp(t)` for `t ∈ [0, 1]`,
   represented via `IntegralEquation.fredholmIntegralCLM` on `C(Set.Icc (0 : ℝ) 1, ℝ)`.
   We prove that the constant function `x(s) = 1` solves the integral equation
   (`exampleOne_is_solution`) and that it is the unique continuous solution
   (`exampleOne_unique_continuous`) via iterated differentiation under the integral sign at `t = 0`
   and Weierstrass polynomial approximation on `[0, 1]`.
2. **Section 4, Laplace-kernel example (`\label{eq:example}`)**:
   `∫_{t ∈ (0, ∞)} exp(-s * t) * x(t) dt = 2 / (2 * s + 1)` for `s ≥ 0`.
   We prove that `x(t) = exp(-t / 2)` is integrable against `exp(-s * t)` on `(0, ∞)` and solves
   the equation (`laplaceExample_is_solution`), and that it is the unique bounded continuous
   solution on `[0, ∞)` (`laplaceExample_unique_continuous`) via the change of variables
   `u = exp(-t)` onto `(0, 1)` and Weierstrass polynomial approximation.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped Polynomial

namespace Papers.arxiv_2504_00209

/-! ### Shared Moment-Uniqueness Lemma on `[0, 1]` -/

section MomentUniqueness

/-- If a function `g : ℝ → ℝ` is continuous on `[0, 1]` and satisfies `∫ s in [0, 1], s^n * g s = 0`
for every `n : ℕ`, then `g s = 0` for all `s ∈ [0, 1]`. -/
theorem eq_zero_on_Icc_of_forall_integral_pow_mul_eq_zero {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hmom : ∀ n : ℕ, ∫ s in Set.Icc (0 : ℝ) 1, s ^ n * g s = 0) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, g s = 0 := by
  have hint_g : IntegrableOn g (Set.Icc (0 : ℝ) 1) := hg.integrableOn_Icc
  have hpoly : ∀ p : ℝ[X], ∫ s in Set.Icc (0 : ℝ) 1, p.eval s * g s = 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      simp only [Polynomial.eval_add, add_mul]
      have hp_int : IntegrableOn (fun s ↦ p.eval s * g s) (Set.Icc (0 : ℝ) 1) :=
        (p.continuous.continuousOn.mul hg).integrableOn_Icc
      have hq_int : IntegrableOn (fun s ↦ q.eval s * g s) (Set.Icc (0 : ℝ) 1) :=
        (q.continuous.continuousOn.mul hg).integrableOn_Icc
      rw [integral_add hp_int hq_int, ihp, ihq, add_zero]
    | monomial n c =>
      simp only [Polynomial.eval_monomial]
      have heq : (fun s : ℝ ↦ c * s ^ n * g s) = fun s : ℝ ↦ c * (s ^ n * g s) :=
        funext fun s ↦ mul_assoc _ _ _
      rw [heq, integral_const_mul, hmom n, mul_zero]
  have hsq_zero : ∫ s in Set.Icc (0 : ℝ) 1, g s ^ 2 = 0 := by
    have hsq_nonneg : 0 ≤ ∫ s in Set.Icc (0 : ℝ) 1, g s ^ 2 :=
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
    have hsq_le : ∀ ε : ℝ, 0 < ε → ∫ s in Set.Icc (0 : ℝ) 1, g s ^ 2 ≤ ε := by
      intro ε hε
      set M : ℝ := ∫ s in Set.Icc (0 : ℝ) 1, |g s|
      have hM_nonneg : 0 ≤ M := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _
      set δ : ℝ := ε / (M + 1)
      have hδ : 0 < δ := div_pos hε (by linarith)
      obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg δ hδ
      have hp_int : IntegrableOn (fun s ↦ p.eval s * g s) (Set.Icc (0 : ℝ) 1) :=
        (p.continuous.continuousOn.mul hg).integrableOn_Icc
      have hsq_int : IntegrableOn (fun s ↦ g s ^ 2) (Set.Icc (0 : ℝ) 1) :=
        (hg.pow 2).integrableOn_Icc
      have habs_int : IntegrableOn (fun s ↦ δ * |g s|) (Set.Icc (0 : ℝ) 1) :=
        hint_g.norm.const_mul δ
      calc ∫ s in Set.Icc (0 : ℝ) 1, g s ^ 2
          = ∫ s in Set.Icc (0 : ℝ) 1, (g s ^ 2 - p.eval s * g s) := by
            rw [integral_sub hsq_int hp_int, hpoly p, sub_zero]
        _ ≤ ∫ s in Set.Icc (0 : ℝ) 1, δ * |g s| := by
            refine setIntegral_mono_on (hsq_int.sub hp_int) habs_int measurableSet_Icc fun s hs ↦ ?_
            have h1 : g s ^ 2 - p.eval s * g s = (g s - p.eval s) * g s := by ring
            have hp_le : |g s - p.eval s| ≤ δ := by
              rw [abs_sub_comm]; exact (hp s hs).le
            rw [h1]
            calc (g s - p.eval s) * g s
                ≤ |(g s - p.eval s) * g s| := le_abs_self _
              _ = |g s - p.eval s| * |g s| := abs_mul _ _
              _ ≤ δ * |g s| := mul_le_mul_of_nonneg_right hp_le (abs_nonneg _)
        _ = δ * M := integral_const_mul δ (fun s ↦ |g s|)
        _ ≤ ε := by
            dsimp only [δ]
            rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
            nlinarith
    refine le_antisymm ?_ hsq_nonneg
    by_contra hpos
    push Not at hpos
    have h1 := hsq_le ((∫ s in Set.Icc (0 : ℝ) 1, g s ^ 2) / 2) (half_pos hpos)
    linarith
  have hae : (fun s ↦ g s ^ 2) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ sq_nonneg _) ((hg.pow 2).integrableOn_Icc)).mp hsq_zero
  intro s hs
  have h0 := volume.eqOn_Icc_of_ae_eq (by norm_num : (0 : ℝ) ≠ 1) hae
    (hg.pow 2) continuousOn_const hs
  exact sq_eq_zero_iff.mp h0

end MomentUniqueness

/-! ### Section 2.1, Example 2.1 (`\label{one}`) -/

section ExampleOne

/-- Unit interval `[0, 1]` equipped with the restricted Lebesgue measure. -/
abbrev UnitIcc : Type := Set.Icc (0 : ℝ) 1

/-- Kernel `K(t, s) = (1 + t * s) * exp(t * s)` of Section 2.1 Example 2.1. -/
noncomputable def exampleOneKernel : C(UnitIcc × UnitIcc, ℝ) where
  toFun p := (1 + (p.1 : ℝ) * (p.2 : ℝ)) * Real.exp ((p.1 : ℝ) * (p.2 : ℝ))
  continuous_toFun := by fun_prop

/-- Right-hand side `y(t) = exp(t)` of Section 2.1 Example 2.1. -/
noncomputable def exampleOneRHS : C(UnitIcc, ℝ) where
  toFun t := Real.exp (t : ℝ)
  continuous_toFun := by fun_prop

/-- Restricted Lebesgue measure on `[0, 1]`, pulled back along `Subtype.val : UnitIcc → ℝ`. -/
noncomputable def unitIccMeasure : Measure UnitIcc :=
  Measure.comap Subtype.val volume

local instance instIsFiniteMeasureUnitIccMeasure : IsFiniteMeasure unitIccMeasure where
  measure_univ_lt_top := by
    rw [unitIccMeasure, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
      Subtype.coe_image_univ]
    exact measure_Icc_lt_top (μ := (volume : Measure ℝ)) (a := (0 : ℝ)) (b := (1 : ℝ))

/-- Fredholm integral operator `(K x)(t) = ∫_{s ∈ [0, 1]} (1 + t * s) * exp(t * s) * x(s) ds`
of Section 2.1 Example 2.1 on `C([0, 1], ℝ)`. -/
noncomputable def exampleOneOp : C(UnitIcc, ℝ) →L[ℝ] C(UnitIcc, ℝ) :=
  IntegralEquation.fredholmIntegralCLM unitIccMeasure exampleOneKernel

/-- Fundamental-theorem-of-calculus identity `∫_{s ∈ [0, 1]} (1 + t * s) * exp(t * s) ds = exp(t)`
for every `t ∈ ℝ`. -/
theorem integral_exampleOneKernel_eq_exp (t : ℝ) :
    ∫ s in Set.Icc (0 : ℝ) 1, (1 + t * s) * Real.exp (t * s) = Real.exp t := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ u * Real.exp (t * u)) ((1 + t * s) * Real.exp (t * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun u : ℝ ↦ u) 1 s := hasDerivAt_id s
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (t * u)) (Real.exp (t * s) * t) s := by
      simpa using ((hasDerivAt_id s).const_mul t).exp
    convert h1.mul h2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ ↦ (1 + t * x) * Real.exp (t * x)).intervalIntegrable 0 1)]
  simp

/-- **Section 2.1 Example 2.1 (Existence)**: `x(s) = 1` solves
`∫_0^1 (1 + t * s) * exp(t * s) * x(s) ds = exp(t)` for all `t ∈ [0, 1]`. -/
theorem exampleOne_is_solution :
    exampleOneOp 1 = exampleOneRHS := by
  ext t
  rw [exampleOneOp, IntegralEquation.fredholmIntegralCLM_apply]
  simp only [exampleOneKernel, ContinuousMap.coe_mk, ContinuousMap.one_apply, mul_one,
    exampleOneRHS]
  rw [unitIccMeasure, MeasureTheory.integral_subtype_comap measurableSet_Icc
    (fun s : ℝ ↦ (1 + (t : ℝ) * s) * Real.exp ((t : ℝ) * s))]
  exact integral_exampleOneKernel_eq_exp (t : ℝ)

private noncomputable def exampleOneDerivKernel (n : ℕ) (t s : ℝ) : ℝ :=
  s ^ n * ((n : ℝ) + 1 + t * s) * Real.exp (t * s)

private lemma hasDerivAt_exampleOneDerivKernel (n : ℕ) (t s : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ exampleOneDerivKernel n τ s) (exampleOneDerivKernel (n + 1) t s) t := by
  dsimp only [exampleOneDerivKernel]
  have h1 : HasDerivAt (fun τ : ℝ ↦ s ^ n * ((n : ℝ) + 1 + τ * s)) (s ^ n * s) t := by
    have ha : HasDerivAt (fun τ : ℝ ↦ (n : ℝ) + 1 + τ * s) (0 + 1 * s) t :=
      (hasDerivAt_const t ((n : ℝ) + 1)).add ((hasDerivAt_id t).mul_const s)
    simpa using ha.const_mul (s ^ n)
  have h2 : HasDerivAt (fun τ : ℝ ↦ Real.exp (τ * s)) (Real.exp (t * s) * s) t := by
    simpa using ((hasDerivAt_id t).mul_const s).exp
  convert h1.mul h2 using 1
  push_cast
  rw [pow_succ]
  ring

/-- **Section 2.1 Example 2.1 (Uniqueness)**: `x(s) = 1` is the unique continuous solution to
`∫_0^1 (1 + t * s) * exp(t * s) * x(s) ds = exp(t)` on `C([0, 1], ℝ)`. -/
theorem exampleOne_unique_continuous (x : C(UnitIcc, ℝ))
    (hx : exampleOneOp x = exampleOneRHS) :
    x = 1 := by
  let g : ℝ → ℝ := fun s ↦
    if hs : s ∈ Set.Icc (0 : ℝ) 1 then x ⟨s, hs⟩ - 1 else 0
  have hg_eq : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1), g s = x ⟨s, hs⟩ - 1 := by
    intro s hs
    dsimp only [g]
    split_ifs
    rfl
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    have hc : Continuous (fun p : UnitIcc ↦ x p - 1) := x.continuous.sub continuous_const
    rw [continuousOn_iff_continuous_domRestrict]
    convert hc using 1
    ext ⟨s, hs⟩
    exact hg_eq s hs
  have hg_orth : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∫ s in Set.Icc (0 : ℝ) 1, (1 + t * s) * Real.exp (t * s) * g s = 0 := by
    intro t ht
    have hdiff_op : exampleOneOp (x - 1) = 0 := by
      rw [map_sub, hx, exampleOne_is_solution, sub_self]
    have hval := congrArg (fun f : C(UnitIcc, ℝ) ↦ f ⟨t, ht⟩) hdiff_op
    rw [exampleOneOp, IntegralEquation.fredholmIntegralCLM_apply] at hval
    simp only [exampleOneKernel, ContinuousMap.coe_mk, ContinuousMap.sub_apply,
      ContinuousMap.one_apply, ContinuousMap.zero_apply] at hval
    have hsub :
        ∫ s : UnitIcc, (1 + t * (s : ℝ)) * Real.exp (t * (s : ℝ)) * g (s : ℝ) ∂unitIccMeasure =
          ∫ s in Set.Icc (0 : ℝ) 1, (1 + t * s) * Real.exp (t * s) * g s :=
      MeasureTheory.integral_subtype_comap measurableSet_Icc
        (fun s : ℝ ↦ (1 + t * s) * Real.exp (t * s) * g s)
    rw [← hsub]
    convert hval using 2
    ext s
    rw [hg_eq (s : ℝ) s.2]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hM_nonneg : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hderiv_int : ∀ (n : ℕ) (t : ℝ),
      HasDerivAt (fun τ : ℝ ↦ ∫ s in Set.Icc (0 : ℝ) 1, exampleOneDerivKernel n τ s * g s)
        (∫ s in Set.Icc (0 : ℝ) 1, exampleOneDerivKernel (n + 1) t s * g s) t := by
    intro n t
    set R : ℝ := |t| + 1
    have hR_pos : 0 < R := by positivity
    set B : ℝ := ((n : ℝ) + 2 + R) * Real.exp R * M
    have hB_nonneg : 0 ≤ B := by positivity
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (E := ℝ)
      (F := fun τ s ↦ exampleOneDerivKernel n τ s * g s)
      (F' := fun τ s ↦ exampleOneDerivKernel (n + 1) τ s * g s)
      (bound := fun _ ↦ B)
      (μ := volume.restrict (Set.Icc (0 : ℝ) 1)) (Metric.ball_mem_nhds t zero_lt_one)
      ?_ ?_ ?_ ?_ (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_).2
    · refine Eventually.of_forall fun τ ↦ ?_
      have hk : Continuous (fun s ↦ exampleOneDerivKernel n τ s) := by
        unfold exampleOneDerivKernel; fun_prop
      exact (hk.continuousOn.mul hg_cont).aestronglyMeasurable measurableSet_Icc
    · have hk : Continuous (fun s ↦ exampleOneDerivKernel n t s) := by
        unfold exampleOneDerivKernel; fun_prop
      exact (hk.continuousOn.mul hg_cont).integrableOn_Icc
    · have hk : Continuous (fun s ↦ exampleOneDerivKernel (n + 1) t s) := by
        unfold exampleOneDerivKernel; fun_prop
      exact (hk.continuousOn.mul hg_cont).aestronglyMeasurable measurableSet_Icc
    · refine ae_restrict_mem measurableSet_Icc |>.mono fun s hs τ hτ ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq] at hτ
      have hτ_le : |τ| ≤ R := by
        have := abs_sub_abs_le_abs_sub τ t
        linarith
      have hs0 : 0 ≤ s := hs.1
      have hs1 : s ≤ 1 := hs.2
      have hspow : |s ^ (n + 1)| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg hs0 _)]
        exact pow_le_one₀ hs0 hs1
      have hlin : |(n + 1 : ℕ) + (1 : ℝ) + τ * s| ≤ (n : ℝ) + 2 + R := by
        have h1 : |τ * s| ≤ R := by
          rw [abs_mul, abs_of_nonneg hs0]
          nlinarith
        have h2 : |((n + 1 : ℕ) : ℝ) + 1| ≤ (n : ℝ) + 2 := by
          push_cast
          rw [abs_of_nonneg (by positivity)]
          linarith
        calc |((n + 1 : ℕ) : ℝ) + 1 + τ * s|
            ≤ |((n + 1 : ℕ) : ℝ) + 1| + |τ * s| := abs_add_le _ _
          _ ≤ (n : ℝ) + 2 + R := add_le_add h2 h1
      have hexp : Real.exp (τ * s) ≤ Real.exp R := by
        refine Real.exp_le_exp.mpr ?_
        calc τ * s ≤ |τ * s| := le_abs_self _
          _ = |τ| * s := by rw [abs_mul, abs_of_nonneg hs0]
          _ ≤ R * 1 := mul_le_mul hτ_le hs1 hs0 hR_pos.le
          _ = R := mul_one R
      dsimp only [exampleOneDerivKernel]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hgs : |g s| ≤ M := by simpa [Real.norm_eq_abs] using hM s hs
      calc |s ^ (n + 1)| * |((n + 1 : ℕ) : ℝ) + 1 + τ * s| * Real.exp (τ * s) * |g s|
          ≤ 1 * ((n : ℝ) + 2 + R) * Real.exp R * M := by gcongr
        _ = B := by dsimp only [B]; ring
    · refine ae_restrict_mem measurableSet_Icc |>.mono fun s _ τ _ ↦ ?_
      exact (hasDerivAt_exampleOneDerivKernel n τ s).mul_const (g s)
  have hvanish : ∀ (n : ℕ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      ∫ s in Set.Icc (0 : ℝ) 1, exampleOneDerivKernel n t s * g s = 0 := by
    intro n
    induction n with
    | zero =>
      intro t ht
      simpa [exampleOneDerivKernel] using hg_orth t ht
    | succ n ih =>
      intro t ht
      have h0 : HasDerivWithinAt
          (fun τ : ℝ ↦ ∫ s in Set.Icc (0 : ℝ) 1, exampleOneDerivKernel n τ s * g s)
          (∫ s in Set.Icc (0 : ℝ) 1, exampleOneDerivKernel (n + 1) t s * g s)
          (Set.Icc (0 : ℝ) 1) t :=
        (hderiv_int n t).hasDerivWithinAt
      have h0' : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Set.Icc (0 : ℝ) 1) t :=
        hasDerivWithinAt_const t _ 0
      have hcongr : Set.EqOn
          (fun τ : ℝ ↦ ∫ s in Set.Icc (0 : ℝ) 1, exampleOneDerivKernel n τ s * g s)
          (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc (0 : ℝ) 1) := fun τ hτ ↦ ih τ hτ
      exact (uniqueDiffOn_Icc_zero_one t ht).eq_deriv _ h0 (h0'.congr hcongr (ih t ht))
  have hmom : ∀ n : ℕ, ∫ s in Set.Icc (0 : ℝ) 1, s ^ n * g s = 0 := by
    intro n
    have h0 := hvanish n 0 ⟨le_rfl, zero_le_one⟩
    simp only [exampleOneDerivKernel, zero_mul, add_zero, Real.exp_zero, mul_one] at h0
    have heq : (fun s : ℝ ↦ s ^ n * ((n : ℝ) + 1) * g s) =
        fun s : ℝ ↦ ((n : ℝ) + 1) * (s ^ n * g s) := funext fun s ↦ by ring
    rw [heq, integral_const_mul, mul_eq_zero] at h0
    exact h0.resolve_left (by positivity)
  have hg_zero := eq_zero_on_Icc_of_forall_integral_pow_mul_eq_zero hg_cont hmom
  ext ⟨s, hs⟩
  have hgs := hg_zero s hs
  rw [hg_eq s hs, sub_eq_zero] at hgs
  simpa using hgs

end ExampleOne

/-! ### Section 4, Laplace-Kernel Example (`\label{eq:example}`) -/

section LaplaceExample

/-- Kernel `K(s, t) = exp(-s * t)` of the Section 4 integral equation (`\label{eq:example}`). -/
noncomputable def laplaceKernel (s t : ℝ) : ℝ := Real.exp (-s * t)

/-- Right-hand side `h(s) = 2 / (2 * s + 1)` of the Section 4 integral equation
(`\label{eq:example}`). -/
noncomputable def laplaceExampleRHS (s : ℝ) : ℝ := 2 / (2 * s + 1)

private lemma hasDerivAt_exp_neg_mul_antideriv {c : ℝ} (hc : 0 < c) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ -(1 / c) * Real.exp (-c * u)) (Real.exp (-c * t)) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-c * u)) (Real.exp (-c * t) * (-c)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-c)).exp
  convert h1.const_mul (-(1 / c)) using 1
  field_simp [hc.ne']

private lemma tendsto_exp_neg_mul_antideriv {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u : ℝ ↦ -(1 / c) * Real.exp (-c * u)) atTop (𝓝 0) := by
  have hlim := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
  have hlim' : Tendsto (fun u : ℝ ↦ Real.exp (-c * u)) atTop (𝓝 0) := by
    refine hlim.congr fun u ↦ ?_
    dsimp only [Function.comp_apply, id_eq]
    congr 1; ring
  simpa using hlim'.const_mul (-(1 / c))

private lemma integrableOn_exp_neg_mul_Ioi_aux {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-c * t)) (Set.Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun t _ ↦ hasDerivAt_exp_neg_mul_antideriv hc t)
    (fun _ _ ↦ (Real.exp_pos _).le) (tendsto_exp_neg_mul_antideriv hc)

/-- Integrability of `t ↦ exp(-s * t) * exp(-t / 2)` on `(0, ∞)` for every `s ≥ 0`. -/
theorem integrableOn_laplaceExample {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun t : ℝ ↦ laplaceKernel s t * Real.exp (-t / 2)) (Set.Ioi 0) := by
  have hc : (0 : ℝ) < s + 1 / 2 := by linarith
  have heq : (fun t : ℝ ↦ laplaceKernel s t * Real.exp (-t / 2)) =
      fun t : ℝ ↦ Real.exp (-(s + 1 / 2) * t) := by
    funext t
    dsimp only [laplaceKernel]
    rw [← Real.exp_add]
    congr 1; ring
  rw [heq]
  exact integrableOn_exp_neg_mul_Ioi_aux hc

/-- **Section 4 Example (`\label{eq:example}`, Existence)**: for every `s ≥ 0`,
`x(t) = exp(-t / 2)` solves `∫_{t ∈ (0, ∞)} exp(-s * t) * x(t) dt = 2 / (2 * s + 1)`. -/
theorem laplaceExample_is_solution {s : ℝ} (hs : 0 ≤ s) :
    ∫ t in Set.Ioi (0 : ℝ), laplaceKernel s t * Real.exp (-t / 2) = laplaceExampleRHS s := by
  have hc : (0 : ℝ) < s + 1 / 2 := by linarith
  have heq : (fun t : ℝ ↦ laplaceKernel s t * Real.exp (-t / 2)) =
      fun t : ℝ ↦ Real.exp (-(s + 1 / 2) * t) := by
    funext t
    dsimp only [laplaceKernel]
    rw [← Real.exp_add]
    congr 1; ring
  rw [heq, MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ ↦ hasDerivAt_exp_neg_mul_antideriv hc t)
    (integrableOn_exp_neg_mul_Ioi_aux hc) (tendsto_exp_neg_mul_antideriv hc)]
  simp only [mul_zero, Real.exp_zero, mul_one, zero_sub, neg_neg, laplaceExampleRHS]
  field_simp [hc.ne']

/-- **Section 4 Example (`\label{eq:example}`, Uniqueness)**: among bounded continuous functions
on `[0, ∞)`, `x(t) = exp(-t / 2)` is the unique solution to
`∫_{t ∈ (0, ∞)} exp(-s * t) * x(t) dt = 2 / (2 * s + 1)` for all `s ≥ 0`. -/
theorem laplaceExample_unique_continuous {x : ℝ → ℝ}
    (hx_cont : ContinuousOn x (Set.Ici 0))
    (hx_bdd : ∃ C : ℝ, ∀ t ∈ Set.Ici (0 : ℝ), |x t| ≤ C)
    (hx_eq : ∀ {s : ℝ}, 0 ≤ s →
      ∫ t in Set.Ioi (0 : ℝ), laplaceKernel s t * x t = laplaceExampleRHS s) :
    ∀ t ∈ Set.Ici (0 : ℝ), x t = Real.exp (-t / 2) := by
  obtain ⟨C, hC⟩ := hx_bdd
  set M : ℝ := max C 0 + 1
  have hM_pos : 0 < M := by positivity
  let g : ℝ → ℝ := fun t ↦ x t - Real.exp (-t / 2)
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    hx_cont.sub (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t / 2)).continuousOn
  have hg_bdd : ∀ t ∈ Set.Ici (0 : ℝ), |g t| ≤ M := by
    intro t ht
    have hexp_le : |Real.exp (-t / 2)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by linarith [show (0 : ℝ) ≤ t from ht])
    calc |x t - Real.exp (-t / 2)|
        ≤ |x t| + |Real.exp (-t / 2)| := abs_sub _ _
      _ ≤ C + 1 := add_le_add (hC t ht) hexp_le
      _ ≤ M := by dsimp only [M]; linarith [le_max_left C 0]
  have hg_laplace : ∀ (n : ℕ),
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-((n : ℝ) + 2) * t) * g t = 0 := by
    intro n
    set s : ℝ := (n : ℝ) + 2
    have hs : 0 ≤ s := by positivity
    have hint_sol := integrableOn_laplaceExample hs
    have hint_x : IntegrableOn (fun t : ℝ ↦ laplaceKernel s t * x t) (Set.Ioi 0) := by
      have hdom : IntegrableOn (fun t : ℝ ↦ M * Real.exp (-1 * t)) (Set.Ioi 0) :=
        (integrableOn_exp_neg_mul_Ioi_aux zero_lt_one).const_mul M
      have hcont_k : ContinuousOn (laplaceKernel s) (Set.Ioi 0) :=
        (by unfold laplaceKernel; fun_prop : Continuous fun t : ℝ ↦ laplaceKernel s t).continuousOn
      refine hdom.mono'
        ((hcont_k.mul (hx_cont.mono Set.Ioi_subset_Ici_self)).aestronglyMeasurable
          measurableSet_Ioi) ?_
      refine ae_restrict_mem measurableSet_Ioi |>.mono fun t ht ↦ ?_
      have ht0 : 0 ≤ t := le_of_lt ht
      rw [laplaceKernel, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-s * t) ≤ Real.exp (-1 * t) := by
        refine Real.exp_le_exp.mpr ?_
        dsimp only [s]; nlinarith
      calc Real.exp (-s * t) * |x t|
          ≤ Real.exp (-1 * t) * M :=
            mul_le_mul hexp ((hC t ht0).trans ((le_max_left _ _).trans (by linarith)))
              (abs_nonneg _) (Real.exp_pos _).le
        _ = M * Real.exp (-1 * t) := mul_comm _ _
    have hdiff : ∫ t in Set.Ioi (0 : ℝ), laplaceKernel s t * g t = 0 := by
      have heq : (fun t : ℝ ↦ laplaceKernel s t * g t) =
          fun t : ℝ ↦ laplaceKernel s t * x t - laplaceKernel s t * Real.exp (-t / 2) :=
        funext fun t ↦ mul_sub _ _ _
      rw [heq, integral_sub hint_x hint_sol, hx_eq hs, laplaceExample_is_solution hs, sub_self]
    simpa only [laplaceKernel] using hdiff
  let h : ℝ → ℝ := fun u ↦ if 0 < u then u * g (-Real.log u) else 0
  have hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1) := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨ε / M, div_pos hε hM_pos, fun v hv hdist ↦ ?_⟩
      simp only [h, lt_irrefl, ↓reduceIte, Real.dist_eq, sub_zero] at hdist ⊢
      split_ifs with hv_pos
      · have hlog_nonneg : 0 ≤ -Real.log v :=
          neg_nonneg.mpr (Real.log_nonpos hv_pos.le hv.2)
        rw [abs_mul, abs_of_pos hv_pos]
        calc v * |g (-Real.log v)|
            ≤ v * M := mul_le_mul_of_nonneg_left (hg_bdd _ hlog_nonneg) hv_pos.le
          _ < (ε / M) * M := mul_lt_mul_of_pos_right
              (by rwa [abs_of_pos hv_pos] at hdist) hM_pos
          _ = ε := div_mul_cancel₀ ε hM_pos.ne'
      · simpa using hε
    · have hnhds : Set.Ioi (0 : ℝ) ∈ 𝓝[Set.Icc (0 : ℝ) 1] u :=
        nhdsWithin_le_nhds (Ioi_mem_nhds hu_pos)
      have hlog_cont : ContinuousAt (fun v : ℝ ↦ -Real.log v) u :=
        (Real.continuousAt_log hu_pos.ne').neg
      have hmaps : Set.MapsTo (fun v : ℝ ↦ -Real.log v)
          (Set.Icc (0 : ℝ) 1 ∩ Set.Ioi 0) (Set.Ici 0) := by
        rintro v ⟨hv1, hv2⟩
        exact neg_nonneg.mpr (Real.log_nonpos (le_of_lt hv2) hv1.2)
      have hg_comp : ContinuousWithinAt (fun v : ℝ ↦ v * g (-Real.log v))
          (Set.Icc (0 : ℝ) 1 ∩ Set.Ioi 0) u :=
        continuousWithinAt_id.mul
          (ContinuousWithinAt.comp (f := fun v : ℝ ↦ -Real.log v)
            (hg_cont (-Real.log u) (hmaps ⟨hu, hu_pos⟩)) hlog_cont.continuousWithinAt hmaps)
      have heq_on : Set.EqOn h (fun v : ℝ ↦ v * g (-Real.log v))
          (Set.Icc (0 : ℝ) 1 ∩ Set.Ioi 0) := by
        intro v hv
        dsimp only [h]
        split_ifs with hnot
        · rfl
        · exact absurd hv.2 hnot
      have heq_u : h u = u * g (-Real.log u) := by
        dsimp only [h]
        split_ifs with hnot
        · rfl
        · exact absurd hu_pos hnot
      exact (hg_comp.congr heq_on heq_u).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin hnhds)
  have hmom : ∀ n : ℕ, ∫ u in Set.Icc (0 : ℝ) 1, u ^ n * h u = 0 := by
    intro n
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have himg : (fun t : ℝ ↦ Real.exp (-t)) '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
      ext u
      simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
      · rintro ⟨hu0, hu1⟩
        refine ⟨-Real.log u, neg_pos.mpr (Real.log_neg hu0 hu1), ?_⟩
        rw [neg_neg, Real.exp_log hu0]
    have hderiv_φ : ∀ t ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) (Set.Ioi 0) t := by
      intro t _
      have h1 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (Real.exp (-t) * (-1)) t :=
        (hasDerivAt_neg t).exp
      convert h1.hasDerivWithinAt using 1
      ring
    have hinj : Set.InjOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi 0) :=
      fun _ _ _ _ heq ↦ neg_injective (Real.exp_injective heq)
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      hderiv_φ hinj]
    have hcongr : Set.EqOn
        (fun t : ℝ ↦ |-Real.exp (-t)| • (Real.exp (-t) ^ n * h (Real.exp (-t))))
        (fun t : ℝ ↦ Real.exp (-((n : ℝ) + 2) * t) * g t) (Set.Ioi 0) := by
      intro t _
      have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
      simp only [h, hexp_pos, ↓reduceIte, abs_neg, abs_of_pos hexp_pos, smul_eq_mul,
        Real.log_exp, neg_neg]
      have hpow : Real.exp (-t) ^ n = Real.exp (-(n : ℝ) * t) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hpow, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    exact hg_laplace n
  have hh_zero := eq_zero_on_Icc_of_forall_integral_pow_mul_eq_zero hh_cont hmom
  have hg_pos : ∀ t ∈ Set.Ioi (0 : ℝ), g t = 0 := by
    intro t ht
    set u : ℝ := Real.exp (-t)
    have hu_pos : 0 < u := Real.exp_pos _
    have hu_lt1 : u < 1 := Real.exp_lt_one_iff.mpr (by linarith [show (0 : ℝ) < t from ht])
    have hhu := hh_zero u ⟨hu_pos.le, hu_lt1.le⟩
    dsimp only [h, u] at hhu
    split_ifs at hhu with hnot
    · rw [Real.log_exp, neg_neg, mul_eq_zero] at hhu
      exact hhu.resolve_left hu_pos.ne'
    · exact absurd hu_pos hnot
  have hg_all : ∀ t ∈ Set.Ici (0 : ℝ), g t = 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have h0_lim : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) :=
        (hg_cont 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)).mono_left
          (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
      have h0_zero : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_const_nhds.congr'
          (eventually_nhdsWithin_of_forall fun y hy ↦ (hg_pos y hy).symm)
      exact tendsto_nhds_unique h0_lim h0_zero
    · exact hg_pos t ht_pos
  intro t ht
  have hgt := hg_all t ht
  dsimp only [g] at hgt
  exact sub_eq_zero.mp hgt

end LaplaceExample

end Papers.arxiv_2504_00209
