module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Beals, Jacek Szmigielski, "A
   generalization of the beam problem: Connection to multi-component Camassa-Holm dynamics",
   arXiv:2509.14639 (v1), https://arxiv.org/abs/2509.14639. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Sign.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2509_14639.ZeroCurvature

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Green's Function Potentials and Asymptotics (`α = 1`)

This module formalizes the Green's function potentials and spatial asymptotic formulas from
Section 3 of Beals and Szmigielski (`arXiv:2509.14639v1`) for the generalized `α = 1` Clifford
matrix string equation `Φ_xx = (1 + λ M) Φ` on `ℝ` with compactly supported Clifford-vector
potential `M(x, t) ∈ W ⊂ Cl_1(W)`:

1. **Green's function potentials (`\eqref{eq:uD}`–`\eqref{eq:vD}`)**:
   `greenPotentialU` (`u(x) = -(1/2) ∫ exp(-2 |x - y|) m₁(y) dy`) solves `u_xx - 4 u = 2 m₁`
   everywhere on `ℝ` (`hasDerivAt_greenPotentialU`, `hasDerivAt_deriv_greenPotentialU`,
   `greenPotentialU_ode`), and `greenPotentialV` (`v_ν(x) = -∫ sign(x - y) m_ν(y) dy`) solves
   `v_{ν,x} = -2 m_ν` (`hasDerivAt_greenPotentialV`, `greenPotentialV_deriv`).
2. **Spatial tail formulas and decay/limits (`\eqref{eq:uvassD}`, `\eqref{eq:asminus}`,
   `\eqref{eq:asplus}`)**:
   `greenPotentialU_tail_left`, `greenPotentialU_tail_right`, `greenPotentialV_tail_left`,
   `greenPotentialV_tail_right`, `tendsto_greenPotentialU_atTop`,
   `tendsto_greenPotentialU_atBot`, `tendsto_deriv_greenPotentialU_atTop`,
   `tendsto_deriv_greenPotentialU_atBot`, `tendsto_greenPotentialV_atTop`, and
   `tendsto_greenPotentialV_atBot`.
3. **Orthogonal complement projection `P_V` and vector Green potential `v(x) ∈ V`**:
   `projOrthCompl`, `bilin_projOrthCompl_self`, `clifford_ι_e1_mul_projOrthCompl`, `greenFieldV`,
   `repr_greenFieldV_self`, `repr_greenFieldV_ne`, `bilin_greenFieldV_self`,
   `greenFieldV_tail_left`, and `greenFieldV_tail_right`.

## Main declarations

* `greenPotentialU`, `hasDerivAt_greenPotentialU`, `hasDerivAt_deriv_greenPotentialU`,
  `greenPotentialU_ode`, `greenPotentialU_tail_left`, `greenPotentialU_tail_right`,
  `tendsto_greenPotentialU_atTop`, `tendsto_greenPotentialU_atBot`,
  `tendsto_deriv_greenPotentialU_atTop`, `tendsto_deriv_greenPotentialU_atBot`
* `greenPotentialV`, `hasDerivAt_greenPotentialV`, `greenPotentialV_deriv`,
  `greenPotentialV_tail_left`, `greenPotentialV_tail_right`, `tendsto_greenPotentialV_atTop`,
  `tendsto_greenPotentialV_atBot`
* `projOrthCompl`, `bilin_projOrthCompl_self`, `clifford_ι_e1_mul_projOrthCompl`, `greenFieldV`,
  `repr_greenFieldV_self`, `repr_greenFieldV_ne`, `bilin_greenFieldV_self`,
  `greenFieldV_tail_left`, `greenFieldV_tail_right`

## Source correspondence

* Section 3 (`\eqref{eq:alphaconstraintsBCH}`–`\eqref{eq:uvassD}`,
  `\eqref{eq:asminus}`–`\eqref{eq:asplus}`): `greenPotentialU`, `greenPotentialV`,
  `greenPotentialU_ode`, `greenPotentialV_deriv`, `greenPotentialU_tail_left`,
  `greenPotentialU_tail_right`, `greenPotentialV_tail_left`, `greenPotentialV_tail_right`,
  `tendsto_greenPotentialU_atTop`, `tendsto_greenPotentialV_atTop`, `projOrthCompl`,
  `greenFieldV`, `greenFieldV_tail_left`, `greenFieldV_tail_right`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_14639

open Filter MeasureTheory Metric Set Topology
open scoped Interval

/-! ### Compact-Support Integrability and Measure-Theoretic Helpers -/

lemma measurable_signReal : Measurable (fun x : ℝ ↦ (SignType.sign x : ℝ)) := by
  have h : (fun x : ℝ ↦ (SignType.sign x : ℝ)) =
      fun x ↦ if 0 < x then 1 else if x < 0 then -1 else 0 := by
    ext x; rw [_root_.sign_apply]; split_ifs <;> simp
  rw [h]
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

lemma abs_signReal_le_one (x : ℝ) : |(SignType.sign x : ℝ)| ≤ 1 := by
  cases SignType.sign x <;> norm_num

lemma continuous_sum_univ {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] {d : ℕ} {f : Fin d → X → E}
    (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : Fin d, f i x) := by
  induction d with
  | zero => simpa using continuous_const
  | succ n ih =>
    simp_rw [Fin.sum_univ_castSucc]
    exact (ih fun i ↦ hf i.castSucc).add (hf (Fin.last n))

lemma integrable_of_continuous_supp_Ioo {g : ℝ → ℝ} {R : ℝ}
    (hg : Continuous g) (hsupp : ∀ y ∉ Ioo (-R) R, g y = 0) :
    Integrable g :=
  hg.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
      fun y hy ↦ by_contra fun h ↦ hy (hsupp y fun ho ↦ h (Ioo_subset_Icc_self ho)))

lemma integral_eq_intervalIntegral_Ioo {g : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hg_supp : ∀ y ∉ Ioo (-R) R, g y = 0) :
    ∫ y, g y = ∫ y in (-R)..R, g y := by
  rw [intervalIntegral.integral_of_le (by linarith),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero]
  exact fun y hy ↦ hg_supp y fun ho ↦ hy ⟨ho.1, ho.2.le⟩

lemma integral_eq_intervalIntegral_of_supp {g : ℝ → ℝ} {R M : ℝ}
    (hM : 0 ≤ M) (hRM : R < M) (hg_supp : ∀ y ∉ Ioo (-R) R, g y = 0) :
    ∫ y, g y = ∫ y in (-M)..M, g y := by
  rw [intervalIntegral.integral_of_le (by linarith),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero]
  exact fun y hy ↦ hg_supp y fun ho ↦ hy ⟨by linarith [ho.1], by linarith [ho.2]⟩

lemma deriv_eq_zero_of_notMem_Ioo {f : ℝ → ℝ} {f' R x : ℝ}
    (hsupp : ∀ y ∉ Ioo (-R) R, f y = 0) (hd : HasDerivAt f f' x) (hx : x ∉ Ioo (-R) R) :
    f' = 0 := by
  have hzero_on : ∀ y ∉ Ioo (-R) R, f y = 0 := hsupp
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
  have hseq : ∀ s : ℝ, (∀ n : ℕ, x + s / ((n : ℝ) + 1) ∉ Ioo (-R) R) → s ≠ 0 → f' = 0 := by
    intro s hs hs0
    let u : ℕ → ℝ := fun n ↦ s / ((n : ℝ) + 1)
    have hu_ne : ∀ n : ℕ, u n ≠ 0 := fun n ↦ div_ne_zero hs0 (by positivity)
    have hu_lim : Tendsto u atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
        Eventually.of_forall hu_ne⟩
    have hslope := hd.tendsto_slope_zero.comp hu_lim
    change Tendsto (fun n : ℕ ↦ (u n)⁻¹ • (f (x + u n) - f x)) atTop (𝓝 f') at hslope
    have hconst : (fun n : ℕ ↦ (u n)⁻¹ • (f (x + u n) - f x)) = fun _ ↦ 0 := by
      ext n
      rw [hzero_on (x + u n) (hs n), hzero_on x (by
        rw [mem_Ioo, not_and_or, not_lt, not_lt]; exact hx), sub_self, smul_zero]
    rw [hconst] at hslope
    exact tendsto_nhds_unique hslope tendsto_const_nhds
  rcases hx with h | h
  · exact hseq (-1) (fun n ho ↦ by
      have hneg : (-1 : ℝ) / ((n : ℝ) + 1) < 0 :=
        div_neg_of_neg_of_pos (by norm_num) (by positivity)
      linarith [ho.1]) (by norm_num)
  · exact hseq 1 (fun n ho ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := div_pos (by norm_num) (by positivity)
      linarith [ho.2]) (by norm_num)

/-! ### Green's Function Potentials and Asymptotics (`α = 1`) -/

/-- Green's function potential `u(x) = -(1/2) ∫ exp(-2|x - y|) m₁(y) dy` solving
`u_xx - 4 u = 2 m₁` with exponential decay as `x → ±∞`. -/
noncomputable def greenPotentialU (m₁ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∫ y, Real.exp (-2 * |x - y|) * m₁ y

/-- Green's function potential `v_ν(x) = -∫ sign(x - y) m_ν(y) dy` solving `v_{ν,x} = -2 m_ν`. -/
noncomputable def greenPotentialV (m_ν : ℝ → ℝ) (x : ℝ) : ℝ :=
  -∫ y, (SignType.sign (x - y) : ℝ) * m_ν y

private lemma greenPotentialU_eq_split {m₁ : ℝ → ℝ} {R M z : ℝ}
    (hRM : R < M) (hm : Continuous m₁) (hsupp : ∀ y ∉ Ioo (-R) R, m₁ y = 0)
    (hz : z ∈ Icc (-M) M) :
    greenPotentialU m₁ z =
      -(1 / 2 : ℝ) *
        (Real.exp (-2 * z) * (∫ y in (-M)..z, Real.exp (2 * y) * m₁ y) +
         Real.exp (2 * z) * (∫ y in z..M, Real.exp (-2 * y) * m₁ y)) := by
  have hM : 0 ≤ M := by linarith [hz.1, hz.2]
  have hg_cont : Continuous (fun y ↦ Real.exp (-2 * |z - y|) * m₁ y) := by fun_prop
  rw [greenPotentialU, integral_eq_intervalIntegral_of_supp hM hRM
    (fun y hy ↦ by rw [hsupp y hy, mul_zero]),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (-M) z) (hg_cont.intervalIntegrable z M)]
  have hL : ∫ y in (-M)..z, Real.exp (-2 * |z - y|) * m₁ y =
      Real.exp (-2 * z) * (∫ y in (-M)..z, Real.exp (2 * y) * m₁ y) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hz.1] at hy
    rw [abs_of_nonneg (sub_nonneg.mpr hy.2), ← mul_assoc, ← Real.exp_add]; ring_nf
  have hR : ∫ y in z..M, Real.exp (-2 * |z - y|) * m₁ y =
      Real.exp (2 * z) * (∫ y in z..M, Real.exp (-2 * y) * m₁ y) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hz.2] at hy
    rw [abs_of_nonpos (sub_nonpos.mpr hy.1), ← mul_assoc, ← Real.exp_add]; ring_nf
  rw [hL, hR]

private lemma greenPotentialU_split_hasDerivAt {m₁ : ℝ → ℝ} (hm : Continuous m₁) (M z : ℝ) :
    HasDerivAt
      (fun w ↦ -(1 / 2 : ℝ) *
        (Real.exp (-2 * w) * (∫ y in (-M)..w, Real.exp (2 * y) * m₁ y) +
         Real.exp (2 * w) * (∫ y in w..M, Real.exp (-2 * y) * m₁ y)))
      (Real.exp (-2 * z) * (∫ y in (-M)..z, Real.exp (2 * y) * m₁ y) -
       Real.exp (2 * z) * (∫ y in z..M, Real.exp (-2 * y) * m₁ y)) z := by
  have hcont1 : Continuous (fun y ↦ Real.exp (2 * y) * m₁ y) := by fun_prop
  have hcont2 : Continuous (fun y ↦ Real.exp (-2 * y) * m₁ y) := by fun_prop
  have hI1 := intervalIntegral.integral_hasDerivAt_right (hcont1.intervalIntegrable (-M) z)
    (hcont1.stronglyMeasurableAtFilter _ _) hcont1.continuousAt
  have hI2 := intervalIntegral.integral_hasDerivAt_left (hcont2.intervalIntegrable z M)
    (hcont2.stronglyMeasurableAtFilter _ _) hcont2.continuousAt
  have he1 : HasDerivAt (fun w ↦ Real.exp (-2 * w)) (-2 * Real.exp (-2 * z)) z := by
    simpa [mul_comm] using ((hasDerivAt_id z).const_mul (-2 : ℝ)).exp
  have he2 : HasDerivAt (fun w ↦ Real.exp (2 * w)) (2 * Real.exp (2 * z)) z := by
    simpa [mul_comm] using ((hasDerivAt_id z).const_mul (2 : ℝ)).exp
  refine (((he1.mul hI1).add (he2.mul hI2)).const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
  have hexp1 : Real.exp (-2 * z) * Real.exp (2 * z) = 1 := by rw [← Real.exp_add]; simp
  have hexp2 : Real.exp (2 * z) * Real.exp (-2 * z) = 1 := by rw [mul_comm, hexp1]
  set J1 : ℝ := ∫ y in (-M)..z, Real.exp (2 * y) * m₁ y
  set J2 : ℝ := ∫ y in z..M, Real.exp (-2 * y) * m₁ y
  calc
    -(1 / 2 : ℝ) *
        ((-2 * Real.exp (-2 * z)) * J1 + Real.exp (-2 * z) * (Real.exp (2 * z) * m₁ z) +
         ((2 * Real.exp (2 * z)) * J2 + Real.exp (2 * z) * (-(Real.exp (-2 * z) * m₁ z))))
      = -(1 / 2 : ℝ) *
          (-2 * (Real.exp (-2 * z) * J1) + (Real.exp (-2 * z) * Real.exp (2 * z)) * m₁ z +
           (2 * (Real.exp (2 * z) * J2) - (Real.exp (2 * z) * Real.exp (-2 * z)) * m₁ z)) := by
        ring
    _ = Real.exp (-2 * z) * J1 - Real.exp (2 * z) * J2 := by rw [hexp1, hexp2]; ring

lemma greenPotentialU_deriv_eq_split {m₁ : ℝ → ℝ} {R M z : ℝ}
    (hRM : R < M) (hm : Continuous m₁) (hsupp : ∀ y ∉ Ioo (-R) R, m₁ y = 0)
    (hz : z ∈ Ioo (-M) M) :
    deriv (greenPotentialU m₁) z =
      Real.exp (-2 * z) * (∫ y in (-M)..z, Real.exp (2 * y) * m₁ y) -
       Real.exp (2 * z) * (∫ y in z..M, Real.exp (-2 * y) * m₁ y) := by
  have hev : greenPotentialU m₁ =ᶠ[𝓝 z]
      fun w ↦ -(1 / 2 : ℝ) *
        (Real.exp (-2 * w) * (∫ y in (-M)..w, Real.exp (2 * y) * m₁ y) +
         Real.exp (2 * w) * (∫ y in w..M, Real.exp (-2 * y) * m₁ y)) :=
    eventually_of_mem (Ioo_mem_nhds hz.1 hz.2)
      fun w hw ↦ greenPotentialU_eq_split hRM hm hsupp (Ioo_subset_Icc_self hw)
  exact ((greenPotentialU_split_hasDerivAt hm M z).congr_of_eventuallyEq hev).deriv

lemma greenPotentialU_eq_split_open {m₁ : ℝ → ℝ} {R M z : ℝ}
    (hRM : R < M) (hm : Continuous m₁) (hsupp : ∀ y ∉ Ioo (-R) R, m₁ y = 0)
    (hz : z ∈ Icc (-M) M) :
    greenPotentialU m₁ z =
      -(1 / 2 : ℝ) *
        (Real.exp (-2 * z) * (∫ y in (-M)..z, Real.exp (2 * y) * m₁ y) +
         Real.exp (2 * z) * (∫ y in z..M, Real.exp (-2 * y) * m₁ y)) :=
  greenPotentialU_eq_split hRM hm hsupp hz

/-- First derivative of `greenPotentialU m₁` for continuous compactly supported `m₁`. -/
theorem hasDerivAt_greenPotentialU {m₁ : ℝ → ℝ} {R : ℝ}
    (hm : Continuous m₁) (hsupp : ∀ y ∉ Ioo (-R) R, m₁ y = 0) (x : ℝ) :
    HasDerivAt (greenPotentialU m₁)
      (∫ y, (SignType.sign (x - y) : ℝ) * Real.exp (-2 * |x - y|) * m₁ y) x := by
  set M : ℝ := max |x| R + 1
  have hM : 0 ≤ M := by positivity
  have hRM : R < M := by linarith [le_max_right |x| R]
  have hxM : x ∈ Ioo (-M) M := abs_lt.mp (by linarith [le_max_left |x| R])
  have hev : greenPotentialU m₁ =ᶠ[𝓝 x]
      fun w ↦ -(1 / 2 : ℝ) *
        (Real.exp (-2 * w) * (∫ y in (-M)..w, Real.exp (2 * y) * m₁ y) +
         Real.exp (2 * w) * (∫ y in w..M, Real.exp (-2 * y) * m₁ y)) :=
    eventually_of_mem (Ioo_mem_nhds hxM.1 hxM.2)
      fun w hw ↦ greenPotentialU_eq_split hRM hm hsupp (Ioo_subset_Icc_self hw)
  refine ((greenPotentialU_split_hasDerivAt hm M x).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [integral_eq_intervalIntegral_of_supp hM hRM (fun y hy ↦ by rw [hsupp y hy, mul_zero])]
  have hm_int : Integrable (fun y ↦ Real.exp (-2 * |x - y|) * m₁ y) :=
    integrable_of_continuous_supp_Ioo (by fun_prop) (fun y hy ↦ by rw [hsupp y hy, mul_zero])
  have hg_int : Integrable (fun y ↦
      (SignType.sign (x - y) : ℝ) * Real.exp (-2 * |x - y|) * m₁ y) :=
    hm_int.norm.mono'
      ((measurable_signReal.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
        (by fun_prop) |>.mul hm.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (abs_signReal_le_one _))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg_int.intervalIntegrable (a := -M) (b := x)) (hg_int.intervalIntegrable (a := x) (b := M))]
  have hx_icc := Ioo_subset_Icc_self hxM
  have hL : ∫ y in (-M)..x, (SignType.sign (x - y) : ℝ) * Real.exp (-2 * |x - y|) * m₁ y =
      Real.exp (-2 * x) * (∫ y in (-M)..x, Real.exp (2 * y) * m₁ y) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with y hy_ne hy_mem
    rw [uIoc_of_le hx_icc.1] at hy_mem
    rw [_root_.sign_pos (sub_pos.mpr (lt_of_le_of_ne hy_mem.2 hy_ne)), SignType.coe_one, one_mul,
      abs_of_nonneg (sub_nonneg.mpr hy_mem.2), ← mul_assoc, ← Real.exp_add]; ring_nf
  have hR : ∫ y in x..M, (SignType.sign (x - y) : ℝ) * Real.exp (-2 * |x - y|) * m₁ y =
      -(Real.exp (2 * x) * (∫ y in x..M, Real.exp (-2 * y) * m₁ y)) := by
    rw [← neg_eq_iff_eq_neg, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with y hy_mem
    rw [uIoc_of_le hx_icc.2] at hy_mem
    rw [_root_.sign_neg (sub_neg.mpr hy_mem.1), SignType.coe_neg_one,
      abs_of_nonpos (sub_nonpos.mpr hy_mem.1.le), ← mul_assoc, ← Real.exp_add]; ring_nf
  rw [hL, hR, sub_eq_add_neg]

/-- Second derivative of `greenPotentialU m₁`:
`(deriv (greenPotentialU m₁))' x = 4 u(x) + 2 m₁(x)`. -/
theorem hasDerivAt_deriv_greenPotentialU {m₁ : ℝ → ℝ} {R : ℝ}
    (hm : Continuous m₁) (hsupp : ∀ y ∉ Ioo (-R) R, m₁ y = 0) (x : ℝ) :
    HasDerivAt (deriv (greenPotentialU m₁)) (4 * greenPotentialU m₁ x + 2 * m₁ x) x := by
  set M : ℝ := max |x| R + 1
  have hRM : R < M := by linarith [le_max_right |x| R]
  have hxM : x ∈ Ioo (-M) M := abs_lt.mp (by linarith [le_max_left |x| R])
  have hev : deriv (greenPotentialU m₁) =ᶠ[𝓝 x]
      fun w ↦ Real.exp (-2 * w) * (∫ y in (-M)..w, Real.exp (2 * y) * m₁ y) -
        Real.exp (2 * w) * (∫ y in w..M, Real.exp (-2 * y) * m₁ y) :=
    eventually_of_mem (Ioo_mem_nhds hxM.1 hxM.2)
      fun w hw ↦ greenPotentialU_deriv_eq_split hRM hm hsupp hw
  have hcont1 : Continuous (fun y ↦ Real.exp (2 * y) * m₁ y) := by fun_prop
  have hcont2 : Continuous (fun y ↦ Real.exp (-2 * y) * m₁ y) := by fun_prop
  have hI1 := intervalIntegral.integral_hasDerivAt_right (hcont1.intervalIntegrable (-M) x)
    (hcont1.stronglyMeasurableAtFilter _ _) hcont1.continuousAt
  have hI2 := intervalIntegral.integral_hasDerivAt_left (hcont2.intervalIntegrable x M)
    (hcont2.stronglyMeasurableAtFilter _ _) hcont2.continuousAt
  have he1 : HasDerivAt (fun w ↦ Real.exp (-2 * w)) (-2 * Real.exp (-2 * x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-2 : ℝ)).exp
  have he2 : HasDerivAt (fun w ↦ Real.exp (2 * w)) (2 * Real.exp (2 * x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul (2 : ℝ)).exp
  refine (((he1.mul hI1).sub (he2.mul hI2)).congr_of_eventuallyEq hev).congr_deriv ?_
  have hexp1 : Real.exp (-2 * x) * Real.exp (2 * x) = 1 := by rw [← Real.exp_add]; simp
  have hexp2 : Real.exp (2 * x) * Real.exp (-2 * x) = 1 := by rw [mul_comm, hexp1]
  rw [greenPotentialU_eq_split hRM hm hsupp (Ioo_subset_Icc_self hxM)]
  set J1 : ℝ := ∫ y in (-M)..x, Real.exp (2 * y) * m₁ y
  set J2 : ℝ := ∫ y in x..M, Real.exp (-2 * y) * m₁ y
  calc
    (-2 * Real.exp (-2 * x)) * J1 + Real.exp (-2 * x) * (Real.exp (2 * x) * m₁ x) -
      ((2 * Real.exp (2 * x)) * J2 + Real.exp (2 * x) * (-(Real.exp (-2 * x) * m₁ x)))
      = -2 * (Real.exp (-2 * x) * J1 + Real.exp (2 * x) * J2) +
        ((Real.exp (-2 * x) * Real.exp (2 * x)) * m₁ x +
          (Real.exp (2 * x) * Real.exp (-2 * x)) * m₁ x) := by ring
    _ = 4 * (-(1 / 2 : ℝ) * (Real.exp (-2 * x) * J1 + Real.exp (2 * x) * J2)) + 2 * m₁ x := by
        rw [hexp1, hexp2]; ring

/-- Green's function differential equation `u_xx - 4 u = 2 m₁` everywhere on `ℝ`. -/
theorem greenPotentialU_ode {m₁ : ℝ → ℝ} {R : ℝ}
    (hm : Continuous m₁) (hsupp : ∀ y ∉ Ioo (-R) R, m₁ y = 0) (x : ℝ) :
    deriv (deriv (greenPotentialU m₁)) x - 4 * greenPotentialU m₁ x = 2 * m₁ x := by
  rw [(hasDerivAt_deriv_greenPotentialU hm hsupp x).deriv]; ring

private lemma greenPotentialV_eq_split {m_ν : ℝ → ℝ} {R M z : ℝ}
    (hRM : R < M) (hm : Continuous m_ν) (hsupp : ∀ y ∉ Ioo (-R) R, m_ν y = 0)
    (hz : z ∈ Icc (-M) M) :
    greenPotentialV m_ν z = (∫ y in z..M, m_ν y) - (∫ y in (-M)..z, m_ν y) := by
  have hM : 0 ≤ M := by linarith [hz.1, hz.2]
  rw [greenPotentialV, integral_eq_intervalIntegral_of_supp hM hRM
    (fun y hy ↦ by rw [hsupp y hy, mul_zero])]
  have hg_int : Integrable (fun y ↦ (SignType.sign (z - y) : ℝ) * m_ν y) :=
    (integrable_of_continuous_supp_Ioo hm hsupp).norm.mono'
      ((measurable_signReal.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
        hm.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (abs_signReal_le_one _))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg_int.intervalIntegrable (a := -M) (b := z)) (hg_int.intervalIntegrable (a := z) (b := M))]
  have hL : ∫ y in (-M)..z, (SignType.sign (z - y) : ℝ) * m_ν y = ∫ y in (-M)..z, m_ν y := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton z)] with y hy_ne hy_mem
    rw [uIoc_of_le hz.1] at hy_mem
    rw [_root_.sign_pos (sub_pos.mpr (lt_of_le_of_ne hy_mem.2 hy_ne)), SignType.coe_one, one_mul]
  have hR : ∫ y in z..M, (SignType.sign (z - y) : ℝ) * m_ν y = -∫ y in z..M, m_ν y := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with y hy_mem
    rw [uIoc_of_le hz.2] at hy_mem
    rw [_root_.sign_neg (sub_neg.mpr hy_mem.1), SignType.coe_neg_one, neg_one_mul]
  rw [hL, hR]; ring

/-- Derivative of `greenPotentialV m_ν`: `v_{ν,x}(x) = -2 m_ν(x)` everywhere on `ℝ`. -/
theorem hasDerivAt_greenPotentialV {m_ν : ℝ → ℝ} {R : ℝ}
    (hm : Continuous m_ν) (hsupp : ∀ y ∉ Ioo (-R) R, m_ν y = 0) (x : ℝ) :
    HasDerivAt (greenPotentialV m_ν) (-2 * m_ν x) x := by
  set M : ℝ := max |x| R + 1
  have hRM : R < M := by linarith [le_max_right |x| R]
  have hxM : x ∈ Ioo (-M) M := abs_lt.mp (by linarith [le_max_left |x| R])
  have hev : greenPotentialV m_ν =ᶠ[𝓝 x]
      fun w ↦ (∫ y in w..M, m_ν y) - (∫ y in (-M)..w, m_ν y) :=
    eventually_of_mem (Ioo_mem_nhds hxM.1 hxM.2)
      fun w hw ↦ greenPotentialV_eq_split hRM hm hsupp (Ioo_subset_Icc_self hw)
  have h1 := intervalIntegral.integral_hasDerivAt_left (hm.intervalIntegrable x M)
    (hm.stronglyMeasurableAtFilter _ _) hm.continuousAt
  have h2 := intervalIntegral.integral_hasDerivAt_right (hm.intervalIntegrable (-M) x)
    (hm.stronglyMeasurableAtFilter _ _) hm.continuousAt
  refine ((h1.sub h2).congr_of_eventuallyEq hev).congr_deriv ?_
  ring

/-- Derivative equality `deriv (greenPotentialV m_ν) x = -2 * m_ν x` everywhere on `ℝ`. -/
theorem greenPotentialV_deriv {m_ν : ℝ → ℝ} {R : ℝ}
    (hm : Continuous m_ν) (hsupp : ∀ y ∉ Ioo (-R) R, m_ν y = 0) (x : ℝ) :
    deriv (greenPotentialV m_ν) x = -2 * m_ν x :=
  (hasDerivAt_greenPotentialV hm hsupp x).deriv

/-- Left-tail formula for `greenPotentialU`: for `x ≤ -R`,
`u(x) = u_- * exp(2 x)` where `u_- = -(1/2) ∫ exp(-2 y) m₁(y) dy`. -/
theorem greenPotentialU_tail_left {m₁ : ℝ → ℝ} {R x : ℝ}
    (hsupp : ∀ y ∉ Ioo (-R) R, m₁ y = 0) (hx : x ≤ -R) :
    greenPotentialU m₁ x =
      (-(1 / 2 : ℝ) * ∫ y, Real.exp (-2 * y) * m₁ y) * Real.exp (2 * x) := by
  rw [greenPotentialU]
  conv_rhs =>
    rw [mul_assoc, mul_comm (∫ y, _), ← integral_const_mul (Real.exp (2 * x))]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  by_cases hy : y ∈ Ioo (-R) R
  · rw [abs_of_nonpos (by linarith [hy.1]), ← mul_assoc, ← Real.exp_add]; ring_nf
  · simp [hsupp y hy]

/-- Right-tail formula for `greenPotentialU`: for `x ≥ R`,
`u(x) = u_+ * exp(-2 x)` where `u_+ = -(1/2) ∫ exp(2 y) m₁(y) dy`. -/
theorem greenPotentialU_tail_right {m₁ : ℝ → ℝ} {R x : ℝ}
    (hsupp : ∀ y ∉ Ioo (-R) R, m₁ y = 0) (hx : R ≤ x) :
    greenPotentialU m₁ x =
      (-(1 / 2 : ℝ) * ∫ y, Real.exp (2 * y) * m₁ y) * Real.exp (-2 * x) := by
  rw [greenPotentialU]
  conv_rhs =>
    rw [mul_assoc, mul_comm (∫ y, _), ← integral_const_mul (Real.exp (-2 * x))]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  by_cases hy : y ∈ Ioo (-R) R
  · rw [abs_of_nonneg (by linarith [hy.2]), ← mul_assoc, ← Real.exp_add]; ring_nf
  · simp [hsupp y hy]

/-- Left-tail formula for `greenPotentialV`: for `x ≤ -R`, `v_ν(x) = ∫ y in (-R)..R, m_ν y`. -/
theorem greenPotentialV_tail_left {m_ν : ℝ → ℝ} {R x : ℝ}
    (hR : 0 < R) (hsupp : ∀ y ∉ Ioo (-R) R, m_ν y = 0) (hx : x ≤ -R) :
    greenPotentialV m_ν x = ∫ y in (-R)..R, m_ν y := by
  have heq : ∫ y, (SignType.sign (x - y) : ℝ) * m_ν y = -∫ y, m_ν y := by
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ Ioo (-R) R
    · rw [_root_.sign_neg (by linarith [hy.1]), SignType.coe_neg_one, neg_one_mul]
    · simp [hsupp y hy]
  rw [greenPotentialV, heq, neg_neg, integral_eq_intervalIntegral_Ioo hR hsupp]

/-- Right-tail formula for `greenPotentialV`: for `x ≥ R`,
`v_ν(x) = -∫ y in (-R)..R, m_ν y`. -/
theorem greenPotentialV_tail_right {m_ν : ℝ → ℝ} {R x : ℝ}
    (hR : 0 < R) (hsupp : ∀ y ∉ Ioo (-R) R, m_ν y = 0) (hx : R ≤ x) :
    greenPotentialV m_ν x = -∫ y in (-R)..R, m_ν y := by
  have heq : ∫ y, (SignType.sign (x - y) : ℝ) * m_ν y = ∫ y, m_ν y := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ Ioo (-R) R
    · rw [_root_.sign_pos (by linarith [hy.2]), SignType.coe_one, one_mul]
    · simp [hsupp y hy]
  rw [greenPotentialV, heq, integral_eq_intervalIntegral_Ioo hR hsupp]

/-- Asymptotic decay `u(x) → 0` as `x → +∞`. -/
theorem tendsto_greenPotentialU_atTop {m₁ : ℝ → ℝ} {R : ℝ}
    (hsupp : ∀ y ∉ Ioo (-R) R, m₁ y = 0) :
    Tendsto (greenPotentialU m₁) atTop (𝓝 0) := by
  set uPlus : ℝ := -(1 / 2 : ℝ) * ∫ y, Real.exp (2 * y) * m₁ y
  have hlim : Tendsto (fun x : ℝ ↦ uPlus * Real.exp (-2 * x)) atTop (𝓝 (uPlus * 0)) :=
    tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num)))
  rw [mul_zero] at hlim
  exact hlim.congr' (eventually_of_mem (Ici_mem_atTop R)
    fun x hx ↦ (greenPotentialU_tail_right hsupp hx).symm)

/-- Asymptotic decay `u(x) → 0` as `x → -∞`. -/
theorem tendsto_greenPotentialU_atBot {m₁ : ℝ → ℝ} {R : ℝ}
    (hsupp : ∀ y ∉ Ioo (-R) R, m₁ y = 0) :
    Tendsto (greenPotentialU m₁) atBot (𝓝 0) := by
  set uMinus : ℝ := -(1 / 2 : ℝ) * ∫ y, Real.exp (-2 * y) * m₁ y
  have hlim : Tendsto (fun x : ℝ ↦ uMinus * Real.exp (2 * x)) atBot (𝓝 (uMinus * 0)) :=
    tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by norm_num)))
  rw [mul_zero] at hlim
  exact hlim.congr' (eventually_of_mem (Iic_mem_atBot (-R))
    fun x hx ↦ (greenPotentialU_tail_left hsupp hx).symm)

/-- Asymptotic decay `u_x(x) → 0` as `x → +∞`. -/
theorem tendsto_deriv_greenPotentialU_atTop {m₁ : ℝ → ℝ} {R : ℝ}
    (hm : Continuous m₁) (hsupp : ∀ y ∉ Ioo (-R) R, m₁ y = 0) :
    Tendsto (deriv (greenPotentialU m₁)) atTop (𝓝 0) := by
  set c : ℝ := ∫ y, Real.exp (2 * y) * m₁ y
  have hlim : Tendsto (fun x : ℝ ↦ c * Real.exp (-2 * x)) atTop (𝓝 (c * 0)) :=
    tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num)))
  rw [mul_zero] at hlim
  refine hlim.congr' (eventually_of_mem (Ioi_mem_atTop R) fun x (hx : R < x) ↦ ?_)
  rw [(hasDerivAt_greenPotentialU hm hsupp x).deriv, mul_comm c, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  by_cases hy : y ∈ Ioo (-R) R
  · have hxy : 0 < x - y := by linarith [hy.2]
    rw [_root_.sign_pos hxy, SignType.coe_one, one_mul, abs_of_nonneg hxy.le,
      ← mul_assoc, ← Real.exp_add]; ring_nf
  · simp [hsupp y hy]

/-- Asymptotic decay `u_x(x) → 0` as `x → -∞`. -/
theorem tendsto_deriv_greenPotentialU_atBot {m₁ : ℝ → ℝ} {R : ℝ}
    (hm : Continuous m₁) (hsupp : ∀ y ∉ Ioo (-R) R, m₁ y = 0) :
    Tendsto (deriv (greenPotentialU m₁)) atBot (𝓝 0) := by
  set c : ℝ := ∫ y, Real.exp (-2 * y) * m₁ y
  have hlim : Tendsto (fun x : ℝ ↦ -c * Real.exp (2 * x)) atBot (𝓝 (-c * 0)) :=
    tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by norm_num)))
  rw [mul_zero] at hlim
  refine hlim.congr' (eventually_of_mem (Iio_mem_atBot (-R)) fun x (hx : x < -R) ↦ ?_)
  rw [(hasDerivAt_greenPotentialU hm hsupp x).deriv, neg_mul, mul_comm c, ← integral_const_mul,
    ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  by_cases hy : y ∈ Ioo (-R) R
  · have hxy : x - y < 0 := by linarith [hy.1]
    rw [_root_.sign_neg hxy, SignType.coe_neg_one, neg_one_mul, abs_of_nonpos hxy.le,
      ← mul_assoc, ← Real.exp_add]; ring_nf
  · simp [hsupp y hy]

/-- Asymptotic limit `v_ν(x) → -∫ m_ν` as `x → +∞`. -/
theorem tendsto_greenPotentialV_atTop {m_ν : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hsupp : ∀ y ∉ Ioo (-R) R, m_ν y = 0) :
    Tendsto (greenPotentialV m_ν) atTop (𝓝 (-∫ y, m_ν y)) :=
  tendsto_const_nhds.congr' (eventually_of_mem (Ici_mem_atTop R) fun x hx ↦ by
    rw [greenPotentialV_tail_right hR hsupp hx, ← integral_eq_intervalIntegral_Ioo hR hsupp])

/-- Asymptotic limit `v_ν(x) → ∫ m_ν` as `x → -∞`. -/
theorem tendsto_greenPotentialV_atBot {m_ν : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hsupp : ∀ y ∉ Ioo (-R) R, m_ν y = 0) :
    Tendsto (greenPotentialV m_ν) atBot (𝓝 (∫ y, m_ν y)) :=
  tendsto_const_nhds.congr' (eventually_of_mem (Iic_mem_atBot (-R)) fun x hx ↦ by
    rw [greenPotentialV_tail_left hR hsupp hx, ← integral_eq_intervalIntegral_Ioo hR hsupp])

lemma integrable_greenPotentialU_mul_greenPotentialV {m₁ m_ν : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hm₁ : Continuous m₁) (hsupp₁ : ∀ y ∉ Ioo (-R) R, m₁ y = 0)
    (hm_ν : Continuous m_ν) (hsupp_ν : ∀ y ∉ Ioo (-R) R, m_ν y = 0) :
    Integrable (fun x ↦ greenPotentialU m₁ x * greenPotentialV m_ν x) := by
  set u := greenPotentialU m₁
  set v_ν := greenPotentialV m_ν
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_greenPotentialU hm₁ hsupp₁ x).continuousAt
  have hv_cont : Continuous v_ν := continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_greenPotentialV hm_ν hsupp_ν x).continuousAt
  set uPlus : ℝ := -(1 / 2 : ℝ) * ∫ y, Real.exp (2 * y) * m₁ y
  set uMinus : ℝ := -(1 / 2 : ℝ) * ∫ y, Real.exp (-2 * y) * m₁ y
  set c_ν : ℝ := ∫ y in (-R)..R, m_ν y
  have hIoi : IntegrableOn (fun x ↦ u x * v_ν x) (Ioi R) :=
    IntegrableOn.congr_fun
      ((exp_neg_integrableOn_Ioi R (b := 2) (by norm_num)).const_mul (-uPlus * c_ν))
      (fun x (hx : R < x) ↦ by
        change (-uPlus * c_ν) * Real.exp (-2 * x) = greenPotentialU m₁ x * greenPotentialV m_ν x
        rw [greenPotentialU_tail_right hsupp₁ hx.le, greenPotentialV_tail_right hR hsupp_ν hx.le]
        ring)
      measurableSet_Ioi
  have hIic : IntegrableOn (fun x ↦ u x * v_ν x) (Iic (-R)) := by
    have hexp_iic : IntegrableOn (fun x : ℝ ↦ Real.exp (2 * x)) (Iic (-R)) :=
      IntegrableOn.congr_fun
        ((exp_neg_integrableOn_Ioi R (b := 2) (by norm_num)).comp_neg.congr_set_ae
          (by rw [Set.neg_Ioi]; exact Iio_ae_eq_Iic.symm))
        (fun x _ ↦ by simp [mul_comm]) measurableSet_Iic
    exact IntegrableOn.congr_fun (hexp_iic.const_mul (uMinus * c_ν))
      (fun x (hx : x ≤ -R) ↦ by
        change (uMinus * c_ν) * Real.exp (2 * x) = greenPotentialU m₁ x * greenPotentialV m_ν x
        rw [greenPotentialU_tail_left hsupp₁ hx, greenPotentialV_tail_left hR hsupp_ν hx]; ring)
      measurableSet_Iic
  have hIoc : IntegrableOn (fun x ↦ u x * v_ν x) (Ioc (-R) R) :=
    (hu_cont.mul hv_cont).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← integrableOn_univ, ← union_compl_self (Iic (-R)), integrableOn_union]
  refine ⟨hIic, ?_⟩
  have hcompl : (Iic (-R))ᶜ = Ioc (-R) R ∪ Ioi R := by
    ext x
    simp only [mem_compl_iff, mem_Iic, not_le, mem_union, mem_Ioc, mem_Ioi]
    constructor
    · intro hx
      by_cases h2 : x ≤ R
      · exact Or.inl ⟨hx, h2⟩
      · exact Or.inr (lt_of_not_ge h2)
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · linarith
  rw [hcompl, integrableOn_union]
  exact ⟨hIoc, hIoi⟩

/-! ### Orthogonal Complement Projection `P_V` and Vector Green Potential `v(x) ∈ V` -/

/-- Orthogonal projection `P_V` onto the subspace `V = (ℝ e₁)⊥` in an orthonormal frame `F`. -/
noncomputable def projOrthCompl {W : Type*} [AddCommGroup W] [Module ℝ W]
    {B : LinearMap.BilinForm ℝ W} {d : ℕ}
    (F : CliffordOrthonormalFrame B d) (i₁ : Fin d) (w : W) : W :=
  w - (F.basis.repr w i₁) • F.basis i₁

lemma projOrthCompl_def {W : Type*} [AddCommGroup W] [Module ℝ W]
    {B : LinearMap.BilinForm ℝ W} {d : ℕ}
    (F : CliffordOrthonormalFrame B d) (i₁ : Fin d) (w : W) :
    projOrthCompl F i₁ w = w - (F.basis.repr w i₁) • F.basis i₁ :=
  rfl

/-- The projection `projOrthCompl F i₁ w` is orthogonal to `F.basis i₁`. -/
@[simp]
lemma bilin_projOrthCompl_self {W : Type*} [AddCommGroup W] [Module ℝ W]
    {B : LinearMap.BilinForm ℝ W} {d : ℕ}
    (F : CliffordOrthonormalFrame B d) (i₁ : Fin d) (w : W) :
    B (projOrthCompl F i₁ w) (F.basis i₁) = 0 := by
  rw [projOrthCompl, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    F.repr_eq_sign_mul_bilin, F.bilin_basis, ite_eq_left rfl, mul_right_comm,
    F.sign_sq, one_mul, sub_self]

/-- In `CliffordAlgebra B.toQuadraticMap`, `e₁` anticommutes with any vector in
`projOrthCompl F i₁`. -/
lemma clifford_ι_e1_mul_projOrthCompl {W : Type*} [AddCommGroup W] [Module ℝ W]
    {B : LinearMap.BilinForm ℝ W} {d : ℕ}
    (F : CliffordOrthonormalFrame B d) (i₁ : Fin d) (w : W) :
    CliffordAlgebra.ι B.toQuadraticMap (F.basis i₁) *
        CliffordAlgebra.ι B.toQuadraticMap (projOrthCompl F i₁ w) =
      -(CliffordAlgebra.ι B.toQuadraticMap (projOrthCompl F i₁ w) *
        CliffordAlgebra.ι B.toQuadraticMap (F.basis i₁)) := by
  have h := CliffordOrthonormalFrame.clifford_ι_mul_add F.isSymm (F.basis i₁)
    (projOrthCompl F i₁ w)
  rw [F.isSymm.eq (F.basis i₁) (projOrthCompl F i₁ w), bilin_projOrthCompl_self,
    mul_zero, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Green's vector potential `v(x) ∈ V ⊂ W` solving `v_x = -2 P_V M`. -/
noncomputable def greenFieldV {W : Type*} [AddCommGroup W] [Module ℝ W]
    {B : LinearMap.BilinForm ℝ W} {d : ℕ}
    (F : CliffordOrthonormalFrame B d) (i₁ : Fin d) (M : ℝ → W) (x : ℝ) : W :=
  ∑ ν : Fin d, if ν = i₁ then (0 : ℝ) • F.basis ν else
    (greenPotentialV (fun y ↦ F.basis.repr (M y) ν) x) • F.basis ν

private lemma finsupp_sum_apply_fin {d : ℕ} (s : Finset (Fin d))
    (f : Fin d → (Fin d →₀ ℝ)) (j : Fin d) :
    (∑ ν ∈ s, f ν) j = ∑ ν ∈ s, f ν j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, Finsupp.add_apply, ih]

lemma repr_greenFieldV_self {W : Type*} [AddCommGroup W] [Module ℝ W]
    {B : LinearMap.BilinForm ℝ W} {d : ℕ}
    (F : CliffordOrthonormalFrame B d) (i₁ : Fin d) (M : ℝ → W) (x : ℝ) :
    F.basis.repr (greenFieldV F i₁ M x) i₁ = 0 := by
  rw [greenFieldV, map_sum, finsupp_sum_apply_fin]
  refine Finset.sum_eq_zero fun ν _ ↦ ?_
  by_cases h : ν = i₁
  · subst h; rw [ite_eq_left rfl, zero_smul, map_zero, Finsupp.zero_apply]
  · rw [ite_eq_right h, map_smul, Finsupp.smul_apply, smul_eq_mul, F.basis.repr_self,
      Finsupp.single_eq_of_ne (Ne.symm h), mul_zero]

lemma repr_greenFieldV_ne {W : Type*} [AddCommGroup W] [Module ℝ W]
    {B : LinearMap.BilinForm ℝ W} {d : ℕ}
    (F : CliffordOrthonormalFrame B d) {i₁ ν : Fin d} (hν : ν ≠ i₁) (M : ℝ → W) (x : ℝ) :
    F.basis.repr (greenFieldV F i₁ M x) ν =
      greenPotentialV (fun y ↦ F.basis.repr (M y) ν) x := by
  rw [greenFieldV, map_sum, finsupp_sum_apply_fin]
  rw [Finset.sum_eq_single ν]
  · rw [ite_eq_right hν, map_smul, Finsupp.smul_apply, smul_eq_mul, F.basis.repr_self,
      Finsupp.single_eq_same, mul_one]
  · intro μ _ hμν
    by_cases hμ : μ = i₁
    · rw [ite_eq_left hμ, zero_smul, map_zero, Finsupp.zero_apply]
    · rw [ite_eq_right hμ, map_smul, Finsupp.smul_apply, smul_eq_mul, F.basis.repr_self,
        Finsupp.single_eq_of_ne hμν.symm, mul_zero]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ ν))

/-- `greenFieldV F i₁ M x` is orthogonal to `F.basis i₁`. -/
@[simp]
lemma bilin_greenFieldV_self {W : Type*} [AddCommGroup W] [Module ℝ W]
    {B : LinearMap.BilinForm ℝ W} {d : ℕ}
    (F : CliffordOrthonormalFrame B d) (i₁ : Fin d) (M : ℝ → W) (x : ℝ) :
    B (greenFieldV F i₁ M x) (F.basis i₁) = 0 := by
  rw [F.bilin_eq_sum]
  refine Finset.sum_eq_zero fun ν _ ↦ ?_
  by_cases h : ν = i₁
  · subst h; rw [repr_greenFieldV_self, zero_mul, mul_zero]
  · rw [F.basis.repr_self, Finsupp.single_eq_of_ne h, mul_zero, mul_zero]

private lemma integral_finset_sum_vec {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ι : Type*} (s : Finset ι) (f : ι → ℝ → W)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    ∫ y, ∑ i ∈ s, f i y = ∑ i ∈ s, ∫ y, f i y := by
  classical
  have hint : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i)) →
      Integrable (fun y ↦ ∑ i ∈ t, f i y) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert a t ha ih =>
      intro ht
      simp_rw [Finset.sum_insert ha]
      exact (ht a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (hint s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Left-tail identity for `greenFieldV` when `M` is supported in `(-R, R)`:
for `x ≤ -R`, `greenFieldV F i₁ M x = ∫ y, projOrthCompl F i₁ (M y) dy`. -/
theorem greenFieldV_tail_left {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {B : LinearMap.BilinForm ℝ W} {d : ℕ}
    (F : CliffordOrthonormalFrame B d) (i₁ : Fin d) {M : ℝ → W} {R x : ℝ}
    (hR : 0 < R) (hM_cont : Continuous M) (hsupp : ∀ y ∉ Ioo (-R) R, M y = 0)
    (hx : x ≤ -R) :
    greenFieldV F i₁ M x = ∫ y, projOrthCompl F i₁ (M y) := by
  have hcoord_cont : ∀ ν : Fin d, Continuous (fun y ↦ F.basis.repr (M y) ν) := fun ν ↦
    (F.basis.coord ν).continuous_of_finiteDimensional.comp hM_cont
  have hcoord_supp : ∀ ν : Fin d, ∀ y ∉ Ioo (-R) R, F.basis.repr (M y) ν = 0 :=
    fun ν y hy ↦ by rw [hsupp y hy, map_zero]; rfl
  have hcoord_int : ∀ ν : Fin d, Integrable (fun y ↦ F.basis.repr (M y) ν) := fun ν ↦
    integrable_of_continuous_supp_Ioo (hcoord_cont ν) (hcoord_supp ν)
  have hproj_eq : ∀ y : ℝ, projOrthCompl F i₁ (M y) =
      ∑ ν : Fin d, (if ν = i₁ then (0 : ℝ) else F.basis.repr (M y) ν) • F.basis ν := by
    intro y
    rw [projOrthCompl]
    have hsingle : (F.basis.repr (M y) i₁) • F.basis i₁ =
        ∑ ν : Fin d, (if ν = i₁ then F.basis.repr (M y) i₁ else 0) • F.basis ν := by
      simp [ite_smul]
    rw [hsingle]
    conv_lhs => arg 1; rw [← Module.Basis.sum_repr F.basis (M y)]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    by_cases hν : ν = i₁
    · subst hν; simp
    · simp [ite_eq_right hν]
  have hint_term : ∀ ν ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun y ↦ (if ν = i₁ then (0 : ℝ) else F.basis.repr (M y) ν) • F.basis ν) := by
    intro ν _
    by_cases hν : ν = i₁
    · simp [hν]
    · simp only [ite_eq_right hν]
      exact (hcoord_int ν).smul_const (F.basis ν)
  simp_rw [hproj_eq]
  rw [integral_finset_sum_vec _ _ hint_term]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [integral_smul_const]
  by_cases hν : ν = i₁
  · subst hν; simp
  · simp only [ite_eq_right hν]
    rw [greenPotentialV_tail_left hR (hcoord_supp ν) hx,
      integral_eq_intervalIntegral_Ioo hR (hcoord_supp ν)]

/-- Right-tail identity for `greenFieldV` when `M` is supported in `(-R, R)`:
for `R ≤ x`, `greenFieldV F i₁ M x = -∫ y, projOrthCompl F i₁ (M y) dy`. -/
theorem greenFieldV_tail_right {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {B : LinearMap.BilinForm ℝ W} {d : ℕ}
    (F : CliffordOrthonormalFrame B d) (i₁ : Fin d) {M : ℝ → W} {R x : ℝ}
    (hR : 0 < R) (hM_cont : Continuous M) (hsupp : ∀ y ∉ Ioo (-R) R, M y = 0)
    (hx : R ≤ x) :
    greenFieldV F i₁ M x = -∫ y, projOrthCompl F i₁ (M y) := by
  have hcoord_cont : ∀ ν : Fin d, Continuous (fun y ↦ F.basis.repr (M y) ν) := fun ν ↦
    (F.basis.coord ν).continuous_of_finiteDimensional.comp hM_cont
  have hcoord_supp : ∀ ν : Fin d, ∀ y ∉ Ioo (-R) R, F.basis.repr (M y) ν = 0 :=
    fun ν y hy ↦ by rw [hsupp y hy, map_zero]; rfl
  have hcoord_int : ∀ ν : Fin d, Integrable (fun y ↦ F.basis.repr (M y) ν) := fun ν ↦
    integrable_of_continuous_supp_Ioo (hcoord_cont ν) (hcoord_supp ν)
  have hproj_eq : ∀ y : ℝ, projOrthCompl F i₁ (M y) =
      ∑ ν : Fin d, (if ν = i₁ then (0 : ℝ) else F.basis.repr (M y) ν) • F.basis ν := by
    intro y
    rw [projOrthCompl]
    have hsingle : (F.basis.repr (M y) i₁) • F.basis i₁ =
        ∑ ν : Fin d, (if ν = i₁ then F.basis.repr (M y) i₁ else 0) • F.basis ν := by
      simp [ite_smul]
    rw [hsingle]
    conv_lhs => arg 1; rw [← Module.Basis.sum_repr F.basis (M y)]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    by_cases hν : ν = i₁
    · subst hν; simp
    · simp [ite_eq_right hν]
  have hint_term : ∀ ν ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun y ↦ (if ν = i₁ then (0 : ℝ) else F.basis.repr (M y) ν) • F.basis ν) := by
    intro ν _
    by_cases hν : ν = i₁
    · simp [hν]
    · simp only [ite_eq_right hν]
      exact (hcoord_int ν).smul_const (F.basis ν)
  simp_rw [hproj_eq]
  rw [integral_finset_sum_vec _ _ hint_term, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [integral_smul_const, ← neg_smul]
  by_cases hν : ν = i₁
  · subst hν; simp
  · simp only [ite_eq_right hν]
    rw [greenPotentialV_tail_right hR (hcoord_supp ν) hx,
      integral_eq_intervalIntegral_Ioo hR (hcoord_supp ν)]

/-- Left-tail formulas for `b(x) = u(x) • 1 + λ⁻¹ • e₁` and
`(1 / 2) • (a(x) - b_x(x))` in `CliffordAlgebra B.toQuadraticMap` on `x < -R` when `M` is
continuous and supported in `(-R, R)`:
`b(x) = (u_- exp(2 x)) • 1 + λ⁻¹ • e₁` and
`(1 / 2) • (a(x) - b_x(x)) = (1 / 2) • (e₁ * ι(v_-)) - (u_- exp(2 x)) • 1` where
`u_- = -(1 / 2) ∫ exp(-2 y) B(M(y), e₁) dy` and `v_- = ∫ P_V M(y) dy`. -/
theorem clifford_beam_ab_tail_left {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {B : LinearMap.BilinForm ℝ W} {d : ℕ}
    (F : CliffordOrthonormalFrame B d) (i₁ : Fin d) {M : ℝ → W} {R x : ℝ} (lam : ℝ)
    (hR : 0 < R) (hM_cont : Continuous M) (hsupp : ∀ y ∉ Ioo (-R) R, M y = 0)
    (hx : x < -R) :
    let m₁ : ℝ → ℝ := fun y ↦ B (M y) (F.basis i₁)
    let u : ℝ → ℝ := greenPotentialU m₁
    let v : ℝ → W := greenFieldV F i₁ M
    let e₁ : CliffordAlgebra B.toQuadraticMap := CliffordAlgebra.ι B.toQuadraticMap (F.basis i₁)
    let b : ℝ → CliffordAlgebra B.toQuadraticMap :=
      fun z ↦ u z • (1 : CliffordAlgebra B.toQuadraticMap) + lam⁻¹ • e₁
    let a : ℝ → CliffordAlgebra B.toQuadraticMap :=
      fun z ↦ e₁ * CliffordAlgebra.ι B.toQuadraticMap (v z)
    let u_minus : ℝ := -(1 / 2 : ℝ) * ∫ y, Real.exp (-2 * y) * m₁ y
    let v_minus : W := ∫ y, projOrthCompl F i₁ (M y)
    b x = (u_minus * Real.exp (2 * x)) • (1 : CliffordAlgebra B.toQuadraticMap) + lam⁻¹ • e₁ ∧
    (1 / 2 : ℝ) • (a x - deriv b x) =
      (1 / 2 : ℝ) • (e₁ * CliffordAlgebra.ι B.toQuadraticMap v_minus) -
        (u_minus * Real.exp (2 * x)) • (1 : CliffordAlgebra B.toQuadraticMap) := by
  intro m₁ u v e₁ b a u_minus v_minus
  have hm₁_cont : Continuous m₁ :=
    (B.flip (F.basis i₁)).continuous_of_finiteDimensional.comp hM_cont
  have hm₁_supp : ∀ y ∉ Ioo (-R) R, m₁ y = 0 := fun y hy ↦ by
    simp only [m₁, hsupp y hy, map_zero, LinearMap.zero_apply]
  have hu_tail : ∀ z ∈ Iio (-R), u z = u_minus * Real.exp (2 * z) := fun z hz ↦
    greenPotentialU_tail_left hm₁_supp (le_of_lt hz)
  have hu_deriv : HasDerivAt u (2 * u_minus * Real.exp (2 * x)) x :=
    (((hasDerivAt_id x).const_mul (2 : ℝ)).exp.const_mul u_minus).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hx) hu_tail) |>.congr_deriv
      (by simp; ring)
  have hb_deriv : HasDerivAt b
      ((2 * u_minus * Real.exp (2 * x)) • (1 : CliffordAlgebra B.toQuadraticMap)) x :=
    (hu_deriv.smul_const (1 : CliffordAlgebra B.toQuadraticMap)).add_const (lam⁻¹ • e₁)
  refine ⟨by simp [b, hu_tail x hx], ?_⟩
  rw [hb_deriv.deriv]
  have hv_tail : v x = v_minus := greenFieldV_tail_left F i₁ hR hM_cont hsupp (le_of_lt hx)
  rw [show a x = e₁ * CliffordAlgebra.ι B.toQuadraticMap v_minus by dsimp only [a]; rw [hv_tail],
    smul_sub, smul_smul]
  congr 1
  have hscalar : (1 / 2 : ℝ) * (2 * u_minus * Real.exp (2 * x)) =
      u_minus * Real.exp (2 * x) := by ring
  rw [hscalar]

/-- Right-tail formulas for `b(x) = u(x) • 1 + λ⁻¹ • e₁` and
`(1 / 2) • (a(x) - b_x(x))` in `CliffordAlgebra B.toQuadraticMap` on `R < x` when `M` is
continuous and supported in `(-R, R)`:
`b(x) = (u_+ exp(-2 x)) • 1 + λ⁻¹ • e₁` and
`(1 / 2) • (a(x) - b_x(x)) = (1 / 2) • (e₁ * ι(v_+)) + (u_+ exp(-2 x)) • 1` where
`u_+ = -(1 / 2) ∫ exp(2 y) B(M(y), e₁) dy` and `v_+ = -∫ P_V M(y) dy`. -/
theorem clifford_beam_ab_tail_right {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {B : LinearMap.BilinForm ℝ W} {d : ℕ}
    (F : CliffordOrthonormalFrame B d) (i₁ : Fin d) {M : ℝ → W} {R x : ℝ} (lam : ℝ)
    (hR : 0 < R) (hM_cont : Continuous M) (hsupp : ∀ y ∉ Ioo (-R) R, M y = 0)
    (hx : R < x) :
    let m₁ : ℝ → ℝ := fun y ↦ B (M y) (F.basis i₁)
    let u : ℝ → ℝ := greenPotentialU m₁
    let v : ℝ → W := greenFieldV F i₁ M
    let e₁ : CliffordAlgebra B.toQuadraticMap := CliffordAlgebra.ι B.toQuadraticMap (F.basis i₁)
    let b : ℝ → CliffordAlgebra B.toQuadraticMap :=
      fun z ↦ u z • (1 : CliffordAlgebra B.toQuadraticMap) + lam⁻¹ • e₁
    let a : ℝ → CliffordAlgebra B.toQuadraticMap :=
      fun z ↦ e₁ * CliffordAlgebra.ι B.toQuadraticMap (v z)
    let u_plus : ℝ := -(1 / 2 : ℝ) * ∫ y, Real.exp (2 * y) * m₁ y
    let v_plus : W := -∫ y, projOrthCompl F i₁ (M y)
    b x = (u_plus * Real.exp (-2 * x)) • (1 : CliffordAlgebra B.toQuadraticMap) + lam⁻¹ • e₁ ∧
    (1 / 2 : ℝ) • (a x - deriv b x) =
      (1 / 2 : ℝ) • (e₁ * CliffordAlgebra.ι B.toQuadraticMap v_plus) +
        (u_plus * Real.exp (-2 * x)) • (1 : CliffordAlgebra B.toQuadraticMap) := by
  intro m₁ u v e₁ b a u_plus v_plus
  have hm₁_cont : Continuous m₁ :=
    (B.flip (F.basis i₁)).continuous_of_finiteDimensional.comp hM_cont
  have hm₁_supp : ∀ y ∉ Ioo (-R) R, m₁ y = 0 := fun y hy ↦ by
    simp only [m₁, hsupp y hy, map_zero, LinearMap.zero_apply]
  have hu_tail : ∀ z ∈ Ioi R, u z = u_plus * Real.exp (-2 * z) := fun z hz ↦
    greenPotentialU_tail_right hm₁_supp (le_of_lt hz)
  have hu_deriv : HasDerivAt u (-2 * u_plus * Real.exp (-2 * x)) x :=
    (((hasDerivAt_id x).const_mul (-2 : ℝ)).exp.const_mul u_plus).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) hu_tail) |>.congr_deriv
      (by simp; ring)
  have hb_deriv : HasDerivAt b
      ((-2 * u_plus * Real.exp (-2 * x)) • (1 : CliffordAlgebra B.toQuadraticMap)) x :=
    (hu_deriv.smul_const (1 : CliffordAlgebra B.toQuadraticMap)).add_const (lam⁻¹ • e₁)
  refine ⟨by simp [b, hu_tail x hx], ?_⟩
  rw [hb_deriv.deriv]
  have hv_tail : v x = v_plus := greenFieldV_tail_right F i₁ hR hM_cont hsupp (le_of_lt hx)
  rw [show a x = e₁ * CliffordAlgebra.ι B.toQuadraticMap v_plus by dsimp only [a]; rw [hv_tail],
    sub_eq_add_neg, smul_add, ← neg_smul, smul_smul]
  congr 1
  have hscalar : (1 / 2 : ℝ) * -(-2 * u_plus * Real.exp (-2 * x)) =
      u_plus * Real.exp (-2 * x) := by ring
  rw [hscalar]

end Papers.arxiv_2509_14639
