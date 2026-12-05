module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián López-Gómez, Eduardo
   Muñoz-Hernández, Fabio Zanolin, "Global multiplicity results in a Moore–Nehari type problem
   with a spectral parameter", arXiv:2505.00431, https://arxiv.org/abs/2505.00431, DOI:
   https://doi.org/10.1016/j.jde.2025.113628. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00431.Solutions

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.Order.ProjIcc

/-!
# Bifurcation Solution Closures, Connected Components, and Linear Shadow Rigidity

Defines the positive and symmetric positive solution closures and connected components
`posSolComponent` ($\mathscr{C}_h^+$) and `symmPosSolComponent` ($\mathscr{C}_{h,s}^+$) in
$\mathbb{R} \times \mathcal{C}([0, 1]; \mathbb{R})$, proves linear Dirichlet rigidity at
$\lambda = \pi^2$ (`eq_sin_of_linear_dirichletGreen01`), and characterizes the limiting linear
shadow solutions at $h = 1$ (`isPosMooreNehariSolC0_one_iff`).

## Main declarations

* `Papers.arxiv_2505_00431.eq_sin_of_linear_dirichletGreen01`: normalized nonnegative solutions
  of $u = \mathcal{K}(\pi^2 u)$ equal $\sin(\pi x)$.
* `Papers.arxiv_2505_00431.posSolClosure`, `Papers.arxiv_2505_00431.symmPosSolClosure`,
  `Papers.arxiv_2505_00431.posSolComponent`, `Papers.arxiv_2505_00431.symmPosSolComponent`.
* `Papers.arxiv_2505_00431.isPosMooreNehariSolC0_one_iff`,
  `Papers.arxiv_2505_00431.exists_isPosMooreNehariSol_witnesses`.

## Source correspondence

Source: `LGMHZ_25.tex` (`arXiv:2505.00431`):
- `\label{sec1}`, `\label{ii.26}`: `posSolComponent`, `symmPosSolComponent`.
- `\label{1.6}`, Section 3 (`\mathscr{C}_1^+`): `eq_sin_of_linear_dirichletGreen01`,
  `isPosMooreNehariSolC0_one_iff`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2505_00431

/-- **Linear Dirichlet rigidity at `λ = π²`**: if `ψ ∈ C([0, 1])` satisfies
`sup_{x ∈ [0, 1]} ψ(x) = 1` (attained in `[0, 1]`), and `ψ = dirichletGreen01 (π² ψ)` on
`[0, 1]`, then `ψ(x) = sin (π x)` for all `x ∈ [0, 1]`. -/
theorem eq_sin_of_linear_dirichletGreen01 {ψ : ℝ → ℝ} (hψ_c : ContinuousOn ψ (Set.Icc 0 1))
    (hψ_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, ψ x ≤ 1)
    (hψ_one : ∃ x ∈ Set.Icc (0 : ℝ) 1, ψ x = 1)
    (hψ_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ψ x = dirichletGreen01 (fun y ↦ Real.pi ^ 2 * ψ y) x) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ψ x = Real.sin (Real.pi * x) := by
  have h_int : IntervalIntegrable (fun y ↦ Real.pi ^ 2 * ψ y) volume 0 1 :=
    ((continuousOn_const.mul hψ_c).mono (by simp)).intervalIntegrable
  have hψ_c1 : ContDiffOn ℝ 1 ψ (Set.Icc 0 1) :=
    (contDiffOn_one_dirichletGreen01 h_int).congr hψ_eq
  have hψ_deriv_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      derivWithin ψ (Set.Icc 0 1) x =
        -(∫ y in (0 : ℝ)..x, Real.pi ^ 2 * ψ y) -
          ∫ y in (0 : ℝ)..1, (y - 1) * (Real.pi ^ 2 * ψ y) := fun x hx ↦ by
    rw [derivWithin_congr hψ_eq (hψ_eq x hx), derivWithin_dirichletGreen01 h_int hx]
  have hψ_ode : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (derivWithin ψ (Set.Icc 0 1)) (-(Real.pi ^ 2 * ψ x)) (Set.Icc 0 1) x := by
    intro x hx
    obtain ⟨g, hg, hgeq⟩ := ContinuousOn.exists_continuous_eqOn_Icc (continuousOn_const.mul hψ_c)
    have hgw := (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).hasDerivWithinAt
      (s := Set.Icc 0 1)
    rw [hgeq hx] at hgw
    have hprim : HasDerivWithinAt (fun z ↦ -(∫ y in (0 : ℝ)..z, Real.pi ^ 2 * ψ y) -
        ∫ y in (0 : ℝ)..1, (y - 1) * (Real.pi ^ 2 * ψ y))
        (-(Real.pi ^ 2 * ψ x)) (Set.Icc 0 1) x := by
      have hsub_c := (hgw.neg.sub_const (∫ y in (0 : ℝ)..1, (y - 1) * (Real.pi ^ 2 * ψ y)))
      refine hsub_c.congr_of_eventuallyEq_of_mem ?_ hx
      filter_upwards [self_mem_nhdsWithin] with z hz
      congr 1
      exact congrArg Neg.neg (intervalIntegral.integral_congr
        (hgeq.symm.mono (uIcc_of_le hz.1 ▸ Icc_subset_Icc_right hz.2)))
    exact hprim.congr (fun z hz ↦ hψ_deriv_eq z hz) (hψ_deriv_eq x hx)
  let c : ℝ := derivWithin ψ (Set.Icc 0 1) 0 / Real.pi
  let w : ℝ → ℝ := fun x ↦ ψ x - c * Real.sin (Real.pi * x)
  let v : ℝ → ℝ := derivWithin ψ (Set.Icc 0 1)
  have hw0 : w 0 = 0 := by
    have h0 : ψ 0 = 0 := by rw [hψ_eq 0 zero_mem_Icc01, dirichletGreen01_at_zero]
    simp [w, h0]
  have hw_d0 : derivWithin w (Set.Icc 0 1) 0 = 0 := by
    have hd_sin : HasDerivWithinAt (fun x ↦ c * Real.sin (Real.pi * x))
        (c * Real.pi * Real.cos (Real.pi * 0)) (Set.Icc 0 1) 0 := by
      have h := ((Real.hasDerivAt_sin (Real.pi * 0)).comp 0
        ((hasDerivAt_id 0).const_mul Real.pi)).const_mul c
      refine h.congr_deriv ?_ |>.hasDerivWithinAt
      simp
    have hd_ψ := ((hψ_c1.differentiableOn one_ne_zero) 0 zero_mem_Icc01).hasDerivWithinAt
    have hd_w := hd_ψ.sub hd_sin
    have hd_w' : HasDerivWithinAt w
        (derivWithin ψ (Set.Icc 0 1) 0 - c * Real.pi * Real.cos (Real.pi * 0))
        (Set.Icc 0 1) 0 := hd_w
    rw [hd_w'.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 zero_mem_Icc01)]
    simp only [mul_zero, Real.cos_zero, mul_one, c]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]; ring
  have hw_sol : IsMooreNehariSol 2 (Real.pi ^ 2) 1 w := by
    have hw_c1 : ContDiffOn ℝ 1 w (Set.Icc 0 1) :=
      hψ_c1.sub
        (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).contDiffOn
    have hdw_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        derivWithin w (Set.Icc 0 1) x = v x - c * Real.pi * Real.cos (Real.pi * x) := by
      intro x hx
      have hd_ψ := ((hψ_c1.differentiableOn one_ne_zero) x hx).hasDerivWithinAt
      have hd_sin : HasDerivWithinAt (fun t ↦ c * Real.sin (Real.pi * t))
          (c * Real.pi * Real.cos (Real.pi * x)) (Set.Icc 0 1) x :=
        (((Real.hasDerivAt_sin (Real.pi * x)).comp x
          ((hasDerivAt_id x).const_mul Real.pi)).const_mul c).congr_deriv
          (by simp; ring) |>.hasDerivWithinAt
      exact (hd_ψ.sub hd_sin).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
    have hdw_deriv : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (derivWithin w (Set.Icc 0 1)) (-(Real.pi ^ 2 * w x)) (Set.Icc 0 1) x := by
      intro x hx
      have h_cos : HasDerivWithinAt (fun t ↦ c * Real.pi * Real.cos (Real.pi * t))
          (-(Real.pi ^ 2 * (c * Real.sin (Real.pi * x)))) (Set.Icc 0 1) x :=
        (((Real.hasDerivAt_cos (Real.pi * x)).comp x
          ((hasDerivAt_id x).const_mul Real.pi)).const_mul (c * Real.pi)).congr_deriv
          (by simp; ring) |>.hasDerivWithinAt
      refine ((hψ_ode x hx).sub h_cos).congr_deriv (by simp [w]; ring) |>.congr
        (fun z hz ↦ hdw_eq z hz) (hdw_eq x hx)
    have hw1 : w 1 = 0 := by
      have h1 : ψ 1 = 0 := by rw [hψ_eq 1 ⟨zero_le_one, le_rfl⟩, dirichletGreen01_at_one]
      simp [w, h1]
    refine ⟨hw_c1, hw0, hw1, fun x hx ↦ ?_⟩
    have hftc : derivWithin w (Set.Icc 0 1) x - derivWithin w (Set.Icc 0 1) 0 =
        ∫ t in (0 : ℝ)..x, (-(Real.pi ^ 2 * w t)) := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
        ((ContDiffOn.continuousOn_derivWithin hw_c1 (uniqueDiffOn_Icc zero_lt_one) le_rfl).mono
          (Icc_subset_Icc_right hx.2))
        (fun t ht ↦ (hdw_deriv t ⟨ht.1.le, ht.2.le.trans hx.2⟩).hasDerivAt
          (Icc_mem_nhds ht.1 (ht.2.trans_le hx.2)))
        ((continuousOn_const.mul hw_c1.continuousOn).neg.mono
          (uIcc_of_le hx.1 ▸ Icc_subset_Icc_right hx.2)).intervalIntegrable).symm
    have heq : ∫ t in (0 : ℝ)..x, (-(Real.pi ^ 2 * w t)) =
        -∫ t in (0 : ℝ)..x,
          (Real.pi ^ 2 * w t + mooreNehariWeight 1 t * superlinearPow 2 (w t)) := by
      rw [← intervalIntegral.integral_neg]
      exact integral_mooreNehariWeight_one_add_eq hx
        (fun t ↦ Real.pi ^ 2 * w t) (fun t ↦ superlinearPow 2 (w t))
    rw [hftc, heq]
  have hw_zero := eq_zero_on_Icc_of_isMooreNehariSol_of_derivWithin_eq_zero (by norm_num) hw_sol
    zero_mem_Icc01 hw0 hw_d0
  have hψ_eq_c : ∀ x ∈ Set.Icc (0 : ℝ) 1, ψ x = c * Real.sin (Real.pi * x) := fun x hx ↦
    sub_eq_zero.mp (hw_zero x hx)
  obtain ⟨x₁, hx₁, hx₁_eq⟩ := hψ_one
  have hc_one : c = 1 := by
    have h1 := hψ_eq_c x₁ hx₁
    rw [hx₁_eq] at h1
    have h_sin_le : Real.sin (Real.pi * x₁) ≤ 1 := Real.sin_le_one _
    have h_sin_nn : 0 ≤ Real.sin (Real.pi * x₁) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx₁.1)
        (by nlinarith [Real.pi_pos, hx₁.2])
    have hc_pos : 0 < c := by
      by_contra hnc
      have hnc' : c ≤ 0 := not_lt.mp hnc
      have hmul : c * Real.sin (Real.pi * x₁) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hnc' h_sin_nn
      linarith
    have hc_le : 1 ≤ c := by nlinarith
    have hc_ge : c ≤ 1 := by
      have hhalf := hψ_eq_c (1 / 2) ⟨by norm_num, by norm_num⟩
      have hhalf_le := hψ_le (1 / 2) ⟨by norm_num, by norm_num⟩
      have hsin_half : Real.sin (Real.pi * (1 / 2)) = 1 := by
        rw [mul_one_div, Real.sin_pi_div_two]
      rw [hsin_half, mul_one] at hhalf
      linarith
    linarith
  intro x hx
  rw [hψ_eq_c x hx, hc_one, one_mul]


/-- The positive solution closure `𝒮_h^+ ⊂ ℝ × C([0, 1], ℝ)` of nontrivial positive solutions
together with the bifurcation point `(π², 0)`. -/
def posSolClosure (p h : ℝ) : Set (ℝ × C(Set.Icc (0 : ℝ) 1, ℝ)) :=
  closure { q : ℝ × C(Set.Icc (0 : ℝ) 1, ℝ) | IsPosMooreNehariSolC0 p q.1 h q.2 }

/-- The symmetric positive solution closure `𝒮_{h, s}^+ ⊂ ℝ × C([0, 1], ℝ)`. -/
def symmPosSolClosure (p h : ℝ) : Set (ℝ × C(Set.Icc (0 : ℝ) 1, ℝ)) :=
  closure { q : ℝ × C(Set.Icc (0 : ℝ) 1, ℝ) | IsSymmPosMooreNehariSolC0 p q.1 h q.2 }

/-- The connected component `𝒞_h^+` of `(π², 0)` inside the positive solution closure
`posSolClosure p h`. -/
def posSolComponent (p h : ℝ) : Set (ℝ × C(Set.Icc (0 : ℝ) 1, ℝ)) :=
  connectedComponentIn (posSolClosure p h) (Real.pi ^ 2, 0)

/-- The connected component `𝒞_{h, s}^+` of `(π², 0)` inside the symmetric positive solution
closure `symmPosSolClosure p h`. -/
def symmPosSolComponent (p h : ℝ) : Set (ℝ × C(Set.Icc (0 : ℝ) 1, ℝ)) :=
  connectedComponentIn (symmPosSolClosure p h) (Real.pi ^ 2, 0)

/-- When `h = 1`, the set of positive solutions of the linear problem `(ℒ)` is exact:
`IsPosMooreNehariSolC0 p lam 1 u ↔ lam = π² ∧ ∃ α > 0, ∀ x, u x = α * sin (π x)`. -/
theorem isPosMooreNehariSolC0_one_iff {p lam : ℝ} (hp : 1 < p)
    {u : C(Set.Icc (0 : ℝ) 1, ℝ)} :
    IsPosMooreNehariSolC0 p lam 1 u ↔
      lam = Real.pi ^ 2 ∧ ∃ α : ℝ, 0 < α ∧ ∀ x : Set.Icc (0 : ℝ) 1,
        u x = α * Real.sin (Real.pi * x.1) := by
  let uext : ℝ → ℝ := fun x ↦ u (Set.projIcc 0 1 zero_le_one x)
  have huext_eq : ∀ {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1), uext x = u ⟨x, hx⟩ := fun hx ↦ by
    simp [uext, Set.projIcc_of_mem zero_le_one hx]
  constructor
  · intro hu
    have hsol := hu.isSol
    have h_id := integral_mooreNehariWeight_wronskian_eq_zero hp.le hsol
    have hrhs_zero : ∫ x in (0 : ℝ)..1,
        mooreNehariWeight 1 x * superlinearPow p (uext x) * Real.sin (Real.pi * x) = 0 := by
      have heq :
          (fun x ↦ mooreNehariWeight 1 x * superlinearPow p (uext x) * Real.sin (Real.pi * x)) =
          fun x ↦ mooreNehariWeight 1 x * (superlinearPow p (uext x) * Real.sin (Real.pi * x)) :=
        funext fun _ ↦ by ring
      rw [heq, integral_mooreNehariWeight_one_mul_zero]
    rw [hrhs_zero] at h_id
    have hstr := (isPosMooreNehariSol_iff_strong hp).mp hu
    have h_uv_pos := integral_pos_mul_sin_pi hp hu
    have hlam : lam = Real.pi ^ 2 := by
      rcases mul_eq_zero.mp h_id with h0 | h0
      · linarith
      · change 0 < ∫ x in (0 : ℝ)..1, uext x * Real.sin (Real.pi * x) at h_uv_pos
        linarith
    refine ⟨hlam, ?_⟩
    obtain ⟨xm, hxm, hxm_max⟩ := isCompact_Icc.exists_isMaxOn ⟨1 / 2, by norm_num, by norm_num⟩
      hsol.contDiffOn.continuousOn
    let α : ℝ := uext xm
    have hα_pos : 0 < α := hxm_max ⟨by norm_num, by norm_num⟩ |>.trans_lt'
      (hstr.2.1 (1 / 2) ⟨by norm_num, by norm_num⟩)
    let ψ : ℝ → ℝ := fun x ↦ uext x / α
    have hψ_c : ContinuousOn ψ (Set.Icc 0 1) := hsol.contDiffOn.continuousOn.div_const α
    have hψ_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, ψ x ≤ 1 := fun x hx ↦
      (div_le_one hα_pos).mpr (hxm_max hx)
    have hψ_one : ∃ x ∈ Set.Icc (0 : ℝ) 1, ψ x = 1 :=
      ⟨xm, hxm, div_self hα_pos.ne'⟩
    have hsol_green := (isMooreNehariSol_iff_dirichletGreen01 hp.le).mp hsol
    have hψ_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        ψ x = dirichletGreen01 (fun y ↦ Real.pi ^ 2 * ψ y) x := by
      intro x hx
      have hux := hsol_green.2 x hx
      rw [hlam] at hux
      have hux' : uext x = dirichletGreen01 (fun y ↦ Real.pi ^ 2 * uext y) x := by
        change uext x = (∫ y in (0 : ℝ)..x, (y - x) * (Real.pi ^ 2 * uext y +
            mooreNehariWeight 1 y * superlinearPow p (uext y))) -
          x * ∫ y in (0 : ℝ)..1, (y - 1) * (Real.pi ^ 2 * uext y +
            mooreNehariWeight 1 y * superlinearPow p (uext y)) at hux
        rw [integral_mooreNehariWeight_one_zero hx,
          integral_mooreNehariWeight_one_zero ⟨zero_le_one, le_rfl⟩] at hux
        exact hux
      have hdiv : (fun y ↦ Real.pi ^ 2 * ψ y) = fun y ↦ α⁻¹ * (Real.pi ^ 2 * uext y) :=
        funext fun _ ↦ by simp [ψ]; ring
      rw [hdiv, dirichletGreen01_smul, ← hux']
      simp [ψ, div_eq_inv_mul]
    have hψ_sin := eq_sin_of_linear_dirichletGreen01 hψ_c hψ_le hψ_one hψ_eq
    refine ⟨α, hα_pos, fun x ↦ ?_⟩
    have h1 := hψ_sin x.1 x.2
    rw [← huext_eq x.2]
    change uext x.1 / α = Real.sin (Real.pi * x.1) at h1
    rw [div_eq_iff hα_pos.ne'] at h1
    linarith
  · rintro ⟨rfl, α, hα_pos, h_eq⟩
    let v : ℝ → ℝ := fun x ↦ α * Real.sin (Real.pi * x)
    have hv_cinf : ContDiff ℝ 1 v :=
      contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
    have hv_eq_uext : EqOn uext v (Set.Icc 0 1) := fun x hx ↦ by
      rw [huext_eq hx, h_eq ⟨x, hx⟩]
    have hv_sol : IsMooreNehariSol p (Real.pi ^ 2) 1 v := by
      have hdv : ∀ x, deriv v x = α * Real.pi * Real.cos (Real.pi * x) := fun x ↦ by
        have h := ((Real.hasDerivAt_sin (Real.pi * x)).comp x
          ((hasDerivAt_id x).const_mul Real.pi)).const_mul α
        change HasDerivAt v (α * (Real.cos (Real.pi * x) * (Real.pi * 1))) x at h
        rw [h.deriv]; ring
      have hddv : ∀ x, HasDerivAt (deriv v) (-(Real.pi ^ 2 * v x)) x := fun x ↦ by
        have heq : deriv v = fun t ↦ α * Real.pi * Real.cos (Real.pi * t) := funext hdv
        rw [heq]
        have h := ((Real.hasDerivAt_cos (Real.pi * x)).comp x
          ((hasDerivAt_id x).const_mul Real.pi)).const_mul (α * Real.pi)
        refine h.congr_deriv ?_
        simp only [v]; ring
      refine ⟨hv_cinf.contDiffOn, by simp [v], by simp [v], fun x hx ↦ ?_⟩
      have hdv_within : ∀ z ∈ Set.Icc (0 : ℝ) 1,
          derivWithin v (Set.Icc 0 1) z = deriv v z := fun z hz ↦
        (hv_cinf.differentiable one_ne_zero z).hasDerivAt.hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc zero_lt_one z hz)
      rw [hdv_within x hx, hdv_within 0 zero_mem_Icc01]
      have hftc : deriv v x - deriv v 0 = ∫ t in (0 : ℝ)..x, (-(Real.pi ^ 2 * v t)) := by
        refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
          (hv_cinf.continuous_deriv le_rfl).continuousOn
          (fun t _ ↦ hddv t)
          ((continuous_const.mul hv_cinf.continuous).neg.intervalIntegrable 0 x)).symm
      rw [hftc, ← intervalIntegral.integral_neg]
      exact integral_mooreNehariWeight_one_add_eq hx
        (fun t ↦ Real.pi ^ 2 * v t) (fun t ↦ superlinearPow p (v t))
    have hsol_uext : IsMooreNehariSol p (Real.pi ^ 2) 1 uext := by
      have hc1 : ContDiffOn ℝ 1 uext (Set.Icc 0 1) := hv_sol.contDiffOn.congr hv_eq_uext
      have hu0 : uext 0 = 0 := by rw [hv_eq_uext zero_mem_Icc01, hv_sol.eq_zero_left]
      have hu1 : uext 1 = 0 := by rw [hv_eq_uext ⟨zero_le_one, le_rfl⟩, hv_sol.eq_zero_right]
      refine ⟨hc1, hu0, hu1, fun x hx ↦ ?_⟩
      rw [derivWithin_congr hv_eq_uext (hv_eq_uext hx),
        derivWithin_congr hv_eq_uext (hv_eq_uext zero_mem_Icc01), hv_sol.derivWithin_sub hx]
      congr 1
      exact intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hx.1] at ht
        rw [hv_eq_uext ⟨ht.1, ht.2.trans hx.2⟩]
    refine ⟨hsol_uext, fun x hx ↦ ?_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩⟩
    · change 0 ≤ uext x
      rw [hv_eq_uext hx]
      exact mul_nonneg hα_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le hx.1) (by nlinarith [Real.pi_pos, hx.2]))
    · change 0 < uext (1 / 2)
      rw [hv_eq_uext ⟨by norm_num, by norm_num⟩]
      have hsin_pos : 0 < Real.sin (Real.pi * (1 / 2)) := by
        rw [mul_one_div, Real.sin_pi_div_two]; exact zero_lt_one
      exact mul_pos hα_pos hsin_pos

/-- Explicit `[Nontrivial]` positive and negative witnesses for `IsPosMooreNehariSol` and
`IsAsymmPosMooreNehariSol`: `α * sin (π x)` is a symmetric positive solution at `(λ, h) = (π², 1)`,
and `0` is not a positive solution. -/
theorem exists_isPosMooreNehariSol_witnesses {p : ℝ} (hp : 1 < p) :
    (∃ u : C(Set.Icc (0 : ℝ) 1, ℝ), IsSymmPosMooreNehariSolC0 p (Real.pi ^ 2) 1 u) ∧
      ¬IsPosMooreNehariSol p (Real.pi ^ 2) 1 (fun _ ↦ 0) := by
  refine ⟨⟨⟨fun x ↦ Real.sin (Real.pi * x.1),
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).comp continuous_subtype_val⟩,
      (isPosMooreNehariSolC0_one_iff hp).mpr ⟨rfl, 1, zero_lt_one, fun x ↦ by simp⟩,
      fun x hx ↦ ?_⟩, fun h0 ↦ ?_⟩
  · have h1x : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simp only [Set.projIcc_of_mem zero_le_one hx, Set.projIcc_of_mem zero_le_one h1x,
      ContinuousMap.coe_mk]
    rw [mul_sub, mul_one, Real.sin_pi_sub]
  · obtain ⟨x, _, hpos⟩ := h0.exists_pos
    linarith


end Papers.arxiv_2505_00431

end
