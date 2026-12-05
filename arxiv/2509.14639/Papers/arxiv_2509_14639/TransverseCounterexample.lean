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

public import Papers.arxiv_2509_14639.MassConservation

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Transverse Mass Non-Conservation and Remark 3.2 Counterexample (`α = 1`)

This module formalizes the transverse mass evolution calculation in Section 3, Remark 3.2
(`\eqref{eq:calM}`) of Beals and Szmigielski (`arXiv:2509.14639v1`), proving that for
transverse components `ν ≠ i₁` (`ν ≥ 2`), the time derivative of `∫ x, m_ν(x, t) dx` equals
`2 ∫ x, u(x, t) v_ν(x, t) dx` and constructing an explicit `C^∞` compactly supported
witness in `ℝ²` (`exists_transverse_mass_nonconserved`, `remark_transverse_rate_counterexample`).

## Main declarations

* `last_term_transverse_integral`, `symmOp_transverse_integral`
* `transverse_mass_nonconserved_deriv`
* `exists_transverse_mass_nonconserved`, `remark_transverse_rate_counterexample`

## Source correspondence

* Section 3, Remark 3.2 (`\eqref{eq:calM}`): `last_term_transverse_integral`,
  `symmOp_transverse_integral`, `transverse_mass_nonconserved_deriv`,
  `exists_transverse_mass_nonconserved`, `remark_transverse_rate_counterexample`.

## Formalization Notes

In `arXiv:2509.14639v1`, Section 3, Remark 3.2 (lines 714–716), the rate of change of the
transverse mass integral `∫ x, (M(x, t), e_ν)` (`ν ≥ 2`) is stated by considering only the
final term `-(M, e_1) v` of `\eqref{eq:evolalphaMS}` (written without its minus sign as
`∫ ((u_xx - 4 u) / 2) v = (1 / 2) ∫ u_x v_x + 2 ∫ u v`). Two sign/term adjustments apply:
1. Integration by parts gives `∫ u_xx v = -∫ u_x v_x`, so `-∫ ((u_xx - 4 u) / 2) v =
   (1 / 2) ∫ u_x v_x + 2 ∫ u v` (`last_term_transverse_integral`).
2. The first term `L_M u = (M u)_x + u_x M` of `\eqref{eq:evolalphaMS}` also contributes
   `∫ u_x (M, e_ν) = -(1 / 2) ∫ u_x v_{ν,x}` (`symmOp_transverse_integral`), canceling the
   `(1 / 2) ∫ u_x v_{ν,x}` term and yielding the exact rate `2 ∫ u v_ν`
   (`transverse_mass_nonconserved_deriv`), verified on a smooth compactly supported counterexample
   in `remark_transverse_rate_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2509_14639

open Filter MeasureTheory Metric Set Topology
open scoped Interval

/-- Exact integration-by-parts identity for the last term `-(M, e₁) v` in the `α = 1` evolution:
`-∫ x, ((u_xx - 4 u) / 2) v_ν = (1 / 2) ∫ x, u_x v_{ν,x} + 2 ∫ x, u v_ν`. -/
theorem last_term_transverse_integral {m₁ m_ν : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hm₁ : Continuous m₁) (hsupp₁ : ∀ y ∉ Ioo (-R) R, m₁ y = 0)
    (hm_ν : Continuous m_ν) (hsupp_ν : ∀ y ∉ Ioo (-R) R, m_ν y = 0) :
    let u := greenPotentialU m₁;
    let v_ν := greenPotentialV m_ν;
    -∫ x, ((deriv (deriv u) x - 4 * u x) / 2) * v_ν x =
      (1 / 2 : ℝ) * (∫ x, deriv u x * deriv v_ν x) + 2 * (∫ x, u x * v_ν x) := by
  dsimp only
  set u := greenPotentialU m₁
  set v_ν := greenPotentialV m_ν
  have hu'_deriv : ∀ x, HasDerivAt (deriv u) (deriv (deriv u) x) x := fun x ↦
    (hasDerivAt_deriv_greenPotentialU hm₁ hsupp₁ x).congr_deriv
      (hasDerivAt_deriv_greenPotentialU hm₁ hsupp₁ x).deriv.symm
  have hv_deriv : ∀ x, HasDerivAt v_ν (deriv v_ν x) x := fun x ↦
    (hasDerivAt_greenPotentialV hm_ν hsupp_ν x).congr_deriv
      (hasDerivAt_greenPotentialV hm_ν hsupp_ν x).deriv.symm
  have hu'_cont : Continuous (deriv u) := continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_deriv_greenPotentialU hm₁ hsupp₁ x).continuousAt
  have hv_cont : Continuous v_ν := continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_greenPotentialV hm_ν hsupp_ν x).continuousAt
  have huv' : Integrable (deriv u * deriv v_ν) := by
    have heq : deriv u * deriv v_ν = fun x ↦ deriv u x * (-2 * m_ν x) := by
      ext x; dsimp only [Pi.mul_apply]; rw [greenPotentialV_deriv hm_ν hsupp_ν x]
    rw [heq]
    exact integrable_of_continuous_supp_Ioo (R := R) (hu'_cont.mul (continuous_const.mul hm_ν))
      (fun x hx ↦ by simp [hsupp_ν x hx])
  have hu''v : Integrable (deriv (deriv u) * v_ν) := by
    have heq : deriv (deriv u) * v_ν = fun x ↦ 4 * (u x * v_ν x) + 2 * (m₁ x * v_ν x) := by
      ext x
      have hu_ode := greenPotentialU_ode hm₁ hsupp₁ x
      dsimp only [Pi.mul_apply, u]
      calc deriv (deriv (greenPotentialU m₁)) x * v_ν x
          = (deriv (deriv (greenPotentialU m₁)) x - 4 * greenPotentialU m₁ x +
              4 * greenPotentialU m₁ x) * v_ν x := by ring
        _ = (2 * m₁ x + 4 * greenPotentialU m₁ x) * v_ν x := by rw [hu_ode]
        _ = 4 * (greenPotentialU m₁ x * v_ν x) + 2 * (m₁ x * v_ν x) := by ring
    rw [heq]
    exact (integrable_greenPotentialU_mul_greenPotentialV hR hm₁ hsupp₁ hm_ν hsupp_ν
      |>.const_mul 4).add
      ((integrable_of_continuous_supp_Ioo (R := R) (hm₁.mul hv_cont)
        (fun x hx ↦ by simp [hsupp₁ x hx])).const_mul 2)
  have hbot : Tendsto (deriv u * v_ν) atBot (𝓝 0) := by
    dsimp only [u, v_ν]
    have hmul := (tendsto_deriv_greenPotentialU_atBot hm₁ hsupp₁).mul
      (tendsto_greenPotentialV_atBot hR hsupp_ν)
    rwa [zero_mul] at hmul
  have htop : Tendsto (deriv u * v_ν) atTop (𝓝 0) := by
    dsimp only [u, v_ν]
    have hmul := (tendsto_deriv_greenPotentialU_atTop hm₁ hsupp₁).mul
      (tendsto_greenPotentialV_atTop hR hsupp_ν)
    rwa [zero_mul] at hmul
  have hibp := integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ hu'_deriv x) (fun x _ ↦ hv_deriv x) huv' hu''v hbot htop
  rw [sub_zero, zero_sub] at hibp
  have hu''_eq : ∫ x, deriv (deriv u) x * v_ν x = -∫ x, deriv u x * deriv v_ν x := by
    linarith [hibp]
  have huv_int := integrable_greenPotentialU_mul_greenPotentialV hR hm₁ hsupp₁ hm_ν hsupp_ν
  have heq_lhs : (fun x ↦ ((deriv (deriv u) x - 4 * u x) / 2) * v_ν x) =
      fun x ↦ (1 / 2 : ℝ) * (deriv (deriv u) x * v_ν x) - 2 * (u x * v_ν x) := by
    ext x; ring
  rw [heq_lhs,
    integral_sub (f := fun x ↦ (1 / 2 : ℝ) * (deriv (deriv u) x * v_ν x))
      (g := fun x ↦ 2 * (u x * v_ν x)) (hu''v.const_mul (1 / 2 : ℝ)) (huv_int.const_mul 2),
    integral_const_mul, integral_const_mul, hu''_eq]
  ring

/-- Exact integral of the symmetric Lie-derivative term `L_{m_ν} u = (m_ν u)_x + u_x m_ν`:
`∫ x, ((m_ν u)_x + u_x m_ν) = -(1 / 2) ∫ x, u_x v_{ν,x}`. -/
theorem symmOp_transverse_integral {m₁ m_ν m_ν_x : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hm₁ : Continuous m₁) (hsupp₁ : ∀ y ∉ Ioo (-R) R, m₁ y = 0)
    (hm_ν : Continuous m_ν) (hsupp_ν : ∀ y ∉ Ioo (-R) R, m_ν y = 0)
    (hm_ν_deriv : ∀ x, HasDerivAt m_ν (m_ν_x x) x) (hm_ν_x_cont : Continuous m_ν_x) :
    let u := greenPotentialU m₁
    let v_ν := greenPotentialV m_ν
    ∫ x, (deriv u x * m_ν x + u x * m_ν_x x + deriv u x * m_ν x) =
      -(1 / 2 : ℝ) * ∫ x, deriv u x * deriv v_ν x := by
  dsimp only
  set u := greenPotentialU m₁
  set v_ν := greenPotentialV m_ν
  have hu_deriv : ∀ x, HasDerivAt u (deriv u x) x := fun x ↦
    (hasDerivAt_greenPotentialU hm₁ hsupp₁ x).congr_deriv
      (hasDerivAt_greenPotentialU hm₁ hsupp₁ x).deriv.symm
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun x ↦ (hu_deriv x).continuousAt
  have hu'_cont : Continuous (deriv u) := continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_deriv_greenPotentialU hm₁ hsupp₁ x).continuousAt
  have hsupp_tot : ∀ x ∉ Ioo (-R) R, deriv u x * m_ν x + u x * m_ν_x x = 0 := fun x hx ↦ by
    rw [hsupp_ν x hx, deriv_eq_zero_of_notMem_Ioo hsupp_ν (hm_ν_deriv x) hx,
      mul_zero, mul_zero, add_zero]
  have hint1 : Integrable (fun x ↦ deriv u x * m_ν x + u x * m_ν_x x) :=
    integrable_of_continuous_supp_Ioo ((hu'_cont.mul hm_ν).add (hu_cont.mul hm_ν_x_cont)) hsupp_tot
  have hint2 : Integrable (fun x ↦ deriv u x * m_ν x) :=
    integrable_of_continuous_supp_Ioo (hu'_cont.mul hm_ν)
      (fun x hx ↦ by rw [hsupp_ν x hx, mul_zero])
  rw [integral_add hint1 hint2]
  have hI1 : ∫ x, (deriv u x * m_ν x + u x * m_ν_x x) = 0 := by
    rw [integral_eq_intervalIntegral_Ioo hR hsupp_tot]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ ((hu_deriv x).mul (hm_ν_deriv x)).congr_deriv (by ring))
      (hint1.intervalIntegrable (a := -R) (b := R))
    simpa [hsupp_ν R (fun h ↦ lt_irrefl R h.2), hsupp_ν (-R) (fun h ↦ lt_irrefl (-R) h.1)]
      using hftc
  have hI2 : ∫ x, deriv u x * m_ν x = -(1 / 2 : ℝ) * ∫ x, deriv u x * deriv v_ν x := by
    rw [← integral_const_mul]; congr 1; ext x; rw [greenPotentialV_deriv hm_ν hsupp_ν x]; ring
  rw [hI1, zero_add, hI2]

/-- Transverse mass rate identity: for any transverse basis index `ν ≠ i₁`, the time derivative of
the transverse mass integral `∫ x, m_ν(x, t) dx` equals `2 ∫ x, u(x, t) v_ν(x, t) dx` (and for
`(M, e_ν)` equals `2 ε_ν ∫ x, u(x, t) v_ν(x, t) dx`). -/
theorem transverse_mass_nonconserved_deriv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {B : LinearMap.BilinForm ℝ W} {d : ℕ}
    (F : CliffordOrthonormalFrame B d) {i₁ ν : Fin d} (hν : ν ≠ i₁)
    {M M_x M_t : ℝ → ℝ → W} {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ x ∉ Ioo (-R) R, ∀ t, M x t = 0)
    (hM_cont : Continuous (Function.uncurry M))
    (hMt_cont : Continuous (Function.uncurry M_t))
    (hMt_deriv : ∀ x t, HasDerivAt (fun s ↦ M x s) (M_t x t) t)
    (t₀ : ℝ)
    (hMx_deriv : ∀ x, HasDerivAt (fun y ↦ M y t₀) (M_x x t₀) x)
    (hMx_cont : Continuous (fun x ↦ M_x x t₀))
    (hpde : ∀ x,
      let u : ℝ → ℝ := greenPotentialU (fun y ↦ B (M y t₀) (F.basis i₁))
      let v : ℝ → W := greenFieldV F i₁ (fun y ↦ M y t₀)
      M_t x t₀ = deriv u x • M x t₀ + u x • M_x x t₀ + deriv u x • M x t₀ +
        B (v x) (M x t₀) • F.basis i₁ - B (M x t₀) (F.basis i₁) • v x) :
    let u : ℝ → ℝ := greenPotentialU (fun y ↦ B (M y t₀) (F.basis i₁))
    let v_ν : ℝ → ℝ := greenPotentialV (fun y ↦ F.basis.repr (M y t₀) ν)
    HasDerivAt (fun t ↦ ∫ x, F.basis.repr (M x t) ν) (2 * ∫ x, u x * v_ν x) t₀ ∧
    HasDerivAt (fun t ↦ ∫ x, B (M x t) (F.basis ν))
      (2 * F.sign ν * ∫ x, u x * v_ν x) t₀ := by
  dsimp only
  set u : ℝ → ℝ := greenPotentialU (fun y ↦ B (M y t₀) (F.basis i₁))
  set v_ν : ℝ → ℝ := greenPotentialV (fun y ↦ F.basis.repr (M y t₀) ν)
  let L₁ : W →L[ℝ] ℝ :=
    ⟨B.flip (F.basis i₁), (B.flip (F.basis i₁)).continuous_of_finiteDimensional⟩
  let C_ν : W →L[ℝ] ℝ :=
    ⟨F.basis.coord ν, (F.basis.coord ν).continuous_of_finiteDimensional⟩
  have hm_cont : Continuous (Function.uncurry fun x t ↦ F.basis.repr (M x t) ν) :=
    C_ν.continuous.comp hM_cont
  have hmt_cont : Continuous (Function.uncurry fun x t ↦ F.basis.repr (M_t x t) ν) :=
    C_ν.continuous.comp hMt_cont
  have hm_supp : ∀ x ∉ Ioo (-R) R, ∀ t, F.basis.repr (M x t) ν = 0 :=
    fun x hx t ↦ by rw [hsupp x hx t, map_zero]; rfl
  have hdt := integral_hasDerivAt_of_compact_supp (t₀ := t₀) hm_cont hmt_cont hm_supp
    (fun x t ↦ C_ν.hasFDerivAt.comp_hasDerivAt t (hMt_deriv x t))
  set m₁ : ℝ → ℝ := fun x ↦ B (M x t₀) (F.basis i₁)
  set m_ν : ℝ → ℝ := fun x ↦ F.basis.repr (M x t₀) ν
  set m_ν_x : ℝ → ℝ := fun x ↦ F.basis.repr (M_x x t₀) ν
  have hm₁_cont : Continuous m₁ :=
    L₁.continuous.comp (hM_cont.comp (continuous_id.prodMk continuous_const))
  have hm₁_supp : ∀ y ∉ Ioo (-R) R, m₁ y = 0 := fun y hy ↦ by
    dsimp only [m₁]; rw [hsupp y hy t₀, map_zero, LinearMap.zero_apply]
  have hm_ν_cont : Continuous m_ν :=
    C_ν.continuous.comp (hM_cont.comp (continuous_id.prodMk continuous_const))
  have hm_ν_supp : ∀ y ∉ Ioo (-R) R, m_ν y = 0 := fun y hy ↦ hm_supp y hy t₀
  have hm_ν_deriv : ∀ x, HasDerivAt m_ν (m_ν_x x) x :=
    fun x ↦ C_ν.hasFDerivAt.comp_hasDerivAt x (hMx_deriv x)
  have hm_ν_x_cont : Continuous m_ν_x := C_ν.continuous.comp hMx_cont
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_greenPotentialU hm₁_cont hm₁_supp x).continuousAt
  have hu'_cont : Continuous (deriv u) := continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_deriv_greenPotentialU hm₁_cont hm₁_supp x).continuousAt
  have hv_cont : Continuous v_ν := continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_greenPotentialV hm_ν_cont hm_ν_supp x).continuousAt
  have hsymm_int : Integrable (fun x ↦ deriv u x * m_ν x + u x * m_ν_x x + deriv u x * m_ν x) :=
    integrable_of_continuous_supp_Ioo
      (((hu'_cont.mul hm_ν_cont).add (hu_cont.mul hm_ν_x_cont)).add (hu'_cont.mul hm_ν_cont))
      (fun x hx ↦ by
        rw [hm_ν_supp x hx, deriv_eq_zero_of_notMem_Ioo hm_ν_supp (hm_ν_deriv x) hx,
          mul_zero, mul_zero, add_zero, add_zero])
  have hlast_int : Integrable (fun x ↦ -(((deriv (deriv u) x - 4 * u x) / 2) * v_ν x)) :=
    (integrable_of_continuous_supp_Ioo (R := R) (hm₁_cont.mul hv_cont)
      (fun x hx ↦ by simp [hm₁_supp x hx])).neg.congr
      (Eventually.of_forall fun x ↦ by
        simp only [Pi.neg_apply, Pi.mul_apply]
        dsimp only [m₁]; rw [greenPotentialU_ode hm₁_cont hm₁_supp x]; ring)
  have hpt : (fun x ↦ F.basis.repr (M_t x t₀) ν) =
      fun x ↦ (deriv u x * m_ν x + u x * m_ν_x x + deriv u x * m_ν x) +
        (-(((deriv (deriv u) x - 4 * u x) / 2) * v_ν x)) := by
    ext x
    rw [hpde x]
    simp only [map_sub, map_add, map_smul, Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, F.basis.repr_self,
      Finsupp.single_apply, ite_eq_right hν.symm, mul_zero, add_zero]
    dsimp only [u, v_ν, m₁, m_ν, m_ν_x]
    rw [repr_greenFieldV_ne F hν, greenPotentialU_ode hm₁_cont hm₁_supp x]
    ring
  have hint_eq : ∫ x, F.basis.repr (M_t x t₀) ν = 2 * ∫ x, u x * v_ν x := by
    rw [hpt, integral_add hsymm_int hlast_int, integral_neg,
      symmOp_transverse_integral hR hm₁_cont hm₁_supp hm_ν_cont hm_ν_supp hm_ν_deriv hm_ν_x_cont,
      last_term_transverse_integral hR hm₁_cont hm₁_supp hm_ν_cont hm_ν_supp]
    ring
  rw [hint_eq] at hdt
  refine ⟨hdt, ?_⟩
  have hbilin_eq : (fun t ↦ ∫ x, B (M x t) (F.basis ν)) =
      fun t ↦ F.sign ν * ∫ x, F.basis.repr (M x t) ν := by
    ext t; rw [← integral_const_mul]; congr 1; ext x
    rw [F.repr_eq_sign_mul_bilin (M x t) ν, ← mul_assoc, F.sign_sq, one_mul]
  rw [hbilin_eq]
  exact (hdt.const_mul (F.sign ν)).congr_deriv (by ring)

private noncomputable def smoothBump (x : ℝ) : ℝ :=
  expNegInvGlue (1 - x ^ 2)

private lemma smoothBump_contDiff : ContDiff ℝ (⊤ : ℕ∞) smoothBump := by
  unfold smoothBump; fun_prop

private lemma smoothBump_nonneg (x : ℝ) : 0 ≤ smoothBump x :=
  expNegInvGlue.nonneg (1 - x ^ 2)

private lemma smoothBump_pos {x : ℝ} (hx : |x| < 1) : 0 < smoothBump x :=
  expNegInvGlue.pos_of_pos (by have := abs_lt.mp hx; nlinarith)

private lemma smoothBump_supp {x : ℝ} (hx : x ∉ Ioo (-2 : ℝ) 2) : smoothBump x = 0 := by
  refine expNegInvGlue.zero_of_nonpos ?_
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
  rcases hx with h | h <;> nlinarith

private lemma greenPotentialU_contDiff {m₁ : ℝ → ℝ} {R : ℝ}
    (hm : ContDiff ℝ (⊤ : ℕ∞) m₁) (hsupp : ∀ y ∉ Ioo (-R) R, m₁ y = 0) :
    ContDiff ℝ (⊤ : ℕ∞) (greenPotentialU m₁) := by
  apply contDiff_all_iff_nat.2 (fun n ↦ ?_) (⊤ : ℕ∞)
  have hpair : ∀ m : ℕ,
      ContDiff ℝ m (greenPotentialU m₁) ∧ ContDiff ℝ m (deriv (greenPotentialU m₁)) := by
    intro m
    induction m with
    | zero =>
      exact ⟨contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x ↦
        (hasDerivAt_greenPotentialU hm.continuous hsupp x).continuousAt),
        contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x ↦
          (hasDerivAt_deriv_greenPotentialU hm.continuous hsupp x).continuousAt)⟩
    | succ m ih =>
      rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = m + 1 from rfl]
      refine ⟨contDiff_succ_iff_deriv.2
        ⟨fun x ↦ (hasDerivAt_greenPotentialU hm.continuous hsupp x).differentiableAt,
          by simp, ih.2⟩, ?_⟩
      refine contDiff_succ_iff_deriv.2
        ⟨fun x ↦ (hasDerivAt_deriv_greenPotentialU hm.continuous hsupp x).differentiableAt,
          by simp, ?_⟩
      have hderiv2 : deriv (deriv (greenPotentialU m₁)) =
          fun x ↦ 4 * greenPotentialU m₁ x + 2 * m₁ x := by
        ext x; exact (hasDerivAt_deriv_greenPotentialU hm.continuous hsupp x).deriv
      rw [hderiv2]
      exact (contDiff_const.mul ih.1).add (contDiff_const.mul (hm.of_le (by simp)))
  exact (hpair n).1

private lemma greenPotentialV_contDiff {m_ν : ℝ → ℝ} {R : ℝ}
    (hm : ContDiff ℝ (⊤ : ℕ∞) m_ν) (hsupp : ∀ y ∉ Ioo (-R) R, m_ν y = 0) :
    ContDiff ℝ (⊤ : ℕ∞) (greenPotentialV m_ν) := by
  apply contDiff_all_iff_nat.2 (fun n ↦ ?_) (⊤ : ℕ∞)
  cases n with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_greenPotentialV hm.continuous hsupp x).continuousAt)
  | succ n =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = n + 1 from rfl]
    refine contDiff_succ_iff_deriv.2
      ⟨fun x ↦ (hasDerivAt_greenPotentialV hm.continuous hsupp x).differentiableAt, by simp, ?_⟩
    have hderiv : deriv (greenPotentialV m_ν) = fun x ↦ -2 * m_ν x := by
      ext x; exact greenPotentialV_deriv hm.continuous hsupp x
    rw [hderiv]
    exact contDiff_const.mul (hm.of_le (by simp))

private lemma witness_integrals_neg :
    let m₁ : ℝ → ℝ := smoothBump
    let m₂ : ℝ → ℝ := fun x ↦ x * smoothBump x
    let u : ℝ → ℝ := greenPotentialU m₁
    let v₂ : ℝ → ℝ := greenPotentialV m₂
    ∫ x, u x * v₂ x < 0 ∧ ∫ x, deriv u x * deriv v₂ x < 0 := by
  intro m₁ m₂ u v₂
  have hm₁_cont : Continuous m₁ := smoothBump_contDiff.continuous
  have hm₂_cont : Continuous m₂ := continuous_id.mul hm₁_cont
  have hm₁_supp : ∀ y ∉ Ioo (-2 : ℝ) 2, m₁ y = 0 := fun _ hy ↦ smoothBump_supp hy
  have hm₂_supp : ∀ y ∉ Ioo (-2 : ℝ) 2, m₂ y = 0 := fun _ hy ↦ by
    simp [m₂, smoothBump_supp hy]
  have hu_neg : ∀ x : ℝ, u x < 0 := by
    intro x
    have hg_cont : Continuous (fun y ↦ Real.exp (-2 * |x - y|) * m₁ y) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id).abs)).mul
        hm₁_cont
    have hg_int : Integrable (fun y ↦ Real.exp (-2 * |x - y|) * m₁ y) :=
      integrable_of_continuous_supp_Ioo (R := 2) hg_cont (fun y hy ↦ by simp [hm₁_supp y hy])
    have h0 : |(0 : ℝ)| < 1 := by norm_num
    have hg_pos : 0 < ∫ y, Real.exp (-2 * |x - y|) * m₁ y := by
      rw [integral_pos_iff_support_of_nonneg
        (fun y ↦ mul_nonneg (Real.exp_pos _).le (smoothBump_nonneg y)) hg_int]
      exact IsOpen.measure_pos volume (isOpen_ne_fun hg_cont continuous_const)
        ⟨0, by simp [(smoothBump_pos h0).ne']⟩
    change -(1 / 2 : ℝ) * ∫ y, Real.exp (-2 * |x - y|) * m₁ y < 0
    linarith
  have hv₂_formula : ∀ x : ℝ,
      v₂ x = ∫ y in (0 : ℝ)..2,
        ((SignType.sign (x + y) : ℝ) - (SignType.sign (x - y) : ℝ)) * (y * smoothBump y) := by
    intro x
    have hint_sign : ∀ s : ℝ → ℝ, Measurable s → (∀ y, |s y| ≤ 1) →
        Integrable (fun y ↦ s y * m₂ y) := fun s hs hle ↦
      (integrable_of_continuous_supp_Ioo hm₂_cont hm₂_supp).norm.mono'
        (hs.aestronglyMeasurable.mul hm₂_cont.aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (hle y))
    have hg_int := hint_sign (fun y ↦ (SignType.sign (x - y) : ℝ))
      (measurable_signReal.comp (measurable_const.sub measurable_id))
      (fun y ↦ abs_signReal_le_one _)
    have hg_plus := hint_sign (fun y ↦ (SignType.sign (x + y) : ℝ))
      (measurable_signReal.comp (measurable_const.add measurable_id))
      (fun y ↦ abs_signReal_le_one _)
    change -∫ y, (SignType.sign (x - y) : ℝ) * m₂ y = _
    rw [integral_eq_intervalIntegral_of_supp (by norm_num) (by norm_num : (2 : ℝ) < 3)
      (fun y hy ↦ by simp [hm₂_supp y hy]),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg_int.intervalIntegrable (a := -3) (b := 0))
        (hg_int.intervalIntegrable (a := 0) (b := 3))]
    have hneg : ∫ y in (-3 : ℝ)..0, (SignType.sign (x - y) : ℝ) * m₂ y =
        -∫ y in (0 : ℝ)..3, (SignType.sign (x + y) : ℝ) * m₂ y := by
      have hcomp := intervalIntegral.integral_comp_neg
        (fun y ↦ (SignType.sign (x + y) : ℝ) * m₂ (-y)) (a := -3) (b := 0)
      rw [neg_zero, neg_neg] at hcomp
      have hL : ∫ y in (-3 : ℝ)..0, (SignType.sign (x - y) : ℝ) * m₂ y =
          ∫ y in (-3 : ℝ)..0, (SignType.sign (x + -y) : ℝ) * m₂ (-(-y)) :=
        intervalIntegral.integral_congr fun y _ ↦ by simp [sub_eq_add_neg]
      have hR : ∫ y in (0 : ℝ)..3, (SignType.sign (x + y) : ℝ) * m₂ (-y) =
          -∫ y in (0 : ℝ)..3, (SignType.sign (x + y) : ℝ) * m₂ y := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        have hsb : smoothBump (-y) = smoothBump y := by simp [smoothBump]
        simp [m₂, hsb]
      rw [hL, hcomp, hR]
    rw [hneg, neg_add, neg_neg, ← sub_eq_add_neg, ← intervalIntegral.integral_sub
      (hg_plus.intervalIntegrable (a := 0) (b := 3))
      (hg_int.intervalIntegrable (a := 0) (b := 3))]
    have hdiff := hg_plus.sub hg_int
    have hsplit : ∫ y in (0 : ℝ)..3,
        ((SignType.sign (x + y) : ℝ) * m₂ y - (SignType.sign (x - y) : ℝ) * m₂ y) =
        (∫ y in (0 : ℝ)..2,
          ((SignType.sign (x + y) : ℝ) * m₂ y - (SignType.sign (x - y) : ℝ) * m₂ y)) +
        (∫ y in (2 : ℝ)..3,
          ((SignType.sign (x + y) : ℝ) * m₂ y - (SignType.sign (x - y) : ℝ) * m₂ y)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hdiff.intervalIntegrable (a := 0) (b := 2))
        (hdiff.intervalIntegrable (a := 2) (b := 3))).symm
    have hzero23 : ∫ y in (2 : ℝ)..3,
        ((SignType.sign (x + y) : ℝ) * m₂ y - (SignType.sign (x - y) : ℝ) * m₂ y) = 0 := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      exact setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
        rw [hm₂_supp y (fun h ↦ by linarith [hy.1, h.2]), mul_zero, mul_zero, sub_zero]
    rw [hsplit, hzero23, add_zero]
    exact intervalIntegral.integral_congr fun y _ ↦ by simp only [m₂]; ring
  have hv₂_nonneg : ∀ x : ℝ, 0 ≤ v₂ x := by
    intro x
    rw [hv₂_formula x, intervalIntegral.integral_of_le (by norm_num)]
    refine setIntegral_nonneg measurableSet_Ioc fun y hy ↦ ?_
    have hs : (SignType.sign (x - y) : ℝ) ≤ (SignType.sign (x + y) : ℝ) := by
      have hle : SignType.sign (x - y) ≤ SignType.sign (x + y) :=
        SignType.sign.mono (by linarith [hy.1])
      cases h1 : SignType.sign (x - y) <;> cases h2 : SignType.sign (x + y) <;>
        simp_all
    exact mul_nonneg (sub_nonneg.mpr hs) (mul_nonneg hy.1.le (smoothBump_nonneg y))
  have hv₂_zero_pos : 0 < v₂ 0 := by
    rw [hv₂_formula 0]
    have heq : ∫ y in (0 : ℝ)..2,
        ((SignType.sign (0 + y) : ℝ) - (SignType.sign (0 - y) : ℝ)) * (y * smoothBump y) =
        ∫ y in (0 : ℝ)..2, 2 * y * smoothBump y := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with y hy
      rw [uIoc_of_le (by norm_num)] at hy
      rw [zero_add, zero_sub, _root_.sign_pos hy.1, _root_.sign_neg (neg_neg_of_pos hy.1),
        SignType.coe_one, SignType.coe_neg_one]; ring
    rw [heq, intervalIntegral.integral_of_le (by norm_num)]
    have hint2 : Integrable
        (fun y ↦ (Ioc (0 : ℝ) 2).indicator (fun z ↦ 2 * z * smoothBump z) y) :=
      ((continuous_const.mul continuous_id).mul hm₁_cont).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self |>.integrable_indicator measurableSet_Ioc
    have hnn : 0 ≤ fun y ↦ (Ioc (0 : ℝ) 2).indicator (fun z ↦ 2 * z * smoothBump z) y :=
      indicator_nonneg fun y hy ↦
        mul_nonneg (mul_nonneg (by norm_num) hy.1.le) (smoothBump_nonneg y)
    rw [← integral_indicator measurableSet_Ioc, integral_pos_iff_support_of_nonneg hnn hint2]
    have hsub : Ioo (0 : ℝ) 1 ⊆
        Function.support ((Ioc (0 : ℝ) 2).indicator (fun z ↦ 2 * z * smoothBump z)) := by
      intro y hy
      rw [Function.mem_support,
        indicator_of_mem (⟨hy.1, by linarith [hy.2]⟩ : y ∈ Ioc (0 : ℝ) 2)]
      have hb : 0 < smoothBump y := smoothBump_pos (abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩)
      exact mul_ne_zero (mul_ne_zero (by norm_num) hy.1.ne') hb.ne'
    exact lt_of_lt_of_le (IsOpen.measure_pos volume isOpen_Ioo ⟨1 / 2, by norm_num, by norm_num⟩)
      (measure_mono hsub)
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_greenPotentialU hm₁_cont hm₁_supp x).continuousAt
  have hv_cont : Continuous v₂ := continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_greenPotentialV hm₂_cont hm₂_supp x).continuousAt
  have huv_int : Integrable (fun x ↦ -(u x * v₂ x)) :=
    (integrable_greenPotentialU_mul_greenPotentialV (by norm_num) hm₁_cont hm₁_supp hm₂_cont
      hm₂_supp).neg
  have huv_pos : 0 < ∫ x, -(u x * v₂ x) := by
    rw [integral_pos_iff_support_of_nonneg
      (fun x ↦ neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hu_neg x).le (hv₂_nonneg x)))
      huv_int]
    exact IsOpen.measure_pos volume (isOpen_ne_fun (hu_cont.mul hv_cont).neg continuous_const)
      ⟨0, by simp [(hu_neg 0).ne, hv₂_zero_pos.ne']⟩
  have hfirst : ∫ x, u x * v₂ x < 0 := by rw [integral_neg] at huv_pos; linarith
  refine ⟨hfirst, ?_⟩
  have hu'_formula : ∀ x : ℝ,
      deriv u x = ∫ w in (0 : ℝ)..(|x| + 2),
        Real.exp (-2 * w) * (smoothBump (x - w) - smoothBump (x + w)) := by
    intro x
    rw [(hasDerivAt_greenPotentialU hm₁_cont hm₁_supp x).deriv]
    set L : ℝ := |x| + 2
    have hL : 0 < L := by positivity
    have hcont_exp : Continuous (fun w : ℝ ↦ Real.exp (-2 * |w|)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id.abs)
    have hcont_sub : Continuous (fun w : ℝ ↦ smoothBump (x - w)) :=
      hm₁_cont.comp (continuous_const.sub continuous_id)
    have hcont_add : Continuous (fun w : ℝ ↦ smoothBump (x + w)) :=
      hm₁_cont.comp (continuous_const.add continuous_id)
    have hcont_es : Continuous (fun w : ℝ ↦ Real.exp (-2 * |w|) * smoothBump (x - w)) :=
      hcont_exp.mul hcont_sub
    have hint_w : Integrable
        (fun w ↦ (SignType.sign w : ℝ) * Real.exp (-2 * |w|) * smoothBump (x - w)) :=
      (integrable_of_continuous_supp_Ioo (R := L) hcont_es fun w hw ↦ by
        rw [smoothBump_supp (fun h ↦ hw ⟨by linarith [h.2, neg_abs_le x],
          by linarith [h.1, le_abs_self x]⟩), mul_zero]).norm.mono'
        ((measurable_signReal.aestronglyMeasurable.mul hcont_exp.aestronglyMeasurable).mul
          hcont_sub.aestronglyMeasurable)
        (Eventually.of_forall fun w ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (abs_signReal_le_one _))
    have heq_sub : ∫ y, (SignType.sign (x - y) : ℝ) * Real.exp (-2 * |x - y|) * smoothBump y =
        ∫ w in (-L)..L, (SignType.sign w : ℝ) * Real.exp (-2 * |w|) * smoothBump (x - w) := by
      have hsupp_xl : ∀ y ∉ Ioo (x - L) (x + L),
          (SignType.sign (x - y) : ℝ) * Real.exp (-2 * |x - y|) * smoothBump y = 0 := by
        intro y hy
        have hL_eq : L = |x| + 2 := rfl
        rw [hL_eq] at hy
        have hnot2 : y ∉ Ioo (-2 : ℝ) 2 := fun ⟨h2l, h2r⟩ ↦ by
          rcases le_total 0 x with hx0 | hx0
          · simp only [abs_of_nonneg hx0] at hy
            exact hy ⟨by linarith, by linarith⟩
          · simp only [abs_of_nonpos hx0] at hy
            exact hy ⟨by linarith, by linarith⟩
        rw [smoothBump_supp hnot2, mul_zero]
      have hfull : ∫ y, (SignType.sign (x - y) : ℝ) * Real.exp (-2 * |x - y|) * smoothBump y =
          ∫ y in (x - L)..(x + L),
            (SignType.sign (x - y) : ℝ) * Real.exp (-2 * |x - y|) * smoothBump y := by
        rw [intervalIntegral.integral_of_le (by linarith),
          ← setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun y (hy : y ∈ (Ioc (x - L) (x + L))ᶜ) ↦ hsupp_xl y fun ho ↦ hy ⟨ho.1, ho.2.le⟩)]
      rw [hfull]
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun w ↦ (SignType.sign w : ℝ) * Real.exp (-2 * |w|) * smoothBump (x - w)) x
        (a := x - L) (b := x + L)
      have h1 : x - (x + L) = -L := by ring
      have h2 : x - (x - L) = L := by ring
      rw [h1, h2] at hcomp
      simpa only [sub_sub_cancel] using hcomp
    rw [heq_sub,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hint_w.intervalIntegrable (a := -L) (b := 0))
        (hint_w.intervalIntegrable (a := 0) (b := L))]
    have hneg : ∫ w in (-L)..0,
        (SignType.sign w : ℝ) * Real.exp (-2 * |w|) * smoothBump (x - w) =
        -∫ w in (0 : ℝ)..L, Real.exp (-2 * w) * smoothBump (x + w) := by
      have hc := intervalIntegral.integral_comp_neg
        (fun w ↦ (SignType.sign (-w) : ℝ) * Real.exp (-2 * |-w|) * smoothBump (x - -w))
        (a := -L) (b := 0)
      rw [neg_zero, neg_neg] at hc
      have hL_eq : ∫ w in (-L)..0,
          (SignType.sign w : ℝ) * Real.exp (-2 * |w|) * smoothBump (x - w) =
          ∫ w in (-L)..0,
          (SignType.sign (-(-w)) : ℝ) * Real.exp (-2 * |-(-w)|) * smoothBump (x - -(-w)) :=
        intervalIntegral.integral_congr fun w _ ↦ by simp
      rw [hL_eq, hc, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with w hw
      rw [uIoc_of_le hL.le] at hw
      rw [_root_.sign_neg (neg_lt_zero.mpr hw.1), SignType.coe_neg_one, abs_neg,
        abs_of_pos hw.1, sub_neg_eq_add]; ring
    have hpos : ∫ w in (0 : ℝ)..L,
        (SignType.sign w : ℝ) * Real.exp (-2 * |w|) * smoothBump (x - w) =
        ∫ w in (0 : ℝ)..L, Real.exp (-2 * w) * smoothBump (x - w) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with w hw
      rw [uIoc_of_le hL.le] at hw
      rw [_root_.sign_pos hw.1, SignType.coe_one, one_mul, abs_of_pos hw.1]
    have hc1 : Continuous (fun w : ℝ ↦ Real.exp (-2 * w) * smoothBump (x - w)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hcont_sub
    have hc2 : Continuous (fun w : ℝ ↦ Real.exp (-2 * w) * smoothBump (x + w)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hcont_add
    rw [hneg, hpos, add_comm, ← sub_eq_add_neg, ← intervalIntegral.integral_sub
      (hc1.intervalIntegrable 0 L) (hc2.intervalIntegrable 0 L)]
    exact intervalIntegral.integral_congr fun w _ ↦ by ring
  have hu'_nonneg_pos : ∀ {x : ℝ}, 0 < x → 0 ≤ deriv u x := fun {x} hx ↦ by
    rw [hu'_formula x, intervalIntegral.integral_of_le (by positivity)]
    exact setIntegral_nonneg measurableSet_Ioc fun w hw ↦
      mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (expNegInvGlue.monotone (by nlinarith [hw.1])))
  have hu'_odd : ∀ x : ℝ, deriv u (-x) = -deriv u x := fun x ↦ by
    rw [hu'_formula (-x), hu'_formula x, abs_neg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun w _ ↦ ?_
    have h1 : smoothBump (-x - w) = smoothBump (x + w) := by simp only [smoothBump]; ring_nf
    have h2 : smoothBump (-x + w) = smoothBump (x - w) := by simp only [smoothBump]; ring_nf
    rw [h1, h2]; ring
  have hu'_half_pos : 0 < deriv u (1 / 2) := by
    rw [hu'_formula (1 / 2)]
    set L₀ : ℝ := |(1 / 2 : ℝ)| + 2
    have hL₀ : (0 : ℝ) ≤ L₀ := by positivity
    rw [intervalIntegral.integral_of_le hL₀]
    have hc : Continuous (fun w : ℝ ↦
        Real.exp (-2 * w) * (smoothBump (1 / 2 - w) - smoothBump (1 / 2 + w))) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        ((hm₁_cont.comp (continuous_const.sub continuous_id)).sub
          (hm₁_cont.comp (continuous_const.add continuous_id)))
    have hint : Integrable (fun w ↦ (Ioc (0 : ℝ) L₀).indicator
        (fun z ↦ Real.exp (-2 * z) * (smoothBump (1 / 2 - z) - smoothBump (1 / 2 + z))) w) :=
      hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self |>.integrable_indicator
        measurableSet_Ioc
    have hnn : 0 ≤ fun w ↦ (Ioc (0 : ℝ) L₀).indicator
        (fun z ↦ Real.exp (-2 * z) * (smoothBump (1 / 2 - z) - smoothBump (1 / 2 + z))) w :=
      indicator_nonneg fun w hw ↦ mul_nonneg (Real.exp_pos _).le
        (sub_nonneg.mpr (expNegInvGlue.monotone (by nlinarith [hw.1])))
    rw [← integral_indicator measurableSet_Ioc, integral_pos_iff_support_of_nonneg hnn hint]
    have hsub : Ioo (1 / 4 : ℝ) (3 / 4) ⊆ Function.support
        (fun w ↦ (Ioc (0 : ℝ) L₀).indicator
          (fun z ↦ Real.exp (-2 * z) * (smoothBump (1 / 2 - z) - smoothBump (1 / 2 + z))) w) := by
      intro w hw
      have habs : (0 : ℝ) ≤ |1 / 2| := abs_nonneg _
      have hwL : w ∈ Ioc (0 : ℝ) L₀ := ⟨by linarith [hw.1], by dsimp only [L₀]; linarith [hw.2]⟩
      rw [Function.mem_support, indicator_of_mem hwL]
      have hlt : smoothBump (1 / 2 + w) < smoothBump (1 / 2 - w) := by
        have hpos : 0 < 1 - (1 / 2 - w) ^ 2 := by nlinarith [hw.1, hw.2]
        by_cases h1 : 1 - (1 / 2 + w) ^ 2 ≤ 0
        · rw [smoothBump, expNegInvGlue.zero_of_nonpos h1]
          exact expNegInvGlue.pos_of_pos hpos
        · push Not at h1
          simp only [smoothBump, expNegInvGlue, ite_eq_right (not_le.mpr hpos),
            ite_eq_right (not_le.mpr h1), Real.exp_lt_exp, neg_lt_neg_iff]
          exact inv_strictAnti₀ h1 (by nlinarith [hw.1])
      exact mul_ne_zero (Real.exp_pos _).ne' (sub_ne_zero.mpr hlt.ne')
    exact lt_of_lt_of_le (IsOpen.measure_pos volume isOpen_Ioo ⟨1 / 2, by norm_num, by norm_num⟩)
      (measure_mono hsub)
  have hu'_cont : Continuous (deriv u) := continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_deriv_greenPotentialU hm₁_cont hm₁_supp x).continuousAt
  have hint_prod : Integrable (fun x ↦ -(deriv u x * deriv v₂ x)) :=
    (integrable_of_continuous_supp_Ioo (R := 2) (hu'_cont.mul (hm₂_cont.const_mul (-2)))
      (fun x hx ↦ by simp [hm₂_supp x hx])).neg.congr
      (Eventually.of_forall fun x ↦ by
        dsimp only [Pi.neg_apply, Pi.mul_apply]
        rw [greenPotentialV_deriv hm₂_cont hm₂_supp x])
  have hprod_nonneg : ∀ x : ℝ, 0 ≤ -(deriv u x * deriv v₂ x) := by
    intro x
    rw [greenPotentialV_deriv hm₂_cont hm₂_supp x]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hu_le : deriv u x ≤ 0 := by
        have := hu'_nonneg_pos (neg_pos.mpr hx); rw [hu'_odd x] at this; linarith
      have hv_ge : 0 ≤ -2 * m₂ x := by
        have := mul_nonneg (neg_nonneg.mpr hx.le) (smoothBump_nonneg x); simp only [m₂]; linarith
      linarith [mul_nonpos_of_nonpos_of_nonneg hu_le hv_ge]
    · simp [m₂]
    · have hu_ge : 0 ≤ deriv u x := hu'_nonneg_pos hx
      have hv_le : -2 * m₂ x ≤ 0 := by
        have := mul_nonneg hx.le (smoothBump_nonneg x); simp only [m₂]; linarith
      linarith [mul_nonpos_of_nonneg_of_nonpos hu_ge hv_le]
  have hprod_pos : 0 < ∫ x, -(deriv u x * deriv v₂ x) := by
    rw [integral_pos_iff_support_of_nonneg hprod_nonneg hint_prod]
    have hsupp_eq : Function.support (fun x ↦ -(deriv u x * deriv v₂ x)) =
        Function.support (fun x ↦ -(deriv u x * (-2 * m₂ x))) := by
      ext x
      simp only [Function.mem_support, ne_eq]
      rw [greenPotentialV_deriv hm₂_cont hm₂_supp x]
    rw [hsupp_eq]
    have h0 : |(1 / 2 : ℝ)| < 1 := by norm_num
    refine IsOpen.measure_pos volume
      (isOpen_ne_fun (hu'_cont.mul (hm₂_cont.const_mul (-2))).neg continuous_const)
      ⟨1 / 2, ?_⟩
    simp only [Function.mem_support, ne_eq, neg_eq_zero, mul_eq_zero, m₂]
    push Not
    exact ⟨hu'_half_pos.ne', by norm_num, by norm_num, (smoothBump_pos h0).ne'⟩
  rw [integral_neg] at hprod_pos; linarith

private noncomputable def witnessM0 (x : ℝ) : Fin 2 → ℝ :=
  ![smoothBump x, x * smoothBump x]

private lemma witnessM0_contDiff : ContDiff ℝ (⊤ : ℕ∞) witnessM0 := by
  rw [contDiff_pi]
  intro i; fin_cases i
  · exact smoothBump_contDiff
  · exact contDiff_id.mul smoothBump_contDiff

private lemma witnessM0_supp {x : ℝ} (hx : x ∉ Ioo (-2 : ℝ) 2) : witnessM0 x = 0 := by
  ext i; fin_cases i
  · exact smoothBump_supp hx
  · simp [witnessM0, smoothBump_supp hx]

private noncomputable def witnessM1 (x : ℝ) : Fin 2 → ℝ :=
  let u₀ := greenPotentialU (fun y ↦ minkowskiBilin (witnessM0 y) (minkowskiFrame.basis 0))
  let v₀ := greenFieldV minkowskiFrame 0 witnessM0
  deriv u₀ x • witnessM0 x + u₀ x • deriv witnessM0 x + deriv u₀ x • witnessM0 x +
    minkowskiBilin (v₀ x) (witnessM0 x) • minkowskiFrame.basis 0 -
    minkowskiBilin (witnessM0 x) (minkowskiFrame.basis 0) • v₀ x

private lemma contDiff_deriv_infty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := by
  have hf' : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) f := by simpa using hf
  exact (contDiff_succ_iff_deriv.1 hf').2.2

private lemma witnessM1_contDiff : ContDiff ℝ (⊤ : ℕ∞) witnessM1 := by
  have hm₁_supp : ∀ y ∉ Ioo (-2 : ℝ) 2, smoothBump y = 0 := fun _ hy ↦ smoothBump_supp hy
  have hm₂_supp : ∀ y ∉ Ioo (-2 : ℝ) 2, y * smoothBump y = 0 := fun _ hy ↦ by
    simp [smoothBump_supp hy]
  have hm₁_eq : (fun y ↦ minkowskiBilin (witnessM0 y) (minkowskiFrame.basis 0)) = smoothBump := by
    ext y; simp [witnessM0]
  have hm₂_eq : (fun y ↦ minkowskiFrame.basis.repr (witnessM0 y) 1) =
      fun y ↦ y * smoothBump y := by
    ext y; simp [witnessM0]
  have hu₀_cd : ContDiff ℝ (⊤ : ℕ∞)
      (greenPotentialU (fun y ↦ minkowskiBilin (witnessM0 y) (minkowskiFrame.basis 0))) := by
    rw [hm₁_eq]; exact greenPotentialU_contDiff smoothBump_contDiff hm₁_supp
  have hv₀_cd : ContDiff ℝ (⊤ : ℕ∞) (greenFieldV minkowskiFrame 0 witnessM0) := by
    refine ContDiff.sum fun ν _ ↦ ?_
    by_cases hν : ν = 0
    · subst hν; simp [contDiff_const]
    · have hν1 : ν = 1 := by omega
      subst hν1
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [ite_eq_right h10, hm₂_eq]
      exact (greenPotentialV_contDiff (contDiff_id.mul smoothBump_contDiff) hm₂_supp).smul
        contDiff_const
  have hbilin_cd : ∀ {f g : ℝ → (Fin 2 → ℝ)},
      ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) g →
      ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ minkowskiBilin (f x) (g x)) := by
    intro f g hf hg
    have heq : (fun x ↦ minkowskiBilin (f x) (g x)) =
        fun x ↦ f x 0 * g x 0 - f x 1 * g x 1 := by ext x; simp
    rw [heq]
    have hp0 : ContDiff ℝ (⊤ : ℕ∞) (fun v : Fin 2 → ℝ ↦ v 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).contDiff
    have hp1 : ContDiff ℝ (⊤ : ℕ∞) (fun v : Fin 2 → ℝ ↦ v 1) :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1).contDiff
    exact ((hp0.comp hf).mul (hp0.comp hg)).sub ((hp1.comp hf).mul (hp1.comp hg))
  exact (((((contDiff_deriv_infty hu₀_cd).smul witnessM0_contDiff).add
    (hu₀_cd.smul (contDiff_deriv_infty witnessM0_contDiff))).add
    ((contDiff_deriv_infty hu₀_cd).smul witnessM0_contDiff)).add
    ((hbilin_cd hv₀_cd witnessM0_contDiff).smul contDiff_const)).sub
    ((hbilin_cd witnessM0_contDiff contDiff_const).smul hv₀_cd)

private lemma witnessM1_supp {x : ℝ} (hx : x ∉ Ioo (-2 : ℝ) 2) : witnessM1 x = 0 := by
  have hnhds : ∀ᶠ y in 𝓝 x, witnessM0 y = 0 := by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
    rcases hx with hle | hge
    · refine Filter.eventually_of_mem (Iio_mem_nhds (by linarith : x < -1)) fun y hy ↦ ?_
      have hy' : y < -1 := hy
      have hs : smoothBump y = 0 := expNegInvGlue.zero_of_nonpos (by nlinarith [hy'])
      ext i; fin_cases i <;> simp [witnessM0, hs]
    · refine Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : (1 : ℝ) < x)) fun y hy ↦ ?_
      have hy' : 1 < y := hy
      have hs : smoothBump y = 0 := expNegInvGlue.zero_of_nonpos (by nlinarith [hy'])
      ext i; fin_cases i <;> simp [witnessM0, hs]
  have hd0 : deriv witnessM0 x = 0 :=
    ((witnessM0_contDiff.differentiable (by norm_num) x).hasDerivAt.congr_of_eventuallyEq
      (Filter.EventuallyEq.symm hnhds)).unique (hasDerivAt_const x 0)
  simp [witnessM1, witnessM0_supp hx, hd0]

private noncomputable def witnessM (x t : ℝ) : Fin 2 → ℝ :=
  witnessM0 x + t • witnessM1 x

private lemma witnessM_contDiff : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry witnessM) :=
  (witnessM0_contDiff.comp contDiff_fst).add
    (contDiff_snd.smul (witnessM1_contDiff.comp contDiff_fst))

private lemma witnessM_supp : ∀ x ∉ Ioo (-2 : ℝ) 2, ∀ t, witnessM x t = 0 := fun x hx t ↦ by
  simp [witnessM, witnessM0_supp hx, witnessM1_supp hx]

private lemma witnessM_hasDerivAt_t :
    ∀ x t, HasDerivAt (fun s ↦ witnessM x s) (witnessM1 x) t := fun x t ↦ by
  simpa [witnessM] using ((hasDerivAt_id t).smul_const (witnessM1 x)).const_add (witnessM0 x)

private lemma witnessM_hasDerivAt_x :
    ∀ x, HasDerivAt (fun y ↦ witnessM y 0) (deriv witnessM0 x) x := fun x ↦ by
  simpa [witnessM] using (witnessM0_contDiff.differentiable (by norm_num) x).hasDerivAt

private lemma witnessM_pde :
    ∀ x,
      let u : ℝ → ℝ :=
        greenPotentialU (fun y ↦ minkowskiBilin (witnessM y 0) (minkowskiFrame.basis 0))
      let v : ℝ → (Fin 2 → ℝ) := greenFieldV minkowskiFrame 0 (fun y ↦ witnessM y 0)
      witnessM1 x = deriv u x • witnessM x 0 + u x • deriv witnessM0 x +
        deriv u x • witnessM x 0 +
        minkowskiBilin (v x) (witnessM x 0) • minkowskiFrame.basis 0 -
        minkowskiBilin (witnessM x 0) (minkowskiFrame.basis 0) • v x := fun x ↦ by
  simp [witnessM, witnessM1]

private lemma witnessM_transverse_deriv :
    let u : ℝ → ℝ :=
      greenPotentialU (fun y ↦ minkowskiBilin (witnessM y 0) (minkowskiFrame.basis 0))
    let v₂ : ℝ → ℝ := greenPotentialV (fun y ↦ minkowskiFrame.basis.repr (witnessM y 0) 1)
    HasDerivAt (fun t ↦ ∫ x, minkowskiFrame.basis.repr (witnessM x t) 1)
      (2 * ∫ x, u x * v₂ x) 0 := by
  have hMt_cont : Continuous (Function.uncurry fun (x _ : ℝ) ↦ witnessM1 x) :=
    witnessM1_contDiff.continuous.comp continuous_fst
  have h := transverse_mass_nonconserved_deriv minkowskiFrame (by decide : (1 : Fin 2) ≠ 0)
    (M := witnessM) (M_x := fun x _ ↦ deriv witnessM0 x) (M_t := fun x _ ↦ witnessM1 x)
    (by norm_num) witnessM_supp witnessM_contDiff.continuous hMt_cont
    witnessM_hasDerivAt_t 0 witnessM_hasDerivAt_x
    (witnessM0_contDiff.continuous_deriv (by norm_num)) (fun x ↦ by simp [witnessM, witnessM1])
  exact h.1

private lemma witnessM_integrals_neg :
    let u : ℝ → ℝ :=
      greenPotentialU (fun y ↦ minkowskiBilin (witnessM y 0) (minkowskiFrame.basis 0))
    let v₂ : ℝ → ℝ := greenPotentialV (fun y ↦ minkowskiFrame.basis.repr (witnessM y 0) 1)
    ∫ x, u x * v₂ x < 0 ∧ ∫ x, deriv u x * deriv v₂ x < 0 := by
  intro u v₂
  have hu_eq : u = greenPotentialU smoothBump := by
    dsimp only [u]
    exact congrArg greenPotentialU (funext fun y ↦ by simp [witnessM, witnessM0])
  have hv_eq : v₂ = greenPotentialV (fun y ↦ y * smoothBump y) := by
    dsimp only [v₂]
    exact congrArg greenPotentialV (funext fun y ↦ by simp [witnessM, witnessM0])
  rw [hu_eq, hv_eq]
  exact witness_integrals_neg

/-- Existence of non-conserved transverse mass: there exists a smooth (`C^∞`) compactly
supported family `M(x, t)` in `ℝ²` satisfying the `α = 1` evolution equation at `t = 0` whose
transverse mass derivative `d/dt ∫ x, m₂(x, t) dx` at `t = 0` is strictly nonzero. -/
theorem exists_transverse_mass_nonconserved :
    ∃ (M M_x M_t : ℝ → ℝ → (Fin 2 → ℝ)),
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry M) ∧
      (∀ x ∉ Ioo (-2 : ℝ) 2, ∀ t, M x t = 0) ∧
      (∀ x t, HasDerivAt (fun s ↦ M x s) (M_t x t) t) ∧
      (∀ x, HasDerivAt (fun y ↦ M y 0) (M_x x 0) x) ∧
      (∀ x,
        let u : ℝ → ℝ := greenPotentialU (fun y ↦ minkowskiBilin (M y 0) (minkowskiFrame.basis 0))
        let v : ℝ → (Fin 2 → ℝ) := greenFieldV minkowskiFrame 0 (fun y ↦ M y 0)
        M_t x 0 = deriv u x • M x 0 + u x • M_x x 0 + deriv u x • M x 0 +
          minkowskiBilin (v x) (M x 0) • minkowskiFrame.basis 0 -
          minkowskiBilin (M x 0) (minkowskiFrame.basis 0) • v x) ∧
      ∃ r : ℝ, r ≠ 0 ∧
        HasDerivAt (fun t ↦ ∫ x, minkowskiFrame.basis.repr (M x t) 1) r 0 := by
  obtain ⟨hI_neg, _⟩ := witnessM_integrals_neg
  exact ⟨witnessM, fun x _ ↦ deriv witnessM0 x, fun x _ ↦ witnessM1 x,
    witnessM_contDiff, witnessM_supp, witnessM_hasDerivAt_t, witnessM_hasDerivAt_x, witnessM_pde,
    _, by linarith, witnessM_transverse_deriv⟩

/-- Transverse mass rate counterexample: there exists a smooth (`C^∞`) compactly supported family
`M(x, t)` in `ℝ²` satisfying the `α = 1` evolution equation at `t = 0` such that the exact
transverse mass rate `d/dt ∫ x, m₂(x, t) dx = 2 ∫ x, u(x) v₂(x) dx` differs strictly from both
`(1 / 2) ∫ x, u_x(x) v_{2,x}(x) dx + 2 ∫ x, u(x) v₂(x) dx` and
`ε₂ ((1 / 2) ∫ x, u_x(x) v_{2,x}(x) dx + 2 ∫ x, u(x) v₂(x) dx)` (`ε₂ = -1`), and
`∫ x, ((u_xx(x) - 4 u(x)) / 2) v₂(x) dx ≠`
`(1 / 2) ∫ x, u_x(x) v_{2,x}(x) dx + 2 ∫ x, u(x) v₂(x) dx`. -/
theorem remark_transverse_rate_counterexample :
    ∃ (M M_x M_t : ℝ → ℝ → (Fin 2 → ℝ)),
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry M) ∧
      (∀ x ∉ Ioo (-2 : ℝ) 2, ∀ t, M x t = 0) ∧
      (∀ x t, HasDerivAt (fun s ↦ M x s) (M_t x t) t) ∧
      (∀ x, HasDerivAt (fun y ↦ M y 0) (M_x x 0) x) ∧
      (∀ x,
        let u : ℝ → ℝ := greenPotentialU (fun y ↦ minkowskiBilin (M y 0) (minkowskiFrame.basis 0))
        let v : ℝ → (Fin 2 → ℝ) := greenFieldV minkowskiFrame 0 (fun y ↦ M y 0)
        M_t x 0 = deriv u x • M x 0 + u x • M_x x 0 + deriv u x • M x 0 +
          minkowskiBilin (v x) (M x 0) • minkowskiFrame.basis 0 -
          minkowskiBilin (M x 0) (minkowskiFrame.basis 0) • v x) ∧
      let u : ℝ → ℝ := greenPotentialU (fun y ↦ minkowskiBilin (M y 0) (minkowskiFrame.basis 0))
      let v₂ : ℝ → ℝ := greenPotentialV (fun y ↦ minkowskiFrame.basis.repr (M y 0) 1)
      HasDerivAt (fun t ↦ ∫ x, minkowskiFrame.basis.repr (M x t) 1)
        (2 * ∫ x, u x * v₂ x) 0 ∧
      2 * ∫ x, u x * v₂ x ≠
        (1 / 2 : ℝ) * (∫ x, deriv u x * deriv v₂ x) + 2 * ∫ x, u x * v₂ x ∧
      2 * ∫ x, u x * v₂ x ≠
        minkowskiFrame.sign 1 *
          ((1 / 2 : ℝ) * (∫ x, deriv u x * deriv v₂ x) + 2 * ∫ x, u x * v₂ x) ∧
      ∫ x, ((deriv (deriv u) x - 4 * u x) / 2) * v₂ x ≠
        (1 / 2 : ℝ) * (∫ x, deriv u x * deriv v₂ x) + 2 * ∫ x, u x * v₂ x := by
  refine ⟨witnessM, fun x _ ↦ deriv witnessM0 x, fun x _ ↦ witnessM1 x,
    witnessM_contDiff, witnessM_supp, witnessM_hasDerivAt_t, witnessM_hasDerivAt_x,
    witnessM_pde, witnessM_transverse_deriv, ?_⟩
  obtain ⟨hI2, hI1⟩ := witnessM_integrals_neg
  have hm₁_supp : ∀ y ∉ Ioo (-2 : ℝ) 2,
      minkowskiBilin (witnessM y 0) (minkowskiFrame.basis 0) = 0 := fun y hy ↦ by
    rw [witnessM_supp y hy 0, map_zero, LinearMap.zero_apply]
  have hm₂_supp : ∀ y ∉ Ioo (-2 : ℝ) 2,
      minkowskiFrame.basis.repr (witnessM y 0) 1 = 0 := fun y hy ↦ by
    rw [witnessM_supp y hy 0, map_zero]; rfl
  have hm₁_cont : Continuous (fun y ↦ minkowskiBilin (witnessM y 0) (minkowskiFrame.basis 0)) := by
    have heq : (fun y ↦ minkowskiBilin (witnessM y 0) (minkowskiFrame.basis 0)) = smoothBump :=
      funext fun y ↦ by simp [witnessM, witnessM0]
    rw [heq]; exact smoothBump_contDiff.continuous
  have hm₂_cont : Continuous (fun y ↦ minkowskiFrame.basis.repr (witnessM y 0) 1) := by
    have heq : (fun y ↦ minkowskiFrame.basis.repr (witnessM y 0) 1) =
        fun y ↦ y * smoothBump y :=
      funext fun y ↦ by simp [witnessM, witnessM0]
    rw [heq]; exact continuous_id.mul smoothBump_contDiff.continuous
  have hibp := last_term_transverse_integral (by norm_num) hm₁_cont hm₁_supp hm₂_cont hm₂_supp
  have hsign1 : minkowskiFrame.sign 1 = -1 := by simp
  refine ⟨by linarith, by rw [hsign1]; linarith, ?_⟩
  dsimp only at hibp
  linarith [hibp]

end Papers.arxiv_2509_14639
