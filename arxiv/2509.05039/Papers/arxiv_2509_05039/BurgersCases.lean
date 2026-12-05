module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Huang, Christian Rohde, "Numerical
   approximations to statistical conservation laws for scalar hyperbolic equations",
   arXiv:2509.05039, https://arxiv.org/abs/2509.05039. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ParabolicPositivity
public import PaperLib.Analysis.PDE.PeriodicBurgers
public import PaperLib.Analysis.PDE.ViscousBurgers
public import Papers.arxiv_2509_05039.ParametricMonotonicity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.Basic

/-!
# Case II Odd-Symmetric Viscous Burgers and Cole–Hopf Formula

Formalization of Section 5.2 (, lines 616–655) of Qian Huang and Christian
Rohde, *Numerical approximations to statistical conservation laws for scalar hyperbolic equations*
(`arXiv:2509.05039`, `SPP_scalar.tex`). Section 6 numerical
benchmarks are formalized in
`Papers/arxiv_2509_05039/BurgersNumerical.lean`.

## Main declarations

* **Case II odd symmetry & parabolic monotonicity**:
  `oddReflectedBurgers`, `isClassicalViscousBurgersOn_oddReflectedBurgers`,
  `case2_burgers_odd_reflection`, `case2_paramDeriv_strictPos_of_nonneg`,
  `case2_paramDeriv_strictNeg_of_nonpos`, `woodBurgersCase2Witness`.
* **Eigenfunction bound, Oleinik support bound, boundary Dirac law & initial drift
  (`lines 636–640`)**: `case2_paramDeriv_eigenfunction_lower_bound`,
  `exists_pos_sin_le_of_boundary_deriv`, `case2_oleinik_upper_bound`, `analyticParamCDF`,
  `analyticParamPDF`, `case2_analyticParamCDF_eq_one_and_PDF_eq_zero`,
  `case2_boundary_dirac_law`, `case2_init_drift_eq_neg_eps_mul`,
  `case2_init_drift_missing_eps_witness`.
* **Cole–Hopf**:
  `coleHopfBurgers`, `isClassicalViscousBurgersOn_coleHopfBurgers`, `deriv_coleHopfBurgers_space`,
  `deriv_deriv_coleHopfBurgers_space`, `coleHopfInitPotential`,
  `periodic_coleHopfInitPotential_iff`, `periodic_coleHopfInitPotential_case2`,
  `not_periodic_coleHopfInitPotential_case1_witness`, `coleHopfFourierMode`,
  `coleHopfFourierMode_heat_eq_and_periodic`.

## Errata handled

* `line 637` reuses $\epsilon$ as a small constant in $w - \epsilon e^{-K t} \varphi \ge 0$
  alongside the viscosity $\epsilon$; formalized with explicit constant $c_0 > 0$.
* `line 640` omits the viscosity factor $\varepsilon > 0$ in $m(0, x, v) = -\varepsilon v$;
  restored and witnessed by `case2_init_drift_missing_eps_witness`.
* `rem:cole_hopf` (, `line 649`): for Case I,
  $\phi_0(x; \varepsilon, \xi)$ is $2\pi$-periodic iff $\int_0^{2\pi} u_0 = 0$, so periodicity holds
  for all $\xi$ in Case II (`periodic_coleHopfInitPotential_case2`) and fails in Case I whenever
  $\xi \ne 0$ (`not_periodic_coleHopfInitPotential_case1_witness`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_05039

open Filter MeasureTheory Set Topology

/-! ### Private 1D Linearized Burgers PDE Helpers -/

section PrivateHelpers

/-- Linearized 1D viscous Burgers equation obtained by differentiating
`∂_t u - ε ∂_x^2 u + u ∂_x u = 0` with respect to the initial-data parameter `ξ`. -/
private theorem linearized_burgers1D_pde {u : ℝ → ℝ → ℝ → ℝ} {ε t x ξ : ℝ}
    (hu_t : ContDiffAt ℝ 2 (Function.uncurry fun r η ↦ u r x η) (t, ξ))
    (hu_x : ContDiffAt ℝ 3 (Function.uncurry fun η y ↦ u t y η) (ξ, x))
    (hpde : ∀ η, deriv (fun r ↦ u r x η) t - ε * deriv (deriv (fun y ↦ u t y η)) x +
      u t x η * deriv (fun y ↦ u t y η) x = 0) :
    let z : ℝ → ℝ → ℝ := fun r y ↦ deriv (fun η ↦ u r y η) ξ
    deriv (fun r ↦ z r x) t - ε * deriv (deriv (z t)) x +
      u t x ξ * deriv (z t) x + deriv (fun y ↦ u t y ξ) x * z t x = 0 := by
  intro z
  let F : ℝ × ℝ → ℝ := Function.uncurry fun η y ↦ u t y η
  have hdt : HasDerivAt (fun η ↦ deriv (fun r ↦ u r x η) t) (deriv (fun r ↦ z r x) t) ξ := by
    have hswap : ContDiffAt ℝ 2 (Function.uncurry fun η r ↦ u r x η) (ξ, t) :=
      hu_t.comp (ξ, t) (contDiffAt_snd.prodMk contDiffAt_fst)
    have hcomm := deriv_deriv_comm (by simpa only [minSmoothness_of_isRCLikeNormedField] using
      hswap : ContDiffAt ℝ (minSmoothness ℝ 2) (Function.uncurry fun η r ↦ u r x η) (ξ, t))
    dsimp only [Function.uncurry] at hcomm
    rw [← hcomm]; exact hswap.differentiableAt_deriv_snd.hasDerivAt
  obtain ⟨w, hw, hFw⟩ := hu_x.contDiffOn le_rfl (by simp)
  obtain ⟨w₀, hw₀_sub, hw₀_open, hx₀⟩ := mem_nhds_iff.mp hw
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp (hw₀_open.mem_nhds hx₀)
  have hcd2 : ∀ η ∈ U, ∀ y ∈ V, ContDiffAt ℝ 2 F (η, y) := fun η hη y hy ↦
    (((hFw.mono hw₀_sub) _ (hUV ⟨hη, hy⟩)).contDiffAt
      (hw₀_open.mem_nhds (hUV ⟨hη, hy⟩))).of_le (by norm_num)
  let G : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ F p (0, 1)
  have hG_cd : ContDiffAt ℝ 2 G (ξ, x) :=
    (hu_x.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hG_eq : ∀ η ∈ U, ∀ y ∈ V, G (η, y) = deriv (fun y' ↦ u t y' η) y := fun η hη y hy ↦ by
    have hts := congrArg (· (1 : ℝ))
      (fderiv_timeSlice ((hcd2 η hη y hy).differentiableAt (by norm_num)))
    dsimp only [G]; rw [← spatialFDeriv_apply, ← hts, fderiv_apply_one_eq_deriv]; rfl
  have hdx_comm : deriv (fun η ↦ deriv (fun y ↦ u t y η) x) ξ = deriv (z t) x := by
    have hu2 : ContDiffAt ℝ (minSmoothness ℝ 2) F (ξ, x) := by
      rw [minSmoothness_of_isRCLikeNormedField]; exact hu_x.of_le (by norm_num)
    have hc := deriv_deriv_comm hu2
    dsimp only [z, F, Function.uncurry] at hc ⊢; exact hc
  have hdx : HasDerivAt (fun η ↦ deriv (fun y ↦ u t y η) x) (deriv (z t) x) ξ := by
    rw [← hdx_comm]; exact (hu_x.of_le (by norm_num)).differentiableAt_deriv_snd.hasDerivAt
  have hdu : HasDerivAt (fun η ↦ u t x η) (z t x) ξ :=
    (show DifferentiableAt ℝ (fun η ↦ u t x η) ξ from
      (hu_x.differentiableAt (by norm_num)).comp (g := F) (f := fun η : ℝ ↦ (η, x)) ξ
        ((hasDerivAt_id ξ).differentiableAt.prodMk
          (hasDerivAt_const ξ x).differentiableAt)).hasDerivAt
  have hdxx : HasDerivAt (fun η ↦ deriv (deriv (fun y ↦ u t y η)) x)
      (deriv (deriv (z t)) x) ξ := by
    have hG_ev : (fun η ↦ deriv (fun y ↦ G (η, y)) x) =ᶠ[𝓝 ξ]
        fun η ↦ deriv (deriv (fun y' ↦ u t y' η)) x := by
      filter_upwards [hU] with η hη
      exact Filter.EventuallyEq.deriv_eq (Filter.Eventually.mono hV fun y hy ↦ hG_eq η hη y hy)
    have hG_z : (fun y ↦ deriv (fun η ↦ G (η, y)) ξ) =ᶠ[𝓝 x] deriv (z t) := by
      filter_upwards [hV] with y hy
      have h1 : (fun η ↦ G (η, y)) =ᶠ[𝓝 ξ] fun η ↦ deriv (fun y' ↦ F (η, y')) y := by
        filter_upwards [hU] with η hη
        exact hG_eq η hη y hy
      have hcd_y : ContDiffAt ℝ (minSmoothness ℝ 2) F (ξ, y) := by
        rw [minSmoothness_of_isRCLikeNormedField]; exact hcd2 ξ (mem_of_mem_nhds hU) y hy
      rw [h1.deriv_eq]; exact deriv_deriv_comm hcd_y
    have hG2 : ContDiffAt ℝ (minSmoothness ℝ 2) G (ξ, x) := by
      rw [minSmoothness_of_isRCLikeNormedField]; exact hG_cd
    have hdd : HasDerivAt (fun η ↦ deriv (fun y ↦ G (η, y)) x)
        (deriv (fun η ↦ deriv (fun y ↦ G (η, y)) x) ξ) ξ :=
      hG_cd.differentiableAt_deriv_snd.hasDerivAt
    rw [deriv_deriv_comm hG2, hG_z.deriv_eq] at hdd
    exact hdd.congr_of_eventuallyEq hG_ev.symm
  have hsum := ((hdt.fun_sub (hdxx.const_mul ε)).fun_add (hdu.fun_mul hdx)).deriv
  rw [show (fun η ↦ deriv (fun r ↦ u r x η) t - ε * deriv (deriv (fun y ↦ u t y η)) x +
      u t x η * deriv (fun y ↦ u t y η) x) = fun _ ↦ (0 : ℝ) from funext hpde,
    deriv_const] at hsum
  linear_combination -hsum

end PrivateHelpers

/-! ### 1. Case II Odd-Reflection Symmetry and Parabolic Monotonicity (`subsec:case_2`) -/

section CaseIIOddSymmetry

/-- Odd reflection `x ↦ -u₀ (2π - x) t` about `x = π` in `(x, t)` argument order matching
`TauCeti.PDE.IsClassicalViscousBurgersOn`. -/
@[expose] def oddReflectedBurgers (u₀ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -u₀ (2 * Real.pi - x) t

lemma oddReflectedBurgers_def (u₀ : ℝ → ℝ → ℝ) :
    oddReflectedBurgers u₀ = fun x t ↦ -u₀ (2 * Real.pi - x) t := rfl

@[simp]
lemma oddReflectedBurgers_apply (u₀ : ℝ → ℝ → ℝ) (x t : ℝ) :
    oddReflectedBurgers u₀ x t = -u₀ (2 * Real.pi - x) t := rfl

private lemma hasDerivAt_oddReflectedBurgers_space {u₀ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hdx : DifferentiableAt ℝ (fun y ↦ u₀ y t) (2 * Real.pi - x)) :
    HasDerivAt (fun y ↦ oddReflectedBurgers u₀ y t)
      (deriv (fun y ↦ u₀ y t) (2 * Real.pi - x)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi - y) (-1) x :=
    ((hasDerivAt_const x (2 * Real.pi)).sub (hasDerivAt_id x)).congr_deriv (by ring)
  have hc := (hdx.hasDerivAt.comp x h1).neg
  dsimp only [Function.comp_def] at hc; exact hc.congr_deriv (by ring)

/-- Odd reflection about `x = π` preserves classical solutions of the 1D viscous Burgers equation
on `ℝ × I`. -/
theorem isClassicalViscousBurgersOn_oddReflectedBurgers {ε : ℝ} {u₀ : ℝ → ℝ → ℝ} {I : Set ℝ}
    (hu₀ : TauCeti.PDE.IsClassicalViscousBurgersOn ε u₀ Set.univ I) :
    TauCeti.PDE.IsClassicalViscousBurgersOn ε (oddReflectedBurgers u₀) Set.univ I := by
  refine ⟨hu₀.1, fun x _ t ht ↦ ?_⟩
  obtain ⟨hdx, hdxx, hdt, hres⟩ := hu₀.2 (2 * Real.pi - x) (mem_univ _) t ht
  have hx_refl := hasDerivAt_oddReflectedBurgers_space hdx
  have hdx_eq : deriv (fun y ↦ oddReflectedBurgers u₀ y t) =
      fun y ↦ deriv (fun z ↦ u₀ z t) (2 * Real.pi - y) := funext fun y ↦
    (hasDerivAt_oddReflectedBurgers_space (hu₀.2 (2 * Real.pi - y) (mem_univ _) t ht).1).deriv
  have hdxx_refl : HasDerivAt (deriv (fun y ↦ oddReflectedBurgers u₀ y t))
      (-deriv (deriv (fun z ↦ u₀ z t)) (2 * Real.pi - x)) x := by
    rw [hdx_eq]
    have h1 : HasDerivAt (fun z : ℝ ↦ 2 * Real.pi - z) (-1) x :=
      ((hasDerivAt_const x (2 * Real.pi)).sub (hasDerivAt_id x)).congr_deriv (by ring)
    have hc := hdxx.hasDerivAt.comp x h1
    dsimp only [Function.comp_def] at hc; exact hc.congr_deriv (by ring)
  have ht_refl : HasDerivAt (fun s ↦ oddReflectedBurgers u₀ x s)
      (-deriv (fun s ↦ u₀ (2 * Real.pi - x) s) t) t := hdt.hasDerivAt.neg
  refine ⟨hx_refl.differentiableAt, hdxx_refl.differentiableAt, ht_refl.differentiableAt, ?_⟩
  rw [TauCeti.PDE.viscousBurgersResidual_apply, ht_refl.deriv, hx_refl.deriv, hdxx_refl.deriv,
    oddReflectedBurgers_apply]
  rw [TauCeti.PDE.viscousBurgersResidual_apply] at hres; linear_combination -hres

/-- **Odd-reflection invariance in Case II**:
any bounded classical viscous Burgers solution `u(t, x, ξ)` with `u(0, x, ξ) = ξ * s(x)` and
`s(x) = -s(2π - x)` satisfies `u(t, x, ξ) = -u(t, 2π - x, ξ)` and `u(t, π, ξ) = 0` on `[0, T]`,
as well as `u(t, 0, ξ) = u(t, 2π, ξ) = 0` when `2π`-periodic in `x`. -/
theorem case2_burgers_odd_reflection {ε T : ℝ} {u : ℝ → ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hu_sol : ∀ ξ, TauCeti.PDE.IsClassicalViscousBurgersOn ε (fun y r ↦ u r y ξ)
      Set.univ (Ioo 0 T))
    (hu_cont : ∀ ξ, ContinuousOn (Function.uncurry fun y r ↦ u r y ξ) (Set.univ ×ˢ Icc 0 T))
    (hu_c2 : ∀ ξ x, ∀ t ∈ Ioo 0 T, ContDiffAt ℝ 2 (fun y ↦ u t y ξ) x)
    (hu_bdd : ∀ ξ, Bornology.IsBounded (Function.uncurry (fun y r ↦ u r y ξ) ''
      (Set.univ ×ˢ Icc 0 T)))
    (hu_dx_bdd : ∀ ξ, ∃ M_x, ∀ x, ∀ t ∈ Ioo 0 T, |deriv (fun y ↦ u t y ξ) x| ≤ M_x)
    (hinit : ∀ x ξ, u 0 x ξ = ξ * s x) (hs_odd : ∀ x, s x = -s (2 * Real.pi - x)) :
    (∀ ξ x, ∀ t ∈ Icc 0 T, u t x ξ = -u t (2 * Real.pi - x) ξ) ∧
      (∀ ξ, ∀ t ∈ Icc 0 T, u t Real.pi ξ = 0) ∧
      ((∀ ξ, ∀ t ∈ Icc 0 T, ∀ x, u t (x + 2 * Real.pi) ξ = u t x ξ) →
        ∀ ξ, ∀ t ∈ Icc 0 T, u t 0 ξ = 0 ∧ u t (2 * Real.pi) ξ = 0) := by
  have hodd : ∀ ξ x, ∀ t ∈ Icc 0 T, u t x ξ = -u t (2 * Real.pi - x) ξ := by
    intro ξ x t ht
    let u₀ : ℝ → ℝ → ℝ := fun y r ↦ u r y ξ
    let u₁ : ℝ → ℝ → ℝ := oddReflectedBurgers u₀
    have hu₁_sol := isClassicalViscousBurgersOn_oddReflectedBurgers (hu_sol ξ)
    have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (2 * Real.pi - p.1, p.2))
        (univ ×ˢ Icc 0 T) (univ ×ˢ Icc 0 T) := fun _ hp ↦ ⟨mem_univ _, hp.2⟩
    have hu₁_cont : ContinuousOn (Function.uncurry u₁) (Set.univ ×ˢ Icc 0 T) :=
      ((hu_cont ξ).comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
        hmaps).neg
    have hu₁_c2 : ∀ y, ∀ r ∈ Ioo 0 T, ContDiffAt ℝ 2 (fun z ↦ u₁ z r) y := fun y r hr ↦
      ((hu_c2 ξ (2 * Real.pi - y) r hr).comp y (contDiffAt_const.sub contDiffAt_id)).neg
    have hu₁_bdd : Bornology.IsBounded (Function.uncurry u₁ '' (Set.univ ×ˢ Icc 0 T)) := by
      obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (hu_bdd ξ)
      refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
      rintro _ ⟨⟨y, r⟩, ⟨_, hr⟩, rfl⟩
      have hm := hM (u₀ (2 * Real.pi - y) r) ⟨(2 * Real.pi - y, r), ⟨mem_univ _, hr⟩, rfl⟩
      simpa only [Function.uncurry_apply_pair, u₁, oddReflectedBurgers_apply, norm_neg] using hm
    exact (eqOn_galileanShift_of_isClassicalViscousBurgersOn (hu_sol ξ) hu₁_sol (hu_cont ξ)
      hu₁_cont (hu_c2 ξ) hu₁_c2 (hu_bdd ξ) hu₁_bdd (hu_dx_bdd ξ)
      (fun y ↦ by dsimp [u₁, u₀]; simp [hinit, hs_odd y]) x t ht).symm
  have hpi : ∀ ξ, ∀ t ∈ Icc 0 T, u t Real.pi ξ = 0 := fun ξ t ht ↦ by
    have h := hodd ξ Real.pi t ht
    rw [show 2 * Real.pi - Real.pi = Real.pi by ring] at h; linarith
  refine ⟨hodd, hpi, fun hper ξ t ht ↦ ?_⟩
  have h0 := hodd ξ 0 t ht
  rw [sub_zero, ← zero_add (2 * Real.pi), hper ξ t ht 0] at h0
  have hz : u t 0 ξ = 0 := by linarith
  exact ⟨hz, by rw [← zero_add (2 * Real.pi), hper ξ t ht 0, hz]⟩

/-- 1D weak parabolic comparison on `[0, T] × [a, b]` using a lower bound `-Λ ≤ C(t, x)`
(`C` may be negative, so we damp `U(t, x) = exp(-(Λ + 1) t) * (u t x - v t x)` and apply
`TauCeti.le_of_deriv_nonpos_of_isLocalMax_le_parabolicBoundary`). -/
private lemma weak_parabolic_le_on_Icc {ε Λ a b T : ℝ} (hε : 0 < ε) (hab : a < b) (_hT : 0 < T)
    {B C u v : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ Icc a b))
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ Icc a b))
    (hu_dt : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo a b, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hv_dt : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo a b, DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hu_c2 : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo a b, ContDiffAt ℝ 2 (u t) x)
    (hv_c2 : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo a b, ContDiffAt ℝ 2 (v t) x)
    (hC_lb : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo a b, -Λ ≤ C t x)
    (hpde : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo a b,
      deriv (fun s ↦ u s x) t - ε * deriv (deriv (u t)) x + B t x * deriv (u t) x +
        C t x * u t x ≤
      deriv (fun s ↦ v s x) t - ε * deriv (deriv (v t)) x + B t x * deriv (v t) x +
        C t x * v t x)
    (hinit : ∀ x ∈ Icc a b, u 0 x ≤ v 0 x)
    (hleft : ∀ t ∈ Icc 0 T, u t a ≤ v t a) (hright : ∀ t ∈ Icc 0 T, u t b ≤ v t b) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, u t x ≤ v t x := by
  let α : ℝ := Λ + 1
  let U : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (-α * t) * (u t x - v t x)
  have hU_cont : ContinuousOn (Function.uncurry U) (Icc 0 T ×ˢ Icc a b) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.mul
      (hu_cont.sub hv_cont)
  have hU_le : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, U t x ≤ 0 := by
    refine fun t ht x hx ↦ TauCeti.le_of_deriv_nonpos_of_isLocalMax_le_parabolicBoundary
      (K := Icc a b) (T := T) (u := U) isCompact_Icc hU_cont ?_ ?_ ?_ ?_ ht hx
    · intro s hs y hy
      rw [interior_Icc] at hy
      exact ((differentiableAt_id.const_mul (-α)).exp).mul
        ((hu_dt s hs y hy).sub (hv_dt s hs y hy))
    · intro s hs y hy hmax hm_pos
      rw [interior_Icc] at hy
      have he : HasDerivAt (fun r : ℝ ↦ Real.exp (-α * r)) (-α * Real.exp (-α * s)) s :=
        ((hasDerivAt_id s).const_mul (-α)).exp.congr_deriv (by simp only [id_eq]; ring)
      have hU_dt : deriv (fun r ↦ U r y) s = Real.exp (-α * s) *
          ((deriv (fun r ↦ u r y) s - deriv (fun r ↦ v r y) s) - α * (u s y - v s y)) := by
        rw [(he.fun_mul ((hu_dt s hs y hy).hasDerivAt.fun_sub
          (hv_dt s hs y hy).hasDerivAt)).deriv]; ring
      have hcd_diff : ContDiffAt ℝ 2 (fun z ↦ u s z - v s z) y :=
        (hu_c2 s hs y hy).sub (hv_c2 s hs y hy)
      have hU_cd : ContDiffAt ℝ 2 (U s) y := contDiffAt_const.mul hcd_diff
      have hU_dx0 : deriv (U s) y = 0 := hmax.deriv_eq_zero
      have hU_dxx : deriv (deriv (U s)) y ≤ 0 :=
        TauCeti.deriv_deriv_nonpos_of_isLocalMax
          ((hU_cd.differentiableAt (by norm_num)).continuousAt) hmax
      have he_pos : 0 < Real.exp (-α * s) := Real.exp_pos _
      have hdiff_pos : 0 < u s y - v s y := by
        dsimp only [U] at hm_pos; exact pos_of_mul_pos_right hm_pos he_pos.le
      have hdx_sub : deriv (u s) y - deriv (v s) y = 0 := by
        have h1 : deriv (U s) y = Real.exp (-α * s) * (deriv (u s) y - deriv (v s) y) := by
          change deriv (fun z ↦ Real.exp (-α * s) * (u s z - v s z)) y = _
          rw [deriv_const_mul _ (hcd_diff.differentiableAt (by norm_num)),
            deriv_fun_sub ((hu_c2 s hs y hy).differentiableAt (by norm_num))
              ((hv_c2 s hs y hy).differentiableAt (by norm_num))]
        rw [hU_dx0] at h1; exact (mul_eq_zero.mp h1.symm).resolve_left he_pos.ne'
      have hdxx_sub : deriv (deriv (u s)) y - deriv (deriv (v s)) y ≤ 0 := by
        have hdx_eq : deriv (U s) =
            fun z ↦ Real.exp (-α * s) * deriv (fun z' ↦ u s z' - v s z') z :=
          funext fun z ↦ deriv_const_mul_field (Real.exp (-α * s))
        have h2 : deriv (deriv (U s)) y =
            Real.exp (-α * s) * (deriv (deriv (u s)) y - deriv (deriv (v s)) y) := by
          rw [hdx_eq, deriv_const_mul_field]
          have hsub_eq : (fun z ↦ deriv (fun z' ↦ u s z' - v s z') z) =ᶠ[𝓝 y]
              fun z ↦ deriv (u s) z - deriv (v s) z := by
            filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
            exact deriv_fun_sub ((hu_c2 s hs z hz).differentiableAt (by norm_num))
              ((hv_c2 s hs z hz).differentiableAt (by norm_num))
          have hu_d1 : DifferentiableAt ℝ (deriv (u s)) y :=
            ((hu_c2 s hs y hy).derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
          have hv_d1 : DifferentiableAt ℝ (deriv (v s)) y :=
            ((hv_c2 s hs y hy).derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
          rw [hsub_eq.deriv_eq, deriv_fun_sub hu_d1 hv_d1]
        by_contra! hlt
        exact (mul_pos he_pos hlt).not_ge (h2 ▸ hU_dxx)
      rw [hU_dt]
      refine mul_nonpos_of_nonneg_of_nonpos he_pos.le ?_
      have hC_pos : 0 ≤ α + C s y := by dsimp [α]; linarith [hC_lb s hs y hy]
      have hdx_eq' : deriv (u s) y = deriv (v s) y := sub_eq_zero.mp hdx_sub
      have hpde_s := hpde s hs y hy
      rw [hdx_eq'] at hpde_s
      have hC_diff : C s y * u s y - C s y * v s y = C s y * (u s y - v s y) := by ring
      have heps_diff : ε * deriv (deriv (u s)) y - ε * deriv (deriv (v s)) y =
          ε * (deriv (deriv (u s)) y - deriv (deriv (v s)) y) := by ring
      have h1 : ε * (deriv (deriv (u s)) y - deriv (deriv (v s)) y) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hε.le hdxx_sub
      have h2 : 0 ≤ (α + C s y) * (u s y - v s y) := mul_nonneg hC_pos hdiff_pos.le
      nlinarith
    · intro y hy; simpa [U] using sub_nonpos.mpr (hinit y hy)
    · intro s hs y hy
      rw [frontier_Icc hab.le] at hy
      rcases hy with rfl | rfl
      · exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hleft s hs))
      · exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hright s hs))
  intro t ht x hx
  by_contra! hlt
  exact (mul_pos (Real.exp_pos (-α * t)) (sub_pos.mpr hlt)).not_ge (hU_le t ht x hx)

/-- **Proposition 5.2 (, nonnegative `s` on `(0, π)`)**:
if `u(t, x, ξ)` solves Case II viscous Burgers with odd-symmetric `s` (`s(x) = -s(2π - x)`),
`s ≥ 0` on `(0, π)`, and `s(x₀) > 0` for some `x₀ ∈ (0, π)`, then for every `t ∈ (0, T]` and
`ξ ∈ ℝ`, `∂_ξ u(t, x, ξ) > 0` on `(0, π)` (so `ξ ↦ u(t, x, ξ)` is `StrictMono`) and
`∂_ξ u(t, x, ξ) < 0` on `(π, 2π)` (so `ξ ↦ u(t, x, ξ)` is `StrictAnti`). -/
theorem case2_paramDeriv_strictPos_of_nonneg {ε T : ℝ} {u : ℝ → ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hε : 0 < ε) (hT : 0 < T)
    (hu_sol : ∀ ξ, TauCeti.PDE.IsClassicalViscousBurgersOn ε (fun y r ↦ u r y ξ)
      Set.univ (Ioo 0 T))
    (hu_cont : ∀ ξ, ContinuousOn (Function.uncurry fun y r ↦ u r y ξ) (Set.univ ×ˢ Icc 0 T))
    (hu_dx_cont : ∀ ξ, ContinuousOn
      (Function.uncurry fun t x ↦ deriv (fun y ↦ u t y ξ) x) (Icc 0 T ×ˢ Icc 0 Real.pi))
    (hu_t : ∀ t ∈ Ioc 0 T, ∀ x ξ, ContDiffAt ℝ 2 (Function.uncurry fun r η ↦ u r x η) (t, ξ))
    (hu_x : ∀ t ∈ Ioo 0 T, ∀ x ξ, ContDiffAt ℝ 3 (Function.uncurry fun η y ↦ u t y η) (ξ, x))
    (hz_cont : ∀ ξ, ContinuousOn (Function.uncurry fun t x ↦ deriv (fun η ↦ u t x η) ξ)
      (Icc 0 T ×ˢ Icc 0 Real.pi))
    (hz_c2 : ∀ t ∈ Ioo 0 T, ∀ ξ x, ContDiffAt ℝ 2 (fun y ↦ deriv (fun η ↦ u t y η) ξ) x)
    (hodd : ∀ ξ x, ∀ t ∈ Icc 0 T, u t x ξ = -u t (2 * Real.pi - x) ξ)
    (hbdry : ∀ ξ, ∀ t ∈ Icc 0 T, u t 0 ξ = 0 ∧ u t Real.pi ξ = 0)
    (hinit : ∀ x ξ, u 0 x ξ = ξ * s x)
    (hs_nn : ∀ x ∈ Ioo 0 Real.pi, 0 ≤ s x) (hs_pos : ∃ x₀ ∈ Ioo 0 Real.pi, 0 < s x₀) :
    (∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 Real.pi, ∀ ξ, 0 < deriv (fun η ↦ u t x η) ξ) ∧
      (∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 Real.pi, StrictMono (fun ξ ↦ u t x ξ)) ∧
      (∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo Real.pi (2 * Real.pi), ∀ ξ, deriv (fun η ↦ u t x η) ξ < 0) ∧
      (∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo Real.pi (2 * Real.pi), StrictAnti (fun ξ ↦ u t x ξ)) := by
  have hz_init : ∀ x ξ, deriv (fun η ↦ u 0 x η) ξ = s x := fun x ξ ↦ by
    rw [show (fun η ↦ u 0 x η) = fun η ↦ η * s x from funext fun η ↦ hinit x η]
    exact (((hasDerivAt_id ξ).mul_const (s x)).congr_deriv (by ring)).deriv
  have hz_bdry : ∀ ξ, ∀ t ∈ Icc 0 T,
      deriv (fun η ↦ u t 0 η) ξ = 0 ∧ deriv (fun η ↦ u t Real.pi η) ξ = 0 := fun ξ t ht ↦ by
    rw [show (fun η ↦ u t 0 η) = fun _ ↦ 0 from funext fun η ↦ (hbdry η t ht).1,
      show (fun η ↦ u t Real.pi η) = fun _ ↦ 0 from funext fun η ↦ (hbdry η t ht).2]; simp
  have hpos_left : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 Real.pi, ∀ ξ, 0 < deriv (fun η ↦ u t x η) ξ := by
    intro t ht x hx ξ
    let z : ℝ → ℝ → ℝ := fun r y ↦ deriv (fun η ↦ u r y η) ξ
    let B : ℝ → ℝ → ℝ := fun r y ↦ u r y ξ
    let C : ℝ → ℝ → ℝ := fun r y ↦ deriv (fun y' ↦ u r y' ξ) y
    have hB_cont : ContinuousOn (Function.uncurry B) (Icc 0 T ×ˢ Icc 0 Real.pi) :=
      (hu_cont ξ).comp (continuous_snd.prodMk continuous_fst).continuousOn
        fun _ hp ↦ ⟨mem_univ _, hp.1⟩
    obtain ⟨Mb, hMb_bd⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hB_cont
    obtain ⟨Mc, hMc_bd⟩ :=
      (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hu_dx_cont ξ)
    have hB_le : ∀ r ∈ Ioo 0 T, ∀ y ∈ Ioo 0 Real.pi, |B r y| ≤ max Mb 0 := fun r hr y hy ↦ by
      have h1 : |B r y| ≤ Mb := by
        simpa [Real.norm_eq_abs] using
          hMb_bd (r, y) ⟨Ioo_subset_Icc_self hr, Ioo_subset_Icc_self hy⟩
      exact h1.trans (le_max_left _ _)
    have hC_le : ∀ r ∈ Ioo 0 T, ∀ y ∈ Ioo 0 Real.pi, |C r y| ≤ max Mc 0 := fun r hr y hy ↦ by
      have h1 : |C r y| ≤ Mc := by
        simpa [Real.norm_eq_abs] using
          hMc_bd (r, y) ⟨Ioo_subset_Icc_self hr, Ioo_subset_Icc_self hy⟩
      exact h1.trans (le_max_left _ _)
    have hz_pde : ∀ r ∈ Ioo 0 T, ∀ y ∈ Ioo 0 Real.pi,
        deriv (fun s' ↦ z s' y) r - ε * deriv (deriv (z r)) y +
          B r y * deriv (z r) y + C r y * z r y = 0 := fun r hr y _ ↦
      linearized_burgers1D_pde (hu_t r (Ioo_subset_Ioc_self hr) y ξ) (hu_x r hr y ξ) fun η ↦ by
        have hres := ((hu_sol η).2 y (mem_univ _) r hr).2.2.2
        rwa [TauCeti.PDE.viscousBurgersResidual_apply] at hres
    have hz_nn : ∀ r ∈ Icc 0 T, ∀ y ∈ Icc 0 Real.pi, 0 ≤ z r y :=
      weak_parabolic_le_on_Icc (u := fun _ _ ↦ 0) (v := z) hε Real.pi_pos hT
        continuousOn_const (hz_cont ξ)
        (fun _ _ _ _ ↦ differentiableAt_const 0)
        (fun r hr y _ ↦ (hu_t r (Ioo_subset_Ioc_self hr) y ξ).differentiableAt_deriv_snd)
        (fun _ _ _ _ ↦ contDiffAt_const) (fun r hr y _ ↦ hz_c2 r hr ξ y)
        (fun r hr y hy ↦ (abs_le.mp (hC_le r hr y hy)).1)
        (fun r hr y hy ↦ by
          have h0 : deriv (deriv (fun _ : ℝ ↦ (0 : ℝ))) y = 0 := by simp
          simp only [deriv_const, h0, mul_zero, sub_zero, add_zero]
          exact (hz_pde r hr y hy).symm.le)
        (fun y hy ↦ by
          dsimp only [z]; rw [hz_init y ξ]
          rcases eq_or_lt_of_le hy.1 with rfl | hy0
          · have h0 := (hbdry 1 0 ⟨le_rfl, hT.le⟩).1; rw [hinit 0 1, one_mul] at h0; linarith
          · rcases eq_or_lt_of_le hy.2 with rfl | hypi
            · have hpi := (hbdry 1 0 ⟨le_rfl, hT.le⟩).2
              rw [hinit Real.pi 1, one_mul] at hpi; linarith
            · exact hs_nn y ⟨hy0, hypi⟩)
        (fun r hr ↦ by dsimp only [z]; rw [(hz_bdry ξ r hr).1])
        (fun r hr ↦ by dsimp only [z]; rw [(hz_bdry ξ r hr).2])
    obtain ⟨x₀, hx₀, hsx₀⟩ := hs_pos
    exact PDE.parabolic_strict_pos_of_nonneg_supersol_1D (U := Ioo 0 Real.pi) isOpen_Ioo
      (convex_Ioo (0 : ℝ) Real.pi).isPreconnected hε (le_max_right Mb 0) (le_max_right Mc 0) hT
      hB_le (fun r hr y hy ↦ (abs_le.mp (hC_le r hr y hy)).2)
      ((hz_cont ξ).mono (prod_mono Subset.rfl Ioo_subset_Icc_self))
      (fun r hr y hy ↦ hz_nn r hr y (Ioo_subset_Icc_self hy))
      (fun r hr y _ ↦ (hu_t r (Ioo_subset_Ioc_self hr) y ξ).differentiableAt_deriv_snd)
      (fun r hr y _ ↦ hz_c2 r hr ξ y)
      (fun r hr y hy ↦ le_of_eq (hz_pde r hr y hy).symm)
      ⟨x₀, hx₀, by rwa [hz_init x₀ ξ]⟩ t ht x hx
  have hneg_right : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo Real.pi (2 * Real.pi), ∀ ξ,
      deriv (fun η ↦ u t x η) ξ < 0 := fun t ht x hx ξ ↦ by
    have hx' : 2 * Real.pi - x ∈ Ioo 0 Real.pi := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hd_pos := hpos_left t ht (2 * Real.pi - x) hx' ξ
    have hdiff : DifferentiableAt ℝ (fun η ↦ u t (2 * Real.pi - x) η) ξ :=
      ((hu_t t ht (2 * Real.pi - x) ξ).differentiableAt (by norm_num)).comp ξ
        ((differentiableAt_const t).prodMk differentiableAt_id)
    rw [show (fun η ↦ u t x η) = -fun η ↦ u t (2 * Real.pi - x) η from
      funext fun η ↦ hodd η x t (Ioc_subset_Icc_self ht), hdiff.hasDerivAt.neg.deriv]; linarith
  exact ⟨hpos_left, fun t ht x hx ↦ strictMono_of_deriv_pos fun ξ ↦ hpos_left t ht x hx ξ,
    hneg_right, fun t ht x hx ↦ strictAnti_of_deriv_neg fun ξ ↦ hneg_right t ht x hx ξ⟩

/-- **Proposition 5.2 (, nonpositive `s` on `(0, π)`)**:
symmetric sign case when `s ≤ 0` on `(0, π)` and `s(x₀) < 0` for some `x₀ ∈ (0, π)`. -/
theorem case2_paramDeriv_strictNeg_of_nonpos {ε T : ℝ} {u : ℝ → ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hε : 0 < ε) (hT : 0 < T)
    (hu_sol : ∀ ξ, TauCeti.PDE.IsClassicalViscousBurgersOn ε (fun y r ↦ u r y ξ)
      Set.univ (Ioo 0 T))
    (hu_cont : ∀ ξ, ContinuousOn (Function.uncurry fun y r ↦ u r y ξ) (Set.univ ×ˢ Icc 0 T))
    (hu_dx_cont : ∀ ξ, ContinuousOn
      (Function.uncurry fun t x ↦ deriv (fun y ↦ u t y ξ) x) (Icc 0 T ×ˢ Icc 0 Real.pi))
    (hu_t : ∀ t ∈ Ioc 0 T, ∀ x ξ, ContDiffAt ℝ 2 (Function.uncurry fun r η ↦ u r x η) (t, ξ))
    (hu_x : ∀ t ∈ Ioo 0 T, ∀ x ξ, ContDiffAt ℝ 3 (Function.uncurry fun η y ↦ u t y η) (ξ, x))
    (hz_cont : ∀ ξ, ContinuousOn (Function.uncurry fun t x ↦ deriv (fun η ↦ u t x η) ξ)
      (Icc 0 T ×ˢ Icc 0 Real.pi))
    (hz_c2 : ∀ t ∈ Ioo 0 T, ∀ ξ x, ContDiffAt ℝ 2 (fun y ↦ deriv (fun η ↦ u t y η) ξ) x)
    (hodd : ∀ ξ x, ∀ t ∈ Icc 0 T, u t x ξ = -u t (2 * Real.pi - x) ξ)
    (hbdry : ∀ ξ, ∀ t ∈ Icc 0 T, u t 0 ξ = 0 ∧ u t Real.pi ξ = 0)
    (hinit : ∀ x ξ, u 0 x ξ = ξ * s x)
    (hs_np : ∀ x ∈ Ioo 0 Real.pi, s x ≤ 0) (hs_neg : ∃ x₀ ∈ Ioo 0 Real.pi, s x₀ < 0) :
    (∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 Real.pi, ∀ ξ, deriv (fun η ↦ u t x η) ξ < 0) ∧
      (∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 Real.pi, StrictAnti (fun ξ ↦ u t x ξ)) ∧
      (∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo Real.pi (2 * Real.pi), ∀ ξ, 0 < deriv (fun η ↦ u t x η) ξ) ∧
      (∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo Real.pi (2 * Real.pi), StrictMono (fun ξ ↦ u t x ξ)) := by
  let v : ℝ → ℝ → ℝ → ℝ := fun t x ξ ↦ u t x (-ξ)
  have hdv : ∀ t x ξ, deriv (fun η ↦ v t x η) ξ = -deriv (fun η ↦ u t x η) (-ξ) := fun t x ξ ↦ by
    simpa [v] using deriv_comp_neg (fun η ↦ u t x η) ξ
  obtain ⟨x₀, hx₀, hsx₀⟩ := hs_neg
  have hv_res := case2_paramDeriv_strictPos_of_nonneg hε hT (u := v) (s := fun x ↦ -s x)
    (fun ξ ↦ hu_sol (-ξ)) (fun ξ ↦ hu_cont (-ξ)) (fun ξ ↦ hu_dx_cont (-ξ))
    (fun t ht x ξ ↦ (hu_t t ht x (-ξ)).comp (t, ξ) (contDiffAt_fst.prodMk contDiffAt_snd.neg))
    (fun t ht x ξ ↦ (hu_x t ht x (-ξ)).comp (ξ, x) (contDiffAt_fst.neg.prodMk contDiffAt_snd))
    (fun ξ ↦ (hz_cont (-ξ)).neg.congr fun ⟨r, y⟩ _ ↦ by
      dsimp only [Function.uncurry, Pi.neg_apply]; exact hdv r y ξ)
    (fun t ht ξ x ↦ (hz_c2 t ht (-ξ) x).neg.congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun y ↦ by dsimp only [Pi.neg_apply]; exact hdv t y ξ))
    (fun ξ x t ht ↦ hodd (-ξ) x t ht) (fun ξ t ht ↦ hbdry (-ξ) t ht)
    (fun x ξ ↦ by simp [v, hinit x (-ξ)])
    (fun x hx ↦ neg_nonneg.mpr (hs_np x hx)) ⟨x₀, hx₀, neg_pos.mpr hsx₀⟩
  refine ⟨fun t ht x hx ξ ↦ ?_, fun t ht x hx a b hab ↦ ?_,
    fun t ht x hx ξ ↦ ?_, fun t ht x hx a b hab ↦ ?_⟩
  · have h := hv_res.1 t ht x hx (-ξ); rw [hdv, neg_neg] at h; linarith
  · simpa [v] using hv_res.2.1 t ht x hx (neg_lt_neg hab)
  · have h := hv_res.2.2.1 t ht x hx (-ξ); rw [hdv, neg_neg] at h; linarith
  · simpa [v] using hv_res.2.2.2 t ht x hx (neg_lt_neg hab)

/-- **Concrete Case II non-vacuity witness** constructed from `TauCeti.PDE.woodBurgersSol` with
smoothly modulated amplitude $\alpha(\xi) = 2 + \sqrt{1 + \xi^2} - \xi > 1$. -/
theorem woodBurgersCase2Witness {ε T : ℝ} (hε : 0 < ε) (_hT : 0 < T) :
    let α : ℝ → ℝ := fun ξ ↦ 2 + Real.sqrt (1 + ξ ^ 2) - ξ
    let u : ℝ → ℝ → ℝ → ℝ := fun t x ξ ↦
      (1 / Real.pi) * TauCeti.PDE.woodBurgersSol (α ξ) ε (x / Real.pi) (t / Real.pi ^ 2)
    (∀ ξ, TauCeti.PDE.IsClassicalViscousBurgersOn ε (fun x t ↦ u t x ξ) Set.univ (Ioo 0 T)) ∧
      (∀ t x ξ, u t x ξ = -u t (2 * Real.pi - x) ξ) ∧
      (∀ t ξ, u t 0 ξ = 0 ∧ u t Real.pi ξ = 0 ∧ u t (2 * Real.pi) ξ = 0) ∧
      (∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 Real.pi, ∀ ξ, 0 < deriv (fun η ↦ u t x η) ξ) ∧
      (∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 Real.pi, StrictMono (fun ξ ↦ u t x ξ)) ∧
      (∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo Real.pi (2 * Real.pi), StrictAnti (fun ξ ↦ u t x ξ)) := by
  intro α u
  have hpi := Real.pi_ne_zero
  have hα_gt : ∀ ξ, 1 < α ξ := fun ξ ↦ by
    have hsq : |ξ| ≤ Real.sqrt (1 + ξ ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    dsimp [α]; linarith [le_abs_self ξ]
  have hu_closed : ∀ t x ξ, u t x ξ =
      2 * ε * Real.exp (-ε * t) * Real.sin x / (α ξ + Real.exp (-ε * t) * Real.cos x) := by
    intro t x ξ
    simp only [u, TauCeti.PDE.woodBurgersSol_eq, TauCeti.PDE.woodHeatPotential_apply]
    rw [mul_div_cancel₀ x hpi, show -ε * Real.pi ^ 2 * (t / Real.pi ^ 2) = -ε * t by
      field_simp [hpi]]; field_simp [hpi]
  have hden_pos : ∀ t x ξ, 0 ≤ t → 0 < α ξ + Real.exp (-ε * t) * Real.cos x := fun t x ξ ht ↦ by
    nlinarith [hα_gt ξ, Real.exp_pos (-ε * t),
      Real.exp_le_one_iff.mpr (by nlinarith : -ε * t ≤ 0), Real.neg_one_le_cos x]
  have hu_sol : ∀ ξ,
      TauCeti.PDE.IsClassicalViscousBurgersOn ε (fun x t ↦ u t x ξ) Set.univ (Ioo 0 T) := by
    intro ξ
    have hw := TauCeti.PDE.isClassicalViscousBurgersOn_woodBurgersSol (hα_gt ξ) hε
      (I := Ioo (0 : ℝ) (T / Real.pi ^ 2)) (fun _ h ↦ h.1.le)
    refine ⟨hε, fun x _ t ht ↦ ?_⟩
    have ht' : t / Real.pi ^ 2 ∈ Ioo (0 : ℝ) (T / Real.pi ^ 2) :=
      ⟨div_pos ht.1 (sq_pos_of_pos Real.pi_pos),
        div_lt_div_of_pos_right ht.2 (sq_pos_of_pos Real.pi_pos)⟩
    obtain ⟨hdx, hdxx, hdt, hres⟩ := hw.2 (x / Real.pi) (mem_univ _) (t / Real.pi ^ 2) ht'
    have hd1 : HasDerivAt (fun y ↦ u t y ξ) ((1 / Real.pi ^ 2) * deriv
        (fun y ↦ TauCeti.PDE.woodBurgersSol (α ξ) ε y (t / Real.pi ^ 2)) (x / Real.pi)) x := by
      simpa [u] using ((hdx.hasDerivAt.comp x ((hasDerivAt_id x).div_const Real.pi)).const_mul
        (1 / Real.pi)).congr_deriv (by field_simp [hpi])
    have hdx_eq : deriv (fun y ↦ u t y ξ) = fun y ↦ (1 / Real.pi ^ 2) *
        deriv (fun z ↦ TauCeti.PDE.woodBurgersSol (α ξ) ε z (t / Real.pi ^ 2)) (y / Real.pi) :=
      funext fun y ↦ (((((hw.2 (y / Real.pi) (mem_univ _) (t / Real.pi ^ 2) ht').1.hasDerivAt.comp
        y ((hasDerivAt_id y).div_const Real.pi)).const_mul (1 / Real.pi)).congr_deriv
        (by field_simp [hpi]))).deriv
    have hd2 : HasDerivAt (deriv (fun y ↦ u t y ξ)) ((1 / Real.pi ^ 3) * deriv (deriv
        (fun z ↦ TauCeti.PDE.woodBurgersSol (α ξ) ε z (t / Real.pi ^ 2))) (x / Real.pi)) x := by
      rw [hdx_eq]; exact ((hdxx.hasDerivAt.comp x ((hasDerivAt_id x).div_const Real.pi)).const_mul
        (1 / Real.pi ^ 2)).congr_deriv (by field_simp [hpi])
    have hdt1 : HasDerivAt (fun s ↦ u s x ξ) ((1 / Real.pi ^ 3) * deriv
        (fun s ↦ TauCeti.PDE.woodBurgersSol (α ξ) ε (x / Real.pi) s) (t / Real.pi ^ 2)) t := by
      simpa [u] using ((hdt.hasDerivAt.comp t ((hasDerivAt_id t).div_const (Real.pi ^ 2))).const_mul
        (1 / Real.pi)).congr_deriv (by field_simp [hpi])
    refine ⟨hd1.differentiableAt, hd2.differentiableAt, hdt1.differentiableAt, ?_⟩
    rw [TauCeti.PDE.viscousBurgersResidual_apply, hdt1.deriv, hd1.deriv, hd2.deriv]
    rw [TauCeti.PDE.viscousBurgersResidual_apply] at hres; dsimp only [u]; field_simp [hpi]
    linear_combination hres
  have hodd : ∀ t x ξ, u t x ξ = -u t (2 * Real.pi - x) ξ := fun t x ξ ↦ by
    rw [hu_closed, hu_closed, Real.sin_two_pi_sub, Real.cos_two_pi_sub]; ring
  have hbdry : ∀ t ξ, u t 0 ξ = 0 ∧ u t Real.pi ξ = 0 ∧ u t (2 * Real.pi) ξ = 0 := fun t ξ ↦ by
    simp [hu_closed]
  have hα_deriv : ∀ ξ, HasDerivAt α (ξ / Real.sqrt (1 + ξ ^ 2) - 1) ξ := fun ξ ↦ by
    have h1 : HasDerivAt (fun η : ℝ ↦ 1 + η ^ 2) (2 * ξ) ξ := by
      simpa using ((hasDerivAt_pow 2 ξ).const_add (1 : ℝ)).congr_deriv (by ring)
    have hsq : HasDerivAt (fun η : ℝ ↦ Real.sqrt (1 + η ^ 2)) (ξ / Real.sqrt (1 + ξ ^ 2)) ξ :=
      (h1.sqrt (by positivity)).congr_deriv
        (by field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 1 + ξ ^ 2)).ne'])
    exact (((hasDerivAt_const ξ (2 : ℝ)).add hsq).sub (hasDerivAt_id ξ)).congr_deriv (by ring)
  have hα_deriv_neg : ∀ ξ, ξ / Real.sqrt (1 + ξ ^ 2) - 1 < 0 := fun ξ ↦ by
    rw [sub_lt_zero, div_lt_one (Real.sqrt_pos.mpr (by positivity))]
    have hsq : |ξ| ≤ Real.sqrt (1 + ξ ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    have hne : |ξ| ≠ Real.sqrt (1 + ξ ^ 2) := fun h ↦ by
      have := congrArg (· ^ 2) h; rw [sq_abs, Real.sq_sqrt (by positivity)] at this; linarith
    exact (le_abs_self ξ).trans_lt (lt_of_le_of_ne hsq hne)
  have hpos_left : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 Real.pi, ∀ ξ, 0 < deriv (fun η ↦ u t x η) ξ := by
    intro t ht x hx ξ
    have hden_ne := (hden_pos t x ξ ht.1.le).ne'
    have hd := (hasDerivAt_const ξ (2 * ε * Real.exp (-ε * t) * Real.sin x)).fun_div
      ((hα_deriv ξ).add_const (Real.exp (-ε * t) * Real.cos x)) hden_ne
    have hd' : HasDerivAt (fun η ↦ (2 * ε * Real.exp (-ε * t) * Real.sin x) /
        (α η + Real.exp (-ε * t) * Real.cos x))
        (-(2 * ε * Real.exp (-ε * t) * Real.sin x * (ξ / Real.sqrt (1 + ξ ^ 2) - 1)) /
          (α ξ + Real.exp (-ε * t) * Real.cos x) ^ 2) ξ := by
      refine hd.congr_deriv ?_; field_simp [hden_ne]; ring
    rw [show (fun η ↦ u t x η) = fun η ↦ (2 * ε * Real.exp (-ε * t) * Real.sin x) /
      (α η + Real.exp (-ε * t) * Real.cos x) from funext (hu_closed t x), hd'.deriv]
    have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
    have hnum : 0 < -(2 * ε * Real.exp (-ε * t) * Real.sin x *
        (ξ / Real.sqrt (1 + ξ ^ 2) - 1)) := by
      nlinarith [hα_deriv_neg ξ, mul_pos (mul_pos (by positivity : 0 < 2 * ε)
        (Real.exp_pos (-ε * t))) hsin]
    exact div_pos hnum (sq_pos_of_pos (hden_pos t x ξ ht.1.le))
  refine ⟨hu_sol, hodd, hbdry, hpos_left,
    fun t ht x hx ↦ strictMono_of_deriv_pos fun ξ ↦ hpos_left t ht x hx ξ,
    fun t ht x hx ↦ strictAnti_of_deriv_neg fun ξ ↦ ?_⟩
  have hd_pos := hpos_left t ht (2 * Real.pi - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ ξ
  have hdiff_neg : DifferentiableAt ℝ (fun η ↦ u t (2 * Real.pi - x) η) ξ :=
    by_contra fun hnd ↦ hd_pos.ne' (deriv_zero_of_not_differentiableAt hnd)
  rw [show (fun η ↦ u t x η) = -fun η ↦ u t (2 * Real.pi - x) η from funext fun η ↦ hodd t x η,
    hdiff_neg.hasDerivAt.neg.deriv]; linarith

end CaseIIOddSymmetry

/-! ### 2. Eigenfunction Lower Bound, Oleinik Support Bound, Boundary Dirac & Initial Drift -/

section CaseIIEstimates

/-- **Exponentially decaying Dirichlet eigenfunction lower bound (`lines 636–638`)**:
for any $K \ge \lambda_1$ and $c_0 > 0$ with $c_0 \varphi(x) \le \partial_\xi u(0, x, \xi)$ on
$[0, \pi]$, $c_0 e^{-(K - M) t} \varphi(x) \le \partial_\xi u(t, x, \xi)$ on
$[0, T] \times [0, \pi]$. -/
theorem case2_paramDeriv_eigenfunction_lower_bound {ε T M lam₁ K c₀ : ℝ}
    (hε : 0 < ε) (hT : 0 < T) (hK : lam₁ ≤ K) (hc₀ : 0 < c₀)
    {u : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {ξ : ℝ}
    (hz_cont : ContinuousOn (Function.uncurry fun t x ↦ deriv (fun η ↦ u t x η) ξ)
      (Icc 0 T ×ˢ Icc 0 Real.pi))
    (hz_dt : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 Real.pi,
      DifferentiableAt ℝ (fun s ↦ deriv (fun η ↦ u s x η) ξ) t)
    (hz_c2 : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 Real.pi,
      ContDiffAt ℝ 2 (fun y ↦ deriv (fun η ↦ u t y η) ξ) x)
    (hC_bdd : ∃ Mc, ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 Real.pi,
      -Mc ≤ deriv (fun y ↦ u t y ξ) x)
    (hz_pde : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 Real.pi,
      deriv (fun s ↦ deriv (fun η ↦ u s x η) ξ) t -
        ε * deriv (deriv (fun y ↦ deriv (fun η ↦ u t y η) ξ)) x +
        u t x ξ * deriv (fun y ↦ deriv (fun η ↦ u t y η) ξ) x +
        deriv (fun y ↦ u t y ξ) x * deriv (fun η ↦ u t x η) ξ = 0)
    (hz_bdry : ∀ t ∈ Icc 0 T,
      deriv (fun η ↦ u t 0 η) ξ = 0 ∧ deriv (fun η ↦ u t Real.pi η) ξ = 0)
    (hφ_cont : ContinuousOn φ (Icc 0 Real.pi))
    (hφ_c2 : ∀ x ∈ Ioo 0 Real.pi, ContDiffAt ℝ 2 φ x)
    (hφ_pos : ∀ x ∈ Ioo 0 Real.pi, 0 < φ x)
    (hφ_bdry : φ 0 ≤ 0 ∧ φ Real.pi ≤ 0)
    (hφ_eig : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 Real.pi,
      -ε * deriv (deriv φ) x + u t x ξ * deriv φ x +
        (deriv (fun y ↦ u t y ξ) x + M) * φ x ≤ lam₁ * φ x)
    (hinit : ∀ x ∈ Icc 0 Real.pi, c₀ * φ x ≤ deriv (fun η ↦ u 0 x η) ξ) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 Real.pi,
      c₀ * Real.exp (-(K - M) * t) * φ x ≤ deriv (fun η ↦ u t x η) ξ := by
  let bar : ℝ → ℝ → ℝ := fun t x ↦ c₀ * Real.exp (-(K - M) * t) * φ x
  obtain ⟨Mc, hMc⟩ := hC_bdd
  refine weak_parabolic_le_on_Icc (u := bar) (v := fun t x ↦ deriv (fun η ↦ u t x η) ξ)
    hε Real.pi_pos hT
    (((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_fst))).continuousOn).mul
      (hφ_cont.comp continuous_snd.continuousOn fun _ hp ↦ hp.2))
    hz_cont
    (fun t _ x _ ↦
      (((differentiableAt_id.const_mul (-(K - M))).exp).const_mul c₀).mul_const (φ x))
    hz_dt (fun _ _ x hx ↦ contDiffAt_const.mul (hφ_c2 x hx)) hz_c2 hMc
    (fun t ht x hx ↦ by
      have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-(K - M) * s))
          (-(K - M) * Real.exp (-(K - M) * t)) t :=
        ((hasDerivAt_id t).const_mul (-(K - M))).exp.congr_deriv (by simp only [id_eq]; ring)
      have hdt_bar : HasDerivAt (fun s ↦ bar s x) (-(K - M) * bar t x) t :=
        ((he.const_mul c₀).mul_const (φ x)).congr_deriv (by dsimp only [bar]; ring)
      have hdx_bar : deriv (bar t) x = c₀ * Real.exp (-(K - M) * t) * deriv φ x := by
        change deriv (fun y ↦ (c₀ * Real.exp (-(K - M) * t)) * φ y) x = _
        rw [deriv_const_mul _ ((hφ_c2 x hx).differentiableAt (by norm_num))]
      have hdxx_bar : deriv (deriv (bar t)) x =
          c₀ * Real.exp (-(K - M) * t) * deriv (deriv φ) x := by
        rw [show deriv (bar t) = fun y ↦ (c₀ * Real.exp (-(K - M) * t)) * deriv φ y from
          funext fun y ↦ by
            change deriv (fun y' ↦ (c₀ * Real.exp (-(K - M) * t)) * φ y') y = _
            rw [deriv_const_mul_field], deriv_const_mul_field]
      rw [hdt_bar.deriv, hdx_bar, hdxx_bar, hz_pde t ht x hx]
      have h1 : -(K - M) * bar t x - ε * (c₀ * Real.exp (-(K - M) * t) * deriv (deriv φ) x) +
          u t x ξ * (c₀ * Real.exp (-(K - M) * t) * deriv φ x) +
          deriv (fun y ↦ u t y ξ) x * bar t x =
          (c₀ * Real.exp (-(K - M) * t)) *
            ((-ε * deriv (deriv φ) x + u t x ξ * deriv φ x +
              (deriv (fun y ↦ u t y ξ) x + M) * φ x) - K * φ x) := by dsimp only [bar]; ring
      rw [h1]
      refine mul_nonpos_of_nonneg_of_nonpos (mul_pos hc₀ (Real.exp_pos _)).le ?_
      linarith [hφ_eig t ht x hx, mul_le_mul_of_nonneg_right hK (hφ_pos x hx).le])
    (fun x hx ↦ by dsimp only [bar]; rw [mul_zero, Real.exp_zero, mul_one]; exact hinit x hx)
    (fun t ht ↦ by
      dsimp [bar]; rw [(hz_bdry t ht).1]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc₀.le (Real.exp_pos _).le) hφ_bdry.1)
    (fun t ht ↦ by
      dsimp [bar]; rw [(hz_bdry t ht).2]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc₀.le (Real.exp_pos _).le) hφ_bdry.2)

/-- Boundary-derivative lower bound (`line 637`): if `s` is continuous on `[0, π]`, strictly
positive on `(0, π)`, vanishes at `0` and `π`, and has `s'(0) > 0` and `s'(π) < 0`, then there
exists `c₀ > 0` such that `c₀ * sin x ≤ s x` on `[0, π]`. -/
theorem exists_pos_sin_le_of_boundary_deriv {s : ℝ → ℝ} (hs_cont : ContinuousOn s (Icc 0 Real.pi))
    (hs_pos : ∀ x ∈ Ioo 0 Real.pi, 0 < s x) (hs0 : s 0 = 0) (hspi : s Real.pi = 0)
    {d₀ dpi : ℝ} (hd₀_deriv : HasDerivAt s d₀ 0) (hd₀ : 0 < d₀)
    (hdpi_deriv : HasDerivAt s dpi Real.pi) (hdpi : dpi < 0) :
    ∃ c₀ > 0, ∀ x ∈ Icc 0 Real.pi, c₀ * Real.sin x ≤ s x := by
  have hlim0 : Tendsto (fun x ↦ s x / Real.sin x) (𝓝[>] 0) (𝓝 d₀) := by
    have hden : Tendsto (fun x : ℝ ↦ x⁻¹ • (Real.sin (0 + x) - Real.sin 0)) (𝓝[>] 0) (𝓝 1) := by
      have hs := Real.hasDerivAt_sin 0; rw [Real.cos_zero] at hs
      exact hs.tendsto_slope_zero_right
    have hdiv := hd₀_deriv.tendsto_slope_zero_right.div hden one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    simp only [Pi.div_apply, zero_add, hs0, Real.sin_zero, sub_zero, smul_eq_mul]
    field_simp [hx.ne']
  have hlimpi : Tendsto (fun x ↦ s x / Real.sin x) (𝓝[<] Real.pi) (𝓝 (-dpi)) := by
    have hshift : Tendsto (fun x : ℝ ↦ x - Real.pi) (𝓝[<] Real.pi) (𝓝[<] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa [sub_self] using
        (continuous_sub_right Real.pi).tendsto Real.pi |>.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with x (hx : x < Real.pi)
           change x - Real.pi < 0; linarith⟩
    have hden : Tendsto (fun x : ℝ ↦ (x - Real.pi)⁻¹ •
        (Real.sin (Real.pi + (x - Real.pi)) - Real.sin Real.pi)) (𝓝[<] Real.pi) (𝓝 (-1)) := by
      have hs := Real.hasDerivAt_sin Real.pi; rw [Real.cos_pi] at hs
      exact hs.tendsto_slope_zero_left.comp hshift
    have hdiv := (hdpi_deriv.tendsto_slope_zero_left.comp hshift).div hden (by norm_num)
    rw [div_neg_eq_neg_div, div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < Real.pi)
    have hne : x - Real.pi ≠ 0 := sub_ne_zero.mpr hx.ne
    simp only [Pi.div_apply, Function.comp_apply, add_sub_cancel, hspi, Real.sin_pi, sub_zero,
      smul_eq_mul]
    field_simp [hne]
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim0 (d₀ / 2) (half_pos hd₀)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hlimpi (-dpi / 2) (half_pos (neg_pos.mpr hdpi))
  let a : ℝ := min (δ₁ / 2) (Real.pi / 4)
  let b : ℝ := max (Real.pi - δ₂ / 2) (3 * Real.pi / 4)
  have ha_pos : 0 < a := lt_min (half_pos hδ₁_pos) (by positivity)
  have hb_lt : b < Real.pi := max_lt (by linarith) (by linarith [Real.pi_pos])
  have hab : a ≤ b := by
    have h1 : a ≤ Real.pi / 4 := min_le_right _ _
    have h2 : 3 * Real.pi / 4 ≤ b := le_max_right _ _
    linarith [Real.pi_pos]
  let q : ℝ → ℝ := fun x ↦ s x / Real.sin x
  have hq_cont : ContinuousOn q (Icc a b) :=
    (hs_cont.mono (Icc_subset_Icc ha_pos.le hb_lt.le)).div
      Real.continuous_sin.continuousOn fun x hx ↦
        (Real.sin_pos_of_pos_of_lt_pi (ha_pos.trans_le hx.1) (hx.2.trans_lt hb_lt)).ne'
  obtain ⟨x_m, hx_m, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab⟩ hq_cont
  have hqm_pos : 0 < q x_m := div_pos
    (hs_pos x_m ⟨ha_pos.trans_le hx_m.1, hx_m.2.trans_lt hb_lt⟩)
    (Real.sin_pos_of_pos_of_lt_pi (ha_pos.trans_le hx_m.1) (hx_m.2.trans_lt hb_lt))
  let c₀ : ℝ := min (d₀ / 2) (min (-dpi / 2) (q x_m))
  refine ⟨c₀, lt_min (half_pos hd₀) (lt_min (half_pos (neg_pos.mpr hdpi)) hqm_pos), fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hx0; · simp [hs0]
  rcases eq_or_lt_of_le hx.2 with rfl | hxpi; · simp [hspi]
  suffices hc₀_le : c₀ ≤ q x from
    (le_div_iff₀ (Real.sin_pos_of_pos_of_lt_pi hx0 hxpi)).mp hc₀_le
  by_cases hxa : x < a
  · have h1 := hδ₁ hx0 (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx0]; linarith [min_le_left (δ₁ / 2) (Real.pi / 4)])
    rw [Real.dist_eq, abs_lt] at h1; exact (min_le_left _ _).trans (by linarith [h1.1])
  · by_cases hxb : b < x
    · have h1 := hδ₂ hxpi (by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxpi), neg_sub]
        linarith [le_max_left (Real.pi - δ₂ / 2) (3 * Real.pi / 4)])
      rw [Real.dist_eq, abs_lt] at h1
      exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith [h1.1]))
    · push Not at hxa hxb
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (hmin ⟨hxa, hxb⟩))

/-- **Oleinik upper bound (`line 640`)**: from `u(t, 0, ξ) = 0` and `∂_x u(t, y, ξ) < 1 / t` on
`(0, x)` for `t > 0` and `x ∈ (0, π)`, the Mean Value Theorem gives `u(t, x, ξ) < x / t`. -/
theorem case2_oleinik_upper_bound {u : ℝ → ℝ → ℝ → ℝ} {t x ξ : ℝ} (ht : 0 < t)
    (hx : x ∈ Ioo 0 Real.pi) (hu0 : u t 0 ξ = 0)
    (hu_cont : ContinuousOn (fun y ↦ u t y ξ) (Icc 0 x))
    (hu_deriv : ∀ y ∈ Ioo 0 x, DifferentiableAt ℝ (fun z ↦ u t z ξ) y)
    (holeinik : ∀ y ∈ Ioo 0 x, deriv (fun z ↦ u t z ξ) y < 1 / t) :
    u t x ξ < x / t := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun y ↦ u t y ξ)
    (fun y ↦ deriv (fun z ↦ u t z ξ) y) hx.1 hu_cont (fun y hy ↦ (hu_deriv y hy).hasDerivAt)
  rw [hu0, sub_zero, sub_zero] at hslope
  have hlt : (u t x ξ) / x < 1 / t := hslope ▸ holeinik c hc
  rw [div_lt_div_iff₀ hx.1 ht, one_mul] at hlt; exact (lt_div_iff₀ ht).mpr hlt

/-- Analytic single-point CDF `F(v) = P({u(ξ) ≤ v})`. -/
@[expose] def analyticParamCDF {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u : ℝ → ℝ)
    (ξ : Ω → ℝ) (v : ℝ) : ℝ :=
  P.real {ω | u (ξ ω) ≤ v}

lemma analyticParamCDF_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u : ℝ → ℝ)
    (ξ : Ω → ℝ) :
    analyticParamCDF P u ξ = fun v ↦ P.real {ω | u (ξ ω) ≤ v} := rfl

@[simp]
lemma analyticParamCDF_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u : ℝ → ℝ)
    (ξ : Ω → ℝ) (v : ℝ) :
    analyticParamCDF P u ξ v = P.real {ω | u (ξ ω) ≤ v} := rfl

/-- Analytic single-point PDF formula `f(v) = p(u⁻¹(v)) / |u'(u⁻¹(v))|` on `range u`
and `0` outside `range u`. -/
@[expose] def analyticParamPDF (p : ℝ → ℝ) (u : ℝ → ℝ) (v : ℝ) : ℝ := by
  classical
  exact if v ∈ Set.range u then p (Function.invFun u v) / |deriv u (Function.invFun u v)| else 0

lemma analyticParamPDF_def (p : ℝ → ℝ) (u : ℝ → ℝ) :
    analyticParamPDF p u = fun v ↦ by
      classical
      exact if v ∈ Set.range u then p (Function.invFun u v) / |deriv u (Function.invFun u v)|
        else 0 :=
  rfl

/-- **Oleinik upper-tail collapse (`line 640`)**: whenever `u(t, x, η) < x / t` for all `η : ℝ`,
`analyticParamCDF = 1` and `analyticParamPDF = 0` for all `v ≥ x / t` (and `deriv` of
`analyticParamCDF` vanishes for all `v > x / t`). -/
theorem case2_analyticParamCDF_eq_one_and_PDF_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {u : ℝ → ℝ → ℝ → ℝ} (p : ℝ → ℝ) (ξ : Ω → ℝ)
    {t x : ℝ} (hubd : ∀ η, u t x η < x / t) :
    (∀ v ≥ x / t, analyticParamCDF P (u t x) ξ v = 1) ∧
      (∀ v ≥ x / t, analyticParamPDF p (fun η ↦ u t x η) v = 0) ∧
      (∀ v > x / t, deriv (analyticParamCDF P (u t x) ξ) v = 0) := by
  have hcdf1 : ∀ v ≥ x / t, analyticParamCDF P (u t x) ξ v = 1 := fun v hv ↦ by
    have hset : {ω | u t x (ξ ω) ≤ v} = Set.univ :=
      eq_univ_of_forall fun ω ↦ (hubd (ξ ω)).le.trans hv
    rw [analyticParamCDF_apply, hset, probReal_univ]
  have hpdf0 : ∀ v ≥ x / t, analyticParamPDF p (fun η ↦ u t x η) v = 0 := fun v hv ↦ by
    have hnot : v ∉ Set.range (fun η ↦ u t x η) := by rintro ⟨η, rfl⟩; linarith [hubd η]
    simp [analyticParamPDF, hnot]
  have hderiv0 : ∀ v > x / t, deriv (analyticParamCDF P (u t x) ξ) v = 0 := fun v hv ↦ by
    have hev : analyticParamCDF P (u t x) ξ =ᶠ[𝓝 v] fun _ ↦ (1 : ℝ) :=
      Filter.Eventually.mono (Ioi_mem_nhds hv) fun w (hw : x / t < w) ↦ hcdf1 w hw.le
    rw [hev.deriv_eq, deriv_const]
  exact ⟨hcdf1, hpdf0, hderiv0⟩

/-- **Boundary Dirac law (`line 640`)**: at `x = 0` and `x = π` where `u(t, x, η) = 0` for all `η`,
the pushforward distribution of `u(t, x, ξ)` is `Measure.dirac 0` and `analyticParamCDF` equals
the Heaviside indicator `Set.indicator (Set.Ici 0) 1`. -/
theorem case2_boundary_dirac_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {u : ℝ → ℝ → ℝ → ℝ} {ξ : Ω → ℝ}
    {t x : ℝ} (hu0 : ∀ η, u t x η = 0) :
    P.map (fun ω ↦ u t x (ξ ω)) = Measure.dirac 0 ∧
      analyticParamCDF P (u t x) ξ = Set.indicator (Set.Ici 0) 1 := by
  refine ⟨by rw [show (fun ω ↦ u t x (ξ ω)) = fun _ ↦ (0 : ℝ) from funext fun ω ↦ hu0 (ξ ω),
    Measure.map_const, measure_univ, one_smul], ?_⟩
  ext v
  rw [analyticParamCDF_apply, Set.indicator_apply]; simp only [hu0]
  by_cases hv : 0 ≤ v
  · have hset : {ω : Ω | (0 : ℝ) ≤ v} = Set.univ := eq_univ_of_forall fun _ ↦ hv
    have hmem : v ∈ Set.Ici (0 : ℝ) := hv
    rw [hset, probReal_univ, ite_eq_left_iff.mpr (fun h ↦ absurd hmem h), Pi.one_apply]
  · have hset : {ω : Ω | (0 : ℝ) ≤ v} = ∅ := eq_empty_of_forall_notMem fun _ ↦ hv
    have hnot : v ∉ Set.Ici (0 : ℝ) := hv
    rw [hset, measureReal_empty, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]

/-- **Initial drift in Case II (`line 640`, with restored viscosity `ε > 0`)**:
for `u(0, x, ξ) = ξ * sin x` and `x ∈ (0, 2π) \ {π}`,
`case1BurgersDrift ε u 0 x v = -ε * v`. -/
theorem case2_init_drift_eq_neg_eps_mul {ε x v : ℝ} (hx : x ∈ Ioo 0 (2 * Real.pi) \ {Real.pi})
    {u : ℝ → ℝ → ℝ → ℝ} (hinit : ∀ y ξ, u 0 y ξ = ξ * Real.sin y) :
    case1BurgersDrift ε u 0 x v = -ε * v := by
  have hsin_ne : Real.sin x ≠ 0 := by
    rcases lt_trichotomy x Real.pi with hlt | rfl | hgt
    · exact (Real.sin_pos_of_pos_of_lt_pi hx.1.1 hlt).ne'
    · exact absurd rfl hx.2
    · have hp : 0 < Real.sin (x - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hx.1.2])
      rw [Real.sin_sub_pi] at hp; linarith
  have hinv : Function.invFun (fun ξ ↦ u 0 x ξ) v = v / Real.sin x := by
    have hbij : Function.Bijective (fun ξ ↦ u 0 x ξ) := by
      rw [show (fun ξ ↦ u 0 x ξ) = fun ξ ↦ ξ * Real.sin x from funext fun ξ ↦ hinit x ξ]
      exact ⟨mul_left_injective₀ hsin_ne, fun w ↦ ⟨w / Real.sin x, div_mul_cancel₀ w hsin_ne⟩⟩
    apply hbij.injective
    change (fun ξ ↦ u 0 x ξ) (Function.invFun (fun ξ ↦ u 0 x ξ) v) = u 0 x (v / Real.sin x)
    rw [Function.rightInverse_invFun hbij.surjective, hinit, div_mul_cancel₀ v hsin_ne]
  let ξ₀ := Function.invFun (fun ξ ↦ u 0 x ξ) v
  have hd1 : deriv (fun y ↦ u 0 y ξ₀) = fun y ↦ ξ₀ * Real.cos y := funext fun y ↦ by
    rw [show (fun z ↦ u 0 z ξ₀) = fun z ↦ ξ₀ * Real.sin z from funext fun z ↦ hinit z ξ₀,
      ((Real.hasDerivAt_sin y).const_mul ξ₀).deriv]
  have hd2 : deriv (deriv (fun y ↦ u 0 y ξ₀)) x = -ξ₀ * Real.sin x := by
    rw [hd1]; exact (((Real.hasDerivAt_cos x).const_mul ξ₀).congr_deriv (by ring)).deriv
  rw [case1BurgersDrift_def]; dsimp only; rw [hd2]; dsimp only [ξ₀]
  rw [hinv, neg_mul, div_mul_cancel₀ v hsin_ne]; ring

/-- **Erratum witness (`line 640`)**: omitting `ε > 0` in $m(0, x, v) = -\varepsilon v$ fails
whenever $\varepsilon \ne 1$ and $v \ne 0$. -/
theorem case2_init_drift_missing_eps_witness {ε x v : ℝ}
    (hx : x ∈ Ioo 0 (2 * Real.pi) \ {Real.pi}) (hε : ε ≠ 1) (hv : v ≠ 0) :
    let u : ℝ → ℝ → ℝ → ℝ := fun _ y ξ ↦ ξ * Real.sin y
    case1BurgersDrift ε u 0 x v ≠ -v := by
  intro u; rw [case2_init_drift_eq_neg_eps_mul hx (fun _ _ ↦ rfl)]; intro h
  rcases mul_eq_zero.mp (by linarith : (ε - 1) * v = 0) with h1 | h2
  · exact hε (sub_eq_zero.mp h1)
  · exact hv h2

end CaseIIEstimates

/-! ### 3. Cole–Hopf Transformation (`rem:cole_hopf`, `eq:u_cole_hopf`, `eq:phi_cole_hopf`) -/

section ColeHopfBurgers

/-- Cole–Hopf transformation `u(t, x) = -2ε ∂_x φ(t, x) / φ(t, x)`
in `(t, x)` argument order, wrapping `TauCeti.PDE.coleHopfTransform`. -/
@[expose] def coleHopfBurgers (ε : ℝ) (φ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  TauCeti.PDE.coleHopfTransform ε (fun y s ↦ φ s y) x t

lemma coleHopfBurgers_def (ε : ℝ) (φ : ℝ → ℝ → ℝ) :
    coleHopfBurgers ε φ = fun t x ↦ -2 * ε * deriv (fun y ↦ φ t y) x / φ t x := rfl

@[simp]
lemma coleHopfBurgers_apply (ε : ℝ) (φ : ℝ → ℝ → ℝ) (t x : ℝ) :
    coleHopfBurgers ε φ t x = -2 * ε * deriv (fun y ↦ φ t y) x / φ t x := rfl

/-- **Domain Cole–Hopf theorem**:
a nonvanishing smooth solution `φ(t, x)` of `∂_t φ = ε ∂_x^2 φ` with `ε > 0` induces a classical
viscous Burgers solution `coleHopfBurgers ε φ` on `Ω × I`. -/
theorem isClassicalViscousBurgersOn_coleHopfBurgers {ε : ℝ} {φ : ℝ → ℝ → ℝ} {Ω I : Set ℝ}
    (hε : 0 < ε) (hΩ : IsOpen Ω)
    (hφ_ne : ∀ x ∈ Ω, ∀ t ∈ I, φ t x ≠ 0)
    (hφ_x : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun z ↦ φ t z) x)
    (hφ_xx : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (deriv (fun z ↦ φ t z)) x)
    (hφ_xxx : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (deriv (deriv (fun z ↦ φ t z))) x)
    (hφ_t : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ φ s x) t)
    (hφ_xt : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ deriv (fun y ↦ φ s y) x) t)
    (hheat : ∀ x ∈ Ω, ∀ t ∈ I, deriv (fun s ↦ φ s x) t = ε * deriv (deriv (fun z ↦ φ t z)) x)
    (hcomm : ∀ x ∈ Ω, ∀ t ∈ I,
      deriv (fun s ↦ deriv (fun y ↦ φ s y) x) t = deriv (fun y ↦ deriv (fun s ↦ φ s y) t) x) :
    TauCeti.PDE.IsClassicalViscousBurgersOn ε (fun x t ↦ coleHopfBurgers ε φ t x) Ω I :=
  TauCeti.PDE.isClassicalViscousBurgersOn_coleHopfTransform (φ := fun y s ↦ φ s y) hε hΩ
    hφ_ne hφ_x hφ_xx hφ_xxx hφ_t hφ_xt hheat hcomm

/-- **First spatial derivative identity (`line 654`)**:
$\partial_x u = -2\varepsilon \frac{\partial_x^2 \phi}{\phi} + \frac{u^2}{2\varepsilon}$. -/
theorem deriv_coleHopfBurgers_space {ε : ℝ} (hε : ε ≠ 0) {φ : ℝ → ℝ → ℝ} {t x : ℝ}
    (hφ_ne : φ t x ≠ 0) (hφ_x : DifferentiableAt ℝ (fun y ↦ φ t y) x)
    (hφ_xx : DifferentiableAt ℝ (deriv (fun y ↦ φ t y)) x) :
    deriv (fun y ↦ coleHopfBurgers ε φ t y) x =
      -2 * ε * deriv (deriv (fun y ↦ φ t y)) x / φ t x +
        (coleHopfBurgers ε φ t x) ^ 2 / (2 * ε) := by
  have hd := TauCeti.PDE.hasDerivAt_coleHopfTransform_space (ν := ε)
    (φ := fun y s ↦ φ s y) hφ_ne hφ_x hφ_xx
  change deriv (fun y ↦ TauCeti.PDE.coleHopfTransform ε (fun z s ↦ φ s z) y t) x = _
  rw [hd.deriv, coleHopfBurgers_apply]; field_simp [hε, hφ_ne]; ring

/-- **Second spatial derivative identity (`line 654`)**:
$\partial_x^2 u = -2\varepsilon \frac{\partial_x^3 \phi}{\phi}
  + \frac{3}{2\varepsilon} u \partial_x u - \frac{u^3}{4\varepsilon^2}$. -/
theorem deriv_deriv_coleHopfBurgers_space {ε : ℝ} (hε : ε ≠ 0) {φ : ℝ → ℝ → ℝ} {t x : ℝ}
    (hφ_ne : ∀ᶠ y in 𝓝 x, φ t y ≠ 0)
    (hφ_x : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ φ t z) y)
    (hφ_xx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (deriv (fun z ↦ φ t z)) y)
    (hφ_xxx : DifferentiableAt ℝ (deriv (deriv (fun z ↦ φ t z))) x) :
    deriv (deriv (fun y ↦ coleHopfBurgers ε φ t y)) x =
      -2 * ε * deriv (deriv (deriv (fun y ↦ φ t y))) x / φ t x +
        (3 / (2 * ε)) * coleHopfBurgers ε φ t x * deriv (fun y ↦ coleHopfBurgers ε φ t y) x -
        (coleHopfBurgers ε φ t x) ^ 3 / (4 * ε ^ 2) := by
  have hφ_ne₀ : φ t x ≠ 0 := hφ_ne.self_of_nhds
  have hd2 := TauCeti.PDE.hasDerivAt_deriv_coleHopfTransform_space (ν := ε)
    (φ := fun y s ↦ φ s y) hφ_ne hφ_x hφ_xx hφ_xxx
  have hd1 := deriv_coleHopfBurgers_space hε hφ_ne₀ hφ_x.self_of_nhds hφ_xx.self_of_nhds
  change deriv (deriv (fun y ↦ TauCeti.PDE.coleHopfTransform ε (fun z s ↦ φ s z) y t)) x = _
  rw [hd2.deriv, hd1, coleHopfBurgers_apply]; field_simp [hε, hφ_ne₀]; ring

/-- Initial Cole–Hopf potential
$\phi_0(x; \varepsilon, u_0) = \exp(-\frac{1}{2\varepsilon} \int_0^x u_0(x')\,dx')$
(, `line 652`). -/
@[expose] def coleHopfInitPotential (ε : ℝ) (u₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-(1 / (2 * ε)) * ∫ x' in (0 : ℝ)..x, u₀ x')

lemma coleHopfInitPotential_def (ε : ℝ) (u₀ : ℝ → ℝ) :
    coleHopfInitPotential ε u₀ =
      fun x ↦ Real.exp (-(1 / (2 * ε)) * ∫ x' in (0 : ℝ)..x, u₀ x') := rfl

lemma coleHopfInitPotential_pos (ε : ℝ) (u₀ : ℝ → ℝ) (x : ℝ) :
    0 < coleHopfInitPotential ε u₀ x :=
  Real.exp_pos _

/-- Differentiating `coleHopfInitPotential ε u₀` recovers `u₀` via `-2ε ∂_x φ₀ / φ₀ = u₀`. -/
theorem coleHopfInitPotential_recovers_init {ε : ℝ} (hε : ε ≠ 0) {u₀ : ℝ → ℝ}
    (hu₀ : Continuous u₀) (x : ℝ) :
    -2 * ε * deriv (coleHopfInitPotential ε u₀) x / coleHopfInitPotential ε u₀ x = u₀ x := by
  have hd_int := intervalIntegral.integral_hasDerivAt_right
    (hu₀.intervalIntegrable 0 x) (hu₀.stronglyMeasurableAtFilter _ _) hu₀.continuousAt
  have hd_phi : HasDerivAt (coleHopfInitPotential ε u₀)
      (-(1 / (2 * ε)) * u₀ x * coleHopfInitPotential ε u₀ x) x :=
    ((hd_int.const_mul (-(1 / (2 * ε)))).exp).congr_deriv (by dsimp [coleHopfInitPotential]; ring)
  rw [hd_phi.deriv]; field_simp [hε, (coleHopfInitPotential_pos ε u₀ x).ne']

/-- **$2\pi$-periodicity characterization (, `line 650`)**:
for continuous $2\pi$-periodic `u₀` and `ε ≠ 0`, `coleHopfInitPotential ε u₀` is $2\pi$-periodic
if and only if `u₀` has zero mean over `[0, 2π]`. -/
theorem periodic_coleHopfInitPotential_iff {ε : ℝ} (hε : ε ≠ 0) {u₀ : ℝ → ℝ}
    (hu₀ : Continuous u₀) (hper : Function.Periodic u₀ (2 * Real.pi)) :
    Function.Periodic (coleHopfInitPotential ε u₀) (2 * Real.pi) ↔
      ∫ x' in (0 : ℝ)..(2 * Real.pi), u₀ x' = 0 := by
  have hshift : ∀ x, ∫ x' in (0 : ℝ)..(x + 2 * Real.pi), u₀ x' =
      (∫ x' in (0 : ℝ)..(2 * Real.pi), u₀ x') + ∫ x' in (0 : ℝ)..x, u₀ x' := fun x ↦ by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (f := u₀)
      (a := 0) (b := 2 * Real.pi) (c := x + 2 * Real.pi)
      (hu₀.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      (hu₀.intervalIntegrable (μ := volume) (2 * Real.pi) (x + 2 * Real.pi))
    have h2 : ∫ x' in (2 * Real.pi)..(x + 2 * Real.pi), u₀ x' = ∫ x' in (0 : ℝ)..x, u₀ x' := by
      simpa only [zero_add, hper _] using
        (intervalIntegral.integral_comp_add_right u₀ (2 * Real.pi) (a := 0) (b := x)).symm
    rw [← h1, h2]
  constructor
  · intro hp
    have h0 := Real.exp_eq_exp.mp (hp 0)
    rw [zero_add, intervalIntegral.integral_same, mul_zero] at h0
    have hfac : -(1 / (2 * ε)) ≠ 0 := by
      rw [neg_ne_zero, one_div]; exact inv_ne_zero (mul_ne_zero two_ne_zero hε)
    exact (mul_eq_zero.mp h0).resolve_left hfac
  · intro hzero x; dsimp only [coleHopfInitPotential]; rw [hshift x, hzero, zero_add]

/-- In Case II (`u₀(x) = ξ * s(x)` with odd-symmetric `s(x) = -s(2π - x)`), `coleHopfInitPotential`
is $2\pi$-periodic for every `ξ : ℝ`. -/
theorem periodic_coleHopfInitPotential_case2 {ε : ℝ} (hε : ε ≠ 0) {s : ℝ → ℝ}
    (hs_cont : Continuous s) (hs_per : Function.Periodic s (2 * Real.pi))
    (hs_odd : ∀ x, s x = -s (2 * Real.pi - x)) (ξ : ℝ) :
    Function.Periodic (coleHopfInitPotential ε (fun x ↦ ξ * s x)) (2 * Real.pi) := by
  rw [periodic_coleHopfInitPotential_iff (u₀ := fun x ↦ ξ * s x) hε
    (continuous_const.mul hs_cont) (fun x ↦ by dsimp only; rw [hs_per x]),
    intervalIntegral.integral_const_mul]
  suffices hzero : ∫ x in (0 : ℝ)..(2 * Real.pi), s x = 0 by rw [hzero, mul_zero]
  have hrefl := intervalIntegral.integral_comp_sub_left s (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
  simp only [sub_zero, sub_self] at hrefl
  have hneg : ∫ x in (0 : ℝ)..(2 * Real.pi), s (2 * Real.pi - x) =
      -(∫ x in (0 : ℝ)..(2 * Real.pi), s x) := by
    rw [show (fun x ↦ s (2 * Real.pi - x)) = fun x ↦ -s x from
      funext fun x ↦ by have h := hs_odd x; linarith, intervalIntegral.integral_neg]
  linarith

/-- **Periodicity erratum witness (, `line 649`)**:
in Case I (`u₀(x) = sin x + ξ`), `coleHopfInitPotential ε u₀` fails to be $2\pi$-periodic whenever
`ε ≠ 0` and `ξ ≠ 0` (because $\int_0^{2\pi} (\sin x + \xi)\,dx = 2\pi \xi \ne 0$). -/
theorem not_periodic_coleHopfInitPotential_case1_witness {ε ξ : ℝ} (hε : ε ≠ 0) (hξ : ξ ≠ 0) :
    ¬ Function.Periodic (coleHopfInitPotential ε (fun x ↦ Real.sin x + ξ)) (2 * Real.pi) := by
  rw [periodic_coleHopfInitPotential_iff (u₀ := fun x ↦ Real.sin x + ξ) hε
    (Real.continuous_sin.add continuous_const) (fun x ↦ by dsimp only; rw [Real.sin_add_two_pi]),
    intervalIntegral.integral_add (Real.continuous_sin.intervalIntegrable 0 (2 * Real.pi))
      intervalIntegrable_const, integral_sin, Real.cos_two_pi, Real.cos_zero, sub_self, zero_add,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hξ

/-- Single Fourier heat mode `exp(-ε k^2 t) (A cos(k x) + B sin(k x))`. -/
@[expose] def coleHopfFourierMode (ε A B : ℝ) (k : ℕ) (t x : ℝ) : ℝ :=
  Real.exp (-ε * (k : ℝ) ^ 2 * t) * (A * Real.cos ((k : ℝ) * x) + B * Real.sin ((k : ℝ) * x))

lemma coleHopfFourierMode_def (ε A B : ℝ) (k : ℕ) :
    coleHopfFourierMode ε A B k = fun t x ↦
      Real.exp (-ε * (k : ℝ) ^ 2 * t) *
        (A * Real.cos ((k : ℝ) * x) + B * Real.sin ((k : ℝ) * x)) := rfl

/-- Each Cole–Hopf Fourier mode solves the 1D heat equation
`∂_t φ = ε ∂_x^2 φ` and is `2π`-periodic in `x`. -/
theorem coleHopfFourierMode_heat_eq_and_periodic (ε A B : ℝ) (k : ℕ) :
    (∀ t x, deriv (fun s ↦ coleHopfFourierMode ε A B k s x) t =
      ε * deriv (deriv (fun y ↦ coleHopfFourierMode ε A B k t y)) x) ∧
      (∀ t x, coleHopfFourierMode ε A B k t (x + 2 * Real.pi) =
        coleHopfFourierMode ε A B k t x) := by
  refine ⟨fun t x ↦ ?_, fun t x ↦ ?_⟩
  · have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-ε * (k : ℝ) ^ 2 * s))
        (-ε * (k : ℝ) ^ 2 * Real.exp (-ε * (k : ℝ) ^ 2 * t)) t :=
      ((hasDerivAt_id t).const_mul (-ε * (k : ℝ) ^ 2)).exp.congr_deriv (by simp only [id_eq]; ring)
    have hdt : HasDerivAt (fun s ↦ coleHopfFourierMode ε A B k s x)
        (-ε * (k : ℝ) ^ 2 * coleHopfFourierMode ε A B k t x) t :=
      (he.mul_const _).congr_deriv (by dsimp only [coleHopfFourierMode]; ring)
    have hcos_d : ∀ y, HasDerivAt (fun z : ℝ ↦ Real.cos ((k : ℝ) * z))
        (-(k : ℝ) * Real.sin ((k : ℝ) * y)) y := fun y ↦
      ((Real.hasDerivAt_cos ((k : ℝ) * y)).comp y
        ((hasDerivAt_id y).const_mul (k : ℝ))).congr_deriv (by ring)
    have hsin_d : ∀ y, HasDerivAt (fun z : ℝ ↦ Real.sin ((k : ℝ) * z))
        ((k : ℝ) * Real.cos ((k : ℝ) * y)) y := fun y ↦
      ((Real.hasDerivAt_sin ((k : ℝ) * y)).comp y
        ((hasDerivAt_id y).const_mul (k : ℝ))).congr_deriv (by ring)
    have hdx_eq : deriv (fun y ↦ coleHopfFourierMode ε A B k t y) = fun y ↦
        Real.exp (-ε * (k : ℝ) ^ 2 * t) *
          (-A * (k : ℝ) * Real.sin ((k : ℝ) * y) + B * (k : ℝ) * Real.cos ((k : ℝ) * y)) :=
      funext fun y ↦
        ((((hcos_d y).const_mul A).add ((hsin_d y).const_mul B)).const_mul _ |>.congr_deriv
          (by ring)).deriv
    have hdxx : HasDerivAt (deriv (fun y ↦ coleHopfFourierMode ε A B k t y))
        (-((k : ℝ) ^ 2) * coleHopfFourierMode ε A B k t x) x := by
      rw [hdx_eq]
      exact ((((hsin_d x).const_mul (-A * (k : ℝ))).add
        ((hcos_d x).const_mul (B * (k : ℝ)))).const_mul _).congr_deriv
        (by dsimp only [coleHopfFourierMode]; ring)
    rw [hdt.deriv, hdxx.deriv]; ring
  · dsimp only [coleHopfFourierMode]
    rw [show (k : ℝ) * (x + 2 * Real.pi) = (k : ℝ) * x + (k : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

end ColeHopfBurgers

end Papers.arxiv_2509_05039

end
