module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Blanc, Alice Contat, "Blow-up
   rate of solution to generalised Blasius equation", arXiv:2502.15673,
   https://arxiv.org/abs/2502.15673. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15673.BlasiusBlowup
public import Papers.arxiv_2502_15673.LotkaVolterra

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Reduction of the Generalised Blasius Equation to a Lotka–Volterra System (`arxiv-2502.15673`)

Formalizes Section 3 (`\label{sec:reduction}`, lines 402–555) of Guillaume Blanc and Alice Contat,
*Blow-up rate of solution to generalised Blasius equation*
(`blasiusVbis.tex`):

1. **Bounded ratio variables `u₀, u₁, ..., u_d` (`claim:1`, `eq:systemu`)**:
   defining $u_0(t) = ((T - t) y(t))^{-1}$ and $u_i(t) = y^{(i)}(t) / (y(t) y^{(i-1)}(t))$ on
   $(0, T)$, we prove positivity and the differential system `eq:systemu` for any half-open Blasius
   solution `IsBlasiusSolIco d T y`.
2. **Exponential time change `φ` and `v₀, v₁, ..., v_d` (`claim:2`, `eq:systemv`, `eq:v0`)**:
   via $\phi(t) = T (1 - \mathrm{e}^{-(1+t)}) : [0, \infty) \to [t_0, T)$ where
   $t_0 = (1 - \mathrm{e}^{-1}) T$, we prove uniform bounds for `v₀` and `v`, the autonomous system
   `eq:systemv`, and the Laplace formula
   $v_0(t) = \mathrm{e}^t \int_t^\infty v_1(s) \mathrm{e}^{-s}\,\mathrm{d}s$.
3. **Lotka–Volterra time change `ψ` and `w₁, ..., w_d` (`claim:3`, `eq:w`, `eq:systemw`)**:
   inverting $t \mapsto \int_0^t v_0(s)^{-1}\,\mathrm{d}s$ on $[0, \infty)$ yields a global forward
   solution `w` of `ODE.lvField d` inside `ODE.lvPosOrthant d`.
4. **Asymptotic and integral bridges**: `prod_blasiusU_eq`,
   `mul_pow_iteratedDeriv_eq_prod_blasiusU`, `tendsto_blasiusV0_of_tendsto_blasiusV1`,
   `blasiusV0_ge_of_blasiusV1_ge`, `integral_blasiusPhi_eq_blasiusPsiInv`,
   `integral_blasiusW1_eq`, and `log_blasiusV0_sub_eq`, preparing Section 3.4's derivation of
   `thm:main` in `MainTheorem.lean`.

## Main declarations

* **Time-change and ratio definitions**: `ODE.blasiusU0`, `ODE.blasiusU`, `ODE.blasiusT0`,
  `ODE.blasiusPhi`, `ODE.blasiusPhiInv`, `ODE.blasiusV0`, `ODE.blasiusV`, `ODE.blasiusPsiInv`,
  `ODE.blasiusPsi`, `ODE.blasiusW`.
* **Reduction claims**: `ODE.claim1_blasiusU` (`claim:1`, `eq:systemu`),
  `ODE.claim2_blasiusV` (`claim:2`, `eq:systemv`, `eq:v0`), `ODE.claim3_blasiusW` (`claim:3`,
  `eq:w`, `eq:systemw`).
* **Asymptotic and integral bridges**: `ODE.IsBlasiusSolIco.prod_blasiusU_eq`,
  `ODE.IsBlasiusSolIco.mul_pow_iteratedDeriv_eq_prod_blasiusU`,
  `ODE.IsMaximalBlasiusSol.tendsto_blasiusV0_of_tendsto_blasiusV1`,
  `ODE.IsMaximalBlasiusSol.blasiusV0_ge_of_blasiusV1_ge`,
  `ODE.IsMaximalBlasiusSol.integral_blasiusPhi_eq_blasiusPsiInv`,
  `ODE.IsMaximalBlasiusSol.integral_blasiusW1_eq`, `ODE.IsMaximalBlasiusSol.log_blasiusV0_sub_eq`.

## Source correspondence

`blasiusVbis.tex`: Section 3 (`\label{sec:reduction}`),
`\label{claim:1}` (`\label{eq:systemu}`), `\label{claim:2}` (`\label{eq:systemv}`,
`\label{eq:v0}`), `\label{claim:3}` (`\label{eq:w}`, `\label{eq:systemw}`), and the integral and
product identities on lines 518–550.
-/

@[expose] public section

noncomputable section

open Filter Function intervalIntegral MeasureTheory Set ODE
open scoped Interval Nat Topology

namespace Papers.arxiv_2502_15673.ODE

/-! ## 1. Canonical Time-Change and Ratio Definitions -/
section Definitions

/-- Normalized reciprocal variable `u₀(t) = ((T - t) * y(t))⁻¹` on `(0, T)`. -/
def blasiusU0 (T : ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ := ((T - t) * y t)⁻¹
/-- Definitional equation for `ODE.blasiusU0`. -/
lemma blasiusU0_def (T : ℝ) (y : ℝ → ℝ) : blasiusU0 T y = fun t ↦ ((T - t) * y t)⁻¹ := rfl
@[simp, grind =] theorem blasiusU0_apply (T : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    blasiusU0 T y t = ((T - t) * y t)⁻¹ := rfl

/-- Quotient variables `u_{i+1}(t) = y^(i+1)(t) / (y(t) * y^(i)(t))` (`i : Fin d`) on `(0, T)`. -/
def blasiusU (d : ℕ) (y : ℝ → ℝ) (t : ℝ) (i : Fin d) : ℝ :=
  iteratedDeriv (i.1 + 1) y t / (y t * iteratedDeriv i.1 y t)
/-- Definitional equation for `ODE.blasiusU`. -/
lemma blasiusU_def (d : ℕ) (y : ℝ → ℝ) :
    blasiusU d y = fun t i ↦ iteratedDeriv (i.1 + 1) y t / (y t * iteratedDeriv i.1 y t) := rfl
@[simp, grind =] theorem blasiusU_apply (d : ℕ) (y : ℝ → ℝ) (t : ℝ) (i : Fin d) :
    blasiusU d y t i = iteratedDeriv (i.1 + 1) y t / (y t * iteratedDeriv i.1 y t) := rfl

/-- Anchor time `t₀ = (1 - exp (-1)) * T ∈ (0, T)`. -/
def blasiusT0 (T : ℝ) : ℝ := T * (1 - Real.exp (-1))
/-- Definitional equation for `ODE.blasiusT0`. -/
lemma blasiusT0_def (T : ℝ) : blasiusT0 T = T * (1 - Real.exp (-1)) := rfl
@[simp, grind =] theorem blasiusT0_apply (T : ℝ) :
    blasiusT0 T = T * (1 - Real.exp (-1)) := rfl

/-- Exponential time change `φ(t) = T * (1 - exp (-(1 + t)))` mapping `[0, ∞)` onto `[t₀, T)`. -/
def blasiusPhi (T t : ℝ) : ℝ := T * (1 - Real.exp (-(1 + t)))
/-- Definitional equation for `ODE.blasiusPhi`. -/
lemma blasiusPhi_def (T : ℝ) : blasiusPhi T = fun t ↦ T * (1 - Real.exp (-(1 + t))) := rfl
@[simp, grind =] theorem blasiusPhi_apply (T t : ℝ) :
    blasiusPhi T t = T * (1 - Real.exp (-(1 + t))) := rfl

/-- Explicit inverse `φ⁻¹(s) = log (T / (T - s)) - 1` of `ODE.blasiusPhi T` on `[t₀, T)`. -/
def blasiusPhiInv (T s : ℝ) : ℝ := Real.log (T / (T - s)) - 1
/-- Definitional equation for `ODE.blasiusPhiInv`. -/
lemma blasiusPhiInv_def (T : ℝ) : blasiusPhiInv T = fun s ↦ Real.log (T / (T - s)) - 1 := rfl
@[simp, grind =] theorem blasiusPhiInv_apply (T s : ℝ) :
    blasiusPhiInv T s = Real.log (T / (T - s)) - 1 := rfl

/-- Time-changed reciprocal variable `v₀(t) = u₀(φ(t))` on `[0, ∞)`. -/
def blasiusV0 (T : ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ := blasiusU0 T y (blasiusPhi T t)
/-- Definitional equation for `ODE.blasiusV0`. -/
lemma blasiusV0_def (T : ℝ) (y : ℝ → ℝ) :
    blasiusV0 T y = fun t ↦ blasiusU0 T y (blasiusPhi T t) := rfl
@[simp, grind =] theorem blasiusV0_apply (T : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    blasiusV0 T y t = blasiusU0 T y (blasiusPhi T t) := rfl

/-- Time-changed ratio vector `v(t) = u(φ(t))` (`Fin d → ℝ`) on `[0, ∞)`. -/
def blasiusV (d : ℕ) (T : ℝ) (y : ℝ → ℝ) (t : ℝ) : Fin d → ℝ := blasiusU d y (blasiusPhi T t)
/-- Definitional equation for `ODE.blasiusV`. -/
lemma blasiusV_def (d : ℕ) (T : ℝ) (y : ℝ → ℝ) :
    blasiusV d T y = fun t ↦ blasiusU d y (blasiusPhi T t) := rfl
@[simp, grind =] theorem blasiusV_apply (d : ℕ) (T : ℝ) (y : ℝ → ℝ) (t : ℝ) (i : Fin d) :
    blasiusV d T y t i = blasiusU d y (blasiusPhi T t) i := rfl

/-- Inverse Lotka–Volterra time scale `ψ⁻¹(t) = ∫ s in 0..t, (v₀(s))⁻¹` on `[0, ∞)`. -/
def blasiusPsiInv (T : ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, (blasiusV0 T y s)⁻¹
/-- Definitional equation for `ODE.blasiusPsiInv`. -/
lemma blasiusPsiInv_def (T : ℝ) (y : ℝ → ℝ) :
    blasiusPsiInv T y = fun t ↦ ∫ s in (0 : ℝ)..t, (blasiusV0 T y s)⁻¹ := rfl
@[simp, grind =] theorem blasiusPsiInv_apply (T : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    blasiusPsiInv T y t = ∫ s in (0 : ℝ)..t, (blasiusV0 T y s)⁻¹ := rfl

/-- Lotka–Volterra time change `ψ : [0, ∞) → [0, ∞)` inverting `ODE.blasiusPsiInv T y`. -/
def blasiusPsi (T : ℝ) (y : ℝ → ℝ) (u : ℝ) : ℝ :=
  Function.invFunOn (blasiusPsiInv T y) (Ici 0) u
/-- Definitional equation for `ODE.blasiusPsi`. -/
lemma blasiusPsi_def (T : ℝ) (y : ℝ → ℝ) :
    blasiusPsi T y = Function.invFunOn (blasiusPsiInv T y) (Ici 0) := rfl

/-- Lotka–Volterra trajectory `w(t) = v(ψ(t))` (`Fin d → ℝ`) on `[0, ∞)`. -/
def blasiusW (d : ℕ) (T : ℝ) (y : ℝ → ℝ) (t : ℝ) : Fin d → ℝ :=
  blasiusV d T y (blasiusPsi T y t)
/-- Definitional equation for `ODE.blasiusW`. -/
lemma blasiusW_def (d : ℕ) (T : ℝ) (y : ℝ → ℝ) :
    blasiusW d T y = fun t ↦ blasiusV d T y (blasiusPsi T y t) := rfl
@[simp, grind =] theorem blasiusW_apply (d : ℕ) (T : ℝ) (y : ℝ → ℝ) (t : ℝ) (i : Fin d) :
    blasiusW d T y t i = blasiusV d T y (blasiusPsi T y t) i := rfl

end Definitions

/-! ## 2. Properties of the Exponential Time Change `φ` -/
section PhiProperties

/-- For `T > 0`, `t₀ = (1 - exp (-1)) * T` lies in `(0, T)`. -/
theorem blasiusT0_mem_Ioo {T : ℝ} (hT : 0 < T) : blasiusT0 T ∈ Ioo 0 T := by
  have hexp_pos : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
  have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  rw [blasiusT0_apply]
  exact ⟨mul_pos hT (sub_pos.mpr hexp_lt), mul_lt_of_lt_one_right hT (by linarith)⟩

/-- Value at `0`: `blasiusPhi T 0 = blasiusT0 T`. -/
theorem blasiusPhi_zero (T : ℝ) : blasiusPhi T 0 = blasiusT0 T := by
  simp only [blasiusPhi_apply, blasiusT0_apply, add_zero]

/-- Difference `T - φ(t) = T * exp (-(1 + t))`. -/
theorem sub_blasiusPhi (T t : ℝ) : T - blasiusPhi T t = T * Real.exp (-(1 + t)) := by
  rw [blasiusPhi_apply]; ring

/-- Derivative `φ'(t) = T - φ(t)` everywhere on `ℝ`. -/
theorem hasDerivAt_blasiusPhi (T t : ℝ) : HasDerivAt (blasiusPhi T) (T - blasiusPhi T t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -(1 + s)) (-1) t :=
    ((hasDerivAt_id' t).const_add 1).fun_neg
  refine ((h1.exp.const_sub 1).const_mul T).congr_deriv ?_
  rw [sub_blasiusPhi]; ring

/-- For `T > 0` and `-1 < t`, `φ(t) ∈ (0, T)`. -/
theorem blasiusPhi_mem_Ioo_of_gt_neg_one {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : -1 < t) :
    blasiusPhi T t ∈ Ioo 0 T := by
  have hexp_pos : 0 < Real.exp (-(1 + t)) := Real.exp_pos _
  have hexp_lt : Real.exp (-(1 + t)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [blasiusPhi_apply]
  exact ⟨mul_pos hT (sub_pos.mpr hexp_lt), mul_lt_of_lt_one_right hT (by linarith)⟩

/-- For `T > 0` and `t ≥ 0`, `φ(t) ∈ [t₀, T)`. -/
theorem blasiusPhi_mem_Ico {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : 0 ≤ t) :
    blasiusPhi T t ∈ Ico (blasiusT0 T) T := by
  have hle : Real.exp (-(1 + t)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have hexp_pos : 0 < Real.exp (-(1 + t)) := Real.exp_pos _
  rw [blasiusPhi_apply, blasiusT0_apply]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) hT.le, mul_lt_of_lt_one_right hT (by linarith)⟩

/-- `φ` is strictly increasing on `ℝ` when `T > 0`. -/
theorem strictMono_blasiusPhi {T : ℝ} (hT : 0 < T) : StrictMono (blasiusPhi T) := by
  intro a b hab; rw [blasiusPhi_apply, blasiusPhi_apply]
  have hexp : Real.exp (-(1 + b)) < Real.exp (-(1 + a)) := Real.exp_lt_exp.mpr (by linarith)
  exact mul_lt_mul_of_pos_left (by linarith) hT

/-- Left inverse identity `φ⁻¹(φ(t)) = t` for `T > 0`. -/
theorem blasiusPhiInv_blasiusPhi {T : ℝ} (hT : 0 < T) (t : ℝ) :
    blasiusPhiInv T (blasiusPhi T t) = t := by
  rw [blasiusPhiInv_apply, sub_blasiusPhi, div_mul_cancel_left₀ hT.ne', ← Real.exp_neg,
    neg_neg, Real.log_exp]; ring

/-- Right inverse identity `φ(φ⁻¹(s)) = s` for `s < T` (`T > 0`). -/
theorem blasiusPhi_blasiusPhiInv {T s : ℝ} (hT : 0 < T) (hs : s < T) :
    blasiusPhi T (blasiusPhiInv T s) = s := by
  rw [blasiusPhi_apply, blasiusPhiInv_apply, add_sub_cancel, Real.exp_neg,
    Real.exp_log (div_pos hT (sub_pos.mpr hs)), inv_div]
  field_simp [hT.ne']; ring

/-- `φ⁻¹(s) ≥ 0` for `s ∈ [t₀, T)`. -/
theorem blasiusPhiInv_nonneg {T s : ℝ} (hT : 0 < T) (hs : s ∈ Ico (blasiusT0 T) T) :
    0 ≤ blasiusPhiInv T s := by
  have hle : blasiusPhi T 0 ≤ blasiusPhi T (blasiusPhiInv T s) := by
    rw [blasiusPhi_zero, blasiusPhi_blasiusPhiInv hT hs.2]; exact hs.1
  by_contra hlt; exact (not_lt.mpr hle) ((strictMono_blasiusPhi hT) (not_le.mp hlt))

/-- `φ⁻¹(s) → ∞` as `s → T⁻` when `T > 0`. -/
theorem tendsto_blasiusPhiInv {T : ℝ} (hT : 0 < T) :
    Tendsto (blasiusPhiInv T) (𝓝[<] T) atTop := by
  have hinv : Tendsto (fun s : ℝ ↦ (T - s)⁻¹) (𝓝[<] T) atTop := by
    refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have hc : Tendsto (fun s : ℝ ↦ T - s) (𝓝 T) (𝓝 (T - T)) :=
        (continuous_const.sub continuous_id).tendsto T
      rw [sub_self] at hc; exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s < T); exact sub_pos.mpr hs
  have hdiv : Tendsto (fun s : ℝ ↦ T / (T - s)) (𝓝[<] T) atTop := by
    simpa [div_eq_mul_inv] using Tendsto.const_mul_atTop hT hinv
  simpa [blasiusPhiInv_def, sub_eq_add_neg] using
    (Real.tendsto_log_atTop.comp hdiv).atTop_add tendsto_const_nhds

/-- Exact formula `log (1 / (T - φ(t))) = (1 + t) - log T` for `T > 0`. -/
theorem real_log_inv_sub_blasiusPhi {T : ℝ} (hT : 0 < T) (t : ℝ) :
    Real.log (1 / (T - blasiusPhi T t)) = (1 + t) - Real.log T := by
  rw [sub_blasiusPhi, one_div, mul_inv, ← Real.exp_neg, neg_neg,
    Real.log_mul (inv_ne_zero hT.ne') (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]; ring

end PhiProperties

/-! ## 3. Claim 1: Differential System for `u₀, u₁, ..., u_d` (`claim:1`, `eq:systemu`) -/
section Claim1

private lemma eqOn_iteratedDerivWithin_Ioo (T : ℝ) (y : ℝ → ℝ) (k : ℕ) :
    EqOn (iteratedDerivWithin k y (Ico 0 T)) (iteratedDeriv k y) (Ioo 0 T) := fun t ht ↦ by
  rw [← iteratedDerivWithin_of_isOpen isOpen_Ioo ht]
  simp only [iteratedDerivWithin]
  rw [← inter_eq_right.mpr Ioo_subset_Ico_self, iteratedFDerivWithin_inter_open isOpen_Ioo ht]

/-- On `(0, T)`, every `y^(k)` (`k ≤ d`) of `IsBlasiusSolIco d T y` has `HasDerivAt` `y^(k+1)`. -/
theorem IsBlasiusSolIco.hasDerivAt_iteratedDeriv {d : ℕ} {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) {k : ℕ} (hk : k ≤ d) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (iteratedDeriv k y) (iteratedDeriv (k + 1) y t) t := by
  have hdiff_at := (hy.differentiableWithinAt hk (Ioo_subset_Ico_self ht)).differentiableAt
    (Ico_mem_nhds ht.1 ht.2)
  have hev : iteratedDerivWithin k y (Ico 0 T) =ᶠ[𝓝 t] iteratedDeriv k y :=
    eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun _ hs ↦
      eqOn_iteratedDerivWithin_Ioo T y k hs
  rw [iteratedDeriv_succ]
  exact (hdiff_at.congr_of_eventuallyEq hev.symm).hasDerivAt

/-- On `(0, T)`, the unrelativized Blasius ODE `y^(d+1)(t) = y(t) * y^(d)(t)` holds. -/
theorem IsBlasiusSolIco.iteratedDeriv_succ_last {d : ℕ} {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    iteratedDeriv (d + 1) y t = y t * iteratedDeriv d y t := by
  rw [← eqOn_iteratedDerivWithin_Ioo T y (d + 1) ht, ← eqOn_iteratedDerivWithin_Ioo T y d ht]
  exact hy.ode (Ioo_subset_Ico_self ht)

/-- Positivity `u₀(t) > 0` for `t ∈ (0, T)`. -/
theorem IsBlasiusSolIco.blasiusU0_pos {d : ℕ} {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) {t : ℝ} (ht : t ∈ Ioo 0 T) : 0 < blasiusU0 T y t := by
  rw [blasiusU0_apply]; exact inv_pos.mpr (mul_pos (sub_pos.mpr ht.2) (hy.pos_of_mem_Ioo ht))

/-- Positivity `u_i(t) > 0` (`i : Fin d`) for `t ∈ (0, T)`. -/
theorem IsBlasiusSolIco.blasiusU_pos {d : ℕ} {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) {t : ℝ} (ht : t ∈ Ioo 0 T) (i : Fin d) :
    0 < blasiusU d y t i := by
  rw [blasiusU_apply]
  exact div_pos (hy.iteratedDeriv_pos_of_mem_Ioo (by omega) ht)
    (mul_pos (hy.pos_of_mem_Ioo ht) (hy.iteratedDeriv_pos_of_mem_Ioo (by omega) ht))

/-- Derivative of `u₀(t) = ((T - t) * y(t))⁻¹` at `t ∈ (0, T)`. -/
theorem IsBlasiusSolIco.hasDerivAt_blasiusU0 {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (blasiusU0 T y) ((blasiusU0 T y t - blasiusU d y t ⟨0, hd⟩) / (T - t)) t := by
  have hy_d : HasDerivAt y (iteratedDeriv 1 y t) t := by
    simpa [iteratedDeriv_zero] using hy.hasDerivAt_iteratedDeriv (Nat.zero_le d) ht
  have hsub_d : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub T
  have hTs_ne : T - t ≠ 0 := (sub_pos.mpr ht.2).ne'
  have hy_ne : y t ≠ 0 := (hy.pos_of_mem_Ioo ht).ne'
  refine ((hsub_d.fun_mul hy_d).inv (mul_ne_zero hTs_ne hy_ne)).congr_deriv ?_
  rw [blasiusU0_apply, blasiusU_apply]
  simp only [Nat.zero_add, iteratedDeriv_zero]; field_simp [hTs_ne, hy_ne]; ring

/-- Derivative of `u_{i+1}(t) = y^(i+1)(t) / (y(t) * y^(i)(t))` at `t ∈ (0, T)`. -/
theorem IsBlasiusSolIco.hasDerivAt_blasiusU_coord {d : ℕ} {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) {t : ℝ} (ht : t ∈ Ioo 0 T) (i : Fin d) :
    HasDerivAt (fun s ↦ blasiusU d y s i)
      (lvField d (blasiusU d y t) i / ((T - t) * blasiusU0 T y t)) t := by
  have hy_d : HasDerivAt y (iteratedDeriv 1 y t) t := by
    simpa [iteratedDeriv_zero] using hy.hasDerivAt_iteratedDeriv (Nat.zero_le d) ht
  have hi_d := hy.hasDerivAt_iteratedDeriv (by omega : i.1 ≤ d) ht
  have hi1_d := hy.hasDerivAt_iteratedDeriv (by omega : i.1 + 1 ≤ d) ht
  have hTs_ne : T - t ≠ 0 := (sub_pos.mpr ht.2).ne'
  have hy_ne : y t ≠ 0 := (hy.pos_of_mem_Ioo ht).ne'
  have hyi_ne : iteratedDeriv i.1 y t ≠ 0 :=
    (hy.iteratedDeriv_pos_of_mem_Ioo (by omega) ht).ne'
  refine (hi1_d.fun_div (hy_d.fun_mul hi_d) (mul_ne_zero hy_ne hyi_ne)).congr_deriv ?_
  let y0 : ℝ := y t
  let y1 : ℝ := iteratedDeriv 1 y t
  let yi : ℝ := iteratedDeriv i.1 y t
  let yi1 : ℝ := iteratedDeriv (i.1 + 1) y t
  have hy0_ne : y0 ≠ 0 := hy_ne
  have hyi_ne' : yi ≠ 0 := hyi_ne
  change (iteratedDeriv (i.1 + 1 + 1) y t * (y0 * yi) - yi1 * (y1 * yi + y0 * yi1)) /
      (y0 * yi) ^ 2 = lvField d (blasiusU d y t) i / ((T - t) * blasiusU0 T y t)
  by_cases hlt : i.1 + 1 < d
  · have hyi1_ne : yi1 ≠ 0 := (hy.iteratedDeriv_pos_of_mem_Ioo (by omega) ht).ne'
    let yi2 : ℝ := iteratedDeriv (i.1 + 2) y t
    have hidx : i.1 + 1 + 1 = i.1 + 2 := rfl
    rw [hidx, lvField_apply_of_lt (blasiusU d y t) hlt, blasiusU0_apply]
    simp only [blasiusU_apply, Nat.zero_add, iteratedDeriv_zero]
    change (yi2 * (y0 * yi) - yi1 * (y1 * yi + y0 * yi1)) / (y0 * yi) ^ 2 =
      yi1 / (y0 * yi) * (yi2 / (y0 * yi1) - y1 / (y0 * y0) - yi1 / (y0 * yi)) /
        ((T - t) * ((T - t) * y0)⁻¹)
    field_simp [hTs_ne, hy0_ne, hyi_ne', hyi1_ne]; ring
  · have hid : i.1 + 1 = d := Nat.le_antisymm i.isLt (not_lt.mp hlt)
    have hyi1_eq : yi1 = iteratedDeriv d y t := by dsimp only [yi1]; rw [hid]
    have hode : iteratedDeriv (i.1 + 1 + 1) y t = y0 * yi1 := by
      rw [show i.1 + 1 + 1 = d + 1 by omega, hyi1_eq]
      exact hy.iteratedDeriv_succ_last ht
    rw [hode, lvField_apply_of_not_lt (blasiusU d y t) hlt, blasiusU0_apply]
    simp only [blasiusU_apply, Nat.zero_add, iteratedDeriv_zero]
    change (y0 * yi1 * (y0 * yi) - yi1 * (y1 * yi + y0 * yi1)) / (y0 * yi) ^ 2 =
      yi1 / (y0 * yi) * (1 - y1 / (y0 * y0) - yi1 / (y0 * yi)) / ((T - t) * ((T - t) * y0)⁻¹)
    field_simp [hTs_ne, hy0_ne, hyi_ne']; ring

/-- On `(0, T)`, `u₀` and `u` are strictly positive and satisfy the ratio differential system
`eq:systemu` (`claim:1`). -/
theorem claim1_blasiusU {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    0 < blasiusU0 T y t ∧
    (∀ i : Fin d, 0 < blasiusU d y t i) ∧
    HasDerivAt (blasiusU0 T y) ((T - t)⁻¹ * (blasiusU0 T y t - blasiusU d y t ⟨0, hd⟩)) t ∧
    (∀ (i : Fin d) (h : i.1 + 1 < d), HasDerivAt (fun s ↦ blasiusU d y s i)
      ((T - t)⁻¹ * (blasiusU d y t i *
        (blasiusU d y t ⟨i.1 + 1, h⟩ - blasiusU d y t ⟨0, hd⟩ - blasiusU d y t i) /
          blasiusU0 T y t)) t) ∧
    (∀ (i : Fin d), ¬ i.1 + 1 < d → HasDerivAt (fun s ↦ blasiusU d y s i)
      ((T - t)⁻¹ * (blasiusU d y t i *
        (1 - blasiusU d y t ⟨0, hd⟩ - blasiusU d y t i) / blasiusU0 T y t)) t) := by
  have hTs_ne : T - t ≠ 0 := (sub_pos.mpr ht.2).ne'
  have hu0_ne : blasiusU0 T y t ≠ 0 := (hy.blasiusU0_pos ht).ne'
  refine ⟨hy.blasiusU0_pos ht, hy.blasiusU_pos ht, ?_, fun i h ↦ ?_, fun i h ↦ ?_⟩
  · simpa [div_eq_inv_mul] using hy.hasDerivAt_blasiusU0 hd ht
  · have hc := hy.hasDerivAt_blasiusU_coord ht i
    rw [lvField_apply_of_lt _ h] at hc
    refine hc.congr_deriv ?_
    field_simp [hTs_ne, hu0_ne]
  · have hc := hy.hasDerivAt_blasiusU_coord ht i
    rw [lvField_apply_of_not_lt _ h] at hc
    refine hc.congr_deriv ?_
    field_simp [hTs_ne, hu0_ne]

end Claim1

/-! ## 4. Claim 2: Time-Changed System `eq:systemv` and Integral Formula `eq:v0` -/
section Claim2

/-- Positivity `v₀(t) > 0` for `t > -1`. -/
theorem IsBlasiusSolIco.blasiusV0_pos_of_gt_neg_one {d : ℕ} {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) {t : ℝ} (ht : -1 < t) : 0 < blasiusV0 T y t :=
  hy.blasiusU0_pos (blasiusPhi_mem_Ioo_of_gt_neg_one hy.pos ht)

/-- Positivity `v_i(t) > 0` for `t ≥ 0`. -/
theorem IsBlasiusSolIco.blasiusV_pos {d : ℕ} {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) {t : ℝ} (ht : 0 ≤ t) (i : Fin d) : 0 < blasiusV d T y t i :=
  hy.blasiusU_pos (blasiusPhi_mem_Ioo_of_gt_neg_one hy.pos (by linarith)) i

/-- Uniform upper bound `C > 0` on `v₀` and `v` over `[0, ∞)` for a maximal solution. -/
theorem IsMaximalBlasiusSol.exists_uniform_bound_blasiusV {d : ℕ} (hd : 1 ≤ d)
    {T : ℝ} {y : ℝ → ℝ} (hy : IsMaximalBlasiusSol d T y) :
    ∃ C > (0 : ℝ), ∀ t ∈ Ici 0,
      0 < blasiusV0 T y t ∧ blasiusV0 T y t ≤ C ∧
        ∀ i : Fin d, 0 < blasiusV d T y t i ∧ blasiusV d T y t i ≤ C := by
  obtain ⟨C, hC, hbd⟩ := hy.exists_uniform_bound_on_Ico hd (blasiusT0_mem_Ioo hy.1.pos)
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  have hmem := blasiusPhi_mem_Ico hy.1.pos ht
  refine ⟨hy.1.blasiusV0_pos_of_gt_neg_one (by linarith [mem_Ici.mp ht]),
    (hbd (blasiusPhi T t) hmem).1, fun i ↦ ⟨hy.1.blasiusV_pos ht i, ?_⟩⟩
  simpa only [blasiusV_apply, blasiusU_apply, Nat.add_sub_cancel] using
    (hbd _ hmem).2 (i.1 + 1) (by omega) i.isLt

/-- `v₀'(t) = v₀(t) - v₁(t)` for all `t > -1`. -/
theorem IsBlasiusSolIco.hasDerivAt_blasiusV0_of_gt_neg_one {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) {t : ℝ} (ht : -1 < t) :
    HasDerivAt (blasiusV0 T y) (blasiusV0 T y t - blasiusV d T y t ⟨0, hd⟩) t := by
  have hmem := blasiusPhi_mem_Ioo_of_gt_neg_one hy.pos ht
  have hTs_ne : T - blasiusPhi T t ≠ 0 := (sub_pos.mpr hmem.2).ne'
  refine ((hy.hasDerivAt_blasiusU0 hd hmem).comp t (hasDerivAt_blasiusPhi T t)).congr_deriv ?_
  rw [blasiusV0_apply, blasiusV_apply, div_mul_cancel₀ _ hTs_ne]

/-- `v_i'(t) = lvField d (v(t)) i / v₀(t)` for all `t ∈ [0, ∞)`. -/
theorem IsBlasiusSolIco.hasDerivAt_blasiusV_coord {d : ℕ} {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) {t : ℝ} (ht : 0 ≤ t) (i : Fin d) :
    HasDerivAt (fun s ↦ blasiusV d T y s i)
      (lvField d (blasiusV d T y t) i / blasiusV0 T y t) t := by
  have hmem := blasiusPhi_mem_Ioo_of_gt_neg_one hy.pos (by linarith)
  have hTs_ne : T - blasiusPhi T t ≠ 0 := (sub_pos.mpr hmem.2).ne'
  have hv0_ne : blasiusV0 T y t ≠ 0 := (hy.blasiusV0_pos_of_gt_neg_one (by linarith)).ne'
  have hcomp := (hy.hasDerivAt_blasiusU_coord hmem i).comp t (hasDerivAt_blasiusPhi T t)
  refine hcomp.congr_deriv ?_
  rw [blasiusV_def, blasiusV0_apply]; field_simp [hTs_ne, hv0_ne]

/-- Continuity of `v₀` on `(-1, ∞)`. -/
theorem IsBlasiusSolIco.continuousOn_blasiusV0_Ioi {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) : ContinuousOn (blasiusV0 T y) (Ioi (-1)) :=
  fun _ ht ↦ (hy.hasDerivAt_blasiusV0_of_gt_neg_one hd ht).continuousAt.continuousWithinAt

/-- Coordinate continuity of `v_i` on `[0, ∞)`. -/
theorem IsBlasiusSolIco.continuousOn_blasiusV_coord {d : ℕ} {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) (i : Fin d) : ContinuousOn (fun s ↦ blasiusV d T y s i) (Ici 0) :=
  fun _ ht ↦ (hy.hasDerivAt_blasiusV_coord ht i).continuousAt.continuousWithinAt

/-- Integrability of `s ↦ v₁(s) * exp (-s)` on `(t, ∞)` for `t ≥ 0`. -/
theorem IsMaximalBlasiusSol.integrableOn_blasiusV1_mul_exp {d : ℕ} (hd : 1 ≤ d)
    {T : ℝ} {y : ℝ → ℝ} (hy : IsMaximalBlasiusSol d T y) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s ↦ blasiusV d T y s ⟨0, hd⟩ * Real.exp (-s)) (Ioi t) := by
  obtain ⟨C, _, hbd⟩ := hy.exists_uniform_bound_blasiusV hd
  have hcont : ContinuousOn (fun s ↦ blasiusV d T y s ⟨0, hd⟩ * Real.exp (-s)) (Ioi t) :=
    ((hy.1.continuousOn_blasiusV_coord ⟨0, hd⟩).mono (Ioi_subset_Ici ht)).mul
      (Continuous.continuousOn (by fun_prop))
  have hbound : IntegrableOn (fun s ↦ C * Real.exp (-s)) (Ioi t) :=
    (integrableOn_exp_neg_Ioi t).const_mul C
  refine hbound.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have h1 := (hbd s (ht.trans hs.le)).2.2 ⟨0, hd⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1.1.le (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right h1.2 (Real.exp_pos _).le

/-- **Laplace identity `eq:v0` (lines 446–448)**: for `t ∈ [0, ∞)`,
`v₀(t) = exp t * ∫ s in Ioi t, v₁(s) * exp (-s)`. -/
theorem IsMaximalBlasiusSol.blasiusV0_eq_exp_integral {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsMaximalBlasiusSol d T y) {t : ℝ} (ht : 0 ≤ t) :
    blasiusV0 T y t = Real.exp t * ∫ s in Ioi t, blasiusV d T y s ⟨0, hd⟩ * Real.exp (-s) := by
  obtain ⟨C, _, hbd⟩ := hy.exists_uniform_bound_blasiusV hd
  let g : ℝ → ℝ := fun s ↦ blasiusV0 T y s * Real.exp (-s)
  let g' : ℝ → ℝ := fun s ↦ -(blasiusV d T y s ⟨0, hd⟩ * Real.exp (-s))
  have hderiv : ∀ s ∈ Ici t, HasDerivAt g (g' s) s := fun s hs ↦ by
    have hv0 := hy.1.hasDerivAt_blasiusV0_of_gt_neg_one hd (t := s) (by linarith [ht.trans hs])
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s :=
      ((hasDerivAt_id' s).fun_neg.exp).congr_deriv (by ring)
    refine (hv0.fun_mul hexp).congr_deriv ?_
    dsimp only [g']; ring
  have hlim0 : Tendsto (fun s : ℝ ↦ C * Real.exp (-s)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  have hlim_g : Tendsto g atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
      (by filter_upwards [Ici_mem_atTop (0 : ℝ)] with s hs
          have hs0 : 0 ≤ s := hs
          exact mul_nonneg (hy.1.blasiusV0_pos_of_gt_neg_one (by linarith)).le (Real.exp_pos _).le)
      (by filter_upwards [Ici_mem_atTop (0 : ℝ)] with s hs
          exact mul_le_mul_of_nonneg_right (hbd s hs).2.1 (Real.exp_pos _).le)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (hy.integrableOn_blasiusV1_mul_exp hd ht).neg hlim_g
  rw [MeasureTheory.integral_neg, zero_sub] at hftc
  have hint_pos : ∫ s in Ioi t, blasiusV d T y s ⟨0, hd⟩ * Real.exp (-s) = g t := by linarith
  rw [hint_pos]
  dsimp only [g]
  rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- On `[0, ∞)`, `v₀` and `v` solve the time-changed differential system `eq:systemv` and
satisfy `v₀(t) = exp t * ∫_{Ioi t} v₁(s) exp (-s) ds` (`claim:2`, `eq:v0`). -/
theorem claim2_blasiusV {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsMaximalBlasiusSol d T y) :
    ∀ t ∈ Ici 0,
      HasDerivAt (blasiusV0 T y) (blasiusV0 T y t - blasiusV d T y t ⟨0, hd⟩) t ∧
      (∀ (i : Fin d) (h : i.1 + 1 < d), HasDerivAt (fun s ↦ blasiusV d T y s i)
        (blasiusV d T y t i *
          (blasiusV d T y t ⟨i.1 + 1, h⟩ - blasiusV d T y t ⟨0, hd⟩ - blasiusV d T y t i) /
            blasiusV0 T y t) t) ∧
      (∀ (i : Fin d), ¬ i.1 + 1 < d → HasDerivAt (fun s ↦ blasiusV d T y s i)
        (blasiusV d T y t i *
          (1 - blasiusV d T y t ⟨0, hd⟩ - blasiusV d T y t i) / blasiusV0 T y t) t) ∧
      blasiusV0 T y t = Real.exp t * ∫ s in Ioi t, blasiusV d T y s ⟨0, hd⟩ * Real.exp (-s) := by
  intro t ht
  refine ⟨hy.1.hasDerivAt_blasiusV0_of_gt_neg_one hd (by linarith [mem_Ici.mp ht]),
    fun i h ↦ ?_, fun i h ↦ ?_, hy.blasiusV0_eq_exp_integral hd ht⟩
  · have hc := hy.1.hasDerivAt_blasiusV_coord ht i
    rwa [lvField_apply_of_lt _ h] at hc
  · have hc := hy.1.hasDerivAt_blasiusV_coord ht i
    rwa [lvField_apply_of_not_lt _ h] at hc

end Claim2

/-! ## 5. Claim 3: Lotka–Volterra Time Change `ψ` and System `eq:systemw` -/
section Claim3

/-- Value at `0`: `blasiusPsiInv T y 0 = 0`. -/
theorem blasiusPsiInv_zero (T : ℝ) (y : ℝ → ℝ) : blasiusPsiInv T y 0 = 0 := by
  simp only [blasiusPsiInv_apply, intervalIntegral.integral_same]

/-- Derivative `HasDerivAt (blasiusPsiInv T y) (blasiusV0 T y t)⁻¹ t` on `[0, ∞)`. -/
theorem IsBlasiusSolIco.hasDerivAt_blasiusPsiInv {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (blasiusPsiInv T y) (blasiusV0 T y t)⁻¹ t := by
  let f : ℝ → ℝ := fun s ↦ (blasiusV0 T y s)⁻¹
  have hf_cont : ContinuousOn f (Ioi (-1)) :=
    (hy.continuousOn_blasiusV0_Ioi hd).inv₀ fun s hs ↦ (hy.blasiusV0_pos_of_gt_neg_one hs).ne'
  have huIcc : uIcc 0 t ⊆ Ioi (-1) := fun s hs ↦ by
    rw [uIcc_of_le ht] at hs; exact mem_Ioi.mpr (by linarith [hs.1])
  have ht_Ioi : t ∈ Ioi (-1 : ℝ) := mem_Ioi.mpr (by linarith)
  exact intervalIntegral.integral_hasDerivAt_right (hf_cont.mono huIcc).intervalIntegrable
    (hf_cont.stronglyMeasurableAtFilter isOpen_Ioi t ht_Ioi)
    (hf_cont.continuousAt (isOpen_Ioi.mem_nhds ht_Ioi))

/-- `blasiusPsiInv T y` is strictly increasing on `[0, ∞)`. -/
theorem IsBlasiusSolIco.strictMonoOn_blasiusPsiInv {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) : StrictMonoOn (blasiusPsiInv T y) (Ici 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (fun _ ht ↦ (hy.hasDerivAt_blasiusPsiInv hd ht).continuousAt.continuousWithinAt)
    (fun _ ht ↦ (hy.hasDerivAt_blasiusPsiInv hd (interior_subset ht)).hasDerivWithinAt)
    fun t ht ↦ ?_
  rw [interior_Ici] at ht; have ht0 : 0 < t := ht
  exact inv_pos.mpr (hy.blasiusV0_pos_of_gt_neg_one (by linarith))

/-- `blasiusPsiInv T y t → ∞` as `t → ∞`. -/
theorem IsMaximalBlasiusSol.tendsto_blasiusPsiInv {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsMaximalBlasiusSol d T y) : Tendsto (blasiusPsiInv T y) atTop atTop := by
  obtain ⟨C, hC, hbd⟩ := hy.exists_uniform_bound_blasiusV hd
  have hlow : ∀ t ∈ Ici 0, t / C ≤ blasiusPsiInv T y t := fun t ht ↦ by
    have hf_cont : ContinuousOn (fun s ↦ (blasiusV0 T y s)⁻¹) (Icc 0 t) :=
      ((hy.1.continuousOn_blasiusV0_Ioi hd).mono fun s (hs : s ∈ Icc 0 t) ↦
        mem_Ioi.mpr (by linarith [hs.1])).inv₀ fun s (hs : s ∈ Icc 0 t) ↦
        (hy.1.blasiusV0_pos_of_gt_neg_one (by linarith [hs.1])).ne'
    have hmono := intervalIntegral.integral_mono_on ht
      (intervalIntegrable_const (μ := volume) (c := C⁻¹))
      (hf_cont.intervalIntegrable_of_Icc ht) fun s hs ↦ by
        rw [inv_le_inv₀ hC (hy.1.blasiusV0_pos_of_gt_neg_one (by linarith [hs.1]))]
        exact (hbd s hs.1).2.1
    simpa [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv, blasiusPsiInv_apply]
      using hmono
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_div_const hC)
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
  exact hlow t ht

/-- `blasiusPsiInv T y` is a bijection from `[0, ∞)` onto `[0, ∞)`. -/
theorem IsMaximalBlasiusSol.bijOn_blasiusPsiInv {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsMaximalBlasiusSol d T y) : BijOn (blasiusPsiInv T y) (Ici 0) (Ici 0) := by
  refine ⟨fun t ht ↦ ?_, (hy.1.strictMonoOn_blasiusPsiInv hd).injOn, fun u hu ↦ ?_⟩
  · rcases ht.eq_or_lt with rfl | hpos
    · simp only [mem_Ici, blasiusPsiInv_zero, le_refl]
    · exact (blasiusPsiInv_zero T y ▸
        (hy.1.strictMonoOn_blasiusPsiInv hd) le_rfl ht hpos).le
  · exact intermediate_value_Ici
      (fun _ ht ↦ (hy.1.hasDerivAt_blasiusPsiInv hd ht).continuousAt.continuousWithinAt)
      (hy.tendsto_blasiusPsiInv hd) (by simpa [blasiusPsiInv_zero] using hu)

/-- `ψ(ψ⁻¹(t)) = t` for `t ≥ 0`. -/
theorem IsMaximalBlasiusSol.blasiusPsi_blasiusPsiInv {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsMaximalBlasiusSol d T y) {t : ℝ} (ht : 0 ≤ t) :
    blasiusPsi T y (blasiusPsiInv T y t) = t :=
  (hy.bijOn_blasiusPsiInv hd).invOn_invFunOn.1 ht

/-- `ψ⁻¹(ψ(u)) = u` for `u ≥ 0`. -/
theorem IsMaximalBlasiusSol.blasiusPsiInv_blasiusPsi {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsMaximalBlasiusSol d T y) {u : ℝ} (hu : 0 ≤ u) :
    blasiusPsiInv T y (blasiusPsi T y u) = u :=
  (hy.bijOn_blasiusPsiInv hd).invOn_invFunOn.2 hu

/-- `ψ(0) = 0`. -/
theorem IsMaximalBlasiusSol.blasiusPsi_zero {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsMaximalBlasiusSol d T y) : blasiusPsi T y 0 = 0 := by
  have h := hy.blasiusPsi_blasiusPsiInv hd le_rfl
  rwa [blasiusPsiInv_zero] at h

/-- `ψ(u) ≥ 0` for `u ≥ 0`. -/
theorem IsMaximalBlasiusSol.blasiusPsi_nonneg {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsMaximalBlasiusSol d T y) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ blasiusPsi T y u :=
  (hy.bijOn_blasiusPsiInv hd).surjOn.mapsTo_invFunOn hu

/-- `ψ` is strictly increasing on `[0, ∞)`. -/
theorem IsMaximalBlasiusSol.strictMonoOn_blasiusPsi {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsMaximalBlasiusSol d T y) : StrictMonoOn (blasiusPsi T y) (Ici 0) := by
  intro a ha b hb hab; by_contra hle
  have hba := (hy.1.strictMonoOn_blasiusPsiInv hd).monotoneOn
    (hy.blasiusPsi_nonneg hd hb) (hy.blasiusPsi_nonneg hd ha) (not_lt.mp hle)
  rw [hy.blasiusPsiInv_blasiusPsi hd ha, hy.blasiusPsiInv_blasiusPsi hd hb] at hba
  exact (not_le_of_gt hab) hba

/-- `ψ` is continuous on `[0, ∞)`. -/
theorem IsMaximalBlasiusSol.continuousOn_blasiusPsi {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsMaximalBlasiusSol d T y) : ContinuousOn (blasiusPsi T y) (Ici 0) := by
  have hmono := hy.strictMonoOn_blasiusPsi hd
  have himg : blasiusPsi T y '' Ici 0 = Ici 0 := by
    ext t
    exact ⟨fun ⟨u, hu, hut⟩ ↦ hut ▸ hy.blasiusPsi_nonneg hd hu,
      fun ht ↦ ⟨blasiusPsiInv T y t, (hy.bijOn_blasiusPsiInv hd).mapsTo ht,
        hy.blasiusPsi_blasiusPsiInv hd ht⟩⟩
  intro u hu
  rcases (show 0 ≤ u from hu).eq_or_lt with rfl | hu_pos
  · refine hmono.continuousWithinAt_right_of_surjOn self_mem_nhdsWithin fun t ht ↦ ?_
    have ht0 : 0 ≤ t := (hy.blasiusPsi_zero hd ▸ ht : (0 : ℝ) < t).le
    exact ⟨blasiusPsiInv T y t, (hy.bijOn_blasiusPsiInv hd).mapsTo ht0,
      hy.blasiusPsi_blasiusPsiInv hd ht0⟩
  · have hpos : 0 < blasiusPsi T y u := by
      rw [← hy.blasiusPsi_zero hd]; exact hmono le_rfl hu hu_pos
    have hnhds : Ici (0 : ℝ) ∈ 𝓝 (blasiusPsi T y u) := Ici_mem_nhds hpos
    rw [← himg] at hnhds
    exact (hmono.continuousAt_of_image_mem_nhds (Ici_mem_nhds hu_pos) hnhds).continuousWithinAt

/-- Derivative `HasDerivWithinAt (blasiusPsi T y) (v₀(ψ(u))) (Ici 0) u` for all `u ∈ [0, ∞)`. -/
theorem IsMaximalBlasiusSol.hasDerivWithinAt_blasiusPsi {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsMaximalBlasiusSol d T y) {u : ℝ} (hu : u ∈ Ici 0) :
    HasDerivWithinAt (blasiusPsi T y) (blasiusV0 T y (blasiusPsi T y u)) (Ici 0) u := by
  have hpsi_mem : blasiusPsi T y u ∈ Ici 0 := hy.blasiusPsi_nonneg hd hu
  have hpsi0 : 0 ≤ blasiusPsi T y u := hpsi_mem
  have hv0_pos : 0 < blasiusV0 T y (blasiusPsi T y u) :=
    hy.1.blasiusV0_pos_of_gt_neg_one (by linarith)
  let f' : ℝ ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ (inv_ne_zero hv0_pos.ne'))
  have hf_fderiv : HasFDerivWithinAt (blasiusPsiInv T y) (f' : ℝ →L[ℝ] ℝ)
      (Ici 0) (blasiusPsi T y u) := (hy.1.hasDerivAt_blasiusPsiInv hd hpsi_mem).hasDerivWithinAt
  have hg_tendsto : Tendsto (blasiusPsi T y) (𝓝[Ici 0] u) (𝓝[Ici 0] (blasiusPsi T y u)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hy.continuousOn_blasiusPsi hd u hu,
      eventually_nhdsWithin_of_forall fun r hr ↦ hy.blasiusPsi_nonneg hd hr⟩
  have hfg : ∀ᶠ r in 𝓝[Ici 0] u, blasiusPsiInv T y (blasiusPsi T y r) = r :=
    eventually_nhdsWithin_of_forall fun r hr ↦ hy.blasiusPsiInv_blasiusPsi hd hr
  refine (HasFDerivWithinAt.of_local_left_inverse hg_tendsto hf_fderiv hu hfg
    ).hasDerivWithinAt.congr_deriv ?_
  change f'.symm 1 = blasiusV0 T y (blasiusPsi T y u)
  simp [f', inv_inv]

/-- The reparametrized trajectory `w(t) = v(ψ(t))` starts in `lvPosOrthant d` and is a global
forward solution of `ODE.lvField d` inside `lvPosOrthant d` (`claim:3`, `eq:w`, `eq:systemw`). -/
theorem IsMaximalBlasiusSol.isGlobalForwardODESol_blasiusW {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsMaximalBlasiusSol d T y) :
    blasiusW d T y 0 ∈ lvPosOrthant d ∧
    IsGlobalForwardODESol (lvField d) (lvPosOrthant d) (blasiusW d T y 0) (blasiusW d T y) ∧
    IsGlobalForwardODESol (lvField d) univ (blasiusW d T y 0) (blasiusW d T y) := by
  have hpos : ∀ t ∈ Ici 0, blasiusW d T y t ∈ lvPosOrthant d := fun t ht i ↦ by
    rw [blasiusW_apply]; exact hy.1.blasiusV_pos (hy.blasiusPsi_nonneg hd ht) i
  have hderiv : ∀ t ∈ Ici 0,
      HasDerivWithinAt (blasiusW d T y) (lvField d (blasiusW d T y t)) (Ici 0) t := by
    intro t ht
    have hpsi_nn : 0 ≤ blasiusPsi T y t := hy.blasiusPsi_nonneg hd ht
    have hv : HasDerivAt (blasiusV d T y)
        (fun i ↦ lvField d (blasiusV d T y (blasiusPsi T y t)) i /
          blasiusV0 T y (blasiusPsi T y t)) (blasiusPsi T y t) :=
      hasDerivAt_pi.mpr fun i ↦ hy.1.hasDerivAt_blasiusV_coord hpsi_nn i
    have hv0_ne : blasiusV0 T y (blasiusPsi T y t) ≠ 0 :=
      (hy.1.blasiusV0_pos_of_gt_neg_one (by linarith)).ne'
    have hcomp := hv.scomp_hasDerivWithinAt t (hy.hasDerivWithinAt_blasiusPsi hd ht)
    refine hcomp.congr_deriv ?_
    ext i; simp only [blasiusW_def, smul_eq_mul, Pi.smul_apply, mul_div_cancel₀ _ hv0_ne]
  have hsol_pos : IsGlobalForwardODESol (lvField d) (lvPosOrthant d)
      (blasiusW d T y 0) (blasiusW d T y) := ⟨rfl, hpos, hderiv⟩
  exact ⟨hpos 0 le_rfl, hsol_pos, hsol_pos.mono_domain (subset_univ _)⟩

/-- Coordinatewise Lotka–Volterra differential system `eq:systemw` satisfied by
`w(t) = v(ψ(t))` on `[0, ∞)` (`claim:3`, `eq:w`). -/
theorem claim3_blasiusW {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsMaximalBlasiusSol d T y) :
    blasiusW d T y 0 ∈ lvPosOrthant d ∧
    (∀ t ∈ Ici 0, ∀ i : Fin d, 0 < blasiusW d T y t i) ∧
    (∀ t ∈ Ici 0, ∀ (i : Fin d) (h : i.1 + 1 < d), HasDerivWithinAt (fun s ↦ blasiusW d T y s i)
      (blasiusW d T y t i *
        (blasiusW d T y t ⟨i.1 + 1, h⟩ - blasiusW d T y t ⟨0, hd⟩ - blasiusW d T y t i))
      (Ici 0) t) ∧
    (∀ t ∈ Ici 0, ∀ (i : Fin d), ¬ i.1 + 1 < d → HasDerivWithinAt (fun s ↦ blasiusW d T y s i)
      (blasiusW d T y t i * (1 - blasiusW d T y t ⟨0, hd⟩ - blasiusW d T y t i)) (Ici 0) t) := by
  obtain ⟨hw0, hsol, _⟩ := hy.isGlobalForwardODESol_blasiusW hd
  refine ⟨hw0, fun t ht i ↦ hsol.mem_domain ht i, fun t ht i h ↦ ?_, fun t ht i h ↦ ?_⟩
  · have hc := hasDerivWithinAt_pi.mp (hsol.hasDerivWithinAt ht) i
    rwa [lvField_apply_of_lt _ h] at hc
  · have hc := hasDerivWithinAt_pi.mp (hsol.hasDerivWithinAt ht) i
    rwa [lvField_apply_of_not_lt _ h] at hc

end Claim3

/-! ## 6. Auxiliary Algebraic, Laplace, and Time-Change Bridges for `thm:main` -/
section Bridges

/-- Telescoping product identity (line 519): for `j ≤ d` and `t ∈ (0, T)`,
`∏ i : Fin j, u_{i+1}(t) = y^(j)(t) / y(t)^(j+1)`. -/
theorem IsBlasiusSolIco.prod_blasiusU_eq {d : ℕ} {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) {j : ℕ} (hj : j ≤ d) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    (∏ i : Fin j, blasiusU d y t (Fin.castLE hj i)) = iteratedDeriv j y t / y t ^ (j + 1) := by
  induction j with
  | zero => simp [iteratedDeriv_zero, div_self (hy.pos_of_mem_Ioo ht).ne']
  | succ j ih =>
    rw [Fin.prod_univ_castSucc]
    have hj_le : j ≤ d := Nat.le_of_succ_le hj
    have hcast : ∀ i : Fin j, Fin.castLE hj i.castSucc = Fin.castLE hj_le i := fun _ ↦ rfl
    simp_rw [hcast, ih hj_le, blasiusU_apply, Fin.val_castLE, Fin.val_last]
    have hy_ne : y t ≠ 0 := (hy.pos_of_mem_Ioo ht).ne'
    have hyj_ne : iteratedDeriv j y t ≠ 0 := (hy.iteratedDeriv_pos_of_mem_Ioo hj_le ht).ne'
    field_simp [hy_ne, hyj_ne]; ring

/-- Normalized derivative identity (lines 521, 530): for `j ≤ d` and `t ∈ (0, T)`,
`(T - t)^(j+1) * y^(j)(t) = (u₀(t))⁻¹ ^ (j+1) * ∏ i : Fin j, u_{i+1}(t)`. -/
theorem IsBlasiusSolIco.mul_pow_iteratedDeriv_eq_prod_blasiusU {d : ℕ} {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) {j : ℕ} (hj : j ≤ d) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    (T - t) ^ (j + 1) * iteratedDeriv j y t =
      (blasiusU0 T y t)⁻¹ ^ (j + 1) * ∏ i : Fin j, blasiusU d y t (Fin.castLE hj i) := by
  rw [hy.prod_blasiusU_eq hj ht, blasiusU0_apply, inv_inv, mul_pow]
  field_simp [(hy.pos_of_mem_Ioo ht).ne']

/-- `v₀(t) → 1 / (d + 1)` as `t → ∞` whenever `v₁(t) → 1 / (d + 1)` (line 514). -/
theorem IsMaximalBlasiusSol.tendsto_blasiusV0_of_tendsto_blasiusV1 {d : ℕ} (hd : 1 ≤ d)
    {T : ℝ} {y : ℝ → ℝ} (hy : IsMaximalBlasiusSol d T y)
    (hv1 : Tendsto (fun t ↦ blasiusV d T y t ⟨0, hd⟩) atTop (𝓝 (1 / (d + 1 : ℝ)))) :
    Tendsto (blasiusV0 T y) atTop (𝓝 (1 / (d + 1 : ℝ))) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hv1 (ε / 2) (half_pos hε)
  refine ⟨max M 0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right M 0).trans ht
  have htM : M ≤ t := (le_max_left M 0).trans ht
  have hint_v1 := hy.integrableOn_blasiusV1_mul_exp hd ht0
  let L : ℝ := 1 / (d + 1 : ℝ)
  have hint_L : IntegrableOn (fun s ↦ L * Real.exp (-s)) (Ioi t) :=
    (integrableOn_exp_neg_Ioi t).const_mul L
  have hL_eq : L = Real.exp t * ∫ s in Ioi t, L * Real.exp (-s) := by
    rw [MeasureTheory.integral_const_mul, integral_exp_neg_Ioi t, mul_left_comm, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, mul_one]
  have hdiff : blasiusV0 T y t - L =
      Real.exp t * ∫ s in Ioi t, (blasiusV d T y s ⟨0, hd⟩ - L) * Real.exp (-s) := by
    rw [hy.blasiusV0_eq_exp_integral hd ht0]
    conv_lhs => rhs; rw [hL_eq]
    rw [← mul_sub, ← MeasureTheory.integral_sub hint_v1 hint_L]
    congr 1
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
  have hint_diff : IntegrableOn (fun s ↦ (blasiusV d T y s ⟨0, hd⟩ - L) * Real.exp (-s))
      (Ioi t) :=
    (hint_v1.sub hint_L).congr_fun (fun s _ ↦ by dsimp only [Pi.sub_apply]; ring)
      measurableSet_Ioi
  have hint_bd : IntegrableOn (fun s ↦ (ε / 2) * Real.exp (-s)) (Ioi t) :=
    (integrableOn_exp_neg_Ioi t).const_mul (ε / 2)
  have hnorm_le : ‖∫ s in Ioi t, (blasiusV d T y s ⟨0, hd⟩ - L) * Real.exp (-s)‖ ≤
      ∫ s in Ioi t, (ε / 2) * Real.exp (-s) := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans
      (MeasureTheory.setIntegral_mono_on hint_diff.norm hint_bd measurableSet_Ioi fun s hs ↦ ?_)
    have hdist : ‖blasiusV d T y s ⟨0, hd⟩ - L‖ < ε / 2 := by
      simpa only [Real.norm_eq_abs, Real.dist_eq, L] using hM s (htM.trans (mem_Ioi.mp hs).le)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-s))]
    exact mul_le_mul_of_nonneg_right hdist.le (Real.exp_pos _).le
  have hnorm_bd : ∫ s in Ioi t, (ε / 2) * Real.exp (-s) = (ε / 2) * Real.exp (-t) := by
    rw [MeasureTheory.integral_const_mul, integral_exp_neg_Ioi t]
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (Real.exp_pos t)]
  calc Real.exp t * ‖∫ s in Ioi t, (blasiusV d T y s ⟨0, hd⟩ - L) * Real.exp (-s)‖
      ≤ Real.exp t * ((ε / 2) * Real.exp (-t)) :=
        mul_le_mul_of_nonneg_left (hnorm_le.trans_eq hnorm_bd) (Real.exp_pos t).le
    _ = ε / 2 := by rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ < ε := half_lt_self hε

/-- Lower bound `c ≤ v₀(t)` from `c ≤ v₁(s)` on `[0, ∞)` via `eq:v0` (line 524). -/
theorem IsMaximalBlasiusSol.blasiusV0_ge_of_blasiusV1_ge {d : ℕ} (hd : 1 ≤ d)
    {T : ℝ} {y : ℝ → ℝ} (hy : IsMaximalBlasiusSol d T y) {c : ℝ}
    (hv1 : ∀ t ∈ Ici 0, c ≤ blasiusV d T y t ⟨0, hd⟩) :
    ∀ t ∈ Ici 0, c ≤ blasiusV0 T y t := fun t ht ↦ by
  rw [hy.blasiusV0_eq_exp_integral hd ht]
  have hmono := MeasureTheory.setIntegral_mono_on ((integrableOn_exp_neg_Ioi t).const_mul c)
    (hy.integrableOn_blasiusV1_mul_exp hd ht) measurableSet_Ioi fun s hs ↦
      mul_le_mul_of_nonneg_right (hv1 s (ht.trans (mem_Ioi.mp hs).le)) (Real.exp_pos _).le
  have hc_int : ∫ s in Ioi t, c * Real.exp (-s) = c * Real.exp (-t) := by
    rw [MeasureTheory.integral_const_mul, integral_exp_neg_Ioi t]
  calc c = Real.exp t * (c * Real.exp (-t)) := by
        rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = Real.exp t * ∫ s in Ioi t, c * Real.exp (-s) := by rw [hc_int]
    _ ≤ Real.exp t * ∫ s in Ioi t, blasiusV d T y s ⟨0, hd⟩ * Real.exp (-s) :=
        mul_le_mul_of_nonneg_left hmono (Real.exp_pos t).le

/-- Change of variables `∫_{φ(0)}^{φ(t)} y(s) ds = ψ⁻¹(t)` for `t ≥ 0` (line 538). -/
theorem IsMaximalBlasiusSol.integral_blasiusPhi_eq_blasiusPsiInv {d : ℕ}
    {T : ℝ} {y : ℝ → ℝ} (hy : IsMaximalBlasiusSol d T y) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in blasiusT0 T..blasiusPhi T t, y s = blasiusPsiInv T y t := by
  have huIcc : [[(0 : ℝ), t]] = Icc 0 t := uIcc_of_le ht
  have hphi_cont : ContinuousOn (fun r ↦ T - blasiusPhi T r) [[(0 : ℝ), t]] :=
    continuousOn_const.sub fun r _ ↦ (hasDerivAt_blasiusPhi T r).continuousAt.continuousWithinAt
  have hy_cont : ContinuousOn y (blasiusPhi T '' [[(0 : ℝ), t]]) := hy.1.continuousOn.mono <| by
    rintro _ ⟨r, hr, rfl⟩; rw [huIcc] at hr
    exact Ioo_subset_Ico_self (blasiusPhi_mem_Ioo_of_gt_neg_one hy.1.pos (by linarith [hr.1]))
  have hsub := intervalIntegral.integral_comp_mul_deriv' (fun r _ ↦ hasDerivAt_blasiusPhi T r)
    hphi_cont hy_cont
  rw [blasiusPhi_zero] at hsub; rw [← hsub, blasiusPsiInv_apply]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [Function.comp_apply, blasiusV0_apply, blasiusU0_apply, inv_inv, mul_comm]

/-- Time-changed integral identity (line 544): for `t ≥ 0`,
`∫ s in 0..t, w₁(s) ds = ∫ r in 0..ψ(t), v₁(r) / v₀(r) dr`. -/
theorem IsMaximalBlasiusSol.integral_blasiusW1_eq {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsMaximalBlasiusSol d T y) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, blasiusW d T y s ⟨0, hd⟩ =
      ∫ r in (0 : ℝ)..blasiusPsi T y t, blasiusV d T y r ⟨0, hd⟩ / blasiusV0 T y r := by
  have huIcc : [[(0 : ℝ), t]] = Icc 0 t := uIcc_of_le ht
  have hpsi_cont : ContinuousOn (blasiusPsi T y) [[(0 : ℝ), t]] :=
    (hy.continuousOn_blasiusPsi hd).mono (huIcc ▸ Icc_subset_Ici_self)
  have hff' : ∀ s ∈ Ioo (min 0 t) (max 0 t),
      HasDerivWithinAt (blasiusPsi T y) (blasiusV0 T y (blasiusPsi T y s)) (Ioi s) s := by
    intro s hs; rw [min_eq_left ht, max_eq_right ht] at hs
    exact ((hy.hasDerivWithinAt_blasiusPsi hd hs.1.le).hasDerivAt
      (Ici_mem_nhds hs.1)).hasDerivWithinAt
  have hv0_cont : ContinuousOn (blasiusV0 T y) (Ici 0) :=
    (hy.1.continuousOn_blasiusV0_Ioi hd).mono fun s (hs : s ∈ Ici 0) ↦
      mem_Ioi.mpr (by linarith [mem_Ici.mp hs])
  have hf'_cont : ContinuousOn (fun s ↦ blasiusV0 T y (blasiusPsi T y s)) [[(0 : ℝ), t]] :=
    hv0_cont.comp hpsi_cont fun s hs ↦ hy.blasiusPsi_nonneg hd (huIcc ▸ hs).1
  have hg_cont : ContinuousOn (fun r ↦ blasiusV d T y r ⟨0, hd⟩ / blasiusV0 T y r)
      (blasiusPsi T y '' [[(0 : ℝ), t]]) := by
    have himg : blasiusPsi T y '' [[(0 : ℝ), t]] ⊆ Ici 0 := by
      rintro _ ⟨s, hs, rfl⟩; rw [huIcc] at hs; exact hy.blasiusPsi_nonneg hd hs.1
    exact (((hy.1.continuousOn_blasiusV_coord ⟨0, hd⟩).div hv0_cont
      fun r (hr : r ∈ Ici 0) ↦
        (hy.1.blasiusV0_pos_of_gt_neg_one (by linarith [mem_Ici.mp hr])).ne')).mono himg
  have hcomp := intervalIntegral.integral_comp_mul_deriv'' hpsi_cont hff' hf'_cont hg_cont
  rw [hy.blasiusPsi_zero hd] at hcomp; rw [← hcomp]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [huIcc] at hs
  have hv0_ne : blasiusV0 T y (blasiusPsi T y s) ≠ 0 :=
    (hy.1.blasiusV0_pos_of_gt_neg_one (by linarith [hy.blasiusPsi_nonneg hd hs.1])).ne'
  simp only [Function.comp_apply, blasiusW_apply]; rw [div_mul_cancel₀ _ hv0_ne]

/-- Integrated `v₀'/v₀` identity (line 548): for `t ≥ 0`,
`log (v₀(ψ(t))) - log (v₀(0)) = ψ(t) - ∫ r in 0..ψ(t), v₁(r) / v₀(r) dr`. -/
theorem IsMaximalBlasiusSol.log_blasiusV0_sub_eq {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsMaximalBlasiusSol d T y) {t : ℝ} (ht : 0 ≤ t) :
    Real.log (blasiusV0 T y (blasiusPsi T y t)) - Real.log (blasiusV0 T y 0) =
      blasiusPsi T y t -
        ∫ r in (0 : ℝ)..blasiusPsi T y t, blasiusV d T y r ⟨0, hd⟩ / blasiusV0 T y r := by
  have hpsi_nn : 0 ≤ blasiusPsi T y t := hy.blasiusPsi_nonneg hd ht
  have huIcc : [[(0 : ℝ), blasiusPsi T y t]] = Icc 0 (blasiusPsi T y t) := uIcc_of_le hpsi_nn
  have hderiv : ∀ r ∈ [[(0 : ℝ), blasiusPsi T y t]],
      HasDerivAt (fun s ↦ Real.log (blasiusV0 T y s))
        (1 - blasiusV d T y r ⟨0, hd⟩ / blasiusV0 T y r) r := by
    intro r hr; rw [huIcc] at hr
    have hr0 : 0 ≤ r := hr.1
    have hv0_ne : blasiusV0 T y r ≠ 0 := (hy.1.blasiusV0_pos_of_gt_neg_one (by linarith)).ne'
    refine ((hy.1.hasDerivAt_blasiusV0_of_gt_neg_one hd (by linarith)).log hv0_ne).congr_deriv ?_
    field_simp [hv0_ne]
  have hv0_cont : ContinuousOn (blasiusV0 T y) (Ici 0) :=
    (hy.1.continuousOn_blasiusV0_Ioi hd).mono fun s (hs : s ∈ Ici 0) ↦
      mem_Ioi.mpr (by linarith [mem_Ici.mp hs])
  have hcont_q : ContinuousOn (fun r ↦ blasiusV d T y r ⟨0, hd⟩ / blasiusV0 T y r)
      [[(0 : ℝ), blasiusPsi T y t]] := by
    rw [huIcc]
    exact ((hy.1.continuousOn_blasiusV_coord ⟨0, hd⟩).mono Icc_subset_Ici_self).div
      (hv0_cont.mono Icc_subset_Ici_self)
      fun r (hr : r ∈ Icc 0 (blasiusPsi T y t)) ↦
        (hy.1.blasiusV0_pos_of_gt_neg_one (by linarith [hr.1])).ne'
  have hint_q := hcont_q.intervalIntegrable (μ := volume)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_const.sub hint_q)
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint_q,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hftc
  linarith

end Bridges

end Papers.arxiv_2502_15673.ODE
