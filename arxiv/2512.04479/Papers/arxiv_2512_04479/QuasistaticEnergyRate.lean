module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Gupta, "Irreversibility condition and
   stability of equilibria in the inverse-deformation approach to fracture", arXiv:2512.04479 (v2),
   https://arxiv.org/abs/2512.04479. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04479.CrackRegularity
public import Papers.arxiv_2512_04479.ExternalWork

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cauchy Stress Constancy and Quasistatic Subinterval Energy Rate

First part of Section 3 of `arXiv:2512.04479v2` (`1D_Dissipation.tex`) under standard Lean
axioms: inverse Cauchy stress constancy on unbroken and broken intervals (Section 2.3,
`\eqref{cauchy}`), quasistatic subinterval energy rate $\dot{U}^*_\varepsilon$ via
moving-endpoint Leibniz differentiation and two-step integration by parts (`\eqref{ud}`–
`\eqref{ud3}`), and the reciprocal strain time-derivative chain rule supporting Section 3.1
(`\eqref{p0}`–`\eqref{p1}`, `\eqref{ras}`).

## Main definitions

* `Papers.arxiv_2512_04479.subintervalInvEnergy` (with `subintervalInvEnergy_def`): subinterval
  regularized inverse energy $U^*_\varepsilon$.
* `Papers.arxiv_2512_04479.timeVelocity` (with `timeVelocity_def`): pointwise time velocity
  $v(t, y) = \partial_t h(t, y)$.

## Main results

* `Papers.arxiv_2512_04479.invCauchyStress_const_on_goodSet`,
  `Papers.arxiv_2512_04479.invCauchyStress_eq_on_goodSet_of_broken_endpoint`,
  `Papers.arxiv_2512_04479.invCauchyStress_eq_on_brokenSet`.
* `Papers.arxiv_2512_04479.subintervalInvEnergy_eq_invEnergy`,
  `Papers.arxiv_2512_04479.jumpAt_energyDensity_eq_zero`,
  `Papers.arxiv_2512_04479.hasDerivAt_materialEndpoint`,
  `Papers.arxiv_2512_04479.hasDerivAt_subintervalInvEnergy_ibp`,
  `Papers.arxiv_2512_04479.deriv_subintervalInvEnergy`,
  `Papers.arxiv_2512_04479.hasDerivAt_one_div_strain_along`.

## Source correspondence

* `1D_Dissipation.tex` (Section 3, lines 408–509; with Cauchy
  stress constancy from Section 2.3, lines 398–405):
  * Inverse Cauchy stress constancy (`\eqref{cauchy}`, Section 2.3, lines 398–405):
    `invCauchyStress_const_on_goodSet`, `invCauchyStress_eq_on_goodSet_of_broken_endpoint`,
    `invCauchyStress_eq_on_brokenSet`.
  * Quasistatic energy rate (`\eqref{ud}`–`\eqref{ud3}`, lines 442–469, and `\eqref{fbc}`,
    line 451): `subintervalInvEnergy`, `subintervalInvEnergy_eq_invEnergy`, `timeVelocity`,
    `jumpAt_energyDensity_eq_zero`, `hasDerivAt_materialEndpoint`,
    `hasDerivAt_subintervalInvEnergy_ibp`, `deriv_subintervalInvEnergy`.
  * Reciprocal strain time-derivative chain rule supporting Section 3.1 (`\eqref{p0}`–`\eqref{p1}`,
    `\eqref{ras}`, lines 473–483): `hasDerivAt_one_div_strain_along`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2512_04479

/-! ### 1. Cauchy Stress Constancy on `goodSet` and `brokenSet` (`\eqref{cauchy}`) -/

section CauchyStress

variable {lam : ℝ}

private lemma contDiffAt_iteratedDeriv {f : ℝ → ℝ} {x : ℝ} :
    ∀ {k m : ℕ}, ContDiffAt ℝ (m + k : ℕ) f x → ContDiffAt ℝ m (iteratedDeriv k f) x
  | 0, _, hf => by simpa using hf
  | k + 1, m, hf => by
    rw [iteratedDeriv_succ']
    exact contDiffAt_iteratedDeriv (hf.derivWithin (by norm_cast))

private lemma hasDerivAt_iteratedDeriv_succ {f : ℝ → ℝ} {k : ℕ} {y : ℝ}
    (hf : ContDiffAt ℝ (k + 1) f y) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f y) y := by
  rw [iteratedDeriv_succ]
  exact ((contDiffAt_iteratedDeriv (k := k) (m := 1)
    (by simpa [Nat.add_comm] using hf)).differentiableAt one_ne_zero).hasDerivAt

/-- On any open connected subset `G ⊆ goodSet hlam h` of a measure equilibrium `(h, μ)`, the
inverse Cauchy stress `σ(y) = ε^2 (h''' h' - h''^2 / 2) + W*(h') - h' S*(h')` is constant. -/
theorem invCauchyStress_const_on_goodSet {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam} {μ : Measure ℝ}
    (hm : IsMeasureEquilibrium ε W_star hlam h μ) {G : Set ℝ}
    (hG_sub : G ⊆ goodSet hlam h) (hG_open : IsOpen G) (hG_conn : IsPreconnected G)
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ G) (hy₂ : y₂ ∈ G) :
    invCauchyStress ε W_star (deriv (invDefVal hlam h) y₁)
        (iteratedDeriv 2 (invDefVal hlam h) y₁) (iteratedDeriv 3 (invDefVal hlam h) y₁) =
      invCauchyStress ε W_star (deriv (invDefVal hlam h) y₂)
        (iteratedDeriv 2 (invDefVal hlam h) y₂) (iteratedDeriv 3 (invDefVal hlam h) y₂) := by
  have hc4 := contDiffOn_four_goodSet_of_isMeasureEquilibrium hε hWs hlam hm hG_sub hG_open hG_conn
  let H := invDefVal hlam h
  let σfn : ℝ → ℝ := fun y ↦
    invCauchyStress ε W_star (deriv H y) (iteratedDeriv 2 H y) (iteratedDeriv 3 H y)
  have hG_Ioo : G ⊆ Ioo 0 lam := by
    rw [← interior_Icc (a := (0 : ℝ)) (b := lam)]
    exact hG_open.subset_interior_iff.2
      (hG_sub.trans fun _ hy ↦ ((mem_goodSet_iff hlam h _).1 hy).1)
  have hσ_deriv : ∀ y ∈ G, HasDerivAt σfn 0 y := fun y hy ↦ by
    have hcd : ContDiffAt ℝ 4 H y := (hc4 y hy).contDiffAt (hG_open.mem_nhds hy)
    have hd1 : HasDerivAt (deriv H) (iteratedDeriv 2 H y) y := by
      simpa only [iteratedDeriv_one] using
        hasDerivAt_iteratedDeriv_succ (k := 1) (hcd.of_le (by norm_num))
    have hd2 := hasDerivAt_iteratedDeriv_succ (k := 2) (hcd.of_le (by norm_num))
    have hd3 := hasDerivAt_iteratedDeriv_succ (k := 3) (hcd.of_le (by norm_num))
    have hcomb := ((((hd3.mul hd1).sub ((hd2.pow 2).div_const 2)).const_mul (ε ^ 2)).add
      ((hasDerivAt_W_star_invStress hWs (deriv H y)).comp y hd1)).sub
      (hd1.mul ((hasDerivAt_invStress_invModulus hWs (deriv H y)).comp y hd1))
    have hode := iteratedDeriv_four_ode_on_goodSet hε hWs hlam hm hG_sub hG_open hG_conn hy
    rw [← (hasDerivAt_invDefVal hlam h (hG_Ioo hy)).deriv] at hode
    refine (hcomb.congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [σfn, invCauchyStress_def])
    simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    calc
      ε ^ 2 * (iteratedDeriv 4 H y * deriv H y + iteratedDeriv 3 H y * iteratedDeriv 2 H y -
          2 * iteratedDeriv 2 H y * iteratedDeriv 3 H y / 2) +
          invStress W_star (deriv H y) * iteratedDeriv 2 H y -
          (iteratedDeriv 2 H y * invStress W_star (deriv H y) +
            deriv H y * (invModulus W_star (deriv H y) * iteratedDeriv 2 H y))
        = deriv H y * (ε ^ 2 * iteratedDeriv 4 H y -
            invModulus W_star (deriv H y) * iteratedDeriv 2 H y) := by ring
      _ = 0 := by rw [hode, mul_zero]
  exact hG_conn.ordConnected.convex.is_const_of_fderivWithin_eq_zero
    (fun y hy ↦ (hσ_deriv y hy).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ by
      rw [(hσ_deriv y hy).hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (hG_open.uniqueDiffOn y hy)]
      ext; simp) hy₁ hy₂

/-- On any open subinterval `(a, b) ⊆ goodSet hlam h` having an endpoint `a` or `b` in
`brokenSet hlam h`, the inverse Cauchy stress equals `W*(0)` identically on `(a, b)`. -/
theorem invCauchyStress_eq_on_goodSet_of_broken_endpoint {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam} {μ : Measure ℝ}
    (hm : IsMeasureEquilibrium ε W_star hlam h μ) {a b : ℝ} (hab_lt : a < b)
    (hG : Ioo a b ⊆ goodSet hlam h)
    (hend : a ∈ brokenSet hlam h ∨ b ∈ brokenSet hlam h) {y : ℝ} (hy : y ∈ Ioo a b) :
    invCauchyStress ε W_star (deriv (invDefVal hlam h) y)
        (iteratedDeriv 2 (invDefVal hlam h) y) (iteratedDeriv 3 (invDefVal hlam h) y) =
      W_star 0 := by
  let H := invDefVal hlam h
  let σ₀ := invCauchyStress ε W_star (deriv H y) (iteratedDeriv 2 H y) (iteratedDeriv 3 H y)
  have hc2 := contDiffOn_two_Icc_of_isMeasureEquilibrium hε hWs hlam hm
  have hIoo_sub : Ioo a b ⊆ Ioo 0 lam := by
    rw [← interior_Icc (a := (0 : ℝ)) (b := lam)]
    exact isOpen_Ioo.subset_interior_iff.2
      (hG.trans fun _ hz ↦ ((mem_goodSet_iff hlam h _).1 hz).1)
  have hcont_H'' : ContinuousOn (iteratedDerivWithin 2 H (Icc 0 lam)) (Icc 0 lam) :=
    hc2.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hlam)
  let R : ℝ → ℝ := fun z ↦
    (ε ^ 2)⁻¹ * (invStress W_star (invDefStrain hlam h z) - duBoisReymondConst W_star hlam h μ)
  have hR_cont : Continuous R := continuous_const.mul
    (((continuous_invStress hWs).comp (continuous_invDefStrain hlam h)).sub continuous_const)
  have hpt : ∀ c ∈ Icc a b, c ∈ brokenSet hlam h → (𝓝[Ioo a b] c).NeBot → σ₀ = W_star 0 := by
    intro c _ hcB _
    have hcIcc0 : c ∈ Icc 0 lam := ((mem_brokenSet_iff hlam h c).1 hcB).1
    have ht1 : Tendsto (invDefStrain hlam h) (𝓝[Ioo a b] c) (𝓝 0) :=
      (((continuous_invDefStrain hlam h).continuousOn c hcIcc0).mono
        (hIoo_sub.trans Ioo_subset_Icc_self)).tendsto.trans_eq
        (congrArg 𝓝 ((mem_brokenSet_iff hlam h c).1 hcB).2)
    have ht2 : Tendsto (iteratedDerivWithin 2 H (Icc 0 lam)) (𝓝[Ioo a b] c) (𝓝 0) :=
      ((hcont_H'' c hcIcc0).mono (hIoo_sub.trans Ioo_subset_Icc_self)).tendsto.trans_eq
        (congrArg 𝓝 (iteratedDerivWithin_two_eq_zero_of_mem_brokenSet
          hε hWs hlam hm.isEquilibrium hcB))
    have ht3 := (hR_cont.continuousAt (x := c)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioo a b))
    have hlim_expr : Tendsto (fun z ↦ invCauchyStress ε W_star (invDefStrain hlam h z)
        (iteratedDerivWithin 2 H (Icc 0 lam) z) (R z)) (𝓝[Ioo a b] c) (𝓝 (W_star 0)) := by
      simpa [invCauchyStress_def] using
        ((((ht3.mul ht1).sub ((ht2.pow 2).div_const 2)).const_mul (ε ^ 2)).add
          ((hWs.continuous.continuousAt (x := 0)).tendsto.comp ht1)).sub
          (ht1.mul (((continuous_invStress hWs).continuousAt (x := 0)).tendsto.comp ht1))
    refine tendsto_nhds_unique
      (tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact (invCauchyStress_const_on_goodSet hε hWs hlam hm hG isOpen_Ioo
          isPreconnected_Ioo hz hy).symm))
      (hlim_expr.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hid := iteratedDeriv_three_eq_on_goodSet hε hWs hlam hm hG isOpen_Ioo isPreconnected_Ioo hz
    rw [(hasDerivAt_invDefVal hlam h (hIoo_sub hz)).deriv,
      iteratedDeriv_two_eq_iteratedDerivWithin_Icc hlam h (hIoo_sub hz)]
    dsimp [R, H]; rw [← hid, inv_mul_cancel_left₀ (sq_pos_of_pos hε).ne']
  rcases hend with haB | hbB
  · exact hpt a (left_mem_Icc.2 hab_lt.le) haB
      (by rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hab_lt.ne]
          exact left_mem_Icc.2 hab_lt.le)
  · exact hpt b (right_mem_Icc.2 hab_lt.le) hbB
      (by rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hab_lt.ne]
          exact right_mem_Icc.2 hab_lt.le)

/-- On any open subinterval `(a, b) ⊆ brokenSet hlam h`, the inverse Cauchy stress equals
`W*(0)` identically. -/
theorem invCauchyStress_eq_on_brokenSet (ε : ℝ) (W_star : ℝ → ℝ) (hlam : 0 < lam)
    {h : BarH2 lam} {a b : ℝ} (hab : Ioo a b ⊆ brokenSet hlam h) {y : ℝ} (hy : y ∈ Ioo a b) :
    invCauchyStress ε W_star (deriv (invDefVal hlam h) y)
        (iteratedDeriv 2 (invDefVal hlam h) y) (iteratedDeriv 3 (invDefVal hlam h) y) =
      W_star 0 := by
  have hsub : Ioo a b ⊆ Ioo 0 lam := by
    rw [← interior_Icc (a := (0 : ℝ)) (b := lam)]
    exact isOpen_Ioo.subset_interior_iff.2 (hab.trans (brokenSet_subset_Icc hlam h))
  rw [invCauchyStress_def, (hasDerivAt_invDefVal hlam h (hsub hy)).deriv,
    ((mem_brokenSet_iff hlam h y).1 (hab hy)).2,
    iteratedDeriv_two_eq_zero_of_subset_brokenSet hlam hab hy,
    iteratedDeriv_three_eq_zero_of_subset_brokenSet hlam hab hy]
  ring

end CauchyStress

/-! ### 2. Quasistatic Subinterval Energy Rate (`\eqref{ud}`–`\eqref{ud3}`) and Strain Rate -/

section QuasistaticEnergyRate

/-- Subinterval regularized inverse energy
`U*_ε(t) = ∫_{Δ₁}^{Δ₂} (ε^2 / 2 * (h''(y))^2 + W*(h'(y))) dy`. -/
def subintervalInvEnergy (ε : ℝ) (W_star : ℝ → ℝ) (Δ₁ Δ₂ : ℝ) (h : ℝ → ℝ) : ℝ :=
  ∫ y in Δ₁..Δ₂, (ε ^ 2 / 2 * (iteratedDeriv 2 h y) ^ 2 + W_star (deriv h y))

theorem subintervalInvEnergy_def (ε : ℝ) (W_star : ℝ → ℝ) (Δ₁ Δ₂ : ℝ) (h : ℝ → ℝ) :
    subintervalInvEnergy ε W_star Δ₁ Δ₂ h =
      ∫ y in Δ₁..Δ₂, (ε ^ 2 / 2 * (iteratedDeriv 2 h y) ^ 2 + W_star (deriv h y)) := by rfl

/-- On `[0, lam]`, `subintervalInvEnergy` for `invDefVal hlam h` agrees with `invEnergy`. -/
theorem subintervalInvEnergy_eq_invEnergy (ε : ℝ) (W_star : ℝ → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (h : BarH2 lam) :
    subintervalInvEnergy ε W_star 0 lam (invDefVal hlam h) = invEnergy ε W_star hlam h := by
  rw [subintervalInvEnergy_def, invEnergy_def]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards
    [(ae_restrict_iff' measurableSet_Ioo).1 (invDefCurv_ae_eq_iteratedDeriv_two hlam h),
      Measure.ae_ne volume lam] with y hcy hne hyIoc
  rw [uIoc_of_le hlam.le] at hyIoc
  have hyIoo : y ∈ Ioo 0 lam := ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hne⟩
  rw [← hcy hyIoo, (hasDerivAt_invDefVal hlam h hyIoo).deriv]

/-- Pointwise time velocity `v(t, y) = ∂_t h(t, y)`. -/
def timeVelocity (h : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ := deriv (fun s ↦ h s y) t

theorem timeVelocity_def (h : ℝ → ℝ → ℝ) (t y : ℝ) :
    timeVelocity h t y = deriv (fun s ↦ h s y) t := by rfl

/-- Energy-density jump at `y_c` vanishes when `h` is `C²` around `y_c` and `W_star` is continuous:
`⟦ε^2 / 2 * (H')^2 + W*(H)⟧(y_c) = 0`. -/
theorem jumpAt_energyDensity_eq_zero (ε : ℝ) {W_star : ℝ → ℝ} (hWc : Continuous W_star)
    {h₀ : ℝ → ℝ} {y_c : ℝ} (hh : ContDiffAt ℝ 2 h₀ y_c) :
    jumpAt (fun y ↦ ε ^ 2 / 2 * (iteratedDeriv 2 h₀ y) ^ 2 + W_star (deriv h₀ y)) y_c = 0 := by
  refine jumpAt_eq_zero_of_continuousAt ?_
  have hc_d1 : ContinuousAt (deriv h₀) y_c := (hh.derivWithin (m := 1) (by norm_num)).continuousAt
  have hc_d2 : ContinuousAt (iteratedDeriv 2 h₀) y_c :=
    (contDiffAt_iteratedDeriv (k := 2) (m := 0) (by simpa using hh)).continuousAt
  exact (continuousAt_const.mul (hc_d2.pow 2)).add
    ((hWc.continuousAt (x := deriv h₀ y_c)).comp hc_d1)

/-- Material endpoint velocity relation (`\eqref{fbc}`): differentiating `h(t, Δ(t)) = x₀` at
`t₀` yields `v(t₀, Δ(t₀)) = -H(t₀, Δ(t₀)) * Δ̇(t₀)`. -/
theorem hasDerivAt_materialEndpoint {h : ℝ → ℝ → ℝ} {Δ : ℝ → ℝ} {t₀ x₀ : ℝ}
    (hh : ContDiffAt ℝ 1 (Function.uncurry h) (t₀, Δ t₀))
    (hΔ : HasDerivAt Δ (deriv Δ t₀) t₀)
    (heq : ∀ᶠ t in 𝓝 t₀, h t (Δ t) = x₀) :
    timeVelocity h t₀ (Δ t₀) = -deriv (h t₀) (Δ t₀) * deriv Δ t₀ := by
  have hd := hh.differentiableAt one_ne_zero
  have hd_comp := hd.hasFDerivAt.comp_hasDerivAt t₀ ((hasDerivAt_id t₀).prodMk hΔ)
  have hd_const := (hasDerivAt_const t₀ x₀).congr_of_eventuallyEq
    (show (fun t ↦ Function.uncurry h (id t, Δ t)) =ᶠ[𝓝 t₀] fun _ ↦ x₀ from heq)
  have heq0 := hd_comp.unique hd_const
  have hv : timeVelocity h t₀ (Δ t₀) = fderiv ℝ (Function.uncurry h) (t₀, Δ t₀) (1, 0) :=
    (hd.hasFDerivAt.comp_hasDerivAt t₀
      ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ (Δ t₀))) :).deriv
  have hH : deriv (h t₀) (Δ t₀) = fderiv ℝ (Function.uncurry h) (t₀, Δ t₀) (0, 1) :=
    (hd.hasFDerivAt.comp_hasDerivAt (Δ t₀)
      ((hasDerivAt_const (Δ t₀) t₀).prodMk (hasDerivAt_id (Δ t₀))) :).deriv
  have hvec : ((1 : ℝ), deriv Δ t₀) = ((1 : ℝ), (0 : ℝ)) + deriv Δ t₀ • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hvec, map_add, map_smul, smul_eq_mul] at heq0
  rw [hv, hH]; linarith

/-- Generalized FTC on `[a, b]` for functions differentiable on `(a, b)` with one-sided limits at
`a⁺` and `b⁻`. -/
private lemma intervalIntegral_eq_sub_of_hasDerivAt_Ioo_tendsto {a b : ℝ} (hab : a < b)
    {f f' : ℝ → ℝ} {L R : ℝ}
    (hf_d : ∀ y ∈ Ioo a b, HasDerivAt f (f' y) y)
    (hf_L : Tendsto f (𝓝[>] a) (𝓝 L)) (hf_R : Tendsto f (𝓝[<] b) (𝓝 R))
    (hf'_int : IntervalIntegrable f' volume a b) :
    ∫ y in a..b, f' y = R - L := by
  let aSeq : ℕ → ℝ := fun n ↦ a + (b - a) / ((n : ℝ) + 3)
  let bSeq : ℕ → ℝ := fun n ↦ b - (b - a) / ((n : ℝ) + 3)
  have hstep : ∀ n : ℕ, 0 < (b - a) / ((n : ℝ) + 3) := fun n ↦
    div_pos (sub_pos.2 hab) (by positivity)
  have hsub_le : ∀ n : ℕ, aSeq n ≤ bSeq n := fun n ↦ by
    have := div_le_div_of_nonneg_left (sub_nonneg.2 hab.le) (by norm_num)
      (by linarith : (3 : ℝ) ≤ n + 3)
    dsimp [aSeq, bSeq]; linarith
  have ha_mem : ∀ n : ℕ, aSeq n ∈ Ioo a b := fun n ↦
    ⟨lt_add_of_pos_right a (hstep n),
      by have := hsub_le n; dsimp [aSeq, bSeq] at this ⊢; linarith [hstep n]⟩
  have hb_mem : ∀ n : ℕ, bSeq n ∈ Ioo a b := fun n ↦
    ⟨by have := hsub_le n; dsimp [aSeq, bSeq] at this ⊢; linarith [hstep n],
      sub_lt_self b (hstep n)⟩
  have hftc_n : ∀ n : ℕ, ∫ y in aSeq n..bSeq n, f' y = f (bSeq n) - f (aSeq n) := fun n ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy ↦ hf_d y (by
        rw [uIcc_of_le (hsub_le n)] at hy
        exact ⟨(ha_mem n).1.trans_le hy.1, hy.2.trans_lt (hb_mem n).2⟩))
      (hf'_int.mono_set (uIcc_subset_uIcc (uIcc_of_le hab.le ▸ Ioo_subset_Icc_self (ha_mem n))
        (uIcc_of_le hab.le ▸ Ioo_subset_Icc_self (hb_mem n))))
  have hstep_tend : Tendsto (fun n : ℕ ↦ (b - a) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ha_tend : Tendsto aSeq atTop (𝓝[>] a) := tendsto_nhdsWithin_iff.2
    ⟨by simpa [aSeq] using tendsto_const_nhds.add hstep_tend,
      Eventually.of_forall fun n ↦ (ha_mem n).1⟩
  have hb_tend : Tendsto bSeq atTop (𝓝[<] b) := tendsto_nhdsWithin_iff.2
    ⟨by simpa [bSeq] using tendsto_const_nhds.sub hstep_tend,
      Eventually.of_forall fun n ↦ (hb_mem n).2⟩
  let P : ℝ → ℝ := fun y ↦ ∫ t in a..y, f' t
  have hP_cont : ContinuousOn P (Icc a b) := uIcc_of_le hab.le ▸
    intervalIntegral.continuousOn_primitive_interval' hf'_int (left_mem_uIcc (a := a) (b := b))
  have hLHS : Tendsto (fun n ↦ ∫ y in aSeq n..bSeq n, f' y) atTop (𝓝 (∫ y in a..b, f' y)) := by
    have hsubP := ((hP_cont b (right_mem_Icc.2 hab.le)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hb_tend.mono_right nhdsWithin_le_nhds,
        Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hb_mem n)⟩)).sub
      ((hP_cont a (left_mem_Icc.2 hab.le)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨ha_tend.mono_right nhdsWithin_le_nhds,
        Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (ha_mem n)⟩))
    have hP_sub : P b - P a = ∫ y in a..b, f' y := by simp [P]
    rw [hP_sub] at hsubP
    refine hsubP.congr fun n ↦ ?_
    dsimp [P]
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hf'_int.mono_set (uIcc_subset_uIcc left_mem_uIcc
        (uIcc_of_le hab.le ▸ Ioo_subset_Icc_self (ha_mem n))))
      (hf'_int.mono_set (uIcc_subset_uIcc (uIcc_of_le hab.le ▸ Ioo_subset_Icc_self (ha_mem n))
        (uIcc_of_le hab.le ▸ Ioo_subset_Icc_self (hb_mem n))))]
  exact tendsto_nhds_unique hLHS
    (((hf_R.comp hb_tend).sub (hf_L.comp ha_tend)).congr fun n ↦ (hftc_n n).symm)

/-- Moving-endpoint Leibniz integral rule on `(a(t), b(t))`. -/
private lemma hasDerivAt_integral_moving
    {t₀ : ℝ} {I : Set ℝ} (hI_open : IsOpen I) (ht₀ : t₀ ∈ I)
    {a b : ℝ → ℝ} (ha : ContDiffOn ℝ 1 a I) (hb : ContDiffOn ℝ 1 b I)
    (hab : ∀ t ∈ I, a t < b t)
    {g gt gy : ℝ → ℝ → ℝ}
    (hg_cont : ∀ t ∈ I, ContinuousOn (g t) (Icc (a t) (b t)))
    (hg_deriv : ∀ t ∈ I, ∀ y ∈ Ioo (a t) (b t),
      HasFDerivAt (Function.uncurry g)
        ((gt t y) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (gy t y) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, y))
    (hgt_cont_t₀ : ContinuousOn (gt t₀) (Ioo (a t₀) (b t₀)))
    (hgy_cont_t₀ : ContinuousOn (gy t₀) (Ioo (a t₀) (b t₀)))
    (hbdd : ∃ δ > 0, Icc (t₀ - δ) (t₀ + δ) ⊆ I ∧ ∃ M : ℝ,
      ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ y ∈ Ioo (a t) (b t), |gt t y| ≤ M ∧ |gy t y| ≤ M) :
    HasDerivAt (fun t ↦ ∫ y in a t..b t, g t y)
      ((∫ y in a t₀..b t₀, gt t₀ y) + g t₀ (b t₀) * deriv b t₀ - g t₀ (a t₀) * deriv a t₀) t₀ := by
  obtain ⟨δ, hδ, hδ_sub, M, hM⟩ := hbdd
  have ha_d : ∀ t ∈ I, HasDerivAt a (deriv a t) t := fun t ht ↦
    ((ha t ht).contDiffAt (hI_open.mem_nhds ht)).differentiableAt one_ne_zero |>.hasDerivAt
  have hb_d : ∀ t ∈ I, HasDerivAt b (deriv b t) t := fun t ht ↦
    ((hb t ht).contDiffAt (hI_open.mem_nhds ht)).differentiableAt one_ne_zero |>.hasDerivAt
  obtain ⟨Ma, hMa⟩ := (isCompact_Icc (a := t₀ - δ) (b := t₀ + δ)).exists_bound_of_continuousOn
    (((ha.continuousOn_derivWithin hI_open.uniqueDiffOn le_rfl).congr fun t ht ↦
      (derivWithin_of_isOpen hI_open ht).symm).mono hδ_sub)
  obtain ⟨Mb, hMb⟩ := (isCompact_Icc (a := t₀ - δ) (b := t₀ + δ)).exists_bound_of_continuousOn
    (((hb.continuousOn_derivWithin hI_open.uniqueDiffOn le_rfl).congr fun t ht ↦
      (derivWithin_of_isOpen hI_open ht).symm).mono hδ_sub)
  let γ : ℝ → ℝ → ℝ := fun t s ↦ a t + (b t - a t) * s
  let G : ℝ → ℝ → ℝ := fun t s ↦ g t (γ t s)
  let G' : ℝ → ℝ → ℝ := fun t s ↦
    gt t (γ t s) + gy t (γ t s) * ((1 - s) * deriv a t + s * deriv b t)
  have hγ_Icc : ∀ t s, s ∈ Icc (0 : ℝ) 1 → a t ≤ b t → γ t s ∈ Icc (a t) (b t) :=
    fun t s hs hle ↦ ⟨by dsimp [γ]; nlinarith [hs.1, hle], by dsimp [γ]; nlinarith [hs.2, hle]⟩
  have hγ_Ioo : ∀ t s, s ∈ Ioo (0 : ℝ) 1 → a t < b t → γ t s ∈ Ioo (a t) (b t) :=
    fun t s hs hlt ↦ ⟨by dsimp [γ]; nlinarith [hs.1, hlt], by dsimp [γ]; nlinarith [hs.2, hlt]⟩
  have hball_sub : ∀ t ∈ Metric.ball t₀ δ, t ∈ Icc (t₀ - δ) (t₀ + δ) := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht; exact ⟨by linarith, by linarith⟩
  have hγ_cont : ∀ t, Continuous (γ t) := fun t ↦
    continuous_const.add (continuous_const.mul continuous_id)
  have hlin_cont : ∀ t, Continuous fun s : ℝ ↦ (1 - s) * deriv a t + s * deriv b t := fun t ↦
    ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hG_cont : ∀ t ∈ Metric.ball t₀ δ, ContinuousOn (G t) (Icc 0 1) := fun t ht ↦
    (hg_cont t (hδ_sub (hball_sub t ht))).comp (hγ_cont t).continuousOn fun s hs ↦
      hγ_Icc t s hs (hab t (hδ_sub (hball_sub t ht))).le
  have hG'_cont : ContinuousOn (G' t₀) (Ioo 0 1) :=
    (hgt_cont_t₀.comp (hγ_cont t₀).continuousOn fun s hs ↦ hγ_Ioo t₀ s hs (hab t₀ ht₀)).add
      ((hgy_cont_t₀.comp (hγ_cont t₀).continuousOn fun s hs ↦ hγ_Ioo t₀ s hs (hab t₀ ht₀)).mul
        (hlin_cont t₀).continuousOn)
  have hIoo_ae_Ioc : (volume.restrict (Ioc (0 : ℝ) 1)) = volume.restrict (Ioo (0 : ℝ) 1) :=
    Measure.restrict_congr_set (ae_eq_set.2 ⟨measure_mono_null (fun x ⟨hx1, hx2⟩ ↦
      mem_singleton_iff.2 (le_antisymm hx1.2 (not_lt.1 fun hlt ↦ hx2 ⟨hx1.1, hlt⟩))) (by simp),
      by rw [Set.sdiff_eq_empty.2 Ioo_subset_Ioc_self, measure_empty]⟩)
  have hlin_bd : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ s ∈ Ioo (0 : ℝ) 1,
      |(1 - s) * deriv a t + s * deriv b t| ≤ |Ma| + |Mb| := fun t ht s hs ↦ by
    have h1a : |deriv a t| ≤ |Ma| := (Real.norm_eq_abs _ ▸ hMa t ht).trans (le_abs_self Ma)
    have h1b : |deriv b t| ≤ |Mb| := (Real.norm_eq_abs _ ▸ hMb t ht).trans (le_abs_self Mb)
    calc |(1 - s) * deriv a t + s * deriv b t|
        ≤ |(1 - s) * deriv a t| + |s * deriv b t| := abs_add_le _ _
      _ = (1 - s) * |deriv a t| + s * |deriv b t| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1.le]
      _ ≤ 1 * |Ma| + 1 * |Mb| := by
          nlinarith [hs.1, hs.2, abs_nonneg (deriv a t), abs_nonneg (deriv b t)]
      _ = |Ma| + |Mb| := by ring
  let B : ℝ := |M| + |M| * (|Ma| + |Mb|)
  have hdom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := (0 : ℝ)) (b := 1) (F := G) (F' := G') (bound := fun _ ↦ B)
    (s := Metric.ball t₀ δ) (Metric.ball_mem_nhds t₀ hδ)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ hδ) fun t ht ↦
      ((hG_cont t ht).mono
        (uIoc_subset_uIcc.trans (uIcc_of_le zero_le_one).subset)).aestronglyMeasurable
        measurableSet_uIoc)
    (((hG_cont t₀ (Metric.mem_ball_self hδ)).mono
      (uIcc_of_le zero_le_one).subset).intervalIntegrable)
    (by
      rw [uIoc_of_le zero_le_one, hIoo_ae_Ioc]
      exact hG'_cont.aestronglyMeasurable measurableSet_Ioo)
    ?_ intervalIntegrable_const ?_
  · have h_eq_fn : (fun t ↦ ∫ y in a t..b t, g t y) =
        fun t ↦ (b t - a t) * ∫ s in (0 : ℝ)..1, G t s := by
      ext t
      have hs := intervalIntegral.smul_integral_comp_add_mul (g t) (b t - a t) (a t)
        (a := 0) (b := 1)
      simp only [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel] at hs; exact hs.symm
    rw [h_eq_fn]; refine (((hb_d t₀ ht₀).sub (ha_d t₀ ht₀)).mul hdom.2).congr_deriv ?_
    have hgt_int0 : IntervalIntegrable (fun s ↦ gt t₀ (γ t₀ s)) volume 0 1 := by
      refine (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
        ((integrableOn_const (C := |M|) (by simp)).mono'
          ((hgt_cont_t₀.comp (hγ_cont t₀).continuousOn fun s hs ↦
            hγ_Ioo t₀ s hs (hab t₀ ht₀)).aestronglyMeasurable measurableSet_Ioo) ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs]
      exact (hM t₀ (hball_sub t₀ (Metric.mem_ball_self hδ)) (γ t₀ s)
        (hγ_Ioo t₀ s hs (hab t₀ ht₀))).1.trans (le_abs_self M)
    have hgy_int0 : IntervalIntegrable
        (fun s ↦ gy t₀ (γ t₀ s) * ((1 - s) * deriv a t₀ + s * deriv b t₀)) volume 0 1 := by
      refine (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
        ((integrableOn_const (C := |M| * (|Ma| + |Mb|)) (by simp)).mono'
          (((hgy_cont_t₀.comp (hγ_cont t₀).continuousOn fun s hs ↦
            hγ_Ioo t₀ s hs (hab t₀ ht₀)).mul (hlin_cont t₀).continuousOn).aestronglyMeasurable
            measurableSet_Ioo) ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((hM t₀ (hball_sub t₀ (Metric.mem_ball_self hδ)) (γ t₀ s)
          (hγ_Ioo t₀ s hs (hab t₀ ht₀))).2.trans (le_abs_self M))
        (hlin_bd t₀ (hball_sub t₀ (Metric.mem_ball_self hδ)) s hs) (abs_nonneg _) (abs_nonneg M)
    let Φ : ℝ → ℝ := fun s ↦ G t₀ s * ((1 - s) * deriv a t₀ + s * deriv b t₀)
    have hΦ_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt Φ
        ((b t₀ - a t₀) * gy t₀ (γ t₀ s) * ((1 - s) * deriv a t₀ + s * deriv b t₀) +
          G t₀ s * (deriv b t₀ - deriv a t₀)) (Ioi s) s := fun s hs ↦ by
      have hγ_d : HasDerivAt (fun x ↦ (t₀, γ t₀ x)) (0, b t₀ - a t₀) s :=
        (hasDerivAt_const s t₀).prodMk
          (((hasDerivAt_const s (a t₀)).add ((hasDerivAt_id s).const_mul (b t₀ - a t₀))).congr_deriv
            (by ring))
      have hG_d : HasDerivAt (G t₀) ((b t₀ - a t₀) * gy t₀ (γ t₀ s)) s := by
        refine ((hg_deriv t₀ ht₀ (γ t₀ s) (hγ_Ioo t₀ s hs (hab t₀ ht₀))).comp_hasDerivAt s
          hγ_d).congr_deriv ?_
        simp [smul_eq_mul]; ring
      have hlin_d : HasDerivAt (fun x : ℝ ↦ (1 - x) * deriv a t₀ + x * deriv b t₀)
          (deriv b t₀ - deriv a t₀) s :=
        ((((hasDerivAt_id s).const_sub 1).mul_const (deriv a t₀)).add
          ((hasDerivAt_id s).mul_const (deriv b t₀))).congr_deriv (by ring)
      exact (hG_d.mul hlin_d).hasDerivWithinAt
    have hi1 : IntervalIntegrable
        (fun s ↦ (b t₀ - a t₀) * gy t₀ (γ t₀ s) * ((1 - s) * deriv a t₀ + s * deriv b t₀))
        volume 0 1 := by simpa only [mul_assoc] using hgy_int0.const_mul (b t₀ - a t₀)
    have hi2 : IntervalIntegrable (fun s ↦ G t₀ s * (deriv b t₀ - deriv a t₀)) volume 0 1 :=
      (((hG_cont t₀ (Metric.mem_ball_self hδ)).mul continuousOn_const).mono
        (uIcc_of_le zero_le_one).subset).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right (f := Φ)
      (a := (0 : ℝ)) (b := (1 : ℝ))
      (by rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; exact
        (hG_cont t₀ (Metric.mem_ball_self hδ)).mul (hlin_cont t₀).continuousOn)
      (by simpa only [min_eq_left (zero_le_one : (0 : ℝ) ≤ 1),
        max_eq_right (zero_le_one : (0 : ℝ) ≤ 1)] using hΦ_deriv)
      (hi1.add hi2)
    rw [intervalIntegral.integral_add hi1 hi2,
      show Φ 1 = g t₀ (b t₀) * deriv b t₀ by simp [Φ, G, γ],
      show Φ 0 = g t₀ (a t₀) * deriv a t₀ by simp [Φ, G, γ], intervalIntegral.integral_mul_const,
      show (fun s ↦ (b t₀ - a t₀) * gy t₀ (γ t₀ s) * ((1 - s) * deriv a t₀ + s * deriv b t₀)) =
        fun s ↦ (b t₀ - a t₀) * (gy t₀ (γ t₀ s) * ((1 - s) * deriv a t₀ + s * deriv b t₀))
        from funext fun _ ↦ by ring,
      intervalIntegral.integral_const_mul] at hftc
    have hgt_back := intervalIntegral.smul_integral_comp_add_mul (gt t₀) (b t₀ - a t₀) (a t₀)
      (a := 0) (b := 1)
    simp only [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel] at hgt_back
    change (b t₀ - a t₀) * (∫ x in (0 : ℝ)..1, gt t₀ (γ t₀ x)) = ∫ y in a t₀..b t₀, gt t₀ y
      at hgt_back
    rw [intervalIntegral.integral_add hgt_int0 hgy_int0, mul_add, Pi.sub_apply, hgt_back]; linarith
  · filter_upwards [Measure.ae_ne volume (1 : ℝ)] with s hs1 hsIoc t ht
    rw [uIoc_of_le zero_le_one] at hsIoc
    have hsIoo : s ∈ Ioo (0 : ℝ) 1 := ⟨hsIoc.1, lt_of_le_of_ne hsIoc.2 hs1⟩
    have hbd := hM t (hball_sub t ht) (γ t s) (hγ_Ioo t s hsIoo (hab t (hδ_sub (hball_sub t ht))))
    rw [Real.norm_eq_abs]; dsimp only [G']
    exact (abs_add_le _ _).trans (add_le_add (hbd.1.trans (le_abs_self M))
      ((abs_mul _ _).le.trans (mul_le_mul (hbd.2.trans (le_abs_self M))
        (hlin_bd t (hball_sub t ht) s hsIoo) (abs_nonneg _) (abs_nonneg M))))
  · filter_upwards [Measure.ae_ne volume (1 : ℝ)] with s hs1 hsIoc t ht
    rw [uIoc_of_le zero_le_one] at hsIoc
    have hsIoo : s ∈ Ioo (0 : ℝ) 1 := ⟨hsIoc.1, lt_of_le_of_ne hsIoc.2 hs1⟩
    have htI := hδ_sub (hball_sub t ht)
    have hγ_d : HasDerivAt (fun x ↦ (x, γ x s)) (1, (1 - s) * deriv a t + s * deriv b t) t :=
      HasDerivAt.prodMk (hasDerivAt_id t)
        (((ha_d t htI).add (((hb_d t htI).sub (ha_d t htI)).mul_const s)).congr_deriv (by ring))
    refine ((hg_deriv t htI (γ t s) (hγ_Ioo t s hsIoo (hab t htI))).comp_hasDerivAt t
      hγ_d).congr_deriv ?_
    simp [G', smul_eq_mul]

private lemma deriv_snd_of_differentiableAt {G : ℝ × ℝ → ℝ} {a b : ℝ}
    (hG : DifferentiableAt ℝ G (a, b)) :
    deriv (fun z ↦ G (a, z)) b = fderiv ℝ G (a, b) (0, 1) :=
  (hG.hasFDerivAt.comp_hasDerivAt b ((hasDerivAt_const b a).prodMk (hasDerivAt_id b))).deriv

private lemma deriv_fst_of_differentiableAt {G : ℝ × ℝ → ℝ} {a b : ℝ}
    (hG : DifferentiableAt ℝ G (a, b)) :
    deriv (fun s ↦ G (s, b)) a = fderiv ℝ G (a, b) (1, 0) :=
  (hG.hasFDerivAt.comp_hasDerivAt a ((hasDerivAt_id a).prodMk (hasDerivAt_const a b))).deriv

private lemma fderiv_clm_apply_const {G : ℝ × ℝ → ℝ} {p u w : ℝ × ℝ}
    (hdf : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) p) p) :
    fderiv ℝ (fun q ↦ fderiv ℝ G q u) p w = fderiv ℝ (fderiv ℝ G) p w u :=
  DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt).comp p hdf).fderiv w

private lemma hasFDerivAt_of_partials {G : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {gx gy : ℝ}
    (hG : DifferentiableAt ℝ G p) (hpx : fderiv ℝ G p (1, 0) = gx)
    (hpy : fderiv ℝ G p (0, 1) = gy) :
    HasFDerivAt G (gx • ContinuousLinearMap.fst ℝ ℝ ℝ + gy • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  refine hG.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun ⟨dt, dy⟩ ↦ ?_)
  have hvec : (dt, dy) = dt • ((1 : ℝ), (0 : ℝ)) + dy • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hpx, hpy]; simp [smul_eq_mul]; ring

private lemma hasFDerivAt_partial_snd {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 F p) :
    HasFDerivAt (fun q ↦ fderiv ℝ F q (0, 1))
      (fderiv ℝ (fun q ↦ fderiv ℝ F q (1, 0)) p (0, 1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        fderiv ℝ (fun q ↦ fderiv ℝ F q (0, 1)) p (0, 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hdf :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  refine hasFDerivAt_of_partials
    (((hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero) ?_ rfl
  rw [fderiv_clm_apply_const hdf, fderiv_clm_apply_const hdf]
  exact (hF.isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, 1)

/-- Extract partial derivatives of `H(t, y) = ∂_y h(t, y)` at any `C^2` space-time point `(t, y)`
via Schwarz symmetry. -/
private lemma hasFDerivAt_strain_of_contDiffAt_two {h : ℝ → ℝ → ℝ} {t y : ℝ}
    (hh : ContDiffAt ℝ 2 (Function.uncurry h) (t, y)) :
    HasFDerivAt (Function.uncurry fun s z ↦ deriv (h s) z)
      (deriv (timeVelocity h t) y • ContinuousLinearMap.fst ℝ ℝ ℝ +
        iteratedDeriv 2 (h t) y • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, y) := by
  let F := Function.uncurry h
  obtain ⟨U, hU_mem, hU_cd⟩ := hh.contDiffOn (m := 2) le_rfl (by simp)
  rcases mem_nhds_iff.1 hU_mem with ⟨V, hVU, hV_open, hpV⟩
  have hF_at : ∀ p ∈ V, ContDiffAt ℝ 2 F p := fun p hp ↦
    ((hU_cd.mono hVU) p hp).contDiffAt (hV_open.mem_nhds hp)
  have hnhds_y : ∀ᶠ z in 𝓝 y, (t, z) ∈ V :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hV_open.mem_nhds hpV)
  have hG1_cd : ContDiffAt ℝ 1 (fun q ↦ fderiv ℝ F q (0, 1)) (t, y) :=
    (hh.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hG2_cd : ContDiffAt ℝ 1 (fun q ↦ fderiv ℝ F q (1, 0)) (t, y) :=
    (hh.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have heq1 : deriv (h t) =ᶠ[𝓝 y] fun z ↦ fderiv ℝ F (t, z) (0, 1) :=
    Filter.eventuallyEq_of_mem hnhds_y fun z hz ↦
      deriv_snd_of_differentiableAt ((hF_at (t, z) hz).differentiableAt (by norm_num))
  have hH' : iteratedDeriv 2 (h t) y = fderiv ℝ (fun q ↦ fderiv ℝ F q (0, 1)) (t, y) (0, 1) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, heq1.deriv_eq]
    exact deriv_snd_of_differentiableAt (hG1_cd.differentiableAt one_ne_zero)
  have heq2 : timeVelocity h t =ᶠ[𝓝 y] fun z ↦ fderiv ℝ F (t, z) (1, 0) :=
    Filter.eventuallyEq_of_mem hnhds_y fun z hz ↦
      deriv_fst_of_differentiableAt ((hF_at (t, z) hz).differentiableAt (by norm_num))
  have hv' : deriv (timeVelocity h t) y = fderiv ℝ (fun q ↦ fderiv ℝ F q (1, 0)) (t, y) (0, 1) := by
    rw [heq2.deriv_eq]
    exact deriv_snd_of_differentiableAt (hG2_cd.differentiableAt one_ne_zero)
  rw [hv', hH']
  exact (hasFDerivAt_partial_snd hh).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (hV_open.mem_nhds hpV) fun p hp ↦
      deriv_snd_of_differentiableAt ((hF_at p hp).differentiableAt (by norm_num)))

/-- Extract partial derivatives of `H(t, y) = ∂_y h(t, y)` and `H'(t, y) = ∂_y^2 h(t, y)` at any
`C^3` space-time point `(t, y)` via Schwarz symmetry. -/
private lemma hasFDerivAt_strain_and_curv_of_contDiffAt_three {h : ℝ → ℝ → ℝ} {t y : ℝ}
    (hh : ContDiffAt ℝ 3 (Function.uncurry h) (t, y)) :
    HasFDerivAt (Function.uncurry fun s z ↦ deriv (h s) z)
        (deriv (timeVelocity h t) y • ContinuousLinearMap.fst ℝ ℝ ℝ +
          iteratedDeriv 2 (h t) y • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, y) ∧
      HasFDerivAt (Function.uncurry fun s z ↦ iteratedDeriv 2 (h s) z)
        (iteratedDeriv 2 (timeVelocity h t) y • ContinuousLinearMap.fst ℝ ℝ ℝ +
          iteratedDeriv 3 (h t) y • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, y) := by
  let H : ℝ → ℝ → ℝ := fun s z ↦ deriv (h s) z
  obtain ⟨U, hU_mem, hU_cd⟩ := hh.contDiffOn (m := 3) le_rfl (by simp)
  rcases mem_nhds_iff.1 hU_mem with ⟨V, hVU, hV_open, hpV⟩
  have hF_at : ∀ p ∈ V, ContDiffAt ℝ 3 (Function.uncurry h) p := fun p hp ↦
    ((hU_cd.mono hVU) p hp).contDiffAt (hV_open.mem_nhds hp)
  have hH_eq : ∀ p ∈ V, Function.uncurry H p = fderiv ℝ (Function.uncurry h) p (0, 1) :=
    fun p hp ↦ deriv_snd_of_differentiableAt ((hF_at p hp).differentiableAt (by norm_num))
  have hH_cd : ContDiffAt ℝ 2 (Function.uncurry H) (t, y) :=
    (((hh.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hV_open.mem_nhds hpV) hH_eq))
  have hnhds_y : ∀ᶠ z in 𝓝 y, (t, z) ∈ V :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hV_open.mem_nhds hpV)
  have hd2_eq : Function.uncurry (fun s z ↦ iteratedDeriv 2 (h s) z) =ᶠ[𝓝 (t, y)]
      Function.uncurry fun s z ↦ deriv (H s) z :=
    Filter.eventuallyEq_of_mem (hV_open.mem_nhds hpV) fun p _ ↦ by
      simp [H, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ]
  have hvH_eq : timeVelocity H t =ᶠ[𝓝 y] deriv (timeVelocity h t) :=
    Filter.eventuallyEq_of_mem hnhds_y fun z hz ↦ by
      have hH_z := hasFDerivAt_strain_of_contDiffAt_two ((hF_at (t, z) hz).of_le (by norm_num))
      have hvH : timeVelocity H t z = fderiv ℝ (Function.uncurry H) (t, z) (1, 0) :=
        (hH_z.differentiableAt.hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t z)) :).deriv
      rw [hvH, hH_z.fderiv]; simp [smul_eq_mul]
  refine ⟨hasFDerivAt_strain_of_contDiffAt_two (hh.of_le (by norm_num)), ?_⟩
  have hstep := (hasFDerivAt_strain_of_contDiffAt_two hH_cd).congr_of_eventuallyEq hd2_eq
  have hd2_y : iteratedDeriv 2 (timeVelocity h t) y = deriv (timeVelocity H t) y := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hvH_eq.deriv_eq]
  have hd3_y : iteratedDeriv 3 (h t) y = iteratedDeriv 2 (H t) y := by rw [iteratedDeriv_succ']
  rw [hd2_y, hd3_y]
  exact hstep

/-- Continuity of `timeVelocity h t₀`, its first two `y`-derivatives, and `iteratedDeriv 3 (h t₀)`
at any point where `Function.uncurry h` is `C^3`. -/
private lemma continuousAt_timeVelocity_derivs {h : ℝ → ℝ → ℝ} {t₀ y : ℝ}
    (hh : ContDiffAt ℝ 3 (Function.uncurry h) (t₀, y)) :
    ContinuousAt (deriv (timeVelocity h t₀)) y ∧
      ContinuousAt (iteratedDeriv 2 (timeVelocity h t₀)) y ∧
      ContinuousAt (iteratedDeriv 3 (h t₀)) y := by
  obtain ⟨U, hUm, hUc⟩ := hh.contDiffOn (m := 3) le_rfl (by simp)
  rcases mem_nhds_iff.1 hUm with ⟨V, hVU, hVo, hpV⟩
  have hev : timeVelocity h t₀ =ᶠ[𝓝 y] fun z ↦ fderiv ℝ (Function.uncurry h) (t₀, z) (1, 0) :=
    Filter.eventuallyEq_of_mem
      ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hVo.mem_nhds hpV))
      fun z hz ↦ deriv_fst_of_differentiableAt
        ((((hUc.mono hVU) (t₀, z) hz).contDiffAt (hVo.mem_nhds hz)).differentiableAt (by norm_num))
  have hv_cd : ContDiffAt ℝ 2 (timeVelocity h t₀) y :=
    (((hh.fderiv_right (by norm_num)).clm_apply contDiffAt_const).comp y
      (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq hev
  have h3_cd : ContDiffAt ℝ 3 (h t₀) y :=
    hh.comp y (contDiffAt_const.prodMk contDiffAt_id)
  exact ⟨(hv_cd.derivWithin (m := 1) (by norm_num)).continuousAt,
    (contDiffAt_iteratedDeriv (k := 2) (m := 0) (by simpa using hv_cd)).continuousAt,
    (contDiffAt_iteratedDeriv (k := 3) (m := 0) (by simpa using h3_cd)).continuousAt⟩

private lemma contDiffAt_timeVelocity_two {h : ℝ → ℝ → ℝ} {t₀ y : ℝ}
    (hh : ContDiffAt ℝ 3 (Function.uncurry h) (t₀, y)) :
    ContDiffAt ℝ 2 (timeVelocity h t₀) y := by
  obtain ⟨U, hUm, hUc⟩ := hh.contDiffOn (m := 3) le_rfl (by simp)
  rcases mem_nhds_iff.1 hUm with ⟨V, hVU, hVo, hpV⟩
  exact (((hh.fderiv_right (by norm_num)).clm_apply contDiffAt_const).comp y
    (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem
      ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hVo.mem_nhds hpV))
      fun z hz ↦ deriv_fst_of_differentiableAt
        ((((hUc.mono hVU) (t₀, z) hz).contDiffAt (hVo.mem_nhds hz)).differentiableAt (by norm_num)))

/-- **Leibniz + two-step integration-by-parts energy rate identity (`\eqref{ud}`)**:
splitting `[Δ₁(t), Δ₂(t)]` at a crack face `y_c(t)` and integrating by parts twice cancels the
energy-density jump at `y_c(t)` and yields the third-derivative jump, bulk, and boundary terms. -/
theorem hasDerivAt_subintervalInvEnergy_ibp {ε : ℝ} {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star)
    {t₀ : ℝ} {I : Set ℝ} (hI_open : IsOpen I) (ht₀ : t₀ ∈ I)
    {Δ₁ y_c Δ₂ : ℝ → ℝ}
    (hΔ₁ : ContDiffOn ℝ 1 Δ₁ I) (hyc : ContDiffOn ℝ 1 y_c I) (hΔ₂ : ContDiffOn ℝ 1 Δ₂ I)
    (hord : ∀ t ∈ I, Δ₁ t < y_c t ∧ y_c t < Δ₂ t)
    {h : ℝ → ℝ → ℝ}
    (hh_c2 : ∀ t ∈ I, ∀ y ∈ Icc (Δ₁ t) (Δ₂ t), ContDiffAt ℝ 2 (h t) y)
    (hL_c3 : ∀ t ∈ I, ∀ y ∈ Ico (Δ₁ t) (y_c t), ContDiffAt ℝ 3 (Function.uncurry h) (t, y))
    (hR_c3 : ∀ t ∈ I, ∀ y ∈ Ioc (y_c t) (Δ₂ t), ContDiffAt ℝ 3 (Function.uncurry h) (t, y))
    (hL_c4 : ∀ y ∈ Ioo (Δ₁ t₀) (y_c t₀), ContDiffAt ℝ 4 (h t₀) y)
    (hR_c4 : ∀ y ∈ Ioo (y_c t₀) (Δ₂ t₀), ContDiffAt ℝ 4 (h t₀) y)
    (hyc_curv : iteratedDeriv 2 (h t₀) (y_c t₀) = 0)
    (hv_cont : ContinuousOn (timeVelocity h t₀) (Icc (Δ₁ t₀) (Δ₂ t₀)))
    (hv'_lim : ∃ v'L v'R,
      Tendsto (deriv (timeVelocity h t₀)) (𝓝[<] (y_c t₀)) (𝓝 v'L) ∧
      Tendsto (deriv (timeVelocity h t₀)) (𝓝[>] (y_c t₀)) (𝓝 v'R))
    (hH''_lim : ∃ H''L H''R,
      Tendsto (iteratedDeriv 3 (h t₀)) (𝓝[<] (y_c t₀)) (𝓝 H''L) ∧
      Tendsto (iteratedDeriv 3 (h t₀)) (𝓝[>] (y_c t₀)) (𝓝 H''R))
    (hres_intL : IntervalIntegrable
      (fun y ↦ deriv (fun z ↦ ε ^ 2 * iteratedDeriv 3 (h t₀) z -
        invStress W_star (deriv (h t₀) z)) y * timeVelocity h t₀ y) volume (Δ₁ t₀) (y_c t₀))
    (hres_intR : IntervalIntegrable
      (fun y ↦ deriv (fun z ↦ ε ^ 2 * iteratedDeriv 3 (h t₀) z -
        invStress W_star (deriv (h t₀) z)) y * timeVelocity h t₀ y) volume (y_c t₀) (Δ₂ t₀))
    (hbdd : ∃ δ > 0, Icc (t₀ - δ) (t₀ + δ) ⊆ I ∧ ∃ M : ℝ,
      ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ y ∈ Icc (Δ₁ t) (Δ₂ t), y ≠ y_c t →
        |deriv (h t) y| ≤ M ∧ |iteratedDeriv 2 (h t) y| ≤ M ∧
        |iteratedDeriv 3 (h t) y| ≤ M ∧ |deriv (timeVelocity h t) y| ≤ M ∧
        |iteratedDeriv 2 (timeVelocity h t) y| ≤ M) :
    let H := deriv (h t₀)
    let H' := iteratedDeriv 2 (h t₀)
    let H'' := iteratedDeriv 3 (h t₀)
    let v := timeVelocity h t₀
    let v' := deriv v
    let g := fun y ↦ ε ^ 2 / 2 * (H' y) ^ 2 + W_star (H y)
    HasDerivAt (fun t ↦ subintervalInvEnergy ε W_star (Δ₁ t) (Δ₂ t) (h t))
      (ε ^ 2 * jumpAt H'' (y_c t₀) * v (y_c t₀) +
        (∫ y in Δ₁ t₀..y_c t₀,
          deriv (fun z ↦ ε ^ 2 * H'' z - invStress W_star (H z)) y * v y) +
        (∫ y in y_c t₀..Δ₂ t₀,
          deriv (fun z ↦ ε ^ 2 * H'' z - invStress W_star (H z)) y * v y) +
        (ε ^ 2 * H' (Δ₂ t₀) * v' (Δ₂ t₀) + invStress W_star (H (Δ₂ t₀)) * v (Δ₂ t₀) -
          ε ^ 2 * H'' (Δ₂ t₀) * v (Δ₂ t₀) + g (Δ₂ t₀) * deriv Δ₂ t₀) -
        (ε ^ 2 * H' (Δ₁ t₀) * v' (Δ₁ t₀) + invStress W_star (H (Δ₁ t₀)) * v (Δ₁ t₀) -
          ε ^ 2 * H'' (Δ₁ t₀) * v (Δ₁ t₀) + g (Δ₁ t₀) * deriv Δ₁ t₀)) t₀ := by
  dsimp only
  let g : ℝ → ℝ → ℝ := fun t y ↦ ε ^ 2 / 2 * (iteratedDeriv 2 (h t) y) ^ 2 + W_star (deriv (h t) y)
  let gt : ℝ → ℝ → ℝ := fun t y ↦
    ε ^ 2 * iteratedDeriv 2 (h t) y * iteratedDeriv 2 (timeVelocity h t) y +
      invStress W_star (deriv (h t) y) * deriv (timeVelocity h t) y
  let gy : ℝ → ℝ → ℝ := fun t y ↦
    ε ^ 2 * iteratedDeriv 2 (h t) y * iteratedDeriv 3 (h t) y +
      invStress W_star (deriv (h t) y) * iteratedDeriv 2 (h t) y
  have hg_cont : ∀ t ∈ I, ContinuousOn (g t) (Icc (Δ₁ t) (Δ₂ t)) := fun t ht y hy ↦
    (continuousAt_const.mul
      ((contDiffAt_iteratedDeriv (k := 2) (m := 0)
        (by simpa using hh_c2 t ht y hy)).continuousAt.pow
        2) |>.add ((hWs.continuous.continuousAt (x := deriv (h t) y)).comp
      ((hh_c2 t ht y hy).derivWithin (m := 1) (by norm_num)).continuousAt)).continuousWithinAt
  have hsplit : (fun t ↦ subintervalInvEnergy ε W_star (Δ₁ t) (Δ₂ t) (h t)) =ᶠ[𝓝 t₀]
      fun t ↦ (∫ y in Δ₁ t..y_c t, g t y) + ∫ y in y_c t..Δ₂ t, g t y := by
    filter_upwards [hI_open.mem_nhds ht₀] with t ht
    rw [subintervalInvEnergy_def]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (((hg_cont t ht).mono (Icc_subset_Icc_right (hord t ht).2.le)).mono
        (uIcc_of_le (hord t ht).1.le).subset).intervalIntegrable
      (((hg_cont t ht).mono (Icc_subset_Icc_left (hord t ht).1.le)).mono
        (uIcc_of_le (hord t ht).2.le).subset).intervalIntegrable).symm
  have hg_fderiv : ∀ t ∈ I, ∀ y ∈ Icc (Δ₁ t) (Δ₂ t), y ≠ y_c t →
      HasFDerivAt (Function.uncurry g)
        (gt t y • ContinuousLinearMap.fst ℝ ℝ ℝ + gy t y • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (t, y) := fun t ht y hy hne ↦ by
    obtain ⟨hfH, hfH'⟩ := hasFDerivAt_strain_and_curv_of_contDiffAt_three
      (hne.lt_or_gt.elim (fun hlt ↦ hL_c3 t ht y ⟨hy.1, hlt⟩) (fun hgt ↦ hR_c3 t ht y ⟨hgt, hy.2⟩))
    refine (((hfH'.pow 2).const_mul (ε ^ 2 / 2)).add
      ((hasDerivAt_W_star_invStress hWs (deriv (h t) y)).hasFDerivAt.comp (t, y) hfH)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dt, dy⟩ ↦ by simp [gt, gy, smul_eq_mul]; ring)
  have hgt_gy_cont : ∀ {U : Set ℝ},
      (∀ y ∈ U, ContDiffAt ℝ 3 (Function.uncurry h) (t₀, y)) →
      ContinuousOn (gt t₀) U ∧ ContinuousOn (gy t₀) U := fun hU ↦ by
    refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨hfH, hfH'⟩ := hasFDerivAt_strain_and_curv_of_contDiffAt_three (hU y hy)
      obtain ⟨hv'_c, hv''_c, _⟩ := continuousAt_timeVelocity_derivs (hU y hy)
      have hpt : ContinuousAt (fun z : ℝ ↦ (t₀, z)) y :=
        ((continuous_const : Continuous fun _ : ℝ ↦ t₀).prodMk continuous_id).continuousAt
      exact (((continuousAt_const.mul (hfH'.continuousAt.comp hpt)).mul hv''_c).add
        (((continuous_invStress hWs).continuousAt.comp (hfH.continuousAt.comp hpt)).mul
          hv'_c)).continuousWithinAt
    · obtain ⟨hfH, hfH'⟩ := hasFDerivAt_strain_and_curv_of_contDiffAt_three (hU y hy)
      obtain ⟨_, _, hH''_c⟩ := continuousAt_timeVelocity_derivs (hU y hy)
      have hpt : ContinuousAt (fun z : ℝ ↦ (t₀, z)) y :=
        ((continuous_const : Continuous fun _ : ℝ ↦ t₀).prodMk continuous_id).continuousAt
      exact (((continuousAt_const.mul (hfH'.continuousAt.comp hpt)).mul hH''_c).add
        (((continuous_invStress hWs).continuousAt.comp (hfH.continuousAt.comp hpt)).mul
          (hfH'.continuousAt.comp hpt))).continuousWithinAt
  obtain ⟨δ, hδ, hδ_sub, M, hM⟩ := hbdd
  obtain ⟨KS, hKS⟩ := (isCompact_Icc (a := -|M|) (b := |M|)).exists_bound_of_continuousOn
    (continuous_invStress hWs).continuousOn
  let M_g := ε ^ 2 * |M| * |M| + |KS| * |M|
  have hM_g : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ y ∈ Icc (Δ₁ t) (Δ₂ t), y ≠ y_c t →
      |gt t y| ≤ M_g ∧ |gy t y| ≤ M_g := fun t ht y hy hne ↦ by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hM t ht y hy hne
    have hS : |invStress W_star (deriv (h t) y)| ≤ |KS| :=
      (Real.norm_eq_abs _ ▸ hKS _ (abs_le.1 (h1.trans (le_abs_self M)))).trans (le_abs_self KS)
    have hbd : ∀ {a b c d : ℝ}, |a| ≤ |M| → |b| ≤ |M| → |c| ≤ |KS| → |d| ≤ |M| →
        |ε ^ 2 * a * b + c * d| ≤ M_g := fun {a b c d} ha hb hc hd ↦ by
      have hterm1 : |ε ^ 2 * a * b| ≤ ε ^ 2 * |M| * |M| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left ha (sq_nonneg ε)) hb (abs_nonneg _)
          (by positivity)
      have hterm2 : |c * d| ≤ |KS| * |M| := by
        rw [abs_mul]; exact mul_le_mul hc hd (abs_nonneg _) (abs_nonneg KS)
      exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
    exact ⟨hbd (h2.trans (le_abs_self M)) (h5.trans (le_abs_self M)) hS (h4.trans (le_abs_self M)),
      hbd (h2.trans (le_abs_self M)) (h3.trans (le_abs_self M)) hS (h2.trans (le_abs_self M))⟩
  have hL_c3_0 := hgt_gy_cont (U := Ioo (Δ₁ t₀) (y_c t₀)) fun y hy ↦
    hL_c3 t₀ ht₀ y ⟨hy.1.le, hy.2⟩
  have hR_c3_0 := hgt_gy_cont (U := Ioo (y_c t₀) (Δ₂ t₀)) fun y hy ↦
    hR_c3 t₀ ht₀ y ⟨hy.1, hy.2.le⟩
  have hd_L := hasDerivAt_integral_moving hI_open ht₀ hΔ₁ hyc (fun t ht ↦ (hord t ht).1)
    (fun t ht ↦ (hg_cont t ht).mono (Icc_subset_Icc_right (hord t ht).2.le))
    (fun t ht y hy ↦ hg_fderiv t ht y ⟨hy.1.le, hy.2.le.trans (hord t ht).2.le⟩ hy.2.ne)
    hL_c3_0.1 hL_c3_0.2 ⟨δ, hδ, hδ_sub, M_g, fun t ht y hy ↦
      hM_g t ht y ⟨hy.1.le, hy.2.le.trans (hord t (hδ_sub ht)).2.le⟩ hy.2.ne⟩
  have hd_R := hasDerivAt_integral_moving hI_open ht₀ hyc hΔ₂ (fun t ht ↦ (hord t ht).2)
    (fun t ht ↦ (hg_cont t ht).mono (Icc_subset_Icc_left (hord t ht).1.le))
    (fun t ht y hy ↦ hg_fderiv t ht y ⟨(hord t ht).1.le.trans hy.1.le, hy.2.le⟩ hy.1.ne')
    hR_c3_0.1 hR_c3_0.2 ⟨δ, hδ, hδ_sub, M_g, fun t ht y hy ↦
      hM_g t ht y ⟨(hord t (hδ_sub ht)).1.le.trans hy.1.le, hy.2.le⟩ hy.1.ne'⟩
  have hd_tot := ((hd_L.add hd_R).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_of_eventuallyEq hsplit
  let H := deriv (h t₀); let H' := iteratedDeriv 2 (h t₀); let H'' := iteratedDeriv 3 (h t₀)
  let v := timeVelocity h t₀; let v' := deriv v
  have hord0 := hord t₀ ht₀
  obtain ⟨v'L, v'R, hv'L, hv'R⟩ := hv'_lim
  obtain ⟨H''L, H''R, hH''L, hH''R⟩ := hH''_lim
  have hibp_piece : ∀ {a b v'_a v'_b H''_a H''_b : ℝ} (hab : a < b)
      (hsub : Icc a b ⊆ Icc (Δ₁ t₀) (Δ₂ t₀)) (hyc_not : y_c t₀ ∉ Ioo a b)
      (hc3 : ∀ y ∈ Ioo a b, ContDiffAt ℝ 3 (Function.uncurry h) (t₀, y))
      (hc4 : ∀ y ∈ Ioo a b, ContDiffAt ℝ 4 (h t₀) y)
      (hgt_c : ContinuousOn (gt t₀) (Ioo a b))
      (hres_int : IntervalIntegrable (fun y ↦
        deriv (fun z ↦ ε ^ 2 * H'' z - invStress W_star (H z)) y * v y) volume a b)
      (hv'a : Tendsto v' (𝓝[>] a) (𝓝 v'_a)) (hv'b : Tendsto v' (𝓝[<] b) (𝓝 v'_b))
      (hH''a : Tendsto H'' (𝓝[>] a) (𝓝 H''_a)) (hH''b : Tendsto H'' (𝓝[<] b) (𝓝 H''_b)),
      (∫ y in a..b, gt t₀ y) =
        (ε ^ 2 * H' b * v'_b + invStress W_star (H b) * v b - ε ^ 2 * H''_b * v b) -
        (ε ^ 2 * H' a * v'_a + invStress W_star (H a) * v a - ε ^ 2 * H''_a * v a) +
        ∫ y in a..b, deriv (fun z ↦ ε ^ 2 * H'' z - invStress W_star (H z)) y * v y := by
    intro a b v'_a v'_b H''_a H''_b hab hsub hyc_not hc3 hc4 hgt_c hres_int hv'a hv'b hH''a hH''b
    let Φ : ℝ → ℝ := fun y ↦
      ε ^ 2 * H' y * v' y + invStress W_star (H y) * v y - ε ^ 2 * H'' y * v y
    have hΦ_d : ∀ y ∈ Ioo a b, HasDerivAt Φ
        (gt t₀ y - deriv (fun z ↦ ε ^ 2 * H'' z - invStress W_star (H z)) y * v y) y :=
      fun y hy ↦ by
        have h4 := hc4 y hy
        have hH_d : HasDerivAt H (H' y) y := by
          simpa only [iteratedDeriv_one] using
            hasDerivAt_iteratedDeriv_succ (k := 1) (h4.of_le (by norm_num))
        have hH'_d : HasDerivAt H' (H'' y) y :=
          hasDerivAt_iteratedDeriv_succ (k := 2) (h4.of_le (by norm_num))
        have hH''_d : HasDerivAt H'' (iteratedDeriv 4 (h t₀) y) y :=
          hasDerivAt_iteratedDeriv_succ (k := 3) (h4.of_le (by norm_num))
        have hv_cd := contDiffAt_timeVelocity_two (hc3 y hy)
        have hv_d : HasDerivAt v (v' y) y := (hv_cd.differentiableAt (by norm_num)).hasDerivAt
        have hv'_d : HasDerivAt v' (iteratedDeriv 2 v y) y := by
          simpa only [iteratedDeriv_one] using
            hasDerivAt_iteratedDeriv_succ (k := 1) (hv_cd.of_le (by norm_num))
        have hS_d := (hasDerivAt_invStress_invModulus hWs (H y)).comp y hH_d
        have hres_d : deriv (fun z ↦ ε ^ 2 * H'' z - invStress W_star (H z)) y =
            ε ^ 2 * iteratedDeriv 4 (h t₀) y - invModulus W_star (H y) * H' y :=
          ((hH''_d.const_mul (ε ^ 2)).sub hS_d).deriv
        refine (((((hH'_d.const_mul (ε ^ 2)).mul hv'_d).add (hS_d.mul hv_d)).sub
          ((hH''_d.const_mul (ε ^ 2)).mul hv_d)).congr_deriv ?_)
        rw [hres_d]; dsimp only [gt, Function.comp_apply, H, H', H'', v, v']; ring
    have hgt_int : IntervalIntegrable (gt t₀) volume a b := by
      refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
        ((integrableOn_const (C := |M_g|) (by simp)).mono'
          (hgt_c.aestronglyMeasurable measurableSet_Ioo) ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      rw [Real.norm_eq_abs]
      exact (hM_g t₀ ⟨by linarith, by linarith⟩ y (hsub (Ioo_subset_Icc_self hy))
        (fun heq ↦ hyc_not (heq ▸ hy))).1.trans (le_abs_self M_g)
    have hΦ_tend : ∀ {c v'_c H''_c : ℝ} {l : Filter ℝ},
        c ∈ Icc (Δ₁ t₀) (Δ₂ t₀) → l ≤ 𝓝[Icc (Δ₁ t₀) (Δ₂ t₀)] c → l ≤ 𝓝 c →
        Tendsto v' l (𝓝 v'_c) → Tendsto H'' l (𝓝 H''_c) →
        Tendsto Φ l
          (𝓝 (ε ^ 2 * H' c * v'_c + invStress W_star (H c) * v c - ε ^ 2 * H''_c * v c)) :=
      fun {c v'_c H''_c l} hc hl_sub hl hv'c hH''c ↦
        (((tendsto_const_nhds.mul ((contDiffAt_iteratedDeriv (k := 2) (m := 0)
          ((hh_c2 t₀ ht₀ c hc).of_le le_rfl)).continuousAt.tendsto.mono_left hl)).mul
          hv'c).add
          ((((continuous_invStress hWs).continuousAt.comp
            ((hh_c2 t₀ ht₀ c hc).derivWithin (m := 1) (by norm_num)).continuousAt).tendsto.mono_left
            hl).mul ((hv_cont c hc).tendsto.mono_left hl_sub))).sub
          ((tendsto_const_nhds.mul hH''c).mul ((hv_cont c hc).tendsto.mono_left hl_sub))
    have hftc := intervalIntegral_eq_sub_of_hasDerivAt_Ioo_tendsto hab hΦ_d
      (hΦ_tend (hsub (left_mem_Icc.2 hab.le))
        (le_inf nhdsWithin_le_nhds (le_principal_iff.2 (mem_of_superset (Ioo_mem_nhdsGT hab)
          fun _ hy ↦ hsub (Ioo_subset_Icc_self hy)))) nhdsWithin_le_nhds hv'a hH''a)
      (hΦ_tend (hsub (right_mem_Icc.2 hab.le))
        (le_inf nhdsWithin_le_nhds (le_principal_iff.2 (mem_of_superset (Ioo_mem_nhdsLT hab)
          fun _ hy ↦ hsub (Ioo_subset_Icc_self hy)))) nhdsWithin_le_nhds hv'b hH''b)
      (hgt_int.sub hres_int)
    rw [intervalIntegral.integral_sub hgt_int hres_int] at hftc; linarith
  have hc3_1 := continuousAt_timeVelocity_derivs (hL_c3 t₀ ht₀ (Δ₁ t₀) ⟨le_rfl, hord0.1⟩)
  have hc3_2 := continuousAt_timeVelocity_derivs (hR_c3 t₀ ht₀ (Δ₂ t₀) ⟨hord0.2, le_rfl⟩)
  have hpieceL := hibp_piece hord0.1 (Icc_subset_Icc_right hord0.2.le) (fun hy ↦ hy.2.ne rfl)
    (fun y hy ↦ hL_c3 t₀ ht₀ y ⟨hy.1.le, hy.2⟩) hL_c4 hL_c3_0.1 hres_intL
    (hc3_1.1.tendsto.mono_left nhdsWithin_le_nhds) hv'L
    (hc3_1.2.2.tendsto.mono_left nhdsWithin_le_nhds) hH''L
  have hpieceR := hibp_piece hord0.2 (Icc_subset_Icc_left hord0.1.le) (fun hy ↦ hy.1.ne' rfl)
    (fun y hy ↦ hR_c3 t₀ ht₀ y ⟨hy.1, hy.2.le⟩) hR_c4 hR_c3_0.1 hres_intR
    hv'R (hc3_2.1.tendsto.mono_left nhdsWithin_le_nhds)
    hH''R (hc3_2.2.2.tendsto.mono_left nhdsWithin_le_nhds)
  refine hd_tot.congr_deriv ?_
  dsimp only [H, H', H'', v, v'] at hpieceL hpieceR hyc_curv ⊢
  rw [hpieceL, hpieceR, hyc_curv, jumpAt_eq_of_tendsto hH''R hH''L]; ring

/-- **Euler–Lagrange + Cauchy-stress energy rate (`\eqref{ud2}`–`\eqref{ud3}`)**:
along a quasistatic equilibrium family with material endpoints `h(t, Δ_i(t)) = x_i` and common
Cauchy stress `σ` at `Δ₁(t₀)` and `Δ₂(t₀)`, the subinterval energy derivative equals the
third-derivative jump power plus the boundary stress and hyperstress rates. -/
theorem deriv_subintervalInvEnergy {ε : ℝ} {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star)
    {t₀ x₁ x₂ σ : ℝ} {I : Set ℝ} (hI_open : IsOpen I) (ht₀ : t₀ ∈ I)
    {Δ₁ y_c Δ₂ : ℝ → ℝ}
    (hΔ₁ : ContDiffOn ℝ 1 Δ₁ I) (hyc : ContDiffOn ℝ 1 y_c I) (hΔ₂ : ContDiffOn ℝ 1 Δ₂ I)
    (hord : ∀ t ∈ I, Δ₁ t < y_c t ∧ y_c t < Δ₂ t)
    {h : ℝ → ℝ → ℝ}
    (hh_c2 : ∀ t ∈ I, ∀ y ∈ Icc (Δ₁ t) (Δ₂ t), ContDiffAt ℝ 2 (h t) y)
    (hL_c3 : ∀ t ∈ I, ∀ y ∈ Ico (Δ₁ t) (y_c t), ContDiffAt ℝ 3 (Function.uncurry h) (t, y))
    (hR_c3 : ∀ t ∈ I, ∀ y ∈ Ioc (y_c t) (Δ₂ t), ContDiffAt ℝ 3 (Function.uncurry h) (t, y))
    (hL_c4 : ∀ y ∈ Ioo (Δ₁ t₀) (y_c t₀), ContDiffAt ℝ 4 (h t₀) y)
    (hR_c4 : ∀ y ∈ Ioo (y_c t₀) (Δ₂ t₀), ContDiffAt ℝ 4 (h t₀) y)
    (hyc_curv : iteratedDeriv 2 (h t₀) (y_c t₀) = 0)
    (hv_cont : ContinuousOn (timeVelocity h t₀) (Icc (Δ₁ t₀) (Δ₂ t₀)))
    (hv'_lim : ∃ v'L v'R,
      Tendsto (deriv (timeVelocity h t₀)) (𝓝[<] (y_c t₀)) (𝓝 v'L) ∧
      Tendsto (deriv (timeVelocity h t₀)) (𝓝[>] (y_c t₀)) (𝓝 v'R))
    (hH''_lim : ∃ H''L H''R,
      Tendsto (iteratedDeriv 3 (h t₀)) (𝓝[<] (y_c t₀)) (𝓝 H''L) ∧
      Tendsto (iteratedDeriv 3 (h t₀)) (𝓝[>] (y_c t₀)) (𝓝 H''R))
    (hEL_L : ∀ y ∈ Ioo (Δ₁ t₀) (y_c t₀),
      deriv (fun z ↦ ε ^ 2 * iteratedDeriv 3 (h t₀) z - invStress W_star (deriv (h t₀) z)) y = 0)
    (hEL_R : ∀ y ∈ Ioo (y_c t₀) (Δ₂ t₀),
      deriv (fun z ↦ ε ^ 2 * iteratedDeriv 3 (h t₀) z - invStress W_star (deriv (h t₀) z)) y = 0)
    (hmat₁ : ∀ᶠ t in 𝓝 t₀, h t (Δ₁ t) = x₁) (hmat₂ : ∀ᶠ t in 𝓝 t₀, h t (Δ₂ t) = x₂)
    (hσ₁ : invCauchyStress ε W_star (deriv (h t₀) (Δ₁ t₀)) (iteratedDeriv 2 (h t₀) (Δ₁ t₀))
      (iteratedDeriv 3 (h t₀) (Δ₁ t₀)) = σ)
    (hσ₂ : invCauchyStress ε W_star (deriv (h t₀) (Δ₂ t₀)) (iteratedDeriv 2 (h t₀) (Δ₂ t₀))
      (iteratedDeriv 3 (h t₀) (Δ₂ t₀)) = σ)
    (hbdd : ∃ δ > 0, Icc (t₀ - δ) (t₀ + δ) ⊆ I ∧ ∃ M : ℝ,
      ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ y ∈ Icc (Δ₁ t) (Δ₂ t), y ≠ y_c t →
        |deriv (h t) y| ≤ M ∧ |iteratedDeriv 2 (h t) y| ≤ M ∧
        |iteratedDeriv 3 (h t) y| ≤ M ∧ |deriv (timeVelocity h t) y| ≤ M ∧
        |iteratedDeriv 2 (timeVelocity h t) y| ≤ M) :
    let H' := iteratedDeriv 2 (h t₀)
    let H'' := iteratedDeriv 3 (h t₀)
    let v := timeVelocity h t₀
    let v' := deriv v
    deriv (fun t ↦ subintervalInvEnergy ε W_star (Δ₁ t) (Δ₂ t) (h t)) t₀ =
      ε ^ 2 * jumpAt H'' (y_c t₀) * v (y_c t₀) + σ * (deriv Δ₂ t₀ - deriv Δ₁ t₀) +
        ε ^ 2 * H' (Δ₂ t₀) * (v' (Δ₂ t₀) + H' (Δ₂ t₀) * deriv Δ₂ t₀) -
        ε ^ 2 * H' (Δ₁ t₀) * (v' (Δ₁ t₀) + H' (Δ₁ t₀) * deriv Δ₁ t₀) := by
  dsimp only
  have hord0 := hord t₀ ht₀
  have hae_of : ∀ (a b : ℝ), a ≤ b →
      (∀ y ∈ Ioo a b,
        deriv (fun z ↦ ε ^ 2 * iteratedDeriv 3 (h t₀) z -
          invStress W_star (deriv (h t₀) z)) y = 0) →
      (fun y ↦ deriv (fun z ↦ ε ^ 2 * iteratedDeriv 3 (h t₀) z -
        invStress W_star (deriv (h t₀) z)) y * timeVelocity h t₀ y) =ᶠ[ae (volume.restrict
        (uIoc a b))] 0 := fun a b hab hEL ↦ by
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      Measure.ae_ne (volume.restrict (uIoc a b)) b] with y hy hne
    rw [uIoc_of_le hab] at hy; simp [hEL y ⟨hy.1, lt_of_le_of_ne hy.2 hne⟩]
  have haeL := hae_of (Δ₁ t₀) (y_c t₀) hord0.1.le hEL_L
  have haeR := hae_of (y_c t₀) (Δ₂ t₀) hord0.2.le hEL_R
  have hd := (hasDerivAt_subintervalInvEnergy_ibp hWs hI_open ht₀ hΔ₁ hyc hΔ₂ hord hh_c2
    hL_c3 hR_c3 hL_c4 hR_c4 hyc_curv hv_cont hv'_lim hH''_lim
    ((intervalIntegrable_const (c := (0 : ℝ))).congr_ae haeL.symm)
    ((intervalIntegrable_const (c := (0 : ℝ))).congr_ae haeR.symm) hbdd).deriv
  have hv₁ := hasDerivAt_materialEndpoint
    ((hL_c3 t₀ ht₀ (Δ₁ t₀) ⟨le_rfl, hord0.1⟩).of_le (by norm_num))
    (((hΔ₁ t₀ ht₀).contDiffAt (hI_open.mem_nhds ht₀)).differentiableAt one_ne_zero).hasDerivAt hmat₁
  have hv₂ := hasDerivAt_materialEndpoint
    ((hR_c3 t₀ ht₀ (Δ₂ t₀) ⟨hord0.2, le_rfl⟩).of_le (by norm_num))
    (((hΔ₂ t₀ ht₀).contDiffAt (hI_open.mem_nhds ht₀)).differentiableAt one_ne_zero).hasDerivAt hmat₂
  have hσ_rhs : σ * (deriv Δ₂ t₀ - deriv Δ₁ t₀) =
      invCauchyStress ε W_star (deriv (h t₀) (Δ₂ t₀)) (iteratedDeriv 2 (h t₀) (Δ₂ t₀))
        (iteratedDeriv 3 (h t₀) (Δ₂ t₀)) * deriv Δ₂ t₀ -
      invCauchyStress ε W_star (deriv (h t₀) (Δ₁ t₀)) (iteratedDeriv 2 (h t₀) (Δ₁ t₀))
        (iteratedDeriv 3 (h t₀) (Δ₁ t₀)) * deriv Δ₁ t₀ := by
    rw [hσ₁, hσ₂]; ring
  rw [hd,
    (intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).1 haeL)).trans
      intervalIntegral.integral_zero,
    (intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).1 haeR)).trans
      intervalIntegral.integral_zero,
    hv₁, hv₂, hσ_rhs]
  dsimp only; simp only [invCauchyStress_def]; ring

/-- **Reciprocal strain time-derivative chain rule** (supporting Section 3.1
`\eqref{p0}`–`\eqref{p1}`, `\eqref{ras}`): along any `C¹` trajectory `Δ(t)` in a `C²`
space-time region with `H(t₀, Δ(t₀)) ≠ 0`,
`d/dt (1 / H(t, Δ(t))) = -(1 / H)^2 * (v'(t₀, Δ(t₀)) + H'(t₀, Δ(t₀)) * Δ̇(t₀))`. -/
theorem hasDerivAt_one_div_strain_along {h : ℝ → ℝ → ℝ} {Δ : ℝ → ℝ} {t₀ : ℝ}
    (hh : ContDiffAt ℝ 2 (Function.uncurry h) (t₀, Δ t₀))
    (hΔ : HasDerivAt Δ (deriv Δ t₀) t₀)
    (hH_ne : deriv (h t₀) (Δ t₀) ≠ 0) :
    HasDerivAt (fun t ↦ 1 / deriv (h t) (Δ t))
      (-(1 / deriv (h t₀) (Δ t₀)) ^ 2 *
        (deriv (timeVelocity h t₀) (Δ t₀) +
          iteratedDeriv 2 (h t₀) (Δ t₀) * deriv Δ t₀)) t₀ := by
  have hdH : HasDerivAt (fun t ↦ deriv (h t) (Δ t))
      (deriv (timeVelocity h t₀) (Δ t₀) +
        iteratedDeriv 2 (h t₀) (Δ t₀) * deriv Δ t₀) t₀ := by
    refine ((hasFDerivAt_strain_of_contDiffAt_two hh).comp_hasDerivAt t₀
      ((hasDerivAt_id t₀).prodMk hΔ)).congr_deriv ?_
    simp [smul_eq_mul]
  refine ((hdH.inv hH_ne).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ one_div _)).congr_deriv (by ring)

end QuasistaticEnergyRate

end Papers.arxiv_2512_04479

end
