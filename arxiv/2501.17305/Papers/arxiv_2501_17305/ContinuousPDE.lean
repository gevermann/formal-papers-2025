module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Páez Chávez, Aytül Gökçe, Thomas
   Götz, Burcu Gürbüz, "An SIRS-model considering waning efficiency and periodic
   re-vaccination", arXiv:2501.17305 (v1), https://arxiv.org/abs/2501.17305. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17305.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous-Age SIRSV PDE Conservation and Equilibrium Reduction

This module formalizes the Section 2 continuous vaccination-age SIRSV PDE-ODE theory under
standard Lean axioms: embedding of temporal equilibria into classical PDE solutions, conservation
of total population along classical PDE solutions, explicit characterization of
constant-efficiency (`ω(x) = ω`) disease-free and endemic equilibria via the dimensionless
quadratic `endemicQuad`, and the converse construction of positive endemic PDE equilibria from
positive roots of `endemicQuad`.

## Main declarations

* `IsSIRSVPDEEquilibrium.to_isSIRSVPDESolution`: stationary equilibria yield time-independent
  solutions of `IsSIRSVPDESolution` on `Set.univ`.
* `totalPopulation_const_of_isSIRSVPDESolution`: conservation of total population
  `S t + I t + R t + ∫ x in 0..P, V t x` on `[t₀, t₁]` under `IsSIRSVPDESolution` and classical
  Leibniz/FTC regularity.
* `pdeEquilibrium_R_eq`, `pdeEquilibrium_S_eq`, `pdeEquilibrium_V_eq_exp`, `pdeEquilibrium_dfe`,
  `pdeEquilibrium_V_zero_eq`, `pdeEquilibrium_integral_V_eq`, `pdeEquilibrium_normalized_balance`,
  `pdeEquilibrium_endemicQuad_eq_zero`: Section 2 constant-`ω` equilibrium formulas and reduction
  to `endemicQuad`.
* `exists_isSIRSVPDEEquilibrium_of_endemicQuad_eq_zero`: converse construction of a strictly
  positive endemic continuous-age PDE equilibrium from a positive root `z` of `endemicQuad`.

## Source correspondence

Formalizes Section 2 (`\label{Sec:Model}`, lines 95–153) of
`sirbg.tex` (`arXiv:2501.17305v1`):
* Eqs. `(1a)`–`(1f)` (`\label{E:PDE:S}`–`\label{E:ReVacc2}`) and total population conservation
  (`sirbg.tex:100–114, 142`): `IsSIRSVPDEEquilibrium.to_isSIRSVPDESolution`,
  `totalPopulation_const_of_isSIRSVPDESolution`.
* Constant-`ω` equilibrium expressions (`sirbg.tex:126–147`): `pdeEquilibrium_R_eq`,
  `pdeEquilibrium_S_eq`, `pdeEquilibrium_V_eq_exp`, `pdeEquilibrium_dfe`,
  `pdeEquilibrium_V_zero_eq`, `pdeEquilibrium_integral_V_eq`.
* Dimensionless balance equation (`sirbg.tex:149`) and `\label{E:quadEqn_for_z}`
  (`sirbg.tex:151`): `pdeEquilibrium_normalized_balance`, `pdeEquilibrium_endemicQuad_eq_zero`,
  `exists_isSIRSVPDEEquilibrium_of_endemicQuad_eq_zero`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2501_17305

/-! ## Private Calculus and Algebraic Helpers -/

private lemma const_on_Icc_of_hasDerivAt_zero {F : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn F (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt F 0 x) :
    ∀ t ∈ Set.Icc a b, F t = F a := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · rfl
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ 0) hat
      (hcont.mono (Set.Icc_subset_Icc_right ht.2))
      (fun x hx ↦ hderiv x (Set.Ioo_subset_Ioo_right ht.2 hx))
    have hta : t - a ≠ 0 := sub_ne_zero.mpr hat.ne'
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right hta)

private lemma intervalIntegral_exp_neg_mul {c P : ℝ} (hc : c ≠ 0) :
    ∫ x in (0 : ℝ)..P, Real.exp (-c * x) = (1 - Real.exp (-c * P)) / c := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) P,
      HasDerivAt (fun y ↦ -(1 / c) * Real.exp (-c * y)) (Real.exp (-c * x)) x := by
    intro x _
    have hlin : HasDerivAt (fun y : ℝ ↦ -c * y) (-c * 1) x :=
      (hasDerivAt_id x).const_mul (-c)
    have hfull : HasDerivAt (fun y : ℝ ↦ -(1 / c) * Real.exp (-c * y))
        (-(1 / c) * (Real.exp (-c * x) * (-c * 1))) x :=
      (hlin.exp).const_mul (-(1 / c))
    exact hfull.congr_deriv (by field_simp)
  have hint : IntervalIntegrable (fun x ↦ Real.exp (-c * x)) MeasureTheory.volume 0 P :=
    Continuous.intervalIntegrable (by fun_prop) 0 P
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, Real.exp_zero, mul_one]
  field_simp
  ring

private lemma endemicQuad_eq_mul_balance {R₀ lam δ ω z : ℝ}
    (hR₀ : R₀ ≠ 0) (hδ : 1 + δ ≠ 0) (hω : 1 - ω ≠ 0) (hlam : lam + z ≠ 0) :
    endemicQuad R₀ lam δ ω z =
      ((lam + z) / (1 + δ)) *
        ((z / R₀) / (lam + z) + (1 + δ) * z + lam / (R₀ * (1 - ω) * (lam + z)) - 1) := by
  rw [endemicQuad_def]
  field_simp
  ring

/-! ## 1. Stationary Equilibria as PDE Solutions and Population Conservation -/

/-- Every temporal equilibrium `IsSIRSVPDEEquilibrium` with `0 < P` yields a time-independent
classical PDE-ODE solution on `Set.univ` with `∂_t V = 0` and
`∂_x V = -β * (I / N) * (1 - ω x) * V x`. -/
theorem IsSIRSVPDEEquilibrium.to_isSIRSVPDESolution
    {α β γ ν N P : ℝ} {ω : ℝ → ℝ} {S I R : ℝ} {V : ℝ → ℝ}
    (hEq : IsSIRSVPDEEquilibrium α β γ ν N P ω S I R V) (hP : 0 < P) :
    IsSIRSVPDESolution α β γ ν N P ω Set.univ
      (fun _ ↦ S) (fun _ ↦ I) (fun _ ↦ R) (fun _ x ↦ V x)
      (fun _ _ ↦ 0) (fun _ x ↦ -β * (I / N) * (1 - ω x) * V x) := by
  rw [isSIRSVPDEEquilibrium_def] at hEq
  rcases hEq with ⟨hS, hI, hR, hVcont, hVx, hBC, hVgt⟩
  rw [isSIRSVPDESolution_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    rw [← hS]
    exact hasDerivAt_const t S
  · intro t _
    rw [← hI]
    exact hasDerivAt_const t I
  · intro t _
    rw [← hR]
    exact hasDerivAt_const t R
  · intro t _ x hx
    refine ⟨hasDerivAt_const t (V x), hVx x hx, ?_⟩
    ring
  · intro t _
    refine ⟨V P, ?_, hBC⟩
    have hcontP : ContinuousWithinAt V (Set.Icc 0 P) P :=
      hVcont P (Set.right_mem_Icc.mpr hP.le)
    have hmem : Set.Icc 0 P ∈ 𝓝[<] P :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT hP) Set.Ioo_subset_Icc_self
    exact hcontP.tendsto.mono_left (nhdsWithin_le_iff.mpr hmem)
  · intro t _
    have hmem : Set.Ioi P ∈ 𝓝[>] P := self_mem_nhdsWithin
    exact tendsto_const_nhds.congr'
      (Filter.eventually_of_mem hmem fun x hx ↦ (hVgt x hx).symm)

/-- Total population `S t + I t + R t + ∫ x in 0..P, V t x` is constant along any classical
SIRSV PDE-ODE solution on `[t₀, t₁]` with `0 < P`, continuous vaccinated mass on `[t₀, t₁]`,
Leibniz differentiation under the integral sign on `(t₀, t₁)`, right-continuity of `V t` at
`x = 0`, and interval integrability of `Vx t` and `(1 - ω) * V t` on `[0, P]`. -/
theorem totalPopulation_const_of_isSIRSVPDESolution
    {α β γ ν N P t₀ t₁ : ℝ} {ω : ℝ → ℝ} {S I R : ℝ → ℝ} {V Vt Vx : ℝ → ℝ → ℝ}
    (hP : 0 < P)
    (hsol : IsSIRSVPDESolution α β γ ν N P ω (Set.Icc t₀ t₁) S I R V Vt Vx)
    (hInt_cont : ContinuousOn (fun t ↦ ∫ x in (0 : ℝ)..P, V t x) (Set.Icc t₀ t₁))
    (hLeibniz : ∀ t ∈ Set.Ioo t₀ t₁,
      HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..P, V s x) (∫ x in (0 : ℝ)..P, Vt t x) t)
    (hV_right : ∀ t ∈ Set.Ioo t₀ t₁, Tendsto (V t) (𝓝[>] 0) (𝓝 (V t 0)))
    (hVx_int : ∀ t ∈ Set.Ioo t₀ t₁, IntervalIntegrable (Vx t) MeasureTheory.volume 0 P)
    (hVω_int : ∀ t ∈ Set.Ioo t₀ t₁,
      IntervalIntegrable (fun x ↦ (1 - ω x) * V t x) MeasureTheory.volume 0 P) :
    ∀ t ∈ Set.Icc t₀ t₁,
      S t + I t + R t + ∫ x in (0 : ℝ)..P, V t x =
        S t₀ + I t₀ + R t₀ + ∫ x in (0 : ℝ)..P, V t₀ x := by
  rw [isSIRSVPDESolution_def] at hsol
  rcases hsol with ⟨hS, hI, hR, hPDE, hBC, _⟩
  let M : ℝ → ℝ := fun t ↦ S t + I t + R t + ∫ x in (0 : ℝ)..P, V t x
  have hM_cont : ContinuousOn M (Set.Icc t₀ t₁) := by
    have hSc : ContinuousOn S (Set.Icc t₀ t₁) :=
      fun t ht ↦ (hS t ht).continuousAt.continuousWithinAt
    have hIc : ContinuousOn I (Set.Icc t₀ t₁) :=
      fun t ht ↦ (hI t ht).continuousAt.continuousWithinAt
    have hRc : ContinuousOn R (Set.Icc t₀ t₁) :=
      fun t ht ↦ (hR t ht).continuousAt.continuousWithinAt
    exact ((hSc.add hIc).add hRc).add hInt_cont
  have hM_deriv : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt M 0 t := by
    intro t ht
    have ht_icc : t ∈ Set.Icc t₀ t₁ := Set.Ioo_subset_Icc_self ht
    obtain ⟨vP, hvP_tend, hvP_eq⟩ := hBC t ht_icc
    have hftc : ∫ x in (0 : ℝ)..P, Vx t x = vP - V t 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hP
        (fun x hx ↦ (hPDE t ht_icc x hx).2.1) (hVx_int t ht) (hV_right t ht) hvP_tend
    have hVt_eq_on : Set.EqOn (Vt t)
        (fun x ↦ -Vx t x - β * (I t / N) * ((1 - ω x) * V t x)) (Set.Ioo 0 P) := by
      intro x hx
      have hrel := (hPDE t ht_icc x hx).2.2
      linarith
    have hneg_int : IntervalIntegrable (fun x ↦ -Vx t x) MeasureTheory.volume 0 P :=
      (hVx_int t ht).neg
    have hInt_Vt : ∫ x in (0 : ℝ)..P, Vt t x =
        ν * S t - β * (I t / N) * ∫ x in (0 : ℝ)..P, (1 - ω x) * V t x := by
      rw [intervalIntegral.integral_congr_Ioo_of_le hP.le hVt_eq_on]
      rw [intervalIntegral.integral_sub hneg_int ((hVω_int t ht).const_mul (β * (I t / N)))]
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
      rw [hftc, hvP_eq]
      ring
    have hsum : HasDerivAt M
        ((-β * S t * (I t / N) - ν * S t + α * R t) +
          (β * (I t / N) * (S t + ∫ x in (0 : ℝ)..P, (1 - ω x) * V t x) - γ * I t) +
          (γ * I t - α * R t) +
          (ν * S t - β * (I t / N) * ∫ x in (0 : ℝ)..P, (1 - ω x) * V t x)) t := by
      exact (((hS t ht_icc).add (hI t ht_icc)).add (hR t ht_icc)).add
        (hInt_Vt ▸ hLeibniz t ht)
    convert hsum using 1
    ring
  exact const_on_Icc_of_hasDerivAt_zero hM_cont hM_deriv

/-! ## 2. Constant-`ω` Temporal Equilibrium Analysis -/

/-- Equilibrium relation `R = (γ / α) * I` from the recovered compartment equation. -/
theorem pdeEquilibrium_R_eq {α β γ ν N P : ℝ} {ω : ℝ → ℝ} {S I R : ℝ} {V : ℝ → ℝ}
    (hα : 0 < α) (hEq : IsSIRSVPDEEquilibrium α β γ ν N P ω S I R V) :
    R = (γ / α) * I := by
  rw [isSIRSVPDEEquilibrium_def] at hEq
  have hR := hEq.2.2.1
  have hα_ne : α ≠ 0 := hα.ne'
  field_simp
  linarith

/-- Equilibrium relation `S = (γ * N / (β * I + ν * N)) * I` when `N > 0` and
`β * I + ν * N ≠ 0`. -/
theorem pdeEquilibrium_S_eq {α β γ ν N P : ℝ} {ω : ℝ → ℝ} {S I R : ℝ} {V : ℝ → ℝ}
    (hN : 0 < N) (hden : β * I + ν * N ≠ 0)
    (hEq : IsSIRSVPDEEquilibrium α β γ ν N P ω S I R V) :
    S = (γ * N / (β * I + ν * N)) * I := by
  rw [isSIRSVPDEEquilibrium_def] at hEq
  have hS := hEq.1
  have hR := hEq.2.2.1
  have hN_ne : N ≠ 0 := hN.ne'
  have hsum : -β * S * (I / N) - ν * S + γ * I = 0 := by linarith
  have hmul : S * (β * I + ν * N) = γ * N * I := by
    calc S * (β * I + ν * N)
        = -N * (-β * S * (I / N) - ν * S + γ * I) + γ * N * I := by field_simp; ring
      _ = γ * N * I := by rw [hsum]; ring
  rw [eq_div_of_mul_eq hden hmul]
  ring

/-- Exponential vaccination-age profile `V x = V 0 * exp (-(1 - ω) * β / N * I * x)` on
`[0, P]` for a constant-efficiency (`ω(x) = ω`) PDE equilibrium. -/
theorem pdeEquilibrium_V_eq_exp {α β γ ν N P ω S I R : ℝ} {V : ℝ → ℝ}
    (hEq : IsSIRSVPDEEquilibrium α β γ ν N P (fun _ ↦ ω) S I R V) :
    ∀ x ∈ Set.Icc 0 P, V x = V 0 * Real.exp (-(1 - ω) * β / N * I * x) := by
  rw [isSIRSVPDEEquilibrium_def] at hEq
  rcases hEq with ⟨_, _, _, hVcont, hVx, _, _⟩
  let k : ℝ := (1 - ω) * β / N * I
  let g : ℝ → ℝ := fun x ↦ V x * Real.exp (k * x)
  have hg_cont : ContinuousOn g (Set.Icc 0 P) :=
    hVcont.mul (Continuous.continuousOn (by fun_prop))
  have hg_deriv : ∀ x ∈ Set.Ioo 0 P, HasDerivAt g 0 x := by
    intro x hx
    have hexp : HasDerivAt (fun y ↦ Real.exp (k * y)) (Real.exp (k * x) * (k * 1)) x :=
      ((hasDerivAt_id x).const_mul k).exp
    have hmul := (hVx x hx).mul hexp
    convert hmul using 1
    simp only [k]
    ring
  intro x hx
  have hgx : g x = g 0 := const_on_Icc_of_hasDerivAt_zero hg_cont hg_deriv x hx
  simp only [g, mul_zero, Real.exp_zero, mul_one] at hgx
  have harg : -(k * x) = -(1 - ω) * β / N * I * x := by
    simp only [k]
    ring
  calc V x = (V x * Real.exp (k * x)) * Real.exp (-(k * x)) := by
        rw [mul_assoc, ← Real.exp_add]
        simp
    _ = V 0 * Real.exp (-(1 - ω) * β / N * I * x) := by
        rw [hgx, harg]

/-- Disease-free equilibrium (`I = 0`) with total population `N` and `0 < α, ν, P`:
`R = 0`, `S = 0`, and `V x = N / P` on `[0, P]`. -/
theorem pdeEquilibrium_dfe {α β γ ν N P ω S I R : ℝ} {V : ℝ → ℝ}
    (hα : 0 < α) (hν : 0 < ν) (hP : 0 < P)
    (hEq : IsSIRSVPDEEquilibrium α β γ ν N P (fun _ ↦ ω) S I R V)
    (hI : I = 0) (hTotal : S + I + R + ∫ x in (0 : ℝ)..P, V x = N) :
    R = 0 ∧ S = 0 ∧ ∀ x ∈ Set.Icc 0 P, V x = N / P := by
  have hR_eq : R = 0 := by
    rw [pdeEquilibrium_R_eq hα hEq, hI, mul_zero]
  have hS_eq : S = 0 := by
    rw [isSIRSVPDEEquilibrium_def] at hEq
    have hS_rel := hEq.1
    rw [hI, hR_eq] at hS_rel
    simp only [zero_div, mul_zero, zero_sub, add_zero] at hS_rel
    have hνS : ν * S = 0 := by linarith
    exact (mul_eq_zero.mp hνS).resolve_left hν.ne'
  have hV_const : ∀ x ∈ Set.Icc 0 P, V x = V 0 := by
    intro x hx
    rw [pdeEquilibrium_V_eq_exp hEq x hx, hI]
    simp
  have hInt_V : ∫ x in (0 : ℝ)..P, V x = P * V 0 := by
    have hEq_Ioo : Set.EqOn V (fun _ ↦ V 0) (Set.Ioo 0 P) :=
      fun x hx ↦ hV_const x (Set.Ioo_subset_Icc_self hx)
    rw [intervalIntegral.integral_congr_Ioo_of_le hP.le hEq_Ioo,
      intervalIntegral.integral_const]
    simp [smul_eq_mul]
  have hV0 : V 0 = N / P := by
    rw [hS_eq, hI, hR_eq, hInt_V] at hTotal
    have hPV : P * V 0 = N := by linarith
    exact eq_div_of_mul_eq hP.ne' (by linarith)
  refine ⟨hR_eq, hS_eq, fun x hx ↦ ?_⟩
  rw [hV_const x hx, hV0]

/-- Boundary value `V 0` at a positive constant-`ω` equilibrium (`I > 0`). -/
theorem pdeEquilibrium_V_zero_eq {α β γ ν N P ω S I R : ℝ} {V : ℝ → ℝ}
    (hβ : 0 < β) (hν : 0 < ν) (hN : 0 < N) (hP : 0 < P) (hω : ω < 1) (hI : 0 < I)
    (hEq : IsSIRSVPDEEquilibrium α β γ ν N P (fun _ ↦ ω) S I R V) :
    V 0 = (ν * γ * N / (ν * N + β * I)) *
      (1 - Real.exp (-(β * (1 - ω) * P / N) * I))⁻¹ * I := by
  have hden : β * I + ν * N ≠ 0 := by positivity
  have hS_eq := pdeEquilibrium_S_eq hN hden hEq
  have hVP := pdeEquilibrium_V_eq_exp hEq P ⟨hP.le, le_refl P⟩
  rw [isSIRSVPDEEquilibrium_def] at hEq
  have hBC := hEq.2.2.2.2.2.1
  set E : ℝ := Real.exp (-(β * (1 - ω) * P / N) * I)
  have hpos_arg : 0 < (β * (1 - ω) * P / N) * I := by
    have h1ω : 0 < 1 - ω := sub_pos.mpr hω
    positivity
  have hexp_lt : E < 1 := by
    dsimp only [E]
    rw [Real.exp_lt_one_iff]
    linarith
  have hfactor_ne : 1 - E ≠ 0 := sub_ne_zero.mpr hexp_lt.ne'
  have hV0_mul : V 0 * (1 - E) = ν * S := by
    have harg : -(1 - ω) * β / N * I * P = -(β * (1 - ω) * P / N) * I := by ring
    rw [harg] at hVP
    change V P = V 0 * E at hVP
    linarith
  have hV0_eq : V 0 = (ν * S) / (1 - E) := eq_div_of_mul_eq hfactor_ne hV0_mul
  rw [hV0_eq, hS_eq]
  have hden2 : ν * N + β * I ≠ 0 := by positivity
  field_simp
  ring

/-- Total vaccinated mass `∫ x in 0..P, V x` at a positive constant-`ω` equilibrium (`I > 0`). -/
theorem pdeEquilibrium_integral_V_eq {α β γ ν N P ω S I R : ℝ} {V : ℝ → ℝ}
    (hβ : 0 < β) (hν : 0 < ν) (hN : 0 < N) (hω : ω < 1) (hI : 0 < I)
    (hEq : IsSIRSVPDEEquilibrium α β γ ν N P (fun _ ↦ ω) S I R V) :
    ∫ x in (0 : ℝ)..P, V x = ν * γ * N ^ 2 / (β * (1 - ω) * (ν * N + β * I)) := by
  have hden : β * I + ν * N ≠ 0 := by positivity
  have hS_eq := pdeEquilibrium_S_eq hN hden hEq
  rw [isSIRSVPDEEquilibrium_def] at hEq
  have hI_eq := hEq.2.1
  rw [intervalIntegral.integral_const_mul] at hI_eq
  set J : ℝ := ∫ x in (0 : ℝ)..P, V x
  have hI_cancel : I * ((β / N) * (S + (1 - ω) * J) - γ) = 0 := by
    calc I * ((β / N) * (S + (1 - ω) * J) - γ)
        = β * (I / N) * (S + (1 - ω) * J) - γ * I := by ring
      _ = 0 := hI_eq.symm
  have hlin : (β / N) * (S + (1 - ω) * J) - γ = 0 :=
    (mul_eq_zero.mp hI_cancel).resolve_left hI.ne'
  rw [hS_eq] at hlin
  have h1ω : 1 - ω ≠ 0 := (sub_pos.mpr hω).ne'
  have hβ_ne : β ≠ 0 := hβ.ne'
  have hN_ne : N ≠ 0 := hN.ne'
  have hden2 : ν * N + β * I ≠ 0 := by positivity
  have hcomm : β * I + ν * N = ν * N + β * I := add_comm _ _
  rw [hcomm] at hlin
  field_simp at hlin ⊢
  linarith

/-- Normalized population balance at a positive constant-`ω` equilibrium (`I > 0`). -/
theorem pdeEquilibrium_normalized_balance {α β γ ν N P ω S I R : ℝ} {V : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hν : 0 < ν) (hN : 0 < N) (hω : ω < 1)
    (hI : 0 < I) (hEq : IsSIRSVPDEEquilibrium α β γ ν N P (fun _ ↦ ω) S I R V)
    (hTotal : S + I + R + ∫ x in (0 : ℝ)..P, V x = N) :
    let z := I / N
    let R₀ := reproRatio β γ
    let lam := scaledVaccRate ν β
    let δ := recoveryLossRatio γ α
    1 = (z / R₀) / (lam + z) + (1 + δ) * z + lam / (R₀ * (1 - ω) * (lam + z)) := by
  have hden : β * I + ν * N ≠ 0 := by positivity
  have hS_eq := pdeEquilibrium_S_eq hN hden hEq
  have hR_eq := pdeEquilibrium_R_eq hα hEq
  have hInt_eq := pdeEquilibrium_integral_V_eq hβ hν hN hω hI hEq
  rw [reproRatio_def, scaledVaccRate_def, recoveryLossRatio_def]
  have h1ω : 1 - ω ≠ 0 := (sub_pos.mpr hω).ne'
  have hden2 : ν * N + β * I ≠ 0 := by positivity
  have hlamz : ν / β + I / N ≠ 0 := by positivity
  have hα_ne : α ≠ 0 := hα.ne'
  have hβ_ne : β ≠ 0 := hβ.ne'
  have hγ_ne : γ ≠ 0 := hγ.ne'
  have hN_ne : N ≠ 0 := hN.ne'
  have hrhs : (I / N / (β / γ)) / (ν / β + I / N) + (1 + γ / α) * (I / N) +
      (ν / β) / ((β / γ) * (1 - ω) * (ν / β + I / N)) =
      (S + I + R + ∫ x in (0 : ℝ)..P, V x) / N := by
    rw [hS_eq, hR_eq, hInt_eq]
    field_simp
    ring
  dsimp only
  rw [hrhs, hTotal, div_self hN_ne]

/-- Any positive constant-`ω` equilibrium (`I > 0`) with total population `N` yields a positive
root `z = I / N` of `endemicQuad`. -/
theorem pdeEquilibrium_endemicQuad_eq_zero {α β γ ν N P ω S I R : ℝ} {V : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hν : 0 < ν) (hN : 0 < N) (hω : ω < 1)
    (hI : 0 < I) (hEq : IsSIRSVPDEEquilibrium α β γ ν N P (fun _ ↦ ω) S I R V)
    (hTotal : S + I + R + ∫ x in (0 : ℝ)..P, V x = N) :
    endemicQuad (reproRatio β γ) (scaledVaccRate ν β) (recoveryLossRatio γ α) ω (I / N) = 0 := by
  have hbal := pdeEquilibrium_normalized_balance hα hβ hγ hν hN hω hI hEq hTotal
  dsimp only at hbal
  have hR₀ : reproRatio β γ ≠ 0 := by rw [reproRatio_def]; positivity
  have hδ : 1 + recoveryLossRatio γ α ≠ 0 := by rw [recoveryLossRatio_def]; positivity
  have h1ω : 1 - ω ≠ 0 := (sub_pos.mpr hω).ne'
  have hlam : scaledVaccRate ν β + I / N ≠ 0 := by rw [scaledVaccRate_def]; positivity
  rw [endemicQuad_eq_mul_balance hR₀ hδ h1ω hlam, ← hbal]
  ring

/-! ## 3. Converse Construction of Positive Endemic PDE Equilibria -/

/-- From any positive root `z > 0` of `endemicQuad`, explicitly construct a strictly positive
constant-`ω` continuous-age SIRSV PDE equilibrium `(S, I, R, V)` with `I = z * N` and total
population `N`. -/
theorem exists_isSIRSVPDEEquilibrium_of_endemicQuad_eq_zero
    {α β γ ν N P ω z : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hν : 0 < ν) (hN : 0 < N) (hP : 0 < P) (hω : ω < 1) (hz : 0 < z)
    (hquad : endemicQuad (reproRatio β γ) (scaledVaccRate ν β)
      (recoveryLossRatio γ α) ω z = 0) :
    ∃ (S I R : ℝ) (V : ℝ → ℝ),
      I = z * N ∧
      IsSIRSVPDEEquilibrium α β γ ν N P (fun _ ↦ ω) S I R V ∧
      0 < S ∧ 0 < I ∧ 0 < R ∧ (∀ x ∈ Set.Icc 0 P, 0 < V x) ∧
      S + I + R + ∫ x in (0 : ℝ)..P, V x = N := by
  let I : ℝ := z * N
  let R : ℝ := (γ / α) * I
  let S : ℝ := (γ * N / (β * I + ν * N)) * I
  let k : ℝ := (1 - ω) * β / N * I
  let E : ℝ := Real.exp (-(β * (1 - ω) * P / N) * I)
  let V₀ : ℝ := (ν * γ * N / (ν * N + β * I)) * (1 - E)⁻¹ * I
  let V : ℝ → ℝ := fun x ↦ if x ≤ P then V₀ * Real.exp (-k * x) else 0
  have hI_pos : 0 < I := mul_pos hz hN
  have hR_pos : 0 < R := mul_pos (div_pos hγ hα) hI_pos
  have hden_pos : 0 < β * I + ν * N := by positivity
  have hS_pos : 0 < S := mul_pos (div_pos (mul_pos hγ hN) hden_pos) hI_pos
  have h1ω_pos : 0 < 1 - ω := sub_pos.mpr hω
  have hk_pos : 0 < k := by dsimp only [k]; positivity
  have hexp_lt : E < 1 := by
    dsimp only [E]
    rw [Real.exp_lt_one_iff]
    have harg : 0 < (β * (1 - ω) * P / N) * I := by positivity
    linarith
  have hfactor_pos : 0 < 1 - E := sub_pos.mpr hexp_lt
  have hV₀_pos : 0 < V₀ := by
    dsimp only [V₀]
    positivity
  have hV_on_Icc : ∀ x ∈ Set.Icc 0 P, V x = V₀ * Real.exp (-k * x) :=
    fun x hx ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd hx.2 hnot
  have hV_pos : ∀ x ∈ Set.Icc 0 P, 0 < V x := by
    intro x hx
    rw [hV_on_Icc x hx]
    exact mul_pos hV₀_pos (Real.exp_pos _)
  have hInt_V : ∫ x in (0 : ℝ)..P, V x = ν * γ * N ^ 2 / (β * (1 - ω) * (ν * N + β * I)) := by
    have hEq_Ioo : Set.EqOn V (fun x ↦ V₀ * Real.exp (-k * x)) (Set.Ioo 0 P) :=
      fun x hx ↦ hV_on_Icc x (Set.Ioo_subset_Icc_self hx)
    rw [intervalIntegral.integral_congr_Ioo_of_le hP.le hEq_Ioo,
      intervalIntegral.integral_const_mul, intervalIntegral_exp_neg_mul hk_pos.ne']
    have harg : Real.exp (-k * P) = E := by
      dsimp only [E, k]
      congr 1
      ring
    rw [harg]
    have hfactor_ne : 1 - E ≠ 0 := hfactor_pos.ne'
    have hden2 : ν * N + β * I ≠ 0 := by positivity
    have hβ_ne : β ≠ 0 := hβ.ne'
    have hN_ne : N ≠ 0 := hN.ne'
    have hI_ne : I ≠ 0 := hI_pos.ne'
    have h1ω_ne : 1 - ω ≠ 0 := h1ω_pos.ne'
    dsimp only [V₀, k]
    field_simp
  have hTotal : S + I + R + ∫ x in (0 : ℝ)..P, V x = N := by
    have hR₀ : reproRatio β γ ≠ 0 := by rw [reproRatio_def]; positivity
    have hδ : 1 + recoveryLossRatio γ α ≠ 0 := by rw [recoveryLossRatio_def]; positivity
    have h1ω_ne : 1 - ω ≠ 0 := h1ω_pos.ne'
    have hlam : scaledVaccRate ν β + z ≠ 0 := by rw [scaledVaccRate_def]; positivity
    rw [endemicQuad_eq_mul_balance hR₀ hδ h1ω_ne hlam] at hquad
    have hmul_pos : (scaledVaccRate ν β + z) / (1 + recoveryLossRatio γ α) ≠ 0 :=
      div_ne_zero hlam hδ
    have hbal : (z / reproRatio β γ) / (scaledVaccRate ν β + z) +
        (1 + recoveryLossRatio γ α) * z +
        scaledVaccRate ν β / (reproRatio β γ * (1 - ω) * (scaledVaccRate ν β + z)) = 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hquad).resolve_left hmul_pos)
    rw [reproRatio_def, scaledVaccRate_def, recoveryLossRatio_def] at hbal
    have hα_ne : α ≠ 0 := hα.ne'
    have hβ_ne : β ≠ 0 := hβ.ne'
    have hγ_ne : γ ≠ 0 := hγ.ne'
    have hN_ne : N ≠ 0 := hN.ne'
    have hden2 : ν * N + β * I ≠ 0 := by positivity
    have hlamz : ν / β + z ≠ 0 := by rw [← scaledVaccRate_def]; exact hlam
    calc S + I + R + ∫ x in (0 : ℝ)..P, V x
        = N * ((z / (β / γ)) / (ν / β + z) + (1 + γ / α) * z +
            (ν / β) / ((β / γ) * (1 - ω) * (ν / β + z))) := by
          rw [hInt_V]
          dsimp only [S, I, R]
          field_simp
          ring
      _ = N * 1 := by rw [hbal]
      _ = N := mul_one N
  have hEq : IsSIRSVPDEEquilibrium α β γ ν N P (fun _ ↦ ω) S I R V := by
    rw [isSIRSVPDEEquilibrium_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hN_ne : N ≠ 0 := hN.ne'
      have hα_ne : α ≠ 0 := hα.ne'
      have hden_ne : β * I + ν * N ≠ 0 := hden_pos.ne'
      dsimp only [S, R]
      field_simp
      ring
    · rw [intervalIntegral.integral_const_mul, hInt_V]
      have hβ_ne : β ≠ 0 := hβ.ne'
      have hN_ne : N ≠ 0 := hN.ne'
      have h1ω_ne : 1 - ω ≠ 0 := h1ω_pos.ne'
      have hden2 : ν * N + β * I ≠ 0 := by positivity
      dsimp only [S]
      field_simp
      ring
    · have hα_ne : α ≠ 0 := hα.ne'
      dsimp only [R]
      field_simp
      ring
    · have hcont : ContinuousOn (fun x ↦ V₀ * Real.exp (-k * x)) (Set.Icc 0 P) :=
        Continuous.continuousOn (by fun_prop)
      exact hcont.congr fun x hx ↦ hV_on_Icc x hx
    · intro x hx
      have hlin : HasDerivAt (fun y : ℝ ↦ V₀ * Real.exp (-k * y))
          (V₀ * (Real.exp (-k * x) * (-k * 1))) x :=
        (((hasDerivAt_id x).const_mul (-k)).exp).const_mul V₀
      have hV_ev : V =ᶠ[𝓝 x] fun y ↦ V₀ * Real.exp (-k * y) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        exact hV_on_Icc y (Set.Ioo_subset_Icc_self hy)
      have hV_deriv : HasDerivAt V (V₀ * (Real.exp (-k * x) * (-k * 1))) x :=
        hlin.congr_of_eventuallyEq hV_ev
      convert hV_deriv using 1
      rw [hV_on_Icc x (Set.Ioo_subset_Icc_self hx)]
      dsimp only [k]
      ring
    · have h0_mem : (0 : ℝ) ∈ Set.Icc 0 P := ⟨le_refl 0, hP.le⟩
      have hP_mem : P ∈ Set.Icc 0 P := ⟨hP.le, le_refl P⟩
      rw [hV_on_Icc 0 h0_mem, hV_on_Icc P hP_mem]
      simp only [mul_zero, Real.exp_zero, mul_one]
      have harg : Real.exp (-k * P) = E := by
        dsimp only [E, k]
        congr 1
        ring
      rw [harg]
      have hfactor_ne : 1 - E ≠ 0 := hfactor_pos.ne'
      have hden2 : ν * N + β * I ≠ 0 := by positivity
      dsimp only [V₀, S]
      field_simp
      ring
    · intro x hx
      exact ite_eq_right_iff.mpr fun hle ↦ absurd hx (not_lt_of_ge hle)
  exact ⟨S, I, R, V, rfl, hEq, hS_pos, hI_pos, hR_pos, hV_pos, hTotal⟩

end Papers.arxiv_2501_17305
