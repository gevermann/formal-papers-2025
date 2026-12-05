module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shumon Koga, Miroslav Krstic, "Safe
   Stabilization of the Stefan Problem with a High-Order Moving Boundary Dynamics by PDE
   Backstepping", arXiv:2510.06571, https://arxiv.org/abs/2510.06571v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06571.Defs
public import Papers.arxiv_2510_06571.MovingDomainCalculus

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Lemma 1 (`lem1`): A Priori Parabolic Minimum Principle and Interface Velocity Lower Bound

Formalizes **Lemma 1 (`lem1`)** of Section II (`ProblemStatement.tex`, Eqs. (7)–(10)) in Koga and
Krstic (`arXiv:2510.06571`), in both finite-horizon $[0, \tau]$ form (used in the contradiction
barrier argument for Proposition 1) and global $[0, \infty)$ form:

- `ClassicalStefanSol.temp_ge_meltingTemp_on` / `ClassicalStefanSol.temp_ge_meltingTemp`:
  $T(x, t) \ge T_{\mathrm{m}}$ throughout the liquid phase $x \in [0, s(t)]$ (Eq. (7)).
- `ClassicalStefanSol.spaceDeriv_interface_nonpos_on` /
  `ClassicalStefanSol.spaceDeriv_interface_nonpos`: $T_x(s(t), t) \le 0$ at the moving interface.
- `ClassicalStefanSol.interfaceVel_ge_exp_on` / `ClassicalStefanSol.interfaceVel_ge_exp`:
  Grönwall lower bound $\dot{s}(t) \ge v_0 e^{-t / \varepsilon}$.
- `ClassicalStefanSol.interfaceVel_nonneg_on` / `ClassicalStefanSol.interfaceVel_nonneg`:
  $\dot{s}(t) \ge 0$ (Eq. (10)).
- `ClassicalStefanSol.lemma1`: bundled global statement combining (7) and (10).
-/

@[expose] public section

namespace Papers.arxiv_2510_06571

open Set Filter Topology

/-! ### 1. Finite-Horizon Version of Lemma 1 on $[0, \tau]$ -/

/-- Finite-horizon **Lemma 1**, part 1 (Eq. (7)): if $q_{\mathrm{c}}(t) \ge 0$ on $(0, \tau]$,
then $T(x, t) \ge T_{\mathrm{m}}$ for all $t \in [0, \tau]$ and $x \in [0, s(t)]$. -/
theorem ClassicalStefanSol.temp_ge_meltingTemp_on {p : StefanSecondOrderParams}
    {cfg : StefanInitialConfig} {qc : ℝ → ℝ}
    (hinit : IsAdmissibleStefanInitial p cfg) {τ : ℝ} (hτ : 0 ≤ τ)
    (hqc : ∀ t ∈ Ioc 0 τ, 0 ≤ qc t)
    (sol : ClassicalStefanSol p cfg qc) {t : ℝ} (ht : t ∈ Icc 0 τ)
    {x : ℝ} (hx : x ∈ Icc 0 (sol.s t)) :
    p.T_m ≤ sol.T x t := by
  have hw := weak_min_principle_moving_domain p.hα p.hk hτ
    (fun r hr ↦ sol.hs_pos r hr.1)
    (fun r hr ↦ (sol.hs_deriv_Ici r hr.1).continuousWithinAt.mono fun _ h ↦ h.1)
    (sol.hT_cont.mono fun q hq ↦ ⟨hq.1.1, hq.2⟩)
    (sol.hTx_cont.mono fun q hq ↦ ⟨hq.1.1, hq.2⟩)
    (fun r hr y hy ↦ sol.hT_dx_Icc r hr.1 y hy)
    (fun r hr y hy ↦ sol.hTx_dx r hr.1 y hy)
    (fun r hr y hy ↦ sol.hT_dt r hr.1 y hy)
    (fun r hr y hy ↦ sol.hpde r hr.1 y hy)
    (fun r hr ↦ sol.hbc_left r hr.1)
    hqc
    (fun r hr ↦ sol.hbc_right r hr.1)
    (fun y hy ↦ by rw [sol.hic_T y (sol.hic_s ▸ hy)]; exact hinit.2.2.2.1 y (sol.hic_s ▸ hy))
  exact hw.1 t ht x hx

/-- Finite-horizon **Lemma 1**, part 2: if $q_{\mathrm{c}}(t) \ge 0$ on $(0, \tau]$, then
$T_x(s(t), t) \le 0$ for all $t \in [0, \tau]$. -/
theorem ClassicalStefanSol.spaceDeriv_interface_nonpos_on {p : StefanSecondOrderParams}
    {cfg : StefanInitialConfig} {qc : ℝ → ℝ}
    (hinit : IsAdmissibleStefanInitial p cfg) {τ : ℝ} (hτ : 0 ≤ τ)
    (hqc : ∀ t ∈ Ioc 0 τ, 0 ≤ qc t)
    (sol : ClassicalStefanSol p cfg qc) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    sol.Tx (sol.s t) t ≤ 0 := by
  have hst := sol.hs_pos t ht.1
  exact derivWithin_nonpos_of_min_right hst
    (fun x hx ↦ by rw [sol.hbc_right t ht.1]; exact sol.temp_ge_meltingTemp_on hinit hτ hqc ht hx)
    (sol.hT_dx_Icc t ht.1 (sol.s t) ⟨hst.le, le_rfl⟩)

/-- Finite-horizon **Lemma 1**, part 3: if $q_{\mathrm{c}}(t) \ge 0$ on $(0, \tau]$, then
$\dot{s}(t) \ge v_0 e^{-t / \varepsilon}$ for all $t \in [0, \tau]$. -/
theorem ClassicalStefanSol.interfaceVel_ge_exp_on {p : StefanSecondOrderParams}
    {cfg : StefanInitialConfig} {qc : ℝ → ℝ}
    (hinit : IsAdmissibleStefanInitial p cfg) {τ : ℝ} (hτ : 0 ≤ τ)
    (hqc : ∀ t ∈ Ioc 0 τ, 0 ≤ qc t)
    (sol : ClassicalStefanSol p cfg qc) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    cfg.v₀ * Real.exp (-t / p.ε) ≤ sol.sDot t := by
  let g : ℝ → ℝ := fun r ↦ Real.exp (r / p.ε) * sol.sDot r
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_id.div_const p.ε)).continuousOn.mul
      (fun r hr ↦ (sol.hsDot_deriv_Ici r hr.1).continuousWithinAt.mono fun _ h ↦ h.1)
  have hd_exp_fn : ∀ r : ℝ,
      HasDerivAt (fun u : ℝ ↦ Real.exp (u / p.ε)) (p.ε⁻¹ * Real.exp (r / p.ε)) r := fun r ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ u / p.ε) p.ε⁻¹ r := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id r).mul_const p.ε⁻¹
    exact h1.exp.congr_deriv (mul_comm _ _)
  have hg_deriv : ∀ r ∈ Ioo 0 t, 0 ≤ deriv g r := fun r hr ↦ by
    have hd_g : HasDerivAt g
        (Real.exp (r / p.ε) * (p.ε⁻¹ * (p.ε * sol.sDDot r + sol.sDot r))) r := by
      refine ((hd_exp_fn r).mul (sol.hsDot_deriv r hr.1)).congr_deriv ?_
      have hne : p.ε ≠ 0 := p.hε.ne'
      field_simp [hne]; ring
    rw [hd_g.deriv]
    have hode := sol.hode r hr.1
    have hTx := sol.spaceDeriv_interface_nonpos_on hinit hτ hqc
      ⟨hr.1.le, hr.2.le.trans ht.2⟩
    have hpos_ode : 0 ≤ p.ε * sol.sDDot r + sol.sDot r := by nlinarith [p.hβ]
    positivity [p.hε]
  have hmono : MonotoneOn g (Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hg_cont
      (fun r hr ↦ by
        rw [interior_Icc] at hr
        exact ((hd_exp_fn r).mul
          (sol.hsDot_deriv r hr.1)).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        rw [interior_Icc] at hr
        exact hg_deriv r hr)
  have h0t := hmono ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
  dsimp [g] at h0t
  rw [zero_div, Real.exp_zero, one_mul, sol.hic_sDot] at h0t
  have hmul := mul_le_mul_of_nonneg_left h0t (Real.exp_pos (-t / p.ε)).le
  have hexp_id : Real.exp (-t / p.ε) * (Real.exp (t / p.ε) * sol.sDot t) = sol.sDot t := by
    rw [← mul_assoc, ← Real.exp_add]
    have hsum : -t / p.ε + t / p.ε = 0 := by ring
    rw [hsum, Real.exp_zero, one_mul]
  linarith

/-- Finite-horizon **Lemma 1**, part 4 (Eq. (10)): under Assumptions 1–2 and
$q_{\mathrm{c}}(t) \ge 0$ on $(0, \tau]$, $\dot{s}(t) \ge 0$ for all $t \in [0, \tau]$. -/
theorem ClassicalStefanSol.interfaceVel_nonneg_on {p : StefanSecondOrderParams}
    {cfg : StefanInitialConfig} {qc : ℝ → ℝ}
    (hinit : IsAdmissibleStefanInitial p cfg) (hv₀ : IsNonnegInitialVelocity cfg)
    {τ : ℝ} (hτ : 0 ≤ τ) (hqc : ∀ t ∈ Ioc 0 τ, 0 ≤ qc t)
    (sol : ClassicalStefanSol p cfg qc) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    0 ≤ sol.sDot t :=
  (mul_nonneg hv₀ (Real.exp_pos _).le).trans
    (sol.interfaceVel_ge_exp_on hinit hτ hqc ht)

/-! ### 2. Global Version of Lemma 1 (`lem1`) on $[0, \infty)$ -/

/-- **Lemma 1 (`lem1`, part 1 — Eq. (7))**: Under Assumptions 1–2, if $q_{\mathrm{c}}(t) \ge 0$
for all $t \ge 0$, then $T(x, t) \ge T_{\mathrm{m}}$ for all $t \ge 0$ and $x \in [0, s(t)]$. -/
theorem ClassicalStefanSol.temp_ge_meltingTemp {p : StefanSecondOrderParams}
    {cfg : StefanInitialConfig} {qc : ℝ → ℝ}
    (hinit : IsAdmissibleStefanInitial p cfg) (hqc : ∀ t ≥ 0, 0 ≤ qc t)
    (sol : ClassicalStefanSol p cfg qc) {t : ℝ} (ht : 0 ≤ t) {x : ℝ} (hx : x ∈ Icc 0 (sol.s t)) :
    p.T_m ≤ sol.T x t :=
  sol.temp_ge_meltingTemp_on hinit ht (fun r hr ↦ hqc r hr.1.le) ⟨ht, le_rfl⟩ hx

/-- **Lemma 1 (`lem1`, part 2)**: Under Assumption 1 and $q_{\mathrm{c}}(t) \ge 0$, the interface
spatial derivative satisfies $T_x(s(t), t) \le 0$ for all $t \ge 0$. -/
theorem ClassicalStefanSol.spaceDeriv_interface_nonpos {p : StefanSecondOrderParams}
    {cfg : StefanInitialConfig} {qc : ℝ → ℝ}
    (hinit : IsAdmissibleStefanInitial p cfg) (hqc : ∀ t ≥ 0, 0 ≤ qc t)
    (sol : ClassicalStefanSol p cfg qc) {t : ℝ} (ht : 0 ≤ t) :
    sol.Tx (sol.s t) t ≤ 0 :=
  sol.spaceDeriv_interface_nonpos_on hinit ht (fun r hr ↦ hqc r hr.1.le) ⟨ht, le_rfl⟩

/-- **Lemma 1 (`lem1`, part 3)**: Grönwall lower bound $\dot{s}(t) \ge v_0 e^{-t / \varepsilon}$
for all $t \ge 0$ (`ProblemStatement.tex`, p. 2). -/
theorem ClassicalStefanSol.interfaceVel_ge_exp {p : StefanSecondOrderParams}
    {cfg : StefanInitialConfig} {qc : ℝ → ℝ}
    (hinit : IsAdmissibleStefanInitial p cfg) (hqc : ∀ t ≥ 0, 0 ≤ qc t)
    (sol : ClassicalStefanSol p cfg qc) {t : ℝ} (ht : 0 ≤ t) :
    cfg.v₀ * Real.exp (-t / p.ε) ≤ sol.sDot t :=
  sol.interfaceVel_ge_exp_on hinit ht (fun r hr ↦ hqc r hr.1.le) ⟨ht, le_rfl⟩

/-- **Lemma 1 (`lem1`, part 4 — Eq. (10))**: Under Assumptions 1–2 and $q_{\mathrm{c}}(t) \ge 0$,
$\dot{s}(t) \ge 0$ for all $t \ge 0$. -/
theorem ClassicalStefanSol.interfaceVel_nonneg {p : StefanSecondOrderParams}
    {cfg : StefanInitialConfig} {qc : ℝ → ℝ}
    (hinit : IsAdmissibleStefanInitial p cfg) (hv₀ : IsNonnegInitialVelocity cfg)
    (hqc : ∀ t ≥ 0, 0 ≤ qc t) (sol : ClassicalStefanSol p cfg qc) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ sol.sDot t :=
  (mul_nonneg hv₀ (Real.exp_pos _).le).trans (sol.interfaceVel_ge_exp hinit hqc ht)

/-- **Lemma 1 (`lem1`)**: Under Assumptions 1–2 (`ass:initial`–`ass:CBFinitial`), if
$q_{\mathrm{c}}(t) \ge 0$ for all $t \ge 0$ (Eq. (9)), then any classical solution of the Stefan
problem (1)–(6) satisfies $T(x, t) \ge T_{\mathrm{m}}$ (Eq. (7)) and $\dot{s}(t) \ge 0$
(Eq. (10)) for all $t \ge 0$. -/
theorem ClassicalStefanSol.lemma1 {p : StefanSecondOrderParams}
    {cfg : StefanInitialConfig} {qc : ℝ → ℝ}
    (hinit : IsAdmissibleStefanInitial p cfg) (hv₀ : IsNonnegInitialVelocity cfg)
    (hqc : ∀ t ≥ 0, 0 ≤ qc t) (sol : ClassicalStefanSol p cfg qc) :
    (∀ t ≥ 0, ∀ x ∈ Icc 0 (sol.s t), p.T_m ≤ sol.T x t) ∧
      (∀ t ≥ 0, 0 ≤ sol.sDot t) :=
  ⟨fun _ ht _ hx ↦ sol.temp_ge_meltingTemp hinit hqc ht hx,
   fun _ ht ↦ sol.interfaceVel_nonneg hinit hv₀ hqc ht⟩

end Papers.arxiv_2510_06571
