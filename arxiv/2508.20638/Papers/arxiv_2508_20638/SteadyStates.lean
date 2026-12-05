module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ernesto Pimentel-García, Lucas O. Müller, Carlos Parés, "High-order fully well-balanced numerical
methods for one-dimensional blood flow with discontinuous properties, friction and gravity",
arXiv:2508.20638 (v1), https://arxiv.org/abs/2508.20638. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2508_20638.Model
public import Papers.arxiv_2508_20638.Hyperbolicity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Admissible Contact Discontinuities, Nondimensional Form, and Stationary Solutions

Formalization of Subsections 2.1, 2.2, and 2.3 (`\label{dcadm}`–`\label{Gamma}`) of Ernesto
Pimentel-García, Lucas O. Müller, and Carlos Parés, *High-order fully well-balanced numerical
methods for one-dimensional blood flow with discontinuous properties, friction and gravity*
(`arXiv:2508.20638v1`), in Lean with standard axioms.

## Main declarations

- **Contact discontinuities & Bernoulli total energy**: `totalEnergy`, `totalEnergy_def`,
  `IsAdmissibleContactJump`, `isAdmissibleContactJump_iff`, `IsLiteralDcadmJump`,
  `isLiteralDcadmJump_iff`, `literalDcadmJump_vein_counterexample`.
- **Nondimensional form**: `shapiroNumber`, `shapiroNumber_def`, `dimlessFriction`,
  `dimlessFriction_def`, `dimlessGravity`, `dimlessGravity_def`, `nondimensional_system_iff`.
- **Stationary ODE reduction & frictionless/gravity-free invariants**: `stationarySlopeG`,
  `stationarySlopeG_def`, `stationary_solutions_iff_extended`,
  `stationary_extended_iff_scalar_ode`, `stationary_solutions_iff_scalar_ode`,
  `hasDerivAt_totalEnergy_comp`, `hasDerivAt_totalEnergy_stationary`,
  `mul_deriv_totalEnergy_stationary`, `hasDerivAt_totalEnergy_of_stationary`,
  `mul_deriv_totalEnergy_of_stationary`, `stationary_noFriction_noGravity_const`,
  `stationary_noFriction_noGravity_piecewise_const`.

## Source correspondence

- `arXiv:2508.20638v1`, Section 2, Subsections 2.1–2.3: `\label{dcadm}`, `\label{ndform}`,
  `\label{stationary_solutions}`–`\label{ssnofriction}`, and `\label{Gamma}`.
-/

public section

namespace Papers.arxiv_2508_20638

open Real Matrix

/-! ### 1. Admissible Contact Discontinuities and Bernoulli Total Energy -/

/-- Bernoulli total energy `Γ(W) = (ρ / 2) * (q / A) ^ 2 + K * φ(A / A₀) + pₑ` (`\eqref{Gamma}`). -/
noncomputable def totalEnergy (m n ρ : ℝ) (W : Fin 5 → ℝ) : ℝ :=
  ρ / 2 * (W 1 / W 0) ^ 2 + W 2 * tubeLaw m n (W 0 / W 3) + W 4

theorem totalEnergy_def (m n ρ : ℝ) (W : Fin 5 → ℝ) :
    totalEnergy m n ρ W = ρ / 2 * (W 1 / W 0) ^ 2 + W 2 * tubeLaw m n (W 0 / W 3) + W 4 := by
  unfold totalEnergy; rfl

private lemma totalEnergy_eq_internalPressure (m n ρ : ℝ) (W : Fin 5 → ℝ) :
    totalEnergy m n ρ W =
      ρ / 2 * (W 1 / W 0) ^ 2 + internalPressure m n (W 0) (W 2) (W 3) (W 4) := by
  rw [totalEnergy_def, internalPressure_def, add_assoc]

/-- Admissible contact discontinuity jump condition across a jump in `σ = ![K, A₀, pₑ]`:
mass flux `q`, Bernoulli total energy `Γ(W)`, and flow regime are preserved (`q_l = q_r`,
`Γ(W_l) = Γ(W_r)`, and `IsSameRegime`). -/
noncomputable def IsAdmissibleContactJump (m n ρ : ℝ) (Wl Wr : Fin 5 → ℝ) : Prop :=
  Wl 1 = Wr 1 ∧ totalEnergy m n ρ Wl = totalEnergy m n ρ Wr ∧ IsSameRegime m n ρ Wl Wr

@[simp, grind =] theorem isAdmissibleContactJump_iff (m n ρ : ℝ) (Wl Wr : Fin 5 → ℝ) :
    IsAdmissibleContactJump m n ρ Wl Wr ↔
      Wl 1 = Wr 1 ∧ totalEnergy m n ρ Wl = totalEnergy m n ρ Wr ∧
        IsSameRegime m n ρ Wl Wr := Iff.rfl

/-- Literal jump condition printed in `\eqref{dcadm}`, which writes `K_l` instead of `K_r` in
the right-hand pressure term. -/
noncomputable def IsLiteralDcadmJump (m n ρ : ℝ) (Wl Wr : Fin 5 → ℝ) : Prop :=
  Wl 1 = Wr 1 ∧
    ρ / 2 * (Wl 1 / Wl 0) ^ 2 + Wl 2 * tubeLaw m n (Wl 0 / Wl 3) + Wl 4 =
      ρ / 2 * (Wr 1 / Wr 0) ^ 2 + Wl 2 * tubeLaw m n (Wr 0 / Wr 3) + Wr 4

@[simp, grind =] theorem isLiteralDcadmJump_iff (m n ρ : ℝ) (Wl Wr : Fin 5 → ℝ) :
    IsLiteralDcadmJump m n ρ Wl Wr ↔
      Wl 1 = Wr 1 ∧
        ρ / 2 * (Wl 1 / Wl 0) ^ 2 + Wl 2 * tubeLaw m n (Wl 0 / Wl 3) + Wl 4 =
          ρ / 2 * (Wr 1 / Wr 0) ^ 2 + Wl 2 * tubeLaw m n (Wr 0 / Wr 3) + Wr 4 := Iff.rfl

/-- Vein counterexample (`m = 10`, `n = -3 / 2`, `ρ = 1050`, `K_l = 100`, `K_r = 98`) showing
that `IsLiteralDcadmJump` violates total energy conservation `Γ(W_l) = Γ(W_r)`. -/
theorem literalDcadmJump_vein_counterexample :
    let Wl : Fin 5 → ℝ := ![2, 0, 100, 1, 0]
    let Wr : Fin 5 → ℝ := ![2, 0, 98, 1, 0]
    IsPhysicalState Wl ∧ IsPhysicalState Wr ∧ IsSameRegime 10 (-3 / 2) 1050 Wl Wr ∧
      IsLiteralDcadmJump 10 (-3 / 2) 1050 Wl Wr ∧
      totalEnergy 10 (-3 / 2) 1050 Wl ≠ totalEnergy 10 (-3 / 2) 1050 Wr := by
  intro Wl Wr
  have hpl : IsPhysicalState Wl := by simp [Wl, isPhysicalState_iff]
  have hpr : IsPhysicalState Wr := by simp [Wr, isPhysicalState_iff]
  have hcl := waveSpeed_pos (m := 10) (n := -3 / 2) (ρ := 1050) (by norm_num) (by norm_num)
    (by norm_num) hpl
  have hcr := waveSpeed_pos (m := 10) (n := -3 / 2) (ρ := 1050) (by norm_num) (by norm_num)
    (by norm_num) hpr
  have hphi : 0 < tubeLaw 10 (-3 / 2) 2 := by
    rw [tubeLaw_def, sub_pos]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by norm_num)
  refine ⟨hpl, hpr, ?_, ?_, ?_⟩
  · rw [isSameRegime_iff]
    exact Or.inl ⟨by simpa [Wl, isSubcritical_iff] using hcl,
      by simpa [Wr, isSubcritical_iff] using hcr⟩
  · simp [isLiteralDcadmJump_iff, Wl, Wr]
  · simp only [totalEnergy_def, Wl, Wr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num; linarith

/-! ### 2. Nondimensional Form (`\eqref{ndform}`) -/

/-- Reference Shapiro number `S̄_h = Ū / sqrt(K̄ / ρ)` (`\eqref{ndform}`). -/
noncomputable def shapiroNumber (ρ Kbar Ubar : ℝ) : ℝ :=
  Ubar / Real.sqrt (Kbar / ρ)

theorem shapiroNumber_def (ρ Kbar Ubar : ℝ) :
    shapiroNumber ρ Kbar Ubar = Ubar / Real.sqrt (Kbar / ρ) := by
  unfold shapiroNumber; rfl

/-- Dimensionless friction parameter `μ̄ = γ * π * μ * T̄ / (ρ * Ā)` (`\eqref{ndform}`). -/
noncomputable def dimlessFriction (ρ γ μ Abar Tbar : ℝ) : ℝ :=
  γ * Real.pi * μ * Tbar / (ρ * Abar)

theorem dimlessFriction_def (ρ γ μ Abar Tbar : ℝ) :
    dimlessFriction ρ γ μ Abar Tbar = γ * Real.pi * μ * Tbar / (ρ * Abar) := by
  unfold dimlessFriction; rfl

/-- Dimensionless gravity parameter `β̄ = ḡ * T̄ / Ū` (`\eqref{ndform}`). -/
noncomputable def dimlessGravity (Ubar gbar Tbar : ℝ) : ℝ :=
  gbar * Tbar / Ubar

theorem dimlessGravity_def (Ubar gbar Tbar : ℝ) :
    dimlessGravity Ubar gbar Tbar = gbar * Tbar / Ubar := by
  unfold dimlessGravity; rfl

private lemma shapiroNumber_sq_inv {ρ Kbar Ubar : ℝ} (hρ : 0 < ρ) (hKbar : 0 < Kbar) :
    shapiroNumber ρ Kbar Ubar ^ (-2 : ℤ) = Kbar / (ρ * Ubar ^ 2) := by
  rw [shapiroNumber_def, _root_.zpow_neg, zpow_ofNat, div_pow, Real.sq_sqrt (div_pos hKbar hρ).le]
  field_simp [hρ.ne', hKbar.ne']

private lemma hasDerivAt_rescaled {f g : ℝ → ℝ} {c L x' g' : ℝ} (hL : L ≠ 0)
    (hrel : ∀ s', f (L * s') = c * g s') (hg : HasDerivAt g g' x') :
    HasDerivAt f (c * (g' * (1 / L))) (L * x') := by
  have hfn : f = fun s ↦ c * g (s / L) := by
    ext s; simpa [mul_div_cancel₀ _ hL] using hrel (s / L)
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / L) (1 / L) (L * x') :=
    (hasDerivAt_id (L * x')).div_const L
  have hg' : HasDerivAt g g' ((fun s : ℝ ↦ s / L) (L * x')) := by
    simpa [mul_div_cancel_left₀ _ hL] using hg
  rw [hfn]
  simpa [Function.comp_def] using (hg'.comp (L * x') hdiv).const_mul c

/-- Pointwise equivalence between the dimensional PDE system `\eqref{eq:model}` at
`(L̄ * x', T̄ * t')` and its nondimensional form `\eqref{ndform}` at `(x', t')` with
`Ū = L̄ / T̄`. -/
theorem nondimensional_system_iff {m n ρ γ μ Lbar Tbar Abar Kbar gbar x' t' : ℝ}
    {A q : ℝ → ℝ → ℝ} {K A₀ pₑ g : ℝ → ℝ}
    {A' q' : ℝ → ℝ → ℝ} {K' A₀' pₑ' g' : ℝ → ℝ}
    {A't A'x q't q'x K'x A₀'x pₑ'x : ℝ}
    (hρ : 0 < ρ) (hL : 0 < Lbar) (hT : 0 < Tbar)
    (hAbar : 0 < Abar) (hKbar : 0 < Kbar)
    (hA_rel : ∀ s' τ', A (Lbar * s') (Tbar * τ') = Abar * A' s' τ')
    (hq_rel : ∀ s' τ', q (Lbar * s') (Tbar * τ') = Abar * (Lbar / Tbar) * q' s' τ')
    (hK_rel : ∀ s', K (Lbar * s') = Kbar * K' s')
    (hA₀_rel : ∀ s', A₀ (Lbar * s') = Abar * A₀' s')
    (hpₑ_rel : ∀ s', pₑ (Lbar * s') = ρ * (Lbar / Tbar) ^ 2 * pₑ' s')
    (hg_rel : ∀ s', g (Lbar * s') = gbar * g' s')
    (hA'_pos : 0 < A' x' t') (hA₀'_pos : 0 < A₀' x')
    (hA't : HasDerivAt (fun τ' ↦ A' x' τ') A't t')
    (hA'x : HasDerivAt (fun s' ↦ A' s' t') A'x x')
    (hq't : HasDerivAt (fun τ' ↦ q' x' τ') q't t')
    (hq'x : HasDerivAt (fun s' ↦ q' s' t') q'x x')
    (hK'x : HasDerivAt K' K'x x')
    (hA₀'x : HasDerivAt A₀' A₀'x x')
    (hpₑ'x : HasDerivAt pₑ' pₑ'x x') :
    let x := Lbar * x'
    let t := Tbar * t'
    let Ubar := Lbar / Tbar
    (deriv (fun τ ↦ A x τ) t + deriv (fun s ↦ q s t) x = 0 ∧
      deriv (fun τ ↦ q x τ) t + deriv (fun s ↦ q s t ^ 2 / A s t) x +
        A x t / ρ * deriv (fun s ↦ internalPressure m n (A s t) (K s) (A₀ s) (pₑ s)) x =
          -frictionForce γ μ (A x t) (q x t) / ρ + g x * A x t)
    ↔
    (deriv (fun τ' ↦ A' x' τ') t' + deriv (fun s' ↦ q' s' t') x' = 0 ∧
      deriv (fun τ' ↦ q' x' τ') t' + deriv (fun s' ↦ q' s' t' ^ 2 / A' s' t') x' +
        shapiroNumber ρ Kbar Ubar ^ (-2 : ℤ) * A' x' t' *
          deriv (fun s' ↦ K' s' * tubeLaw m n (A' s' t' / A₀' s')) x' +
        A' x' t' * deriv pₑ' x' =
          -dimlessFriction ρ γ μ Abar Tbar * (q' x' t' / A' x' t') +
            dimlessGravity Ubar gbar Tbar * g' x' * A' x' t') := by
  intro x t Ubar
  have hUbar : 0 < Ubar := div_pos hL hT
  have hAt := hasDerivAt_rescaled hT.ne' (hA_rel x') hA't
  have hAx := hasDerivAt_rescaled (f := fun s ↦ A s t) hL.ne' (fun s' ↦ hA_rel s' t') hA'x
  have hqt := hasDerivAt_rescaled hT.ne' (hq_rel x') hq't
  have hqx := hasDerivAt_rescaled (f := fun s ↦ q s t) hL.ne' (fun s' ↦ hq_rel s' t') hq'x
  have hKx := hasDerivAt_rescaled hL.ne' hK_rel hK'x
  have hA₀x := hasDerivAt_rescaled hL.ne' hA₀_rel hA₀'x
  have hpₑx := hasDerivAt_rescaled hL.ne' hpₑ_rel hpₑ'x
  have hAxt_val : A x t = Abar * A' x' t' := hA_rel x' t'
  have hqxt_val : q x t = Abar * Ubar * q' x' t' := hq_rel x' t'
  have hKx_val : K x = Kbar * K' x' := hK_rel x'
  have hA₀x_val : A₀ x = Abar * A₀' x' := hA₀_rel x'
  have hgx_val : g x = gbar * g' x' := hg_rel x'
  have hAxt_pos : 0 < A x t := hAxt_val ▸ mul_pos hAbar hA'_pos
  have hA₀x_pos : 0 < A₀ x := hA₀x_val ▸ mul_pos hAbar hA₀'_pos
  have hq2 := (hasDerivAt_sq_div hAx hqx hAxt_pos.ne').deriv
  have hq'2 := (hasDerivAt_sq_div hA'x hq'x hA'_pos.ne').deriv
  have hp := (hasDerivAt_internalPressure_comp (m := m) (n := n)
    hAx hKx hA₀x hpₑx hAxt_pos hA₀x_pos).deriv
  have hp' := (hasDerivAt_internalPressure_comp (m := m) (n := n)
    hA'x hK'x hA₀'x (hasDerivAt_const x' (0 : ℝ)) hA'_pos hA₀'_pos).deriv
  have hp'_simp : deriv (fun s' ↦ K' s' * tubeLaw m n (A' s' t' / A₀' s')) x' =
      K'x * tubeLaw m n (A' x' t' / A₀' x') +
        K' x' * tubeLawDeriv m n (A' x' t' / A₀' x') *
          (A'x / A₀' x' - A' x' t' / A₀' x' ^ 2 * A₀'x) := by
    have hfun : (fun s' ↦ K' s' * tubeLaw m n (A' s' t' / A₀' s')) =
        fun s' ↦ internalPressure m n (A' s' t') (K' s') (A₀' s') 0 := by
      ext s'; simp [internalPressure_def]
    rw [hfun, hp', add_zero]
  change deriv (A x) t + deriv (fun s ↦ q s t) x = 0 ∧
      deriv (q x) t + deriv (fun s ↦ q s t ^ 2 / A s t) x +
        A x t / ρ * deriv (fun s ↦ internalPressure m n (A s t) (K s) (A₀ s) (pₑ s)) x =
          -frictionForce γ μ (A x t) (q x t) / ρ + g x * A x t
    ↔ _
  rw [hAt.deriv, hqx.deriv, hqt.deriv, hq2, hp, hA't.deriv, hq'x.deriv, hq't.deriv, hq'2,
    hp'_simp, hpₑ'x.deriv, hAxt_val, hqxt_val, hKx_val, hA₀x_val, hgx_val,
    frictionForce_def, shapiroNumber_sq_inv hρ hKbar, dimlessFriction_def, dimlessGravity_def]
  have hratio : Abar * A' x' t' / (Abar * A₀' x') = A' x' t' / A₀' x' :=
    mul_div_mul_left _ _ hAbar.ne'
  rw [hratio]
  have hc1 : Abar / Tbar ≠ 0 := div_ne_zero hAbar.ne' hT.ne'
  have hc2 : Abar * Ubar / Tbar ≠ 0 := div_ne_zero (mul_ne_zero hAbar.ne' hUbar.ne') hT.ne'
  constructor <;> rintro ⟨h0, h1⟩ <;> refine ⟨?_, ?_⟩
  · have h0' : Abar / Tbar * (A't + q'x) = 0 := by
      convert h0 using 1; field_simp [hL.ne', hT.ne']
    exact (mul_eq_zero.mp h0').resolve_left hc1
  · have h1' : Abar * Ubar / Tbar *
        (q't + (-(q' x' t' / A' x' t') ^ 2 * A'x + 2 * (q' x' t' / A' x' t') * q'x) +
          Kbar / (ρ * Ubar ^ 2) * A' x' t' *
            (K'x * tubeLaw m n (A' x' t' / A₀' x') +
              K' x' * tubeLawDeriv m n (A' x' t' / A₀' x') *
                (A'x / A₀' x' - A' x' t' / A₀' x' ^ 2 * A₀'x)) +
          A' x' t' * pₑ'x) =
        Abar * Ubar / Tbar *
          (-(γ * Real.pi * μ * Tbar / (ρ * Abar)) * (q' x' t' / A' x' t') +
            gbar * Tbar / Ubar * g' x' * A' x' t') := by
      convert h1 using 1
      · simp only [Ubar]; field_simp [hρ.ne', hL.ne', hT.ne', hAbar.ne', hA'_pos.ne', hA₀'_pos.ne']
        ring
      · simp only [Ubar]; field_simp [hρ.ne', hL.ne', hT.ne', hAbar.ne', hA'_pos.ne']
    exact (mul_left_cancel₀ hc2 h1')
  · convert congrArg (fun z ↦ Abar / Tbar * z) h0 using 1
    · field_simp [hL.ne', hT.ne']
    · ring
  · convert congrArg (fun z ↦ Abar * Ubar / Tbar * z) h1 using 1
    · simp only [Ubar]; field_simp [hρ.ne', hL.ne', hT.ne', hAbar.ne', hA'_pos.ne', hA₀'_pos.ne']
      ring
    · simp only [Ubar]; field_simp [hρ.ne', hL.ne', hT.ne', hAbar.ne', hA'_pos.ne']

/-! ### 3. Stationary ODE Reduction and Frictionless/Gravity-Free Invariants -/

/-- Scalar ODE slope function `G(x, A)` for stationary cross-sectional area profiles. -/
noncomputable def stationarySlopeG (m n ρ γ μ : ℝ) (σ σ' : ℝ → Fin 3 → ℝ) (g : ℝ → ℝ)
    (q₀ x A : ℝ) : ℝ :=
  -(A * tubeLaw m n (A / σ x 1) * σ' x 0 -
      σ x 0 * (A / σ x 1) ^ 2 * tubeLawDeriv m n (A / σ x 1) * σ' x 1 +
      A * σ' x 2 + γ * Real.pi * μ * (q₀ / A) - ρ * g x * A) /
    (-ρ * (q₀ / A) ^ 2 + σ x 0 * (A / σ x 1) * tubeLawDeriv m n (A / σ x 1))

theorem stationarySlopeG_def (m n ρ γ μ : ℝ) (σ σ' : ℝ → Fin 3 → ℝ) (g : ℝ → ℝ)
    (q₀ x A : ℝ) :
    stationarySlopeG m n ρ γ μ σ σ' g q₀ x A =
      -(A * tubeLaw m n (A / σ x 1) * σ' x 0 -
          σ x 0 * (A / σ x 1) ^ 2 * tubeLawDeriv m n (A / σ x 1) * σ' x 1 +
          A * σ' x 2 + γ * Real.pi * μ * (q₀ / A) - ρ * g x * A) /
        (-ρ * (q₀ / A) ^ 2 + σ x 0 * (A / σ x 1) * tubeLawDeriv m n (A / σ x 1)) := by
  unfold stationarySlopeG; rfl

/-- Equivalence between `\eqref{stationary_solutions}` and `\eqref{stationary_solutions_extended}`
at non-critical physical states. -/
theorem stationary_solutions_iff_extended {m n ρ γ μ x : ℝ}
    {U : ℝ → Fin 2 → ℝ} {σ σ' : ℝ → Fin 3 → ℝ} {g : ℝ → ℝ} {U' : Fin 2 → ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ)
    (hU : HasDerivAt U U' x) (hσ : HasDerivAt σ (σ' x) x)
    (hphys : IsPhysicalState (extendState (U x) (σ x)))
    (hnc : ¬ IsCritical m n ρ (extendState (U x) (σ x))) :
    (deriv (fun s ↦ bloodFlowFlux m n ρ (extendState (U s) (σ s))) x +
        nonconsMatrix m n ρ (extendState (U x) (σ x)) *ᵥ σ' x =
      bloodFlowSource ρ γ μ (g x) (extendState (U x) (σ x)))
    ↔
    (U' = -(fluxJacobianU m n ρ (extendState (U x) (σ x)))⁻¹ *ᵥ
      ((nonconsMatrix m n ρ (extendState (U x) (σ x)) +
          fluxJacobianSigma m n ρ (extendState (U x) (σ x))) *ᵥ σ' x -
        bloodFlowSource ρ γ μ (g x) (extendState (U x) (σ x)))) := by
  have hm1 : m ≠ -1 := by linarith
  have hF := (hasDerivAt_bloodFlowFlux_comp (m := m) (n := n) (ρ := ρ) hm1
    hphys.1 hphys.2.2 hU hσ).deriv
  have hdet := (det_fluxJacobianU_ne_zero_iff_not_isCritical hm hn hρ hphys).mpr hnc
  have hunit := isUnit_iff_ne_zero.mpr hdet
  set J := fluxJacobianU m n ρ (extendState (U x) (σ x))
  set v := (nonconsMatrix m n ρ (extendState (U x) (σ x)) +
    fluxJacobianSigma m n ρ (extendState (U x) (σ x))) *ᵥ σ' x -
    bloodFlowSource ρ γ μ (g x) (extendState (U x) (σ x))
  have h1 : deriv (fun s ↦ bloodFlowFlux m n ρ (extendState (U s) (σ s))) x +
      nonconsMatrix m n ρ (extendState (U x) (σ x)) *ᵥ σ' x =
      bloodFlowSource ρ γ μ (g x) (extendState (U x) (σ x)) ↔ J *ᵥ U' = -v := by
    rw [hF]
    simp only [v, add_assoc, ← Matrix.add_mulVec, add_comm (fluxJacobianSigma _ _ _ _ *ᵥ _),
      neg_sub]
    constructor <;> intro heq
    · have := congrArg (· - ((nonconsMatrix m n ρ (extendState (U x) (σ x)) +
          fluxJacobianSigma m n ρ (extendState (U x) (σ x))) *ᵥ σ' x)) heq
      simpa [sub_eq_add_neg, add_assoc] using this
    · linear_combination heq
  rw [h1, Matrix.neg_mulVec]
  constructor
  · intro h; calc U' = (J⁻¹ * J) *ᵥ U' := by rw [Matrix.nonsing_inv_mul J hunit, Matrix.one_mulVec]
      _ = J⁻¹ *ᵥ (J *ᵥ U') := (Matrix.mulVec_mulVec _ _ _).symm
      _ = -(J⁻¹ *ᵥ v) := by rw [h, Matrix.mulVec_neg]
  · intro h; calc J *ᵥ U' = J *ᵥ -(J⁻¹ *ᵥ v) := by rw [h]
      _ = -(J *ᵥ (J⁻¹ *ᵥ v)) := Matrix.mulVec_neg _ _
      _ = -((J * J⁻¹) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = -v := by rw [Matrix.mul_nonsing_inv J hunit, Matrix.one_mulVec]

/-- Equivalence between `\eqref{stationary_solutions_extended}` and the scalar ODE system
`\eqref{stationary_solutions_extended_q}`–`\eqref{stationary_solutions_extended_A}` at `x`. -/
theorem stationary_extended_iff_scalar_ode {m n ρ γ μ x : ℝ}
    {U : ℝ → Fin 2 → ℝ} {σ σ' : ℝ → Fin 3 → ℝ} {g : ℝ → ℝ} {U' : Fin 2 → ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ)
    (hphys : IsPhysicalState (extendState (U x) (σ x)))
    (hnc : ¬ IsCritical m n ρ (extendState (U x) (σ x))) :
    (U' = -(fluxJacobianU m n ρ (extendState (U x) (σ x)))⁻¹ *ᵥ
      ((nonconsMatrix m n ρ (extendState (U x) (σ x)) +
          fluxJacobianSigma m n ρ (extendState (U x) (σ x))) *ᵥ σ' x -
        bloodFlowSource ρ γ μ (g x) (extendState (U x) (σ x))))
    ↔
    (U' 1 = 0 ∧ U' 0 = stationarySlopeG m n ρ γ μ σ σ' g (U x 1) x (U x 0)) := by
  have hm1 : m ≠ -1 := by linarith
  have hdet := (det_fluxJacobianU_ne_zero_iff_not_isCritical hm hn hρ hphys).mpr hnc
  set J := fluxJacobianU m n ρ (extendState (U x) (σ x))
  have hden_eq : -ρ * (U x 1 / U x 0) ^ 2 +
      σ x 0 * (U x 0 / σ x 1) * tubeLawDeriv m n (U x 0 / σ x 1) = -ρ * J.det := by
    rw [det_fluxJacobianU hm hn hρ hphys, waveSpeed_sq hm hn hρ hphys]
    simp only [extendState_zero, extendState_one, extendState_two, extendState_three]
    field_simp [hρ.ne']; ring
  have hden : -ρ * (U x 1 / U x 0) ^ 2 +
      σ x 0 * (U x 0 / σ x 1) * tubeLawDeriv m n (U x 0 / σ x 1) ≠ 0 := by
    rw [hden_eq]; exact mul_ne_zero (neg_ne_zero.mpr hρ.ne') hdet
  have hJ00 : J 0 0 = 0 := by
    simp [J, fluxJacobianU_zero_zero]
  have hJ01 : J 0 1 = 1 := by
    simp [J, fluxJacobianU_zero_one]
  have hJinv : J⁻¹ = J.det⁻¹ • J.adjugate := by rw [Matrix.inv_def, Ring.inverse_eq_inv]
  have hrel := tubePotentialPhi_add_tildePhi (n := n) hm1 (div_pos hphys.1 hphys.2.2)
  simp only [extendState_zero, extendState_three] at hrel
  set v := (nonconsMatrix m n ρ (extendState (U x) (σ x)) +
    fluxJacobianSigma m n ρ (extendState (U x) (σ x))) *ᵥ σ' x -
    bloodFlowSource ρ γ μ (g x) (extendState (U x) (σ x))
  have hv0 : v 0 = 0 := by simp [v, Matrix.mulVec, dotProduct]
  have hv1 : v 1 =
      (U x 0 * tubeLaw m n (U x 0 / σ x 1) * σ' x 0 -
        σ x 0 * (U x 0 / σ x 1) ^ 2 * tubeLawDeriv m n (U x 0 / σ x 1) * σ' x 1 +
        U x 0 * σ' x 2 + γ * Real.pi * μ * (U x 1 / U x 0) - ρ * g x * U x 0) / ρ := by
    simp only [v, Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.add_apply,
      nonconsMatrix_one_zero, fluxJacobianSigma_one_zero, nonconsMatrix_one_one,
      fluxJacobianSigma_one_one, nonconsMatrix_one_two, fluxJacobianSigma_one_two,
      bloodFlowSource_one, extendState_zero, extendState_one, extendState_two, extendState_three]
    have hterm0 : (σ x 1 / ρ * tubePotentialPhi m n (U x 0 / σ x 1) +
        σ x 1 / ρ * tubePotentialTildePhi m n (U x 0 / σ x 1)) * σ' x 0 =
        U x 0 / ρ * tubeLaw m n (U x 0 / σ x 1) * σ' x 0 := by
      have hne : σ x 1 ≠ 0 := hphys.2.2.ne'
      rw [← mul_add, hrel]
      field_simp [hne]
    rw [hterm0]
    have hA_ne : U x 0 ≠ 0 := hphys.1.ne'
    have hA₀_ne : σ x 1 ≠ 0 := hphys.2.2.ne'
    field_simp [hρ.ne', hA_ne, hA₀_ne]; ring
  have hrhs0 : (-(J⁻¹ *ᵥ v)) 0 = stationarySlopeG m n ρ γ μ σ σ' g (U x 1) x (U x 0) := by
    rw [Pi.neg_apply, hJinv, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hv0, hJ01,
      mul_zero, zero_add]
    rw [show -(J.det⁻¹ * (-1 * v 1)) = (-ρ * v 1) / (-ρ * J.det) from by
      field_simp [hρ.ne', hdet]]
    rw [hv1, ← hden_eq, stationarySlopeG_def]; field_simp [hρ.ne', hden]
  have hrhs1 : (-(J⁻¹ *ᵥ v)) 1 = 0 := by
    rw [Pi.neg_apply, hJinv, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp [hv0, hJ00]
  rw [funext_iff, Fin.forall_fin_two, Matrix.neg_mulVec, hrhs0, hrhs1]; tauto

/-- Equivalence between `\eqref{stationary_solutions}` and the scalar ODE system
`\eqref{stationary_solutions_extended_q}`–`\eqref{stationary_solutions_extended_A}` at `x`. -/
theorem stationary_solutions_iff_scalar_ode {m n ρ γ μ x : ℝ}
    {U : ℝ → Fin 2 → ℝ} {σ σ' : ℝ → Fin 3 → ℝ} {g : ℝ → ℝ} {U' : Fin 2 → ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ)
    (hU : HasDerivAt U U' x) (hσ : HasDerivAt σ (σ' x) x)
    (hphys : IsPhysicalState (extendState (U x) (σ x)))
    (hnc : ¬ IsCritical m n ρ (extendState (U x) (σ x))) :
    (deriv (fun s ↦ bloodFlowFlux m n ρ (extendState (U s) (σ s))) x +
        nonconsMatrix m n ρ (extendState (U x) (σ x)) *ᵥ σ' x =
      bloodFlowSource ρ γ μ (g x) (extendState (U x) (σ x)))
    ↔
    (U' 1 = 0 ∧ U' 0 = stationarySlopeG m n ρ γ μ σ σ' g (U x 1) x (U x 0)) :=
  (stationary_solutions_iff_extended hm hn hρ hU hσ hphys hnc).trans
    (stationary_extended_iff_scalar_ode hm hn hρ hphys hnc)

/-- Chain-rule spatial derivative of the Bernoulli total energy `Γ(U(x), σ(x))`. -/
theorem hasDerivAt_totalEnergy_comp {m n ρ x : ℝ} {U : ℝ → Fin 2 → ℝ}
    {σ : ℝ → Fin 3 → ℝ} {U' : Fin 2 → ℝ} {σ' : Fin 3 → ℝ}
    (hA : 0 < U x 0) (hA₀ : 0 < σ x 1)
    (hU : HasDerivAt U U' x) (hσ : HasDerivAt σ σ' x) :
    HasDerivAt (fun s ↦ totalEnergy m n ρ (extendState (U s) (σ s)))
      (ρ * (U x 1 / U x 0) * ((U' 1 * U x 0 - U x 1 * U' 0) / U x 0 ^ 2) +
        (σ' 0 * tubeLaw m n (U x 0 / σ x 1) +
          σ x 0 * tubeLawDeriv m n (U x 0 / σ x 1) *
            (U' 0 / σ x 1 - U x 0 / σ x 1 ^ 2 * σ' 1) + σ' 2)) x := by
  have hU0 := (hasDerivAt_pi.mp hU) 0
  have hU1 := (hasDerivAt_pi.mp hU) 1
  have hσ0 := (hasDerivAt_pi.mp hσ) 0
  have hσ1 := (hasDerivAt_pi.mp hσ) 1
  have hσ2 := (hasDerivAt_pi.mp hσ) 2
  have hu : HasDerivAt (fun s ↦ U s 1 / U s 0)
      ((U' 1 * U x 0 - U x 1 * U' 0) / U x 0 ^ 2) x := hU1.fun_div hU0 hA.ne'
  have hkin : HasDerivAt (fun s ↦ ρ / 2 * (U s 1 / U s 0) ^ 2)
      (ρ * (U x 1 / U x 0) * ((U' 1 * U x 0 - U x 1 * U' 0) / U x 0 ^ 2)) x := by
    have hsq : (fun s ↦ ρ / 2 * (U s 1 / U s 0) ^ 2) =
        fun s ↦ ρ / 2 * ((U s 1 / U s 0) * (U s 1 / U s 0)) := by
      ext s; ring
    rw [hsq]
    convert (hu.mul hu).const_mul (ρ / 2) using 1
    ring
  have hp := hasDerivAt_internalPressure_comp (m := m) (n := n) hU0 hσ0 hσ1 hσ2 hA hA₀
  have hfn : (fun s ↦ totalEnergy m n ρ (extendState (U s) (σ s))) =
      fun s ↦ ρ / 2 * (U s 1 / U s 0) ^ 2 +
        internalPressure m n (U s 0) (σ s 0) (σ s 1) (σ s 2) := by
    ext s; simp [totalEnergy_eq_internalPressure]
  rw [hfn]
  exact hkin.fun_add hp

/-- Bernoulli total-energy derivative identity along `(A(x), q₀)` for `A(x) > 0` and `A₀(x) > 0`. -/
theorem hasDerivAt_totalEnergy_stationary {m n ρ q₀ x A' : ℝ} {A : ℝ → ℝ}
    {σ : ℝ → Fin 3 → ℝ} {σ' : Fin 3 → ℝ}
    (hA : HasDerivAt A A' x) (hσ : HasDerivAt σ σ' x)
    (hA_pos : 0 < A x) (hA₀_pos : 0 < σ x 1) :
    HasDerivAt (fun s ↦ totalEnergy m n ρ (extendState ![A s, q₀] (σ s)))
      (((-ρ * (q₀ / A x) ^ 2 +
          σ x 0 * (A x / σ x 1) * tubeLawDeriv m n (A x / σ x 1)) * A' +
          A x * tubeLaw m n (A x / σ x 1) * σ' 0 -
          σ x 0 * (A x / σ x 1) ^ 2 * tubeLawDeriv m n (A x / σ x 1) * σ' 1 +
          A x * σ' 2) / A x) x := by
  have hU : HasDerivAt (fun s ↦ (![A s, q₀] : Fin 2 → ℝ)) ![A', 0] x := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact hA
    · exact hasDerivAt_const x q₀
  have hcomp := hasDerivAt_totalEnergy_comp (m := m) (n := n) (ρ := ρ)
    (by simpa using hA_pos) hA₀_pos hU hσ
  convert hcomp using 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hA_pos.ne', hA₀_pos.ne']; ring

/-- Cleared-denominator identity for the Bernoulli derivative along `(A(x), q₀)`. -/
theorem mul_deriv_totalEnergy_stationary {m n ρ q₀ x A' : ℝ} {A : ℝ → ℝ}
    {σ : ℝ → Fin 3 → ℝ} {σ' : Fin 3 → ℝ}
    (hA : HasDerivAt A A' x) (hσ : HasDerivAt σ σ' x)
    (hA_pos : 0 < A x) (hA₀_pos : 0 < σ x 1) :
    A x * deriv (fun s ↦ totalEnergy m n ρ (extendState ![A s, q₀] (σ s))) x =
      (-ρ * (q₀ / A x) ^ 2 +
          σ x 0 * (A x / σ x 1) * tubeLawDeriv m n (A x / σ x 1)) * A' +
        A x * tubeLaw m n (A x / σ x 1) * σ' 0 -
        σ x 0 * (A x / σ x 1) ^ 2 * tubeLawDeriv m n (A x / σ x 1) * σ' 1 +
        A x * σ' 2 := by
  rw [(hasDerivAt_totalEnergy_stationary hA hσ hA_pos hA₀_pos).deriv,
    mul_div_cancel₀ _ hA_pos.ne']

/-- Spatial derivative of Bernoulli total energy along any physical stationary solution of
`\eqref{stationary_solutions}`: `∂_x Γ(W) = -γ * π * μ * (q / A ^ 2) + ρ * g(x)`. -/
theorem hasDerivAt_totalEnergy_of_stationary {m n ρ γ μ x : ℝ}
    {U : ℝ → Fin 2 → ℝ} {σ : ℝ → Fin 3 → ℝ} {g : ℝ → ℝ}
    {U_x : Fin 2 → ℝ} {σ_x : Fin 3 → ℝ}
    (hm : m ≠ -1) (hρ : ρ ≠ 0)
    (hphys : IsPhysicalState (extendState (U x) (σ x)))
    (hUx : HasDerivAt U U_x x) (hσx : HasDerivAt σ σ_x x)
    (hstat : deriv (fun s ↦ bloodFlowFlux m n ρ (extendState (U s) (σ s))) x +
      nonconsMatrix m n ρ (extendState (U x) (σ x)) *ᵥ deriv σ x =
      bloodFlowSource ρ γ μ (g x) (extendState (U x) (σ x))) :
    HasDerivAt (fun s ↦ totalEnergy m n ρ (extendState (U s) (σ s)))
      (-γ * Real.pi * μ * (U x 1 / U x 0 ^ 2) + ρ * g x) x := by
  have hA : 0 < U x 0 := hphys.1
  have hA₀ : 0 < σ x 1 := hphys.2.2
  have hU0 := (hasDerivAt_pi.mp hUx) 0
  have hU1 := (hasDerivAt_pi.mp hUx) 1
  have hp := hasDerivAt_internalPressure_comp (m := m) (n := n)
    hU0 ((hasDerivAt_pi.mp hσx) 0) ((hasDerivAt_pi.mp hσx) 1) ((hasDerivAt_pi.mp hσx) 2) hA hA₀
  have hstat0 : deriv (fun _ : ℝ ↦ U x) 0 +
      deriv (fun s ↦ bloodFlowFlux m n ρ (extendState (U s) (σ s))) x +
      nonconsMatrix m n ρ (extendState (U x) (σ x)) *ᵥ deriv σ x =
      bloodFlowSource ρ γ μ (g x) (extendState (U x) (σ x)) := by
    simpa [deriv_const] using hstat
  have hmod := (model_eq_iff_compform (m := m) (n := n) (ρ := ρ) (γ := γ) (μ := μ)
    (U := fun s _ ↦ U s) (g := g) (t := 0) hm hphys
    (hasDerivAt_const 0 (U x)) hUx hσx).mpr hstat0
  have hzero0 : deriv (fun _ : ℝ ↦ U x 0) 0 = 0 := deriv_const 0 (U x 0)
  have hzero1 : deriv (fun _ : ℝ ↦ U x 1) 0 = 0 := deriv_const 0 (U x 1)
  rw [hzero0, hzero1, zero_add, zero_add, hU1.deriv,
    (hasDerivAt_sq_div hU0 hU1 hA.ne').deriv, hp.deriv, frictionForce_def] at hmod
  rcases hmod with ⟨hq', hmom⟩
  have hΓ := hasDerivAt_totalEnergy_comp (m := m) (n := n) (ρ := ρ) hA hA₀ hUx hσx
  have hval : ρ * (U x 1 / U x 0) * ((U_x 1 * U x 0 - U x 1 * U_x 0) / U x 0 ^ 2) +
      (σ_x 0 * tubeLaw m n (U x 0 / σ x 1) +
        σ x 0 * tubeLawDeriv m n (U x 0 / σ x 1) *
          (U_x 0 / σ x 1 - U x 0 / σ x 1 ^ 2 * σ_x 1) + σ_x 2) =
      -γ * Real.pi * μ * (U x 1 / U x 0 ^ 2) + ρ * g x := by
    have hρ_mul := congrArg (fun z ↦ ρ * z) hmom
    rw [hq'] at hρ_mul ⊢
    have hlhs : ρ * (-(U x 1 / U x 0) ^ 2 * U_x 0 + 2 * (U x 1 / U x 0) * 0 +
        U x 0 / ρ * (σ_x 0 * tubeLaw m n (U x 0 / σ x 1) +
          σ x 0 * tubeLawDeriv m n (U x 0 / σ x 1) *
            (U_x 0 / σ x 1 - U x 0 / σ x 1 ^ 2 * σ_x 1) + σ_x 2)) =
        U x 0 * (ρ * (U x 1 / U x 0) * ((0 * U x 0 - U x 1 * U_x 0) / U x 0 ^ 2) +
          (σ_x 0 * tubeLaw m n (U x 0 / σ x 1) +
            σ x 0 * tubeLawDeriv m n (U x 0 / σ x 1) *
              (U_x 0 / σ x 1 - U x 0 / σ x 1 ^ 2 * σ_x 1) + σ_x 2)) := by
      field_simp [hρ, hA.ne']; ring
    have hrhs : ρ * (-(γ * Real.pi * μ * (U x 1 / U x 0)) / ρ + g x * U x 0) =
        U x 0 * (-γ * Real.pi * μ * (U x 1 / U x 0 ^ 2) + ρ * g x) := by
      field_simp [hρ, hA.ne']
    rw [hlhs, hrhs] at hρ_mul
    exact mul_left_cancel₀ hA.ne' hρ_mul
  exact hval ▸ hΓ

/-- Bernoulli energy dissipation/gravity identity `A * ∂_x Γ(W) = -f + ρ * g * A` along any
physical stationary solution of `\eqref{stationary_solutions}`. -/
theorem mul_deriv_totalEnergy_of_stationary {m n ρ γ μ x : ℝ}
    {U : ℝ → Fin 2 → ℝ} {σ : ℝ → Fin 3 → ℝ} {g : ℝ → ℝ}
    {U_x : Fin 2 → ℝ} {σ_x : Fin 3 → ℝ}
    (hm : m ≠ -1) (hρ : ρ ≠ 0)
    (hphys : IsPhysicalState (extendState (U x) (σ x)))
    (hUx : HasDerivAt U U_x x) (hσx : HasDerivAt σ σ_x x)
    (hstat : deriv (fun s ↦ bloodFlowFlux m n ρ (extendState (U s) (σ s))) x +
      nonconsMatrix m n ρ (extendState (U x) (σ x)) *ᵥ deriv σ x =
      bloodFlowSource ρ γ μ (g x) (extendState (U x) (σ x))) :
    U x 0 * deriv (fun s ↦ totalEnergy m n ρ (extendState (U s) (σ s))) x =
      -frictionForce γ μ (U x 0) (U x 1) + ρ * g x * U x 0 := by
  have hA_ne : U x 0 ≠ 0 := hphys.1.ne'
  rw [(hasDerivAt_totalEnergy_of_stationary hm hρ hphys hUx hσx hstat).deriv, frictionForce_def]
  field_simp [hA_ne]

private lemma continuousOn_totalEnergy {m n ρ a b : ℝ}
    {U : ℝ → Fin 2 → ℝ} {σ : ℝ → Fin 3 → ℝ}
    (hUcont : ContinuousOn U (Set.Icc a b))
    (hσcont : ContinuousOn σ (Set.Icc a b))
    (hphys : ∀ x ∈ Set.Icc a b, IsPhysicalState (extendState (U x) (σ x))) :
    ContinuousOn (fun x ↦ totalEnergy m n ρ (extendState (U x) (σ x))) (Set.Icc a b) := by
  have hU0 : ContinuousOn (fun x ↦ U x 0) (Set.Icc a b) :=
    (continuous_apply 0).comp_continuousOn hUcont
  have hU1 : ContinuousOn (fun x ↦ U x 1) (Set.Icc a b) :=
    (continuous_apply 1).comp_continuousOn hUcont
  have hσ0 : ContinuousOn (fun x ↦ σ x 0) (Set.Icc a b) :=
    (continuous_apply 0).comp_continuousOn hσcont
  have hσ1 : ContinuousOn (fun x ↦ σ x 1) (Set.Icc a b) :=
    (continuous_apply 1).comp_continuousOn hσcont
  have hσ2 : ContinuousOn (fun x ↦ σ x 2) (Set.Icc a b) :=
    (continuous_apply 2).comp_continuousOn hσcont
  have hratio : ContinuousOn (fun x ↦ U x 0 / σ x 1) (Set.Icc a b) :=
    hU0.div hσ1 fun x hx ↦ (hphys x hx).2.2.ne'
  have hratio_ne : ∀ x ∈ Set.Icc a b, U x 0 / σ x 1 ≠ 0 :=
    fun x hx ↦ div_ne_zero (hphys x hx).1.ne' (hphys x hx).2.2.ne'
  have hφ : ContinuousOn (fun x ↦ tubeLaw m n (U x 0 / σ x 1)) (Set.Icc a b) := by
    have hfun : (fun x ↦ tubeLaw m n (U x 0 / σ x 1)) =
        fun x ↦ (U x 0 / σ x 1) ^ m - (U x 0 / σ x 1) ^ n := by
      ext x; simp [tubeLaw_def]
    rw [hfun]
    exact (hratio.rpow_const fun x hx ↦ Or.inl (hratio_ne x hx)).sub
      (hratio.rpow_const fun x hx ↦ Or.inl (hratio_ne x hx))
  have hfun : (fun x ↦ totalEnergy m n ρ (extendState (U x) (σ x))) =
      fun x ↦ ρ / 2 * (U x 1 / U x 0) ^ 2 + σ x 0 * tubeLaw m n (U x 0 / σ x 1) + σ x 2 := by
    ext x; simp [totalEnergy_def]
  rw [hfun]
  exact ((continuousOn_const.mul ((hU1.div hU0 fun x hx ↦ (hphys x hx).1.ne').pow 2)).add
    (hσ0.mul hφ)).add hσ2

private lemma eq_of_hasDerivAt_zero_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hfcont : ContinuousOn f (Set.Icc a b))
    (hfderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f 0 x) :
    ∀ x ∈ Set.Icc a b, f x = f a := by
  have hright : ∀ x ∈ Set.Ico a b, HasDerivWithinAt f 0 (Set.Ici x) x := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hlt
    · rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto,
        ← nhdsWithin_Ioo_eq_nhdsGT hx.2]
      have hconst : ∀ y ∈ Set.Ioo a b, ∀ z ∈ Set.Ioo a b, f y = f z := by
        intro y hy z hz
        exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
          (fun w hw ↦ (hfderiv w hw).differentiableAt.differentiableWithinAt)
          (fun w hw ↦ (hfderiv w hw).deriv) hy hz
      have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith [hx.2], by linarith [hx.2]⟩
      have hlim_a : Filter.Tendsto f (nhdsWithin a (Set.Ioo a b)) (nhds (f a)) :=
        (hfcont a (Set.left_mem_Icc.mpr hx.2.le)).mono_left
          (nhdsWithin_mono a Set.Ioo_subset_Icc_self)
      have hlim_mid : Filter.Tendsto f (nhdsWithin a (Set.Ioo a b)) (nhds (f ((a + b) / 2))) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with y hy
          exact (hconst y hy _ hmid).symm)
      have hne : (nhdsWithin a (Set.Ioo a b)).NeBot :=
        (nhdsWithin_Ioo_eq_nhdsGT hx.2).symm ▸ inferInstance
      have ha_eq : f a = f ((a + b) / 2) := tendsto_nhds_unique hlim_a hlim_mid
      exact tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [hconst y hy _ hmid, ha_eq]; simp)
    · exact (hfderiv x ⟨hlt, hx.2⟩).hasDerivWithinAt
  exact constant_of_has_deriv_right_zero hfcont hright

/-- Smooth stationary invariant theorem (`\eqref{ssnofriction}`): when `μ = 0` and `g = 0`,
any physical stationary solution `(U, σ)` on `[a, b]` has constant mass flux `q(x) = q(a)` and
constant Bernoulli total energy `Γ(U(x), σ(x)) = Γ(U(a), σ(a))`. -/
theorem stationary_noFriction_noGravity_const {m n ρ γ a b : ℝ}
    {U : ℝ → Fin 2 → ℝ} {σ : ℝ → Fin 3 → ℝ}
    (hm : m ≠ -1) (hρ : ρ ≠ 0)
    (hUcont : ContinuousOn U (Set.Icc a b))
    (hσcont : ContinuousOn σ (Set.Icc a b))
    (hphys : ∀ x ∈ Set.Icc a b, IsPhysicalState (extendState (U x) (σ x)))
    (hdiff : ∀ x ∈ Set.Ioo a b, ∃ U' σ', HasDerivAt U U' x ∧ HasDerivAt σ σ' x)
    (hstat : ∀ x ∈ Set.Ioo a b,
      deriv (fun s ↦ bloodFlowFlux m n ρ (extendState (U s) (σ s))) x +
        nonconsMatrix m n ρ (extendState (U x) (σ x)) *ᵥ deriv σ x =
      bloodFlowSource ρ γ 0 0 (extendState (U x) (σ x))) :
    ∀ x ∈ Set.Icc a b,
      U x 1 = U a 1 ∧
        totalEnergy m n ρ (extendState (U x) (σ x)) =
          totalEnergy m n ρ (extendState (U a) (σ a)) := by
  have hq_const : ∀ x ∈ Set.Icc a b, U x 1 = U a 1 := by
    refine eq_of_hasDerivAt_zero_Icc ((continuous_apply 1).comp_continuousOn hUcont) ?_
    intro x hx
    rcases hdiff x hx with ⟨U', σ', hUx, hσx⟩
    have hpx := hphys x (Set.Ioo_subset_Icc_self hx)
    have hstat0 : deriv (fun _ : ℝ ↦ U x) 0 +
        deriv (fun s ↦ bloodFlowFlux m n ρ (extendState (U s) (σ s))) x +
        nonconsMatrix m n ρ (extendState (U x) (σ x)) *ᵥ deriv σ x =
        bloodFlowSource ρ γ 0 0 (extendState (U x) (σ x)) := by
      simpa [deriv_const] using hstat x hx
    have hmod := (model_eq_iff_compform (m := m) (n := n) (ρ := ρ) (γ := γ) (μ := 0)
      (U := fun s _ ↦ U s) (g := fun _ ↦ 0) (t := 0) hm hpx
      (hasDerivAt_const 0 (U x)) hUx hσx).mpr hstat0
    have hU1 : HasDerivAt (fun s ↦ U s 1) (U' 1) x := (hasDerivAt_pi.mp hUx) 1
    have hq0 : U' 1 = 0 := by
      have h0 := hmod.1
      rw [deriv_const, zero_add, hU1.deriv] at h0
      exact h0
    exact hq0 ▸ hU1
  have hΓ_const : ∀ x ∈ Set.Icc a b,
      totalEnergy m n ρ (extendState (U x) (σ x)) =
        totalEnergy m n ρ (extendState (U a) (σ a)) := by
    refine eq_of_hasDerivAt_zero_Icc (continuousOn_totalEnergy hUcont hσcont hphys) ?_
    intro x hx
    rcases hdiff x hx with ⟨U', σ', hUx, hσx⟩
    have hpx := hphys x (Set.Ioo_subset_Icc_self hx)
    have hΓ := hasDerivAt_totalEnergy_of_stationary (g := fun _ ↦ 0) hm hρ hpx hUx hσx (hstat x hx)
    simpa using hΓ
  exact fun x hx ↦ ⟨hq_const x hx, hΓ_const x hx⟩

/-- Piecewise-smooth stationary invariant theorem across a discontinuity `x_g ∈ (a, b)` of `σ`
(`Subsection 2.3`, `\eqref{dcadm}` and `\eqref{ssnofriction}`): when `μ = 0`, `g = 0`, and the
left/right traces at `x_g` satisfy `IsAdmissibleContactJump`, both `q` and `Γ(W)` remain
constant across the entire interval `[a, b]`. -/
theorem stationary_noFriction_noGravity_piecewise_const {m n ρ γ a xg b : ℝ}
    {U : ℝ → Fin 2 → ℝ} {σ : ℝ → Fin 3 → ℝ}
    {Ul : Fin 2 → ℝ} {σl : Fin 3 → ℝ}
    (haxg : a < xg)
    (hm : m ≠ -1) (hρ : ρ ≠ 0)
    (hUcont_l : ContinuousOn (fun x ↦ if x < xg then U x else Ul) (Set.Icc a xg))
    (hσcont_l : ContinuousOn (fun x ↦ if x < xg then σ x else σl) (Set.Icc a xg))
    (hphys_l : ∀ x ∈ Set.Icc a xg,
      IsPhysicalState (extendState (if x < xg then U x else Ul) (if x < xg then σ x else σl)))
    (hdiff_l : ∀ x ∈ Set.Ioo a xg,
      ∃ U' σ', HasDerivAt (fun s ↦ if s < xg then U s else Ul) U' x ∧
        HasDerivAt (fun s ↦ if s < xg then σ s else σl) σ' x)
    (hstat_l : ∀ x ∈ Set.Ioo a xg,
      deriv (fun s ↦ bloodFlowFlux m n ρ
          (extendState (if s < xg then U s else Ul) (if s < xg then σ s else σl))) x +
        nonconsMatrix m n ρ
          (extendState (if x < xg then U x else Ul) (if x < xg then σ x else σl)) *ᵥ
          deriv (fun s ↦ if s < xg then σ s else σl) x =
      bloodFlowSource ρ γ 0 0
        (extendState (if x < xg then U x else Ul) (if x < xg then σ x else σl)))
    (hUcont_r : ContinuousOn U (Set.Icc xg b))
    (hσcont_r : ContinuousOn σ (Set.Icc xg b))
    (hphys_r : ∀ x ∈ Set.Icc xg b, IsPhysicalState (extendState (U x) (σ x)))
    (hdiff_r : ∀ x ∈ Set.Ioo xg b, ∃ U' σ', HasDerivAt U U' x ∧ HasDerivAt σ σ' x)
    (hstat_r : ∀ x ∈ Set.Ioo xg b,
      deriv (fun s ↦ bloodFlowFlux m n ρ (extendState (U s) (σ s))) x +
        nonconsMatrix m n ρ (extendState (U x) (σ x)) *ᵥ deriv σ x =
      bloodFlowSource ρ γ 0 0 (extendState (U x) (σ x)))
    (hjump : IsAdmissibleContactJump m n ρ (extendState Ul σl) (extendState (U xg) (σ xg))) :
    ∀ x ∈ Set.Icc a b,
      U x 1 = U a 1 ∧
        totalEnergy m n ρ (extendState (U x) (σ x)) =
          totalEnergy m n ρ (extendState (U a) (σ a)) := by
  have hleft := stationary_noFriction_noGravity_const hm hρ
    hUcont_l hσcont_l hphys_l hdiff_l hstat_l
  have hright := stationary_noFriction_noGravity_const hm hρ
    hUcont_r hσcont_r hphys_r hdiff_r hstat_r
  have ha_l : (if a < xg then U a else Ul) = U a := ite_eq_left_iff.mpr fun h ↦ absurd haxg h
  have ha_σl : (if a < xg then σ a else σl) = σ a := ite_eq_left_iff.mpr fun h ↦ absurd haxg h
  have hxg_l : (if xg < xg then U xg else Ul) = Ul :=
    ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl xg)
  have hxg_σl : (if xg < xg then σ xg else σl) = σl :=
    ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl xg)
  have htrace_l := hleft xg ⟨haxg.le, le_rfl⟩
  rw [hxg_l, hxg_σl, ha_l, ha_σl] at htrace_l
  have hxg_eq_a : U xg 1 = U a 1 ∧
      totalEnergy m n ρ (extendState (U xg) (σ xg)) =
        totalEnergy m n ρ (extendState (U a) (σ a)) :=
    ⟨hjump.1.symm.trans htrace_l.1, hjump.2.1.symm.trans htrace_l.2⟩
  intro x hx
  by_cases hlt : x < xg
  · have hxl := hleft x ⟨hx.1, hlt.le⟩
    rwa [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
      ha_l, ha_σl] at hxl
  · have hge : xg ≤ x := le_of_not_gt hlt
    have hxr := hright x ⟨hge, hx.2⟩
    exact ⟨hxr.1.trans hxg_eq_a.1, hxr.2.trans hxg_eq_a.2⟩

end Papers.arxiv_2508_20638
