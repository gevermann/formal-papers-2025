module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Lustri, Inês Aniceto,
   Panayotis G. Kevrekidis, "Borel-Padé exponential asymptotics for the discrete nonlinear
   Schrödinger model with next-to-nearest neighbour interactions", arXiv:2506.21120 (v1),
   https://arxiv.org/abs/2506.21120v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21120.PrefactorAsymptotics
public import Papers.arxiv_2506_21120.Model
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linearized DNLS Operators, Translation Mode, and `O(λ)` Perturbation

This module formalizes the linearized time-dependent DNLS perturbation ansatz, the coupled
`(f, g)` and `(v, w) = (f + g, f - g)` eigenvalue systems `\eqref{e:lambdaeq1}`, the neutral
translation eigenfunction `(v₀, w₀) = (q₀', 0)` (`\eqref{e:translate}`), and the `O(λ)`
inhomogeneous perturbation profile `w₁` (`\eqref{e:w1b}`) from Section 5 of Lustri, Aniceto,
and Kevrekidis (`arXiv:2506.21120v1`).

## Main declarations

- `linearizedOp0R`, `linearizedOp1R`: leading-order continuum linearized operators `ℒ₀` and `ℒ₁`
  (`\eqref{e:lambdaeq1}`, lines 598–600).
- `dnlsLinearPerturb`, `hasDerivAt_dnlsLinearPerturb_residual`, `dnls_linear_mode_system_iff`,
  `dnls_printed_sign_disproof`: exact `O(δ)` linearization of the NNN DNLS equation around a
  real stationary standing wave `q_s`, equivalence with `ℒ₀ v = -i λ w`, `ℒ₁ w = -i λ v`, and
  disproof of line 594's printed `+i λ v` sign.
- `translationModeV0R`, `translationModeV0R_eq_neg_sech_tanh`, `translationModeV0R_solves`:
  translation neutral mode `v₀ = q₀'` in `ker(ℒ₀)` (`\eqref{e:translate}`, line 605).
- `perturbationW1R`, `perturbationW1R_solves_ode`, `w1_true_solves_neg_i_v0_and_inhom_rhs`:
  exact `O(λ)` profile solving `ℒ₁ w₁ = -i q₀'` and producing `-i w₁ = -(√2 / (2 β²)) (z - z₀ + α)
  sech((z - z₀)/β)` in `\eqref{e:inhom}`, contrasted with the sign flip in `\eqref{e:w1b}`
  (lines 615–628).

## Source correspondence

- `Main_ArXiv.tex`, Section 5 (`\eqref{e:lambdaeq1}`–
  `\eqref{e:inhom}`, lines 587–629).

## Formalization notes

- In `Main_ArXiv.tex` `\eqref{e:lambdaeq1}` (line 594), the second linearized equation is printed
  as `ℒ₁ w = i λ v` instead of `ℒ₁ w = -i λ v` (line 615 uses `-i q_s'`).
- In `Main_ArXiv.tex` `\eqref{e:w1b}` (line 618) and line 622, the RHS is printed with a minus
  sign `-(i √2 / β) sech(z̃ / β) tanh(z̃ / β)` (which equals `+i q₀'` rather than `-i q₀'`) and
  `w₁ = +(i √2 / (2 β²)) (z̃ + α) sech(z̃ / β)`, whereas solving `ℒ₁ w₁ = -i q₀'` gives
  `w₁ = -(i √2 / (2 β²)) (z̃ + α) sech(z̃ / β)`, whose `-i w₁` yields the negative RHS of
  `\eqref{e:inhom}` (line 628, which also prints `u_s` for `q₀`).
-/

namespace Papers.arxiv_2506_21120

public section

/-- Leading-order linearized operator `ℒ₀ v = β² v'' + (3 q₀² - 1) v` (`\eqref{e:lambdaeq1}`). -/
noncomputable def linearizedOp0R (μ z0 : ℝ) (v : ℝ → ℝ) (z : ℝ) : ℝ :=
  (beta μ) ^ 2 * deriv (deriv v) z + (3 * (q0R μ z0 z) ^ 2 - 1) * v z

/-- Leading-order linearized operator `ℒ₁ w = β² w'' + (q₀² - 1) w` (`\eqref{e:lambdaeq1}`). -/
noncomputable def linearizedOp1R (μ z0 : ℝ) (w : ℝ → ℝ) (z : ℝ) : ℝ :=
  (beta μ) ^ 2 * deriv (deriv w) z + ((q0R μ z0 z) ^ 2 - 1) * w z

/-- Translation neutral mode `v₀(z) = q₀'(z)` (`\eqref{e:translate}`, line 605). -/
noncomputable def translationModeV0R (μ z0 : ℝ) : ℝ → ℝ := deriv (q0R μ z0)

/-- Scaled `O(λ)` perturbation profile `w₁(z) = (√2 / (2 β²)) (z - z₀ + α) sech((z - z₀)/β)`. -/
noncomputable def perturbationW1R (μ z0 α z : ℝ) : ℝ :=
  (Real.sqrt 2 / (2 * (beta μ) ^ 2)) * (z - z0 + α) * Real.sech ((z - z0) / beta μ)

/-- Linearized DNLS perturbation `Q_n(t) = e^{it} (q_s(n) + δ (f_n e^{λt} + g_n^* e^{λ^* t}))`
(line 589). -/
noncomputable def dnlsLinearPerturb (qs : ℤ → ℝ) (f g : ℤ → ℂ) (lam : ℂ) (δ : ℝ)
    (n : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ)) * ((qs n : ℂ) + (δ : ℂ) *
    (f n * Complex.exp (lam * (t : ℂ)) + star (g n) * Complex.exp (star lam * (t : ℂ))))

theorem linearizedOp0R_def (μ z0 : ℝ) (v : ℝ → ℝ) (z : ℝ) :
    linearizedOp0R μ z0 v z =
      (beta μ) ^ 2 * deriv (deriv v) z + (3 * (q0R μ z0 z) ^ 2 - 1) * v z := by rfl

theorem linearizedOp1R_def (μ z0 : ℝ) (w : ℝ → ℝ) (z : ℝ) :
    linearizedOp1R μ z0 w z =
      (beta μ) ^ 2 * deriv (deriv w) z + ((q0R μ z0 z) ^ 2 - 1) * w z := by rfl

theorem translationModeV0R_def (μ z0 : ℝ) :
    translationModeV0R μ z0 = deriv (q0R μ z0) := by rfl

theorem perturbationW1R_def (μ z0 α z : ℝ) :
    perturbationW1R μ z0 α z =
      (Real.sqrt 2 / (2 * (beta μ) ^ 2)) * (z - z0 + α) * Real.sech ((z - z0) / beta μ) := by rfl

theorem dnlsLinearPerturb_def (qs : ℤ → ℝ) (f g : ℤ → ℂ) (lam : ℂ) (δ : ℝ) (n : ℤ) (t : ℝ) :
    dnlsLinearPerturb qs f g lam δ n t = Complex.exp (Complex.I * (t : ℂ)) * ((qs n : ℂ) +
      (δ : ℂ) * (f n * Complex.exp (lam * (t : ℂ)) +
        star (g n) * Complex.exp (star lam * (t : ℂ)))) := by rfl

private lemma hasDerivAt_shift_div (z0 b s : ℝ) : HasDerivAt (fun u : ℝ ↦ (u - z0) / b) b⁻¹ s := by
  simpa [div_eq_mul_inv] using ((hasDerivAt_id s).sub_const z0).mul_const b⁻¹

private lemma deriv_comp_shift_div {f f' : ℝ → ℝ} (hf : ∀ u, HasDerivAt f (f' u) u) (z0 b x : ℝ) :
    deriv (fun y ↦ f ((y - z0) / b)) x = f' ((x - z0) / b) * b⁻¹ :=
  ((hf _).comp x (hasDerivAt_shift_div z0 b x)).deriv

/-- Explicit formula `v₀(z) = q₀'(z) = -(√2 / β) sech((z - z₀)/β) tanh((z - z₀)/β)` (line 618). -/
theorem translationModeV0R_eq_neg_sech_tanh {μ : ℝ} (hμ : -1 / 4 < μ) (z0 z : ℝ) :
    translationModeV0R μ z0 z =
      -(Real.sqrt 2 / beta μ) *
        (Real.sech ((z - z0) / beta μ) * Real.tanh ((z - z0) / beta μ)) := by
  have hb : beta μ ≠ 0 := beta_ne_zero hμ
  rw [translationModeV0R_def, show q0R μ z0 = fun y ↦ Real.sqrt 2 *
    Real.sech ((y - z0) / beta μ) from funext fun y ↦ q0R_def _ _ _, deriv_const_mul_field,
    deriv_comp_shift_div Real.hasDerivAt_sech z0 (beta μ) z]
  field_simp

/-- Translation mode `v₀ = q₀'` lies in the kernel of `ℒ₀` (`\eqref{e:translate}`, line 605). -/
theorem translationModeV0R_solves {μ : ℝ} (hμ : -1 / 4 < μ) (z0 z : ℝ) :
    linearizedOp0R μ z0 (translationModeV0R μ z0) z = 0 := by
  let b := beta μ; have hb : b ≠ 0 := beta_ne_zero hμ
  have hv0 : translationModeV0R μ z0 = fun s ↦
      -(Real.sqrt 2 * b⁻¹) * (Real.sech ((s - z0) / b) * Real.tanh ((s - z0) / b)) := by
    ext s; rw [translationModeV0R_eq_neg_sech_tanh hμ]; dsimp [b]; ring
  have hd1 : deriv (translationModeV0R μ z0) = fun s ↦ -(Real.sqrt 2 * b⁻¹ * b⁻¹) *
      (2 * (Real.sech ((s - z0) / b)) ^ 3 - Real.sech ((s - z0) / b)) := by
    rw [hv0]; ext s
    rw [deriv_const_mul_field, deriv_comp_shift_div hasDerivAt_sech_mul_tanh z0 b s]; ring
  have hg : ∀ u : ℝ, HasDerivAt (fun v ↦ 2 * Real.sech v ^ 3 - Real.sech v)
      (2 * (-3 * Real.sech u ^ 3 * Real.tanh u) - (-Real.sech u * Real.tanh u)) u := fun u ↦ by
    convert (((Real.hasDerivAt_sech u).pow 3).const_mul 2).sub (Real.hasDerivAt_sech u) using 1
    ring
  have hd2 : deriv (deriv (translationModeV0R μ z0)) z = -(Real.sqrt 2 * b⁻¹ ^ 3) *
      (2 * (-3 * Real.sech ((z - z0) / b) ^ 3 * Real.tanh ((z - z0) / b)) -
        (-Real.sech ((z - z0) / b) * Real.tanh ((z - z0) / b))) := by
    rw [hd1, deriv_const_mul_field, deriv_comp_shift_div hg z0 b z]; ring
  rw [linearizedOp0R_def, hd2, hv0, q0R_def]; dsimp [b] at hb ⊢
  field_simp; rw [Real.sq_sqrt (by norm_num)]; ring

private lemma hasDerivAt_shift_sech (z0 b x : ℝ) :
    HasDerivAt (fun y ↦ Real.sech ((y - z0) / b))
      ((-Real.sech ((x - z0) / b) * Real.tanh ((x - z0) / b)) * b⁻¹) x := by
  change HasDerivAt (Real.sech ∘ fun y ↦ (y - z0) / b) _ x
  exact (Real.hasDerivAt_sech ((x - z0) / b)).comp x (hasDerivAt_shift_div z0 b x)

/-- Exact `O(λ)` solution `w₁` solves `ℒ₁ w₁ = -(√2 / β) sech((z - z₀)/β) tanh((z - z₀)/β)`. -/
theorem perturbationW1R_solves_ode {μ : ℝ} (hμ : -1 / 4 < μ) (z0 α z : ℝ) :
    linearizedOp1R μ z0 (perturbationW1R μ z0 α) z = -(Real.sqrt 2 / beta μ) *
      (Real.sech ((z - z0) / beta μ) * Real.tanh ((z - z0) / beta μ)) := by
  let b := beta μ; have hb : b ≠ 0 := beta_ne_zero hμ; let k := Real.sqrt 2 / (2 * b ^ 2)
  have hw1_d1 : deriv (perturbationW1R μ z0 α) = fun s ↦ k * Real.sech ((s - z0) / b) -
      (k * b⁻¹) * ((s - z0 + α) * (Real.sech ((s - z0) / b) * Real.tanh ((s - z0) / b))) := by
    ext s
    have hlin : HasDerivAt (fun u : ℝ ↦ k * (u - z0 + α)) k s := by
      simpa using (((hasDerivAt_id s).sub_const z0).add_const α).const_mul k
    have hp : HasDerivAt (fun u ↦ k * (u - z0 + α) * Real.sech ((u - z0) / b)) _ s :=
      hlin.mul (hasDerivAt_shift_sech z0 b s)
    rw [show perturbationW1R μ z0 α = fun u ↦ k * (u - z0 + α) * Real.sech ((u - z0) / b)
      from funext fun u ↦ perturbationW1R_def _ _ _ _, hp.deriv]; ring
  have hw1_d2 : deriv (deriv (perturbationW1R μ z0 α)) z =
      (k * b⁻¹) * (-Real.sech ((z - z0) / b) * Real.tanh ((z - z0) / b)) - (k * b⁻¹) *
        ((Real.sech ((z - z0) / b) * Real.tanh ((z - z0) / b)) + (z - z0 + α) *
          ((2 * (Real.sech ((z - z0) / b)) ^ 3 - Real.sech ((z - z0) / b)) * b⁻¹)) := by
    rw [hw1_d1]
    have hst : HasDerivAt (fun y : ℝ ↦ Real.sech ((y - z0) / b) * Real.tanh ((y - z0) / b))
        ((2 * (Real.sech ((z - z0) / b)) ^ 3 - Real.sech ((z - z0) / b)) * b⁻¹) z := by
      change HasDerivAt ((fun u ↦ Real.sech u * Real.tanh u) ∘ fun y ↦ (y - z0) / b) _ z
      exact (hasDerivAt_sech_mul_tanh ((z - z0) / b)).comp z (hasDerivAt_shift_div z0 b z)
    have hlin : HasDerivAt (fun u : ℝ ↦ u - z0 + α) 1 z :=
      ((hasDerivAt_id z).sub_const z0).add_const α
    have hp : HasDerivAt (fun s ↦ k * Real.sech ((s - z0) / b) - (k * b⁻¹) *
        ((s - z0 + α) * (Real.sech ((s - z0) / b) * Real.tanh ((s - z0) / b)))) _ z :=
      ((hasDerivAt_shift_sech z0 b z).const_mul k).sub ((hlin.mul hst).const_mul (k * b⁻¹))
    rw [hp.deriv]; ring
  rw [linearizedOp1R_def, hw1_d2, perturbationW1R_def, q0R_def]; dsimp [b, k] at hb ⊢
  field_simp; rw [Real.sq_sqrt (by norm_num)]; ring

/-- Exact sign reconciliation between `\eqref{e:w1b}` (line 618), line 622, and `\eqref{e:inhom}`
(line 628): `-i v₀(z) = +(i √2 / β) sech((z - z₀)/β) tanh((z - z₀)/β)`, so the true `O(λ)` mode
solving `ℒ₁ w₁ = -i v₀` is `w₁_true = -i * perturbationW1R`, yielding
`-i w₁_true = -perturbationW1R = -(√2 / (2 β²)) (z - z₀ + α) sech((z - z₀)/β)` in
`\eqref{e:inhom}`, whereas `w₁_printed = +i * perturbationW1R` solves `\eqref{e:w1b}` (`+i v₀`)
and gives the opposite sign `+perturbationW1R` for `-i w₁`. -/
theorem w1_true_solves_neg_i_v0_and_inhom_rhs {μ : ℝ} (hμ : -1 / 4 < μ) (z0 α z : ℝ) :
    -Complex.I * (translationModeV0R μ z0 z : ℂ) =
        (Complex.I * (Real.sqrt 2 : ℂ) / (beta μ : ℂ)) *
          ((Real.sech ((z - z0) / beta μ) : ℂ) * (Real.tanh ((z - z0) / beta μ) : ℂ)) ∧
      linearizedOp1R μ z0 (fun s ↦ -perturbationW1R μ z0 α s) z =
        -translationModeV0R μ z0 z ∧
      -Complex.I * (-Complex.I * (perturbationW1R μ z0 α z : ℂ)) =
        -(perturbationW1R μ z0 α z : ℂ) ∧
      -Complex.I * (Complex.I * (perturbationW1R μ z0 α z : ℂ)) =
        (perturbationW1R μ z0 α z : ℂ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [translationModeV0R_eq_neg_sech_tanh hμ]
    push_cast
    ring
  · have hd1 : deriv (fun s ↦ -perturbationW1R μ z0 α s) =
        fun s ↦ -deriv (perturbationW1R μ z0 α) s := by
      ext s; exact deriv.neg
    have hd2 : deriv (deriv (fun s ↦ -perturbationW1R μ z0 α s)) z =
        -deriv (deriv (perturbationW1R μ z0 α)) z := by
      rw [hd1]; exact deriv.neg
    have hode := perturbationW1R_solves_ode hμ z0 α z
    rw [linearizedOp1R_def, hd2, translationModeV0R_eq_neg_sech_tanh hμ]
    rw [linearizedOp1R_def] at hode
    linear_combination -hode
  · calc
      -Complex.I * (-Complex.I * (perturbationW1R μ z0 α z : ℂ)) =
          (Complex.I ^ 2) * (perturbationW1R μ z0 α z : ℂ) := by ring
      _ = -(perturbationW1R μ z0 α z : ℂ) := by rw [Complex.I_sq]; ring
  · calc
      -Complex.I * (Complex.I * (perturbationW1R μ z0 α z : ℂ)) =
          -(Complex.I ^ 2) * (perturbationW1R μ z0 α z : ℂ) := by ring
      _ = (perturbationW1R μ z0 α z : ℂ) := by rw [Complex.I_sq]; ring

private lemma nnnOperator_add (μ ε : ℝ) (f g : ℤ → ℂ) (n : ℤ) :
    nnnOperator μ ε (fun k ↦ f k + g k) n = nnnOperator μ ε f n + nnnOperator μ ε g n := by
  simp only [nnnOperator_def, discreteLaplacian_def]; ring

private lemma nnnOperator_star (μ ε : ℝ) (g : ℤ → ℂ) (n : ℤ) :
    nnnOperator μ ε (fun k ↦ star (g k)) n = star (nnnOperator μ ε g n) := by
  simp only [nnnOperator_def, discreteLaplacian_def, Complex.star_def, map_add, map_sub, map_mul,
    map_div₀, map_pow, Complex.conj_ofReal, map_ofNat]

/-- Exact `O(δ)` DNLS linearization at `δ = 0` around a real stationary standing wave `qs`
(lines 589–595). -/
theorem hasDerivAt_dnlsLinearPerturb_residual {μ ε : ℝ} {qs : ℤ → ℝ}
    (hqs : IsStationaryDNLS μ ε (fun k ↦ (qs k : ℂ))) (f g : ℤ → ℂ) (lam : ℂ) (n : ℤ) (t : ℝ) :
    let res : ℝ → ℂ := fun δ ↦ nnnOperator μ ε (fun k ↦ dnlsLinearPerturb qs f g lam δ k t) n +
      Complex.I * deriv (fun s ↦ dnlsLinearPerturb qs f g lam δ n s) t +
      ((‖dnlsLinearPerturb qs f g lam δ n t‖ : ℂ) ^ 2) * dnlsLinearPerturb qs f g lam δ n t
    res 0 = 0 ∧ HasDerivAt res (Complex.exp (Complex.I * (t : ℂ)) *
      (Complex.exp (lam * (t : ℂ)) * (nnnOperator μ ε f n +
        (2 * (qs n : ℂ) ^ 2 - 1 + Complex.I * lam) * f n + (qs n : ℂ) ^ 2 * g n) +
      Complex.exp (star lam * (t : ℂ)) * star (nnnOperator μ ε g n +
        (2 * (qs n : ℂ) ^ 2 - 1 - Complex.I * lam) * g n + (qs n : ℂ) ^ 2 * f n))) 0 := by
  intro res; set E := Complex.exp (Complex.I * (t : ℂ))
  set e1 := Complex.exp (lam * (t : ℂ)); set e2 := Complex.exp (star lam * (t : ℂ))
  let p : ℤ → ℂ := fun k ↦ e1 * f k + e2 * star (g k)
  let p' := e1 * lam * f n + e2 * star lam * star (g n)
  have hcexp : ∀ c : ℂ, HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ)))
      (Complex.exp (c * (t : ℂ)) * c) t := fun c ↦ by
    convert (((hasDerivAt_id t).ofReal_comp).const_mul c).cexp using 1 <;> simp
  have hQ_t : ∀ δ : ℝ, HasDerivAt (fun s ↦ dnlsLinearPerturb qs f g lam δ n s)
      (E * (Complex.I * ((qs n : ℂ) + (δ : ℂ) * p n) + (δ : ℂ) * p')) t := fun δ ↦ by
    convert (hcexp Complex.I).mul (((((hcexp lam).const_mul (f n)).add
      ((hcexp (star lam)).const_mul (star (g n)))).const_mul (δ : ℂ)).const_add (qs n : ℂ))
      using 1
    · ext s; simp only [dnlsLinearPerturb_def, Pi.mul_apply, Pi.add_apply]
    · simp only [p, p', e1, e2, E, Pi.add_apply]; ring
  have hnsq : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = z * star z := fun z ↦ by
    rw [← Complex.ofReal_pow, Complex.sq_norm, ← Complex.mul_conj, Complex.star_def]
  have hres : ∀ δ : ℝ, res δ = E * (nnnOperator μ ε (fun k ↦ (qs k : ℂ)) n +
      (δ : ℂ) * nnnOperator μ ε p n) + Complex.I * (E * (Complex.I * ((qs n : ℂ) +
      (δ : ℂ) * p n) + (δ : ℂ) * p')) + E * (((qs n : ℂ) + (δ : ℂ) * p n) ^ 2 *
      ((qs n : ℂ) + (δ : ℂ) * star (p n))) := fun δ ↦ by
    dsimp [res]; have hfn : (fun k ↦ dnlsLinearPerturb qs f g lam δ k t) =
        fun k ↦ E * ((qs k : ℂ) + (δ : ℂ) * p k) := by
      ext k; simp only [dnlsLinearPerturb_def, E, p, e1, e2]; ring
    have hQ := congr_fun hfn n
    rw [hfn, nnnOperator_const_mul, nnnOperator_add, nnnOperator_const_mul, (hQ_t δ).deriv,
      show ‖dnlsLinearPerturb qs f g lam δ n t‖ = ‖(qs n : ℂ) + (δ : ℂ) * p n‖ by
        rw [hQ, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul], hQ, hnsq]
    simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal]; ring
  have hqs_n := hqs n
  dsimp only at hqs_n
  rw [show ((‖(qs n : ℂ)‖ : ℂ) ^ 2) = (qs n : ℂ) ^ 2 by
    rw [hnsq, Complex.star_def, Complex.conj_ofReal, sq]] at hqs_n
  have hres0 : res 0 = 0 := by
    rw [hres 0]
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    calc
      E * nnnOperator μ ε (fun k ↦ (qs k : ℂ)) n +
          Complex.I * (E * (Complex.I * (qs n : ℂ))) +
          E * ((qs n : ℂ) ^ 2 * (qs n : ℂ)) =
        E * (nnnOperator μ ε (fun k ↦ (qs k : ℂ)) n + ((qs n : ℂ) ^ 2 - 1) * (qs n : ℂ)) +
          E * (qs n : ℂ) * (Complex.I * Complex.I + 1) := by ring
      _ = 0 := by rw [hqs_n, Complex.I_mul_I]; ring
  refine ⟨hres0, ?_⟩
  have hd : HasDerivAt (fun δ : ℝ ↦ (δ : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hd1 := ((hd.mul_const (nnnOperator μ ε p n)).const_add
    (nnnOperator μ ε (fun k ↦ (qs k : ℂ)) n)).const_mul E
  have hd2 := ((((hd.mul_const (p n)).const_add (qs n : ℂ)).const_mul Complex.I).add
    (hd.mul_const p')).const_mul E |>.const_mul Complex.I
  have hd3 := ((((hd.mul_const (p n)).const_add (qs n : ℂ)).pow 2).mul
    ((hd.mul_const (star (p n))).const_add (qs n : ℂ))).const_mul E
  have htot : HasDerivAt res (E * nnnOperator μ ε p n + Complex.I * (E * (Complex.I * p n + p'))
      + E * (2 * (qs n : ℂ) * p n * (qs n : ℂ) + (qs n : ℂ) ^ 2 * star (p n))) 0 := by
    convert ((hd1.add hd2).add hd3).congr_of_eventuallyEq (Filter.Eventually.of_forall hres) using 1
    simp
  convert htot using 1
  have hnn : nnnOperator μ ε p n = e1 * nnnOperator μ ε f n +
      e2 * star (nnnOperator μ ε g n) := by
    simp only [p, nnnOperator_add, nnnOperator_const_mul, nnnOperator_star]
  have hse1 : star e1 = e2 := by
    dsimp [e1, e2]; rw [← Complex.exp_conj]; simp [map_mul, Complex.conj_ofReal]
  have hse2 : star e2 = e1 := by rw [← hse1, star_star]
  rw [hnn, show star (p n) = e2 * star (f n) + e1 * g n by simp [p, hse1, hse2]]
  simp only [p, p', Complex.star_def, map_add, map_mul, map_sub, map_pow, map_one, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I, E]
  rw [show (1 : ℂ) = -Complex.I ^ 2 by rw [Complex.I_sq]; ring]; ring

/-- Equivalence between `(f, g)` and `(v, w)` (`v = f + g`, `w = f - g`) linearized systems
(`\eqref{e:lambdaeq1}`, lines 591–595). -/
theorem dnls_linear_mode_system_iff (μ ε : ℝ) (qs : ℤ → ℝ) (f g : ℤ → ℂ) (lam : ℂ) (n : ℤ) :
    let v : ℤ → ℂ := fun k ↦ f k + g k; let w : ℤ → ℂ := fun k ↦ f k - g k
    (nnnOperator μ ε f n + (2 * (qs n : ℂ) ^ 2 - 1 + Complex.I * lam) * f n +
        (qs n : ℂ) ^ 2 * g n = 0 ∧ nnnOperator μ ε g n +
        (2 * (qs n : ℂ) ^ 2 - 1 - Complex.I * lam) * g n + (qs n : ℂ) ^ 2 * f n = 0) ↔
      (nnnOperator μ ε v n + (3 * (qs n : ℂ) ^ 2 - 1) * v n = -Complex.I * lam * w n ∧
        nnnOperator μ ε w n + ((qs n : ℂ) ^ 2 - 1) * w n = -Complex.I * lam * v n) := by
  intro v w; have hv_op := nnnOperator_add μ ε f g n
  have hw_op : nnnOperator μ ε w n = nnnOperator μ ε f n - nnnOperator μ ε g n := by
    rw [show w = fun k ↦ f k + (-1 : ℂ) * g k by ext k; simp [w, sub_eq_add_neg],
      nnnOperator_add, nnnOperator_const_mul]; ring
  constructor
  · rintro ⟨hf, hg⟩; rw [hv_op, hw_op]; dsimp [v, w]
    exact ⟨by linear_combination hf + hg, by linear_combination hf - hg⟩
  · rintro ⟨hv, hw⟩; rw [hv_op] at hv; rw [hw_op] at hw; dsimp [v, w] at hv hw
    exact ⟨by linear_combination (hv + hw) / 2, by linear_combination (hv - hw) / 2⟩

/-- Disproof of the printed `+i λ v` sign in `\eqref{e:lambdaeq1}` (`Main_ArXiv.tex` line 594). -/
theorem dnls_printed_sign_disproof {μ ε : ℝ} {qs : ℤ → ℝ} {v w : ℤ → ℂ} {lam : ℂ} {n : ℤ}
    (hlam : lam ≠ 0) (hv : v n ≠ 0)
    (hw : nnnOperator μ ε w n + ((qs n : ℂ) ^ 2 - 1) * w n = -Complex.I * lam * v n) :
    nnnOperator μ ε w n + ((qs n : ℂ) ^ 2 - 1) * w n ≠ Complex.I * lam * v n := by
  intro heq; have h0 : 2 * Complex.I * lam * v n = 0 := by linear_combination hw - heq
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hlam) hv h0

end

end Papers.arxiv_2506_21120
