module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Bakary Junior Siriki, Adama Coulibaly,
   "Boundary Stabilization of a Degenerate Euler-Bernoulli Beam under Axial Force and Time
   Delay", arXiv:2512.18179 (v1), https://arxiv.org/abs/2512.18179. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18179.AxialForce

/-!
# Lyapunov Equivalence, Auxiliary Elliptic, Observability, and Decay Constants

Explicit stabilization constants, positivity and component bounds, and boundary quadratic-form
inequalities for the delayed degenerate Euler–Bernoulli beam under axial tension from
`arXiv:2512.18179v1`, proved under standard Lean axioms.

## Source correspondence

`a2.tex` (`arXiv:2512.18179v1`):
* Prop. 3 (`eq:51`–`eq:52`, lines 819–825): `lyapunovEquivConst`, `theta1Const`, `theta2Const`.
* Prop. 4 (`eq:59`, line 888; `eq:108`, `eq:112`, `eq:115`): `auxTraceConstC1`,
  `auxBoundConst`, `auxBoundConst_sq_le`.
* Lemma 1 (`\label{l1}`, `eq:69`, `eq:81`–`eq:90`, lines 1035–1265): `bulkDecayRate`,
  `lemma1Coeff*`, `multiplierBoundaryForm`, `multiplierBoundaryForm_le_lemma1`.
* Lemma 2 (`\label{l2}`, `eq:91`–`eq:97`, lines 1270–1313): `lyapunovBoundaryConstC0`,
  `lyapunovDampingPenalty`, `multiplierBoundaryForm_add_delay_le_C0`, `lyapunovEpsBound`,
  `IsAdmissibleLyapunovEps`, `canonicalLyapunovEps`, `lyapunov_deriv_boundary_le_C0`.
* Lemma 3 (`\label{l3}`, `eq:97a`–`eq:99`, `eq:107`–`eq:117`, lines 1426–1670) & Theorem 2
  (`\label{th2}`, `eq:120`–`eq:123`, lines 1700–1798): `obsDeltaConst`, `obsConstC2`,
  `obsConstC3`, `abs_inner_le_obsConstC3_mul`, `obs_boundary_pairing_le`,
  `obs_velocity_pairing_le`, `canonicalTildeDelta`, `decayConstM`,
  `integral_energy_le_decayConstM_mul`.

## Formalization Notes

In Lemma 1, passing from `eq:90` to `eq:69` omits
`+(bulkDecayRate σ q₀ q₂ τ / 2) * (κ_b * u(1, t)² + κ_r * u_x(1, t)²)` from `E(t)` (`eq:39`)
when `κ_b > 0` or `κ_r > 0`. Theorem `multiplierBoundaryForm_add_delay_le_C0` proves from
`eq:81` and `eq:89` that `(39 / 40) * C₀` dominates this boundary form, so Lemma 2
(`eq:91`–`eq:92`) and Theorem 2 (`eq:119`–`eq:123`) hold verbatim with unmodified `C₀` and
`M_{κ_b,κ_r}` for sufficiently small `ε > 0`.
-/

public section
noncomputable section
namespace Papers.arxiv_2512_18179

open MeasureTheory Set

/-- Interval Sobolev space `W^{1,∞}(0, 1)` used for admissible axial force profiles. -/
abbrev W1Inf := TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤

/-! ### 1. Proposition 3 Lyapunov equivalence constants (`eq:51`–`eq:52`) -/

/-- Perturbed Lyapunov equivalence constant `2 * max 1 (max (1 + Υ/4) ((1/q₀)*(1 + Υ/8)))`. -/
def lyapunovEquivConst (σ : ℝ → ℝ) (q₀ q₂ : ℝ) : ℝ :=
  2 * max 1 (max (1 + upsilonConst σ q₀ q₂ / 4) ((1 / q₀) * (1 + upsilonConst σ q₀ q₂ / 8)))
theorem lyapunovEquivConst_def : lyapunovEquivConst = fun σ q₀ q₂ ↦ 2 * max 1
    (max (1 + upsilonConst σ q₀ q₂ / 4) ((1 / q₀) * (1 + upsilonConst σ q₀ q₂ / 8))) := by rfl
@[simp, grind =] theorem lyapunovEquivConst_apply (σ : ℝ → ℝ) (q₀ q₂ : ℝ) :
    lyapunovEquivConst σ q₀ q₂ = 2 * max 1
      (max (1 + upsilonConst σ q₀ q₂ / 4) ((1 / q₀) * (1 + upsilonConst σ q₀ q₂ / 8))) := by rfl
/-- Lower bound `2 ≤ lyapunovEquivConst σ q₀ q₂`. -/
theorem two_le_lyapunovEquivConst (σ : ℝ → ℝ) (q₀ q₂ : ℝ) : 2 ≤ lyapunovEquivConst σ q₀ q₂ := by
  rw [lyapunovEquivConst_apply]; linarith [le_max_left (1 : ℝ)
    (max (1 + upsilonConst σ q₀ q₂ / 4) ((1 / q₀) * (1 + upsilonConst σ q₀ q₂ / 8)))]
/-- Strict positivity of `lyapunovEquivConst σ q₀ q₂`. -/
theorem lyapunovEquivConst_pos (σ : ℝ → ℝ) (q₀ q₂ : ℝ) : 0 < lyapunovEquivConst σ q₀ q₂ :=
  two_pos.trans_le (two_le_lyapunovEquivConst σ q₀ q₂)
/-- Transport weight domination `1 ≤ lyapunovEquivConst σ q₀ q₂ / 2`. -/
theorem one_le_lyapunovEquivConst_div_two (σ : ℝ → ℝ) (q₀ q₂ : ℝ) :
    1 ≤ lyapunovEquivConst σ q₀ q₂ / 2 := by linarith [two_le_lyapunovEquivConst σ q₀ q₂]
/-- Kinetic-energy multiplier bound `1 + Υ / 4 ≤ lyapunovEquivConst σ q₀ q₂ / 2`. -/
theorem one_add_upsilonConst_div_four_le (σ : ℝ → ℝ) (q₀ q₂ : ℝ) :
    1 + upsilonConst σ q₀ q₂ / 4 ≤ lyapunovEquivConst σ q₀ q₂ / 2 := by
  rw [lyapunovEquivConst_apply, mul_div_cancel_left₀ _ two_ne_zero]
  exact (le_max_left _ _).trans (le_max_right _ _)
/-- Axial-energy multiplier bound `(1 / q₀) * (1 + Υ / 8) ≤ lyapunovEquivConst σ q₀ q₂ / 2`. -/
theorem inv_mul_one_add_upsilonConst_div_eight_le (σ : ℝ → ℝ) (q₀ q₂ : ℝ) :
    (1 / q₀) * (1 + upsilonConst σ q₀ q₂ / 8) ≤ lyapunovEquivConst σ q₀ q₂ / 2 := by
  rw [lyapunovEquivConst_apply, mul_div_cancel_left₀ _ two_ne_zero]
  exact (le_max_right _ _).trans (le_max_right _ _)

/-- Lower Lyapunov–energy equivalence factor `1 - ε * C_Υ`. -/
def theta1Const (σ : ℝ → ℝ) (q₀ q₂ ε : ℝ) : ℝ := 1 - ε * lyapunovEquivConst σ q₀ q₂
theorem theta1Const_def : theta1Const = fun σ q₀ q₂ ε ↦ 1 - ε * lyapunovEquivConst σ q₀ q₂ :=
  by rfl
@[simp, grind =] theorem theta1Const_apply (σ : ℝ → ℝ) (q₀ q₂ ε : ℝ) :
    theta1Const σ q₀ q₂ ε = 1 - ε * lyapunovEquivConst σ q₀ q₂ := by rfl
/-- Upper Lyapunov–energy equivalence factor `1 + ε * C_Υ`. -/
def theta2Const (σ : ℝ → ℝ) (q₀ q₂ ε : ℝ) : ℝ := 1 + ε * lyapunovEquivConst σ q₀ q₂
theorem theta2Const_def : theta2Const = fun σ q₀ q₂ ε ↦ 1 + ε * lyapunovEquivConst σ q₀ q₂ :=
  by rfl
@[simp, grind =] theorem theta2Const_apply (σ : ℝ → ℝ) (q₀ q₂ ε : ℝ) :
    theta2Const σ q₀ q₂ ε = 1 + ε * lyapunovEquivConst σ q₀ q₂ := by rfl
/-- Strict positivity of `theta1Const σ q₀ q₂ ε` whenever `ε < (lyapunovEquivConst σ q₀ q₂)⁻¹`. -/
theorem theta1Const_pos {σ : ℝ → ℝ} {q₀ q₂ ε : ℝ} (hε : ε < (lyapunovEquivConst σ q₀ q₂)⁻¹) :
    0 < theta1Const σ q₀ q₂ ε := by
  have hC := lyapunovEquivConst_pos σ q₀ q₂
  rw [theta1Const_apply]
  linarith [(mul_lt_mul_of_pos_right hε hC).trans_eq (inv_mul_cancel₀ hC.ne')]
/-- Strict lower bound `1 < theta2Const σ q₀ q₂ ε` for `0 < ε`. -/
theorem one_lt_theta2Const (σ : ℝ → ℝ) (q₀ q₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    1 < theta2Const σ q₀ q₂ ε := by
  rw [theta2Const_apply]; linarith [mul_pos hε (lyapunovEquivConst_pos σ q₀ q₂)]
/-- Strict positivity of `theta2Const σ q₀ q₂ ε` for `0 ≤ ε`. -/
theorem theta2Const_pos (σ : ℝ → ℝ) (q₀ q₂ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    0 < theta2Const σ q₀ q₂ ε := by
  rw [theta2Const_apply]; linarith [mul_nonneg hε (lyapunovEquivConst_pos σ q₀ q₂).le]
/-- Ordering `theta1Const σ q₀ q₂ ε ≤ theta2Const σ q₀ q₂ ε` for `0 ≤ ε`. -/
theorem theta1Const_le_theta2Const (σ : ℝ → ℝ) (q₀ q₂ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    theta1Const σ q₀ q₂ ε ≤ theta2Const σ q₀ q₂ ε := by
  rw [theta1Const_apply, theta2Const_apply]
  linarith [mul_nonneg hε (lyapunovEquivConst_pos σ q₀ q₂).le]

/-! ### 2. Proposition 4 auxiliary elliptic BVP constants (`eq:59`) -/

private lemma le_sq_sqrt (x : ℝ) : x ≤ (Real.sqrt x) ^ 2 := by
  rcases le_total 0 x with hx | hx; exacts [(Real.sq_sqrt hx).ge, hx.trans (sq_nonneg _)]
private lemma young_abs {a b c : ℝ} (hc : 0 < c) :
    |a * b| ≤ a ^ 2 / (2 * c) + (c / 2) * b ^ 2 := by
  have hcne := hc.ne'
  have hid : a ^ 2 / (2 * c) + (c / 2) * b ^ 2 - |a * b| = (|a| - c * |b|) ^ 2 / (2 * c) := by
    rw [abs_mul]; field_simp; nlinarith [sq_abs a, sq_abs b]
  linarith [show 0 ≤ (|a| - c * |b|) ^ 2 / (2 * c) by positivity]

/-- Auxiliary right-endpoint trace constant `√(2 * max (1 / q₀) (1 / (σ(1) * (2 - K_σ))))`. -/
def auxTraceConstC1 (σ : ℝ → ℝ) (q₀ : ℝ) : ℝ :=
  Real.sqrt (2 * max (1 / q₀) (1 / (σ 1 * (2 - degeneracyConst σ))))
theorem auxTraceConstC1_def : auxTraceConstC1 = fun σ q₀ ↦
    Real.sqrt (2 * max (1 / q₀) (1 / (σ 1 * (2 - degeneracyConst σ)))) := by rfl
@[simp, grind =] theorem auxTraceConstC1_apply (σ : ℝ → ℝ) (q₀ : ℝ) : auxTraceConstC1 σ q₀ =
    Real.sqrt (2 * max (1 / q₀) (1 / (σ 1 * (2 - degeneracyConst σ)))) := by rfl
/-- Nonnegativity of `auxTraceConstC1 σ q₀`. -/
theorem auxTraceConstC1_nonneg (σ : ℝ → ℝ) (q₀ : ℝ) : 0 ≤ auxTraceConstC1 σ q₀ := Real.sqrt_nonneg _
/-- Strict positivity of `auxTraceConstC1 σ q₀` for any degenerate weight `σ`. -/
theorem auxTraceConstC1_pos {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) (q₀ : ℝ) :
    0 < auxTraceConstC1 σ q₀ := Real.sqrt_pos.mpr (mul_pos two_pos ((one_div_pos.mpr
  (mul_pos hσ.apply_one_pos hσ.two_sub_degeneracyConst_pos)).trans_le (le_max_right _ _)))
/-- Square identity `(auxTraceConstC1 σ q₀)² = 2 * max (1 / q₀) (1 / (σ(1) * (2 - K_σ)))`. -/
theorem auxTraceConstC1_sq {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) (q₀ : ℝ) :
    (auxTraceConstC1 σ q₀) ^ 2 = 2 * max (1 / q₀) (1 / (σ 1 * (2 - degeneracyConst σ))) :=
  Real.sq_sqrt (mul_nonneg zero_le_two ((one_div_pos.mpr (mul_pos hσ.apply_one_pos
    hσ.two_sub_degeneracyConst_pos)).le.trans (le_max_right _ _)))
/-- Axial component bound `2 / q₀ ≤ (auxTraceConstC1 σ q₀)²`. -/
theorem two_div_q₀_le_auxTraceConstC1_sq (σ : ℝ → ℝ) (q₀ : ℝ) :
    2 / q₀ ≤ (auxTraceConstC1 σ q₀) ^ 2 := by
  rw [auxTraceConstC1_apply, show (2 : ℝ) / q₀ = 2 * (1 / q₀) by ring]
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two).trans (le_sq_sqrt _)
/-- Flexural weight component bound `2 / (σ(1) * (2 - K_σ)) ≤ (auxTraceConstC1 σ q₀)²`. -/
theorem two_div_sigma_le_auxTraceConstC1_sq (σ : ℝ → ℝ) (q₀ : ℝ) :
    2 / (σ 1 * (2 - degeneracyConst σ)) ≤ (auxTraceConstC1 σ q₀) ^ 2 := by
  rw [auxTraceConstC1_apply, show (2 : ℝ) / (σ 1 * (2 - degeneracyConst σ)) =
    2 * (1 / (σ 1 * (2 - degeneracyConst σ))) by ring]
  exact (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two).trans (le_sq_sqrt _)

/-- Auxiliary elliptic boundary-data norm constant `|λ| * √(1 / q₀) + |μ| * C₁`. -/
def auxBoundConst (σ : ℝ → ℝ) (q₀ lam mu : ℝ) : ℝ :=
  |lam| * Real.sqrt (1 / q₀) + |mu| * auxTraceConstC1 σ q₀
theorem auxBoundConst_def : auxBoundConst = fun σ q₀ lam mu ↦
    |lam| * Real.sqrt (1 / q₀) + |mu| * auxTraceConstC1 σ q₀ := by rfl
@[simp, grind =] theorem auxBoundConst_apply (σ : ℝ → ℝ) (q₀ lam mu : ℝ) :
    auxBoundConst σ q₀ lam mu = |lam| * Real.sqrt (1 / q₀) + |mu| * auxTraceConstC1 σ q₀ := by rfl
/-- Nonnegativity of `auxBoundConst σ q₀ lam mu`. -/
theorem auxBoundConst_nonneg (σ : ℝ → ℝ) (q₀ lam mu : ℝ) : 0 ≤ auxBoundConst σ q₀ lam mu :=
  add_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
    (mul_nonneg (abs_nonneg _) (auxTraceConstC1_nonneg σ q₀))
/-- Quadratic Cauchy–Schwarz bound `(auxBoundConst σ q₀ lam mu)² ≤ 2 * (lam² / q₀ + C₁² * mu²)`. -/
theorem auxBoundConst_sq_le (σ : ℝ → ℝ) {q₀ : ℝ} (hq₀ : 0 < q₀) (lam mu : ℝ) :
    (auxBoundConst σ q₀ lam mu) ^ 2 ≤
      2 * ((1 / q₀) * lam ^ 2 + (auxTraceConstC1 σ q₀) ^ 2 * mu ^ 2) := by
  have hAB : (|lam| * Real.sqrt (1 / q₀) + |mu| * auxTraceConstC1 σ q₀) ^ 2 ≤
      2 * ((|lam| * Real.sqrt (1 / q₀)) ^ 2 + (|mu| * auxTraceConstC1 σ q₀) ^ 2) := by
    nlinarith [sq_nonneg (|lam| * Real.sqrt (1 / q₀) - |mu| * auxTraceConstC1 σ q₀)]
  rw [mul_pow, sq_abs, Real.sq_sqrt (one_div_pos.mpr hq₀).le, mul_pow, sq_abs] at hAB
  rw [auxBoundConst_apply]; linarith

/-! ### 3. Multiplier bulk decay rate, boundary quadratic algebra, and perturbation range -/

/-- Bulk energy multiplier decay rate `min (2 - Υ_{σ,q}) (4 * exp (-2 * τ))`. -/
def bulkDecayRate (σ : ℝ → ℝ) (q₀ q₂ τ : ℝ) : ℝ :=
  min (2 - upsilonConst σ q₀ q₂) (4 * Real.exp (-2 * τ))
theorem bulkDecayRate_def : bulkDecayRate = fun σ q₀ q₂ τ ↦
    min (2 - upsilonConst σ q₀ q₂) (4 * Real.exp (-2 * τ)) := by rfl
@[simp, grind =] theorem bulkDecayRate_apply (σ : ℝ → ℝ) (q₀ q₂ τ : ℝ) :
    bulkDecayRate σ q₀ q₂ τ = min (2 - upsilonConst σ q₀ q₂) (4 * Real.exp (-2 * τ)) := by rfl
/-- Strict positivity of `bulkDecayRate σ q₀ q₂ τ` whenever `upsilonConst σ q₀ q₂ < 2`. -/
theorem bulkDecayRate_pos_of_lt_two {σ : ℝ → ℝ} {q₀ q₂ : ℝ} (hups : upsilonConst σ q₀ q₂ < 2)
    (τ : ℝ) : 0 < bulkDecayRate σ q₀ q₂ τ :=
  lt_min (sub_pos.mpr hups) (mul_pos (by norm_num) (Real.exp_pos _))
/-- Strict positivity of `bulkDecayRate` for degenerate weight `σ` with `q₂ / q₀ < 2`. -/
theorem bulkDecayRate_pos {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) {q₀ q₂ : ℝ}
    (hratio : q₂ / q₀ < 2) (τ : ℝ) : 0 < bulkDecayRate σ q₀ q₂ τ :=
  bulkDecayRate_pos_of_lt_two ((upsilonConst_lt_two_iff hσ).mpr hratio) τ
/-- Upper bound `bulkDecayRate σ q₀ q₂ τ ≤ 2 - upsilonConst σ q₀ q₂`. -/
theorem bulkDecayRate_le_two_sub_upsilonConst (σ : ℝ → ℝ) (q₀ q₂ τ : ℝ) :
    bulkDecayRate σ q₀ q₂ τ ≤ 2 - upsilonConst σ q₀ q₂ := min_le_left _ _
/-- Upper bound `bulkDecayRate σ q₀ q₂ τ ≤ 4 * exp (-2 * τ)`. -/
theorem bulkDecayRate_le_four_mul_exp (σ : ℝ → ℝ) (q₀ q₂ τ : ℝ) :
    bulkDecayRate σ q₀ q₂ τ ≤ 4 * Real.exp (-2 * τ) := min_le_right _ _

/-- Boundary slope-squared coefficient in the spatial multiplier estimate. -/
def lemma1CoeffUxSq (σ : ℝ → ℝ) (q : W1Inf) (q₀ q₂ κ_r : ℝ) : ℝ :=
  (2 / σ 1 + (1 / qAt1 q) * (2 + upsilonConst σ q₀ q₂ / 2)) * κ_r ^ 2 +
    (3 / 2 + upsilonConst σ q₀ q₂ / 4) * qAt1 q
theorem lemma1CoeffUxSq_def : lemma1CoeffUxSq = fun σ q q₀ q₂ κ_r ↦
    (2 / σ 1 + (1 / qAt1 q) * (2 + upsilonConst σ q₀ q₂ / 2)) * κ_r ^ 2 +
      (3 / 2 + upsilonConst σ q₀ q₂ / 4) * qAt1 q := by rfl
@[simp, grind =] theorem lemma1CoeffUxSq_apply (σ : ℝ → ℝ) (q : W1Inf) (q₀ q₂ κ_r : ℝ) :
    lemma1CoeffUxSq σ q q₀ q₂ κ_r =
      (2 / σ 1 + (1 / qAt1 q) * (2 + upsilonConst σ q₀ q₂ / 2)) * κ_r ^ 2 +
        (3 / 2 + upsilonConst σ q₀ q₂ / 4) * qAt1 q := by rfl

/-- Boundary angular-velocity-squared coefficient in the spatial multiplier estimate. -/
def lemma1CoeffUxtSq (σ : ℝ → ℝ) (q : W1Inf) (q₀ q₂ κ_a : ℝ) : ℝ :=
  (2 / σ 1 + (1 / qAt1 q) * (2 + upsilonConst σ q₀ q₂ / 2)) * κ_a ^ 2
theorem lemma1CoeffUxtSq_def : lemma1CoeffUxtSq = fun σ q q₀ q₂ κ_a ↦
    (2 / σ 1 + (1 / qAt1 q) * (2 + upsilonConst σ q₀ q₂ / 2)) * κ_a ^ 2 := by rfl
@[simp, grind =] theorem lemma1CoeffUxtSq_apply (σ : ℝ → ℝ) (q : W1Inf) (q₀ q₂ κ_a : ℝ) :
    lemma1CoeffUxtSq σ q q₀ q₂ κ_a =
      (2 / σ 1 + (1 / qAt1 q) * (2 + upsilonConst σ q₀ q₂ / 2)) * κ_a ^ 2 := by rfl

/-- Delayed boundary velocity-squared coefficient in the perturbed functional derivative. -/
def lemma1CoeffDelayedSq (q : W1Inf) (κ_d γ τ : ℝ) : ℝ :=
  (3 / qAt1 q) * κ_d ^ 2 - γ * Real.exp (-2 * τ)
theorem lemma1CoeffDelayedSq_def : lemma1CoeffDelayedSq =
    fun q κ_d γ τ ↦ (3 / qAt1 q) * κ_d ^ 2 - γ * Real.exp (-2 * τ) := by rfl
@[simp, grind =] theorem lemma1CoeffDelayedSq_apply (q : W1Inf) (κ_d γ τ : ℝ) :
    lemma1CoeffDelayedSq q κ_d γ τ = (3 / qAt1 q) * κ_d ^ 2 - γ * Real.exp (-2 * τ) := by rfl

/-- Instantaneous boundary velocity-squared coefficient in the perturbed functional derivative. -/
def lemma1CoeffVelSq (q : W1Inf) (κ_v γ : ℝ) : ℝ := 1 + γ + (3 / qAt1 q) * κ_v ^ 2
theorem lemma1CoeffVelSq_def :
    lemma1CoeffVelSq = fun q κ_v γ ↦ 1 + γ + (3 / qAt1 q) * κ_v ^ 2 := by rfl
@[simp, grind =] theorem lemma1CoeffVelSq_apply (q : W1Inf) (κ_v γ : ℝ) :
    lemma1CoeffVelSq q κ_v γ = 1 + γ + (3 / qAt1 q) * κ_v ^ 2 := by rfl

/-- Boundary deflection-squared coefficient in the spatial multiplier estimate. -/
def lemma1CoeffUSq (σ : ℝ → ℝ) (q : W1Inf) (q₀ q₂ κ_b : ℝ) : ℝ :=
  (3 / qAt1 q) * κ_b ^ 2 + (qAt1 q / 4) * (upsilonConst σ q₀ q₂) ^ 2
theorem lemma1CoeffUSq_def : lemma1CoeffUSq = fun σ q q₀ q₂ κ_b ↦
    (3 / qAt1 q) * κ_b ^ 2 + (qAt1 q / 4) * (upsilonConst σ q₀ q₂) ^ 2 := by rfl
@[simp, grind =] theorem lemma1CoeffUSq_apply (σ : ℝ → ℝ) (q : W1Inf) (q₀ q₂ κ_b : ℝ) :
    lemma1CoeffUSq σ q q₀ q₂ κ_b =
      (3 / qAt1 q) * κ_b ^ 2 + (qAt1 q / 4) * (upsilonConst σ q₀ q₂) ^ 2 := by rfl

/-- Boundary observability weight constant `C₀` governing the `u(1, t)² + u_x(1, t)²`
remainder. -/
def lyapunovBoundaryConstC0 (σ : ℝ → ℝ) (q : W1Inf) (q₀ q₂ κ_b κ_r : ℝ) : ℝ :=
  max (lemma1CoeffUSq σ q q₀ q₂ κ_b) (lemma1CoeffUxSq σ q q₀ q₂ κ_r)
theorem lyapunovBoundaryConstC0_def : lyapunovBoundaryConstC0 = fun σ q q₀ q₂ κ_b κ_r ↦
    max (lemma1CoeffUSq σ q q₀ q₂ κ_b) (lemma1CoeffUxSq σ q q₀ q₂ κ_r) := by rfl
@[simp, grind =] theorem lyapunovBoundaryConstC0_apply (σ : ℝ → ℝ) (q : W1Inf)
    (q₀ q₂ κ_b κ_r : ℝ) : lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r =
      max (lemma1CoeffUSq σ q q₀ q₂ κ_b) (lemma1CoeffUxSq σ q q₀ q₂ κ_r) := by rfl
/-- Expanded maximum formula for `lyapunovBoundaryConstC0`. -/
theorem lyapunovBoundaryConstC0_eq_max (σ : ℝ → ℝ) (q : W1Inf) (q₀ q₂ κ_b κ_r : ℝ) :
    lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r =
      max ((3 / qAt1 q) * κ_b ^ 2 + (qAt1 q / 4) * (upsilonConst σ q₀ q₂) ^ 2)
        ((2 / σ 1 + (1 / qAt1 q) * (2 + upsilonConst σ q₀ q₂ / 2)) * κ_r ^ 2 +
          (3 / 2 + upsilonConst σ q₀ q₂ / 4) * qAt1 q) := by rfl
/-- Component bound `lemma1CoeffUSq ≤ lyapunovBoundaryConstC0`. -/
theorem lemma1CoeffUSq_le_lyapunovBoundaryConstC0 (σ : ℝ → ℝ) (q : W1Inf) (q₀ q₂ κ_b κ_r : ℝ) :
    lemma1CoeffUSq σ q q₀ q₂ κ_b ≤ lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r := le_max_left _ _
/-- Component bound `lemma1CoeffUxSq ≤ lyapunovBoundaryConstC0`. -/
theorem lemma1CoeffUxSq_le_lyapunovBoundaryConstC0 (σ : ℝ → ℝ) (q : W1Inf) (q₀ q₂ κ_b κ_r : ℝ) :
    lemma1CoeffUxSq σ q q₀ q₂ κ_r ≤ lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r := le_max_right _ _
/-- Strict positivity of `lyapunovBoundaryConstC0`. -/
theorem lyapunovBoundaryConstC0_pos {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) {q : W1Inf}
    {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) (κ_b κ_r : ℝ) :
    0 < lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r := by
  have hQ := hq.qAt1_pos; have hups := upsilonConst_pos hσ q₀ q₂
  have hU : 0 < lemma1CoeffUSq σ q q₀ q₂ κ_b := by rw [lemma1CoeffUSq_apply]; positivity
  exact hU.trans_le (lemma1CoeffUSq_le_lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r)

/-- Exact boundary quadratic form in the spatial multiplier identity after substituting the
closed-loop moment and shear feedback laws at `x = 1`. -/
def multiplierBoundaryForm (σ : ℝ → ℝ) (q : W1Inf)
    (q₀ q₂ κ_r κ_v κ_b κ_a κ_d u₁ ux₁ ut₁ w₁ uxt₁ : ℝ) : ℝ :=
  qAt1 q * ux₁ ^ 2 + ut₁ ^ 2 + (κ_r * ux₁ + κ_a * uxt₁) ^ 2 / σ 1 -
    2 * (qAt1 q * ux₁ + κ_v * ut₁ + κ_d * w₁ + κ_b * u₁) * ux₁ -
    (2 + upsilonConst σ q₀ q₂ / 2) * (κ_r * ux₁ + κ_a * uxt₁) * ux₁ -
    (upsilonConst σ q₀ q₂ / 2) * (κ_v * ut₁ + κ_d * w₁ + κ_b * u₁) * u₁
theorem multiplierBoundaryForm_def :
    multiplierBoundaryForm = fun σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d u₁ ux₁ ut₁ w₁ uxt₁ ↦
      qAt1 q * ux₁ ^ 2 + ut₁ ^ 2 + (κ_r * ux₁ + κ_a * uxt₁) ^ 2 / σ 1 -
        2 * (qAt1 q * ux₁ + κ_v * ut₁ + κ_d * w₁ + κ_b * u₁) * ux₁ -
        (2 + upsilonConst σ q₀ q₂ / 2) * (κ_r * ux₁ + κ_a * uxt₁) * ux₁ -
        (upsilonConst σ q₀ q₂ / 2) * (κ_v * ut₁ + κ_d * w₁ + κ_b * u₁) * u₁ := by rfl
@[simp, grind =] theorem multiplierBoundaryForm_apply (σ : ℝ → ℝ) (q : W1Inf)
    (q₀ q₂ κ_r κ_v κ_b κ_a κ_d u₁ ux₁ ut₁ w₁ uxt₁ : ℝ) :
    multiplierBoundaryForm σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d u₁ ux₁ ut₁ w₁ uxt₁ =
      qAt1 q * ux₁ ^ 2 + ut₁ ^ 2 + (κ_r * ux₁ + κ_a * uxt₁) ^ 2 / σ 1 -
        2 * (qAt1 q * ux₁ + κ_v * ut₁ + κ_d * w₁ + κ_b * u₁) * ux₁ -
        (2 + upsilonConst σ q₀ q₂ / 2) * (κ_r * ux₁ + κ_a * uxt₁) * ux₁ -
        (upsilonConst σ q₀ q₂ / 2) * (κ_v * ut₁ + κ_d * w₁ + κ_b * u₁) * u₁ := by rfl

private lemma multiplier_le_lemma1_aux {σ₁ Q Υ : ℝ} (hσ1 : 0 < σ₁) (hQ : 0 < Q) (hups : 0 ≤ Υ)
    (κ_r κ_v κ_b κ_a κ_d u₁ ux₁ ut₁ w₁ uxt₁ : ℝ) :
    Q * ux₁ ^ 2 + ut₁ ^ 2 + (κ_r * ux₁ + κ_a * uxt₁) ^ 2 / σ₁ -
        2 * (Q * ux₁ + κ_v * ut₁ + κ_d * w₁ + κ_b * u₁) * ux₁ -
        (2 + Υ / 2) * (κ_r * ux₁ + κ_a * uxt₁) * ux₁ -
        (Υ / 2) * (κ_v * ut₁ + κ_d * w₁ + κ_b * u₁) * u₁ ≤
      (1 + (3 / Q) * κ_v ^ 2) * ut₁ ^ 2 +
        ((2 / σ₁ + (1 / Q) * (2 + Υ / 2)) * κ_r ^ 2 + (3 / 2 + Υ / 4) * Q) * ux₁ ^ 2 +
        ((2 / σ₁ + (1 / Q) * (2 + Υ / 2)) * κ_a ^ 2) * uxt₁ ^ 2 +
        ((3 / Q) * κ_b ^ 2 + (Q / 4) * Υ ^ 2) * u₁ ^ 2 + (3 / Q) * κ_d ^ 2 * w₁ ^ 2 := by
  have hσne := hσ1.ne'; have hQne := hQ.ne'
  set D := (1 + (3 / Q) * κ_v ^ 2) * ut₁ ^ 2 +
      ((2 / σ₁ + (1 / Q) * (2 + Υ / 2)) * κ_r ^ 2 + (3 / 2 + Υ / 4) * Q) * ux₁ ^ 2 +
      ((2 / σ₁ + (1 / Q) * (2 + Υ / 2)) * κ_a ^ 2) * uxt₁ ^ 2 +
      ((3 / Q) * κ_b ^ 2 + (Q / 4) * Υ ^ 2) * u₁ ^ 2 + (3 / Q) * κ_d ^ 2 * w₁ ^ 2 -
      (Q * ux₁ ^ 2 + ut₁ ^ 2 + (κ_r * ux₁ + κ_a * uxt₁) ^ 2 / σ₁ -
        2 * (Q * ux₁ + κ_v * ut₁ + κ_d * w₁ + κ_b * u₁) * ux₁ -
        (2 + Υ / 2) * (κ_r * ux₁ + κ_a * uxt₁) * ux₁ -
        (Υ / 2) * (κ_v * ut₁ + κ_d * w₁ + κ_b * u₁) * u₁)
  have hid : σ₁ * Q * D = Q * (κ_r * ux₁ - κ_a * uxt₁) ^ 2 + (σ₁ / 2) * (2 + Υ / 2) *
        ((κ_r * ux₁ + κ_a * uxt₁ + Q * ux₁) ^ 2 + (κ_r * ux₁ - κ_a * uxt₁) ^ 2) +
      (σ₁ / 2) * ((κ_v * ut₁ + κ_d * w₁ + κ_b * u₁ + Q * ux₁) ^ 2 +
        (κ_v * ut₁ + κ_d * w₁ + κ_b * u₁ + Q * ((Υ / 2) * u₁ + ux₁)) ^ 2 +
        2 * ((κ_v * ut₁ - κ_d * w₁) ^ 2 + (κ_d * w₁ - κ_b * u₁) ^ 2 +
          (κ_b * u₁ - κ_v * ut₁) ^ 2) + Q ^ 2 * ((Υ / 2) * u₁ - ux₁) ^ 2) := by
    dsimp [D]; field_simp; ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (by rw [hid]; positivity) (mul_pos hσ1 hQ))

/-- Young-inequality diagonalization of `multiplierBoundaryForm` into separated squares. -/
theorem multiplierBoundaryForm_le_lemma1 {σ : ℝ → ℝ} (hσ1 : 0 < σ 1) {q : W1Inf}
    (hQ : 0 < qAt1 q) {q₀ q₂ : ℝ} (hups : 0 ≤ upsilonConst σ q₀ q₂)
    (κ_r κ_v κ_b κ_a κ_d u₁ ux₁ ut₁ w₁ uxt₁ : ℝ) :
    multiplierBoundaryForm σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d u₁ ux₁ ut₁ w₁ uxt₁ ≤
      (1 + (3 / qAt1 q) * κ_v ^ 2) * ut₁ ^ 2 +
        lemma1CoeffUxSq σ q q₀ q₂ κ_r * ux₁ ^ 2 + lemma1CoeffUxtSq σ q q₀ q₂ κ_a * uxt₁ ^ 2 +
        lemma1CoeffUSq σ q q₀ q₂ κ_b * u₁ ^ 2 + (3 / qAt1 q) * κ_d ^ 2 * w₁ ^ 2 :=
  multiplier_le_lemma1_aux hσ1 hQ hups κ_r κ_v κ_b κ_a κ_d u₁ ux₁ ut₁ w₁ uxt₁

/-- Combined spatial-multiplier and transport-delay boundary estimate. -/
theorem multiplierBoundaryForm_add_delay_le_lemma1 {σ : ℝ → ℝ} (hσ1 : 0 < σ 1) {q : W1Inf}
    (hQ : 0 < qAt1 q) {q₀ q₂ : ℝ} (hups : 0 ≤ upsilonConst σ q₀ q₂)
    (κ_r κ_v κ_b κ_a κ_d γ τ u₁ ux₁ ut₁ w₁ uxt₁ : ℝ) :
    multiplierBoundaryForm σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d u₁ ux₁ ut₁ w₁ uxt₁ +
        γ * (ut₁ ^ 2 - Real.exp (-2 * τ) * w₁ ^ 2) ≤
      lemma1CoeffVelSq q κ_v γ * ut₁ ^ 2 + lemma1CoeffUxSq σ q q₀ q₂ κ_r * ux₁ ^ 2 +
        lemma1CoeffUxtSq σ q q₀ q₂ κ_a * uxt₁ ^ 2 + lemma1CoeffUSq σ q q₀ q₂ κ_b * u₁ ^ 2 +
        lemma1CoeffDelayedSq q κ_d γ τ * w₁ ^ 2 := by
  rw [lemma1CoeffVelSq_apply, lemma1CoeffDelayedSq_apply]
  linarith [multiplierBoundaryForm_le_lemma1 hσ1 hQ hups κ_r κ_v κ_b κ_a κ_d u₁ ux₁ ut₁ w₁ uxt₁]

/-- Boundary damping penalty coefficient absorbing `(u_t(1), w(1), u_{xt}(1))` cross terms. -/
def lyapunovDampingPenalty (σ : ℝ → ℝ) (q : W1Inf)
    (q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ : ℝ) : ℝ :=
  max (1 + γ + (5 * (upsilonConst σ q₀ q₂) ^ 2 + 120) * κ_v ^ 2 /
        lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r)
    (max ((5 * (upsilonConst σ q₀ q₂) ^ 2 + 120) * κ_d ^ 2 /
          lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r)
      (κ_a ^ 2 / σ 1 + 30 * (2 * κ_r / σ 1 - (2 + upsilonConst σ q₀ q₂ / 2)) ^ 2 * κ_a ^ 2 /
          lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r))
theorem lyapunovDampingPenalty_def :
    lyapunovDampingPenalty = fun σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ ↦
      max (1 + γ + (5 * (upsilonConst σ q₀ q₂) ^ 2 + 120) * κ_v ^ 2 /
            lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r)
        (max ((5 * (upsilonConst σ q₀ q₂) ^ 2 + 120) * κ_d ^ 2 /
              lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r)
          (κ_a ^ 2 / σ 1 + 30 * (2 * κ_r / σ 1 - (2 + upsilonConst σ q₀ q₂ / 2)) ^ 2 * κ_a ^ 2 /
              lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r)) := by rfl
@[simp, grind =] theorem lyapunovDampingPenalty_apply (σ : ℝ → ℝ) (q : W1Inf)
    (q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ : ℝ) :
    lyapunovDampingPenalty σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ =
      max (1 + γ + (5 * (upsilonConst σ q₀ q₂) ^ 2 + 120) * κ_v ^ 2 /
            lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r)
        (max ((5 * (upsilonConst σ q₀ q₂) ^ 2 + 120) * κ_d ^ 2 /
              lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r)
          (κ_a ^ 2 / σ 1 + 30 * (2 * κ_r / σ 1 - (2 + upsilonConst σ q₀ q₂ / 2)) ^ 2 * κ_a ^ 2 /
              lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r)) := by rfl
/-- Strict positivity of `lyapunovDampingPenalty`. -/
theorem lyapunovDampingPenalty_pos {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) {q : W1Inf}
    {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂)
    {κ_r κ_v κ_b κ_a κ_d τ γ : ℝ} (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) :
    0 < lyapunovDampingPenalty σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ := by
  have hC0 := lyapunovBoundaryConstC0_pos hσ hq κ_b κ_r
  have hfrac : 0 ≤ (5 * (upsilonConst σ q₀ q₂) ^ 2 + 120) * κ_v ^ 2 /
      lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r := by positivity
  rw [lyapunovDampingPenalty_apply]
  exact (by linarith [hg.γ_pos] : 0 < 1 + γ + _).trans_le (le_max_left _ _)

private lemma multiplier_add_delay_le_C0_aux {σ₁ Q Υ α₀ C₀ P expTerm κ_r κ_v κ_b κ_a κ_d γ : ℝ}
    (hσ1 : 0 < σ₁) (hQ : 0 < Q) (hups : 0 ≤ Υ) (hα : α₀ ≤ 2 - Υ) (hC0 : 0 < C₀)
    (hU : (3 / Q) * κ_b ^ 2 ≤ C₀) (hUx_q : (3 / 2) * Q ≤ C₀) (hUx_r : (2 / σ₁) * κ_r ^ 2 ≤ C₀)
    (hkr : 0 ≤ κ_r) (hkb : 0 ≤ κ_b) (hexp : 0 ≤ expTerm)
    (hP1 : 1 + γ + (5 * Υ ^ 2 + 120) * κ_v ^ 2 / C₀ ≤ P)
    (hP2 : (5 * Υ ^ 2 + 120) * κ_d ^ 2 / C₀ ≤ P)
    (hP3 : κ_a ^ 2 / σ₁ + 30 * (2 * κ_r / σ₁ - (2 + Υ / 2)) ^ 2 * κ_a ^ 2 / C₀ ≤ P)
    (u₁ ux₁ ut₁ w₁ uxt₁ : ℝ) :
    Q * ux₁ ^ 2 + ut₁ ^ 2 + (κ_r * ux₁ + κ_a * uxt₁) ^ 2 / σ₁ -
        2 * (Q * ux₁ + κ_v * ut₁ + κ_d * w₁ + κ_b * u₁) * ux₁ -
        (2 + Υ / 2) * (κ_r * ux₁ + κ_a * uxt₁) * ux₁ -
        (Υ / 2) * (κ_v * ut₁ + κ_d * w₁ + κ_b * u₁) * u₁ +
        (γ * ut₁ ^ 2 - expTerm * w₁ ^ 2) + (α₀ / 2) * (κ_b * u₁ ^ 2 + κ_r * ux₁ ^ 2) ≤
      C₀ * (u₁ ^ 2 + ux₁ ^ 2) + P * (ut₁ ^ 2 + w₁ ^ 2 + uxt₁ ^ 2) := by
  have hQne := hQ.ne'; have hσne := hσ1.ne'; have hC0ne := hC0.ne'
  have hkb_C0 : κ_b ≤ (19 / 40) * C₀ := by
    have hprod := mul_le_mul hU hUx_q (by positivity) hC0.le
    have hlhs : ((3 / Q) * κ_b ^ 2) * ((3 / 2) * Q) = (9 / 2) * κ_b ^ 2 := by field_simp; ring
    nlinarith [sq_nonneg κ_b]
  have hkr_C0 : κ_r ^ 2 / σ₁ ≤ (1 / 2) * C₀ := by
    linarith [show (2 / σ₁) * κ_r ^ 2 = 2 * (κ_r ^ 2 / σ₁) by ring]
  have hpart1 : -Q * ux₁ ^ 2 + (κ_r ^ 2 / σ₁) * ux₁ ^ 2 - 2 * κ_b * u₁ * ux₁ -
      (2 + Υ / 2 - α₀ / 2) * κ_r * ux₁ ^ 2 + (α₀ / 2 - Υ / 2) * κ_b * u₁ ^ 2 ≤
      (39 / 40) * C₀ * (u₁ ^ 2 + ux₁ ^ 2) := by
    have h1 : -Q * ux₁ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ux₁]
    have h2 : 0 ≤ (2 + Υ / 2 - α₀ / 2) * κ_r * ux₁ ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) hkr) (sq_nonneg _)
    have h3 : (α₀ / 2 - Υ / 2) * κ_b * u₁ ^ 2 ≤ κ_b * u₁ ^ 2 := by
      have hcoeff : α₀ / 2 - Υ / 2 ≤ 1 := by linarith
      rw [mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg hkb (sq_nonneg u₁)) hcoeff
    have h4 : -2 * κ_b * u₁ * ux₁ ≤ κ_b * (u₁ ^ 2 + ux₁ ^ 2) := by nlinarith [sq_nonneg (u₁ + ux₁)]
    have hbu := mul_le_mul_of_nonneg_right (by linarith : 2 * κ_b ≤ (39 / 40) * C₀) (sq_nonneg u₁)
    have hbux := mul_le_mul_of_nonneg_right
      (by linarith : κ_b + κ_r ^ 2 / σ₁ ≤ (39 / 40) * C₀) (sq_nonneg ux₁)
    linarith
  have hcross_u : -(Υ / 2) * (κ_v * ut₁ + κ_d * w₁) * u₁ ≤
      (1 / 40) * C₀ * u₁ ^ 2 + (5 * Υ ^ 2 / C₀) * (κ_v ^ 2 * ut₁ ^ 2 + κ_d ^ 2 * w₁ ^ 2) := by
    have hsq : 0 ≤ (((1 / 20) * C₀ * u₁ + (Υ / 2) * (κ_v * ut₁ + κ_d * w₁)) ^ 2 +
        (Υ / 2) ^ 2 * (κ_v * ut₁ - κ_d * w₁) ^ 2) / ((1 / 10) * C₀) := by positivity
    have hid : (1 / 40) * C₀ * u₁ ^ 2 + (5 * Υ ^ 2 / C₀) * (κ_v ^ 2 * ut₁ ^ 2 + κ_d ^ 2 * w₁ ^ 2) -
          (-(Υ / 2) * (κ_v * ut₁ + κ_d * w₁) * u₁) =
        (((1 / 20) * C₀ * u₁ + (Υ / 2) * (κ_v * ut₁ + κ_d * w₁)) ^ 2 +
          (Υ / 2) ^ 2 * (κ_v * ut₁ - κ_d * w₁) ^ 2) / ((1 / 10) * C₀) := by field_simp; ring
    linarith
  set B := -2 * κ_v * ut₁ - 2 * κ_d * w₁ + (2 * κ_r / σ₁ - (2 + Υ / 2)) * κ_a * uxt₁
  set R := (2 * κ_r / σ₁ - (2 + Υ / 2)) * κ_a * uxt₁
  have hcross_ux : B * ux₁ ≤ (1 / 40) * C₀ * ux₁ ^ 2 + (120 * κ_v ^ 2 / C₀) * ut₁ ^ 2 +
      (120 * κ_d ^ 2 / C₀) * w₁ ^ 2 +
      (30 * (2 * κ_r / σ₁ - (2 + Υ / 2)) ^ 2 * κ_a ^ 2 / C₀) * uxt₁ ^ 2 := by
    have hsq : 0 ≤ (((1 / 20) * C₀ * ux₁ - B) ^ 2 + ((-2 * κ_v * ut₁) - (-2 * κ_d * w₁)) ^ 2 +
        ((-2 * κ_d * w₁) - R) ^ 2 + (R - (-2 * κ_v * ut₁)) ^ 2) / ((1 / 10) * C₀) := by positivity
    have hid : (1 / 40) * C₀ * ux₁ ^ 2 + (120 * κ_v ^ 2 / C₀) * ut₁ ^ 2 +
          (120 * κ_d ^ 2 / C₀) * w₁ ^ 2 +
          (30 * (2 * κ_r / σ₁ - (2 + Υ / 2)) ^ 2 * κ_a ^ 2 / C₀) * uxt₁ ^ 2 - B * ux₁ =
        (((1 / 20) * C₀ * ux₁ - B) ^ 2 + ((-2 * κ_v * ut₁) - (-2 * κ_d * w₁)) ^ 2 +
          ((-2 * κ_d * w₁) - R) ^ 2 + (R - (-2 * κ_v * ut₁)) ^ 2) / ((1 / 10) * C₀) := by
      dsimp [B, R]; field_simp; ring
    linarith
  have hsplit : Q * ux₁ ^ 2 + ut₁ ^ 2 + (κ_r * ux₁ + κ_a * uxt₁) ^ 2 / σ₁ -
        2 * (Q * ux₁ + κ_v * ut₁ + κ_d * w₁ + κ_b * u₁) * ux₁ -
        (2 + Υ / 2) * (κ_r * ux₁ + κ_a * uxt₁) * ux₁ -
        (Υ / 2) * (κ_v * ut₁ + κ_d * w₁ + κ_b * u₁) * u₁ +
        (γ * ut₁ ^ 2 - expTerm * w₁ ^ 2) + (α₀ / 2) * (κ_b * u₁ ^ 2 + κ_r * ux₁ ^ 2) =
      (-Q * ux₁ ^ 2 + (κ_r ^ 2 / σ₁) * ux₁ ^ 2 - 2 * κ_b * u₁ * ux₁ -
          (2 + Υ / 2 - α₀ / 2) * κ_r * ux₁ ^ 2 + (α₀ / 2 - Υ / 2) * κ_b * u₁ ^ 2) +
        (-(Υ / 2) * (κ_v * ut₁ + κ_d * w₁) * u₁) + B * ux₁ +
        ((1 + γ) * ut₁ ^ 2 + (κ_a ^ 2 / σ₁) * uxt₁ ^ 2 - expTerm * w₁ ^ 2) := by
    dsimp [B]; field_simp; ring
  have hhexp : 0 ≤ expTerm * w₁ ^ 2 := mul_nonneg hexp (sq_nonneg _)
  have ht1 := mul_le_mul_of_nonneg_right hP1 (sq_nonneg ut₁)
  have ht2 := mul_le_mul_of_nonneg_right hP2 (sq_nonneg w₁)
  have ht3 := mul_le_mul_of_nonneg_right hP3 (sq_nonneg uxt₁)
  have hid2 : (1 + γ) * ut₁ ^ 2 + (5 * Υ ^ 2 / C₀) * (κ_v ^ 2 * ut₁ ^ 2 + κ_d ^ 2 * w₁ ^ 2) +
        (120 * κ_v ^ 2 / C₀) * ut₁ ^ 2 + (120 * κ_d ^ 2 / C₀) * w₁ ^ 2 +
        (κ_a ^ 2 / σ₁) * uxt₁ ^ 2 +
        (30 * (2 * κ_r / σ₁ - (2 + Υ / 2)) ^ 2 * κ_a ^ 2 / C₀) * uxt₁ ^ 2 =
      (1 + γ + (5 * Υ ^ 2 + 120) * κ_v ^ 2 / C₀) * ut₁ ^ 2 +
        ((5 * Υ ^ 2 + 120) * κ_d ^ 2 / C₀) * w₁ ^ 2 +
        (κ_a ^ 2 / σ₁ + 30 * (2 * κ_r / σ₁ - (2 + Υ / 2)) ^ 2 * κ_a ^ 2 / C₀) * uxt₁ ^ 2 := by
    ring
  linarith

/-- Sharp boundary quadratic-form bound showing that `C₀ * (u₁² + ux₁²)` dominates the full
multiplier boundary expression including `(bulkDecayRate / 2) * (κ_b * u₁² + κ_r * ux₁²)`. -/
theorem multiplierBoundaryForm_add_delay_le_C0 {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ)
    {q : W1Inf} {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂)
    {κ_r κ_v κ_b κ_a κ_d τ γ : ℝ} (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ)
    (u₁ ux₁ ut₁ w₁ uxt₁ : ℝ) :
    multiplierBoundaryForm σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d u₁ ux₁ ut₁ w₁ uxt₁ +
        γ * (ut₁ ^ 2 - Real.exp (-2 * τ) * w₁ ^ 2) +
        (bulkDecayRate σ q₀ q₂ τ / 2) * (κ_b * u₁ ^ 2 + κ_r * ux₁ ^ 2) ≤
      lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r * (u₁ ^ 2 + ux₁ ^ 2) +
        lyapunovDampingPenalty σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ *
          (ut₁ ^ 2 + w₁ ^ 2 + uxt₁ ^ 2) := by
  have hσ1 := hσ.apply_one_pos; have hQ := hq.qAt1_pos; have hups := upsilonConst_pos hσ q₀ q₂
  have hg' := isAdmissibleControlGains_iff.mp hg
  have hU : (3 / qAt1 q) * κ_b ^ 2 ≤ lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r := by
    have h1 := lemma1CoeffUSq_le_lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r
    rw [lemma1CoeffUSq_apply] at h1
    linarith [mul_nonneg (div_nonneg hQ.le (by norm_num : (0 : ℝ) ≤ 4))
      (sq_nonneg (upsilonConst σ q₀ q₂))]
  have hUx := lemma1CoeffUxSq_le_lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r
  rw [lemma1CoeffUxSq_apply] at hUx
  have hUx_q : (3 / 2) * qAt1 q ≤ lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r := by
    have hkr_nonneg :
        0 ≤ (2 / σ 1 + (1 / qAt1 q) * (2 + upsilonConst σ q₀ q₂ / 2)) * κ_r ^ 2 := by
      refine mul_nonneg (add_nonneg (div_nonneg zero_le_two hσ1.le) ?_) (sq_nonneg _)
      exact mul_nonneg (one_div_nonneg.mpr hQ.le) (by linarith [hups.le])
    linarith [mul_nonneg (by linarith [hups.le] : 0 ≤ upsilonConst σ q₀ q₂ / 4) hQ.le]
  have hUx_r : (2 / σ 1) * κ_r ^ 2 ≤ lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r := by
    have hmix : 0 ≤ (1 / qAt1 q) * (2 + upsilonConst σ q₀ q₂ / 2) * κ_r ^ 2 :=
      mul_nonneg (mul_nonneg (one_div_nonneg.mpr hQ.le) (by linarith [hups.le])) (sq_nonneg _)
    linarith [mul_nonneg (by linarith [hups.le] : 0 ≤ 3 / 2 + upsilonConst σ q₀ q₂ / 4) hQ.le]
  rw [multiplierBoundaryForm_apply, show γ * (ut₁ ^ 2 - Real.exp (-2 * τ) * w₁ ^ 2) =
    γ * ut₁ ^ 2 - (γ * Real.exp (-2 * τ)) * w₁ ^ 2 by ring]
  exact multiplier_add_delay_le_C0_aux hσ1 hQ hups.le
    (bulkDecayRate_le_two_sub_upsilonConst σ q₀ q₂ τ) (lyapunovBoundaryConstC0_pos hσ hq κ_b κ_r)
    hU hUx_q hUx_r hg'.1 hg'.2.2.1 (mul_nonneg hg.γ_pos.le (Real.exp_pos _).le)
    (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) u₁ ux₁ ut₁ w₁ uxt₁

/-- Upper threshold on the Lyapunov perturbation parameter `ε`. -/
def lyapunovEpsBound (σ : ℝ → ℝ) (q : W1Inf) (q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ : ℝ) : ℝ :=
  min ((lyapunovEquivConst σ q₀ q₂)⁻¹)
    (dissipationConst κ_v κ_d κ_a γ / lyapunovDampingPenalty σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ)
theorem lyapunovEpsBound_def : lyapunovEpsBound = fun σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ ↦
    min ((lyapunovEquivConst σ q₀ q₂)⁻¹) (dissipationConst κ_v κ_d κ_a γ /
      lyapunovDampingPenalty σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ) := by rfl
@[simp, grind =] theorem lyapunovEpsBound_apply (σ : ℝ → ℝ) (q : W1Inf)
    (q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ : ℝ) : lyapunovEpsBound σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ =
      min ((lyapunovEquivConst σ q₀ q₂)⁻¹) (dissipationConst κ_v κ_d κ_a γ /
        lyapunovDampingPenalty σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ) := by rfl
/-- Strict positivity of `lyapunovEpsBound`. -/
theorem lyapunovEpsBound_pos {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) {q : W1Inf}
    {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂)
    {κ_r κ_v κ_b κ_a κ_d τ γ : ℝ} (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) :
    0 < lyapunovEpsBound σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ :=
  lt_min (inv_pos.mpr (lyapunovEquivConst_pos σ q₀ q₂))
    (div_pos hg.dissipationConst_pos (lyapunovDampingPenalty_pos hσ hq hg))

/-- Admissibility predicate `0 < ε < lyapunovEpsBound` on the Lyapunov perturbation parameter. -/
def IsAdmissibleLyapunovEps (σ : ℝ → ℝ) (q : W1Inf)
    (q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ ε : ℝ) : Prop :=
  0 < ε ∧ ε < lyapunovEpsBound σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ
theorem isAdmissibleLyapunovEps_def :
    IsAdmissibleLyapunovEps = fun σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ ε ↦
      0 < ε ∧ ε < lyapunovEpsBound σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ := by rfl
@[simp, grind =] theorem isAdmissibleLyapunovEps_iff {σ : ℝ → ℝ} {q : W1Inf}
    {q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ ε : ℝ} :
    IsAdmissibleLyapunovEps σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ ε ↔
      0 < ε ∧ ε < lyapunovEpsBound σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ := by rfl

/-- Canonical midpoint choice `lyapunovEpsBound / 2` of the Lyapunov perturbation parameter. -/
def canonicalLyapunovEps (σ : ℝ → ℝ) (q : W1Inf) (q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ : ℝ) : ℝ :=
  lyapunovEpsBound σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ / 2
theorem canonicalLyapunovEps_def : canonicalLyapunovEps = fun σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ ↦
    lyapunovEpsBound σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ / 2 := by rfl
@[simp, grind =] theorem canonicalLyapunovEps_apply (σ : ℝ → ℝ) (q : W1Inf)
    (q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ : ℝ) : canonicalLyapunovEps σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ =
      lyapunovEpsBound σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ / 2 := by rfl
/-- Strict positivity of `canonicalLyapunovEps`. -/
theorem canonicalLyapunovEps_pos {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) {q : W1Inf}
    {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂)
    {κ_r κ_v κ_b κ_a κ_d τ γ : ℝ} (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) :
    0 < canonicalLyapunovEps σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ :=
  half_pos (lyapunovEpsBound_pos hσ hq hg)
/-- Admissibility of `canonicalLyapunovEps`. -/
theorem isAdmissibleLyapunovEps_canonicalLyapunovEps {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ)
    {q : W1Inf} {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂)
    {κ_r κ_v κ_b κ_a κ_d τ γ : ℝ} (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) :
    IsAdmissibleLyapunovEps σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ
      (canonicalLyapunovEps σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ) :=
  ⟨half_pos (lyapunovEpsBound_pos hσ hq hg), half_lt_self (lyapunovEpsBound_pos hσ hq hg)⟩
/-- Strict positivity of `ε` under `IsAdmissibleLyapunovEps`. -/
theorem IsAdmissibleLyapunovEps.eps_pos {σ : ℝ → ℝ} {q : W1Inf}
    {q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ ε : ℝ}
    (hε : IsAdmissibleLyapunovEps σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ ε) : 0 < ε := hε.1
/-- Under `IsAdmissibleLyapunovEps`, `theta1Const` is strictly positive. -/
theorem IsAdmissibleLyapunovEps.theta1Const_pos {σ : ℝ → ℝ} {q : W1Inf}
    {q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ ε : ℝ}
    (hε : IsAdmissibleLyapunovEps σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ ε) :
    0 < theta1Const σ q₀ q₂ ε :=
  Papers.arxiv_2512_18179.theta1Const_pos (hε.2.trans_le (min_le_left _ _))
/-- Under `IsAdmissibleLyapunovEps`, `1 < theta2Const`. -/
theorem IsAdmissibleLyapunovEps.one_lt_theta2Const {σ : ℝ → ℝ} {q : W1Inf}
    {q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ ε : ℝ}
    (hε : IsAdmissibleLyapunovEps σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ ε) :
    1 < theta2Const σ q₀ q₂ ε := Papers.arxiv_2512_18179.one_lt_theta2Const σ q₀ q₂ hε.eps_pos
/-- Under `IsAdmissibleLyapunovEps`, `ε * lyapunovDampingPenalty < dissipationConst`. -/
theorem IsAdmissibleLyapunovEps.mul_dampingPenalty_lt_dissipationConst
    {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) {q : W1Inf} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂)
    {κ_r κ_v κ_b κ_a κ_d τ γ ε : ℝ} (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ)
    (hε : IsAdmissibleLyapunovEps σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ ε) :
    ε * lyapunovDampingPenalty σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ <
      dissipationConst κ_v κ_d κ_a γ :=
  (lt_div_iff₀ (lyapunovDampingPenalty_pos hσ hq hg)).mp (hε.2.trans_le (min_le_right _ _))
/-- Under `IsAdmissibleLyapunovEps`, `ε * lyapunovDampingPenalty ≤ dissipationConst`. -/
theorem IsAdmissibleLyapunovEps.mul_dampingPenalty_le_dissipationConst
    {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) {q : W1Inf} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂)
    {κ_r κ_v κ_b κ_a κ_d τ γ ε : ℝ} (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ)
    (hε : IsAdmissibleLyapunovEps σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ ε) :
    ε * lyapunovDampingPenalty σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ ≤
      dissipationConst κ_v κ_d κ_a γ :=
  (hε.mul_dampingPenalty_lt_dissipationConst hσ hq hg).le

/-- Combined boundary dissipation and multiplier inequality absorbing all damping terms. -/
theorem lyapunov_deriv_boundary_le_C0 {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) {q : W1Inf}
    {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂)
    {κ_r κ_v κ_b κ_a κ_d τ γ ε : ℝ} (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ)
    (hε : IsAdmissibleLyapunovEps σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ ε)
    (u₁ ux₁ ut₁ w₁ uxt₁ : ℝ) :
    -(κ_v - γ / 2) * ut₁ ^ 2 - (γ / 2) * w₁ ^ 2 - κ_d * ut₁ * w₁ - κ_a * uxt₁ ^ 2 +
        ε * (multiplierBoundaryForm σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d u₁ ux₁ ut₁ w₁ uxt₁ +
          γ * (ut₁ ^ 2 - Real.exp (-2 * τ) * w₁ ^ 2) +
          (bulkDecayRate σ q₀ q₂ τ / 2) * (κ_b * u₁ ^ 2 + κ_r * ux₁ ^ 2)) ≤
      ε * lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r * (u₁ ^ 2 + ux₁ ^ 2) := by
  have hdiss := boundary_dissipation_quadratic_le κ_v κ_d κ_a γ ut₁ w₁ uxt₁
  have hmult := mul_le_mul_of_nonneg_left
    (multiplierBoundaryForm_add_delay_le_C0 hσ hq hg u₁ ux₁ ut₁ w₁ uxt₁) hε.eps_pos.le
  have habsorb := mul_le_mul_of_nonneg_right
    (hε.mul_dampingPenalty_le_dissipationConst hσ hq hg)
    (by positivity : 0 ≤ ut₁ ^ 2 + w₁ ^ 2 + uxt₁ ^ 2)
  linarith

/-! ### 4. Lemma 3 observability and Theorem 2 exponential decay constants -/

/-- Young-inequality parameter `δ = (1 / 2) * ((1 / κ_b + 1 / κ_r) * max (1 / q₀) (C₁²))⁻¹`. -/
def obsDeltaConst (σ : ℝ → ℝ) (q₀ κ_b κ_r : ℝ) : ℝ :=
  (1 / 2) * ((1 / κ_b + 1 / κ_r) * max (1 / q₀) ((auxTraceConstC1 σ q₀) ^ 2))⁻¹
theorem obsDeltaConst_def : obsDeltaConst = fun σ q₀ κ_b κ_r ↦
    (1 / 2) * ((1 / κ_b + 1 / κ_r) * max (1 / q₀) ((auxTraceConstC1 σ q₀) ^ 2))⁻¹ := by rfl
@[simp, grind =] theorem obsDeltaConst_apply (σ : ℝ → ℝ) (q₀ κ_b κ_r : ℝ) :
    obsDeltaConst σ q₀ κ_b κ_r =
      (1 / 2) * ((1 / κ_b + 1 / κ_r) * max (1 / q₀) ((auxTraceConstC1 σ q₀) ^ 2))⁻¹ := by rfl
/-- Strict positivity of `obsDeltaConst σ q₀ κ_b κ_r` for `0 < q₀`, `0 < κ_b`, and `0 < κ_r`. -/
theorem obsDeltaConst_pos (σ : ℝ → ℝ) {q₀ κ_b κ_r : ℝ}
    (hq₀ : 0 < q₀) (hκb : 0 < κ_b) (hκr : 0 < κ_r) : 0 < obsDeltaConst σ q₀ κ_b κ_r :=
  mul_pos (by norm_num) (inv_pos.mpr (mul_pos (add_pos (one_div_pos.mpr hκb) (one_div_pos.mpr hκr))
    ((one_div_pos.mpr hq₀).trans_le (le_max_left _ _))))
/-- Exact cancellation `δ * ((1 / κ_b + 1 / κ_r) * max (1 / q₀) (C₁²)) = 1 / 2`. -/
theorem obsDeltaConst_mul_eq_half (σ : ℝ → ℝ) {q₀ κ_b κ_r : ℝ}
    (hq₀ : 0 < q₀) (hκb : 0 < κ_b) (hκr : 0 < κ_r) :
    obsDeltaConst σ q₀ κ_b κ_r *
        ((1 / κ_b + 1 / κ_r) * max (1 / q₀) ((auxTraceConstC1 σ q₀) ^ 2)) = 1 / 2 := by
  have hden := (mul_pos (add_pos (one_div_pos.mpr hκb) (one_div_pos.mpr hκr))
    ((one_div_pos.mpr hq₀).trans_le (le_max_left _ ((auxTraceConstC1 σ q₀) ^ 2)))).ne'
  rw [obsDeltaConst_apply, mul_assoc, inv_mul_cancel₀ hden, mul_one]

/-- Energy-drop observability constant `C₂^δ` weighting `E(r) - E(T)`. -/
def obsConstC2 (σ : ℝ → ℝ) (q₀ κ_r κ_v κ_b κ_a κ_d γ δ_tilde : ℝ) : ℝ :=
  max (κ_v ^ 2 / obsDeltaConst σ q₀ κ_b κ_r) (max (κ_d ^ 2 / obsDeltaConst σ q₀ κ_b κ_r)
    (κ_a ^ 2 / (2 * obsDeltaConst σ q₀ κ_b κ_r))) / dissipationConst κ_v κ_d κ_a γ +
    max (1 / q₀ ^ 2) ((auxTraceConstC1 σ q₀) ^ 2 / q₀) /
      (δ_tilde * dissipationConst κ_v κ_d κ_a γ)
theorem obsConstC2_def : obsConstC2 = fun σ q₀ κ_r κ_v κ_b κ_a κ_d γ δ_tilde ↦
    max (κ_v ^ 2 / obsDeltaConst σ q₀ κ_b κ_r) (max (κ_d ^ 2 / obsDeltaConst σ q₀ κ_b κ_r)
      (κ_a ^ 2 / (2 * obsDeltaConst σ q₀ κ_b κ_r))) / dissipationConst κ_v κ_d κ_a γ +
      max (1 / q₀ ^ 2) ((auxTraceConstC1 σ q₀) ^ 2 / q₀) /
        (δ_tilde * dissipationConst κ_v κ_d κ_a γ) := by rfl
@[simp, grind =] theorem obsConstC2_apply (σ : ℝ → ℝ) (q₀ κ_r κ_v κ_b κ_a κ_d γ δ_tilde : ℝ) :
    obsConstC2 σ q₀ κ_r κ_v κ_b κ_a κ_d γ δ_tilde =
      max (κ_v ^ 2 / obsDeltaConst σ q₀ κ_b κ_r) (max (κ_d ^ 2 / obsDeltaConst σ q₀ κ_b κ_r)
        (κ_a ^ 2 / (2 * obsDeltaConst σ q₀ κ_b κ_r))) / dissipationConst κ_v κ_d κ_a γ +
        max (1 / q₀ ^ 2) ((auxTraceConstC1 σ q₀) ^ 2 / q₀) /
          (δ_tilde * dissipationConst κ_v κ_d κ_a γ) := by rfl
/-- Strict positivity of `obsConstC2` under positive gains and `0 < δ_tilde`. -/
theorem obsConstC2_pos (σ : ℝ → ℝ) {q₀ κ_r κ_v κ_b κ_a κ_d τ γ δ_tilde : ℝ}
    (hq₀ : 0 < q₀) (hκb : 0 < κ_b) (hκr : 0 < κ_r)
    (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) (hδt : 0 < δ_tilde) :
    0 < obsConstC2 σ q₀ κ_r κ_v κ_b κ_a κ_d γ δ_tilde := by
  have hδ := obsDeltaConst_pos σ hq₀ hκb hκr; have hdiss := hg.dissipationConst_pos
  have h1 : 0 < κ_v ^ 2 / obsDeltaConst σ q₀ κ_b κ_r := div_pos (sq_pos_of_pos hg.κ_v_pos) hδ
  have h2 : 0 < 1 / q₀ ^ 2 := one_div_pos.mpr (sq_pos_of_pos hq₀)
  exact add_pos (div_pos (h1.trans_le (le_max_left _ _)) hdiss)
    (div_pos (h2.trans_le (le_max_left _ _)) (mul_pos hδt hdiss))

/-- Endpoint-energy observability constant
`C₃ = max 1 (max (4 / (κ_b * q₀²)) (4 * C₁² / (κ_r * q₀)))`. -/
def obsConstC3 (σ : ℝ → ℝ) (q₀ κ_b κ_r : ℝ) : ℝ :=
  max 1 (max (4 / (κ_b * q₀ ^ 2)) (4 * (auxTraceConstC1 σ q₀) ^ 2 / (κ_r * q₀)))
theorem obsConstC3_def : obsConstC3 = fun σ q₀ κ_b κ_r ↦
    max 1 (max (4 / (κ_b * q₀ ^ 2)) (4 * (auxTraceConstC1 σ q₀) ^ 2 / (κ_r * q₀))) := by rfl
@[simp, grind =] theorem obsConstC3_apply (σ : ℝ → ℝ) (q₀ κ_b κ_r : ℝ) :
    obsConstC3 σ q₀ κ_b κ_r =
      max 1 (max (4 / (κ_b * q₀ ^ 2)) (4 * (auxTraceConstC1 σ q₀) ^ 2 / (κ_r * q₀))) := by rfl
/-- Lower bound `1 ≤ obsConstC3 σ q₀ κ_b κ_r`. -/
theorem one_le_obsConstC3 (σ : ℝ → ℝ) (q₀ κ_b κ_r : ℝ) : 1 ≤ obsConstC3 σ q₀ κ_b κ_r :=
  le_max_left _ _
/-- Strict positivity of `obsConstC3 σ q₀ κ_b κ_r`. -/
theorem obsConstC3_pos (σ : ℝ → ℝ) (q₀ κ_b κ_r : ℝ) : 0 < obsConstC3 σ q₀ κ_b κ_r :=
  zero_lt_one.trans_le (one_le_obsConstC3 σ q₀ κ_b κ_r)
/-- Deflection trace component bound `4 / (κ_b * q₀²) ≤ obsConstC3 σ q₀ κ_b κ_r`. -/
theorem four_div_mul_sq_le_obsConstC3 (σ : ℝ → ℝ) (q₀ κ_b κ_r : ℝ) :
    4 / (κ_b * q₀ ^ 2) ≤ obsConstC3 σ q₀ κ_b κ_r := (le_max_left _ _).trans (le_max_right 1 _)
/-- Slope trace component bound `4 * C₁² / (κ_r * q₀) ≤ obsConstC3 σ q₀ κ_b κ_r`. -/
theorem four_mul_auxTraceConstC1_sq_div_le_obsConstC3 (σ : ℝ → ℝ) (q₀ κ_b κ_r : ℝ) :
    4 * (auxTraceConstC1 σ q₀) ^ 2 / (κ_r * q₀) ≤ obsConstC3 σ q₀ κ_b κ_r :=
  (le_max_right _ _).trans (le_max_right 1 _)

/-- Endpoint pairing estimate bounding `|ip| ≤ obsConstC3 σ q₀ κ_b κ_r * E`. -/
theorem abs_inner_le_obsConstC3_mul (σ : ℝ → ℝ) {q₀ κ_b κ_r : ℝ}
    (hq₀ : 0 < q₀) (hκb : 0 < κ_b) (hκr : 0 < κ_r) {ip normUtSq normYSq u₁ ux₁ E : ℝ}
    (hip : |ip| ≤ (1 / 2) * (normUtSq + normYSq))
    (hy : normYSq ≤ (1 / q₀) * (auxBoundConst σ q₀ u₁ ux₁) ^ 2) (hE : 0 ≤ normUtSq)
    (hE_dom : (1 / 2) * normUtSq + (κ_b / 2) * u₁ ^ 2 + (κ_r / 2) * ux₁ ^ 2 ≤ E) :
    |ip| ≤ obsConstC3 σ q₀ κ_b κ_r * E := by
  set C3 := obsConstC3 σ q₀ κ_b κ_r
  have hqne := hq₀.ne'; have hkbne := hκb.ne'; have hkrne := hκr.ne'
  have hc1 : 1 ≤ C3 := one_le_obsConstC3 σ q₀ κ_b κ_r
  have hc2 : 2 / (κ_b * q₀ ^ 2) ≤ C3 := by
    have h4 := four_div_mul_sq_le_obsConstC3 σ q₀ κ_b κ_r
    have hp : 0 ≤ 2 / (κ_b * q₀ ^ 2) := by positivity
    linarith [show 4 / (κ_b * q₀ ^ 2) = 2 * (2 / (κ_b * q₀ ^ 2)) by ring]
  have hc3 : 2 * (auxTraceConstC1 σ q₀) ^ 2 / (κ_r * q₀) ≤ C3 := by
    have h4 := four_mul_auxTraceConstC1_sq_div_le_obsConstC3 σ q₀ κ_b κ_r
    have hp : 0 ≤ 2 * (auxTraceConstC1 σ q₀) ^ 2 / (κ_r * q₀) := by positivity
    linarith [show 4 * (auxTraceConstC1 σ q₀) ^ 2 / (κ_r * q₀) =
      2 * (2 * (auxTraceConstC1 σ q₀) ^ 2 / (κ_r * q₀)) by ring]
  have hy2 := mul_le_mul_of_nonneg_left (hy.trans (mul_le_mul_of_nonneg_left
    (auxBoundConst_sq_le σ hq₀ u₁ ux₁) (one_div_pos.mpr hq₀).le)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hrw : (1 / 2) * ((1 / q₀) * (2 * ((1 / q₀) * u₁ ^ 2 +
        (auxTraceConstC1 σ q₀) ^ 2 * ux₁ ^ 2))) =
      (2 / (κ_b * q₀ ^ 2)) * ((κ_b / 2) * u₁ ^ 2) +
        (2 * (auxTraceConstC1 σ q₀) ^ 2 / (κ_r * q₀)) * ((κ_r / 2) * ux₁ ^ 2) := by field_simp
  have h1 := mul_le_mul_of_nonneg_right hc1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hE)
  have h2 := mul_le_mul_of_nonneg_right hc2 (by positivity : 0 ≤ (κ_b / 2) * u₁ ^ 2)
  have h3 := mul_le_mul_of_nonneg_right hc3 (by positivity : 0 ≤ (κ_r / 2) * ux₁ ^ 2)
  have h4 := mul_le_mul_of_nonneg_left hE_dom (obsConstC3_pos σ q₀ κ_b κ_r).le
  linarith

/-- Pointwise Young inequality with parameter `δ = obsDeltaConst` for the boundary feedback
pairing, absorbing `y₁² + yx₁²` into `(1 / 2) * (u₁² + ux₁²)`. -/
theorem obs_boundary_pairing_le (σ : ℝ → ℝ) {q₀ κ_b κ_r : ℝ}
    (hq₀ : 0 < q₀) (hκb : 0 < κ_b) (hκr : 0 < κ_r)
    (κ_v κ_d κ_a u₁ ux₁ ut₁ w₁ uxt₁ : ℝ) {y₁ yx₁ : ℝ}
    (hy : κ_b * y₁ ^ 2 + κ_r * yx₁ ^ 2 ≤ (auxBoundConst σ q₀ u₁ ux₁) ^ 2) :
    |(κ_v * ut₁ + κ_d * w₁) * y₁ + κ_a * uxt₁ * yx₁| ≤
      max (κ_v ^ 2 / obsDeltaConst σ q₀ κ_b κ_r) (max (κ_d ^ 2 / obsDeltaConst σ q₀ κ_b κ_r)
        (κ_a ^ 2 / (2 * obsDeltaConst σ q₀ κ_b κ_r))) * (ut₁ ^ 2 + w₁ ^ 2 + uxt₁ ^ 2) +
        (1 / 2) * (u₁ ^ 2 + ux₁ ^ 2) := by
  set δ := obsDeltaConst σ q₀ κ_b κ_r
  have hδ := obsDeltaConst_pos σ hq₀ hκb hκr
  have hδne := hδ.ne'; have hkbne := hκb.ne'; have hkrne := hκr.ne'
  have hy1 : |(κ_v * ut₁ + κ_d * w₁) * y₁| ≤
      (κ_v ^ 2 / δ) * ut₁ ^ 2 + (κ_d ^ 2 / δ) * w₁ ^ 2 + (δ / 2) * y₁ ^ 2 := by
    have ha := young_abs (a := κ_v * ut₁ + κ_d * w₁) (b := y₁) hδ
    have hid : (κ_v ^ 2 / δ) * ut₁ ^ 2 + (κ_d ^ 2 / δ) * w₁ ^ 2 -
          (κ_v * ut₁ + κ_d * w₁) ^ 2 / (2 * δ) = (κ_v * ut₁ - κ_d * w₁) ^ 2 / (2 * δ) := by
      field_simp; ring
    linarith [show 0 ≤ (κ_v * ut₁ - κ_d * w₁) ^ 2 / (2 * δ) by positivity]
  have hy2 := young_abs (a := κ_a * uxt₁) (b := yx₁) hδ
  have hy_sum0 : y₁ ^ 2 + yx₁ ^ 2 ≤ (1 / κ_b + 1 / κ_r) * (κ_b * y₁ ^ 2 + κ_r * yx₁ ^ 2) := by
    have hid : (1 / κ_b + 1 / κ_r) * (κ_b * y₁ ^ 2 + κ_r * yx₁ ^ 2) - (y₁ ^ 2 + yx₁ ^ 2) =
        (κ_b / κ_r) * y₁ ^ 2 + (κ_r / κ_b) * yx₁ ^ 2 := by field_simp; ring
    linarith [show 0 ≤ (κ_b / κ_r) * y₁ ^ 2 + (κ_r / κ_b) * yx₁ ^ 2 by positivity]
  have haux_max : (auxBoundConst σ q₀ u₁ ux₁) ^ 2 ≤
      2 * max (1 / q₀) ((auxTraceConstC1 σ q₀) ^ 2) * (u₁ ^ 2 + ux₁ ^ 2) := by
    have := auxBoundConst_sq_le σ hq₀ u₁ ux₁
    have hm1 := le_max_left (1 / q₀) ((auxTraceConstC1 σ q₀) ^ 2)
    have hm2 := le_max_right (1 / q₀) ((auxTraceConstC1 σ q₀) ^ 2)
    nlinarith [sq_nonneg u₁, sq_nonneg ux₁]
  have hδ_absorb : (δ / 2) * (y₁ ^ 2 + yx₁ ^ 2) ≤ (1 / 2) * (u₁ ^ 2 + ux₁ ^ 2) := by
    have h1 := hy_sum0.trans (mul_le_mul_of_nonneg_left (hy.trans haux_max) (by positivity))
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ δ / 2)
    rw [show (δ / 2) * ((1 / κ_b + 1 / κ_r) * (2 * max (1 / q₀) ((auxTraceConstC1 σ q₀) ^ 2) *
        (u₁ ^ 2 + ux₁ ^ 2))) = (δ * ((1 / κ_b + 1 / κ_r) *
        max (1 / q₀) ((auxTraceConstC1 σ q₀) ^ 2))) * (u₁ ^ 2 + ux₁ ^ 2) by ring,
      obsDeltaConst_mul_eq_half σ hq₀ hκb hκr] at h2
    exact h2
  set M := max (κ_v ^ 2 / δ) (max (κ_d ^ 2 / δ) (κ_a ^ 2 / (2 * δ)))
  have hM1 : κ_v ^ 2 / δ ≤ M := le_max_left _ _
  have hM2 : κ_d ^ 2 / δ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM3 : (κ_a * uxt₁) ^ 2 / (2 * δ) ≤ M * uxt₁ ^ 2 := by
    rw [show (κ_a * uxt₁) ^ 2 / (2 * δ) = (κ_a ^ 2 / (2 * δ)) * uxt₁ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (sq_nonneg _)
  have := abs_add_le ((κ_v * ut₁ + κ_d * w₁) * y₁) (κ_a * uxt₁ * yx₁)
  nlinarith [sq_nonneg ut₁, sq_nonneg w₁]

/-- Pointwise Young inequality with parameter `δ_tilde > 0` for the auxiliary velocity pairing. -/
theorem obs_velocity_pairing_le (σ : ℝ → ℝ) {q₀ δ_tilde : ℝ} (hq₀ : 0 < q₀) (hδt : 0 < δ_tilde)
    {ip normUtSq normYtSq ut₁ uxt₁ E : ℝ}
    (hip : |ip| ≤ (δ_tilde / 2) * normUtSq + (1 / (2 * δ_tilde)) * normYtSq)
    (hyt : normYtSq ≤ (1 / q₀) * (auxBoundConst σ q₀ ut₁ uxt₁) ^ 2)
    (hE : (1 / 2) * normUtSq ≤ E) :
    |ip| ≤ δ_tilde * E +
      (max (1 / q₀ ^ 2) ((auxTraceConstC1 σ q₀) ^ 2 / q₀) / δ_tilde) * (ut₁ ^ 2 + uxt₁ ^ 2) := by
  have hqne := hq₀.ne'; have hδne := hδt.ne'
  set M := max (1 / q₀ ^ 2) ((auxTraceConstC1 σ q₀) ^ 2 / q₀)
  have hm1 : 1 / q₀ ^ 2 ≤ M := le_max_left _ _
  have hm2 : (auxTraceConstC1 σ q₀) ^ 2 / q₀ ≤ M := le_max_right _ _
  have haux := hyt.trans (mul_le_mul_of_nonneg_left (auxBoundConst_sq_le σ hq₀ ut₁ uxt₁)
    (one_div_pos.mpr hq₀).le)
  have hrw : (1 / q₀) * (2 * ((1 / q₀) * ut₁ ^ 2 + (auxTraceConstC1 σ q₀) ^ 2 * uxt₁ ^ 2)) =
      2 * ((1 / q₀ ^ 2) * ut₁ ^ 2 + ((auxTraceConstC1 σ q₀) ^ 2 / q₀) * uxt₁ ^ 2) := by field_simp
  have hyt2 : normYtSq ≤ 2 * M * (ut₁ ^ 2 + uxt₁ ^ 2) := by
    nlinarith [sq_nonneg ut₁, sq_nonneg uxt₁]
  have hm := mul_le_mul_of_nonneg_left hyt2 (by positivity : 0 ≤ 1 / (2 * δ_tilde))
  rw [show (1 / (2 * δ_tilde)) * (2 * M * (ut₁ ^ 2 + uxt₁ ^ 2)) =
      (M / δ_tilde) * (ut₁ ^ 2 + uxt₁ ^ 2) by field_simp] at hm
  nlinarith

/-- Canonical choice `bulkDecayRate / (4 * C₀)` of `δ_tilde`. -/
def canonicalTildeDelta (σ : ℝ → ℝ) (q : W1Inf) (q₀ q₂ κ_b κ_r τ : ℝ) : ℝ :=
  bulkDecayRate σ q₀ q₂ τ / (4 * lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r)
theorem canonicalTildeDelta_def : canonicalTildeDelta = fun σ q q₀ q₂ κ_b κ_r τ ↦
    bulkDecayRate σ q₀ q₂ τ / (4 * lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r) := by rfl
@[simp, grind =] theorem canonicalTildeDelta_apply (σ : ℝ → ℝ) (q : W1Inf)
    (q₀ q₂ κ_b κ_r τ : ℝ) : canonicalTildeDelta σ q q₀ q₂ κ_b κ_r τ =
      bulkDecayRate σ q₀ q₂ τ / (4 * lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r) := by rfl
/-- Strict positivity of `canonicalTildeDelta`. -/
theorem canonicalTildeDelta_pos {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) {q : W1Inf}
    {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) (hratio : q₂ / q₀ < 2)
    (κ_b κ_r τ : ℝ) : 0 < canonicalTildeDelta σ q q₀ q₂ κ_b κ_r τ :=
  div_pos (bulkDecayRate_pos hσ hratio τ)
    (mul_pos (by norm_num) (lyapunovBoundaryConstC0_pos hσ hq κ_b κ_r))
/-- Exact cancellation `2 * C₀ * canonicalTildeDelta = bulkDecayRate / 2` when `0 < C₀`. -/
theorem two_mul_C0_mul_canonicalTildeDelta_of_pos {σ : ℝ → ℝ} {q : W1Inf} {q₀ q₂ κ_b κ_r : ℝ}
    (hC0 : 0 < lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r) (τ : ℝ) :
    2 * lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r *
        canonicalTildeDelta σ q q₀ q₂ κ_b κ_r τ = bulkDecayRate σ q₀ q₂ τ / 2 := by
  rw [canonicalTildeDelta_apply]; have hne := hC0.ne'; field_simp; ring
/-- Exact cancellation `2 * C₀ * canonicalTildeDelta = bulkDecayRate / 2`. -/
theorem two_mul_C0_mul_canonicalTildeDelta {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) {q : W1Inf}
    {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) (κ_b κ_r τ : ℝ) :
    2 * lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r *
        canonicalTildeDelta σ q q₀ q₂ κ_b κ_r τ = bulkDecayRate σ q₀ q₂ τ / 2 :=
  two_mul_C0_mul_canonicalTildeDelta_of_pos (lyapunovBoundaryConstC0_pos hσ hq κ_b κ_r) τ

/-- Komornik integral energy decay constant `M_{κ_b,κ_r}` governing the exponential decay rate. -/
def decayConstM (σ : ℝ → ℝ) (q : W1Inf) (q₀ q₂ κ_r κ_v κ_b κ_a κ_d τ γ ε : ℝ) : ℝ :=
  (2 / (ε * bulkDecayRate σ q₀ q₂ τ)) * (theta2Const σ q₀ q₂ ε +
    4 * ε * lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r * obsConstC3 σ q₀ κ_b κ_r +
    2 * ε * lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r *
      obsConstC2 σ q₀ κ_r κ_v κ_b κ_a κ_d γ (canonicalTildeDelta σ q q₀ q₂ κ_b κ_r τ))
theorem decayConstM_def : decayConstM = fun σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d τ γ ε ↦
    (2 / (ε * bulkDecayRate σ q₀ q₂ τ)) * (theta2Const σ q₀ q₂ ε +
      4 * ε * lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r * obsConstC3 σ q₀ κ_b κ_r +
      2 * ε * lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r * obsConstC2 σ q₀ κ_r κ_v κ_b κ_a κ_d γ
        (canonicalTildeDelta σ q q₀ q₂ κ_b κ_r τ)) := by rfl
@[simp, grind =] theorem decayConstM_apply (σ : ℝ → ℝ) (q : W1Inf)
    (q₀ q₂ κ_r κ_v κ_b κ_a κ_d τ γ ε : ℝ) :
    decayConstM σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d τ γ ε =
      (2 / (ε * bulkDecayRate σ q₀ q₂ τ)) * (theta2Const σ q₀ q₂ ε +
        4 * ε * lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r * obsConstC3 σ q₀ κ_b κ_r +
        2 * ε * lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r * obsConstC2 σ q₀ κ_r κ_v κ_b κ_a κ_d γ
          (canonicalTildeDelta σ q q₀ q₂ κ_b κ_r τ)) := by rfl
/-- Strict positivity of `decayConstM`. -/
theorem decayConstM_pos {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) {q : W1Inf} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) (hratio : q₂ / q₀ < 2)
    {κ_r κ_v κ_b κ_a κ_d τ γ ε : ℝ} (hκb : 0 < κ_b) (hκr : 0 < κ_r)
    (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) (hε : 0 < ε) :
    0 < decayConstM σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d τ γ ε := by
  have hα := bulkDecayRate_pos hσ hratio τ
  have hC0 := lyapunovBoundaryConstC0_pos hσ hq κ_b κ_r
  have hC3 := obsConstC3_pos σ q₀ κ_b κ_r
  have hC2 := obsConstC2_pos σ hq.q₀_pos hκb hκr hg
    (canonicalTildeDelta_pos hσ hq hratio κ_b κ_r τ)
  have hθ2 := theta2Const_pos σ q₀ q₂ hε.le
  rw [decayConstM_apply]
  exact mul_pos (div_pos (by norm_num) (mul_pos hε hα)) (by positivity)

/-- Algebraic absorption deduction of `I_E ≤ decayConstM * E_r` under explicit positivity signs. -/
theorem integral_energy_le_decayConstM_mul_of_pos
    {σ : ℝ → ℝ} {q : W1Inf} {q₀ q₂ κ_r κ_v κ_b κ_a κ_d τ γ ε E_r E_T L_r L_T I_E : ℝ}
    (hET_nonneg : 0 ≤ E_T) (hET_le_Er : E_T ≤ E_r) (hθ1 : 0 ≤ theta1Const σ q₀ q₂ ε)
    (hLT : theta1Const σ q₀ q₂ ε * E_T ≤ L_T) (hLr : L_r ≤ theta2Const σ q₀ q₂ ε * E_r)
    (hε : 0 < ε) (hα : 0 < bulkDecayRate σ q₀ q₂ τ)
    (hC0 : 0 < lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r)
    (hC2 : 0 ≤ obsConstC2 σ q₀ κ_r κ_v κ_b κ_a κ_d γ (canonicalTildeDelta σ q q₀ q₂ κ_b κ_r τ))
    (hest : ε * bulkDecayRate σ q₀ q₂ τ * I_E ≤
      L_r - L_T + 2 * ε * lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r *
        (canonicalTildeDelta σ q q₀ q₂ κ_b κ_r τ * I_E + obsConstC3 σ q₀ κ_b κ_r * (E_T + E_r) +
          obsConstC2 σ q₀ κ_r κ_v κ_b κ_a κ_d γ
            (canonicalTildeDelta σ q q₀ q₂ κ_b κ_r τ) * (E_r - E_T))) :
    I_E ≤ decayConstM σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d τ γ ε * E_r := by
  have hmul_eq : 2 * ε * lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r *
      (canonicalTildeDelta σ q q₀ q₂ κ_b κ_r τ * I_E) =
      (ε * bulkDecayRate σ q₀ q₂ τ / 2) * I_E := by
    calc _ = ε * (2 * lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r *
          canonicalTildeDelta σ q q₀ q₂ κ_b κ_r τ) * I_E := by ring
      _ = _ := by rw [two_mul_C0_mul_canonicalTildeDelta_of_pos hC0 τ]; ring
  have hC3_pos := obsConstC3_pos σ q₀ κ_b κ_r
  have hterm_C3 := mul_le_mul_of_nonneg_left (by linarith : E_T + E_r ≤ 2 * E_r)
    (by positivity : 0 ≤ 2 * ε * lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r *
      obsConstC3 σ q₀ κ_b κ_r)
  have hterm_C2 := mul_le_mul_of_nonneg_left (by linarith : E_r - E_T ≤ E_r)
    (by positivity : 0 ≤ 2 * ε * lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r *
      obsConstC2 σ q₀ κ_r κ_v κ_b κ_a κ_d γ (canonicalTildeDelta σ q q₀ q₂ κ_b κ_r τ))
  have hhalf_le : (ε * bulkDecayRate σ q₀ q₂ τ / 2) * I_E ≤
      (theta2Const σ q₀ q₂ ε +
        4 * ε * lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r * obsConstC3 σ q₀ κ_b κ_r +
        2 * ε * lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r * obsConstC2 σ q₀ κ_r κ_v κ_b κ_a κ_d γ
          (canonicalTildeDelta σ q q₀ q₂ κ_b κ_r τ)) * E_r := by
    linarith [mul_nonneg hθ1 hET_nonneg]
  have hden : 0 < ε * bulkDecayRate σ q₀ q₂ τ / 2 := div_pos (mul_pos hε hα) (by norm_num)
  have hm := mul_le_mul_of_nonneg_left hhalf_le (inv_nonneg.mpr hden.le)
  have hεne := hε.ne'; have hαne := hα.ne'
  rw [inv_mul_cancel_left₀ hden.ne'] at hm
  rw [decayConstM_apply]
  exact hm.trans_eq (by field_simp)

/-- Integral energy absorption bound `I_E ≤ decayConstM * E_r`. -/
theorem integral_energy_le_decayConstM_mul {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) {q : W1Inf}
    {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) (hratio : q₂ / q₀ < 2)
    {κ_r κ_v κ_b κ_a κ_d τ γ ε E_r E_T L_r L_T I_E : ℝ} (hκb : 0 < κ_b) (hκr : 0 < κ_r)
    (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ)
    (hET_nonneg : 0 ≤ E_T) (hET_le_Er : E_T ≤ E_r) (hθ1 : 0 ≤ theta1Const σ q₀ q₂ ε)
    (hLT : theta1Const σ q₀ q₂ ε * E_T ≤ L_T) (hLr : L_r ≤ theta2Const σ q₀ q₂ ε * E_r)
    (hε : 0 < ε)
    (hest : ε * bulkDecayRate σ q₀ q₂ τ * I_E ≤
      L_r - L_T + 2 * ε * lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r *
        (canonicalTildeDelta σ q q₀ q₂ κ_b κ_r τ * I_E + obsConstC3 σ q₀ κ_b κ_r * (E_T + E_r) +
          obsConstC2 σ q₀ κ_r κ_v κ_b κ_a κ_d γ
            (canonicalTildeDelta σ q q₀ q₂ κ_b κ_r τ) * (E_r - E_T))) :
    I_E ≤ decayConstM σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d τ γ ε * E_r :=
  integral_energy_le_decayConstM_mul_of_pos hET_nonneg hET_le_Er hθ1 hLT hLr hε
    (bulkDecayRate_pos hσ hratio τ) (lyapunovBoundaryConstC0_pos hσ hq κ_b κ_r)
    (obsConstC2_pos σ hq.q₀_pos hκb hκr hg
      (canonicalTildeDelta_pos hσ hq hratio κ_b κ_r τ)).le hest

end Papers.arxiv_2512_18179
end
