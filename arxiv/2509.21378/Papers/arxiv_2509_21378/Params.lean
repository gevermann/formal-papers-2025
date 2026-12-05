module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Puntini, "Instability of the
   halocline at the North Pole", arXiv:2509.21378 (v3), https://arxiv.org/abs/2509.21378.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-Layer North Pole $f$-Plane Halocline Parameters

Formalizes the standing physical and near-inertial Pollard-wave parameters from Section 2
(`new2.tex:181–215`, `\eqref{m}`, `\eqref{det}`, `\eqref{redg}`) of Christian Puntini,
*"Instability of the halocline at the North Pole"* (`arXiv:2509.21378v3`), together with a
concrete Arctic Ocean parameter configuration verifying joint satisfiability.

## Main declarations
* `HaloclineWaveParams` — standing densities $\rho_0 < \rho_1 < \rho_2$, gravity $g > 0$,
  Coriolis parameter $f > 0$, wave parameters $(k, m, a, \csf)$ satisfying $k^2\csf^2 > f^2$ and
  $m^2 = k^4\csf^2 / (k^2\csf^2 - f^2)$ (`\eqref{m}`), surface current $-\csf_0$, and
  reference depth offset $d_0$.
* `HaloclineWaveParams.b`, `HaloclineWaveParams.d`, `HaloclineWaveParams.a_sq_add_d_sq_eq_b_sq` —
  horizontal amplitude parameters $b = ma/k$, $d = -fma/(k^2\csf)$ appearing in `\eqref{Lag}`–
  `\eqref{LagA}` and `\eqref{a}`, and identity $a^2 + d^2 = b^2$.
* `HaloclineWaveParams.reducedGravity`, `HaloclineWaveParams.reducedGravity_pos` — reduced gravity
  $\mathfrak{g} = \frac{\rho_1 - \rho_0}{\rho_0}\frac{\rho_2}{\rho_1} g > 0$ (`\eqref{redg}`).
* `HaloclineWaveParams.phase`, `HaloclineWaveParams.jacobianDet`,
  `HaloclineWaveParams.IsNondegenerate` — traveling-wave phase $\Theta = k(q - \csf t)$ and
  Lagrangian Jacobian determinant $\Delta(s) = 1 - m^2 a^2 e^{-2ms} > 0$ (`\eqref{det}`).
* `HaloclineWaveParams.arcticBenchmarkParams` — concrete physical Arctic Ocean parameter witness.

## Source correspondence
* `new2.tex` (`arXiv:2509.21378v3`), Section 2:
  - `\eqref{Lag}`, `\eqref{m}`: `HaloclineWaveParams`, `b`, `d`, `a_sq_add_d_sq_eq_b_sq`, `phase`.
  - `\eqref{det}`: `jacobianDet`, `IsNondegenerate`.
  - `\eqref{redg}`: `reducedGravity`.

## Source notes
None in the standing parameter definitions formalized here.
-/

public noncomputable section
namespace Papers.arxiv_2509_21378

/-- Standing physical and wave parameters for the three-layer North Pole $f$-plane halocline
model, with $\rho_0 < \rho_1 < \rho_2$, $g, f, k, m, a > 0$, $\csf \neq 0$,
$k^2 \csf^2 > f^2$, and $m^2 = k^4 \csf^2 / (k^2 \csf^2 - f^2)$. -/
@[ext]
structure HaloclineWaveParams where
  /-- Density $\rho_0$ of the surface mixed layer above the halocline. -/
  ρ₀ : ℝ
  /-- Density $\rho_1$ of the halocline layer. -/
  ρ₁ : ℝ
  /-- Density $\rho_2$ of the deep Atlantic Water layer beneath the halocline. -/
  ρ₂ : ℝ
  /-- Gravitational acceleration $g > 0$. -/
  g : ℝ
  /-- Coriolis parameter $f = 2\Omega > 0$ in the North Pole $f$-plane approximation. -/
  f : ℝ
  /-- Horizontal wave number $k = 2\pi / L > 0$. -/
  k : ℝ
  /-- Vertical decay parameter $m > 0$. -/
  m : ℝ
  /-- Vertical wave amplitude parameter $a > 0$. -/
  a : ℝ
  /-- Horizontal phase speed $\csf \neq 0$. -/
  c : ℝ
  /-- Uniform horizontal mean-current parameter $\csf_0$ in the surface mixed layer. -/
  c₀ : ℝ
  /-- Reference depth offset $d_0$ in the vertical Lagrangian coordinate. -/
  d₀ : ℝ
  /-- Positivity of the surface mixed layer density. -/
  hρ₀ : 0 < ρ₀
  /-- Stable stratification across the upper halocline interface ($\rho_0 < \rho_1$). -/
  hρ₀₁ : ρ₀ < ρ₁
  /-- Stable stratification across the lower halocline interface ($\rho_1 < \rho_2$). -/
  hρ₁₂ : ρ₁ < ρ₂
  /-- Positivity of gravitational acceleration. -/
  hg : 0 < g
  /-- Positivity of the Coriolis parameter. -/
  hf : 0 < f
  /-- Positivity of the horizontal wave number. -/
  hk : 0 < k
  /-- Positivity of the vertical decay rate. -/
  hm : 0 < m
  /-- Positivity of the vertical amplitude parameter. -/
  ha : 0 < a
  /-- Non-vanishing of the wave phase speed. -/
  hc : c ≠ 0
  /-- Super-inertial wave frequency condition $k^2 \csf^2 > f^2$. -/
  hc_super : f ^ 2 < k ^ 2 * c ^ 2
  /-- Dispersion-consistency relation $m^2 = k^4 \csf^2 / (k^2 \csf^2 - f^2)$. -/
  hm_sq : m ^ 2 = k ^ 4 * c ^ 2 / (k ^ 2 * c ^ 2 - f ^ 2)

namespace HaloclineWaveParams

/-- Longitudinal horizontal amplitude $b = m a / k$. -/
def b (p : HaloclineWaveParams) : ℝ := p.m * p.a / p.k

lemma b_def (p : HaloclineWaveParams) : p.b = p.m * p.a / p.k := by rfl

/-- Transverse horizontal amplitude $d = -f m a / (k^2 \csf)$. -/
def d (p : HaloclineWaveParams) : ℝ := -p.f * p.m * p.a / (p.k ^ 2 * p.c)

lemma d_def (p : HaloclineWaveParams) : p.d = -p.f * p.m * p.a / (p.k ^ 2 * p.c) := by rfl

/-- Positivity of the halocline density $\rho_1$. -/
lemma hρ₁ (p : HaloclineWaveParams) : 0 < p.ρ₁ := lt_trans p.hρ₀ p.hρ₀₁

/-- Positivity of the deep Atlantic Water density $\rho_2$. -/
lemma hρ₂ (p : HaloclineWaveParams) : 0 < p.ρ₂ := lt_trans p.hρ₁ p.hρ₁₂

/-- Positivity of $k^2 \csf^2 - f^2$. -/
lemma sub_f_sq_pos (p : HaloclineWaveParams) : 0 < p.k ^ 2 * p.c ^ 2 - p.f ^ 2 :=
  sub_pos.mpr p.hc_super

/-- Positivity of the longitudinal amplitude $b > 0$. -/
lemma hb_pos (p : HaloclineWaveParams) : 0 < p.b :=
  div_pos (mul_pos p.hm p.ha) p.hk

/-- Polynomial form $m^2 (k^2 \csf^2 - f^2) = k^4 \csf^2$. -/
lemma m_sq_mul_sub_f_sq (p : HaloclineWaveParams) :
    p.m ^ 2 * (p.k ^ 2 * p.c ^ 2 - p.f ^ 2) = p.k ^ 4 * p.c ^ 2 := by
  have hne : p.k ^ 2 * p.c ^ 2 - p.f ^ 2 ≠ 0 := ne_of_gt p.sub_f_sq_pos
  rw [p.hm_sq, div_mul_cancel₀ _ hne]

/-- Amplitude identity $a^2 + d^2 = b^2$. -/
theorem a_sq_add_d_sq_eq_b_sq (p : HaloclineWaveParams) :
    p.a ^ 2 + p.d ^ 2 = p.b ^ 2 := by
  rw [b_def, d_def]
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hc : p.c ≠ 0 := p.hc
  have hm := p.m_sq_mul_sub_f_sq
  field_simp [hk, hc]
  nlinarith [sq_nonneg p.a]

/-- Reduced gravity $\mathfrak{g} = \frac{\rho_1 - \rho_0}{\rho_0}\frac{\rho_2}{\rho_1} g$. -/
def reducedGravity (p : HaloclineWaveParams) : ℝ :=
  ((p.ρ₁ - p.ρ₀) / p.ρ₀) * (p.ρ₂ / p.ρ₁) * p.g

lemma reducedGravity_def (p : HaloclineWaveParams) :
    p.reducedGravity = ((p.ρ₁ - p.ρ₀) / p.ρ₀) * (p.ρ₂ / p.ρ₁) * p.g := by rfl

/-- Positivity of reduced gravity $\mathfrak{g} > 0$. -/
theorem reducedGravity_pos (p : HaloclineWaveParams) : 0 < p.reducedGravity := by
  rw [reducedGravity_def]
  exact mul_pos (mul_pos (div_pos (sub_pos.mpr p.hρ₀₁) p.hρ₀) (div_pos p.hρ₂ p.hρ₁)) p.hg

/-- Traveling-wave phase variable $\Theta = k(q - \csf t)$. -/
def phase (p : HaloclineWaveParams) (q t : ℝ) : ℝ := p.k * (q - p.c * t)

lemma phase_def (p : HaloclineWaveParams) (q t : ℝ) : p.phase q t = p.k * (q - p.c * t) := by rfl

/-- Derivative of $\Theta(q, t) = k(q - \csf t)$ with respect to $q$. -/
lemma hasDerivAt_phase_q (p : HaloclineWaveParams) (q t : ℝ) :
    HasDerivAt (fun q' ↦ p.phase q' t) p.k q := by
  have h : (fun q' ↦ p.phase q' t) = fun q' ↦ p.k * (q' - p.c * t) := by ext; rw [phase_def]
  rw [h]
  simpa using ((hasDerivAt_id q).sub_const (p.c * t)).const_mul p.k

/-- Derivative of $\Theta(q, t) = k(q - \csf t)$ with respect to $t$. -/
lemma hasDerivAt_phase_t (p : HaloclineWaveParams) (q t : ℝ) :
    HasDerivAt (fun t' ↦ p.phase q t') (-p.k * p.c) t := by
  have h : (fun t' ↦ p.phase q t') = fun t' ↦ p.k * (q - p.c * t') := by ext; rw [phase_def]
  rw [h]
  have h1 : HasDerivAt (fun t' ↦ q - p.c * t') (-p.c) t := by
    simpa using ((hasDerivAt_id t).const_mul p.c).const_sub q
  simpa [mul_comm, mul_left_comm, mul_assoc] using h1.const_mul p.k

/-- Derivative of $s \mapsto e^{-ms}$. -/
lemma hasDerivAt_exp_neg_m (m s : ℝ) :
    HasDerivAt (fun s' ↦ Real.exp (-m * s')) (-m * Real.exp (-m * s)) s := by
  have h1 : HasDerivAt (fun s' ↦ -m * s') (-m) s := by
    simpa using (hasDerivAt_id s).const_mul (-m)
  convert h1.exp using 1
  ring

/-- Derivative of $s \mapsto e^{-2ms}$. -/
lemma hasDerivAt_exp_neg_two_m (m s : ℝ) :
    HasDerivAt (fun s' ↦ Real.exp (-2 * m * s')) (-2 * m * Real.exp (-2 * m * s)) s := by
  have h1 : HasDerivAt (fun s' ↦ -2 * m * s') (-2 * m) s := by
    simpa using (hasDerivAt_id s).const_mul (-2 * m)
  convert h1.exp using 1
  ring

/-- Jacobian determinant $\Delta(s) = 1 - m^2 a^2 e^{-2ms}$. -/
def jacobianDet (p : HaloclineWaveParams) (s : ℝ) : ℝ :=
  1 - p.m ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s)

lemma jacobianDet_def (p : HaloclineWaveParams) (s : ℝ) :
    p.jacobianDet s = 1 - p.m ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s) := by rfl

/-- Non-degeneracy (invertibility) condition $\Delta(s) > 0$. -/
def IsNondegenerate (p : HaloclineWaveParams) (s : ℝ) : Prop :=
  0 < p.jacobianDet s

@[simp]
lemma isNondegenerate_iff (p : HaloclineWaveParams) (s : ℝ) :
    p.IsNondegenerate s ↔ 0 < p.jacobianDet s := by rfl

/-- Non-degeneracy is equivalent to $m a e^{-ms} < 1$. -/
theorem isNondegenerate_iff_steepness_lt_one (p : HaloclineWaveParams) (s : ℝ) :
    p.IsNondegenerate s ↔ p.m * p.a * Real.exp (-p.m * s) < 1 := by
  rw [isNondegenerate_iff, jacobianDet_def]
  have hpos : 0 < p.m * p.a * Real.exp (-p.m * s) :=
    mul_pos (mul_pos p.hm p.ha) (Real.exp_pos _)
  have hexp : Real.exp (-2 * p.m * s) = (Real.exp (-p.m * s)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hexp]
  constructor
  · intro h
    nlinarith [sq_nonneg (p.m * p.a * Real.exp (-p.m * s) - 1)]
  · intro h
    have hsq : (p.m * p.a * Real.exp (-p.m * s)) ^ 2 < 1 := by nlinarith
    linarith [show p.m ^ 2 * p.a ^ 2 * Real.exp (-p.m * s) ^ 2 =
      (p.m * p.a * Real.exp (-p.m * s)) ^ 2 by ring]

/-- Concrete physical Arctic Ocean parameter configuration ($\rho_0 = 1026\,\mathrm{kg\,m^{-3}}$,
$\rho_1 = 1027\,\mathrm{kg\,m^{-3}}$, $\rho_2 = 1028\,\mathrm{kg\,m^{-3}}$, $g = 9.81$,
$f = 1.5 \cdot 10^{-4}$, $k = 3 \cdot 10^{-3}$, $\csf = -0.1$, $\csf_0 = -0.1$, $a = 1$,
$d_0 = 100$) verifying joint satisfiability of all standing model assumptions. -/
def arcticBenchmarkParams : HaloclineWaveParams where
  ρ₀ := 1026
  ρ₁ := 1027
  ρ₂ := 1028
  g := 981 / 100
  f := 3 / 20000
  k := 3 / 1000
  m := 3 / (1000 * Real.sqrt (1 - (1 / 2) ^ 2))
  a := 1
  c := -1 / 10
  c₀ := -1 / 10
  d₀ := 100
  hρ₀ := by norm_num
  hρ₀₁ := by norm_num
  hρ₁₂ := by norm_num
  hg := by norm_num
  hf := by norm_num
  hk := by norm_num
  hm := by
    apply div_pos (by norm_num)
    apply mul_pos (by norm_num)
    exact Real.sqrt_pos.mpr (by norm_num)
  ha := by norm_num
  hc := by norm_num
  hc_super := by norm_num
  hm_sq := by
    have hsq : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) ^ 2 = 1 - (1 / 2 : ℝ) ^ 2 :=
      Real.sq_sqrt (by norm_num)
    have hr : (3 / (1000 * Real.sqrt (1 - (1 / 2 : ℝ) ^ 2))) ^ 2 =
        9 / (1000000 * Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) ^ 2) := by ring
    rw [hr, hsq]
    norm_num

@[simp] lemma arcticBenchmarkParams_ρ₀ : arcticBenchmarkParams.ρ₀ = 1026 := by rfl
@[simp] lemma arcticBenchmarkParams_ρ₁ : arcticBenchmarkParams.ρ₁ = 1027 := by rfl
@[simp] lemma arcticBenchmarkParams_ρ₂ : arcticBenchmarkParams.ρ₂ = 1028 := by rfl
@[simp] lemma arcticBenchmarkParams_g : arcticBenchmarkParams.g = 981 / 100 := by rfl
@[simp] lemma arcticBenchmarkParams_f : arcticBenchmarkParams.f = 3 / 20000 := by rfl
@[simp] lemma arcticBenchmarkParams_k : arcticBenchmarkParams.k = 3 / 1000 := by rfl
lemma arcticBenchmarkParams_m :
    arcticBenchmarkParams.m = 3 / (1000 * Real.sqrt (1 - (1 / 2) ^ 2)) := by rfl
@[simp] lemma arcticBenchmarkParams_a : arcticBenchmarkParams.a = 1 := by rfl
@[simp] lemma arcticBenchmarkParams_c : arcticBenchmarkParams.c = -1 / 10 := by rfl
@[simp] lemma arcticBenchmarkParams_c₀ : arcticBenchmarkParams.c₀ = -1 / 10 := by rfl
@[simp] lemma arcticBenchmarkParams_d₀ : arcticBenchmarkParams.d₀ = 100 := by rfl

/-- Non-degeneracy $\Delta(1) > 0$ of `arcticBenchmarkParams` at $s = 1$. -/
theorem arcticBenchmarkParams_isNondegenerate : arcticBenchmarkParams.IsNondegenerate 1 := by
  rw [isNondegenerate_iff, jacobianDet_def]
  have hsq : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) ^ 2 = 1 - (1 / 2 : ℝ) ^ 2 :=
    Real.sq_sqrt (by norm_num)
  have hm_sq : arcticBenchmarkParams.m ^ 2 = 3 / 250000 := by
    have hr : (3 / (1000 * Real.sqrt (1 - (1 / 2 : ℝ) ^ 2))) ^ 2 =
        9 / (1000000 * Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) ^ 2) := by ring
    rw [arcticBenchmarkParams_m, hr, hsq]
    norm_num
  have hexp_le : Real.exp (-2 * arcticBenchmarkParams.m * 1) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hm := arcticBenchmarkParams.hm
    linarith
  rw [hm_sq, arcticBenchmarkParams_a]
  nlinarith [Real.exp_pos (-2 * arcticBenchmarkParams.m * 1)]

end HaloclineWaveParams
end Papers.arxiv_2509_21378
