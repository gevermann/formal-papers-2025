module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián P. Bustamante, Alessandra Celletti,
   Christoph Lhotka, "The dynamics of the spin-spin problem in Celestial Mechanics",
   arXiv:2510.21953, https://arxiv.org/abs/2510.21953, DOI:
   https://doi.org/10.1016/j.cnsns.2024.108548. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2510_21953.PotentialExpansion

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Resonant Coupling Coefficients and Trigonometric Period Averaging

Formalization of the trigonometric resonance averaging yielding `\eqref{KL}` (lines 428–437),
`\eqref{kappaelle}` (lines 682–688), and the `(1:1, 3:2)` coupling coefficients (lines 729–737) of
Adrián P. Bustamante, Alessandra Celletti, and Christoph Lhotka, *The dynamics of the spin-spin
problem in Celestial Mechanics* (`CNSNS_2024.tex`,
`arXiv:2510.21953`).

## Main declarations

- **Resonant coupling coefficients and trigonometric averaging**:
  - `Papers.arxiv_2510_21953.ResonantCoupling`, `Papers.arxiv_2510_21953.coupling11`,
    `Papers.arxiv_2510_21953.coupling32`, `Papers.arxiv_2510_21953.coupling1132`: coupling
    coefficients for the `(1:1, 1:1)`, `(3:2, 3:2)`, and `(1:1, 3:2)` resonances.
  - `Papers.arxiv_2510_21953.avg_deriv_theta₁_coupling11`,
    `Papers.arxiv_2510_21953.avg_deriv_theta₂_coupling11`,
    `Papers.arxiv_2510_21953.avg_deriv_theta₁_coupling32`,
    `Papers.arxiv_2510_21953.avg_deriv_theta₂_coupling32`,
    `Papers.arxiv_2510_21953.avg_deriv_theta₁_coupling1132`,
    `Papers.arxiv_2510_21953.avg_deriv_theta₂_coupling1132`: exact `intervalIntegral`
    period-averaging derivations of the resonant torques from `potentialChiOrderTwo`.
- **Sign, positivity, and benchmark theorems**:
  - Sharp positivity and threshold characterizations for `coupling11`, `coupling32`, and
    `coupling1132`, together with concrete evaluations on `patroclusMenoetius`.

## Source correspondence

Corresponds to `CNSNS_2024.tex` (`arXiv:2510.21953`):
- Section 5 (`\eqref{eqall}`, `\eqref{KL}`, lines 407–437) and Section 6 (`\eqref{diss32}`,
  `\eqref{kappaelle}`, lines 671–688; `(1:1, 3:2)` equations and coefficients, lines 722–737,
  758).

## Formalization Notes

- In `\eqref{diss32}` and `\eqref{eqnew}` (lines 678 and 695), the second `(3:2, 3:2)` equation
  prints $L_2 \sin(\varphi_1)$ where averaging $\partial_{\theta_2} V_4$ yields
  $L_2 \sin(\varphi_2)$ (`avg_deriv_theta₂_coupling32`).
- Formalization note: at $e = 0$, the $O(e)$ and $O(e^2)$ coefficients in `\eqref{kappaelle}`
  (line 688) and the `(1:1, 3:2)` coefficients (line 737) vanish, so strict positivity of those
  coefficients holds for $0 < e$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_21953

/-! ### 3. Resonant Coupling Coefficients (`\eqref{KL}`, `\eqref{kappaelle}`, and `(1:1, 3:2)`) -/

/-- Resonant coupling coefficients $(K_1, \dots, K_5, L_1, \dots, L_5)$ appearing in the averaged
equations of motion for a spin-spin resonance. -/
@[ext]
structure ResonantCoupling where
  /-- Primary spin-orbit (quadrupolar) coupling coefficient $K_1$. -/
  K₁ : ℝ
  /-- Primary linear-angle octupolar coupling coefficient $K_2$. -/
  K₂ : ℝ
  /-- Primary double-angle octupolar coupling coefficient $K_3$. -/
  K₃ : ℝ
  /-- Primary additive spin-spin coupling coefficient $K_4$. -/
  K₄ : ℝ
  /-- Primary subtractive spin-spin coupling coefficient $K_5$. -/
  K₅ : ℝ
  /-- Secondary spin-orbit (quadrupolar) coupling coefficient $L_1$. -/
  L₁ : ℝ
  /-- Secondary linear-angle octupolar coupling coefficient $L_2$. -/
  L₂ : ℝ
  /-- Secondary double-angle octupolar coupling coefficient $L_3$. -/
  L₃ : ℝ
  /-- Secondary additive spin-spin coupling coefficient $L_4$. -/
  L₄ : ℝ
  /-- Secondary subtractive spin-spin coupling coefficient $L_5$. -/
  L₅ : ℝ

/-- Averaged resonant torque on $\mathcal{E}_1$ at $(\varphi_1, \varphi_2)$. -/
def ResonantCoupling.torque₁ (C : ResonantCoupling) (χ φ₁ φ₂ : ℝ) : ℝ :=
  C.K₁ * Real.sin φ₁ + χ * (C.K₂ * Real.sin φ₁ + C.K₃ * Real.sin (2 * φ₁) +
    C.K₄ * Real.sin (φ₁ + φ₂) + C.K₅ * Real.sin (φ₁ - φ₂))

/-- Definitional expansion of `ResonantCoupling.torque₁`. -/
theorem ResonantCoupling.torque₁_def (C : ResonantCoupling) (χ φ₁ φ₂ : ℝ) :
    C.torque₁ χ φ₁ φ₂ = C.K₁ * Real.sin φ₁ + χ * (C.K₂ * Real.sin φ₁ +
      C.K₃ * Real.sin (2 * φ₁) + C.K₄ * Real.sin (φ₁ + φ₂) + C.K₅ * Real.sin (φ₁ - φ₂)) := rfl

/-- Averaged resonant torque on $\mathcal{E}_2$ at $(\varphi_1, \varphi_2)$. -/
def ResonantCoupling.torque₂ (C : ResonantCoupling) (χ φ₁ φ₂ : ℝ) : ℝ :=
  C.L₁ * Real.sin φ₂ + χ * (C.L₂ * Real.sin φ₂ + C.L₃ * Real.sin (2 * φ₂) +
    C.L₄ * Real.sin (φ₁ + φ₂) - C.L₅ * Real.sin (φ₁ - φ₂))

/-- Definitional expansion of `ResonantCoupling.torque₂`. -/
theorem ResonantCoupling.torque₂_def (C : ResonantCoupling) (χ φ₁ φ₂ : ℝ) :
    C.torque₂ χ φ₁ φ₂ = C.L₁ * Real.sin φ₂ + χ * (C.L₂ * Real.sin φ₂ +
      C.L₃ * Real.sin (2 * φ₂) + C.L₄ * Real.sin (φ₁ + φ₂) - C.L₅ * Real.sin (φ₁ - φ₂)) := rfl

/-- Resonant coupling coefficients for the `(1:1, 1:1)` spin-spin resonance (`\eqref{KL}`,
`CNSNS_2024.tex` lines 428–435). -/
@[simps]
def coupling11 (P : BinaryEllipsoids) (G a e : ℝ) : ResonantCoupling where
  K₁ := 3 * P.d₁ * G * P.M₂ / (2 * a ^ 3) * (1 - 5 / 2 * e ^ 2)
  K₂ := 75 * P.d₁ * G * P.M₂ * P.q₁ / (56 * a ^ 5 * P.M₁) +
    75 * P.d₁ * e ^ 2 * G * P.M₂ * P.q₁ / (56 * a ^ 5 * P.M₁) +
    15 * P.d₁ * G * P.q₂ / (8 * a ^ 5) + 15 * P.d₁ * e ^ 2 * G * P.q₂ / (8 * a ^ 5)
  K₃ := 75 * P.d₁ ^ 2 * G * P.M₂ / (16 * a ^ 5 * P.M₁) * (1 - 11 * e ^ 2)
  K₄ := 105 * P.d₁ * P.d₂ * G / (16 * a ^ 5) * (1 - 11 * e ^ 2)
  K₅ := 9 * P.d₁ * P.d₂ * G / (16 * a ^ 5) + 45 * P.d₁ * P.d₂ * e ^ 2 * G / (16 * a ^ 5)
  L₁ := 3 * P.d₂ * G * P.M₁ / (2 * a ^ 3) * (1 - 5 / 2 * e ^ 2)
  L₂ := 75 * P.d₂ * G * P.M₁ * P.q₂ / (56 * a ^ 5 * P.M₂) +
    75 * P.d₂ * e ^ 2 * G * P.M₁ * P.q₂ / (56 * a ^ 5 * P.M₂) +
    15 * P.d₂ * G * P.q₁ / (8 * a ^ 5) + 15 * P.d₂ * e ^ 2 * G * P.q₁ / (8 * a ^ 5)
  L₃ := 75 * P.d₂ ^ 2 * G * P.M₁ / (16 * a ^ 5 * P.M₂) * (1 - 11 * e ^ 2)
  L₄ := 105 * P.d₁ * P.d₂ * G / (16 * a ^ 5) * (1 - 11 * e ^ 2)
  L₅ := 9 * P.d₁ * P.d₂ * G / (16 * a ^ 5) + 45 * P.d₁ * P.d₂ * e ^ 2 * G / (16 * a ^ 5)

/-- Resonant coupling coefficients for the `(3:2, 3:2)` spin-spin resonance (`\eqref{kappaelle}`,
`CNSNS_2024.tex` lines 682–686). -/
@[simps]
def coupling32 (P : BinaryEllipsoids) (G a e : ℝ) : ResonantCoupling where
  K₁ := 21 * P.d₁ * e * G * P.M₂ / (4 * a ^ 3)
  K₂ := 675 * P.d₁ * e * G * P.M₂ * P.q₁ / (112 * a ^ 5 * P.M₁) +
    135 * P.d₁ * e * G * P.q₂ / (16 * a ^ 5)
  K₃ := 3825 * P.d₁ ^ 2 * e ^ 2 * G * P.M₂ / (32 * a ^ 5 * P.M₁)
  K₄ := 5355 * P.d₁ * P.d₂ * e ^ 2 * G / (32 * a ^ 5)
  K₅ := 45 * P.d₁ * P.d₂ * e ^ 2 * G / (16 * a ^ 5) + 9 * P.d₁ * P.d₂ * G / (16 * a ^ 5)
  L₁ := 21 * P.d₂ * e * G * P.M₁ / (4 * a ^ 3)
  L₂ := 675 * P.d₂ * e * G * P.M₁ * P.q₂ / (112 * a ^ 5 * P.M₂) +
    135 * P.d₂ * e * G * P.q₁ / (16 * a ^ 5)
  L₃ := 3825 * P.d₂ ^ 2 * e ^ 2 * G * P.M₁ / (32 * a ^ 5 * P.M₂)
  L₄ := 5355 * P.d₁ * P.d₂ * e ^ 2 * G / (32 * a ^ 5)
  L₅ := 45 * P.d₁ * P.d₂ * e ^ 2 * G / (16 * a ^ 5) + 9 * P.d₁ * P.d₂ * G / (16 * a ^ 5)

/-- Resonant coupling coefficients for the `(1:1, 3:2)` spin-spin resonance
(`CNSNS_2024.tex` lines 730–735). -/
@[simps]
def coupling1132 (P : BinaryEllipsoids) (G a e : ℝ) : ResonantCoupling where
  K₁ := 3 * P.d₁ * G * P.M₂ / (2 * a ^ 3) * (1 - 5 / 2 * e ^ 2)
  K₂ := 75 * P.d₁ * G * P.M₂ * P.q₁ / (56 * a ^ 5 * P.M₁) +
    75 * P.d₁ * e ^ 2 * G * P.M₂ * P.q₁ / (56 * a ^ 5 * P.M₁) +
    15 * P.d₁ * G * P.q₂ / (8 * a ^ 5) + 15 * P.d₁ * e ^ 2 * G * P.q₂ / (8 * a ^ 5)
  K₃ := 75 * P.d₁ ^ 2 * G * P.M₂ / (16 * a ^ 5 * P.M₁) * (1 - 11 * e ^ 2)
  K₄ := 1365 * P.d₁ * P.d₂ * e * G / (32 * a ^ 5)
  K₅ := 45 * P.d₁ * P.d₂ * e * G / (32 * a ^ 5)
  L₁ := 21 * P.d₂ * e * G * P.M₁ / (4 * a ^ 3)
  L₂ := 135 * P.d₂ * e * G * P.q₁ / (16 * a ^ 5) +
    675 * P.d₂ * e * G * P.M₁ * P.q₂ / (112 * a ^ 5 * P.M₂)
  L₃ := 3825 * P.d₂ ^ 2 * e ^ 2 * G * P.M₁ / (32 * a ^ 5 * P.M₂)
  L₄ := 1365 * P.d₁ * P.d₂ * e * G / (32 * a ^ 5)
  L₅ := 45 * P.d₁ * P.d₂ * e * G / (32 * a ^ 5)

/-! ### 4. Exact Trigonometric Resonance Averaging -/

private def evalCosModes (modes : List (ℝ × ℤ × ℤ × ℤ)) (θ₁ θ₂ t : ℝ) : ℝ :=
  (modes.map fun (c, kt, k1, k2) ↦
    c * Real.cos ((kt : ℝ) * t + (k1 : ℝ) * θ₁ + (k2 : ℝ) * θ₂)).sum

private def evalSinModes (modes : List (ℝ × ℤ × ℤ × ℤ)) (θ₁ θ₂ t : ℝ) : ℝ :=
  (modes.map fun (c, kt, k1, k2) ↦
    c * Real.sin ((kt : ℝ) * t + (k1 : ℝ) * θ₁ + (k2 : ℝ) * θ₂)).sum

private def scaleModes (χ : ℝ) (modes : List (ℝ × ℤ × ℤ × ℤ)) : List (ℝ × ℤ × ℤ × ℤ) :=
  modes.map fun (c, kt, k1, k2) ↦ (χ * c, kt, k1, k2)

private def derivModes₁ (modes : List (ℝ × ℤ × ℤ × ℤ)) : List (ℝ × ℤ × ℤ × ℤ) :=
  modes.map fun (c, kt, k1, k2) ↦ (-c * (k1 : ℝ), kt, k1, k2)

private def derivModes₂ (modes : List (ℝ × ℤ × ℤ × ℤ)) : List (ℝ × ℤ × ℤ × ℤ) :=
  modes.map fun (c, kt, k1, k2) ↦ (-c * (k2 : ℝ), kt, k1, k2)

private lemma hasDerivAt_evalCosModes_theta₁ (modes : List (ℝ × ℤ × ℤ × ℤ)) (θ₁ θ₂ t : ℝ) :
    HasDerivAt (fun u ↦ evalCosModes modes u θ₂ t)
      (evalSinModes (derivModes₁ modes) θ₁ θ₂ t) θ₁ := by
  induction modes with
  | nil => simpa [evalCosModes, evalSinModes, derivModes₁] using hasDerivAt_const θ₁ (0 : ℝ)
  | cons m ms ih =>
    rcases m with ⟨c, kt, k1, k2⟩
    have hlin : HasDerivAt (fun u : ℝ ↦ (kt : ℝ) * t + (k1 : ℝ) * u + (k2 : ℝ) * θ₂)
        (k1 : ℝ) θ₁ := by
      simpa using (((hasDerivAt_id θ₁).const_mul (k1 : ℝ)).const_add ((kt : ℝ) * t)).add_const
        ((k2 : ℝ) * θ₂)
    have hcos : HasDerivAt
        (fun u ↦ c * Real.cos ((kt : ℝ) * t + (k1 : ℝ) * u + (k2 : ℝ) * θ₂))
        (-c * (k1 : ℝ) * Real.sin ((kt : ℝ) * t + (k1 : ℝ) * θ₁ + (k2 : ℝ) * θ₂)) θ₁ := by
      change HasDerivAt (fun u ↦ c * (Real.cos ∘ fun x ↦
        (kt : ℝ) * t + (k1 : ℝ) * x + (k2 : ℝ) * θ₂) u) _ θ₁
      convert ((Real.hasDerivAt_cos _).comp θ₁ hlin).const_mul c using 1; ring
    simpa [evalCosModes, evalSinModes, derivModes₁] using hcos.fun_add ih

private lemma hasDerivAt_evalCosModes_theta₂ (modes : List (ℝ × ℤ × ℤ × ℤ)) (θ₁ θ₂ t : ℝ) :
    HasDerivAt (fun v ↦ evalCosModes modes θ₁ v t)
      (evalSinModes (derivModes₂ modes) θ₁ θ₂ t) θ₂ := by
  induction modes with
  | nil => simpa [evalCosModes, evalSinModes, derivModes₂] using hasDerivAt_const θ₂ (0 : ℝ)
  | cons m ms ih =>
    rcases m with ⟨c, kt, k1, k2⟩
    have hlin : HasDerivAt (fun v : ℝ ↦ (kt : ℝ) * t + (k1 : ℝ) * θ₁ + (k2 : ℝ) * v)
        (k2 : ℝ) θ₂ := by
      simpa using ((hasDerivAt_id θ₂).const_mul (k2 : ℝ)).const_add ((kt : ℝ) * t + (k1 : ℝ) * θ₁)
    have hcos : HasDerivAt
        (fun v ↦ c * Real.cos ((kt : ℝ) * t + (k1 : ℝ) * θ₁ + (k2 : ℝ) * v))
        (-c * (k2 : ℝ) * Real.sin ((kt : ℝ) * t + (k1 : ℝ) * θ₁ + (k2 : ℝ) * θ₂)) θ₂ := by
      change HasDerivAt (fun v ↦ c * (Real.cos ∘ fun x ↦
        (kt : ℝ) * t + (k1 : ℝ) * θ₁ + (k2 : ℝ) * x) v) _ θ₂
      convert ((Real.hasDerivAt_cos _).comp θ₂ hlin).const_mul c using 1; ring
    simpa [evalCosModes, evalSinModes, derivModes₂] using hcos.fun_add ih

private lemma continuous_evalSinModes (modes : List (ℝ × ℤ × ℤ × ℤ)) (r₁ r₂ φ₁ φ₂ : ℝ) :
    Continuous (fun t ↦ evalSinModes modes (φ₁ / 2 + r₁ * t) (φ₂ / 2 + r₂ * t) t) := by
  induction modes with
  | nil => simpa [evalSinModes] using continuous_const
  | cons m ms ih =>
    rcases m with ⟨c, kt, k1, k2⟩
    simpa [evalSinModes] using (continuous_const.mul
      (Real.continuous_sin.comp (by fun_prop))).fun_add ih

private lemma avg_sin_linear (c : ℝ) (kt k1 k2 p₁ p₂ : ℤ) {q : ℤ} (hq : 0 < q) (φ₁ φ₂ : ℝ) :
    (1 / ((q : ℝ) * (2 * Real.pi))) * ∫ t in (0 : ℝ)..((q : ℝ) * (2 * Real.pi)),
        c * Real.sin ((kt : ℝ) * t + (k1 : ℝ) * (φ₁ / 2 + (p₁ : ℝ) / q * t) +
          (k2 : ℝ) * (φ₂ / 2 + (p₂ : ℝ) / q * t)) =
      if kt * q + k1 * p₁ + k2 * p₂ = 0 then
        c * Real.sin ((k1 : ℝ) / 2 * φ₁ + (k2 : ℝ) / 2 * φ₂) else 0 := by
  let n := kt * q + k1 * p₁ + k2 * p₂; let ω := (n : ℝ) / q
  let α := (k1 : ℝ) / 2 * φ₁ + (k2 : ℝ) / 2 * φ₂; let T := (q : ℝ) * (2 * Real.pi)
  have hqR : (0 : ℝ) < (q : ℝ) := Int.cast_pos.mpr hq
  have hT : T ≠ 0 := (mul_pos hqR Real.two_pi_pos).ne'
  simp_rw [show ∀ t : ℝ, (kt : ℝ) * t + (k1 : ℝ) * (φ₁ / 2 + (p₁ : ℝ) / q * t) +
      (k2 : ℝ) * (φ₂ / 2 + (p₂ : ℝ) / q * t) = ω * t + α from fun t ↦ by
    dsimp [ω, α, n]; push_cast; field_simp [hqR.ne']; ring]
  by_cases hn : n = 0
  · simp only [show ω = 0 from by simp [ω, hn], zero_mul, zero_add, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
    rw [ite_eq_left_iff.mpr (fun hne ↦ absurd hn hne)]; dsimp [α]; field_simp [hT]
  · have hω : ω ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hn) hqR.ne'
    let F : ℝ → ℝ := fun t ↦ -(c / ω) * Real.cos (ω * t + α)
    have hF : ∀ t : ℝ, HasDerivAt F (c * Real.sin (ω * t + α)) t := fun t ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ ω * x + α) ω t := by
        simpa using ((hasDerivAt_id t).const_mul ω).add_const α
      change HasDerivAt (fun x ↦ -(c / ω) * (Real.cos ∘ fun y ↦ ω * y + α) x) _ t
      convert ((Real.hasDerivAt_cos (ω * t + α)).comp t hlin).const_mul (-(c / ω)) using 1
      field_simp [hω]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x)
      ((by fun_prop : Continuous _).intervalIntegrable 0 T)]
    have hcos : F T - F 0 = 0 := by
      dsimp [F]; rw [show ω * T + α = α + (n : ℝ) * (2 * Real.pi) by
        dsimp [ω, T]; field_simp [hqR.ne']; ring,
        Real.cos_add_int_mul_two_pi α n, mul_zero, zero_add, sub_self]
    rw [hcos, mul_zero, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hn)]

private lemma avg_evalSinModes (modes : List (ℝ × ℤ × ℤ × ℤ)) (p₁ p₂ : ℤ) {q : ℤ}
    (hq : 0 < q) (φ₁ φ₂ : ℝ) :
    (1 / ((q : ℝ) * (2 * Real.pi))) * ∫ t in (0 : ℝ)..((q : ℝ) * (2 * Real.pi)),
        evalSinModes modes (φ₁ / 2 + (p₁ : ℝ) / q * t) (φ₂ / 2 + (p₂ : ℝ) / q * t) t =
      ((modes.filter fun m ↦ m.2.1 * q + m.2.2.1 * p₁ + m.2.2.2 * p₂ == 0).map
        fun (c, _, k1, k2) ↦ c * Real.sin ((k1 : ℝ) / 2 * φ₁ + (k2 : ℝ) / 2 * φ₂)).sum := by
  induction modes with
  | nil => simp [evalSinModes]
  | cons m ms ih =>
    rcases m with ⟨c, kt, k1, k2⟩
    have hf : Continuous (fun t ↦ c * Real.sin ((kt : ℝ) * t +
        (k1 : ℝ) * (φ₁ / 2 + (p₁ : ℝ) / q * t) + (k2 : ℝ) * (φ₂ / 2 + (p₂ : ℝ) / q * t))) :=
      continuous_const.mul (Real.continuous_sin.comp (by fun_prop))
    have hg : Continuous (fun t ↦
        evalSinModes ms (φ₁ / 2 + (p₁ : ℝ) / q * t) (φ₂ / 2 + (p₂ : ℝ) / q * t) t) :=
      continuous_evalSinModes ms ((p₁ : ℝ) / q) ((p₂ : ℝ) / q) φ₁ φ₂
    change (1 / ((q : ℝ) * (2 * Real.pi))) * ∫ t in (0 : ℝ)..((q : ℝ) * (2 * Real.pi)),
        (c * Real.sin ((kt : ℝ) * t + (k1 : ℝ) * (φ₁ / 2 + (p₁ : ℝ) / q * t) +
          (k2 : ℝ) * (φ₂ / 2 + (p₂ : ℝ) / q * t)) +
          evalSinModes ms (φ₁ / 2 + (p₁ : ℝ) / q * t) (φ₂ / 2 + (p₂ : ℝ) / q * t) t) = _
    rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
      mul_add, avg_sin_linear c kt k1 k2 p₁ p₂ hq φ₁ φ₂, ih]
    by_cases hres : kt * q + k1 * p₁ + k2 * p₂ = 0 <;> simp [hres]

private def v2PrimaryModes (P : BinaryEllipsoids) (G a e : ℝ) : List (ℝ × ℤ × ℤ × ℤ) :=
  [ (3 * P.d₁ * e * G * P.M₂ / (8 * a ^ 3), 1, -2, 0),
    (-(3 * P.d₁ * G * P.M₂ / (4 * a ^ 3)) + 15 * P.d₁ * e ^ 2 * G * P.M₂ / (8 * a ^ 3), 2, -2, 0),
    (-(21 * P.d₁ * e * G * P.M₂ / (8 * a ^ 3)), 3, -2, 0),
    (-(51 * P.d₁ * e ^ 2 * G * P.M₂ / (8 * a ^ 3)), 4, -2, 0) ]

private def v2SecondaryModes (P : BinaryEllipsoids) (G a e : ℝ) : List (ℝ × ℤ × ℤ × ℤ) :=
  [ (3 * P.d₂ * e * G * P.M₁ / (8 * a ^ 3), 1, 0, -2),
    (-(3 * P.d₂ * G * P.M₁ / (4 * a ^ 3)) + 15 * P.d₂ * e ^ 2 * G * P.M₁ / (8 * a ^ 3), 2, 0, -2),
    (-(21 * P.d₂ * e * G * P.M₁ / (8 * a ^ 3)), 3, 0, -2),
    (-(51 * P.d₂ * e ^ 2 * G * P.M₁ / (8 * a ^ 3)), 4, 0, -2) ]

private def v4PrimaryFourModes (P : BinaryEllipsoids) (G a e : ℝ) : List (ℝ × ℤ × ℤ × ℤ) :=
  [ (-(75 * P.d₁ ^ 2 * e ^ 2 * G * P.M₂ / (128 * a ^ 5 * P.M₁)), 2, -4, 0),
    (225 * P.d₁ ^ 2 * e * G * P.M₂ / (128 * a ^ 5 * P.M₁), 3, -4, 0),
    (-(75 * P.d₁ ^ 2 * G * P.M₂ / (64 * a ^ 5 * P.M₁)) +
      825 * P.d₁ ^ 2 * e ^ 2 * G * P.M₂ / (64 * a ^ 5 * P.M₁), 4, -4, 0),
    (-(975 * P.d₁ ^ 2 * e * G * P.M₂ / (128 * a ^ 5 * P.M₁)), 5, -4, 0),
    (-(3825 * P.d₁ ^ 2 * e ^ 2 * G * P.M₂ / (128 * a ^ 5 * P.M₁)), 6, -4, 0) ]

private def v4PrimaryTwoModes (P : BinaryEllipsoids) (G a e : ℝ) : List (ℝ × ℤ × ℤ × ℤ) :=
  [ (-(75 * P.d₁ * e * G * P.M₂ * P.q₁ / (224 * a ^ 5 * P.M₁)) -
      15 * P.d₁ * e * G * P.q₂ / (32 * a ^ 5), 1, -2, 0),
    (-(75 * P.d₁ * G * P.M₂ * P.q₁ / (112 * a ^ 5 * P.M₁)) -
      75 * P.d₁ * e ^ 2 * G * P.M₂ * P.q₁ / (112 * a ^ 5 * P.M₁) -
      15 * P.d₁ * G * P.q₂ / (16 * a ^ 5) - 15 * P.d₁ * e ^ 2 * G * P.q₂ / (16 * a ^ 5), 2, -2, 0),
    (-(675 * P.d₁ * e * G * P.M₂ * P.q₁ / (224 * a ^ 5 * P.M₁)) -
      135 * P.d₁ * e * G * P.q₂ / (32 * a ^ 5), 3, -2, 0),
    (-(3975 * P.d₁ * e ^ 2 * G * P.M₂ * P.q₁ / (448 * a ^ 5 * P.M₁)) -
      795 * P.d₁ * e ^ 2 * G * P.q₂ / (64 * a ^ 5), 4, -2, 0),
    (-(225 * P.d₁ * e ^ 2 * G * P.M₂ * P.q₁ / (448 * a ^ 5 * P.M₁)) -
      45 * P.d₁ * e ^ 2 * G * P.q₂ / (64 * a ^ 5), 0, 2, 0) ]

private def v4SecondaryFourModes (P : BinaryEllipsoids) (G a e : ℝ) : List (ℝ × ℤ × ℤ × ℤ) :=
  [ (-(75 * P.d₂ ^ 2 * e ^ 2 * G * P.M₁ / (128 * a ^ 5 * P.M₂)), 2, 0, -4),
    (225 * P.d₂ ^ 2 * e * G * P.M₁ / (128 * a ^ 5 * P.M₂), 3, 0, -4),
    (-(75 * P.d₂ ^ 2 * G * P.M₁ / (64 * a ^ 5 * P.M₂)) +
      825 * P.d₂ ^ 2 * e ^ 2 * G * P.M₁ / (64 * a ^ 5 * P.M₂), 4, 0, -4),
    (-(975 * P.d₂ ^ 2 * e * G * P.M₁ / (128 * a ^ 5 * P.M₂)), 5, 0, -4),
    (-(3825 * P.d₂ ^ 2 * e ^ 2 * G * P.M₁ / (128 * a ^ 5 * P.M₂)), 6, 0, -4) ]

private def v4SecondaryTwoModes (P : BinaryEllipsoids) (G a e : ℝ) : List (ℝ × ℤ × ℤ × ℤ) :=
  [ (-(15 * P.d₂ * e * G * P.q₁ / (32 * a ^ 5)) -
      75 * P.d₂ * e * G * P.M₁ * P.q₂ / (224 * a ^ 5 * P.M₂), 1, 0, -2),
    (-(15 * P.d₂ * G * P.q₁ / (16 * a ^ 5)) - 15 * P.d₂ * e ^ 2 * G * P.q₁ / (16 * a ^ 5) -
      75 * P.d₂ * G * P.M₁ * P.q₂ / (112 * a ^ 5 * P.M₂) -
      75 * P.d₂ * e ^ 2 * G * P.M₁ * P.q₂ / (112 * a ^ 5 * P.M₂), 2, 0, -2),
    (-(135 * P.d₂ * e * G * P.q₁ / (32 * a ^ 5)) -
      675 * P.d₂ * e * G * P.M₁ * P.q₂ / (224 * a ^ 5 * P.M₂), 3, 0, -2),
    (-(795 * P.d₂ * e ^ 2 * G * P.q₁ / (64 * a ^ 5)) -
      3975 * P.d₂ * e ^ 2 * G * P.M₁ * P.q₂ / (448 * a ^ 5 * P.M₂), 4, 0, -2),
    (-(45 * P.d₂ * e ^ 2 * G * P.q₁ / (64 * a ^ 5)) -
      225 * P.d₂ * e ^ 2 * G * P.M₁ * P.q₂ / (448 * a ^ 5 * P.M₂), 0, 0, 2) ]

private def v4CoupledModes (P : BinaryEllipsoids) (G a e : ℝ) : List (ℝ × ℤ × ℤ × ℤ) :=
  [ (-(105 * P.d₁ * P.d₂ * e ^ 2 * G / (64 * a ^ 5)), 2, -2, -2),
    (315 * P.d₁ * P.d₂ * e * G / (64 * a ^ 5), 3, -2, -2),
    (-(105 * P.d₁ * P.d₂ * G / (32 * a ^ 5)) + 1155 * P.d₁ * P.d₂ * e ^ 2 * G / (32 * a ^ 5),
      4, -2, -2),
    (-(1365 * P.d₁ * P.d₂ * e * G / (64 * a ^ 5)), 5, -2, -2),
    (-(5355 * P.d₁ * P.d₂ * e ^ 2 * G / (64 * a ^ 5)), 6, -2, -2),
    (-(9 * P.d₁ * P.d₂ * G / (32 * a ^ 5)) - 45 * P.d₁ * P.d₂ * e ^ 2 * G / (32 * a ^ 5),
      0, 2, -2),
    (-(45 * P.d₁ * P.d₂ * e * G / (64 * a ^ 5)), 1, 2, -2),
    (-(45 * P.d₁ * P.d₂ * e ^ 2 * G / (32 * a ^ 5)), 2, 2, -2),
    (-(45 * P.d₁ * P.d₂ * e * G / (64 * a ^ 5)), 1, -2, 2),
    (-(45 * P.d₁ * P.d₂ * e ^ 2 * G / (32 * a ^ 5)), 2, -2, 2) ]

private lemma evalCosModes_append (l₁ l₂ : List (ℝ × ℤ × ℤ × ℤ)) (θ₁ θ₂ t : ℝ) :
    evalCosModes (l₁ ++ l₂) θ₁ θ₂ t = evalCosModes l₁ θ₁ θ₂ t + evalCosModes l₂ θ₁ θ₂ t := by
  simp [evalCosModes]

private lemma evalCosModes_scaleModes (χ : ℝ) (l : List (ℝ × ℤ × ℤ × ℤ)) (θ₁ θ₂ t : ℝ) :
    evalCosModes (scaleModes χ l) θ₁ θ₂ t = χ * evalCosModes l θ₁ θ₂ t := by
  induction l with
  | nil => simp [evalCosModes, scaleModes]
  | cons m ms ih =>
    rcases m with ⟨c, kt, k1, k2⟩
    simp only [scaleModes, List.map_cons, evalCosModes, List.sum_cons] at ih ⊢; rw [ih]; ring

private lemma v4PrimaryFour_eq_modes (P : BinaryEllipsoids) (G a e θ₁ θ₂ t : ℝ) :
    v4OrderTwoPrimaryFour P G a e θ₁ t = evalCosModes (v4PrimaryFourModes P G a e) θ₁ θ₂ t := by
  rw [v4OrderTwoPrimaryFour_def, evalCosModes, v4PrimaryFourModes]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast
  simp only [zero_mul, add_zero,
    show ∀ k : ℝ, k * t + -4 * θ₁ = k * t - 4 * θ₁ from fun _ ↦ by ring]; ring

private lemma v4PrimaryTwo_eq_modes (P : BinaryEllipsoids) (G a e θ₁ θ₂ t : ℝ) :
    v4OrderTwoPrimaryTwo P G a e θ₁ t = evalCosModes (v4PrimaryTwoModes P G a e) θ₁ θ₂ t := by
  rw [v4OrderTwoPrimaryTwo_def, evalCosModes, v4PrimaryTwoModes]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast
  simp only [zero_mul, zero_add, add_zero, one_mul,
    show ∀ k : ℝ, k + -2 * θ₁ = k - 2 * θ₁ from fun _ ↦ by ring]; ring

private lemma v4SecondaryFour_eq_modes (P : BinaryEllipsoids) (G a e θ₁ θ₂ t : ℝ) :
    v4OrderTwoSecondaryFour P G a e θ₂ t = evalCosModes (v4SecondaryFourModes P G a e) θ₁ θ₂ t := by
  rw [v4OrderTwoSecondaryFour_def, evalCosModes, v4SecondaryFourModes]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast
  simp only [zero_mul, add_zero,
    show ∀ k : ℝ, k * t + -4 * θ₂ = k * t - 4 * θ₂ from fun _ ↦ by ring]; ring

private lemma v4SecondaryTwo_eq_modes (P : BinaryEllipsoids) (G a e θ₁ θ₂ t : ℝ) :
    v4OrderTwoSecondaryTwo P G a e θ₂ t = evalCosModes (v4SecondaryTwoModes P G a e) θ₁ θ₂ t := by
  rw [v4OrderTwoSecondaryTwo_def, evalCosModes, v4SecondaryTwoModes]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast
  simp only [zero_mul, zero_add, add_zero, one_mul,
    show ∀ k : ℝ, k + -2 * θ₂ = k - 2 * θ₂ from fun _ ↦ by ring]; ring

private lemma v4Coupled_eq_modes (P : BinaryEllipsoids) (G a e θ₁ θ₂ t : ℝ) :
    v4OrderTwoCoupled P G a e θ₁ θ₂ t = evalCosModes (v4CoupledModes P G a e) θ₁ θ₂ t := by
  rw [v4OrderTwoCoupled_def, evalCosModes, v4CoupledModes]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast
  simp only [zero_mul, zero_add, add_zero, one_mul,
    show ∀ k : ℝ, k * t + -2 * θ₁ + -2 * θ₂ = k * t - 2 * θ₁ - 2 * θ₂ from fun _ ↦ by ring,
    show 2 * θ₁ + -2 * θ₂ = 2 * θ₁ - 2 * θ₂ by ring,
    show ∀ k : ℝ, k + 2 * θ₁ + -2 * θ₂ = k + 2 * θ₁ - 2 * θ₂ from fun _ ↦ by ring,
    show ∀ k : ℝ, k + -2 * θ₁ + 2 * θ₂ = k - 2 * θ₁ + 2 * θ₂ from fun _ ↦ by ring]; ring

private def v2RadialPart (P : BinaryEllipsoids) (G a e t : ℝ) : ℝ :=
  -(G * P.M₂ * P.q₁ / (4 * a ^ 3)) - 3 * e ^ 2 * G * P.M₂ * P.q₁ / (8 * a ^ 3) -
  G * P.M₁ * P.q₂ / (4 * a ^ 3) - 3 * e ^ 2 * G * P.M₁ * P.q₂ / (8 * a ^ 3) -
  3 * e * G * P.M₂ * P.q₁ * Real.cos t / (4 * a ^ 3) -
  3 * e * G * P.M₁ * P.q₂ * Real.cos t / (4 * a ^ 3) -
  9 * e ^ 2 * G * P.M₂ * P.q₁ * Real.cos (2 * t) / (8 * a ^ 3) -
  9 * e ^ 2 * G * P.M₁ * P.q₂ * Real.cos (2 * t) / (8 * a ^ 3)

private def v2SecondaryPart (P : BinaryEllipsoids) (G a e θ₂ t : ℝ) : ℝ :=
  3 * P.d₂ * e * G * P.M₁ * Real.cos (t - 2 * θ₂) / (8 * a ^ 3) -
  3 * P.d₂ * G * P.M₁ * Real.cos (2 * t - 2 * θ₂) / (4 * a ^ 3) +
  15 * P.d₂ * e ^ 2 * G * P.M₁ * Real.cos (2 * t - 2 * θ₂) / (8 * a ^ 3) -
  21 * P.d₂ * e * G * P.M₁ * Real.cos (3 * t - 2 * θ₂) / (8 * a ^ 3) -
  51 * P.d₂ * e ^ 2 * G * P.M₁ * Real.cos (4 * t - 2 * θ₂) / (8 * a ^ 3)

private def v2PrimaryPart (P : BinaryEllipsoids) (G a e θ₁ t : ℝ) : ℝ :=
  3 * P.d₁ * e * G * P.M₂ * Real.cos (t - 2 * θ₁) / (8 * a ^ 3) -
  3 * P.d₁ * G * P.M₂ * Real.cos (2 * t - 2 * θ₁) / (4 * a ^ 3) +
  15 * P.d₁ * e ^ 2 * G * P.M₂ * Real.cos (2 * t - 2 * θ₁) / (8 * a ^ 3) -
  21 * P.d₁ * e * G * P.M₂ * Real.cos (3 * t - 2 * θ₁) / (8 * a ^ 3) -
  51 * P.d₁ * e ^ 2 * G * P.M₂ * Real.cos (4 * t - 2 * θ₁) / (8 * a ^ 3)

private lemma v2PrimaryPart_eq_modes (P : BinaryEllipsoids) (G a e θ₁ θ₂ t : ℝ) :
    v2PrimaryPart P G a e θ₁ t = evalCosModes (v2PrimaryModes P G a e) θ₁ θ₂ t := by
  rw [v2PrimaryPart, evalCosModes, v2PrimaryModes]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast
  simp only [zero_mul, add_zero, one_mul,
    show ∀ k : ℝ, k + -2 * θ₁ = k - 2 * θ₁ from fun _ ↦ by ring]; ring

private lemma v2SecondaryPart_eq_modes (P : BinaryEllipsoids) (G a e θ₁ θ₂ t : ℝ) :
    v2SecondaryPart P G a e θ₂ t = evalCosModes (v2SecondaryModes P G a e) θ₁ θ₂ t := by
  rw [v2SecondaryPart, evalCosModes, v2SecondaryModes]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast
  simp only [zero_mul, add_zero, one_mul,
    show ∀ k : ℝ, k + -2 * θ₂ = k - 2 * θ₂ from fun _ ↦ by ring]; ring

private lemma avg_deriv_theta₁_modes (P : BinaryEllipsoids) (G a e χ : ℝ) (p₁ p₂ : ℤ)
    {q : ℤ} (hq : 0 < q) (φ₁ φ₂ : ℝ) :
    (1 / ((q : ℝ) * (2 * Real.pi))) * ∫ t in (0 : ℝ)..((q : ℝ) * (2 * Real.pi)),
        deriv (fun u ↦ potentialChiOrderTwo P G a e χ u (φ₂ / 2 + (p₂ : ℝ) / q * t) t)
          (φ₁ / 2 + (p₁ : ℝ) / q * t) =
      (((derivModes₁ (v2PrimaryModes P G a e ++ scaleModes χ (v4PrimaryFourModes P G a e ++
          v4PrimaryTwoModes P G a e ++ v4CoupledModes P G a e))).filter
          (fun m ↦ m.2.1 * q + m.2.2.1 * p₁ + m.2.2.2 * p₂ == 0)).map
          (fun (c, _, k1, k2) ↦ c * Real.sin ((k1 : ℝ) / 2 * φ₁ + (k2 : ℝ) / 2 * φ₂))).sum := by
  have hderiv : ∀ t : ℝ, deriv (fun u ↦ potentialChiOrderTwo P G a e χ u
      (φ₂ / 2 + (p₂ : ℝ) / q * t) t) (φ₁ / 2 + (p₁ : ℝ) / q * t) = evalSinModes (derivModes₁
        (v2PrimaryModes P G a e ++ scaleModes χ (v4PrimaryFourModes P G a e ++
          v4PrimaryTwoModes P G a e ++ v4CoupledModes P G a e)))
        (φ₁ / 2 + (p₁ : ℝ) / q * t) (φ₂ / 2 + (p₂ : ℝ) / q * t) t := fun t ↦ by
    let θ₂ := φ₂ / 2 + (p₂ : ℝ) / q * t
    let cRest := v2RadialPart P G a e t + v2SecondaryPart P G a e θ₂ t +
      χ * (v4OrderTwoRadialConst P G a e + v4OrderTwoRadialOsc P G a e t +
        v4OrderTwoSecondaryFour P G a e θ₂ t + v4OrderTwoSecondaryTwo P G a e θ₂ t)
    have hpot : (fun u ↦ potentialChiOrderTwo P G a e χ u θ₂ t) = fun u ↦ cRest + evalCosModes
        (v2PrimaryModes P G a e ++ scaleModes χ (v4PrimaryFourModes P G a e ++
          v4PrimaryTwoModes P G a e ++ v4CoupledModes P G a e)) u θ₂ t := by
      ext u; rw [potentialChiOrderTwo_def, show v2OrderTwo P G a e u θ₂ t = v2RadialPart P G a e t +
        v2SecondaryPart P G a e θ₂ t + v2PrimaryPart P G a e u t by
          rw [v2OrderTwo_def, v2RadialPart, v2SecondaryPart, v2PrimaryPart]; ring,
        v2PrimaryPart_eq_modes _ _ _ _ _ θ₂, v4OrderTwo_def, v4PrimaryFour_eq_modes _ _ _ _ _ θ₂,
        v4PrimaryTwo_eq_modes _ _ _ _ _ θ₂, v4Coupled_eq_modes]
      simp only [evalCosModes_append, evalCosModes_scaleModes]; dsimp [cRest]; ring
    rw [hpot]; exact ((hasDerivAt_evalCosModes_theta₁ _ _ θ₂ t).const_add cRest).deriv
  simp_rw [hderiv]; exact avg_evalSinModes _ p₁ p₂ hq φ₁ φ₂

private lemma avg_deriv_theta₂_modes (P : BinaryEllipsoids) (G a e χ : ℝ) (p₁ p₂ : ℤ)
    {q : ℤ} (hq : 0 < q) (φ₁ φ₂ : ℝ) :
    (1 / ((q : ℝ) * (2 * Real.pi))) * ∫ t in (0 : ℝ)..((q : ℝ) * (2 * Real.pi)),
        deriv (fun v ↦ potentialChiOrderTwo P G a e χ (φ₁ / 2 + (p₁ : ℝ) / q * t) v t)
          (φ₂ / 2 + (p₂ : ℝ) / q * t) =
      (((derivModes₂ (v2SecondaryModes P G a e ++ scaleModes χ (v4SecondaryFourModes P G a e ++
          v4SecondaryTwoModes P G a e ++ v4CoupledModes P G a e))).filter
          (fun m ↦ m.2.1 * q + m.2.2.1 * p₁ + m.2.2.2 * p₂ == 0)).map
          (fun (c, _, k1, k2) ↦ c * Real.sin ((k1 : ℝ) / 2 * φ₁ + (k2 : ℝ) / 2 * φ₂))).sum := by
  have hderiv : ∀ t : ℝ, deriv (fun v ↦ potentialChiOrderTwo P G a e χ
      (φ₁ / 2 + (p₁ : ℝ) / q * t) v t) (φ₂ / 2 + (p₂ : ℝ) / q * t) = evalSinModes (derivModes₂
        (v2SecondaryModes P G a e ++ scaleModes χ (v4SecondaryFourModes P G a e ++
          v4SecondaryTwoModes P G a e ++ v4CoupledModes P G a e)))
        (φ₁ / 2 + (p₁ : ℝ) / q * t) (φ₂ / 2 + (p₂ : ℝ) / q * t) t := fun t ↦ by
    let θ₁ := φ₁ / 2 + (p₁ : ℝ) / q * t
    let cRest := v2RadialPart P G a e t + v2PrimaryPart P G a e θ₁ t +
      χ * (v4OrderTwoRadialConst P G a e + v4OrderTwoRadialOsc P G a e t +
        v4OrderTwoPrimaryFour P G a e θ₁ t + v4OrderTwoPrimaryTwo P G a e θ₁ t)
    have hpot : (fun v ↦ potentialChiOrderTwo P G a e χ θ₁ v t) = fun v ↦ cRest + evalCosModes
        (v2SecondaryModes P G a e ++ scaleModes χ (v4SecondaryFourModes P G a e ++
          v4SecondaryTwoModes P G a e ++ v4CoupledModes P G a e)) θ₁ v t := by
      ext v; rw [potentialChiOrderTwo_def, show v2OrderTwo P G a e θ₁ v t = v2RadialPart P G a e t +
        v2PrimaryPart P G a e θ₁ t + v2SecondaryPart P G a e v t by
          rw [v2OrderTwo_def, v2RadialPart, v2PrimaryPart, v2SecondaryPart],
        v2SecondaryPart_eq_modes _ _ _ _ θ₁, v4OrderTwo_def, v4SecondaryFour_eq_modes _ _ _ _ θ₁,
        v4SecondaryTwo_eq_modes _ _ _ _ θ₁, v4Coupled_eq_modes]
      simp only [evalCosModes_append, evalCosModes_scaleModes]; dsimp [cRest]; ring
    rw [hpot]; exact ((hasDerivAt_evalCosModes_theta₂ _ θ₁ _ t).const_add cRest).deriv
  simp_rw [hderiv]; exact avg_evalSinModes _ p₁ p₂ hq φ₁ φ₂

/-- **Trigonometric resonance averaging for `(1:1, 1:1)` (body 1)**: averaging
$\partial_{\theta_1} V^{(\chi)}$ along $\theta_j = \varphi_j / 2 + t$ over $[0, 2\pi]$ yields
the exact resonant torque with `coupling11`. -/
theorem avg_deriv_theta₁_coupling11 (P : BinaryEllipsoids) (G a e χ φ₁ φ₂ : ℝ) :
    (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi),
        deriv (fun u ↦ potentialChiOrderTwo P G a e χ u (φ₂ / 2 + t) t) (φ₁ / 2 + t) =
      (coupling11 P G a e).K₁ * Real.sin φ₁ + χ * ((coupling11 P G a e).K₂ * Real.sin φ₁ +
        (coupling11 P G a e).K₃ * Real.sin (2 * φ₁) +
        (coupling11 P G a e).K₄ * Real.sin (φ₁ + φ₂) +
        (coupling11 P G a e).K₅ * Real.sin (φ₁ - φ₂)) := by
  have havg := avg_deriv_theta₁_modes P G a e χ 1 1 (q := 1) (by decide) φ₁ φ₂
  simp only [Int.cast_one, div_one, one_mul] at havg; rw [havg]
  simp only [v2PrimaryModes, v4PrimaryFourModes, v4PrimaryTwoModes, v4CoupledModes, derivModes₁,
    scaleModes, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.filter_cons,
    List.filter_nil, BEq.beq]; norm_num
  rw [show -φ₁ + -φ₂ = -(φ₁ + φ₂) by ring, Real.sin_neg, show φ₁ + -φ₂ = φ₁ - φ₂ by ring]; ring

/-- **Trigonometric resonance averaging for `(1:1, 1:1)` (body 2)**: averaging
$\partial_{\theta_2} V^{(\chi)}$ along $\theta_j = \varphi_j / 2 + t$ over $[0, 2\pi]$ yields
the exact resonant torque with `coupling11`. -/
theorem avg_deriv_theta₂_coupling11 (P : BinaryEllipsoids) (G a e χ φ₁ φ₂ : ℝ) :
    (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi),
        deriv (fun v ↦ potentialChiOrderTwo P G a e χ (φ₁ / 2 + t) v t) (φ₂ / 2 + t) =
      (coupling11 P G a e).L₁ * Real.sin φ₂ + χ * ((coupling11 P G a e).L₂ * Real.sin φ₂ +
        (coupling11 P G a e).L₃ * Real.sin (2 * φ₂) +
        (coupling11 P G a e).L₄ * Real.sin (φ₁ + φ₂) -
        (coupling11 P G a e).L₅ * Real.sin (φ₁ - φ₂)) := by
  have havg := avg_deriv_theta₂_modes P G a e χ 1 1 (q := 1) (by decide) φ₁ φ₂
  simp only [Int.cast_one, div_one, one_mul] at havg; rw [havg]
  simp only [v2SecondaryModes, v4SecondaryFourModes, v4SecondaryTwoModes, v4CoupledModes,
    derivModes₂, scaleModes, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.filter_cons, List.filter_nil, BEq.beq]; norm_num
  rw [show -φ₁ + -φ₂ = -(φ₁ + φ₂) by ring, Real.sin_neg, show φ₁ + -φ₂ = φ₁ - φ₂ by ring]; ring

/-- **Trigonometric resonance averaging for `(3:2, 3:2)` (body 1)**: averaging
$\partial_{\theta_1} V^{(\chi)}$ along $\theta_j = \varphi_j / 2 + \frac{3}{2} t$ over $[0, 4\pi]$
yields the exact resonant torque with `coupling32`. -/
theorem avg_deriv_theta₁_coupling32 (P : BinaryEllipsoids) (G a e χ φ₁ φ₂ : ℝ) :
    (1 / (4 * Real.pi)) * ∫ t in (0 : ℝ)..(4 * Real.pi),
        deriv (fun u ↦ potentialChiOrderTwo P G a e χ u (φ₂ / 2 + (3 / 2 : ℝ) * t) t)
          (φ₁ / 2 + (3 / 2 : ℝ) * t) =
      (coupling32 P G a e).K₁ * Real.sin φ₁ + χ * ((coupling32 P G a e).K₂ * Real.sin φ₁ +
        (coupling32 P G a e).K₃ * Real.sin (2 * φ₁) +
        (coupling32 P G a e).K₄ * Real.sin (φ₁ + φ₂) +
        (coupling32 P G a e).K₅ * Real.sin (φ₁ - φ₂)) := by
  have havg := avg_deriv_theta₁_modes P G a e χ 3 3 (q := 2) (by decide) φ₁ φ₂
  rw [show ((2 : ℤ) : ℝ) * (2 * Real.pi) = 4 * Real.pi by norm_num; ring,
    show ((3 : ℤ) : ℝ) / ((2 : ℤ) : ℝ) = (3 / 2 : ℝ) by norm_num] at havg; rw [havg]
  simp only [v2PrimaryModes, v4PrimaryFourModes, v4PrimaryTwoModes, v4CoupledModes, derivModes₁,
    scaleModes, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.filter_cons,
    List.filter_nil, BEq.beq]; norm_num
  rw [show -φ₁ + -φ₂ = -(φ₁ + φ₂) by ring, Real.sin_neg, show φ₁ + -φ₂ = φ₁ - φ₂ by ring]; ring

/-- **Trigonometric resonance averaging for `(3:2, 3:2)` (body 2)**: averaging
$\partial_{\theta_2} V^{(\chi)}$ along $\theta_j = \varphi_j / 2 + \frac{3}{2} t$ over $[0, 4\pi]$
yields $L_1 \sin \varphi_2 + \chi (L_2 \sin \varphi_2 + L_3 \sin(2\varphi_2) +
L_4 \sin(\varphi_1 + \varphi_2) - L_5 \sin(\varphi_1 - \varphi_2))$ with `coupling32` (confirming
$L_2 \sin \varphi_2$ rather than $L_2 \sin \varphi_1$). -/
theorem avg_deriv_theta₂_coupling32 (P : BinaryEllipsoids) (G a e χ φ₁ φ₂ : ℝ) :
    (1 / (4 * Real.pi)) * ∫ t in (0 : ℝ)..(4 * Real.pi),
        deriv (fun v ↦ potentialChiOrderTwo P G a e χ (φ₁ / 2 + (3 / 2 : ℝ) * t) v t)
          (φ₂ / 2 + (3 / 2 : ℝ) * t) =
      (coupling32 P G a e).L₁ * Real.sin φ₂ + χ * ((coupling32 P G a e).L₂ * Real.sin φ₂ +
        (coupling32 P G a e).L₃ * Real.sin (2 * φ₂) +
        (coupling32 P G a e).L₄ * Real.sin (φ₁ + φ₂) -
        (coupling32 P G a e).L₅ * Real.sin (φ₁ - φ₂)) := by
  have havg := avg_deriv_theta₂_modes P G a e χ 3 3 (q := 2) (by decide) φ₁ φ₂
  rw [show ((2 : ℤ) : ℝ) * (2 * Real.pi) = 4 * Real.pi by norm_num; ring,
    show ((3 : ℤ) : ℝ) / ((2 : ℤ) : ℝ) = (3 / 2 : ℝ) by norm_num] at havg; rw [havg]
  simp only [v2SecondaryModes, v4SecondaryFourModes, v4SecondaryTwoModes, v4CoupledModes,
    derivModes₂, scaleModes, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.filter_cons, List.filter_nil, BEq.beq]; norm_num
  rw [show -φ₁ + -φ₂ = -(φ₁ + φ₂) by ring, Real.sin_neg, show φ₁ + -φ₂ = φ₁ - φ₂ by ring]; ring

/-- **Trigonometric resonance averaging for `(1:1, 3:2)` (body 1)**: averaging
$\partial_{\theta_1} V^{(\chi)}$ along $\theta_1 = \varphi_1 / 2 + t$,
$\theta_2 = \varphi_2 / 2 + \frac{3}{2} t$ over $[0, 4\pi]$ yields the exact resonant torque with
`coupling1132`. -/
theorem avg_deriv_theta₁_coupling1132 (P : BinaryEllipsoids) (G a e χ φ₁ φ₂ : ℝ) :
    (1 / (4 * Real.pi)) * ∫ t in (0 : ℝ)..(4 * Real.pi),
        deriv (fun u ↦ potentialChiOrderTwo P G a e χ u (φ₂ / 2 + (3 / 2 : ℝ) * t) t)
          (φ₁ / 2 + t) =
      (coupling1132 P G a e).K₁ * Real.sin φ₁ + χ * ((coupling1132 P G a e).K₂ * Real.sin φ₁ +
        (coupling1132 P G a e).K₃ * Real.sin (2 * φ₁) +
        (coupling1132 P G a e).K₄ * Real.sin (φ₁ + φ₂) +
        (coupling1132 P G a e).K₅ * Real.sin (φ₁ - φ₂)) := by
  have havg := avg_deriv_theta₁_modes P G a e χ 2 3 (q := 2) (by decide) φ₁ φ₂
  rw [show ((2 : ℤ) : ℝ) * (2 * Real.pi) = 4 * Real.pi by norm_num; ring,
    show ((2 : ℤ) : ℝ) / ((2 : ℤ) : ℝ) = 1 by norm_num,
    show ((3 : ℤ) : ℝ) / ((2 : ℤ) : ℝ) = (3 / 2 : ℝ) by norm_num] at havg
  simp only [one_mul] at havg; rw [havg]
  simp only [v2PrimaryModes, v4PrimaryFourModes, v4PrimaryTwoModes, v4CoupledModes, derivModes₁,
    scaleModes, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.filter_cons,
    List.filter_nil, BEq.beq]; norm_num
  rw [show -φ₁ + -φ₂ = -(φ₁ + φ₂) by ring, Real.sin_neg, show φ₁ + -φ₂ = φ₁ - φ₂ by ring]; ring

/-- **Trigonometric resonance averaging for `(1:1, 3:2)` (body 2)**: averaging
$\partial_{\theta_2} V^{(\chi)}$ along $\theta_1 = \varphi_1 / 2 + t$,
$\theta_2 = \varphi_2 / 2 + \frac{3}{2} t$ over $[0, 4\pi]$ yields the exact resonant torque with
`coupling1132`. -/
theorem avg_deriv_theta₂_coupling1132 (P : BinaryEllipsoids) (G a e χ φ₁ φ₂ : ℝ) :
    (1 / (4 * Real.pi)) * ∫ t in (0 : ℝ)..(4 * Real.pi),
        deriv (fun v ↦ potentialChiOrderTwo P G a e χ (φ₁ / 2 + t) v t)
          (φ₂ / 2 + (3 / 2 : ℝ) * t) =
      (coupling1132 P G a e).L₁ * Real.sin φ₂ + χ * ((coupling1132 P G a e).L₂ * Real.sin φ₂ +
        (coupling1132 P G a e).L₃ * Real.sin (2 * φ₂) +
        (coupling1132 P G a e).L₄ * Real.sin (φ₁ + φ₂) -
        (coupling1132 P G a e).L₅ * Real.sin (φ₁ - φ₂)) := by
  have havg := avg_deriv_theta₂_modes P G a e χ 2 3 (q := 2) (by decide) φ₁ φ₂
  rw [show ((2 : ℤ) : ℝ) * (2 * Real.pi) = 4 * Real.pi by norm_num; ring,
    show ((2 : ℤ) : ℝ) / ((2 : ℤ) : ℝ) = 1 by norm_num,
    show ((3 : ℤ) : ℝ) / ((2 : ℤ) : ℝ) = (3 / 2 : ℝ) by norm_num] at havg
  simp only [one_mul] at havg; rw [havg]
  simp only [v2SecondaryModes, v4SecondaryFourModes, v4SecondaryTwoModes, v4CoupledModes,
    derivModes₂, scaleModes, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.filter_cons, List.filter_nil, BEq.beq]; norm_num
  rw [show -φ₁ + -φ₂ = -(φ₁ + φ₂) by ring, Real.sin_neg, show φ₁ + -φ₂ = φ₁ - φ₂ by ring]; ring

/-! ### 5. Sign, Positivity, and Concrete Benchmark Theorems -/

private lemma sq_lt_of_nonneg_of_lt_sqrt {e r : ℝ} (he : 0 ≤ e) (hr : 0 ≤ r)
    (hlt : e < Real.sqrt r) : e ^ 2 < r := by
  calc e ^ 2 < (Real.sqrt r) ^ 2 := by nlinarith [Real.sqrt_nonneg r]
    _ = r := Real.sq_sqrt hr

/-- For `coupling11`, $K_2, L_2, K_5, L_5 > 0$ whenever $d_1, d_2, G, a > 0$ (for all $e \in
\mathbb{R}$, hence for $0 \le e$). -/
theorem coupling11_K₂_L₂_K₅_L₅_pos {P : BinaryEllipsoids} {G a e : ℝ}
    (hd₁ : 0 < P.d₁) (hd₂ : 0 < P.d₂) (hG : 0 < G) (ha : 0 < a) :
    0 < (coupling11 P G a e).K₂ ∧ 0 < (coupling11 P G a e).L₂ ∧
      0 < (coupling11 P G a e).K₅ ∧ 0 < (coupling11 P G a e).L₅ := by
  have hM₁ := P.M₁_pos; have hM₂ := P.M₂_pos
  have hq₁ : 0 < P.q₁ := lt_of_lt_of_le hd₁ P.d₁_le_q₁
  have hq₂ : 0 < P.q₂ := lt_of_lt_of_le hd₂ P.d₂_le_q₂
  dsimp [coupling11]
  refine ⟨add_pos_of_pos_of_nonneg (by positivity) (by positivity),
    add_pos_of_pos_of_nonneg (by positivity) (by positivity),
    add_pos_of_pos_of_nonneg (by positivity) (by positivity),
    add_pos_of_pos_of_nonneg (by positivity) (by positivity)⟩

/-- Exact positivity characterizations for `coupling11`: $K_1, L_1 > 0 \iff e^2 < 2/5$, and
$K_3, L_3, K_4, L_4 > 0 \iff e^2 < 1/11$ (for $d_1, d_2, G, a > 0$). -/
theorem coupling11_pos_iff {P : BinaryEllipsoids} {G a e : ℝ}
    (hd₁ : 0 < P.d₁) (hd₂ : 0 < P.d₂) (hG : 0 < G) (ha : 0 < a) :
    (0 < (coupling11 P G a e).K₁ ↔ e ^ 2 < 2 / 5) ∧
      (0 < (coupling11 P G a e).L₁ ↔ e ^ 2 < 2 / 5) ∧
      (0 < (coupling11 P G a e).K₃ ↔ e ^ 2 < 1 / 11) ∧
      (0 < (coupling11 P G a e).L₃ ↔ e ^ 2 < 1 / 11) ∧
      (0 < (coupling11 P G a e).K₄ ↔ e ^ 2 < 1 / 11) ∧
      (0 < (coupling11 P G a e).L₄ ↔ e ^ 2 < 1 / 11) := by
  have hM₁ := P.M₁_pos; have hM₂ := P.M₂_pos
  have h25 : 0 < 1 - 5 / 2 * e ^ 2 ↔ e ^ 2 < 2 / 5 := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have h11 : 0 < 1 - 11 * e ^ 2 ↔ e ^ 2 < 1 / 11 := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  dsimp [coupling11]
  exact ⟨(mul_pos_iff_of_pos_left (by positivity)).trans h25,
    (mul_pos_iff_of_pos_left (by positivity)).trans h25,
    (mul_pos_iff_of_pos_left (by positivity)).trans h11,
    (mul_pos_iff_of_pos_left (by positivity)).trans h11,
    (mul_pos_iff_of_pos_left (by positivity)).trans h11,
    (mul_pos_iff_of_pos_left (by positivity)).trans h11⟩

/-- For `coupling11`, $0 \le e < \sqrt{2/5}$ implies $K_1, L_1 > 0$, and $0 \le e < 1/\sqrt{11}$
implies $K_3, L_3, K_4, L_4 > 0$ (`CNSNS_2024.tex` line 437). -/
theorem coupling11_pos_of_lt_sqrt {P : BinaryEllipsoids} {G a e : ℝ}
    (hd₁ : 0 < P.d₁) (hd₂ : 0 < P.d₂) (hG : 0 < G) (ha : 0 < a) (he : 0 ≤ e) :
    (e < Real.sqrt (2 / 5) → 0 < (coupling11 P G a e).K₁ ∧ 0 < (coupling11 P G a e).L₁) ∧
      (e < 1 / Real.sqrt 11 → 0 < (coupling11 P G a e).K₃ ∧ 0 < (coupling11 P G a e).L₃ ∧
        0 < (coupling11 P G a e).K₄ ∧ 0 < (coupling11 P G a e).L₄) := by
  have hiff := coupling11_pos_iff (e := e) hd₁ hd₂ hG ha
  refine ⟨fun hlt ↦ ⟨hiff.1.mpr (sq_lt_of_nonneg_of_lt_sqrt he (by norm_num) hlt),
      hiff.2.1.mpr (sq_lt_of_nonneg_of_lt_sqrt he (by norm_num) hlt)⟩, fun hlt ↦ ?_⟩
  have hsq := sq_lt_of_nonneg_of_lt_sqrt he (by norm_num)
    ((by rw [Real.sqrt_div (by norm_num), Real.sqrt_one] : 1 / Real.sqrt 11 = Real.sqrt (1 / 11)) ▸
      hlt)
  exact ⟨hiff.2.2.1.mpr hsq, hiff.2.2.2.1.mpr hsq, hiff.2.2.2.2.1.mpr hsq, hiff.2.2.2.2.2.mpr hsq⟩

/-- For `coupling32`, all ten coefficients are nonnegative whenever $G, a > 0$ and $0 \le e$. -/
theorem coupling32_nonneg {P : BinaryEllipsoids} {G a e : ℝ}
    (hG : 0 < G) (ha : 0 < a) (he : 0 ≤ e) :
    0 ≤ (coupling32 P G a e).K₁ ∧ 0 ≤ (coupling32 P G a e).K₂ ∧ 0 ≤ (coupling32 P G a e).K₃ ∧
      0 ≤ (coupling32 P G a e).K₄ ∧ 0 ≤ (coupling32 P G a e).K₅ ∧ 0 ≤ (coupling32 P G a e).L₁ ∧
      0 ≤ (coupling32 P G a e).L₂ ∧ 0 ≤ (coupling32 P G a e).L₃ ∧ 0 ≤ (coupling32 P G a e).L₄ ∧
      0 ≤ (coupling32 P G a e).L₅ := by
  have hM₁ := P.M₁_pos; have hM₂ := P.M₂_pos; have hd₁ := P.d₁_nonneg; have hd₂ := P.d₂_nonneg
  have hq₁ := le_trans hd₁ P.d₁_le_q₁; have hq₂ := le_trans hd₂ P.d₂_le_q₂; dsimp [coupling32]
  exact ⟨by positivity, by positivity, by positivity, by positivity, by positivity,
    by positivity, by positivity, by positivity, by positivity, by positivity⟩

/-- For `coupling32`, $K_5 > 0$ and $L_5 > 0$ for all $e \in \mathbb{R}$ whenever
$d_1, d_2, G, a > 0$. -/
theorem coupling32_K₅_L₅_pos {P : BinaryEllipsoids} {G a e : ℝ}
    (hd₁ : 0 < P.d₁) (hd₂ : 0 < P.d₂) (hG : 0 < G) (ha : 0 < a) :
    0 < (coupling32 P G a e).K₅ ∧ 0 < (coupling32 P G a e).L₅ := by
  dsimp [coupling32]
  exact ⟨add_pos_of_nonneg_of_pos (by positivity) (by positivity),
    add_pos_of_nonneg_of_pos (by positivity) (by positivity)⟩

/-- For `coupling32`, all ten coefficients are strictly positive whenever $d_1, d_2, G, a > 0$
and $0 < e$ (`CNSNS_2024.tex` line 688). -/
theorem coupling32_pos {P : BinaryEllipsoids} {G a e : ℝ}
    (hd₁ : 0 < P.d₁) (hd₂ : 0 < P.d₂) (hG : 0 < G) (ha : 0 < a) (he : 0 < e) :
    0 < (coupling32 P G a e).K₁ ∧ 0 < (coupling32 P G a e).K₂ ∧ 0 < (coupling32 P G a e).K₃ ∧
      0 < (coupling32 P G a e).K₄ ∧ 0 < (coupling32 P G a e).K₅ ∧ 0 < (coupling32 P G a e).L₁ ∧
      0 < (coupling32 P G a e).L₂ ∧ 0 < (coupling32 P G a e).L₃ ∧ 0 < (coupling32 P G a e).L₄ ∧
      0 < (coupling32 P G a e).L₅ := by
  have hM₁ := P.M₁_pos; have hM₂ := P.M₂_pos
  have hq₁ : 0 < P.q₁ := lt_of_lt_of_le hd₁ P.d₁_le_q₁
  have hq₂ : 0 < P.q₂ := lt_of_lt_of_le hd₂ P.d₂_le_q₂
  have ⟨hK₅, hL₅⟩ := coupling32_K₅_L₅_pos (e := e) hd₁ hd₂ hG ha; dsimp [coupling32]
  exact ⟨by positivity, by positivity, by positivity, by positivity, hK₅,
    by positivity, by positivity, by positivity, by positivity, hL₅⟩

/-- At $e = 0$, the $O(e)$ and $O(e^2)$ coefficients $K_1, \dots, K_4, L_1, \dots, L_4$ of
`coupling32` vanish. -/
theorem coupling32_zero_ecc (P : BinaryEllipsoids) (G a : ℝ) :
    (coupling32 P G a 0).K₁ = 0 ∧ (coupling32 P G a 0).K₂ = 0 ∧ (coupling32 P G a 0).K₃ = 0 ∧
      (coupling32 P G a 0).K₄ = 0 ∧ (coupling32 P G a 0).L₁ = 0 ∧ (coupling32 P G a 0).L₂ = 0 ∧
      (coupling32 P G a 0).L₃ = 0 ∧ (coupling32 P G a 0).L₄ = 0 := by
  simp [coupling32]

/-- Positivity and sign characterizations for `coupling1132` (`CNSNS_2024.tex` lines 737, 758):
$K_2 > 0$, $K_1 > 0 \iff e^2 < 2/5$, $K_3 > 0 \iff e^2 < 1/11$, and for $0 < e$ all remaining
coefficients as well as $K_4 - K_5$ and $L_4 - L_5$ are strictly positive. -/
theorem coupling1132_signs {P : BinaryEllipsoids} {G a e : ℝ}
    (hd₁ : 0 < P.d₁) (hd₂ : 0 < P.d₂) (hG : 0 < G) (ha : 0 < a) :
    0 < (coupling1132 P G a e).K₂ ∧ (0 < (coupling1132 P G a e).K₁ ↔ e ^ 2 < 2 / 5) ∧
      (0 < (coupling1132 P G a e).K₃ ↔ e ^ 2 < 1 / 11) ∧
      (0 < e → 0 < (coupling1132 P G a e).L₁ ∧ 0 < (coupling1132 P G a e).L₂ ∧
        0 < (coupling1132 P G a e).L₃ ∧ 0 < (coupling1132 P G a e).K₄ ∧
        0 < (coupling1132 P G a e).L₄ ∧ 0 < (coupling1132 P G a e).K₅ ∧
        0 < (coupling1132 P G a e).L₅ ∧
        0 < (coupling1132 P G a e).K₄ - (coupling1132 P G a e).K₅ ∧
        0 < (coupling1132 P G a e).L₄ - (coupling1132 P G a e).L₅) := by
  have hM₁ := P.M₁_pos; have hM₂ := P.M₂_pos
  have hq₁ : 0 < P.q₁ := lt_of_lt_of_le hd₁ P.d₁_le_q₁
  have hq₂ : 0 < P.q₂ := lt_of_lt_of_le hd₂ P.d₂_le_q₂
  have h11 := coupling11_pos_iff (e := e) hd₁ hd₂ hG ha
  refine ⟨(coupling11_K₂_L₂_K₅_L₅_pos hd₁ hd₂ hG ha).1, h11.1, h11.2.2.1, fun he ↦ ?_⟩
  have h32 := coupling32_pos hd₁ hd₂ hG ha he; dsimp [coupling1132]
  have hdiff : 1365 * P.d₁ * P.d₂ * e * G / (32 * a ^ 5) -
      45 * P.d₁ * P.d₂ * e * G / (32 * a ^ 5) = 1320 * P.d₁ * P.d₂ * e * G / (32 * a ^ 5) := by
    ring
  exact ⟨h32.2.2.2.2.2.1, by positivity, h32.2.2.2.2.2.2.2.1, by positivity, by positivity,
    by positivity, by positivity, by rw [hdiff]; positivity, by rw [hdiff]; positivity⟩

/-- For `coupling1132`, $0 \le e < \sqrt{2/5}$ implies $K_1 > 0$, $0 \le e < 1/\sqrt{11}$ implies
$K_3 > 0$, and at $e = 0$ all secondary/coupled coefficients vanish. -/
theorem coupling1132_sqrt_and_zero_ecc {P : BinaryEllipsoids} {G a e : ℝ}
    (hd₁ : 0 < P.d₁) (hd₂ : 0 < P.d₂) (hG : 0 < G) (ha : 0 < a) (he : 0 ≤ e) :
    (e < Real.sqrt (2 / 5) → 0 < (coupling1132 P G a e).K₁) ∧
      (e < 1 / Real.sqrt 11 → 0 < (coupling1132 P G a e).K₃) ∧
      ((coupling1132 P G a 0).L₁ = 0 ∧ (coupling1132 P G a 0).L₂ = 0 ∧
        (coupling1132 P G a 0).L₃ = 0 ∧ (coupling1132 P G a 0).K₄ = 0 ∧
        (coupling1132 P G a 0).L₄ = 0 ∧ (coupling1132 P G a 0).K₅ = 0 ∧
        (coupling1132 P G a 0).L₅ = 0 ∧ (coupling1132 P G a 0).K₄ - (coupling1132 P G a 0).K₅ = 0 ∧
        (coupling1132 P G a 0).L₄ - (coupling1132 P G a 0).L₅ = 0) := by
  have hs := coupling11_pos_of_lt_sqrt (e := e) hd₁ hd₂ hG ha he
  exact ⟨fun hlt ↦ (hs.1 hlt).1, fun hlt ↦ (hs.2 hlt).1, by simp [coupling1132]⟩

/-- Concrete intended-domain witness on `patroclusMenoetius` at $a = 18.2$,
$G = \mathrm{gravConst}(18.2)$, and $e = 0.02$: all resonant coupling coefficients in `(1:1, 1:1)`,
`(3:2, 3:2)`, and `(1:1, 3:2)` are strictly positive, while at $e = 1/2$ `(1:1, 1:1)` exhibits
$K_1 > 0 > K_3$ (threshold separation between $1/\sqrt{11}$ and $\sqrt{2/5}$). -/
theorem patroclusMenoetius_coupling_witness :
    let a : ℝ := 182 / 10
    let G : ℝ := patroclusMenoetius.gravConst a
    let e : ℝ := 2 / 100
    (0 < (coupling11 patroclusMenoetius G a e).K₁ ∧ 0 < (coupling11 patroclusMenoetius G a e).K₃ ∧
      0 < (coupling11 patroclusMenoetius G a e).K₄ ∧ 0 < (coupling11 patroclusMenoetius G a e).K₅) ∧
    (0 < (coupling32 patroclusMenoetius G a e).K₁ ∧ 0 < (coupling32 patroclusMenoetius G a e).L₂ ∧
      0 < (coupling32 patroclusMenoetius G a e).K₅) ∧
    (0 < (coupling1132 patroclusMenoetius G a e).K₄ -
      (coupling1132 patroclusMenoetius G a e).K₅) ∧
    (0 < (coupling11 patroclusMenoetius G a (1 / 2)).K₁ ∧
      (coupling11 patroclusMenoetius G a (1 / 2)).K₃ < 0) := by
  intro a G e
  have ha : 0 < a := by norm_num [a]
  have hG : 0 < G := by dsimp [G]; rw [patroclusMenoetius.gravConst_eq]; positivity
  have hd₁ : 0 < patroclusMenoetius.d₁ := by rw [patroclusMenoetius_d₁]; norm_num
  have hd₂ : 0 < patroclusMenoetius.d₂ := by rw [patroclusMenoetius_d₂]; norm_num
  have h11 := coupling11_pos_iff (e := e) hd₁ hd₂ hG ha
  have h5 := coupling11_K₂_L₂_K₅_L₅_pos (e := e) hd₁ hd₂ hG ha
  have h32 := coupling32_pos (e := e) hd₁ hd₂ hG ha (by norm_num [e])
  have h1132 := (coupling1132_signs (e := e) hd₁ hd₂ hG ha).2.2.2 (by norm_num [e])
  have hhalf := coupling11_pos_iff (e := 1 / 2) hd₁ hd₂ hG ha
  have hM₁ := patroclusMenoetius.M₁_pos; have hM₂ := patroclusMenoetius.M₂_pos
  have hK₃_neg : (coupling11 patroclusMenoetius G a (1 / 2)).K₃ < 0 := by
    dsimp [coupling11]; exact mul_neg_of_pos_of_neg (by positivity) (by norm_num)
  refine ⟨⟨h11.1.mpr (by norm_num [e]), h11.2.2.1.mpr (by norm_num [e]),
      h11.2.2.2.2.1.mpr (by norm_num [e]), h5.2.2.1⟩,
    ⟨h32.1, h32.2.2.2.2.2.2.1, h32.2.2.2.2.1⟩, h1132.2.2.2.2.2.2.2.1,
    ⟨hhalf.1.mpr (by norm_num), hK₃_neg⟩⟩

end Papers.arxiv_2510_21953

end
