module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfred M. Grundland, Javier de Lucas,
   Bartosz M. Zawora, "Stability analysis of the $(1+1)$-dimensional Nambu-Goto action gas
   models", arXiv:2503.19842 (v1), https://arxiv.org/abs/2503.19842. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2503_19842.BornInfeld
public import Papers.arxiv_2503_19842.ChaplyginGas

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Stability Analysis of Particular Trigonometric Solutions

Formalization of Section 6 (`\section{Stability analysis of particular solutions}`,
lines 604–640) of Grundland, de Lucas, and Zawora, *"Stability analysis of the
$(1+1)$-dimensional Nambu-Goto action gas models"* (`arXiv:2503.19842v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Common velocity potential and momentum**: `particularTheta`, `particularMomentum`,
  `particularMomentumC`, `deriv_particularTheta_x`, `deriv_particularTheta_t`,
  `one_le_particularMomentum`, and `particularMomentum_le_three`.
- **Chaplygin gas particular solution (Subsection 6.1)**: `chaplyginParticularRho`,
  `chaplyginParticularRhoC`, `chaplyginParticularConfig`,
  `particularMomentum_mul_chaplyginParticularRho`, `chaplyginParticularRho_bounds`,
  `chaplygin_particular_ham_eqs`, `chaplygin_particular_zero_gauge_eulerLagrange`,
  `chaplygin_particular_mem_leaf`, `chaplyginEqConfig_mem_particular_leaf`, and
  `chaplygin_particular_lyapunov_stability`.
- **Born-Infeld particular solution (Subsection 6.2)**: `bornInfeldParticularRho`,
  `bornInfeldParticularRhoC`, `bornInfeldParticularConfig`,
  `particularMomentum_mul_bornInfeldParticularRho`, `bornInfeldParticularRho_bounds`,
  `bornInfeld_particular_isEulerLagrangeSol`, `bornInfeld_particular_isHamiltonianSol`,
  `bornInfeld_particular_mem_manifold`, and `bornInfeld_particular_lyapunov_stability`.

## Source correspondence

Read against `main.tex` (`arXiv:2503.19842v1`):

- Subsection 6.1 (lines 609–623), trigonometric Chaplygin gas solution
  $\theta = \sin x + 2x - t$, $p = \cos x + 2$, $\rho = \frac{\sqrt{2\lambda}}{\cos x + 2}$:
  `particularTheta`, `particularMomentum`, `chaplyginParticularRho`,
  `particularMomentum_mul_chaplyginParticularRho`, `chaplyginParticularRho_bounds`,
  `chaplygin_particular_ham_eqs`, `chaplygin_particular_mem_leaf`,
  `chaplyginEqConfig_mem_particular_leaf`, and `chaplygin_particular_lyapunov_stability`.
- Subsection 6.2 (lines 625–639), trigonometric Born-Infeld solution
  $\theta = \sin x + 2x - t$, $p = \cos x + 2$, $\rho = \frac{1}{\cos x + 2}$:
  `bornInfeldParticularRho`, `particularMomentum_mul_bornInfeldParticularRho`,
  `bornInfeldParticularRho_bounds`, `bornInfeld_particular_isEulerLagrangeSol`,
  `bornInfeld_particular_isHamiltonianSol`, `bornInfeld_particular_mem_manifold`, and
  `bornInfeld_particular_lyapunov_stability`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace Papers.arxiv_2503_19842

/-! ### Common Velocity Potential and Momentum Profile -/

section CommonProfile

/-- Particular velocity potential $\theta(t, x) = \sin x + 2x - t$ shared by Subsections 6.1
and 6.2 (`main.tex` lines 614 and 630). -/
def particularTheta (t x : ℝ) : ℝ :=
  Real.sin x + 2 * x - t

/-- Definitional unfolding of `particularTheta`. -/
theorem particularTheta_def (t x : ℝ) :
    particularTheta t x = Real.sin x + 2 * x - t := rfl

/-- Evaluation of `particularTheta`. -/
@[simp, grind =]
theorem particularTheta_apply (t x : ℝ) :
    particularTheta t x = Real.sin x + 2 * x - t := rfl

/-- Particular momentum profile $p(x) = \cos x + 2$ (`main.tex` lines 621 and 637). -/
def particularMomentum (x : ℝ) : ℝ :=
  Real.cos x + 2

/-- Definitional unfolding of `particularMomentum`. -/
theorem particularMomentum_def (x : ℝ) :
    particularMomentum x = Real.cos x + 2 := rfl

/-- Evaluation of `particularMomentum`. -/
@[simp, grind =]
theorem particularMomentum_apply (x : ℝ) :
    particularMomentum x = Real.cos x + 2 := rfl

/-- Continuous-map wrapper for the spatial momentum $p(x) = \cos x + 2$. -/
def particularMomentumC : C(ℝ, ℝ) where
  toFun := particularMomentum
  continuous_toFun := Real.continuous_cos.add continuous_const

/-- Evaluation of `particularMomentumC`. -/
@[simp, grind =]
theorem particularMomentumC_apply (x : ℝ) :
    particularMomentumC x = Real.cos x + 2 := rfl

/-- Spatial derivative $\partial_x \theta(t, x) = \cos x + 2 = p(x)$. -/
@[simp, grind =]
theorem deriv_particularTheta_x (t x : ℝ) :
    deriv (particularTheta t) x = particularMomentum x := by
  have hd : HasDerivAt (fun y ↦ Real.sin y + 2 * y - t) (Real.cos x + 2) x := by
    convert ((Real.hasDerivAt_sin x).add ((hasDerivAt_id x).const_mul (2 : ℝ))).sub_const t using 1
    · ext y; simp
    · ring
  exact hd.deriv

/-- Temporal derivative $\partial_t \theta(t, x) = -1$. -/
theorem deriv_particularTheta_t (t x : ℝ) :
    deriv (fun s ↦ particularTheta s x) t = -1 := by
  have hd : HasDerivAt (fun s ↦ Real.sin x + 2 * x - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (Real.sin x + 2 * x)
  simp [particularTheta_apply]

/-- Lower bound $1 \le p(x)$ for $p(x) = \cos x + 2$. -/
theorem one_le_particularMomentum (x : ℝ) : 1 ≤ particularMomentum x := by
  rw [particularMomentum_apply]
  linarith [Real.neg_one_le_cos x]

/-- Upper bound $p(x) \le 3$ for $p(x) = \cos x + 2$. -/
theorem particularMomentum_le_three (x : ℝ) : particularMomentum x ≤ 3 := by
  rw [particularMomentum_apply]
  linarith [Real.cos_le_one x]

/-- Strict positivity $0 < p(x)$ for $p(x) = \cos x + 2$. -/
theorem particularMomentum_pos (x : ℝ) : 0 < particularMomentum x :=
  zero_lt_one.trans_le (one_le_particularMomentum x)

/-- Non-vanishing $p(x) \neq 0$ for $p(x) = \cos x + 2$. -/
theorem particularMomentum_ne_zero (x : ℝ) : particularMomentum x ≠ 0 :=
  (particularMomentum_pos x).ne'

end CommonProfile

/-! ### 6.1 Particular Solution of the $(1+1)$-Dimensional Chaplygin Gas Model -/

section ChaplyginParticular

/-- Spatial density profile $\rho(x) = \frac{\sqrt{2\lambda}}{\cos x + 2}$ of the particular
Chaplygin gas solution (`main.tex` line 615). -/
def chaplyginParticularRho (lam x : ℝ) : ℝ :=
  Real.sqrt (2 * lam) / (Real.cos x + 2)

/-- Definitional unfolding of `chaplyginParticularRho`. -/
theorem chaplyginParticularRho_def (lam x : ℝ) :
    chaplyginParticularRho lam x = Real.sqrt (2 * lam) / (Real.cos x + 2) := rfl

/-- Evaluation of `chaplyginParticularRho`. -/
@[simp, grind =]
theorem chaplyginParticularRho_apply (lam x : ℝ) :
    chaplyginParticularRho lam x = Real.sqrt (2 * lam) / (Real.cos x + 2) := rfl

/-- Continuous-map wrapper for $\rho(x) = \frac{\sqrt{2\lambda}}{\cos x + 2}$. -/
def chaplyginParticularRhoC (lam : ℝ) : C(ℝ, ℝ) where
  toFun := chaplyginParticularRho lam
  continuous_toFun :=
    continuous_const.div (Real.continuous_cos.add continuous_const) fun x ↦
      particularMomentum_ne_zero x

/-- Evaluation of `chaplyginParticularRhoC`. -/
@[simp, grind =]
theorem chaplyginParticularRhoC_apply (lam x : ℝ) :
    chaplyginParticularRhoC lam x = Real.sqrt (2 * lam) / (Real.cos x + 2) := rfl

/-- Spatial field pair $(p, \rho) = (\cos x + 2, \frac{\sqrt{2\lambda}}{\cos x + 2})$ in
`C(ℝ, ℝ) × C(ℝ, ℝ)`. -/
def chaplyginParticularConfig (lam : ℝ) : C(ℝ, ℝ) × C(ℝ, ℝ) :=
  (particularMomentumC, chaplyginParticularRhoC lam)

/-- Definitional unfolding of `chaplyginParticularConfig`. -/
theorem chaplyginParticularConfig_def (lam : ℝ) :
    chaplyginParticularConfig lam = (particularMomentumC, chaplyginParticularRhoC lam) := rfl

/-- Evaluation of `chaplyginParticularConfig`. -/
@[simp, grind =]
theorem chaplyginParticularConfig_apply (lam : ℝ) :
    chaplyginParticularConfig lam = (particularMomentumC, chaplyginParticularRhoC lam) := rfl

/-- Invariant-leaf relation $p(x)\,\rho(x) = \sqrt{2\lambda}$ for the particular Chaplygin gas
solution (`main.tex` line 623). -/
theorem particularMomentum_mul_chaplyginParticularRho (lam x : ℝ) :
    particularMomentum x * chaplyginParticularRho lam x = Real.sqrt (2 * lam) := by
  rw [particularMomentum_apply, chaplyginParticularRho_apply]
  exact mul_div_cancel₀ _ (particularMomentum_ne_zero x)

/-- Strict positivity of $\rho(x) = \frac{\sqrt{2\lambda}}{\cos x + 2}$ for $\lambda > 0$. -/
theorem chaplyginParticularRho_pos {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    0 < chaplyginParticularRho lam x := by
  rw [chaplyginParticularRho_apply]
  exact div_pos (Real.sqrt_pos.mpr (by positivity)) (particularMomentum_pos x)

/-- Global density bounds $\frac{\sqrt{2\lambda}}{3} \le \rho(x) \le \sqrt{2\lambda}$ for all
$x \in \mathbb{R}$ when $\lambda \ge 0$ (`main.tex` line 623). -/
theorem chaplyginParticularRho_bounds {lam : ℝ} (_hlam : 0 ≤ lam) (x : ℝ) :
    Real.sqrt (2 * lam) / 3 ≤ chaplyginParticularRho lam x ∧
      chaplyginParticularRho lam x ≤ Real.sqrt (2 * lam) := by
  have hsqrt_nonneg : 0 ≤ Real.sqrt (2 * lam) := Real.sqrt_nonneg _
  have hp_ge : 1 ≤ Real.cos x + 2 := one_le_particularMomentum x
  have hp_le : Real.cos x + 2 ≤ 3 := particularMomentum_le_three x
  have hp_pos : 0 < Real.cos x + 2 := particularMomentum_pos x
  rw [chaplyginParticularRho_apply]
  exact ⟨div_le_div_of_nonneg_left hsqrt_nonneg hp_pos hp_le,
    div_le_self hsqrt_nonneg hp_ge⟩

/-- Attainment of the lower density bound $\rho(0) = \frac{\sqrt{2\lambda}}{3}$ at $x = 0$. -/
theorem chaplyginParticularRho_at_zero (lam : ℝ) :
    chaplyginParticularRho lam 0 = Real.sqrt (2 * lam) / 3 := by
  rw [chaplyginParticularRho_apply, Real.cos_zero]
  norm_num

/-- Attainment of the upper density bound $\rho(\pi) = \sqrt{2\lambda}$ at $x = \pi$. -/
theorem chaplyginParticularRho_at_pi (lam : ℝ) :
    chaplyginParticularRho lam Real.pi = Real.sqrt (2 * lam) := by
  rw [chaplyginParticularRho_apply, Real.cos_pi]
  norm_num

/-- The particular solution $\theta(x, t) = \sin x + 2x - t$, $p = \partial_x\theta = \cos x + 2$,
$\rho(x, t) = \frac{\sqrt{2\lambda}}{\cos x + 2}$ satisfies the $(1+1)$-dimensional Chaplygin
gas Hamiltonian system `\eqref{Eq::ChaplyginHamEqs}` and is an equilibrium of the Hamiltonian
vector field `chaplyginHamVecField lam` (`main.tex` lines 611–622). -/
theorem chaplygin_particular_ham_eqs {lam : ℝ} (hlam : 0 < lam) (x t : ℝ) :
    let theta : ℝ → ℝ → ℝ := fun y s ↦ particularTheta s y
    let p : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ theta z s) y
    let rho : ℝ → ℝ → ℝ := fun y _ ↦ chaplyginParticularRho lam y
    p x t = particularMomentum x ∧
      deriv (rho x) t = -deriv (fun y ↦ p y t * rho y t) x ∧
      deriv (p x) t = -deriv (fun y ↦ p y t ^ 2 / 2 - lam / rho y t ^ 2) x ∧
      chaplyginHamVecField lam (fun y ↦ p y t) (fun y ↦ rho y t) = (0, 0) := by
  dsimp only
  have hp_eq : ∀ y s, deriv (fun z ↦ particularTheta s z) y = particularMomentum y :=
    fun y s ↦ deriv_particularTheta_x s y
  have hprod : (fun y ↦ deriv (fun z ↦ particularTheta t z) y * chaplyginParticularRho lam y) =
      fun _ ↦ Real.sqrt (2 * lam) := by
    ext y
    rw [hp_eq, particularMomentum_mul_chaplyginParticularRho]
  have hpot : (fun y ↦ deriv (fun z ↦ particularTheta t z) y ^ 2 / 2 -
      lam / chaplyginParticularRho lam y ^ 2) = fun _ ↦ 0 := by
    ext y
    rw [hp_eq, particularMomentum_apply, chaplyginParticularRho_apply]
    have hp_ne : Real.cos y + 2 ≠ 0 := particularMomentum_ne_zero y
    have hsq : Real.sqrt (2 * lam) ^ 2 = 2 * lam := Real.sq_sqrt (by positivity)
    field_simp [hp_ne, hlam.ne']
    rw [hsq]
    ring
  refine ⟨hp_eq x t, ?_, ?_, ?_⟩
  · rw [deriv_const, hprod, deriv_const, neg_zero]
  · rw [hpot]
    simp only [hp_eq, deriv_const, neg_zero]
  · rw [chaplyginHamVecField_apply, hpot, hprod]
    ext y <;> simp

/-- With the time-independent Bernoulli gauge $\theta_0(x, t) = \sin x + 2x$ (sharing the same
momentum $p = \partial_x\theta_0 = \cos x + 2$), $(\theta_0, \rho)$ solves the full Chaplygin
Euler-Lagrange system `IsChaplyginEulerLagrangeSol lam` and hence the eliminated Chaplygin
equation `chaplygin_eliminated_eq`. -/
theorem chaplygin_particular_zero_gauge_eulerLagrange {lam : ℝ} (hlam : 0 < lam) :
    IsChaplyginEulerLagrangeSol lam
      (fun x _ ↦ Real.sin x + 2 * x)
      (fun x _ ↦ chaplyginParticularRho lam x) := by
  have hp_eq : ∀ x t : ℝ, deriv (fun y : ℝ ↦ Real.sin y + 2 * y) x = particularMomentum x := by
    intro x _
    have hd : HasDerivAt (fun y : ℝ ↦ Real.sin y + 2 * y) (Real.cos x + 2) x := by
      convert (Real.hasDerivAt_sin x).add ((hasDerivAt_id x).const_mul (2 : ℝ)) using 1
      · ext y; simp
      · ring
    simpa [particularMomentum_apply] using hd.deriv
  rw [isChaplyginEulerLagrangeSol_iff]
  dsimp only
  refine ⟨fun x _ ↦ chaplyginParticularRho_pos hlam x, fun x t ↦ ?_, fun x t ↦ ?_, fun x t ↦ ?_⟩
  · have hprod : (fun y ↦ deriv (fun z ↦ Real.sin z + 2 * z) y * chaplyginParticularRho lam y) =
        fun _ ↦ Real.sqrt (2 * lam) := by
      ext y
      rw [hp_eq y t, particularMomentum_mul_chaplyginParticularRho]
    rw [deriv_const, hprod, deriv_const, neg_zero]
  · have hpot : (fun y ↦ deriv (fun z ↦ Real.sin z + 2 * z) y ^ 2 / 2 -
        lam / chaplyginParticularRho lam y ^ 2) = fun _ ↦ 0 := by
      ext y
      rw [hp_eq y t, particularMomentum_apply, chaplyginParticularRho_apply]
      have hp_ne : Real.cos y + 2 ≠ 0 := particularMomentum_ne_zero y
      have hsq : Real.sqrt (2 * lam) ^ 2 = 2 * lam := Real.sq_sqrt (by positivity)
      field_simp [hp_ne, hlam.ne']
      rw [hsq]
      ring
    rw [hp_eq x t, deriv_const, hpot, deriv_const, neg_zero]
  · rw [deriv_const, zero_add, hp_eq x t, particularMomentum_apply, chaplyginParticularRho_apply]
    have hp_ne : Real.cos x + 2 ≠ 0 := particularMomentum_ne_zero x
    field_simp [hp_ne, hlam.ne']
    exact Real.sq_sqrt (by positivity)

/-- The particular Chaplygin gas configuration `chaplyginParticularConfig lam` belongs to the
invariant leaf `chaplyginLeafSet a b lam (Real.sqrt (2 * lam) / 3) (Real.sqrt (2 * lam))` on
every spatial interval `[a, b]` (`main.tex` line 623). -/
theorem chaplygin_particular_mem_leaf (a b : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    chaplyginParticularConfig lam ∈
      chaplyginLeafSet a b lam (Real.sqrt (2 * lam) / 3) (Real.sqrt (2 * lam)) := by
  rw [mem_chaplyginLeafSet_iff]
  intro x _
  simp only [chaplyginParticularConfig_apply, particularMomentumC_apply,
    chaplyginParticularRhoC_apply]
  refine ⟨?_, chaplyginParticularRho_bounds hlam x⟩
  simpa [particularMomentum_apply, chaplyginParticularRho_apply] using
    particularMomentum_mul_chaplyginParticularRho lam x

/-- Since $1 < 2^{1/3} < 3$, the Chaplygin equilibrium `chaplyginEqConfig lam` lies in the
exact invariant leaf `chaplyginLeafSet a b lam (Real.sqrt (2 * lam) / 3) (Real.sqrt (2 * lam))`
determined by the particular solution (`main.tex` line 623). -/
theorem chaplyginEqConfig_mem_particular_leaf (a b : ℝ) {lam : ℝ} (_hlam : 0 ≤ lam) :
    chaplyginEqConfig lam ∈
      chaplyginLeafSet a b lam (Real.sqrt (2 * lam) / 3) (Real.sqrt (2 * lam)) := by
  have hpe_pos : 0 < chaplyginEqP := chaplyginEqP_pos
  have hpe_gt_one : 1 < chaplyginEqP := by
    have h1 : (1 : ℝ) ^ 3 < chaplyginEqP ^ 3 := by
      rw [chaplyginEqP_pow_three]
      norm_num
    nlinarith [sq_nonneg chaplyginEqP]
  have hpe_lt_three : chaplyginEqP < 3 := by
    have h27 : chaplyginEqP ^ 3 < (3 : ℝ) ^ 3 := by
      rw [chaplyginEqP_pow_three]
      norm_num
    nlinarith [sq_nonneg chaplyginEqP]
  have hsqrt_nonneg : 0 ≤ Real.sqrt (2 * lam) := Real.sqrt_nonneg _
  refine chaplyginEqConfig_mem_chaplyginLeafSet ?_ ?_
  · rw [chaplyginEqRho_def]
    exact div_le_div_of_nonneg_left hsqrt_nonneg hpe_pos hpe_lt_three.le
  · rw [chaplyginEqRho_def]
    exact div_le_self hsqrt_nonneg hpe_gt_one.le

/-- Nonlinear Lyapunov stability of `(2^{1/3}, \sqrt{2\lambda}/2^{1/3})` on the invariant leaf
$p\rho = \sqrt{2\lambda}$, $\frac{\sqrt{2\lambda}}{3} \le \rho \le \sqrt{2\lambda}$ determined
by the particular trigonometric Chaplygin gas solution (`main.tex` line 623). -/
theorem chaplygin_particular_lyapunov_stability {a b lam : ℝ} (hab : a < b) (hlam : 0 < lam)
    (W : Submodule ℝ (C(ℝ, ℝ) × C(ℝ, ℝ)))
    (hu_e : chaplyginEqConfig lam ∈ W)
    (hW : ∀ v ∈ W, (∀ x ∈ Set.Icc a b, v.2 x = 0) → v = 0)
    (IsSol : ℝ → (ℝ → W) → Prop)
    (hcons : ∀ t₀ : ℝ, ∀ u : ℝ → W, IsSol t₀ u →
      (u t₀ : C(ℝ, ℝ) × C(ℝ, ℝ)) ∈
        chaplyginLeafSet a b lam (Real.sqrt (2 * lam) / 3) (Real.sqrt (2 * lam)) →
      (∀ t ≥ t₀, (u t : C(ℝ, ℝ) × C(ℝ, ℝ)) ∈
        chaplyginLeafSet a b lam (Real.sqrt (2 * lam) / 3) (Real.sqrt (2 * lam))) →
      ∀ t ≥ t₀, chaplyginHamiltonian a b lam (u t) = chaplyginHamiltonian a b lam (u t₀) ∧
        chaplyginCasimir a b (u t) = chaplyginCasimir a b (u t₀)) :
    let α : ℝ := Real.sqrt (2 * lam) / 3
    let β : ℝ := Real.sqrt (2 * lam)
    let Q₂W : QuadraticForm ℝ W := (chaplyginQ2 a b lam β).comp W.subtype
    have hposW : ∀ w : W, w ≠ 0 → 0 < (0 : QuadraticForm ℝ W) w + Q₂W w := by
      intro w hw
      have hβ : 0 < β := Real.sqrt_pos.mpr (by positivity)
      rw [zero_apply, zero_add]
      refine lt_of_le_of_ne (chaplyginQ2_nonneg hab.le hlam hβ w) fun hzero ↦ ?_
      have hρ0 := (chaplyginQ2_eq_zero_iff hab hlam hβ w).mp hzero.symm
      exact hw (Subtype.ext (hW w w.2 hρ0))
    IsNormLyapunovStableOn (V := WithQuadraticNorm (0 : QuadraticForm ℝ W) Q₂W hposW)
      (fun t₀ w ↦ IsSol t₀ (fun t ↦ ofQuadraticNorm (w t)))
      (ofQuadraticNorm ⁻¹' (W.subtype ⁻¹' chaplyginLeafSet a b lam α β))
      (toQuadraticNorm (0 : QuadraticForm ℝ W) Q₂W hposW ⟨chaplyginEqConfig lam, hu_e⟩) := by
  have hsqrt_pos : 0 < Real.sqrt (2 * lam) := Real.sqrt_pos.mpr (by positivity)
  have hα : 0 < Real.sqrt (2 * lam) / 3 := by positivity
  have hαβ : Real.sqrt (2 * lam) / 3 ≤ Real.sqrt (2 * lam) := by linarith
  exact chaplygin_lyapunov_stability hab hlam hα hαβ W hu_e hW IsSol hcons

end ChaplyginParticular

/-! ### 6.2 Particular Solution of the $(1+1)$-Dimensional Born-Infeld Model -/

section BornInfeldParticular

/-- Spatial density profile $\rho(x) = \frac{1}{\cos x + 2}$ of the particular Born-Infeld
solution (`main.tex` line 631). -/
def bornInfeldParticularRho (x : ℝ) : ℝ :=
  1 / (Real.cos x + 2)

/-- Definitional unfolding of `bornInfeldParticularRho`. -/
theorem bornInfeldParticularRho_def (x : ℝ) :
    bornInfeldParticularRho x = 1 / (Real.cos x + 2) := rfl

/-- Evaluation of `bornInfeldParticularRho`. -/
@[simp, grind =]
theorem bornInfeldParticularRho_apply (x : ℝ) :
    bornInfeldParticularRho x = 1 / (Real.cos x + 2) := rfl

/-- Continuous-map wrapper for $\rho(x) = \frac{1}{\cos x + 2}$. -/
def bornInfeldParticularRhoC : C(ℝ, ℝ) where
  toFun := bornInfeldParticularRho
  continuous_toFun :=
    continuous_const.div (Real.continuous_cos.add continuous_const) fun x ↦
      particularMomentum_ne_zero x

/-- Evaluation of `bornInfeldParticularRhoC`. -/
@[simp, grind =]
theorem bornInfeldParticularRhoC_apply (x : ℝ) :
    bornInfeldParticularRhoC x = 1 / (Real.cos x + 2) := rfl

/-- Spatial field pair $(p, \rho) = (\cos x + 2, \frac{1}{\cos x + 2})$ in
`C(ℝ, ℝ) × C(ℝ, ℝ)`. -/
def bornInfeldParticularConfig : C(ℝ, ℝ) × C(ℝ, ℝ) :=
  (particularMomentumC, bornInfeldParticularRhoC)

/-- Definitional unfolding of `bornInfeldParticularConfig`. -/
theorem bornInfeldParticularConfig_def :
    bornInfeldParticularConfig = (particularMomentumC, bornInfeldParticularRhoC) := rfl

/-- Evaluation of `bornInfeldParticularConfig`. -/
@[simp, grind =]
theorem bornInfeldParticularConfig_apply :
    bornInfeldParticularConfig = (particularMomentumC, bornInfeldParticularRhoC) := rfl

/-- Invariant-manifold constraint $p(x)\,\rho(x) = 1$ for the particular Born-Infeld solution
(`main.tex` line 639). -/
theorem particularMomentum_mul_bornInfeldParticularRho (x : ℝ) :
    particularMomentum x * bornInfeldParticularRho x = 1 := by
  rw [particularMomentum_apply, bornInfeldParticularRho_apply]
  exact mul_one_div_cancel (particularMomentum_ne_zero x)

/-- Strict positivity of $\rho(x) = \frac{1}{\cos x + 2}$. -/
theorem bornInfeldParticularRho_pos (x : ℝ) : 0 < bornInfeldParticularRho x := by
  rw [bornInfeldParticularRho_apply]
  exact one_div_pos.mpr (particularMomentum_pos x)

/-- Global density bounds $\frac{1}{3} \le \rho(x) \le 1$ for all $x \in \mathbb{R}$
(`main.tex` line 639). -/
theorem bornInfeldParticularRho_bounds (x : ℝ) :
    1 / 3 ≤ bornInfeldParticularRho x ∧ bornInfeldParticularRho x ≤ 1 := by
  have hp_ge : 1 ≤ Real.cos x + 2 := one_le_particularMomentum x
  have hp_le : Real.cos x + 2 ≤ 3 := particularMomentum_le_three x
  have hp_pos : 0 < Real.cos x + 2 := particularMomentum_pos x
  rw [bornInfeldParticularRho_apply]
  exact ⟨one_div_le_one_div_of_le hp_pos hp_le, div_le_self zero_le_one hp_ge⟩

/-- Attainment of the lower density bound $\rho(0) = \frac{1}{3}$ at $x = 0$. -/
theorem bornInfeldParticularRho_at_zero : bornInfeldParticularRho 0 = 1 / 3 := by
  rw [bornInfeldParticularRho_apply, Real.cos_zero]
  norm_num

/-- Attainment of the upper density bound $\rho(\pi) = 1$ at $x = \pi$. -/
theorem bornInfeldParticularRho_at_pi : bornInfeldParticularRho Real.pi = 1 := by
  rw [bornInfeldParticularRho_apply, Real.cos_pi]
  norm_num

/-- The particular trigonometric fields $\theta(t, x) = \sin x + 2x - t$ and
$\rho(t, x) = \frac{1}{\cos x + 2}$ solve the full $(1+1)$-dimensional Born-Infeld
Euler-Lagrange system `IsBornInfeldEulerLagrangeSol 1 1` (`main.tex` lines 628–634). -/
theorem bornInfeld_particular_isEulerLagrangeSol :
    IsBornInfeldEulerLagrangeSol 1 1
      (fun t x ↦ particularTheta t x)
      (fun _ x ↦ bornInfeldParticularRho x) := by
  rw [isBornInfeldEulerLagrangeSol_iff]
  refine ⟨fun _ x ↦ bornInfeldParticularRho_pos x, fun t x ↦ ?_, fun t x ↦ ?_⟩
  · have hflux : (fun y ↦ deriv (particularTheta t) y *
        Real.sqrt ((bornInfeldParticularRho y ^ 2 * 1 ^ 2 + 1 ^ 2) /
          (1 ^ 2 + deriv (particularTheta t) y ^ 2))) = fun _ ↦ 1 := by
      ext y
      rw [deriv_particularTheta_x]
      have hρ_pos : 0 < bornInfeldParticularRho y := bornInfeldParticularRho_pos y
      have hp_eq : particularMomentum y = 1 / bornInfeldParticularRho y :=
        eq_one_div_of_mul_eq_one_left (particularMomentum_mul_bornInfeldParticularRho y)
      have hratio : (bornInfeldParticularRho y ^ 2 * 1 ^ 2 + 1 ^ 2) /
          (1 ^ 2 + particularMomentum y ^ 2) = bornInfeldParticularRho y ^ 2 := by
        rw [hp_eq]
        field_simp [hρ_pos.ne']
      rw [hratio, Real.sqrt_sq hρ_pos.le, particularMomentum_mul_bornInfeldParticularRho]
    rw [deriv_const, hflux, deriv_const, add_zero]
  · rw [deriv_particularTheta_t, deriv_particularTheta_x]
    have hρ_pos : 0 < bornInfeldParticularRho x := bornInfeldParticularRho_pos x
    have hp_eq : particularMomentum x = 1 / bornInfeldParticularRho x :=
      eq_one_div_of_mul_eq_one_left (particularMomentum_mul_bornInfeldParticularRho x)
    have hratio : (1 ^ 2 + particularMomentum x ^ 2) /
        (bornInfeldParticularRho x ^ 2 * 1 ^ 2 + 1 ^ 2) =
        (1 / bornInfeldParticularRho x) ^ 2 := by
      rw [hp_eq]
      field_simp [hρ_pos.ne']
    rw [hratio, Real.sqrt_sq (by positivity), one_pow, mul_one,
      mul_one_div_cancel hρ_pos.ne', neg_add_cancel]

/-- The particular momentum and density $(p(t, x), \rho(t, x)) =
(\cos x + 2, \frac{1}{\cos x + 2})$ solve the $(1+1)$-dimensional Born-Infeld Hamiltonian
system `IsBornInfeldHamiltonianSol 1 1` and form an equilibrium of `bornInfeldHamVecField 1 1`. -/
theorem bornInfeld_particular_isHamiltonianSol :
    IsBornInfeldHamiltonianSol 1 1
      (fun _ x ↦ particularMomentum x)
      (fun _ x ↦ bornInfeldParticularRho x) := by
  rw [isBornInfeldHamiltonianSol_iff]
  intro t x
  rw [bornInfeldHamVecField_unit_eq_zero
    (fun y ↦ ⟨particularMomentum_mul_bornInfeldParticularRho y, bornInfeldParticularRho_pos y⟩)]
  simp

/-- On every spatial interval `[a_int, b_int]`, the particular Born-Infeld configuration
`bornInfeldParticularConfig` lies in the invariant manifold
$S = \{(p, \rho) \mid \forall x \in [a_{\mathrm{int}}, b_{\mathrm{int}}],\;
p(x)\rho(x) = 1 \wedge \frac{1}{3} \le \rho(x) \le 1\}$ (`main.tex` line 639). -/
theorem bornInfeld_particular_mem_manifold (a_int b_int : ℝ) :
    ∀ x ∈ [[a_int, b_int]],
      bornInfeldParticularConfig.1 x * bornInfeldParticularConfig.2 x = 1 ∧
        (1 / 3 : ℝ) ≤ bornInfeldParticularConfig.2 x ∧
        bornInfeldParticularConfig.2 x ≤ 1 := by
  intro x _
  simp only [bornInfeldParticularConfig_apply, particularMomentumC_apply,
    bornInfeldParticularRhoC_apply]
  refine ⟨?_, bornInfeldParticularRho_bounds x⟩
  simpa [particularMomentum_apply, bornInfeldParticularRho_apply] using
    particularMomentum_mul_bornInfeldParticularRho x

/-- Nonlinear Lyapunov stability of `(1, 1)` on the invariant manifold
$p\rho = 1$, $\frac{1}{3} \le \rho \le 1$ determined by the particular trigonometric Born-Infeld
solution (`main.tex` line 639). -/
theorem bornInfeld_particular_lyapunov_stability {a_int b_int : ℝ} (hab : a_int < b_int)
    (IsSol : ℝ → (ℝ → C(ℝ, ℝ) × C(ℝ, ℝ)) → Prop)
    (hcons : ∀ t₀ : ℝ, ∀ u : ℝ → C(ℝ, ℝ) × C(ℝ, ℝ), IsSol t₀ u →
      (∀ x ∈ [[a_int, b_int]], (u t₀).1 x * (u t₀).2 x = 1 ∧
        (1 / 3 : ℝ) ≤ (u t₀).2 x ∧ (u t₀).2 x ≤ 1) →
      (∀ t ≥ t₀, ∀ x ∈ [[a_int, b_int]], (u t).1 x * (u t).2 x = 1 ∧
        (1 / 3 : ℝ) ≤ (u t).2 x ∧ (u t).2 x ≤ 1) →
      ∀ t ≥ t₀,
        bornInfeldHamiltonian a_int b_int 1 1 (u t) =
          bornInfeldHamiltonian a_int b_int 1 1 (u t₀) ∧
        bornInfeldCasimir a_int b_int (u t) = bornInfeldCasimir a_int b_int (u t₀)) :
    let S : Set (C(ℝ, ℝ) × C(ℝ, ℝ)) := {u | ∀ x ∈ [[a_int, b_int]],
      u.1 x * u.2 x = 1 ∧ (1 / 3 : ℝ) ≤ u.2 x ∧ u.2 x ≤ 1}
    let u_e : C(ℝ, ℝ) × C(ℝ, ℝ) := (ContinuousMap.const ℝ 1, ContinuousMap.const ℝ 1)
    ∀ ε > (0 : ℝ), ∃ σ > (0 : ℝ), ∀ t₀ : ℝ, ∀ u : ℝ → C(ℝ, ℝ) × C(ℝ, ℝ),
      IsSol t₀ u → u t₀ ∈ S → (∀ t ≥ t₀, u t ∈ S) →
      bornInfeldQ1 a_int b_int 1 (u t₀ - u_e) < σ ^ 2 →
      ∀ t ≥ t₀,
        bornInfeldQ1 a_int b_int 1 (u t - u_e) < ε ^ 2 ∧
        ∫ x in a_int..b_int, ((u t).2 x - 1) ^ 2 < 2 * ε ^ 2 ∧
        ∫ x in a_int..b_int, ((u t).1 x - 1) ^ 2 < 18 * ε ^ 2 := by
  have hγ : (0 : ℝ) < 1 / 3 := by norm_num
  have hβ : (1 / 3 : ℝ) ≤ 1 := by norm_num
  have hstab := bornInfeld_unit_lyapunov_stable_on_manifold hab hγ hβ IsSol hcons
  simpa only [mul_one, show (2 : ℝ) / ((1 / 3 : ℝ) ^ 2) = 18 by norm_num] using hstab

end BornInfeldParticular

end Papers.arxiv_2503_19842
