module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel R. de Andrade Silva, "From
   Controllability to Information: A Unified Analysis via Gramian, Minimum Energy, Fisher
   Information Matrix and Entropy", arXiv:2507.08847, https://arxiv.org/abs/2507.08847. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mathematical Modeling and State-Space Representation of the Damped Harmonic Oscillator

This module formalizes Section 2 (and the Hurwitz stability criterion of Section 3.2) of
Gabriel R. de Andrade Silva, *From Controllability to Information: A Unified Analysis via
Gramian, Minimum Energy, Fisher Information Matrix and Entropy* (`arXiv:2507.08847`).

## Main declarations

- `Papers.arxiv_2507_08847.naturalFrequency`, `Papers.arxiv_2507_08847.dampingFactor`,
  `Papers.arxiv_2507_08847.dampedFrequency`: physical parameters $\omega_n = \sqrt{k/m}$,
  $\zeta = c / (2\sqrt{mk})$, and $\omega_d = \omega_n \sqrt{1 - \zeta^2}$.
- `Papers.arxiv_2507_08847.DampingRegime`, `Papers.arxiv_2507_08847.classifyDamping`:
  classification of $\zeta \ge 0$ into undamped, underdamped, critically damped, and overdamped
  regimes.
- `Papers.arxiv_2507_08847.oscillatorA`, `Papers.arxiv_2507_08847.oscillatorB`,
  `Papers.arxiv_2507_08847.stateVec`, `Papers.arxiv_2507_08847.inputVec`: canonical
  state-space matrices $(A, B)$ on $\mathbb{R}^2$ and state/input vectors.
- `Papers.arxiv_2507_08847.secondOrderODE_iff_normalized`,
  `Papers.arxiv_2507_08847.hasDerivAt_stateVec_iff_secondOrderODE`: equivalence between the
  second-order harmonic oscillator ODE and the first-order state-space ODE.
- `Papers.arxiv_2507_08847.isControllable_oscillator`: Kalman controllability of
  `(oscillatorA ω_n ζ, oscillatorB)` for all parameters.
- `Papers.arxiv_2507_08847.isHurwitzStable_oscillatorA_iff`,
  `Papers.arxiv_2507_08847.isHurwitzStable_oscillatorA_iff_of_pos`: Routh–Hurwitz
  characterization of `Matrix.IsHurwitzStable (oscillatorA ω_n ζ)`.

## Source correspondence

- Section 2, Equations (1)–(3): `naturalFrequency`, `dampingFactor`, `dampedFrequency`,
  `secondOrderODE_iff_normalized`, and `DampingRegime`.
- Section 2.1, Equations (4)–(6): `oscillatorA`, `oscillatorB`, `stateVec`, `inputVec`, and
  `hasDerivAt_stateVec_iff_secondOrderODE`.
- Section 3 & Section 3.2: `isControllable_oscillator` and `isHurwitzStable_oscillatorA_iff`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2507_08847

open scoped Matrix

public section

/-- Undamped natural frequency $\omega_n = \sqrt{k / m}$ of a harmonic oscillator with mass $m$
and spring constant $k$. -/
noncomputable def naturalFrequency (m k : ℝ) : ℝ :=
  Real.sqrt (k / m)

/-- Unfolding lemma for `naturalFrequency`. -/
theorem naturalFrequency_def (m k : ℝ) : naturalFrequency m k = Real.sqrt (k / m) := by
  unfold naturalFrequency
  rfl

/-- Viscous damping factor $\zeta = \frac{c}{2 \sqrt{m k}}$ of a damped harmonic oscillator with
mass $m$, viscous damping coefficient $c$, and spring constant $k$. -/
noncomputable def dampingFactor (m c k : ℝ) : ℝ :=
  c / (2 * Real.sqrt (m * k))

/-- Unfolding lemma for `dampingFactor`. -/
theorem dampingFactor_def (m c k : ℝ) : dampingFactor m c k = c / (2 * Real.sqrt (m * k)) := by
  unfold dampingFactor
  rfl

/-- Damped natural frequency $\omega_d = \omega_n \sqrt{1 - \zeta^2}$ in the underdamped
regime. -/
noncomputable def dampedFrequency (ω_n ζ : ℝ) : ℝ :=
  ω_n * Real.sqrt (1 - ζ ^ 2)

/-- Unfolding lemma for `dampedFrequency`. -/
theorem dampedFrequency_def (ω_n ζ : ℝ) : dampedFrequency ω_n ζ = ω_n * Real.sqrt (1 - ζ ^ 2) := by
  unfold dampedFrequency
  rfl

/-- The four damping regimes of the harmonic oscillator for $\zeta \ge 0$:
undamped ($\zeta = 0$), underdamped ($0 < \zeta < 1$), critically damped ($\zeta = 1$),
and overdamped ($1 < \zeta$). -/
inductive DampingRegime : Type
  | undamped
  | underdamped
  | criticallyDamped
  | overdamped
  deriving DecidableEq, Repr

/-- Classification of a non-negative damping factor $\zeta \ge 0$ into its physical damping
regime. -/
noncomputable def classifyDamping (ζ : ℝ) : DampingRegime :=
  if ζ = 0 then .undamped
  else if ζ < 1 then .underdamped
  else if ζ = 1 then .criticallyDamped
  else .overdamped

@[simp]
lemma classifyDamping_zero : classifyDamping 0 = .undamped := by
  unfold classifyDamping
  simp

@[simp]
lemma classifyDamping_one : classifyDamping 1 = .criticallyDamped := by
  unfold classifyDamping
  norm_num

theorem classifyDamping_eq_undamped_iff (ζ : ℝ) :
    classifyDamping ζ = .undamped ↔ ζ = 0 := by
  unfold classifyDamping
  split_ifs with h0 h1 heq <;> simp_all

theorem classifyDamping_eq_underdamped_iff {ζ : ℝ} (hζ : 0 ≤ ζ) :
    classifyDamping ζ = .underdamped ↔ 0 < ζ ∧ ζ < 1 := by
  unfold classifyDamping
  split_ifs with h0 h1 heq
  · simp [h0]
  · exact ⟨fun _ ↦ ⟨lt_of_le_of_ne hζ (Ne.symm h0), h1⟩, fun _ ↦ rfl⟩
  · simp [heq]
  · simp only [false_iff, not_and]
    intro _
    exact h1

theorem classifyDamping_eq_criticallyDamped_iff (ζ : ℝ) :
    classifyDamping ζ = .criticallyDamped ↔ ζ = 1 := by
  unfold classifyDamping
  split_ifs with h0 h1 heq
  · simp [h0]
  · simp only [false_iff]
    linarith
  · exact ⟨fun _ ↦ heq, fun _ ↦ rfl⟩
  · simp [heq]

theorem classifyDamping_eq_overdamped_iff (ζ : ℝ) :
    classifyDamping ζ = .overdamped ↔ 1 < ζ := by
  unfold classifyDamping
  split_ifs with h0 h1 heq
  · simp only [false_iff]
    linarith
  · simp only [false_iff]
    linarith
  · simp only [false_iff]
    linarith
  · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    push Not at h1
    exact lt_of_le_of_ne h1 (Ne.symm heq)

/-- Positivity of $\omega_n = \sqrt{k / m}$ for $m > 0$ and $k > 0$. -/
theorem naturalFrequency_pos {m k : ℝ} (hm : 0 < m) (hk : 0 < k) :
    0 < naturalFrequency m k := by
  rw [naturalFrequency_def]
  exact Real.sqrt_pos.mpr (div_pos hk hm)

/-- Square identity $\omega_n^2 = k / m$ for $m > 0$ and $k \ge 0$. -/
theorem naturalFrequency_sq {m k : ℝ} (hm : 0 < m) (hk : 0 ≤ k) :
    (naturalFrequency m k) ^ 2 = k / m := by
  rw [naturalFrequency_def]
  exact Real.sq_sqrt (div_nonneg hk hm.le)

/-- Alternative form $\zeta = \frac{c}{2 m \omega_n}$ for $m > 0$ and $k > 0$. -/
theorem dampingFactor_eq_div_two_mul_naturalFrequency {m c k : ℝ} (hm : 0 < m) (hk : 0 < k) :
    dampingFactor m c k = c / (2 * m * naturalFrequency m k) := by
  rw [dampingFactor_def, naturalFrequency_def]
  congr 1
  have hsq : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm.le
  rw [Real.sqrt_mul hm.le, Real.sqrt_div hk.le]
  calc
    2 * (Real.sqrt m * Real.sqrt k)
        = 2 * (Real.sqrt m * Real.sqrt m) * (Real.sqrt k / Real.sqrt m) := by
            field_simp [Real.sqrt_ne_zero'.mpr hm]
    _ = 2 * m * (Real.sqrt k / Real.sqrt m) := by rw [hsq]

/-- Identity $2 \zeta \omega_n = c / m$ for $m > 0$ and $k > 0$. -/
theorem two_mul_dampingFactor_mul_naturalFrequency {m c k : ℝ} (hm : 0 < m) (hk : 0 < k) :
    2 * dampingFactor m c k * naturalFrequency m k = c / m := by
  rw [dampingFactor_eq_div_two_mul_naturalFrequency hm hk]
  have hω : naturalFrequency m k ≠ 0 := (naturalFrequency_pos hm hk).ne'
  field_simp [hm.ne', hω]

/-- Pythagorean identity $\omega_d^2 + (\zeta \omega_n)^2 = \omega_n^2$ for $|\zeta| \le 1$. -/
theorem dampedFrequency_sq_add {ω_n ζ : ℝ} (hζ : ζ ^ 2 ≤ 1) :
    (dampedFrequency ω_n ζ) ^ 2 + (ζ * ω_n) ^ 2 = ω_n ^ 2 := by
  rw [dampedFrequency_def, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hζ)]
  ring

/-- Equivalence between the unnormalized second-order oscillator equation
$m a + c v + k x = F$ and the normalized form
$a + 2 \zeta \omega_n v + \omega_n^2 x = F / m$ for $m > 0$ and $k > 0$. -/
theorem secondOrderODE_iff_normalized {m c k x v a F : ℝ} (hm : 0 < m) (hk : 0 < k) :
    m * a + c * v + k * x = F ↔
      a + 2 * dampingFactor m c k * naturalFrequency m k * v +
        (naturalFrequency m k) ^ 2 * x = F / m := by
  rw [two_mul_dampingFactor_mul_naturalFrequency hm hk, naturalFrequency_sq hm hk.le]
  constructor
  · intro h
    calc
      a + c / m * v + k / m * x = (m * a + c * v + k * x) / m := by field_simp [hm.ne']
      _ = F / m := by rw [h]
  · intro h
    have hmul := congrArg (fun z ↦ z * m) h
    change (a + c / m * v + k / m * x) * m = F / m * m at hmul
    calc
      m * a + c * v + k * x = (a + c / m * v + k / m * x) * m := by field_simp [hm.ne']
      _ = F / m * m := hmul
      _ = F := div_mul_cancel₀ F hm.ne'

/-- State-space dynamics matrix
$A(\omega_n, \zeta) = \begin{bmatrix} 0 & 1 \\ -\omega_n^2 & -2\zeta\omega_n \end{bmatrix}$
of the damped harmonic oscillator. -/
def oscillatorA (ω_n ζ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else 1)
    else (if j = 0 then -ω_n ^ 2 else -2 * ζ * ω_n)

@[simp]
lemma oscillatorA_zero_zero (ω_n ζ : ℝ) : oscillatorA ω_n ζ 0 0 = 0 := by
  unfold oscillatorA
  rfl

@[simp]
lemma oscillatorA_zero_one (ω_n ζ : ℝ) : oscillatorA ω_n ζ 0 1 = 1 := by
  unfold oscillatorA
  rfl

@[simp]
lemma oscillatorA_one_zero (ω_n ζ : ℝ) : oscillatorA ω_n ζ 1 0 = -ω_n ^ 2 := by
  unfold oscillatorA
  rfl

@[simp]
lemma oscillatorA_one_one (ω_n ζ : ℝ) : oscillatorA ω_n ζ 1 1 = -2 * ζ * ω_n := by
  unfold oscillatorA
  rfl

/-- Input matrix $B = \begin{bmatrix} 0 \\ 1 \end{bmatrix}$ of the forced harmonic oscillator. -/
def oscillatorB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 0 else 1

@[simp]
lemma oscillatorB_zero_zero : oscillatorB 0 0 = 0 := by
  unfold oscillatorB
  rfl

@[simp]
lemma oscillatorB_one_zero : oscillatorB 1 0 = 1 := by
  unfold oscillatorB
  rfl

/-- State vector $\mathbf{x} = [x, v]^T \in \mathbb{R}^2$ of position $x$ and velocity $v$. -/
def stateVec (x v : ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then x else v

@[simp]
lemma stateVec_zero (x v : ℝ) : stateVec x v 0 = x := by
  unfold stateVec
  rfl

@[simp]
lemma stateVec_one (x v : ℝ) : stateVec x v 1 = v := by
  unfold stateVec
  rfl

/-- Scalar control input $u \in \mathbb{R}^1$. -/
def inputVec (u : ℝ) : Fin 1 → ℝ :=
  fun _ ↦ u

@[simp]
lemma inputVec_zero (u : ℝ) : inputVec u 0 = u := by
  unfold inputVec
  rfl

@[simp]
lemma oscillatorA_mulVec_stateVec (ω_n ζ x v : ℝ) :
    oscillatorA ω_n ζ *ᵥ stateVec x v = stateVec v (-ω_n ^ 2 * x - 2 * ζ * ω_n * v) := by
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

@[simp]
lemma oscillatorB_mulVec_inputVec (u : ℝ) :
    oscillatorB *ᵥ inputVec u = stateVec 0 u := by
  ext i
  fin_cases i; all_goals simp [Matrix.mulVec, dotProduct]

private lemma hasDerivAt_fin2_iff {g : ℝ → Fin 2 → ℝ} {g' : Fin 2 → ℝ} {t : ℝ} :
    HasDerivAt g g' t ↔
      HasDerivAt (fun s ↦ g s 0) (g' 0) t ∧ HasDerivAt (fun s ↦ g s 1) (g' 1) t := by
  constructor
  · intro h
    let π₀ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
    let π₁ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
    exact ⟨π₀.hasFDerivAt.comp_hasDerivAt t h, π₁.hasFDerivAt.comp_hasDerivAt t h⟩
  · rintro ⟨h0, h1⟩
    rw [hasDerivAt_iff_hasFDerivAt]
    have hpi : HasFDerivAt (fun s (i : Fin 2) ↦ g s i)
        (ContinuousLinearMap.pi fun i ↦ if i = 0 then ContinuousLinearMap.toSpanSingleton ℝ (g' 0)
          else ContinuousLinearMap.toSpanSingleton ℝ (g' 1)) t := by
      rw [hasFDerivAt_pi]
      intro i
      fin_cases i
      · exact h0.hasFDerivAt
      · exact h1.hasFDerivAt
    convert hpi using 1
    ext s
    fin_cases s <;> simp

/-- Equivalence between the first-order state-space differential equation
$\dot{\mathbf{x}}(t) = A(\omega_n, \zeta)\mathbf{x}(t) + B u(t)$ and the second-order
system $\dot{x}(t) = v(t)$, $\dot{v}(t) = f(t) - 2\zeta\omega_n v(t) - \omega_n^2 x(t)$. -/
theorem hasDerivAt_stateVec_iff_secondOrderODE {x v f : ℝ → ℝ} {ω_n ζ t : ℝ} :
    HasDerivAt (fun s ↦ stateVec (x s) (v s))
      (oscillatorA ω_n ζ *ᵥ stateVec (x t) (v t) + oscillatorB *ᵥ inputVec (f t)) t ↔
    HasDerivAt x (v t) t ∧
      HasDerivAt v (f t - 2 * ζ * ω_n * v t - ω_n ^ 2 * x t) t := by
  rw [hasDerivAt_fin2_iff]
  simp only [stateVec_zero, stateVec_one, oscillatorA_mulVec_stateVec, oscillatorB_mulVec_inputVec,
    Pi.add_apply, add_zero]
  constructor
  · rintro ⟨hx, hv⟩
    refine ⟨hx, ?_⟩
    convert hv using 1
    ring
  · rintro ⟨hx, hv⟩
    refine ⟨hx, ?_⟩
    convert hv using 1
    ring

/-- The state-space pair `(oscillatorA ω_n ζ, oscillatorB)` is Kalman controllable for all
parameters $\omega_n, \zeta \in \mathbb{R}$. -/
theorem isControllable_oscillator (ω_n ζ : ℝ) :
    Matrix.IsControllable (oscillatorA ω_n ζ) oscillatorB := by
  rw [Matrix.isControllable_iff, eq_top_iff]
  intro y _
  have hb0 : (oscillatorA ω_n ζ ^ 0 * oscillatorB) *ᵥ inputVec 1 ∈
      Matrix.reachableSubmodule (oscillatorA ω_n ζ) oscillatorB :=
    Matrix.pow_mul_mulVec_mem_reachableSubmodule (oscillatorA ω_n ζ) oscillatorB 0 (inputVec 1)
  have hb1 : (oscillatorA ω_n ζ ^ 1 * oscillatorB) *ᵥ inputVec 1 ∈
      Matrix.reachableSubmodule (oscillatorA ω_n ζ) oscillatorB :=
    Matrix.pow_mul_mulVec_mem_reachableSubmodule (oscillatorA ω_n ζ) oscillatorB 1 (inputVec 1)
  have hv0 : (oscillatorA ω_n ζ ^ 0 * oscillatorB) *ᵥ inputVec 1 = stateVec 0 1 := by
    simp
  have hv1 : (oscillatorA ω_n ζ ^ 1 * oscillatorB) *ᵥ inputVec 1 =
      stateVec 1 (-2 * ζ * ω_n) := by
    rw [pow_one, ← Matrix.mulVec_mulVec]
    simp
  rw [hv0] at hb0
  rw [hv1] at hb1
  have hy : y = y 0 • stateVec 1 (-2 * ζ * ω_n) + (y 1 + 2 * ζ * ω_n * y 0) • stateVec 0 1 := by
    ext i
    fin_cases i
    · simp
    · simp; ring
  rw [hy]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hb1) (Submodule.smul_mem _ _ hb0)

/-- Routh–Hurwitz characterization of `oscillatorA ω_n ζ`: $A(\omega_n, \zeta)$ is Hurwitz-stable
if and only if $\zeta \omega_n > 0$ and $\omega_n \neq 0$. -/
theorem isHurwitzStable_oscillatorA_iff (ω_n ζ : ℝ) :
    (oscillatorA ω_n ζ).IsHurwitzStable ↔ 0 < ζ * ω_n ∧ ω_n ≠ 0 := by
  rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [oscillatorA_zero_zero, oscillatorA_one_one, oscillatorA_zero_one, oscillatorA_one_zero,
    zero_add, zero_mul, one_mul, zero_sub, neg_neg]
  constructor
  · rintro ⟨htr, hdet⟩
    exact ⟨by linarith, sq_pos_iff.mp hdet⟩
  · rintro ⟨hζω, hω⟩
    exact ⟨by linarith, sq_pos_of_ne_zero hω⟩

/-- For positive natural frequency $\omega_n > 0$, `oscillatorA ω_n ζ` is Hurwitz-stable if and
only if $\zeta > 0$. -/
theorem isHurwitzStable_oscillatorA_iff_of_pos {ω_n : ℝ} (hω : 0 < ω_n) (ζ : ℝ) :
    (oscillatorA ω_n ζ).IsHurwitzStable ↔ 0 < ζ := by
  rw [isHurwitzStable_oscillatorA_iff, mul_pos_iff_of_pos_right hω]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hω.ne'⟩⟩

end

end Papers.arxiv_2507_08847
