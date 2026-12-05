module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Elokhin, "Asymptotics for a class of
   singular integrals of quotients with highly degenerate denominators", arXiv:2509.21604 (v1),
   https://arxiv.org/abs/2509.21604. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_21604/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four-Wave Interaction Hamiltonian and Degenerate Critical Points

Formalization of Section 4 (`Appendix`, `Lemma 4.1`) of Alexey Elokhin,
*Asymptotics for a class of singular integrals of quotients with highly degenerate denominators*
(`arXiv:2509.21604v1`):

1. Kupiainen dispersion `kupiainenDispersion` ($\lambda^*(y) = \sum_{i=1}^n \sin^2(y^i/2) + m$)
and 4-wave Hamiltonian `fourWaveOmega`
   ($\Omega_k(x, y) = \lambda(x) + \lambda(y) - \lambda(x + y - k) - \lambda(k)$).
2. Exact partial derivatives `fourWavePartialX`, `fourWavePartialY` and
   complete 4-case classification `fourWave_critical_point_iff` (`Lemma 4.1(1)`).
3. Explicit $2n \times 2n$ block Hessian `fourWaveHessian`, determinant formula
   `fourWave_hessian_det`, and existence of degenerate critical points on
   $\Sigma = \Omega_k^{-1}(0)$ (`fourWave_exists_degenerate_critical_point`, `Lemma 4.1(2)`).
4. Quartic inequality `fourWave_quartic_ineq`, linearized quadratic form positivity
   `fourWave_quadratic_pos_def`, and uniform $q = 2$ gradient lower bound
   `fourWave_degeneracy_q_two` (`Lemma 4.1(3)`).

## Formalization notes

In `Lemma 4.1(1)`, eq. `\eqref{crit_elements}` (`integrals_en_7_.tex` lines 521–524), the proof
introduces the substitution $z \to -z, k \to -k$ (line 530) but states `\eqref{crit_elements}` with
$-k^i$ in place of $+k^i$ alongside $z^i = x^i + y^i - k^i$. `fourWave_critical_point_iff` states
the exact sign-corrected angle relations, and `not_isCriticalFourWave_paper_sign_typo` exhibits a
counterexample to the uncorrected formula at $n = 1$, $k^1 = \pi / 3$.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators

noncomputable section

namespace Papers.arxiv_2509_21604

/-! ### Kupiainen dispersion and 4-wave Hamiltonian -/

/-- The Kupiainen lattice dispersion relation `\lambda^*(y) = \sum_{i=1}^n \sin^2(y^i / 2) + m`. -/
def kupiainenDispersion {n : ℕ} (m : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i, Real.sin (y i / 2) ^ 2 + m

/-- Unfolding lemma for `kupiainenDispersion`. -/
theorem kupiainenDispersion_def {n : ℕ} (m : ℝ) (y : Fin n → ℝ) :
    kupiainenDispersion m y = ∑ i, Real.sin (y i / 2) ^ 2 + m := rfl

/-- The 4-wave interaction Hamiltonian
`\Omega_k(x, y) = \lambda(x) + \lambda(y) - \lambda(x + y - k) - \lambda(k)`. -/
def fourWaveOmega {n : ℕ} (k x y : Fin n → ℝ) : ℝ :=
  kupiainenDispersion 0 x + kupiainenDispersion 0 y -
    kupiainenDispersion 0 (x + y - k) - kupiainenDispersion 0 k

/-- Unfolding lemma for `fourWaveOmega`. -/
theorem fourWaveOmega_def {n : ℕ} (k x y : Fin n → ℝ) :
    fourWaveOmega k x y = kupiainenDispersion 0 x + kupiainenDispersion 0 y -
      kupiainenDispersion 0 (x + y - k) - kupiainenDispersion 0 k := rfl

/-- The additive mass constant `m` cancels identically in `fourWaveOmega`. -/
theorem fourWaveOmega_eq_kupiainenDispersion {n : ℕ} (m : ℝ) (k x y : Fin n → ℝ) :
    fourWaveOmega k x y = kupiainenDispersion m x + kupiainenDispersion m y -
      kupiainenDispersion m (x + y - k) - kupiainenDispersion m k := by
  simp only [fourWaveOmega_def, kupiainenDispersion_def]; ring

/-- The diagonal configuration `(x, y) = (k, k)` always lies on `\Sigma = \Omega_k^{-1}(0)`. -/
@[simp]
theorem fourWaveOmega_self_self {n : ℕ} (k : Fin n → ℝ) : fourWaveOmega k k k = 0 := by
  have hkk : k + k - k = k := by ext i; simp
  simp only [fourWaveOmega_def, hkk]; ring

/-! ### Partial derivatives and critical point characterization -/

/-- Exact `i`-th `x`-partial derivative `\partial_{x^i} \Omega_k(x, y)`. -/
def fourWavePartialX {n : ℕ} (k x y : Fin n → ℝ) (i : Fin n) : ℝ :=
  (Real.sin (x i) - Real.sin (x i + y i - k i)) / 2

/-- Exact `i`-th `y`-partial derivative `\partial_{y^i} \Omega_k(x, y)`. -/
def fourWavePartialY {n : ℕ} (k x y : Fin n → ℝ) (i : Fin n) : ℝ :=
  (Real.sin (y i) - Real.sin (x i + y i - k i)) / 2

private theorem hasDerivAt_sin_half_sq (a : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (t / 2) ^ 2) (Real.sin a / 2) a := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) a := (hasDerivAt_id a).div_const 2
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (t / 2)) (Real.cos (a / 2) * (1 / 2)) a := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_sin (a / 2)).comp a h1
  convert h2.pow 2 using 1
  rw [show Real.sin a = 2 * Real.sin (a / 2) * Real.cos (a / 2) by
    simpa [two_mul] using Real.sin_two_mul (a / 2)]
  norm_num; ring

private theorem hasDerivAt_sin_half_sq_shift (c a : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin ((t + c) / 2) ^ 2) (Real.sin (a + c) / 2) a := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t + c) 1 a := (hasDerivAt_id a).add_const c
  simpa only [Function.comp_def, mul_one] using (hasDerivAt_sin_half_sq (a + c)).comp a h1

/-- Exact partial derivative of `fourWaveOmega k` with respect to `x i`. -/
theorem hasDerivAt_fourWaveOmega_x {n : ℕ} (k x y : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t ↦ fourWaveOmega k (Function.update x i t) y)
      (fourWavePartialX k x y i) (x i) := by
  let C : ℝ := ∑ j ∈ univ.erase i, (Real.sin (x j / 2) ^ 2 -
      Real.sin ((x j + y j - k j) / 2) ^ 2) +
    ∑ j, Real.sin (y j / 2) ^ 2 - ∑ j, Real.sin (k j / 2) ^ 2
  have hfun : (fun t ↦ fourWaveOmega k (Function.update x i t) y) =
      fun t ↦ (Real.sin (t / 2) ^ 2 - Real.sin ((t + (y i - k i)) / 2) ^ 2) + C := by
    ext t; simp only [fourWaveOmega_def, kupiainenDispersion_def, add_zero, Pi.add_apply,
      Pi.sub_apply, C]
    rw [← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ (fun j ↦ Real.sin ((Function.update x i t j + y j - k j) / 2) ^ 2)
        (mem_univ i), Function.update_self]
    have hs1 : ∑ j ∈ univ.erase i, Real.sin (Function.update x i t j / 2) ^ 2 =
        ∑ j ∈ univ.erase i, Real.sin (x j / 2) ^ 2 :=
      sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_erase hj)]
    have hs2 : ∑ j ∈ univ.erase i, Real.sin ((Function.update x i t j + y j - k j) / 2) ^ 2 =
        ∑ j ∈ univ.erase i, Real.sin ((x j + y j - k j) / 2) ^ 2 :=
      sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_erase hj)]
    rw [hs1, hs2, sum_sub_distrib, show (t + y i - k i) / 2 = (t + (y i - k i)) / 2 by ring]; ring
  rw [hfun]; convert ((hasDerivAt_sin_half_sq (x i)).sub
    (hasDerivAt_sin_half_sq_shift (y i - k i) (x i))).add_const C using 1
  simp only [fourWavePartialX, show x i + (y i - k i) = x i + y i - k i by ring]; ring

/-- Exact partial derivative of `fourWaveOmega k` with respect to `y i`. -/
theorem hasDerivAt_fourWaveOmega_y {n : ℕ} (k x y : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t ↦ fourWaveOmega k x (Function.update y i t))
      (fourWavePartialY k x y i) (y i) := by
  have hsymm : ∀ a b : Fin n → ℝ, fourWaveOmega k a b = fourWaveOmega k b a := fun a b ↦ by
    simp only [fourWaveOmega_def, kupiainenDispersion_def, add_zero, Pi.add_apply, Pi.sub_apply]
    simp_rw [add_comm (a _) (b _)]; ring
  simp_rw [hsymm x]; simpa [fourWavePartialX, fourWavePartialY, add_comm, add_left_comm] using
    hasDerivAt_fourWaveOmega_x k y x i

/-- Total Fréchet linear functional for `fourWaveOmega k` at `(x, y)`. -/
def fourWaveFDeriv {n : ℕ} (k x y : Fin n → ℝ) : (Fin n → ℝ) × (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n,
    (fourWavePartialX k x y i •
        ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))) +
      fourWavePartialY k x y i •
        ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))))

/-- Evaluation of `fourWaveFDeriv` on a tangent pair `(dx, dy)`. -/
@[simp]
theorem fourWaveFDeriv_apply {n : ℕ} (k x y dx dy : Fin n → ℝ) :
    fourWaveFDeriv k x y (dx, dy) =
      ∑ i : Fin n, (fourWavePartialX k x y i * dx i + fourWavePartialY k x y i * dy i) := by
  simp [fourWaveFDeriv, smul_eq_mul]

/-- Total Fréchet differentiability of `(x, y) ↦ fourWaveOmega k x y`. -/
theorem hasFDerivAt_fourWaveOmega {n : ℕ} (k x y : Fin n → ℝ) :
    HasFDerivAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ fourWaveOmega k p.1 p.2)
      (fourWaveFDeriv k x y) (x, y) := by
  have hx_coord : ∀ i : Fin n, HasFDerivAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.1 i)
      ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))) (x, y) := fun i ↦
    ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))).hasFDerivAt
  have hy_coord : ∀ i : Fin n, HasFDerivAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.2 i)
      ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))) (x, y) := fun i ↦
    ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))).hasFDerivAt
  have hsum_terms : HasFDerivAt
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        ∑ i : Fin n, (Real.sin (p.1 i / 2) ^ 2 + Real.sin (p.2 i / 2) ^ 2 -
          Real.sin ((p.1 i + p.2 i - k i) / 2) ^ 2))
      (fourWaveFDeriv k x y) (x, y) := by
    rw [fourWaveFDeriv]
    have hpi : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        ∑ i : Fin n, (Real.sin (p.1 i / 2) ^ 2 + Real.sin (p.2 i / 2) ^ 2 -
          Real.sin ((p.1 i + p.2 i - k i) / 2) ^ 2)) =
        ∑ i : Fin n, fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
          Real.sin (p.1 i / 2) ^ 2 + Real.sin (p.2 i / 2) ^ 2 -
            Real.sin ((p.1 i + p.2 i - k i) / 2) ^ 2 := by ext p; simp [Finset.sum_apply]
    rw [hpi]; refine HasFDerivAt.sum fun i _ ↦ ?_
    have h1 := (hasDerivAt_sin_half_sq (x i)).comp_hasFDerivAt (x, y) (hx_coord i)
    have h2 := (hasDerivAt_sin_half_sq (y i)).comp_hasFDerivAt (x, y) (hy_coord i)
    have h3 := (hasDerivAt_sin_half_sq (x i + y i - k i)).comp_hasFDerivAt (x, y)
      (((hx_coord i).add (hy_coord i)).sub_const (k i))
    let px : (Fin n → ℝ) × (Fin n → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))
    let py : (Fin n → ℝ) × (Fin n → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))
    have hder : fourWavePartialX k x y i • px + fourWavePartialY k x y i • py =
        (Real.sin (x i) / 2) • px + (Real.sin (y i) / 2) • py -
          (Real.sin (x i + y i - k i) / 2) • (px + py) := by
      simp only [fourWavePartialX, fourWavePartialY, sub_div, sub_smul, smul_add]; abel
    rw [hder]; exact (h1.add h2).sub h3
  have hrew : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ fourWaveOmega k p.1 p.2) =
      fun p ↦ (∑ i : Fin n, (Real.sin (p.1 i / 2) ^ 2 + Real.sin (p.2 i / 2) ^ 2 -
        Real.sin ((p.1 i + p.2 i - k i) / 2) ^ 2)) - ∑ i, Real.sin (k i / 2) ^ 2 := by
    ext p; simp only [fourWaveOmega_def, kupiainenDispersion_def, add_zero, Pi.add_apply,
      Pi.sub_apply, sum_add_distrib, sum_sub_distrib]
  rw [hrew]; exact hsum_terms.sub_const _

/-- Predicate asserting that `(x, y)` is a critical point of `fourWaveOmega k`. -/
def IsCriticalFourWave {n : ℕ} (k x y : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, fourWavePartialX k x y i = 0 ∧ fourWavePartialY k x y i = 0

/-- Equivalence of criticality with `\sin x^i = \sin z^i` and `\sin y^i = \sin z^i`. -/
theorem isCriticalFourWave_iff_sin {n : ℕ} (k x y : Fin n → ℝ) :
    IsCriticalFourWave k x y ↔
      ∀ i : Fin n, Real.sin (x i) = Real.sin (x i + y i - k i) ∧
        Real.sin (y i) = Real.sin (x i + y i - k i) := by
  refine forall_congr' fun i ↦ ?_
  simp only [fourWavePartialX, fourWavePartialY, div_eq_zero_iff,
    OfNat.ofNat_ne_zero, or_false, sub_eq_zero]

/-- Equivalence of `IsCriticalFourWave k x y` with vanishing of the total Fréchet derivative. -/
theorem isCriticalFourWave_iff_fderiv {n : ℕ} (k x y : Fin n → ℝ) :
    IsCriticalFourWave k x y ↔
      fderiv ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ fourWaveOmega k p.1 p.2) (x, y) = 0 := by
  rw [(hasFDerivAt_fourWaveOmega k x y).fderiv]
  constructor
  · intro h; refine ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_; rw [fourWaveFDeriv_apply]
    change ∑ i : Fin n, (fourWavePartialX k x y i * dx i + fourWavePartialY k x y i * dy i) = 0
    exact sum_eq_zero fun i _ ↦ by rw [(h i).1, (h i).2]; ring
  · intro h i; classical
    have hx : fourWaveFDeriv k x y (Pi.single i 1, 0) = 0 := by rw [h]; rfl
    have hy : fourWaveFDeriv k x y (0, Pi.single i 1) = 0 := by rw [h]; rfl
    rw [fourWaveFDeriv_apply, sum_eq_single i] at hx hy
    · simp only [Pi.single_eq_same, Pi.zero_apply, mul_one, mul_zero, add_zero, zero_add] at hx hy
      exact ⟨hx, hy⟩
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (mem_univ i) hi
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (mem_univ i) hi

/-! ### Lemma 4.1(1): Critical point angle classification -/

/-- The four angle congruence relations modulo `2\pi` characterizing critical coordinates of
`fourWaveOmega k` (`Lemma 4.1(1)`). -/
def IsCriticalFourWaveAngle {n : ℕ} (k x y : Fin n → ℝ) (i : Fin n) : Prop :=
  (∃ m₁ m₂ : ℤ, x i = k i + 2 * Real.pi * m₁ ∧ y i = k i + 2 * Real.pi * m₂) ∨
  (∃ m₁ m₂ : ℤ, x i = k i + 2 * Real.pi * m₁ ∧ y i = Real.pi - k i + 2 * Real.pi * m₂) ∨
  (∃ m₁ m₂ : ℤ, x i = Real.pi - k i + 2 * Real.pi * m₁ ∧ y i = k i + 2 * Real.pi * m₂) ∨
  (∃ j : Fin 3, ∃ m₁ m₂ : ℤ,
    x i = Real.pi + k i / 3 + 2 * Real.pi * (j : ℝ) / 3 + 2 * Real.pi * m₁ ∧
    y i = Real.pi + k i / 3 + 2 * Real.pi * (j : ℝ) / 3 + 2 * Real.pi * m₂)

private theorem sin_add_two_pi_mul_int (θ : ℝ) (m : ℤ) :
    Real.sin (θ + 2 * Real.pi * m) = Real.sin θ := by
  rw [show θ + 2 * Real.pi * m = θ + m * (2 * Real.pi) by ring, Real.sin_add_int_mul_two_pi]

private theorem sin_pi_add (θ : ℝ) : Real.sin (Real.pi + θ) = -Real.sin θ := by
  rw [Real.sin_add, Real.sin_pi, Real.cos_pi]; ring

/-- `Lemma 4.1(1)`: `(x, y)` is a critical point of `fourWaveOmega k`
if and only if every coordinate `i` satisfies one of the four angle relations modulo `2\pi` in
`IsCriticalFourWaveAngle`. -/
theorem fourWave_critical_point_iff {n : ℕ} (k x y : Fin n → ℝ) :
    IsCriticalFourWave k x y ↔ ∀ i : Fin n, IsCriticalFourWaveAngle k x y i := by
  rw [isCriticalFourWave_iff_sin]; refine forall_congr' fun i ↦ ⟨fun ⟨hx, hy⟩ ↦ ?_, ?_⟩
  · obtain ⟨a, ha⟩ := Real.sin_eq_sin_iff.mp hx.symm
    obtain ⟨b, hb⟩ := Real.sin_eq_sin_iff.mp hy.symm
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · refine Or.inl ⟨-b, -a, ?_, ?_⟩ <;> (push_cast; linarith)
    · refine Or.inr (Or.inr (Or.inl ⟨b + 2 * a, -a, ?_, ?_⟩)) <;> (push_cast; linarith)
    · refine Or.inr (Or.inl ⟨-b, a + 2 * b, ?_, ?_⟩) <;> (push_cast; linarith)
    · refine Or.inr (Or.inr (Or.inr ?_))
      have hmod0 : 0 ≤ (2 * a - b - 1) % 3 := Int.emod_nonneg _ (by decide)
      have hmod3 : (2 * a - b - 1) % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
      let j : Fin 3 := ⟨((2 * a - b - 1) % 3).toNat, by omega⟩
      have hM_eq : (2 * a - b - 1) = 3 * ((2 * a - b - 1) / 3) + (j : ℤ) := by
        dsimp only [j]; omega
      have hM_real : (2 * (a : ℝ) - (b : ℝ) - 1) =
          3 * (((2 * a - b - 1) / 3 : ℤ) : ℝ) + (j : ℝ) := by
        have hcast : ((2 * a - b - 1 : ℤ) : ℝ) =
            3 * (((2 * a - b - 1) / 3 : ℤ) : ℝ) + (j : ℝ) := by exact_mod_cast hM_eq
        push_cast at hcast; exact hcast
      refine ⟨j, (2 * a - b - 1) / 3, (2 * a - b - 1) / 3 + b - a, ?_, ?_⟩
      · have h3x : 3 * x i = 3 * Real.pi + k i + 2 * Real.pi * (2 * (a : ℝ) - (b : ℝ) - 1) := by
          linarith
        rw [hM_real] at h3x; linarith
      · have h3y : 3 * y i = 3 * Real.pi + k i + 2 * Real.pi * (2 * (a : ℝ) - (b : ℝ) - 1) +
            6 * ((b : ℝ) - (a : ℝ)) * Real.pi := by linarith
        rw [hM_real] at h3y; push_cast; linarith
  · rintro (⟨m₁, m₂, hx, hy⟩ | ⟨m₁, m₂, hx, hy⟩ | ⟨m₁, m₂, hx, hy⟩ | ⟨j, m₁, m₂, hx, hy⟩)
    · rw [show x i + y i - k i = k i + 2 * Real.pi * ((m₁ + m₂ : ℤ) : ℝ) by
        rw [hx, hy]; push_cast; ring, hx, hy]; simp only [sin_add_two_pi_mul_int, and_self]
    · rw [show x i + y i - k i = Real.pi - k i + 2 * Real.pi * ((m₁ + m₂ : ℤ) : ℝ) by
        rw [hx, hy]; push_cast; ring, hx, hy]
      simp only [sin_add_two_pi_mul_int, Real.sin_pi_sub, and_self]
    · rw [show x i + y i - k i = Real.pi - k i + 2 * Real.pi * ((m₁ + m₂ : ℤ) : ℝ) by
        rw [hx, hy]; push_cast; ring, hx, hy]
      simp only [sin_add_two_pi_mul_int, Real.sin_pi_sub, and_self]
    · rw [show x i + y i - k i = -(k i / 3 + 2 * Real.pi * (j : ℝ) / 3) +
          2 * Real.pi * ((m₁ + m₂ + (j : ℤ) + 1 : ℤ) : ℝ) by rw [hx, hy]; push_cast; ring,
        hx, hy, sin_add_two_pi_mul_int, sin_add_two_pi_mul_int, sin_add_two_pi_mul_int,
        Real.sin_neg, show Real.pi + k i / 3 + 2 * Real.pi * (j : ℝ) / 3 =
          Real.pi + (k i / 3 + 2 * Real.pi * (j : ℝ) / 3) by ring, sin_pi_add]
      exact ⟨rfl, rfl⟩

/-- Counterexample showing that the un-substituted sign choice `x^i = y^i = -k^i` printed in
`\eqref{crit_elements}` (`integrals_en_7_.tex` line 521) is not a critical point of
`fourWaveOmega k` at `n = 1`, `k^1 = \pi / 3`. -/
theorem not_isCriticalFourWave_paper_sign_typo :
    ¬ IsCriticalFourWave (n := 1) (fun _ ↦ Real.pi / 3)
      (fun _ ↦ -(Real.pi / 3)) (fun _ ↦ -(Real.pi / 3)) := by
  intro h; have hx := ((isCriticalFourWave_iff_sin _ _ _).mp h 0).1
  rw [show -(Real.pi / 3) + -(Real.pi / 3) - Real.pi / 3 = -Real.pi by ring] at hx
  simp only [Real.sin_neg, Real.sin_pi, neg_zero, Real.sin_pi_div_three] at hx
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

/-! ### Lemma 4.1(2): `2n × 2n` Hessian determinant and degenerate critical points -/

/-- The `2n × 2n` Hessian matrix of `fourWaveOmega k` at `(x, y)`. -/
def fourWaveHessian {n : ℕ} (k x y : Fin n → ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks
    (Matrix.diagonal fun i ↦ (Real.cos (x i) - Real.cos (x i + y i - k i)) / 2)
    (Matrix.diagonal fun i ↦ -Real.cos (x i + y i - k i) / 2)
    (Matrix.diagonal fun i ↦ -Real.cos (x i + y i - k i) / 2)
    (Matrix.diagonal fun i ↦ (Real.cos (y i) - Real.cos (x i + y i - k i)) / 2)

private theorem hasDerivAt_sin_add_sub (a b c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (t + b - c)) (Real.cos (a + b - c)) a := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t + b - c) 1 a :=
    ((hasDerivAt_id a).add_const b).sub_const c
  simpa only [Function.comp_def, mul_one] using (Real.hasDerivAt_sin (a + b - c)).comp a h1

/-- Exact identification of the entries of `fourWaveHessian k x y` with the second partial
derivatives of `fourWaveOmega k`. -/
theorem fourWaveHessian_eq_second_partials {n : ℕ} (k x y : Fin n → ℝ) (i j : Fin n) :
    HasDerivAt (fun t ↦ fourWavePartialX k (Function.update x j t) y i)
      (fourWaveHessian k x y (Sum.inl i) (Sum.inl j)) (x j) ∧
    HasDerivAt (fun t ↦ fourWavePartialX k x (Function.update y j t) i)
      (fourWaveHessian k x y (Sum.inl i) (Sum.inr j)) (y j) ∧
    HasDerivAt (fun t ↦ fourWavePartialY k (Function.update x j t) y i)
      (fourWaveHessian k x y (Sum.inr i) (Sum.inl j)) (x j) ∧
    HasDerivAt (fun t ↦ fourWavePartialY k x (Function.update y j t) i)
      (fourWaveHessian k x y (Sum.inr i) (Sum.inr j)) (y j) := by
  by_cases hij : i = j
  · subst hij
    have hsy : HasDerivAt (fun t : ℝ ↦ Real.sin (x i + t - k i))
        (Real.cos (x i + y i - k i)) (y i) := by
      simpa only [add_comm] using hasDerivAt_sin_add_sub (y i) (x i) (k i)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [fourWaveHessian, fourWavePartialX] using
        ((Real.hasDerivAt_sin (x i)).sub (hasDerivAt_sin_add_sub (x i) (y i) (k i))).div_const 2
    · simpa [fourWaveHessian, fourWavePartialX] using
        ((hasDerivAt_const (y i) (Real.sin (x i))).sub hsy).div_const 2
    · simpa [fourWaveHessian, fourWavePartialY] using
        ((hasDerivAt_const (x i) (Real.sin (y i))).sub
          (hasDerivAt_sin_add_sub (x i) (y i) (k i))).div_const 2
    · simpa [fourWaveHessian, fourWavePartialY] using
        ((Real.hasDerivAt_sin (y i)).sub hsy).div_const 2
  · simp only [fourWavePartialX, fourWavePartialY, Function.update_of_ne hij,
      fourWaveHessian, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply_ne _ hij]
    exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _⟩

/-- `Lemma 4.1(2)`: exact determinant formula for `fourWaveHessian k x y`. -/
theorem fourWave_hessian_det {n : ℕ} (k x y : Fin n → ℝ) :
    (fourWaveHessian k x y).det = ((1 / 4 : ℝ) ^ n) * ∏ i : Fin n,
      ((Real.cos (x i) - Real.cos (x i + y i - k i)) *
        (Real.cos (y i) - Real.cos (x i + y i - k i)) - Real.cos (x i + y i - k i) ^ 2) := by
  let b : Fin n ⊕ Fin n → Fin n := Sum.elim id id
  have hbt : (fourWaveHessian k x y).BlockTriangular b := by
    intro p q hpq; have hne : b p ≠ b q := (ne_of_lt hpq).symm
    rcases p with i | i <;> rcases q with j | j <;> simp_all [b, fourWaveHessian]
  rw [hbt.det_fintype]
  have hblock : ∀ i : Fin n, ((fourWaveHessian k x y).toSquareBlock b i).det =
      (1 / 4 : ℝ) * ((Real.cos (x i) - Real.cos (x i + y i - k i)) *
        (Real.cos (y i) - Real.cos (x i + y i - k i)) - Real.cos (x i + y i - k i) ^ 2) := by
    intro i
    let e : Fin 2 ≃ {p : Fin n ⊕ Fin n // b p = i} :=
      { toFun := ![⟨Sum.inl i, rfl⟩, ⟨Sum.inr i, rfl⟩]
        invFun := fun p ↦ match p with | ⟨Sum.inl _, _⟩ => 0 | ⟨Sum.inr _, _⟩ => 1
        left_inv := fun u ↦ by fin_cases u <;> rfl
        right_inv := fun p ↦ by
          rcases p with ⟨j | j, hj⟩ <;>
            (dsimp only [b, Sum.elim_inl, Sum.elim_inr, id_eq] at hj; subst hj; rfl) }
    rw [← Matrix.det_reindex_self e.symm, Matrix.det_fin_two]
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      Matrix.toSquareBlock_def, Matrix.of_apply, e, Equiv.coe_fn_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, fourWaveHessian,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply_eq]; ring
  simp_rw [hblock, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

/-- `Lemma 4.1(2)`: whenever `k i = \pi / 2 + \pi j` for some `i` and `j : \mathbb{Z}`, there
exists a critical point `(x, y)` on `\Sigma = \Omega_k^{-1}(0)` with vanishing Hessian det. -/
theorem fourWave_exists_degenerate_critical_point {n : ℕ} (k : Fin n → ℝ)
    (hk : ∃ i : Fin n, ∃ j : ℤ, k i = Real.pi / 2 + Real.pi * j) :
    ∃ x y : Fin n → ℝ,
      IsCriticalFourWave k x y ∧ fourWaveOmega k x y = 0 ∧ (fourWaveHessian k x y).det = 0 := by
  refine ⟨k, k, fun i ↦ ?_, fourWaveOmega_self_self k, ?_⟩
  · simp [fourWavePartialX, fourWavePartialY, show k i + k i - k i = k i by ring]
  · obtain ⟨i₀, j, hki₀⟩ := hk; rw [fourWave_hessian_det]
    have hcos : Real.cos (k i₀) = 0 := by
      rw [show k i₀ = Real.pi / 2 + (j : ℝ) * Real.pi by linarith,
        Real.cos_add, Real.cos_pi_div_two, Real.sin_int_mul_pi]; ring
    rw [prod_eq_zero (mem_univ i₀) (by rw [show k i₀ + k i₀ - k i₀ = k i₀ by ring, hcos]; ring),
      mul_zero]

/-! ### Lemma 4.1(3): Quartic inequality, quadratic form positivity, and `q = 2` bound -/

/-- Elementary quartic inequality (`integrals_en_7_.tex`, line 576). -/
theorem fourWave_quartic_ineq (a b : ℝ) :
    (a ^ 2 + b ^ 2) ^ 2 / 3 ≤
      a ^ 4 + b ^ 4 + 8 * a ^ 2 * b ^ 2 + 4 * a * b ^ 3 + 4 * a ^ 3 * b := by
  linarith [sq_nonneg (a ^ 2 + 3 * a * b + b ^ 2)]

/-- The linearized quadratic form in `\eqref{sum_squares2}` (`integrals_en_7_.tex`, line 582). -/
def fourWaveLinearQuadForm (cx cy cz a b : ℝ) : ℝ :=
  ((cx - cz) ^ 2 + cz ^ 2) * a ^ 2 + ((cy - cz) ^ 2 + cz ^ 2) * b ^ 2 -
    2 * cz * (cx + cy - 2 * cz) * a * b

/-- Uniform positive definiteness of `fourWaveLinearQuadForm` on all critical configurations
(`integrals_en_7_.tex`, line 584). -/
theorem fourWave_quadratic_pos_def {x₀ y₀ z₀ : ℝ}
    (hx : Real.sin x₀ = Real.sin z₀) (hy : Real.sin y₀ = Real.sin z₀) (a b : ℝ) :
    (1 / 6 : ℝ) * Real.cos z₀ ^ 2 * (a ^ 2 + b ^ 2) ≤
      fourWaveLinearQuadForm (Real.cos x₀) (Real.cos y₀) (Real.cos z₀) a b := by
  have hcx2 : Real.cos x₀ ^ 2 = Real.cos z₀ ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq x₀; have h2 := Real.sin_sq_add_cos_sq z₀
    rw [hx] at h1; linarith
  have hcy2 : Real.cos y₀ ^ 2 = Real.cos z₀ ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq y₀; have h2 := Real.sin_sq_add_cos_sq z₀
    rw [hy] at h1; linarith
  set c := Real.cos z₀
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcx2 with hcx | hcx <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcy2 with hcy | hcy <;>
    simp only [fourWaveLinearQuadForm, hcx, hcy]
  · nlinarith [sq_nonneg c, sq_nonneg a, sq_nonneg b]
  · rw [← sub_nonneg, show ((c - c) ^ 2 + c ^ 2) * a ^ 2 + ((-c - c) ^ 2 + c ^ 2) * b ^ 2 -
        2 * c * (c + -c - 2 * c) * a * b - (1 / 6 : ℝ) * c ^ 2 * (a ^ 2 + b ^ 2) =
        c ^ 2 * ((5 / 6 : ℝ) * (a + 12 / 5 * b) ^ 2 + (1 / 30 : ℝ) * b ^ 2) by ring]
    exact mul_nonneg (sq_nonneg c) (by positivity)
  · rw [← sub_nonneg, show ((-c - c) ^ 2 + c ^ 2) * a ^ 2 + ((c - c) ^ 2 + c ^ 2) * b ^ 2 -
        2 * c * (-c + c - 2 * c) * a * b - (1 / 6 : ℝ) * c ^ 2 * (a ^ 2 + b ^ 2) =
        c ^ 2 * ((5 / 6 : ℝ) * (b + 12 / 5 * a) ^ 2 + (1 / 30 : ℝ) * a ^ 2) by ring]
    exact mul_nonneg (sq_nonneg c) (by positivity)
  · rw [← sub_nonneg, show ((-c - c) ^ 2 + c ^ 2) * a ^ 2 + ((-c - c) ^ 2 + c ^ 2) * b ^ 2 -
        2 * c * (-c + -c - 2 * c) * a * b - (1 / 6 : ℝ) * c ^ 2 * (a ^ 2 + b ^ 2) =
        c ^ 2 * ((5 / 6 : ℝ) * (a ^ 2 + b ^ 2) + 4 * (a + b) ^ 2) by ring]
    exact mul_nonneg (sq_nonneg c) (by positivity)

private theorem abs_sin_sub_id_le {θ : ℝ} (hθ : |θ| ≤ 1) : |Real.sin θ - θ| ≤ |θ| ^ 3 := by
  have hb := Real.sin_bound hθ
  have h1 : |Real.sin θ - θ| ≤ |Real.sin θ - (θ - θ ^ 3 / 6)| + |θ ^ 3 / 6| := by
    calc |Real.sin θ - θ| = |(Real.sin θ - (θ - θ ^ 3 / 6)) + -(θ ^ 3 / 6)| := by ring_nf
      _ ≤ |Real.sin θ - (θ - θ ^ 3 / 6)| + |-(θ ^ 3 / 6)| := abs_add_le _ _
      _ = |Real.sin θ - (θ - θ ^ 3 / 6)| + |θ ^ 3 / 6| := by rw [abs_neg]
  have hsq : |θ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg θ]
  have hpow5 : |θ| ^ 5 ≤ |θ| ^ 3 := by
    rw [show |θ| ^ 5 = |θ| ^ 3 * |θ| ^ 2 by ring]
    exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg θ) 3) hsq
  have hpow3 : |θ ^ 3 / 6| = |θ| ^ 3 / 6 := by
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  linarith [pow_nonneg (abs_nonneg θ) 3]

private theorem abs_cos_sub_quad_le {θ : ℝ} (hθ : |θ| ≤ 1) :
    |Real.cos θ - (1 - θ ^ 2 / 2)| ≤ θ ^ 4 := by
  have hb := Real.cos_bound hθ
  rw [show |θ| ^ 4 = θ ^ 4 by rw [show |θ| ^ 4 = (|θ| ^ 2) ^ 2 by ring, sq_abs]; ring] at hb
  linarith [show 0 ≤ θ ^ 4 by positivity]

private theorem cube_quart_le {t r d : ℝ} (ht1 : |t| ≤ 1) (htd : |t| ≤ d) (ht2 : t ^ 2 ≤ r) :
    |t| ^ 3 ≤ r * d ∧ t ^ 4 ≤ r * d := by
  have hr : 0 ≤ r := (sq_nonneg t).trans ht2; have hd : 0 ≤ d := (abs_nonneg t).trans htd
  refine ⟨?_, ?_⟩
  · rw [show |t| ^ 3 = t ^ 2 * |t| by rw [← sq_abs]; ring]; nlinarith
  · have ht2' : t ^ 2 ≤ d := by rw [← sq_abs]; nlinarith [abs_nonneg t]
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring]; nlinarith [sq_nonneg t]

private theorem single_coord_taylor_remainder {x₀ z₀ a b : ℝ}
    (hx : Real.sin x₀ = Real.sin z₀) (ha : |a| ≤ 1 / 5000) (hb : |b| ≤ 1 / 5000) :
    |(Real.sin (x₀ + a) - Real.sin (z₀ + a + b)) -
      (((Real.cos x₀ - Real.cos z₀) * a - Real.cos z₀ * b) +
        Real.sin x₀ * (a * b + b ^ 2 / 2))| ≤ 6 * (a ^ 2 + b ^ 2) * (|a| + |b|) := by
  set r2 := a ^ 2 + b ^ 2
  have ha1 : |a| ≤ 1 := by linarith
  have hab1 : |a + b| ≤ 1 := by linarith [abs_add_le a b]
  have hca := cube_quart_le ha1 (le_add_of_nonneg_right (abs_nonneg b))
    (le_add_of_nonneg_right (sq_nonneg b))
  have hcab := cube_quart_le (r := 2 * r2) hab1 (abs_add_le a b)
    (by dsimp only [r2]; nlinarith [sq_nonneg (a - b)])
  rw [show (Real.sin (x₀ + a) - Real.sin (z₀ + a + b)) -
      (((Real.cos x₀ - Real.cos z₀) * a - Real.cos z₀ * b) +
        Real.sin x₀ * (a * b + b ^ 2 / 2)) =
      Real.sin x₀ * ((Real.cos a - (1 - a ^ 2 / 2)) -
          (Real.cos (a + b) - (1 - (a + b) ^ 2 / 2))) +
        Real.cos x₀ * (Real.sin a - a) - Real.cos z₀ * (Real.sin (a + b) - (a + b)) by
    rw [Real.sin_add x₀ a, show z₀ + a + b = z₀ + (a + b) by ring, Real.sin_add z₀ (a + b), hx]
    ring]
  set u := Real.cos a - (1 - a ^ 2 / 2); set v := Real.cos (a + b) - (1 - (a + b) ^ 2 / 2)
  set w := Real.sin a - a; set z := Real.sin (a + b) - (a + b)
  calc |Real.sin x₀ * (u - v) + Real.cos x₀ * w - Real.cos z₀ * z|
      ≤ |Real.sin x₀ * (u - v) + Real.cos x₀ * w| + |Real.cos z₀ * z| := abs_sub _ _
    _ ≤ |Real.sin x₀ * (u - v)| + |Real.cos x₀ * w| + |Real.cos z₀ * z| := by
        gcongr; exact abs_add_le _ _
    _ = |Real.sin x₀| * |u - v| + |Real.cos x₀| * |w| + |Real.cos z₀| * |z| := by
        rw [abs_mul, abs_mul, abs_mul]
    _ ≤ 1 * (|u| + |v|) + 1 * |w| + 1 * |z| := by
        gcongr; exacts [Real.abs_sin_le_one x₀, abs_sub _ _, Real.abs_cos_le_one x₀,
          Real.abs_cos_le_one z₀]
    _ ≤ 6 * r2 * (|a| + |b|) := by
        linarith [(abs_cos_sub_quad_le ha1).trans hca.2, (abs_cos_sub_quad_le hab1).trans hcab.2,
          (abs_sin_sub_id_le ha1).trans hca.1, (abs_sin_sub_id_le hab1).trans hcab.1]

private theorem single_coord_nonlin_bound {x₀ z₀ a b : ℝ}
    (hx : Real.sin x₀ = Real.sin z₀) (ha : |a| ≤ 1 / 5000) (hb : |b| ≤ 1 / 5000) :
    |(Real.sin (x₀ + a) - Real.sin (z₀ + a + b)) -
      ((Real.cos x₀ - Real.cos z₀) * a - Real.cos z₀ * b)| ≤ 2 * (a ^ 2 + b ^ 2) := by
  have hrem := single_coord_taylor_remainder hx ha hb
  have hq : |Real.sin x₀ * (a * b + b ^ 2 / 2)| ≤ (3 / 2 : ℝ) * (a ^ 2 + b ^ 2) := by
    rw [abs_mul]
    have h1 : |a * b + b ^ 2 / 2| ≤ |a| * |b| + b ^ 2 / 2 := by
      calc |a * b + b ^ 2 / 2| ≤ |a * b| + |b ^ 2 / 2| := abs_add_le _ _
        _ = |a| * |b| + b ^ 2 / 2 := by
            rw [abs_mul, abs_div, abs_sq, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 : |a| * |b| ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
    nlinarith [Real.abs_sin_le_one x₀, abs_nonneg (Real.sin x₀), sq_nonneg a, sq_nonneg b]
  have hab_s : |a| + |b| ≤ 1 / 2500 := by linarith
  have hr2 : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  rw [show (Real.sin (x₀ + a) - Real.sin (z₀ + a + b)) -
      ((Real.cos x₀ - Real.cos z₀) * a - Real.cos z₀ * b) =
      ((Real.sin (x₀ + a) - Real.sin (z₀ + a + b)) -
        (((Real.cos x₀ - Real.cos z₀) * a - Real.cos z₀ * b) +
          Real.sin x₀ * (a * b + b ^ 2 / 2))) + Real.sin x₀ * (a * b + b ^ 2 / 2) by ring]
  calc _ ≤ _ + _ := abs_add_le _ _
    _ ≤ 6 * (a ^ 2 + b ^ 2) * (|a| + |b|) + (3 / 2 : ℝ) * (a ^ 2 + b ^ 2) := add_le_add hrem hq
    _ ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith

private theorem single_coord_case_cos_zero {x₀ y₀ z₀ a b : ℝ}
    (hx : Real.sin x₀ = Real.sin z₀) (hy : Real.sin y₀ = Real.sin z₀)
    (ha : |a| ≤ 1 / 5000) (hb : |b| ≤ 1 / 5000) (hc0 : Real.cos z₀ = 0) :
    (1 / 64 : ℝ) * (a ^ 2 + b ^ 2) ^ 2 ≤
      (Real.sin (x₀ + a) - Real.sin (z₀ + a + b)) ^ 2 +
        (Real.sin (y₀ + b) - Real.sin (z₀ + a + b)) ^ 2 := by
  set r2 := a ^ 2 + b ^ 2; have hr2_nonneg : 0 ≤ r2 := add_nonneg (sq_nonneg a) (sq_nonneg b)
  have hcx0 : Real.cos x₀ = 0 := by
    have h1 := Real.sin_sq_add_cos_sq x₀; have h2 := Real.sin_sq_add_cos_sq z₀
    rw [hx] at h1; rw [hc0] at h2; exact sq_eq_zero_iff.mp (by linarith)
  have hcy0 : Real.cos y₀ = 0 := by
    have h1 := Real.sin_sq_add_cos_sq y₀; have h2 := Real.sin_sq_add_cos_sq z₀
    rw [hy] at h1; rw [hc0] at h2; exact sq_eq_zero_iff.mp (by linarith)
  have hsx2 : Real.sin x₀ ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq x₀; rw [hcx0] at this; linarith
  let Qx := Real.sin x₀ * (a * b + b ^ 2 / 2); let Qy := Real.sin y₀ * (a * b + a ^ 2 / 2)
  let Ex := (Real.sin (x₀ + a) - Real.sin (z₀ + a + b)) - Qx
  let Ey := (Real.sin (y₀ + b) - Real.sin (z₀ + a + b)) - Qy
  have hab_s : |a| + |b| ≤ 1 / 2500 := by linarith
  have hEx_bound : |Ex| ≤ (1 / 100 : ℝ) * r2 := by
    have h1 := single_coord_taylor_remainder hx ha hb
    simp only [hcx0, hc0, sub_self, zero_mul, zero_add] at h1; nlinarith
  have hEy_bound : |Ey| ≤ (1 / 100 : ℝ) * r2 := by
    have h1 := single_coord_taylor_remainder hy hb ha
    simp only [hcy0, hc0, sub_self, zero_mul, zero_add] at h1
    have h1' : |Ey| ≤ 6 * r2 * (|a| + |b|) := by
      convert h1 using 2 <;> [ (dsimp only [Ey, Qy]; ring_nf); (dsimp only [r2]; ring); ring ]
    nlinarith
  have hEx2 : Ex ^ 2 ≤ (1 / 10000 : ℝ) * r2 ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg Ex) hEx_bound 2; rw [sq_abs] at h1; linarith
  have hEy2 : Ey ^ 2 ≤ (1 / 10000 : ℝ) * r2 ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg Ey) hEy_bound 2; rw [sq_abs] at h1; linarith
  have hQsum : (1 / 12 : ℝ) * r2 ^ 2 ≤ Qx ^ 2 + Qy ^ 2 := by
    have hQid : Qx ^ 2 + Qy ^ 2 = (Real.sin x₀ ^ 2 / 4) *
        (a ^ 4 + b ^ 4 + 8 * a ^ 2 * b ^ 2 + 4 * a * b ^ 3 + 4 * a ^ 3 * b) := by
      dsimp only [Qx, Qy]; rw [hx, hy]; ring
    rw [hQid, hsx2]; linarith [fourWave_quartic_ineq a b]
  rw [show Real.sin (x₀ + a) - Real.sin (z₀ + a + b) = Qx + Ex by dsimp only [Ex]; ring,
      show Real.sin (y₀ + b) - Real.sin (z₀ + a + b) = Qy + Ey by dsimp only [Ey]; ring]
  change (1 / 64 : ℝ) * r2 ^ 2 ≤ (Qx + Ex) ^ 2 + (Qy + Ey) ^ 2
  have hsq1 : (1 / 2 : ℝ) * Qx ^ 2 - Ex ^ 2 ≤ (Qx + Ex) ^ 2 := by
    nlinarith [sq_nonneg (Qx + 2 * Ex)]
  have hsq2 : (1 / 2 : ℝ) * Qy ^ 2 - Ey ^ 2 ≤ (Qy + Ey) ^ 2 := by
    nlinarith [sq_nonneg (Qy + 2 * Ey)]
  linarith [sq_nonneg r2]

private theorem poly_linear_perturbation_bound (Lx Ly Rx Ry c r2 s : ℝ)
    (hr2 : 0 ≤ r2) (hs0 : 0 ≤ s) (hs_c : 300 * s ≤ |c|) (hc_r2 : 90000 * r2 ≤ c ^ 2)
    (hLsum : (1 / 6 : ℝ) * c ^ 2 * r2 ≤ Lx ^ 2 + Ly ^ 2)
    (hLx : |Lx| ≤ 2 * |c| * s) (hLy : |Ly| ≤ 2 * |c| * s)
    (hRx : |Rx| ≤ 2 * r2) (hRy : |Ry| ≤ 2 * r2) :
    (1 / 64 : ℝ) * r2 ^ 2 ≤ (Lx + Rx) ^ 2 + (Ly + Ry) ^ 2 := by
  have hcx : Lx ^ 2 - 2 * |Lx| * |Rx| ≤ (Lx + Rx) ^ 2 := by
    have hna : -(|Lx| * |Rx|) ≤ Lx * Rx := by rw [← abs_mul]; exact neg_abs_le _
    nlinarith [sq_nonneg Rx]
  have hcy : Ly ^ 2 - 2 * |Ly| * |Ry| ≤ (Ly + Ry) ^ 2 := by
    have hna : -(|Ly| * |Ry|) ≤ Ly * Ry := by rw [← abs_mul]; exact neg_abs_le _
    nlinarith [sq_nonneg Ry]
  have hbx : |Lx| * |Rx| ≤ 4 * |c| * s * r2 := by
    calc |Lx| * |Rx| ≤ (2 * |c| * s) * (2 * r2) := mul_le_mul hLx hRx (abs_nonneg _) (by positivity)
      _ = 4 * |c| * s * r2 := by ring
  have hby : |Ly| * |Ry| ≤ 4 * |c| * s * r2 := by
    calc |Ly| * |Ry| ≤ (2 * |c| * s) * (2 * r2) := mul_le_mul hLy hRy (abs_nonneg _) (by positivity)
      _ = 4 * |c| * s * r2 := by ring
  have hsc : 300 * (|c| * s) ≤ c ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hs_c (abs_nonneg c)
    rw [show |c| * |c| = c ^ 2 by rw [← sq, sq_abs]] at h1; linarith
  nlinarith

private theorem linear_cos_bound {x₀ z₀ a b : ℝ} (hx : Real.sin x₀ = Real.sin z₀) :
    |(Real.cos x₀ - Real.cos z₀) * a - Real.cos z₀ * b| ≤ 2 * |Real.cos z₀| * (|a| + |b|) := by
  have hcx2 : Real.cos x₀ ^ 2 = Real.cos z₀ ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq x₀; have h2 := Real.sin_sq_add_cos_sq z₀
    rw [hx] at h1; linarith
  have hcx_abs : |Real.cos x₀| = |Real.cos z₀| := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa only [sq_abs] using hcx2) with h | h <;> simp [h]
  calc |(Real.cos x₀ - Real.cos z₀) * a - Real.cos z₀ * b|
      ≤ |(Real.cos x₀ - Real.cos z₀) * a| + |Real.cos z₀ * b| := abs_sub _ _
    _ = |Real.cos x₀ - Real.cos z₀| * |a| + |Real.cos z₀| * |b| := by rw [abs_mul, abs_mul]
    _ ≤ (|Real.cos x₀| + |Real.cos z₀|) * |a| + |Real.cos z₀| * |b| := by gcongr; exact abs_sub _ _
    _ = 2 * |Real.cos z₀| * |a| + |Real.cos z₀| * |b| := by rw [hcx_abs]; ring
    _ ≤ 2 * |Real.cos z₀| * (|a| + |b|) := by nlinarith [abs_nonneg (Real.cos z₀), abs_nonneg b]

private theorem single_coord_case_cos_ne_zero {x₀ y₀ z₀ a b : ℝ}
    (hx : Real.sin x₀ = Real.sin z₀) (hy : Real.sin y₀ = Real.sin z₀)
    (ha : |a| ≤ 1 / 5000) (hb : |b| ≤ 1 / 5000)
    (hac : |a| ≤ |Real.cos z₀| / 600) (hbc : |b| ≤ |Real.cos z₀| / 600) :
    (1 / 64 : ℝ) * (a ^ 2 + b ^ 2) ^ 2 ≤
      (Real.sin (x₀ + a) - Real.sin (z₀ + a + b)) ^ 2 +
        (Real.sin (y₀ + b) - Real.sin (z₀ + a + b)) ^ 2 := by
  have hLy : |-Real.cos z₀ * a + (Real.cos y₀ - Real.cos z₀) * b| ≤
      2 * |Real.cos z₀| * (|a| + |b|) := by
    have h1 := linear_cos_bound (a := b) (b := a) hy; convert h1 using 2 <;> ring
  have hRy : |(Real.sin (y₀ + b) - Real.sin (z₀ + a + b)) -
      (-Real.cos z₀ * a + (Real.cos y₀ - Real.cos z₀) * b)| ≤ 2 * (a ^ 2 + b ^ 2) := by
    have h1 := single_coord_nonlin_bound hy hb ha; convert h1 using 2 <;> [ring_nf; ring]
  have hc_r2 : 90000 * (a ^ 2 + b ^ 2) ≤ Real.cos z₀ ^ 2 := by
    have h1 : a ^ 2 + b ^ 2 ≤ (|a| + |b|) ^ 2 := by
      nlinarith [abs_nonneg a, abs_nonneg b, sq_abs a, sq_abs b]
    have h2 : (|a| + |b|) ^ 2 ≤ (|Real.cos z₀| / 300) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [div_pow, sq_abs] at h2; linarith
  have hLsum : (1 / 6 : ℝ) * Real.cos z₀ ^ 2 * (a ^ 2 + b ^ 2) ≤
      ((Real.cos x₀ - Real.cos z₀) * a - Real.cos z₀ * b) ^ 2 +
        (-Real.cos z₀ * a + (Real.cos y₀ - Real.cos z₀) * b) ^ 2 := by
    have hq := fourWave_quadratic_pos_def hx hy a b
    dsimp only [fourWaveLinearQuadForm] at hq; linarith
  have hmain := poly_linear_perturbation_bound
    ((Real.cos x₀ - Real.cos z₀) * a - Real.cos z₀ * b)
    (-Real.cos z₀ * a + (Real.cos y₀ - Real.cos z₀) * b)
    ((Real.sin (x₀ + a) - Real.sin (z₀ + a + b)) -
      ((Real.cos x₀ - Real.cos z₀) * a - Real.cos z₀ * b))
    ((Real.sin (y₀ + b) - Real.sin (z₀ + a + b)) -
      (-Real.cos z₀ * a + (Real.cos y₀ - Real.cos z₀) * b))
    (Real.cos z₀) (a ^ 2 + b ^ 2) (|a| + |b|)
    (by positivity) (by positivity) (by linarith) hc_r2
    hLsum (linear_cos_bound hx) hLy (single_coord_nonlin_bound hx ha hb) hRy
  convert hmain using 2 <;> ring

private theorem single_coord_quartic_grad_bound {x₀ y₀ z₀ a b : ℝ}
    (hx : Real.sin x₀ = Real.sin z₀) (hy : Real.sin y₀ = Real.sin z₀)
    (ha : |a| ≤ 1 / 5000) (hb : |b| ≤ 1 / 5000)
    (hc : Real.cos z₀ = 0 ∨ (|a| ≤ |Real.cos z₀| / 600 ∧ |b| ≤ |Real.cos z₀| / 600)) :
    (1 / 256 : ℝ) * (a ^ 2 + b ^ 2) ^ 2 ≤
      ((Real.sin (x₀ + a) - Real.sin (z₀ + a + b)) / 2) ^ 2 +
        ((Real.sin (y₀ + b) - Real.sin (z₀ + a + b)) / 2) ^ 2 := by
  have hraw : (1 / 64 : ℝ) * (a ^ 2 + b ^ 2) ^ 2 ≤
      (Real.sin (x₀ + a) - Real.sin (z₀ + a + b)) ^ 2 +
        (Real.sin (y₀ + b) - Real.sin (z₀ + a + b)) ^ 2 := by
    rcases hc with hc0 | ⟨hac, hbc⟩
    · exact single_coord_case_cos_zero hx hy ha hb hc0
    · exact single_coord_case_cos_ne_zero hx hy ha hb hac hbc
  linarith

/-- Uniform coordinatewise quartic gradient lower bound near any critical point `(x, y)` of
`fourWaveOmega k` (`Lemma 4.1(3)`). -/
theorem fourWave_coord_quartic_grad_bound :
    ∃ C > 0, ∀ {n : ℕ} (k x y : Fin n → ℝ), IsCriticalFourWave k x y →
      ∃ r₀ > 0, ∀ Δx Δy : Fin n → ℝ,
        (∀ i, |Δx i| ≤ r₀ ∧ |Δy i| ≤ r₀) →
        C * ∑ i : Fin n, (Δx i ^ 2 + Δy i ^ 2) ^ 2 ≤
          ∑ i : Fin n, (fourWavePartialX k (x + Δx) (y + Δy) i ^ 2 +
            fourWavePartialY k (x + Δx) (y + Δy) i ^ 2) := by
  refine ⟨1 / 256, by norm_num, fun {n} k x y hcrit ↦ ?_⟩; classical
  let S : Finset (Fin n) := univ.filter fun i ↦ Real.cos (x i + y i - k i) ≠ 0
  have hrad : ∃ r₀ > 0, r₀ ≤ 1 / 5000 ∧
      ∀ i : Fin n, Real.cos (x i + y i - k i) = 0 ∨
        r₀ ≤ |Real.cos (x i + y i - k i)| / 600 := by
    by_cases hS : S.Nonempty
    · let m := S.inf' hS fun i ↦ |Real.cos (x i + y i - k i)|
      have hm_pos : 0 < m :=
        (Finset.lt_inf'_iff _).mpr fun i hi ↦ abs_pos.mpr (Finset.mem_filter.mp hi).2
      refine ⟨min (1 / 5000) (m / 600), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
      intro i; by_cases hi : Real.cos (x i + y i - k i) = 0
      · exact Or.inl hi
      · right; have hm_le : m ≤ |Real.cos (x i + y i - k i)| :=
          Finset.inf'_le _ (Finset.mem_filter.mpr ⟨mem_univ i, hi⟩)
        exact le_trans (min_le_right _ _) (by linarith)
    · refine ⟨1 / 5000, by norm_num, le_rfl, fun i ↦ Or.inl ?_⟩
      by_contra hi; exact hS ⟨i, Finset.mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  obtain ⟨r₀, hr₀_pos, hr₀_le, hr₀_cos⟩ := hrad
  refine ⟨r₀, hr₀_pos, fun Δx Δy hΔ ↦ ?_⟩; rw [mul_sum]; refine sum_le_sum fun i _ ↦ ?_
  have hsin := (isCriticalFourWave_iff_sin k x y).mp hcrit i
  have h1 := single_coord_quartic_grad_bound hsin.1 hsin.2
    ((hΔ i).1.trans hr₀_le) ((hΔ i).2.trans hr₀_le)
    ((hr₀_cos i).imp id fun hle ↦ ⟨(hΔ i).1.trans hle, (hΔ i).2.trans hle⟩)
  rw [show (x i + y i - k i) + Δx i + Δy i =
    (x + Δx) i + (y + Δy) i - k i by simp only [Pi.add_apply]; ring] at h1
  simpa only [fourWavePartialX, fourWavePartialY, Pi.add_apply] using h1

private theorem sum_sq_le_card_mul_sum_sq {n : ℕ} (f : Fin n → ℝ) :
    (∑ i : Fin n, f i) ^ 2 ≤ n * ∑ i : Fin n, f i ^ 2 := by
  have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (f i - f j) ^ 2 :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hid : ∑ i : Fin n, ∑ j : Fin n, (f i - f j) ^ 2 =
      2 * (n : ℝ) * ∑ i : Fin n, f i ^ 2 - 2 * (∑ i : Fin n, f i) ^ 2 := by
    simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_sum, ← sum_mul, ← mul_sum]; ring
  linarith

/-- `Lemma 4.1(3)`: uniform `q = 2` degeneracy gradient lower bound with
constant `C > 0` independent of the parameter `k` and the critical point `(x, y)`. -/
theorem fourWave_degeneracy_q_two (n : ℕ) :
    ∃ C > 0, ∀ (k x y : Fin n → ℝ), IsCriticalFourWave k x y →
      ∃ r₀ > 0, ∀ Δx Δy : Fin n → ℝ,
        (∀ i, |Δx i| ≤ r₀ ∧ |Δy i| ≤ r₀) →
        C * (∑ i : Fin n, (Δx i ^ 2 + Δy i ^ 2)) ^ 2 ≤
          ∑ i : Fin n, (fourWavePartialX k (x + Δx) (y + Δy) i ^ 2 +
            fourWavePartialY k (x + Δx) (y + Δy) i ^ 2) := by
  obtain ⟨C₀, hC₀, hcoord⟩ := fourWave_coord_quartic_grad_bound
  let m : ℝ := (max n 1 : ℕ); have hm_pos : 0 < m := by positivity
  refine ⟨C₀ / m, div_pos hC₀ hm_pos, fun k x y hcrit ↦ ?_⟩
  obtain ⟨r₀, hr₀, hbound⟩ := hcoord k x y hcrit
  refine ⟨r₀, hr₀, fun Δx Δy hΔ ↦ ?_⟩
  have hcs : (∑ i : Fin n, (Δx i ^ 2 + Δy i ^ 2)) ^ 2 ≤
      m * ∑ i : Fin n, (Δx i ^ 2 + Δy i ^ 2) ^ 2 := by
    have h1 := sum_sq_le_card_mul_sum_sq fun i : Fin n ↦ Δx i ^ 2 + Δy i ^ 2
    have hn_le : (n : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast le_max_left n 1
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, (Δx i ^ 2 + Δy i ^ 2) ^ 2 :=
      sum_nonneg fun i _ ↦ sq_nonneg _
    nlinarith
  have hstep1 : (C₀ / m) * (∑ i : Fin n, (Δx i ^ 2 + Δy i ^ 2)) ^ 2 ≤
      C₀ * ∑ i : Fin n, (Δx i ^ 2 + Δy i ^ 2) ^ 2 := by
    calc (C₀ / m) * (∑ i : Fin n, (Δx i ^ 2 + Δy i ^ 2)) ^ 2
        ≤ (C₀ / m) * (m * ∑ i : Fin n, (Δx i ^ 2 + Δy i ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (div_nonneg hC₀.le hm_pos.le)
      _ = C₀ * ∑ i : Fin n, (Δx i ^ 2 + Δy i ^ 2) ^ 2 := by field_simp [hm_pos.ne']
  exact hstep1.trans (hbound Δx Δy hΔ)

end Papers.arxiv_2509_21604
