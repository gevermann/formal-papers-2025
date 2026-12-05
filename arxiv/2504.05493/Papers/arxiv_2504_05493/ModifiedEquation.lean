module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amine Othmane, Kathrin Flaßkamp, "Neural
   network-enhanced integrators for simulating ordinary differential equations",
   arXiv:2504.05493v2, https://arxiv.org/abs/2504.05493v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05493.ProblemSetup

import Mathlib.Analysis.ODE.Gronwall

/-!
# Backward Error Analysis and Modified Differential Equations

Formalizes Proposition 2 (`\label{prop:BEA_Enhanced}`) from Section 3.4 of Othmane and Flaßkamp
(`arXiv:2504.05493`), including:
- `paperModifiedEquation_counterexample`: a compiling counterexample showing that the `h ^ (p + 1)`
  exponent in Eq. `\eqref{eq:modified_equation}` (`paperModifiedRHS`) fails to achieve
  `O(h ^ (p + 2))` agreement on `dx/dt = x` with Forward Euler (`p = 1`);
- `modifiedRHS`, `secondOrderModifiedRHS`, `modifiedFlow`, and `secondOrderModifiedFlow`: the
  repaired modified differential equations with exponents `h ^ p` and `h ^ (p + 1) • f_next`;
- `modifiedFlow_error_bound` and `secondOrderModifiedFlow_error_bound`: `O(h ^ (p + 2))` agreement
  of the enhanced one-step integrator with the repaired modified flows;
- `secondOrderModifiedFlow_order_p_add_three`: `O(h ^ (p + 3))` agreement when `1 ≤ p` and
  `f_next y = δ_next y - (1 / 2) • (Df(y)(δ(y) + N(y)) + D(δ + N)(y)(f(y)))`.
-/

namespace Papers.arxiv_2504_05493

open scoped NNReal

@[expose] public section

/-! ### Modified Vector Fields and Exact Flows -/

section ModifiedFlows

/-- Paper's stated modified right-hand side `f(x) + h ^ (p + 1) • (δ(x) + N(x))` from
Eq. `\eqref{eq:modified_equation}`. -/
def paperModifiedRHS {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f δ N : E → E) (p : ℕ) (h : ℝ) (x : E) : E :=
  f x + h ^ (p + 1) • (δ x + N x)

/-- Definitional unfolding of `paperModifiedRHS`. -/
lemma paperModifiedRHS_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f δ N : E → E) (p : ℕ) (h : ℝ) :
    paperModifiedRHS f δ N p h = fun x ↦ f x + h ^ (p + 1) • (δ x + N x) := rfl

/-- Evaluation formula for `paperModifiedRHS`. -/
@[simp, grind =]
lemma paperModifiedRHS_apply {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f δ N : E → E) (p : ℕ) (h : ℝ) (x : E) :
    paperModifiedRHS f δ N p h x = f x + h ^ (p + 1) • (δ x + N x) := rfl

/-- Repaired first-order modified right-hand side `f(x) + h ^ p • (δ(x) + N(x))`. -/
def modifiedRHS {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f δ N : E → E) (p : ℕ) (h : ℝ) (x : E) : E :=
  f x + h ^ p • (δ x + N x)

/-- Definitional unfolding of `modifiedRHS`. -/
lemma modifiedRHS_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f δ N : E → E) (p : ℕ) (h : ℝ) :
    modifiedRHS f δ N p h = fun x ↦ f x + h ^ p • (δ x + N x) := rfl

/-- Evaluation formula for `modifiedRHS`. -/
@[simp, grind =]
lemma modifiedRHS_apply {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f δ N : E → E) (p : ℕ) (h : ℝ) (x : E) :
    modifiedRHS f δ N p h x = f x + h ^ p • (δ x + N x) := rfl

/-- Repaired second-order modified right-hand side
`f(x) + h ^ p • (δ(x) + N(x)) + h ^ (p + 1) • f_next(x)`. -/
def secondOrderModifiedRHS {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f δ N f_next : E → E) (p : ℕ) (h : ℝ) (x : E) : E :=
  f x + h ^ p • (δ x + N x) + h ^ (p + 1) • f_next x

/-- Definitional unfolding of `secondOrderModifiedRHS`. -/
lemma secondOrderModifiedRHS_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f δ N f_next : E → E) (p : ℕ) (h : ℝ) :
    secondOrderModifiedRHS f δ N f_next p h =
      fun x ↦ f x + h ^ p • (δ x + N x) + h ^ (p + 1) • f_next x := rfl

/-- Evaluation formula for `secondOrderModifiedRHS`. -/
@[simp, grind =]
lemma secondOrderModifiedRHS_apply {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f δ N f_next : E → E) (p : ℕ) (h : ℝ) (x : E) :
    secondOrderModifiedRHS f δ N f_next p h x =
      f x + h ^ p • (δ x + N x) + h ^ (p + 1) • f_next x := rfl

/-- Global Lipschitz continuity of `modifiedRHS f δ N p h`. -/
theorem lipschitzWith_modifiedRHS {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f δ N : E → E) {K_f K_g : ℝ≥0}
    (hf : LipschitzWith K_f f) (hg : LipschitzWith K_g (fun x ↦ δ x + N x))
    (p : ℕ) (h : ℝ) :
    LipschitzWith (K_f + ‖h‖₊ ^ p * K_g) (modifiedRHS f δ N p h) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  simp only [dist_eq_norm, modifiedRHS_apply, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow,
    coe_nnNorm]
  have hsplit : (f u + h ^ p • (δ u + N u)) - (f v + h ^ p • (δ v + N v)) =
      (f u - f v) + h ^ p • ((δ u + N u) - (δ v + N v)) := by
    rw [smul_sub]
    abel
  have hnorm := hsplit ▸ norm_add_le (f u - f v) (h ^ p • ((δ u + N u) - (δ v + N v)))
  rw [norm_smul, norm_pow] at hnorm
  have hfu : ‖f u - f v‖ ≤ (K_f : ℝ) * ‖u - v‖ := by
    simpa [dist_eq_norm] using hf.dist_le_mul u v
  have hgu : ‖(δ u + N u) - (δ v + N v)‖ ≤ (K_g : ℝ) * ‖u - v‖ := by
    simpa [dist_eq_norm] using hg.dist_le_mul u v
  have hmul : ‖h‖ ^ p * ‖(δ u + N u) - (δ v + N v)‖ ≤ ‖h‖ ^ p * ((K_g : ℝ) * ‖u - v‖) :=
    mul_le_mul_of_nonneg_left hgu (pow_nonneg (norm_nonneg h) p)
  linarith

/-- Global Lipschitz continuity of `secondOrderModifiedRHS f δ N f_next p h`. -/
theorem lipschitzWith_secondOrderModifiedRHS {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f δ N f_next : E → E) {K_f K_g K_next : ℝ≥0}
    (hf : LipschitzWith K_f f) (hg : LipschitzWith K_g (fun x ↦ δ x + N x))
    (hf_next : LipschitzWith K_next f_next) (p : ℕ) (h : ℝ) :
    LipschitzWith (K_f + ‖h‖₊ ^ p * K_g + ‖h‖₊ ^ (p + 1) * K_next)
      (secondOrderModifiedRHS f δ N f_next p h) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  have h1 := (lipschitzWith_modifiedRHS f δ N hf hg p h).dist_le_mul u v
  simp only [dist_eq_norm, secondOrderModifiedRHS_apply, modifiedRHS_apply, NNReal.coe_add,
    NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm] at h1 ⊢
  have hsplit : (f u + h ^ p • (δ u + N u) + h ^ (p + 1) • f_next u) -
      (f v + h ^ p • (δ v + N v) + h ^ (p + 1) • f_next v) =
      ((f u + h ^ p • (δ u + N u)) - (f v + h ^ p • (δ v + N v))) +
        h ^ (p + 1) • (f_next u - f_next v) := by
    rw [smul_sub]
    abel
  have hnorm := hsplit ▸ norm_add_le
    ((f u + h ^ p • (δ u + N u)) - (f v + h ^ p • (δ v + N v)))
    (h ^ (p + 1) • (f_next u - f_next v))
  rw [norm_smul, norm_pow] at hnorm
  have hnu : ‖f_next u - f_next v‖ ≤ (K_next : ℝ) * ‖u - v‖ := by
    simpa [dist_eq_norm] using hf_next.dist_le_mul u v
  have hmul : ‖h‖ ^ (p + 1) * ‖f_next u - f_next v‖ ≤
      ‖h‖ ^ (p + 1) * ((K_next : ℝ) * ‖u - v‖) :=
    mul_le_mul_of_nonneg_left hnu (pow_nonneg (norm_nonneg h) (p + 1))
  linarith

/-- Exact solution flow of `dx̃/dt = modifiedRHS f δ N p h x̃`. -/
noncomputable def modifiedFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f δ N : E → E) (p : ℕ) {K_f K_g : ℝ≥0}
    (hf : LipschitzWith K_f f) (hg : LipschitzWith K_g (fun x ↦ δ x + N x))
    (h t : ℝ) (x₀ : E) : E :=
  TauCeti.flowOfLipschitz (modifiedRHS f δ N p h)
    (lipschitzWith_modifiedRHS f δ N hf hg p h) t x₀

/-- Definitional unfolding of `modifiedFlow`. -/
lemma modifiedFlow_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f δ N : E → E) (p : ℕ) {K_f K_g : ℝ≥0}
    (hf : LipschitzWith K_f f) (hg : LipschitzWith K_g (fun x ↦ δ x + N x)) (h : ℝ) :
    modifiedFlow f δ N p hf hg h =
      fun t x₀ ↦ TauCeti.flowOfLipschitz (modifiedRHS f δ N p h)
        (lipschitzWith_modifiedRHS f δ N hf hg p h) t x₀ := rfl

/-- Evaluation formula for `modifiedFlow`. -/
@[simp, grind =]
lemma modifiedFlow_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f δ N : E → E) (p : ℕ) {K_f K_g : ℝ≥0}
    (hf : LipschitzWith K_f f) (hg : LipschitzWith K_g (fun x ↦ δ x + N x))
    (h t : ℝ) (x₀ : E) :
    modifiedFlow f δ N p hf hg h t x₀ =
      TauCeti.flowOfLipschitz (modifiedRHS f δ N p h)
        (lipschitzWith_modifiedRHS f δ N hf hg p h) t x₀ := rfl

/-- At `t = 0`, `modifiedFlow f δ N p hf hg h 0 x₀` equals `x₀`. -/
theorem modifiedFlow_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f δ N : E → E) (p : ℕ) {K_f K_g : ℝ≥0}
    (hf : LipschitzWith K_f f) (hg : LipschitzWith K_g (fun x ↦ δ x + N x))
    (h : ℝ) (x₀ : E) :
    modifiedFlow f δ N p hf hg h 0 x₀ = x₀ :=
  Flow.map_zero_apply _ x₀

/-- Orbits of `modifiedFlow` satisfy `dx̃/dt = modifiedRHS f δ N p h x̃`. -/
theorem hasDerivAt_modifiedFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f δ N : E → E) (p : ℕ) {K_f K_g : ℝ≥0}
    (hf : LipschitzWith K_f f) (hg : LipschitzWith K_g (fun x ↦ δ x + N x))
    (h : ℝ) (x₀ : E) (t : ℝ) :
    HasDerivAt (fun s ↦ modifiedFlow f δ N p hf hg h s x₀)
      (modifiedRHS f δ N p h (modifiedFlow f δ N p hf hg h t x₀)) t :=
  TauCeti.hasDerivAt_flowOfLipschitz (lipschitzWith_modifiedRHS f δ N hf hg p h) x₀ t

/-- Exact solution flow of `dx̃/dt = secondOrderModifiedRHS f δ N f_next p h x̃`. -/
noncomputable def secondOrderModifiedFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f δ N f_next : E → E) (p : ℕ) {K_f K_g K_next : ℝ≥0}
    (hf : LipschitzWith K_f f) (hg : LipschitzWith K_g (fun x ↦ δ x + N x))
    (hf_next : LipschitzWith K_next f_next) (h t : ℝ) (x₀ : E) : E :=
  TauCeti.flowOfLipschitz (secondOrderModifiedRHS f δ N f_next p h)
    (lipschitzWith_secondOrderModifiedRHS f δ N f_next hf hg hf_next p h) t x₀

/-- Definitional unfolding of `secondOrderModifiedFlow`. -/
lemma secondOrderModifiedFlow_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f δ N f_next : E → E) (p : ℕ) {K_f K_g K_next : ℝ≥0}
    (hf : LipschitzWith K_f f) (hg : LipschitzWith K_g (fun x ↦ δ x + N x))
    (hf_next : LipschitzWith K_next f_next) (h : ℝ) :
    secondOrderModifiedFlow f δ N f_next p hf hg hf_next h =
      fun t x₀ ↦ TauCeti.flowOfLipschitz (secondOrderModifiedRHS f δ N f_next p h)
        (lipschitzWith_secondOrderModifiedRHS f δ N f_next hf hg hf_next p h) t x₀ := rfl

/-- Evaluation formula for `secondOrderModifiedFlow`. -/
@[simp, grind =]
lemma secondOrderModifiedFlow_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f δ N f_next : E → E) (p : ℕ) {K_f K_g K_next : ℝ≥0}
    (hf : LipschitzWith K_f f) (hg : LipschitzWith K_g (fun x ↦ δ x + N x))
    (hf_next : LipschitzWith K_next f_next) (h t : ℝ) (x₀ : E) :
    secondOrderModifiedFlow f δ N f_next p hf hg hf_next h t x₀ =
      TauCeti.flowOfLipschitz (secondOrderModifiedRHS f δ N f_next p h)
        (lipschitzWith_secondOrderModifiedRHS f δ N f_next hf hg hf_next p h) t x₀ := rfl

/-- At `t = 0`, `secondOrderModifiedFlow f δ N f_next p hf hg hf_next h 0 x₀` equals `x₀`. -/
theorem secondOrderModifiedFlow_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f δ N f_next : E → E) (p : ℕ) {K_f K_g K_next : ℝ≥0}
    (hf : LipschitzWith K_f f) (hg : LipschitzWith K_g (fun x ↦ δ x + N x))
    (hf_next : LipschitzWith K_next f_next) (h : ℝ) (x₀ : E) :
    secondOrderModifiedFlow f δ N f_next p hf hg hf_next h 0 x₀ = x₀ :=
  Flow.map_zero_apply _ x₀

/-- Orbits of `secondOrderModifiedFlow` satisfy
`dx̃/dt = secondOrderModifiedRHS f δ N f_next p h x̃`. -/
theorem hasDerivAt_secondOrderModifiedFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f δ N f_next : E → E) (p : ℕ) {K_f K_g K_next : ℝ≥0}
    (hf : LipschitzWith K_f f) (hg : LipschitzWith K_g (fun x ↦ δ x + N x))
    (hf_next : LipschitzWith K_next f_next) (h : ℝ) (x₀ : E) (t : ℝ) :
    HasDerivAt (fun s ↦ secondOrderModifiedFlow f δ N f_next p hf hg hf_next h s x₀)
      (secondOrderModifiedRHS f δ N f_next p h
        (secondOrderModifiedFlow f δ N f_next p hf hg hf_next h t x₀)) t :=
  TauCeti.hasDerivAt_flowOfLipschitz
    (lipschitzWith_secondOrderModifiedRHS f δ N f_next hf hg hf_next p h) x₀ t

end ModifiedFlows

/-! ### Counterexample to Eq. `\eqref{eq:modified_equation}` -/

section Counterexample

private lemma euler_scalar_local_expansion (x : ℝ)
    {h : ℝ} (hh : h ∈ Set.Ioc (0 : ℝ) 1) :
    |(1 + h) * x - (Real.exp h * x + h ^ 2 * (-(1 / 2) * x))| ≤
      (1 / 3) * |x| * h ^ 3 := by
  have habs_h : |h| ≤ 1 := abs_le.mpr ⟨by linarith [hh.1], hh.2⟩
  have hexp := Real.exp_bound habs_h (n := 3) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 3, h ^ m / (m.factorial : ℝ) = 1 + h + h ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum, abs_of_pos hh.1] at hexp
  norm_num at hexp
  have hexp' : |Real.exp h - (1 + h + h ^ 2 / 2)| ≤ (1 / 3) * h ^ 3 := by
    have hpow : 0 ≤ h ^ 3 := pow_nonneg hh.1.le 3
    linarith
  have hfac : (1 + h) * x - (Real.exp h * x + h ^ 2 * (-(1 / 2) * x)) =
      -(Real.exp h - (1 + h + h ^ 2 / 2)) * x := by ring
  rw [hfac, abs_mul, abs_neg]
  calc
    |Real.exp h - (1 + h + h ^ 2 / 2)| * |x|
        ≤ ((1 / 3) * h ^ 3) * |x| := mul_le_mul_of_nonneg_right hexp' (abs_nonneg x)
    _ = (1 / 3) * |x| * h ^ 3 := by ring

private lemma paperModified_scalar_quad_lower (c : ℝ) {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    (hc : c ≤ 1 / 2 - h / 3 - h ^ 2 / 2 - h ^ 3 / 4) :
    (1 + h) + c * h ^ 2 ≤ Real.exp ((1 - h ^ 2 / 2) * h) := by
  set u : ℝ := (1 - h ^ 2 / 2) * h
  have hu_nn : 0 ≤ u := by
    have hh2 : h ^ 2 ≤ 1 / 4 := by nlinarith
    exact mul_nonneg (by linarith) hh0.le
  have hexp := Real.sum_le_exp_of_nonneg hu_nn 4
  have hsum : ∑ i ∈ Finset.range 4, u ^ i / (i.factorial : ℝ) =
      1 + u + u ^ 2 / 2 + u ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hexp
  have hpoly : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 -
      ((1 + h) + h ^ 2 * (1 / 2 - h / 3 - h ^ 2 / 2 - h ^ 3 / 4)) =
      h ^ 6 * (1 / 8 + h / 8 - h ^ 3 / 48) := by
    simp only [u]
    ring
  have htail : 0 ≤ h ^ 6 * (1 / 8 + h / 8 - h ^ 3 / 48) := by
    have hh2 : h ^ 2 ≤ 1 / 4 := by nlinarith
    have hh3 : h ^ 3 ≤ 1 / 8 := by nlinarith
    exact mul_nonneg (pow_nonneg hh0.le 6) (by linarith)
  have hmul : c * h ^ 2 ≤ h ^ 2 * (1 / 2 - h / 3 - h ^ 2 / 2 - h ^ 3 / 4) := by
    rw [mul_comm c (h ^ 2)]
    exact mul_le_mul_of_nonneg_left hc (sq_nonneg h)
  linarith

/-- Compiling counterexample to Eq. `\eqref{eq:modified_equation}` (`main.tex:483`):
on the scalar ODE `dx/dt = x` with Forward Euler (`p = 1`, `δ(x) = -x/2`) and `N = 0`,
the enhanced step `Φ_h(1) = 1 + h` deviates from the exact solution
`x̃_h(t) = exp((1 - h^2 / 2) * t)` of `dx̃/dt = paperModifiedRHS id δ 0 1 h x̃` (`x̃_h(0) = 1`)
by at least `(1 / 4) * h ^ 2` on `(0, 1/3]` and `(1 / 8) * h ^ 2` on `(0, 1/2]`
(note at `h = 1/2`, `exp(7/16) - 3/2 < 1/16`), refuting `O(h ^ (1 + 2))` agreement. -/
theorem paperModifiedEquation_counterexample :
    let f : ℝ → ℝ := id
    let ν : ℝ → ℝ → ℝ := fun t x ↦ Real.exp t * x
    let η : ℝ → ℝ → ℝ := fun h x ↦ (1 + h) * x
    let δ : ℝ → ℝ := fun x ↦ -(1 / 2) * x
    let N : ℝ → ℝ := 0
    let Φ : ℝ → ℝ → ℝ := fun h x ↦ η h x + h ^ (1 + 1) • N x
    let xTilde : ℝ → ℝ → ℝ := fun h t ↦ Real.exp ((1 - h ^ 2 / 2) * t)
    (∀ x t : ℝ, HasDerivAt (fun s ↦ ν s x) (f (ν t x)) t) ∧
    (∀ x : ℝ, ν 0 x = x) ∧
    (∀ x : ℝ, ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      |η h x - (ν h x + h ^ 2 * δ x)| ≤ (1 / 3) * |x| * h ^ 3) ∧
    (∀ h t : ℝ, HasDerivAt (xTilde h) (paperModifiedRHS f δ N 1 h (xTilde h t)) t) ∧
    (∀ h : ℝ, xTilde h 0 = 1) ∧
    (∀ h ∈ Set.Ioc (0 : ℝ) (1 / 3), (1 / 4 : ℝ) * h ^ 2 ≤ |Φ h 1 - xTilde h h|) ∧
    (∀ h ∈ Set.Ioc (0 : ℝ) (1 / 2), (1 / 8 : ℝ) * h ^ 2 ≤ |Φ h 1 - xTilde h h|) ∧
    (¬ ∃ C ≥ 0, ∃ h₀ > 0, ∀ h ∈ Set.Ioc (0 : ℝ) h₀, |Φ h 1 - xTilde h h| ≤ C * h ^ 3) := by
  intro f ν η δ N Φ xTilde
  have h13 : ∀ h ∈ Set.Ioc (0 : ℝ) (1 / 3), (1 / 4 : ℝ) * h ^ 2 ≤ |Φ h 1 - xTilde h h| := by
    intro h hh
    have hh2 : h ^ 2 ≤ 1 / 9 := by nlinarith [hh.1, hh.2]
    have hh3 : h ^ 3 ≤ 1 / 27 := by nlinarith [hh.1, hh.2, hh2]
    have hquad := paperModified_scalar_quad_lower (1 / 4) hh.1 (hh.2.trans (by norm_num))
      (by linarith [hh.2, hh2, hh3])
    have hΦ : Φ h 1 = 1 + h := by simp [Φ, η, N]
    rw [hΦ, abs_sub_comm, abs_of_nonneg (by dsimp only [xTilde]; linarith [sq_nonneg h])]
    dsimp only [xTilde]
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, h13, ?_, ?_⟩
  · intro x t
    simpa [f, ν] using (Real.hasDerivAt_exp t).mul_const x
  · intro x
    simp [ν]
  · exact euler_scalar_local_expansion
  · intro h t
    have hlin : HasDerivAt (fun s : ℝ ↦ (1 - h ^ 2 / 2) * s) (1 - h ^ 2 / 2) t := by
      simpa using (hasDerivAt_id t).const_mul (1 - h ^ 2 / 2)
    have hexp := (Real.hasDerivAt_exp ((1 - h ^ 2 / 2) * t)).comp t hlin
    refine hexp.congr_deriv ?_
    simp only [paperModifiedRHS_apply, f, δ, N, Pi.zero_apply, add_zero, smul_eq_mul,
      id_eq, xTilde]
    ring
  · intro h
    simp [xTilde]
  · intro h hh
    have hh2 : h ^ 2 ≤ 1 / 4 := by nlinarith [hh.1, hh.2]
    have hh3 : h ^ 3 ≤ 1 / 8 := by nlinarith [hh.1, hh.2, hh2]
    have hquad := paperModified_scalar_quad_lower (1 / 8) hh.1 hh.2
      (by linarith [hh.2, hh2, hh3])
    have hΦ : Φ h 1 = 1 + h := by simp [Φ, η, N]
    rw [hΦ, abs_sub_comm, abs_of_nonneg (by dsimp only [xTilde]; linarith [sq_nonneg h])]
    dsimp only [xTilde]
    linarith
  · rintro ⟨C, hC, h₀, hh₀, hbound⟩
    set h : ℝ := min (1 / 3) (min h₀ (1 / (8 * (C + 1))))
    have hpos1 : (0 : ℝ) < 1 / (8 * (C + 1)) := by positivity
    have hh_pos : 0 < h := lt_min (by norm_num) (lt_min hh₀ hpos1)
    have hh_13 : h ≤ 1 / 3 := min_le_left _ _
    have hh_h0 : h ≤ h₀ := (min_le_right _ _).trans (min_le_left _ _)
    have hh_C : h ≤ 1 / (8 * (C + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hquad := h13 h ⟨hh_pos, hh_13⟩
    have hup := hbound h ⟨hh_pos, hh_h0⟩
    have hCh : C * h < 1 / 4 := by
      have h1 : (C + 1) * h ≤ 1 / 8 := by
        calc
          (C + 1) * h ≤ (C + 1) * (1 / (8 * (C + 1))) :=
            mul_le_mul_of_nonneg_left hh_C (by linarith)
          _ = 1 / 8 := by field_simp
      linarith
    have hCh3 : C * h ^ 3 < (1 / 4 : ℝ) * h ^ 2 := by
      calc
        C * h ^ 3 = (C * h) * h ^ 2 := by ring
        _ < (1 / 4 : ℝ) * h ^ 2 := mul_lt_mul_of_pos_right hCh (sq_pos_of_pos hh_pos)
    linarith

end Counterexample

/-! ### Grönwall, Integral, and Taylor Helpers -/

section GronwallAndTaylorHelpers

private lemma norm_sub_of_lipschitz {E : Type*} [NormedAddCommGroup E]
    {φ : E → E} {K : ℝ≥0} (hφ : LipschitzWith K φ) (u v : E) :
    ‖φ u - φ v‖ ≤ (K : ℝ) * ‖u - v‖ := by
  simpa only [dist_eq_norm] using hφ.dist_le_mul u v

private lemma norm_le_of_lipschitz_at {E : Type*} [NormedAddCommGroup E]
    {φ : E → E} {K : ℝ≥0} (hφ : LipschitzWith K φ) {x y : E} {R : ℝ} (hxy : ‖y - x‖ ≤ R) :
    ‖φ y‖ ≤ ‖φ x‖ + (K : ℝ) * R := by
  have h1 := norm_add_le (φ y - φ x) (φ x)
  rw [sub_add_cancel] at h1
  linarith [norm_sub_of_lipschitz hφ y x, mul_le_mul_of_nonneg_left hxy K.coe_nonneg]

private lemma norm_integral_zero_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {b C : ℝ} (hb : 0 ≤ b) (hf : ∀ t ∈ Set.Ioc 0 b, ‖f t‖ ≤ C) :
    ‖∫ t in (0 : ℝ)..b, f t‖ ≤ C * b := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := b)
    (fun t ht ↦ hf t (Set.uIoc_of_le hb ▸ ht))
  rwa [sub_zero, abs_of_nonneg hb] at hi

private lemma integral_zero_const_mul_id_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (c h : ℝ) (v : E) :
    (∫ τ in (0 : ℝ)..h, (c * τ) • v) = (1 / 2 : ℝ) • (c * h ^ 2) • v := by
  rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul,
    integral_id, zero_pow two_ne_zero, sub_zero, smul_smul]
  congr 1
  ring

private lemma gronwallBound_zero_le {K ε x : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hx0 : 0 ≤ x) (hxK : K * x ≤ 1) :
    gronwallBound 0 K ε x ≤ 2 * ε * x := by
  by_cases hK0 : K = 0
  · simp only [gronwallBound, hK0, ↓reduceIte, zero_add]
    linarith [mul_nonneg hε hx0]
  · simp only [gronwallBound, hK0, ↓reduceIte, zero_mul, zero_add]
    have hKx_nn : 0 ≤ K * x := mul_nonneg hK hx0
    have hexp : Real.exp (K * x) - 1 ≤ 2 * (K * x) := by
      have hb := Real.exp_bound (x := K * x) (abs_le.mpr ⟨by linarith, hxK⟩) (n := 1) one_pos
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, pow_one, Nat.factorial_one, mul_one,
        abs_of_nonneg hKx_nn] at hb
      norm_num at hb
      linarith [(abs_le.mp hb).2]
    calc
      ε / K * (Real.exp (K * x) - 1)
          ≤ ε / K * (2 * (K * x)) := mul_le_mul_of_nonneg_left hexp (div_nonneg hε hK)
      _ = 2 * ε * x := by field_simp

private lemma norm_sub_flowOfLipschitz_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {w : E → E} {K : ℝ≥0} (hw : LipschitzWith K w)
    {γ γ' : ℝ → E} (x : E) {h ε : ℝ} (hε : 0 ≤ ε) (hKh : (K : ℝ) * h ≤ 1)
    (hγ0 : γ 0 = x) (hγ : ∀ t, HasDerivAt γ (γ' t) t)
    (hbound : ∀ t ∈ Set.Ico 0 h, ‖γ' t - w (γ t)‖ ≤ ε)
    {t : ℝ} (ht : t ∈ Set.Icc 0 h) :
    ‖γ t - TauCeti.flowOfLipschitz w hw t x‖ ≤ 2 * ε * t := by
  have hγ_cont : ContinuousOn γ (Set.Icc 0 h) :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hγ s).continuousAt).continuousOn
  have hflow_cont : ContinuousOn (fun s ↦ TauCeti.flowOfLipschitz w hw s x) (Set.Icc 0 h) :=
    (TauCeti.isIntegralCurve_flowOfLipschitz hw x).continuous.continuousOn
  have hdist := dist_le_of_approx_trajectories_ODE (v := fun _ z ↦ w z)
    (εf := ε) (εg := 0) (δ := 0)
    (fun _ ↦ hw) hγ_cont (fun s _ ↦ (hγ s).hasDerivWithinAt)
    (fun s hs ↦ by simpa [dist_eq_norm] using hbound s hs)
    hflow_cont (fun s _ ↦ (TauCeti.hasDerivAt_flowOfLipschitz hw x s).hasDerivWithinAt)
    (fun s _ ↦ by simp) (by simp [hγ0]) t ht
  rw [dist_eq_norm, add_zero, sub_zero] at hdist
  have hKt : (K : ℝ) * t ≤ 1 :=
    (mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg).trans hKh
  exact hdist.trans (gronwallBound_zero_le K.coe_nonneg hε ht.1 hKt)

private lemma norm_flowOfLipschitz_sub_self_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {w : E → E} {K : ℝ≥0} (hw : LipschitzWith K w)
    (x : E) {h : ℝ} (hKh : (K : ℝ) * h ≤ 1)
    {t : ℝ} (ht : t ∈ Set.Icc 0 h) :
    ‖TauCeti.flowOfLipschitz w hw t x - x‖ ≤ 2 * ‖w x‖ * t := by
  rw [norm_sub_rev]
  exact norm_sub_flowOfLipschitz_le hw x (norm_nonneg (w x)) hKh rfl
    (fun s ↦ hasDerivAt_const s x) (fun _ _ ↦ by simp) ht

private lemma norm_flowOfLipschitz_sub_flowOfLipschitz_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {v w : E → E} {K_v K_w : ℝ≥0} (hv : LipschitzWith K_v v) (hw : LipschitzWith K_w w)
    (x : E) {h ε : ℝ} (hε : 0 ≤ ε) (hKh : (K_w : ℝ) * h ≤ 1)
    (hbound : ∀ t ∈ Set.Icc 0 h,
      ‖v (TauCeti.flowOfLipschitz v hv t x) - w (TauCeti.flowOfLipschitz v hv t x)‖ ≤ ε)
    {t : ℝ} (ht : t ∈ Set.Icc 0 h) :
    ‖TauCeti.flowOfLipschitz v hv t x - TauCeti.flowOfLipschitz w hw t x‖ ≤ 2 * ε * t :=
  norm_sub_flowOfLipschitz_le hw x hε hKh (Flow.map_zero_apply _ x)
    (TauCeti.hasDerivAt_flowOfLipschitz hv x)
    (fun s hs ↦ hbound s (Set.Ico_subset_Icc_self hs)) ht

private lemma norm_sub_fderiv_le_of_lipschitz {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → E} (hφ : Differentiable ℝ φ) {L : ℝ}
    (hL : ∀ u v : E, ‖fderiv ℝ φ u - fderiv ℝ φ v‖ ≤ L * ‖u - v‖)
    (u v : E) :
    ‖φ v - φ u - fderiv ℝ φ u (v - u)‖ ≤ L * ‖v - u‖ ^ 2 := by
  by_cases huv : v = u
  · subst huv
    simp
  have hvu_pos : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
  have hL_nn : 0 ≤ L :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hL v u)) hvu_pos
  let ψ : E → E := fun y ↦ φ y - fderiv ℝ φ u y
  have hψ_deriv : ∀ y ∈ segment ℝ u v,
      HasFDerivWithinAt ψ (fderiv ℝ φ y - fderiv ℝ φ u) (segment ℝ u v) y :=
    fun y _ ↦ ((hφ y).hasFDerivAt.sub (fderiv ℝ φ u).hasFDerivAt).hasFDerivWithinAt
  have hψ_bound : ∀ y ∈ segment ℝ u v, ‖fderiv ℝ φ y - fderiv ℝ φ u‖ ≤ L * ‖v - u‖ := by
    intro y hy
    rw [segment_eq_image'] at hy
    rcases hy with ⟨θ, hθ, rfl⟩
    have hyu : (u + θ • (v - u)) - u = θ • (v - u) := by abel
    have hnorm_yu : ‖(u + θ • (v - u)) - u‖ ≤ ‖v - u‖ := by
      rw [hyu, norm_smul, Real.norm_of_nonneg hθ.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hθ.2
    exact (hL _ u).trans (mul_le_mul_of_nonneg_left hnorm_yu hL_nn)
  have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    hψ_deriv hψ_bound (convex_segment u v) (left_mem_segment ℝ u v) (right_mem_segment ℝ u v)
  have hsub : ψ v - ψ u = φ v - φ u - fderiv ℝ φ u (v - u) := by
    simp only [ψ, ContinuousLinearMap.map_sub]
    abel
  rw [hsub] at hmv
  exact hmv.trans_eq (by ring)

end GronwallAndTaylorHelpers

/-! ### Repaired Backward Error Analysis (Proposition 2, `\label{prop:BEA_Enhanced}`) -/

section RepairedBackwardErrorAnalysis

/-- First-order repaired backward error analysis: in any real Banach space `E`, if `f` is
`K_f`-Lipschitz, `g = δ + N` is `K_g`-Lipschitz, and the base integrator `η` satisfies
`‖η_h(x) - (ν_h(x) + h ^ (p + 1) • δ(x))‖ ≤ C_η * h ^ (p + 2)` on `(0, h₁]`, then the enhanced
step `η_h(x) + h ^ (p + 1) • N(x)` matches `modifiedFlow f δ N p hf hg h h x` to order
`O(h ^ (p + 2))`. -/
theorem modifiedFlow_error_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f δ N : E → E) (η : ℝ → E → E) (p : ℕ)
    {K_f K_g : ℝ≥0} {h₁ C_η : ℝ} (hh₁ : 0 < h₁)
    (hf : LipschitzWith K_f f) (hg : LipschitzWith K_g (fun z ↦ δ z + N z))
    (x : E)
    (hη : ∀ h ∈ Set.Ioc 0 h₁,
      ‖η h x - (TauCeti.flowOfLipschitz f hf h x + h ^ (p + 1) • δ x)‖ ≤ C_η * h ^ (p + 2)) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ h ∈ Set.Ioc 0 h₀,
      ‖(η h x + h ^ (p + 1) • N x) - modifiedFlow f δ N p hf hg h h x‖ ≤ C * h ^ (p + 2) := by
  let g : E → E := fun z ↦ δ z + N z
  let M_g : ℝ := ‖g x‖ + 2 * (K_g : ℝ) * ‖f x‖
  let C_flow : ℝ := 2 * (K_f : ℝ) * M_g + 2 * (K_g : ℝ) * (‖f x‖ + ‖g x‖)
  refine ⟨max C_η 0 + C_flow, by positivity,
    min h₁ (min 1 (1 / ((K_f : ℝ) + (K_g : ℝ) + 1))),
    lt_min hh₁ (lt_min one_pos (by positivity)), fun h hh ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  have hh_h1 : h ≤ h₁ := hh.2.trans (min_le_left _ _)
  have hh_one : h ≤ 1 := hh.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh_K : h ≤ 1 / ((K_f : ℝ) + (K_g : ℝ) + 1) :=
    hh.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hhp_le : h ^ p ≤ 1 := pow_le_one₀ hh_pos.le hh_one
  have hK_sum : ((K_f : ℝ) + (K_g : ℝ) + 1) * h ≤ 1 := by
    calc
      ((K_f : ℝ) + (K_g : ℝ) + 1) * h
          ≤ ((K_f : ℝ) + (K_g : ℝ) + 1) * (1 / ((K_f : ℝ) + (K_g : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hh_K (by positivity)
      _ = 1 := by field_simp
  have hKf_h : (K_f : ℝ) * h ≤ 1 := by nlinarith [K_g.coe_nonneg]
  let w : E → E := modifiedRHS f δ N p h
  let hw := lipschitzWith_modifiedRHS f δ N hf hg p h
  have hKw_h : ((K_f + ‖h‖₊ ^ p * K_g : ℝ≥0) : ℝ) * h ≤ 1 := by
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm,
      Real.norm_of_nonneg hh_pos.le]
    have h2 : (K_f : ℝ) + h ^ p * (K_g : ℝ) ≤ (K_f : ℝ) + (K_g : ℝ) + 1 := by
      nlinarith [mul_le_of_le_one_left K_g.coe_nonneg hhp_le]
    exact (mul_le_mul_of_nonneg_right h2 hh_pos.le).trans hK_sum
  let ν : ℝ → E := fun t ↦ TauCeti.flowOfLipschitz f hf t x
  let xTilde : ℝ → E := fun t ↦ modifiedFlow f δ N p hf hg h t x
  have hν_x : ∀ t ∈ Set.Icc 0 h, ‖ν t - x‖ ≤ 2 * ‖f x‖ := fun t ht ↦
    (norm_flowOfLipschitz_sub_self_le hf x hKf_h ht).trans
      ((mul_le_mul_of_nonneg_left (ht.2.trans hh_one)
        (mul_nonneg zero_le_two (norm_nonneg (f x)))).trans_eq (mul_one _))
  have hg_ν : ∀ t ∈ Set.Icc 0 h, ‖g (ν t)‖ ≤ M_g := fun t ht ↦
    (norm_le_of_lipschitz_at hg (hν_x t ht)).trans_eq (by ring)
  have hν_xTilde : ∀ t ∈ Set.Icc 0 h, ‖ν t - xTilde t‖ ≤ 2 * M_g * h ^ (p + 1) := by
    intro t ht
    have hdiff : ∀ s ∈ Set.Icc 0 h, ‖f (ν s) - w (ν s)‖ ≤ M_g * h ^ p := by
      intro s hs
      have heq : f (ν s) - w (ν s) = -(h ^ p • g (ν s)) := by
        simp only [w, modifiedRHS_apply, g]
        abel
      rw [heq, norm_neg, norm_smul, Real.norm_of_nonneg (pow_nonneg hh_pos.le p), mul_comm]
      exact mul_le_mul_of_nonneg_right (hg_ν s hs) (pow_nonneg hh_pos.le p)
    have hgr := norm_flowOfLipschitz_sub_flowOfLipschitz_le hf hw x
      (mul_nonneg (by positivity) (pow_nonneg hh_pos.le p)) hKw_h hdiff ht
    calc
      ‖ν t - xTilde t‖ ≤ 2 * (M_g * h ^ p) * t := hgr
      _ ≤ 2 * (M_g * h ^ p) * h := mul_le_mul_of_nonneg_left ht.2 (by positivity)
      _ = 2 * M_g * h ^ (p + 1) := by ring
  have hxTilde_x : ∀ t ∈ Set.Icc 0 h, ‖xTilde t - x‖ ≤ 2 * (‖f x‖ + ‖g x‖) * h := by
    intro t ht
    have hwx : ‖w x‖ ≤ ‖f x‖ + ‖g x‖ := by
      dsimp only [w, modifiedRHS_apply, g]
      have h1 := norm_add_le (f x) (h ^ p • (δ x + N x))
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hh_pos.le p)] at h1
      linarith [mul_le_of_le_one_left (norm_nonneg (δ x + N x)) hhp_le]
    have hgr := norm_flowOfLipschitz_sub_self_le hw x hKw_h ht
    calc
      ‖xTilde t - x‖ ≤ 2 * ‖w x‖ * t := hgr
      _ ≤ 2 * (‖f x‖ + ‖g x‖) * t := by nlinarith [ht.1]
      _ ≤ 2 * (‖f x‖ + ‖g x‖) * h := mul_le_mul_of_nonneg_left ht.2 (by positivity)
  have hint_ν : ν h = x + ∫ τ in (0 : ℝ)..h, f (ν τ) :=
    TauCeti.flowOfLipschitz_eq_add_integral hf x h
  have hint_xTilde : xTilde h = x + ∫ τ in (0 : ℝ)..h, (f (xTilde τ) + h ^ p • g (xTilde τ)) := by
    simpa [xTilde, modifiedFlow_apply, modifiedRHS_apply, g] using
      TauCeti.flowOfLipschitz_eq_add_integral hw x h
  have hν_cont : Continuous ν := (TauCeti.isIntegralCurve_flowOfLipschitz hf x).continuous
  have hxTilde_cont : Continuous xTilde :=
    (TauCeti.isIntegralCurve_flowOfLipschitz hw x).continuous
  have hfν_int : IntervalIntegrable (fun τ ↦ f (ν τ)) MeasureTheory.volume 0 h :=
    (hf.continuous.comp hν_cont).intervalIntegrable 0 h
  have hfxTilde_int : IntervalIntegrable (fun τ ↦ f (xTilde τ)) MeasureTheory.volume 0 h :=
    (hf.continuous.comp hxTilde_cont).intervalIntegrable 0 h
  have hgxTilde_int : IntervalIntegrable (fun τ ↦ h ^ p • g (xTilde τ)) MeasureTheory.volume 0 h :=
    ((hg.continuous.comp hxTilde_cont).const_smul (h ^ p)).intervalIntegrable 0 h
  have hgx_int : IntervalIntegrable (fun _ : ℝ ↦ g x) MeasureTheory.volume 0 h :=
    continuous_const.intervalIntegrable 0 h
  have hgxTilde_int' : IntervalIntegrable (fun τ ↦ g (xTilde τ)) MeasureTheory.volume 0 h :=
    (hg.continuous.comp hxTilde_cont).intervalIntegrable 0 h
  have hsplit_flow : (ν h + h ^ (p + 1) • g x) - xTilde h =
      (∫ τ in (0 : ℝ)..h, (f (ν τ) - f (xTilde τ))) +
        h ^ p • ∫ τ in (0 : ℝ)..h, (g x - g (xTilde τ)) := by
    have hconst : h ^ (p + 1) • g x = h ^ p • ∫ _ in (0 : ℝ)..h, g x := by
      rw [intervalIntegral.integral_const, sub_zero, smul_smul]
      congr 1
    rw [hint_ν, hint_xTilde, intervalIntegral.integral_add hfxTilde_int hgxTilde_int,
      intervalIntegral.integral_smul, hconst,
      intervalIntegral.integral_sub hfν_int hfxTilde_int,
      intervalIntegral.integral_sub hgx_int hgxTilde_int', smul_sub]
    abel
  have hnorm_I1 : ‖∫ τ in (0 : ℝ)..h, (f (ν τ) - f (xTilde τ))‖ ≤
      (2 * (K_f : ℝ) * M_g) * h ^ (p + 2) := by
    have hi := norm_integral_zero_le (f := fun τ ↦ f (ν τ) - f (xTilde τ))
      hh_pos.le (C := 2 * (K_f : ℝ) * M_g * h ^ (p + 1)) fun τ hτ ↦
      (norm_sub_of_lipschitz hf (ν τ) (xTilde τ)).trans
        ((mul_le_mul_of_nonneg_left (hν_xTilde τ (Set.Ioc_subset_Icc_self hτ))
          K_f.coe_nonneg).trans_eq (by ring))
    exact hi.trans_eq (by ring)
  have hnorm_I2 : ‖h ^ p • ∫ τ in (0 : ℝ)..h, (g x - g (xTilde τ))‖ ≤
      (2 * (K_g : ℝ) * (‖f x‖ + ‖g x‖)) * h ^ (p + 2) := by
    have hi := norm_integral_zero_le (f := fun τ ↦ g x - g (xTilde τ))
      hh_pos.le (C := 2 * (K_g : ℝ) * (‖f x‖ + ‖g x‖) * h) fun τ hτ ↦ by
        rw [norm_sub_rev]
        exact (norm_sub_of_lipschitz hg (xTilde τ) x).trans
          ((mul_le_mul_of_nonneg_left (hxTilde_x τ (Set.Ioc_subset_Icc_self hτ))
            K_g.coe_nonneg).trans_eq (by ring))
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hh_pos.le p)]
    calc
      h ^ p * ‖∫ τ in (0 : ℝ)..h, (g x - g (xTilde τ))‖
          ≤ h ^ p * (2 * (K_g : ℝ) * (‖f x‖ + ‖g x‖) * h * h) :=
            mul_le_mul_of_nonneg_left hi (pow_nonneg hh_pos.le p)
      _ = (2 * (K_g : ℝ) * (‖f x‖ + ‖g x‖)) * h ^ (p + 2) := by ring
  have hflow_err : ‖(ν h + h ^ (p + 1) • g x) - xTilde h‖ ≤ C_flow * h ^ (p + 2) := by
    rw [hsplit_flow]
    exact (norm_add_le _ _).trans ((add_le_add hnorm_I1 hnorm_I2).trans_eq (by ring))
  have htri : (η h x + h ^ (p + 1) • N x) - xTilde h =
      (η h x - (ν h + h ^ (p + 1) • δ x)) + ((ν h + h ^ (p + 1) • g x) - xTilde h) := by
    simp only [g, smul_add]
    abel
  rw [htri]
  have hCη : C_η * h ^ (p + 2) ≤ max C_η 0 * h ^ (p + 2) :=
    mul_le_mul_of_nonneg_right (le_max_left C_η 0) (pow_nonneg hh_pos.le (p + 2))
  exact (norm_add_le _ _).trans
    ((add_le_add ((hη h ⟨hh_pos, hh_h1⟩).trans hCη) hflow_err).trans_eq (by ring))

/-- Including any Lipschitz higher-order term `h ^ (p + 1) • f_next(x̃)` preserves `O(h ^ (p + 2))`
agreement with the enhanced one-step integrator. -/
theorem secondOrderModifiedFlow_error_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f δ N f_next : E → E) (η : ℝ → E → E) (p : ℕ)
    {K_f K_g K_next : ℝ≥0} {h₁ C_η : ℝ} (hh₁ : 0 < h₁)
    (hf : LipschitzWith K_f f) (hg : LipschitzWith K_g (fun z ↦ δ z + N z))
    (hf_next : LipschitzWith K_next f_next)
    (x : E)
    (hη : ∀ h ∈ Set.Ioc 0 h₁,
      ‖η h x - (TauCeti.flowOfLipschitz f hf h x + h ^ (p + 1) • δ x)‖ ≤ C_η * h ^ (p + 2)) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ h ∈ Set.Ioc 0 h₀,
      ‖(η h x + h ^ (p + 1) • N x) -
        secondOrderModifiedFlow f δ N f_next p hf hg hf_next h h x‖ ≤ C * h ^ (p + 2) := by
  obtain ⟨C₁, hC₁, h₀₁, hh₀₁, hbound₁⟩ :=
    modifiedFlow_error_bound f δ N η p hh₁ hf hg x hη
  let M_next : ℝ := ‖f_next x‖ + 2 * (K_next : ℝ) * (‖f x‖ + ‖δ x + N x‖)
  refine ⟨C₁ + 2 * M_next, by positivity,
    min h₀₁ (min 1 (1 / ((K_f : ℝ) + (K_g : ℝ) + (K_next : ℝ) + 1))),
    lt_min hh₀₁ (lt_min one_pos (by positivity)), fun h hh ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  have hh_01 : h ≤ h₀₁ := hh.2.trans (min_le_left _ _)
  have hh_one : h ≤ 1 := hh.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh_K : h ≤ 1 / ((K_f : ℝ) + (K_g : ℝ) + (K_next : ℝ) + 1) :=
    hh.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hhp_le : h ^ p ≤ 1 := pow_le_one₀ hh_pos.le hh_one
  have hhp1_le : h ^ (p + 1) ≤ 1 := pow_le_one₀ hh_pos.le hh_one
  have hK_sum : ((K_f : ℝ) + (K_g : ℝ) + (K_next : ℝ) + 1) * h ≤ 1 := by
    calc
      ((K_f : ℝ) + (K_g : ℝ) + (K_next : ℝ) + 1) * h
          ≤ ((K_f : ℝ) + (K_g : ℝ) + (K_next : ℝ) + 1) *
              (1 / ((K_f : ℝ) + (K_g : ℝ) + (K_next : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hh_K (by positivity)
      _ = 1 := by field_simp
  let w₁ : E → E := modifiedRHS f δ N p h
  let hw₁ := lipschitzWith_modifiedRHS f δ N hf hg p h
  let w₂ : E → E := secondOrderModifiedRHS f δ N f_next p h
  let hw₂ := lipschitzWith_secondOrderModifiedRHS f δ N f_next hf hg hf_next p h
  have hKw₁_h : ((K_f + ‖h‖₊ ^ p * K_g : ℝ≥0) : ℝ) * h ≤ 1 := by
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm,
      Real.norm_of_nonneg hh_pos.le]
    have hle : (K_f : ℝ) + h ^ p * (K_g : ℝ) ≤ (K_f : ℝ) + (K_g : ℝ) + (K_next : ℝ) + 1 := by
      nlinarith [mul_le_of_le_one_left K_g.coe_nonneg hhp_le, K_next.coe_nonneg]
    exact (mul_le_mul_of_nonneg_right hle hh_pos.le).trans hK_sum
  have hKw₂_h : ((K_f + ‖h‖₊ ^ p * K_g + ‖h‖₊ ^ (p + 1) * K_next : ℝ≥0) : ℝ) * h ≤ 1 := by
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm,
      Real.norm_of_nonneg hh_pos.le]
    have hle : (K_f : ℝ) + h ^ p * (K_g : ℝ) + h ^ (p + 1) * (K_next : ℝ) ≤
        (K_f : ℝ) + (K_g : ℝ) + (K_next : ℝ) + 1 := by
      nlinarith [mul_le_of_le_one_left K_g.coe_nonneg hhp_le,
        mul_le_of_le_one_left K_next.coe_nonneg hhp1_le]
    exact (mul_le_mul_of_nonneg_right hle hh_pos.le).trans hK_sum
  let xTilde1 : ℝ → E := fun t ↦ TauCeti.flowOfLipschitz w₁ hw₁ t x
  have hxTilde1_x : ∀ t ∈ Set.Icc 0 h, ‖xTilde1 t - x‖ ≤ 2 * (‖f x‖ + ‖δ x + N x‖) := by
    intro t ht
    have hw₁x : ‖w₁ x‖ ≤ ‖f x‖ + ‖δ x + N x‖ := by
      dsimp only [w₁, modifiedRHS_apply]
      have h1 := norm_add_le (f x) (h ^ p • (δ x + N x))
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hh_pos.le p)] at h1
      linarith [mul_le_of_le_one_left (norm_nonneg (δ x + N x)) hhp_le]
    have hgr := norm_flowOfLipschitz_sub_self_le hw₁ x hKw₁_h ht
    have hmul : 2 * ‖w₁ x‖ * t ≤ 2 * (‖f x‖ + ‖δ x + N x‖) * 1 := by
      nlinarith [ht.1, ht.2.trans hh_one, norm_nonneg (w₁ x)]
    linarith
  have hdiff : ∀ t ∈ Set.Icc 0 h, ‖w₁ (xTilde1 t) - w₂ (xTilde1 t)‖ ≤ M_next * h ^ (p + 1) := by
    intro t ht
    have heq : w₁ (xTilde1 t) - w₂ (xTilde1 t) = -(h ^ (p + 1) • f_next (xTilde1 t)) := by
      simp only [w₁, w₂, modifiedRHS_apply, secondOrderModifiedRHS_apply]
      abel
    have hfn : ‖f_next (xTilde1 t)‖ ≤ M_next :=
      (norm_le_of_lipschitz_at hf_next (hxTilde1_x t ht)).trans_eq (by ring)
    rw [heq, norm_neg, norm_smul, Real.norm_of_nonneg (pow_nonneg hh_pos.le (p + 1)), mul_comm]
    exact mul_le_mul_of_nonneg_right hfn (pow_nonneg hh_pos.le (p + 1))
  have hflow_diff : ‖modifiedFlow f δ N p hf hg h h x -
      secondOrderModifiedFlow f δ N f_next p hf hg hf_next h h x‖ ≤
      (2 * M_next) * h ^ (p + 2) := by
    have hgr := norm_flowOfLipschitz_sub_flowOfLipschitz_le hw₁ hw₂ x
      (mul_nonneg (by positivity) (pow_nonneg hh_pos.le (p + 1))) hKw₂_h hdiff
      ⟨hh_pos.le, le_rfl⟩
    simpa [modifiedFlow_apply, secondOrderModifiedFlow_apply, w₁, w₂, hw₁, hw₂] using
      hgr.trans_eq (by ring)
  have htri : (η h x + h ^ (p + 1) • N x) -
      secondOrderModifiedFlow f δ N f_next p hf hg hf_next h h x =
      ((η h x + h ^ (p + 1) • N x) - modifiedFlow f δ N p hf hg h h x) +
        (modifiedFlow f δ N p hf hg h h x -
          secondOrderModifiedFlow f δ N f_next p hf hg hf_next h h x) := by abel
  rw [htri]
  exact (norm_add_le _ _).trans
    ((add_le_add (hbound₁ h ⟨hh_pos, hh_01⟩) hflow_diff).trans_eq (by ring))

private lemma secondOrderFlow_trajectory_expansions
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f δ N f_next : E → E) (p : ℕ) (hp : 1 ≤ p)
    {K_f K_g K_next : ℝ≥0}
    (hf : LipschitzWith K_f f) (hg : LipschitzWith K_g (fun z ↦ δ z + N z))
    (hf_next : LipschitzWith K_next f_next)
    (x : E) {h : ℝ} (hh_pos : 0 < h) (hh_one : h ≤ 1)
    (hKf_h : (K_f : ℝ) * h ≤ 1)
    (hKw₂_h : ((K_f + ‖h‖₊ ^ p * K_g + ‖h‖₊ ^ (p + 1) * K_next : ℝ≥0) : ℝ) * h ≤ 1) :
    let g : E → E := fun z ↦ δ z + N z
    let ν : ℝ → E := fun t ↦ TauCeti.flowOfLipschitz f hf t x
    let xTilde : ℝ → E := fun t ↦
      secondOrderModifiedFlow f δ N f_next p hf hg hf_next h t x
    let M₀ : ℝ := ‖f x‖ + ‖g x‖ + ‖f_next x‖
    let M₁ : ℝ := (‖g x‖ + 2 * (K_g : ℝ) * ‖f x‖) + (‖f_next x‖ + 2 * (K_next : ℝ) * ‖f x‖)
    let M_next : ℝ := ‖f_next x‖ + 2 * (K_next : ℝ) * M₀
    let M_g' : ℝ := ‖g x‖ + 2 * (K_g : ℝ) * M₀
    let C₂ : ℝ := 2 * (K_f : ℝ) * M₁ + 2 * (K_g : ℝ) * M₀ + M_next
    let C₃ : ℝ := 2 * (K_f : ℝ) * M₀ + M_g' + M_next
    (∀ τ ∈ Set.Icc 0 h, ‖xTilde τ - x‖ ≤ 2 * M₀ * h) ∧
    (∀ τ ∈ Set.Icc 0 h, ‖ν τ - xTilde τ‖ ≤ 2 * M₁ * h ^ (p + 1)) ∧
    (∀ τ ∈ Set.Icc 0 h, ‖(ν τ - xTilde τ) + (h ^ p * τ) • g x‖ ≤ C₂ * h ^ (p + 2)) ∧
    (∀ τ ∈ Set.Icc 0 h, ‖(xTilde τ - x) - τ • f x‖ ≤ C₃ * h ^ 2) := by
  intro g ν xTilde M₀ M₁ M_next M_g' C₂ C₃
  let w₂ : E → E := secondOrderModifiedRHS f δ N f_next p h
  let hw₂ := lipschitzWith_secondOrderModifiedRHS f δ N f_next hf hg hf_next p h
  have hhp_le_one : h ^ p ≤ 1 := pow_le_one₀ hh_pos.le hh_one
  have hhp1_le_one : h ^ (p + 1) ≤ 1 := pow_le_one₀ hh_pos.le hh_one
  have hhp_le_h : h ^ p ≤ h := by
    simpa [pow_one] using pow_le_pow_of_le_one hh_pos.le hh_one hp
  have hhp1_le_h : h ^ (p + 1) ≤ h := by
    simpa [pow_one] using pow_le_pow_of_le_one hh_pos.le hh_one (by omega : 1 ≤ p + 1)
  have hxTilde_xh : ∀ τ ∈ Set.Icc 0 h, ‖xTilde τ - x‖ ≤ 2 * M₀ * h := by
    intro τ hτ
    have hw₂x : ‖w₂ x‖ ≤ M₀ := by
      dsimp only [w₂, secondOrderModifiedRHS_apply, M₀, g]
      have h1 := norm_add_le (f x + h ^ p • (δ x + N x)) (h ^ (p + 1) • f_next x)
      have h2 := norm_add_le (f x) (h ^ p • (δ x + N x))
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hh_pos.le p)] at h2
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hh_pos.le (p + 1))] at h1
      nlinarith [mul_le_of_le_one_left (norm_nonneg (δ x + N x)) hhp_le_one,
        mul_le_of_le_one_left (norm_nonneg (f_next x)) hhp1_le_one]
    have hgr := norm_flowOfLipschitz_sub_self_le hw₂ x hKw₂_h hτ
    calc
      ‖xTilde τ - x‖ ≤ 2 * ‖w₂ x‖ * τ := hgr
      _ ≤ 2 * M₀ * τ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw₂x zero_le_two) hτ.1
      _ ≤ 2 * M₀ * h := mul_le_mul_of_nonneg_left hτ.2 (by positivity)
  have hxTilde_x1 : ∀ τ ∈ Set.Icc 0 h, ‖xTilde τ - x‖ ≤ 2 * M₀ := fun τ hτ ↦
    (hxTilde_xh τ hτ).trans (mul_le_of_le_one_right (by positivity) hh_one)
  have hν_x : ∀ τ ∈ Set.Icc 0 h, ‖ν τ - x‖ ≤ 2 * ‖f x‖ := fun τ hτ ↦
    (norm_flowOfLipschitz_sub_self_le hf x hKf_h hτ).trans
      ((mul_le_mul_of_nonneg_left (hτ.2.trans hh_one)
        (mul_nonneg zero_le_two (norm_nonneg (f x)))).trans_eq (mul_one _))
  have hν_xTilde : ∀ τ ∈ Set.Icc 0 h, ‖ν τ - xTilde τ‖ ≤ 2 * M₁ * h ^ (p + 1) := by
    intro τ hτ
    have hdiff : ∀ s ∈ Set.Icc 0 h, ‖f (ν s) - w₂ (ν s)‖ ≤ M₁ * h ^ p := by
      intro s hs
      have heq : f (ν s) - w₂ (ν s) = -(h ^ p • g (ν s) + h ^ (p + 1) • f_next (ν s)) := by
        simp only [w₂, secondOrderModifiedRHS_apply, g]
        abel
      have hg_s := norm_le_of_lipschitz_at hg (hν_x s hs)
      have hfn_s := norm_le_of_lipschitz_at hf_next (hν_x s hs)
      rw [heq, norm_neg]
      have htri := norm_add_le (h ^ p • g (ν s)) (h ^ (p + 1) • f_next (ν s))
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hh_pos.le p),
        norm_smul, Real.norm_of_nonneg (pow_nonneg hh_pos.le (p + 1))] at htri
      have hpow_le : h ^ (p + 1) * ‖f_next (ν s)‖ ≤ h ^ p * ‖f_next (ν s)‖ := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_left (pow_nonneg hh_pos.le p) hh_one) (norm_nonneg _)
      have hsum : h ^ p * ‖g (ν s)‖ + h ^ p * ‖f_next (ν s)‖ ≤ M₁ * h ^ p := by
        dsimp only [M₁]
        nlinarith [pow_nonneg hh_pos.le p]
      linarith
    have hgr := norm_flowOfLipschitz_sub_flowOfLipschitz_le hf hw₂ x
      (mul_nonneg (by positivity) (pow_nonneg hh_pos.le p)) hKw₂_h hdiff hτ
    calc
      ‖ν τ - xTilde τ‖ ≤ 2 * (M₁ * h ^ p) * τ := hgr
      _ ≤ 2 * (M₁ * h ^ p) * h := mul_le_mul_of_nonneg_left hτ.2 (by positivity)
      _ = 2 * M₁ * h ^ (p + 1) := by ring
  have hν_cont : Continuous ν := (TauCeti.isIntegralCurve_flowOfLipschitz hf x).continuous
  have hxTilde_cont : Continuous xTilde :=
    (TauCeti.isIntegralCurve_flowOfLipschitz hw₂ x).continuous
  have hfn_bound : ∀ s ∈ Set.Icc 0 h, ‖f_next (xTilde s)‖ ≤ M_next := fun s hs ↦
    (norm_le_of_lipschitz_at hf_next (hxTilde_x1 s hs)).trans_eq (by ring)
  have hg_bound : ∀ s ∈ Set.Icc 0 h, ‖g (xTilde s)‖ ≤ M_g' := fun s hs ↦
    (norm_le_of_lipschitz_at hg (hxTilde_x1 s hs)).trans_eq (by ring)
  refine ⟨hxTilde_xh, hν_xTilde, ?_, ?_⟩
  · intro τ hτ
    have hint_ντ : ν τ = x + ∫ s in (0 : ℝ)..τ, f (ν s) :=
      TauCeti.flowOfLipschitz_eq_add_integral hf x τ
    have hint_xTildeτ : xTilde τ = x +
        ∫ s in (0 : ℝ)..τ,
          (f (xTilde s) + h ^ p • g (xTilde s) + h ^ (p + 1) • f_next (xTilde s)) :=
      TauCeti.flowOfLipschitz_eq_add_integral hw₂ x τ
    have hfν_i : IntervalIntegrable (fun s ↦ f (ν s)) MeasureTheory.volume 0 τ :=
      (hf.continuous.comp hν_cont).intervalIntegrable 0 τ
    have hfxTilde_i : IntervalIntegrable (fun s ↦ f (xTilde s)) MeasureTheory.volume 0 τ :=
      (hf.continuous.comp hxTilde_cont).intervalIntegrable 0 τ
    have hgxTilde_i : IntervalIntegrable (fun s ↦ h ^ p • g (xTilde s))
        MeasureTheory.volume 0 τ :=
      ((hg.continuous.comp hxTilde_cont).const_smul (h ^ p)).intervalIntegrable 0 τ
    have hfnxTilde_i : IntervalIntegrable (fun s ↦ h ^ (p + 1) • f_next (xTilde s))
        MeasureTheory.volume 0 τ :=
      ((hf_next.continuous.comp hxTilde_cont).const_smul (h ^ (p + 1))).intervalIntegrable 0 τ
    have hgx_i : IntervalIntegrable (fun _ : ℝ ↦ g x) MeasureTheory.volume 0 τ :=
      continuous_const.intervalIntegrable 0 τ
    have hgxTilde_i' : IntervalIntegrable (fun s ↦ g (xTilde s)) MeasureTheory.volume 0 τ :=
      (hg.continuous.comp hxTilde_cont).intervalIntegrable 0 τ
    have hsplit : (ν τ - xTilde τ) + (h ^ p * τ) • g x =
        (∫ s in (0 : ℝ)..τ, (f (ν s) - f (xTilde s))) +
          h ^ p • (∫ s in (0 : ℝ)..τ, (g x - g (xTilde s))) -
          h ^ (p + 1) • (∫ s in (0 : ℝ)..τ, f_next (xTilde s)) := by
      have hconst : (h ^ p * τ) • g x = h ^ p • ∫ _ in (0 : ℝ)..τ, g x := by
        rw [intervalIntegral.integral_const, sub_zero, smul_smul]
      rw [hint_ντ, hint_xTildeτ,
        intervalIntegral.integral_add (hfxTilde_i.add hgxTilde_i) hfnxTilde_i,
        intervalIntegral.integral_add hfxTilde_i hgxTilde_i,
        intervalIntegral.integral_smul, intervalIntegral.integral_smul,
        intervalIntegral.integral_sub hfν_i hfxTilde_i,
        hconst, intervalIntegral.integral_sub hgx_i hgxTilde_i', smul_sub]
      abel
    have hb1 : ‖∫ s in (0 : ℝ)..τ, (f (ν s) - f (xTilde s))‖ ≤
        (2 * (K_f : ℝ) * M₁) * h ^ (p + 2) := by
      have hi := norm_integral_zero_le (f := fun s ↦ f (ν s) - f (xTilde s))
        hτ.1 (C := 2 * (K_f : ℝ) * M₁ * h ^ (p + 1)) fun s hs ↦
        (norm_sub_of_lipschitz hf (ν s) (xTilde s)).trans
          ((mul_le_mul_of_nonneg_left (hν_xTilde s ⟨hs.1.le, hs.2.trans hτ.2⟩)
            K_f.coe_nonneg).trans_eq (by ring))
      calc
        ‖∫ s in (0 : ℝ)..τ, (f (ν s) - f (xTilde s))‖
            ≤ 2 * (K_f : ℝ) * M₁ * h ^ (p + 1) * τ := hi
        _ ≤ 2 * (K_f : ℝ) * M₁ * h ^ (p + 1) * h := mul_le_mul_of_nonneg_left hτ.2 (by positivity)
        _ = (2 * (K_f : ℝ) * M₁) * h ^ (p + 2) := by ring
    have hb2 : ‖h ^ p • ∫ s in (0 : ℝ)..τ, (g x - g (xTilde s))‖ ≤
        (2 * (K_g : ℝ) * M₀) * h ^ (p + 2) := by
      have hi := norm_integral_zero_le (f := fun s ↦ g x - g (xTilde s))
        hτ.1 (C := 2 * (K_g : ℝ) * M₀ * h) fun s hs ↦ by
          rw [norm_sub_rev]
          exact (norm_sub_of_lipschitz hg (xTilde s) x).trans
            ((mul_le_mul_of_nonneg_left (hxTilde_xh s ⟨hs.1.le, hs.2.trans hτ.2⟩)
              K_g.coe_nonneg).trans_eq (by ring))
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hh_pos.le p)]
      calc
        h ^ p * ‖∫ s in (0 : ℝ)..τ, (g x - g (xTilde s))‖
            ≤ h ^ p * (2 * (K_g : ℝ) * M₀ * h * τ) :=
              mul_le_mul_of_nonneg_left hi (pow_nonneg hh_pos.le p)
        _ ≤ h ^ p * (2 * (K_g : ℝ) * M₀ * h * h) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτ.2 (by positivity))
            (pow_nonneg hh_pos.le p)
        _ = (2 * (K_g : ℝ) * M₀) * h ^ (p + 2) := by ring
    have hb3 : ‖h ^ (p + 1) • ∫ s in (0 : ℝ)..τ, f_next (xTilde s)‖ ≤ M_next * h ^ (p + 2) := by
      have hi := norm_integral_zero_le (f := fun s ↦ f_next (xTilde s))
        hτ.1 (C := M_next) fun s hs ↦
        hfn_bound s ⟨hs.1.le, hs.2.trans hτ.2⟩
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hh_pos.le (p + 1))]
      calc
        h ^ (p + 1) * ‖∫ s in (0 : ℝ)..τ, f_next (xTilde s)‖
            ≤ h ^ (p + 1) * (M_next * τ) :=
              mul_le_mul_of_nonneg_left hi (pow_nonneg hh_pos.le (p + 1))
        _ ≤ h ^ (p + 1) * (M_next * h) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτ.2 (by positivity))
            (pow_nonneg hh_pos.le (p + 1))
        _ = M_next * h ^ (p + 2) := by ring
    rw [hsplit]
    exact ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add hb1 hb2) hb3).trans_eq (by ring))
  · intro τ hτ
    have hint_xTildeτ : xTilde τ = x +
        ∫ s in (0 : ℝ)..τ,
          (f (xTilde s) + h ^ p • g (xTilde s) + h ^ (p + 1) • f_next (xTilde s)) :=
      TauCeti.flowOfLipschitz_eq_add_integral hw₂ x τ
    have hfxTilde_i : IntervalIntegrable (fun s ↦ f (xTilde s)) MeasureTheory.volume 0 τ :=
      (hf.continuous.comp hxTilde_cont).intervalIntegrable 0 τ
    have hgxTilde_i : IntervalIntegrable (fun s ↦ h ^ p • g (xTilde s))
        MeasureTheory.volume 0 τ :=
      ((hg.continuous.comp hxTilde_cont).const_smul (h ^ p)).intervalIntegrable 0 τ
    have hfnxTilde_i : IntervalIntegrable (fun s ↦ h ^ (p + 1) • f_next (xTilde s))
        MeasureTheory.volume 0 τ :=
      ((hf_next.continuous.comp hxTilde_cont).const_smul (h ^ (p + 1))).intervalIntegrable 0 τ
    have hfx_i : IntervalIntegrable (fun _ : ℝ ↦ f x) MeasureTheory.volume 0 τ :=
      continuous_const.intervalIntegrable 0 τ
    have hsplit : (xTilde τ - x) - τ • f x =
        (∫ s in (0 : ℝ)..τ, (f (xTilde s) - f x)) +
          h ^ p • (∫ s in (0 : ℝ)..τ, g (xTilde s)) +
          h ^ (p + 1) • (∫ s in (0 : ℝ)..τ, f_next (xTilde s)) := by
      have hconst : τ • f x = ∫ _ in (0 : ℝ)..τ, f x := by
        rw [intervalIntegral.integral_const, sub_zero]
      rw [hint_xTildeτ,
        intervalIntegral.integral_add (hfxTilde_i.add hgxTilde_i) hfnxTilde_i,
        intervalIntegral.integral_add hfxTilde_i hgxTilde_i,
        intervalIntegral.integral_smul, intervalIntegral.integral_smul,
        hconst, intervalIntegral.integral_sub hfxTilde_i hfx_i]
      abel
    have hb1 : ‖∫ s in (0 : ℝ)..τ, (f (xTilde s) - f x)‖ ≤ (2 * (K_f : ℝ) * M₀) * h ^ 2 := by
      have hi := norm_integral_zero_le (f := fun s ↦ f (xTilde s) - f x)
        hτ.1 (C := 2 * (K_f : ℝ) * M₀ * h) fun s hs ↦
        (norm_sub_of_lipschitz hf (xTilde s) x).trans
          ((mul_le_mul_of_nonneg_left (hxTilde_xh s ⟨hs.1.le, hs.2.trans hτ.2⟩)
            K_f.coe_nonneg).trans_eq (by ring))
      calc
        ‖∫ s in (0 : ℝ)..τ, (f (xTilde s) - f x)‖
            ≤ 2 * (K_f : ℝ) * M₀ * h * τ := hi
        _ ≤ 2 * (K_f : ℝ) * M₀ * h * h := mul_le_mul_of_nonneg_left hτ.2 (by positivity)
        _ = (2 * (K_f : ℝ) * M₀) * h ^ 2 := by ring
    have hb2 : ‖h ^ p • ∫ s in (0 : ℝ)..τ, g (xTilde s)‖ ≤ M_g' * h ^ 2 := by
      have hi := norm_integral_zero_le (f := fun s ↦ g (xTilde s)) hτ.1 (C := M_g') fun s hs ↦
        hg_bound s ⟨hs.1.le, hs.2.trans hτ.2⟩
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hh_pos.le p)]
      have hτ_nn : 0 ≤ τ := hτ.1
      calc
        h ^ p * ‖∫ s in (0 : ℝ)..τ, g (xTilde s)‖
            ≤ h ^ p * (M_g' * τ) := mul_le_mul_of_nonneg_left hi (pow_nonneg hh_pos.le p)
        _ ≤ h * (M_g' * h) := mul_le_mul hhp_le_h
          (mul_le_mul_of_nonneg_left hτ.2 (by positivity)) (by positivity) hh_pos.le
        _ = M_g' * h ^ 2 := by ring
    have hb3 : ‖h ^ (p + 1) • ∫ s in (0 : ℝ)..τ, f_next (xTilde s)‖ ≤ M_next * h ^ 2 := by
      have hi := norm_integral_zero_le (f := fun s ↦ f_next (xTilde s))
        hτ.1 (C := M_next) fun s hs ↦
        hfn_bound s ⟨hs.1.le, hs.2.trans hτ.2⟩
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hh_pos.le (p + 1))]
      have hτ_nn : 0 ≤ τ := hτ.1
      calc
        h ^ (p + 1) * ‖∫ s in (0 : ℝ)..τ, f_next (xTilde s)‖
            ≤ h ^ (p + 1) * (M_next * τ) :=
              mul_le_mul_of_nonneg_left hi (pow_nonneg hh_pos.le (p + 1))
        _ ≤ h * (M_next * h) := mul_le_mul hhp1_le_h
          (mul_le_mul_of_nonneg_left hτ.2 (by positivity)) (by positivity) hh_pos.le
        _ = M_next * h ^ 2 := by ring
    rw [hsplit]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add hb1 hb2) hb3).trans_eq (by ring))

/-- Second-order repaired backward error analysis: when `1 ≤ p`, `f` and `g = δ + N` are
differentiable with Lipschitz Fréchet derivatives, and `η` admits the two-term local expansion
`‖η_h(x) - (ν_h(x) + h ^ (p + 1) • δ(x) + h ^ (p + 2) • δ_next(x))‖ ≤ C_η * h ^ (p + 3)` on
`(0, h₁]`, choosing `f_next(y) = δ_next(y) - (1 / 2) • (Df(y)(g(y)) + Dg(y)(f(y)))` yields
`O(h ^ (p + 3))` agreement between `η_h(x) + h ^ (p + 1) • N(x)` and
`secondOrderModifiedFlow f δ N f_next p hf hg hf_next h h x`. -/
theorem secondOrderModifiedFlow_order_p_add_three
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f δ N δ_next : E → E) (η : ℝ → E → E) (p : ℕ) (hp : 1 ≤ p)
    {K_f K_g K_next : ℝ≥0} {L_Df L_Dg h₁ C_η : ℝ} (hh₁ : 0 < h₁)
    (hf : LipschitzWith K_f f) (hf_diff : Differentiable ℝ f)
    (hf_deriv : ∀ u v : E, ‖fderiv ℝ f u - fderiv ℝ f v‖ ≤ L_Df * ‖u - v‖)
    (hg : LipschitzWith K_g (fun z ↦ δ z + N z))
    (hg_diff : Differentiable ℝ (fun z ↦ δ z + N z))
    (hg_deriv : ∀ u v : E,
      ‖fderiv ℝ (fun z ↦ δ z + N z) u - fderiv ℝ (fun z ↦ δ z + N z) v‖ ≤ L_Dg * ‖u - v‖)
    (hf_next : LipschitzWith K_next
      (fun y ↦ δ_next y - (1 / 2 : ℝ) •
        (fderiv ℝ f y (δ y + N y) + fderiv ℝ (fun z ↦ δ z + N z) y (f y))))
    (x : E)
    (hη : ∀ h ∈ Set.Ioc 0 h₁,
      ‖η h x - (TauCeti.flowOfLipschitz f hf h x +
        h ^ (p + 1) • δ x + h ^ (p + 2) • δ_next x)‖ ≤ C_η * h ^ (p + 3)) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ h ∈ Set.Ioc 0 h₀,
      ‖(η h x + h ^ (p + 1) • N x) -
        secondOrderModifiedFlow f δ N
          (fun y ↦ δ_next y - (1 / 2 : ℝ) •
            (fderiv ℝ f y (δ y + N y) + fderiv ℝ (fun z ↦ δ z + N z) y (f y)))
          p hf hg hf_next h h x‖ ≤ C * h ^ (p + 3) := by
  let g : E → E := fun z ↦ δ z + N z
  let f_next : E → E := fun y ↦
    δ_next y - (1 / 2 : ℝ) • (fderiv ℝ f y (g y) + fderiv ℝ g y (f y))
  let L_f : ℝ := max L_Df 0
  let L_g : ℝ := max L_Dg 0
  let M₀ : ℝ := ‖f x‖ + ‖g x‖ + ‖f_next x‖
  let M₁ : ℝ := (‖g x‖ + 2 * (K_g : ℝ) * ‖f x‖) + (‖f_next x‖ + 2 * (K_next : ℝ) * ‖f x‖)
  let M_next : ℝ := ‖f_next x‖ + 2 * (K_next : ℝ) * M₀
  let M_g' : ℝ := ‖g x‖ + 2 * (K_g : ℝ) * M₀
  let C₂ : ℝ := 2 * (K_f : ℝ) * M₁ + 2 * (K_g : ℝ) * M₀ + M_next
  let C₃ : ℝ := 2 * (K_f : ℝ) * M₀ + M_g' + M_next
  let C_I1 : ℝ := 4 * L_f * M₁ ^ 2 + (K_f : ℝ) * C₂ + 2 * L_f * M₀ * ‖g x‖
  let C_I2 : ℝ := 4 * L_g * M₀ ^ 2 + (K_g : ℝ) * C₃
  let C_I3 : ℝ := 2 * (K_next : ℝ) * M₀
  refine ⟨max C_η 0 + (C_I1 + C_I2 + C_I3), by positivity,
    min h₁ (min 1 (1 / ((K_f : ℝ) + (K_g : ℝ) + (K_next : ℝ) + 1))),
    lt_min hh₁ (lt_min one_pos (by positivity)), fun h hh ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  have hh_h1 : h ≤ h₁ := hh.2.trans (min_le_left _ _)
  have hh_one : h ≤ 1 := hh.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh_K : h ≤ 1 / ((K_f : ℝ) + (K_g : ℝ) + (K_next : ℝ) + 1) :=
    hh.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hhp_le_one : h ^ p ≤ 1 := pow_le_one₀ hh_pos.le hh_one
  have hhp1_le_one : h ^ (p + 1) ≤ 1 := pow_le_one₀ hh_pos.le hh_one
  have h2p2_le : h ^ (2 * p + 2) ≤ h ^ (p + 2) :=
    pow_le_pow_of_le_one hh_pos.le hh_one (by omega)
  have hK_sum : ((K_f : ℝ) + (K_g : ℝ) + (K_next : ℝ) + 1) * h ≤ 1 := by
    calc
      ((K_f : ℝ) + (K_g : ℝ) + (K_next : ℝ) + 1) * h
          ≤ ((K_f : ℝ) + (K_g : ℝ) + (K_next : ℝ) + 1) *
              (1 / ((K_f : ℝ) + (K_g : ℝ) + (K_next : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hh_K (by positivity)
      _ = 1 := by field_simp
  have hKf_h : (K_f : ℝ) * h ≤ 1 := by nlinarith [K_g.coe_nonneg, K_next.coe_nonneg]
  have hKw₂_h : ((K_f + ‖h‖₊ ^ p * K_g + ‖h‖₊ ^ (p + 1) * K_next : ℝ≥0) : ℝ) * h ≤ 1 := by
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm,
      Real.norm_of_nonneg hh_pos.le]
    have hle : (K_f : ℝ) + h ^ p * (K_g : ℝ) + h ^ (p + 1) * (K_next : ℝ) ≤
        (K_f : ℝ) + (K_g : ℝ) + (K_next : ℝ) + 1 := by
      nlinarith [mul_le_of_le_one_left K_g.coe_nonneg hhp_le_one,
        mul_le_of_le_one_left K_next.coe_nonneg hhp1_le_one]
    exact (mul_le_mul_of_nonneg_right hle hh_pos.le).trans hK_sum
  obtain ⟨hxTilde_xh, hν_xTilde, hν_xTilde_second, hxTilde_second⟩ :=
    secondOrderFlow_trajectory_expansions f δ N f_next p hp hf hg hf_next x hh_pos hh_one
      hKf_h hKw₂_h
  let ν : ℝ → E := fun t ↦ TauCeti.flowOfLipschitz f hf t x
  let w₂ : E → E := secondOrderModifiedRHS f δ N f_next p h
  let hw₂ := lipschitzWith_secondOrderModifiedRHS f δ N f_next hf hg hf_next p h
  let xTilde : ℝ → E := fun t ↦
    secondOrderModifiedFlow f δ N f_next p hf hg hf_next h t x
  have hν_cont : Continuous ν := (TauCeti.isIntegralCurve_flowOfLipschitz hf x).continuous
  have hxTilde_cont : Continuous xTilde :=
    (TauCeti.isIntegralCurve_flowOfLipschitz hw₂ x).continuous
  have hint_ν : ν h = x + ∫ τ in (0 : ℝ)..h, f (ν τ) :=
    TauCeti.flowOfLipschitz_eq_add_integral hf x h
  have hint_xTilde : xTilde h = x +
      ∫ τ in (0 : ℝ)..h, (f (xTilde τ) + h ^ p • g (xTilde τ) + h ^ (p + 1) • f_next (xTilde τ)) :=
    TauCeti.flowOfLipschitz_eq_add_integral hw₂ x h
  have hfν_int : IntervalIntegrable (fun τ ↦ f (ν τ)) MeasureTheory.volume 0 h :=
    (hf.continuous.comp hν_cont).intervalIntegrable 0 h
  have hfxTilde_int : IntervalIntegrable (fun τ ↦ f (xTilde τ)) MeasureTheory.volume 0 h :=
    (hf.continuous.comp hxTilde_cont).intervalIntegrable 0 h
  have hgxTilde_int : IntervalIntegrable (fun τ ↦ h ^ p • g (xTilde τ))
      MeasureTheory.volume 0 h :=
    ((hg.continuous.comp hxTilde_cont).const_smul (h ^ p)).intervalIntegrable 0 h
  have hfnxTilde_int : IntervalIntegrable (fun τ ↦ h ^ (p + 1) • f_next (xTilde τ))
      MeasureTheory.volume 0 h :=
    ((hf_next.continuous.comp hxTilde_cont).const_smul (h ^ (p + 1))).intervalIntegrable 0 h
  have hgx_int : IntervalIntegrable (fun _ : ℝ ↦ g x) MeasureTheory.volume 0 h :=
    continuous_const.intervalIntegrable 0 h
  have hgxTilde_int' : IntervalIntegrable (fun τ ↦ g (xTilde τ)) MeasureTheory.volume 0 h :=
    (hg.continuous.comp hxTilde_cont).intervalIntegrable 0 h
  have hδn_int : IntervalIntegrable (fun _ : ℝ ↦ δ_next x) MeasureTheory.volume 0 h :=
    continuous_const.intervalIntegrable 0 h
  have hfnxTilde_int' : IntervalIntegrable (fun τ ↦ f_next (xTilde τ))
      MeasureTheory.volume 0 h :=
    (hf_next.continuous.comp hxTilde_cont).intervalIntegrable 0 h
  let R₁ : ℝ → E := fun τ ↦ (f (ν τ) - f (xTilde τ)) + (h ^ p * τ) • fderiv ℝ f x (g x)
  let R₂ : ℝ → E := fun τ ↦ (g x - g (xTilde τ)) + τ • fderiv ℝ g x (f x)
  have hR₁_int : IntervalIntegrable R₁ MeasureTheory.volume 0 h :=
    ((hf.continuous.comp hν_cont).sub (hf.continuous.comp hxTilde_cont)).add
      ((continuous_const.mul continuous_id).smul continuous_const) |>.intervalIntegrable 0 h
  have hL₁_int : IntervalIntegrable (fun τ : ℝ ↦ (h ^ p * τ) • fderiv ℝ f x (g x))
      MeasureTheory.volume 0 h :=
    ((continuous_const.mul continuous_id).smul continuous_const).intervalIntegrable 0 h
  have hR₂_int : IntervalIntegrable R₂ MeasureTheory.volume 0 h :=
    ((continuous_const.sub (hg.continuous.comp hxTilde_cont)).add
      (continuous_id.smul continuous_const)).intervalIntegrable 0 h
  have hL₂_int : IntervalIntegrable (fun τ : ℝ ↦ τ • fderiv ℝ g x (f x))
      MeasureTheory.volume 0 h :=
    (continuous_id.smul continuous_const).intervalIntegrable 0 h
  have hfn_diff_int : IntervalIntegrable (fun τ ↦ f_next x - f_next (xTilde τ))
      MeasureTheory.volume 0 h :=
    (continuous_const.sub (hf_next.continuous.comp hxTilde_cont)).intervalIntegrable 0 h
  have hcorr_int : IntervalIntegrable
      (fun _ : ℝ ↦ (1 / 2 : ℝ) • (fderiv ℝ f x (g x) + fderiv ℝ g x (f x)))
      MeasureTheory.volume 0 h :=
    continuous_const.intervalIntegrable 0 h
  have hI1_eq : (∫ τ in (0 : ℝ)..h, (f (ν τ) - f (xTilde τ))) =
      (∫ τ in (0 : ℝ)..h, R₁ τ) - (1 / 2 : ℝ) • h ^ (p + 2) • fderiv ℝ f x (g x) := by
    have hfun : (fun τ ↦ f (ν τ) - f (xTilde τ)) =
        fun τ ↦ R₁ τ - (h ^ p * τ) • fderiv ℝ f x (g x) := by
      ext τ; dsimp only [R₁]; abel
    rw [hfun, intervalIntegral.integral_sub hR₁_int hL₁_int, integral_zero_const_mul_id_smul]
    congr 1
    rw [smul_smul, smul_smul]
    congr 1
    ring
  have hI2_eq : h ^ p • (∫ τ in (0 : ℝ)..h, (g x - g (xTilde τ))) =
      h ^ p • (∫ τ in (0 : ℝ)..h, R₂ τ) - (1 / 2 : ℝ) • h ^ (p + 2) • fderiv ℝ g x (f x) := by
    have hfun : (fun τ ↦ g x - g (xTilde τ)) = fun τ ↦ R₂ τ - τ • fderiv ℝ g x (f x) := by
      ext τ; dsimp only [R₂]; abel
    have hlead : h ^ p • (∫ τ in (0 : ℝ)..h, τ • fderiv ℝ g x (f x)) =
        (1 / 2 : ℝ) • h ^ (p + 2) • fderiv ℝ g x (f x) := by
      have h1 : (∫ τ in (0 : ℝ)..h, τ • fderiv ℝ g x (f x)) =
          (1 / 2 : ℝ) • (1 * h ^ 2) • fderiv ℝ g x (f x) := by
        simpa using integral_zero_const_mul_id_smul 1 h (fderiv ℝ g x (f x))
      rw [h1]
      simp only [smul_smul]
      congr 1; ring
    rw [hfun, intervalIntegral.integral_sub hR₂_int hL₂_int, smul_sub, hlead]
  have hI3_eq : h ^ (p + 1) • (∫ τ in (0 : ℝ)..h, (δ_next x - f_next (xTilde τ))) =
      h ^ (p + 1) • (∫ τ in (0 : ℝ)..h, (f_next x - f_next (xTilde τ))) +
        ((1 / 2 : ℝ) • h ^ (p + 2) • fderiv ℝ f x (g x) +
          (1 / 2 : ℝ) • h ^ (p + 2) • fderiv ℝ g x (f x)) := by
    have hfun : (fun τ ↦ δ_next x - f_next (xTilde τ)) =
        fun τ ↦ (f_next x - f_next (xTilde τ)) +
          (1 / 2 : ℝ) • (fderiv ℝ f x (g x) + fderiv ℝ g x (f x)) := by
      ext τ; simp only [f_next]; abel
    have hlead : h ^ (p + 1) •
        (∫ _ in (0 : ℝ)..h, (1 / 2 : ℝ) • (fderiv ℝ f x (g x) + fderiv ℝ g x (f x))) =
        (1 / 2 : ℝ) • h ^ (p + 2) • fderiv ℝ f x (g x) +
          (1 / 2 : ℝ) • h ^ (p + 2) • fderiv ℝ g x (f x) := by
      rw [intervalIntegral.integral_const, sub_zero]
      simp only [smul_add, smul_smul]
      refine congrArg₂ (· + ·) ?_ ?_ <;> (congr 1; ring)
    rw [hfun, intervalIntegral.integral_add hfn_diff_int hcorr_int, smul_add, hlead]
  have hmaster : (ν h + h ^ (p + 1) • g x + h ^ (p + 2) • δ_next x) - xTilde h =
      (∫ τ in (0 : ℝ)..h, R₁ τ) + h ^ p • (∫ τ in (0 : ℝ)..h, R₂ τ) +
        h ^ (p + 1) • (∫ τ in (0 : ℝ)..h, (f_next x - f_next (xTilde τ))) := by
    have hconst1 : h ^ (p + 1) • g x = h ^ p • ∫ _ in (0 : ℝ)..h, g x := by
      rw [intervalIntegral.integral_const, sub_zero, smul_smul]
      congr 1
    have hconst2 : h ^ (p + 2) • δ_next x = h ^ (p + 1) • ∫ _ in (0 : ℝ)..h, δ_next x := by
      rw [intervalIntegral.integral_const, sub_zero, smul_smul]
      congr 1
    have hflow_sub : (ν h + h ^ (p + 1) • g x + h ^ (p + 2) • δ_next x) - xTilde h =
        (∫ τ in (0 : ℝ)..h, (f (ν τ) - f (xTilde τ))) +
          h ^ p • (∫ τ in (0 : ℝ)..h, (g x - g (xTilde τ))) +
          h ^ (p + 1) • (∫ τ in (0 : ℝ)..h, (δ_next x - f_next (xTilde τ))) := by
      rw [hint_ν, hint_xTilde, intervalIntegral.integral_add (hfxTilde_int.add hgxTilde_int)
          hfnxTilde_int,
        intervalIntegral.integral_add hfxTilde_int hgxTilde_int,
        intervalIntegral.integral_smul, intervalIntegral.integral_smul,
        intervalIntegral.integral_sub hfν_int hfxTilde_int,
        hconst1, intervalIntegral.integral_sub hgx_int hgxTilde_int',
        hconst2, intervalIntegral.integral_sub hδn_int hfnxTilde_int',
        smul_sub, smul_sub]
      abel
    rw [hflow_sub, hI1_eq, hI2_eq, hI3_eq]
    abel
  have hnorm_R₁_int : ‖∫ τ in (0 : ℝ)..h, R₁ τ‖ ≤ C_I1 * h ^ (p + 3) := by
    have hi := norm_integral_zero_le (f := R₁) hh_pos.le (C := C_I1 * h ^ (p + 2)) fun τ hτ ↦ by
      have hτ_cc : τ ∈ Set.Icc 0 h := Set.Ioc_subset_Icc_self hτ
      have hR₁_split : R₁ τ =
          (f (ν τ) - f (xTilde τ) - fderiv ℝ f (xTilde τ) (ν τ - xTilde τ)) +
            fderiv ℝ f (xTilde τ) ((ν τ - xTilde τ) + (h ^ p * τ) • g x) -
            (h ^ p * τ) • (fderiv ℝ f (xTilde τ) (g x) - fderiv ℝ f x (g x)) := by
        simp only [R₁, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, smul_sub]
        abel
      have ht1 : ‖f (ν τ) - f (xTilde τ) - fderiv ℝ f (xTilde τ) (ν τ - xTilde τ)‖ ≤
          (4 * L_f * M₁ ^ 2) * h ^ (p + 2) := by
        have h1 := norm_sub_fderiv_le_of_lipschitz hf_diff
          (fun u v ↦ (hf_deriv u v).trans (mul_le_mul_of_nonneg_right (le_max_left L_Df 0)
            (norm_nonneg _))) (xTilde τ) (ν τ)
        have h2 : ‖ν τ - xTilde τ‖ ^ 2 ≤ (2 * M₁ * h ^ (p + 1)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hν_xTilde τ hτ_cc) 2
        calc
          ‖f (ν τ) - f (xTilde τ) - fderiv ℝ f (xTilde τ) (ν τ - xTilde τ)‖
              ≤ L_f * ‖ν τ - xTilde τ‖ ^ 2 := h1
          _ ≤ L_f * (2 * M₁ * h ^ (p + 1)) ^ 2 :=
            mul_le_mul_of_nonneg_left h2 (le_max_right L_Df 0)
          _ = (4 * L_f * M₁ ^ 2) * h ^ (2 * p + 2) := by ring
          _ ≤ (4 * L_f * M₁ ^ 2) * h ^ (p + 2) :=
            mul_le_mul_of_nonneg_left h2p2_le (by positivity)
      have ht2 : ‖fderiv ℝ f (xTilde τ) ((ν τ - xTilde τ) + (h ^ p * τ) • g x)‖ ≤
          ((K_f : ℝ) * C₂) * h ^ (p + 2) :=
        ((fderiv ℝ f (xTilde τ)).le_opNorm _).trans
          ((mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hf (x₀ := xTilde τ))
            (hν_xTilde_second τ hτ_cc) (norm_nonneg _) K_f.coe_nonneg).trans_eq (by ring))
      have ht3 : ‖(h ^ p * τ) • (fderiv ℝ f (xTilde τ) (g x) - fderiv ℝ f x (g x))‖ ≤
          (2 * L_f * M₀ * ‖g x‖) * h ^ (p + 2) := by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hh_pos.le p) hτ.1.le),
          ← sub_apply]
        have h2 : ‖fderiv ℝ f (xTilde τ) - fderiv ℝ f x‖ ≤ L_f * (2 * M₀ * h) :=
          (hf_deriv (xTilde τ) x).trans (mul_le_mul (le_max_left L_Df 0) (hxTilde_xh τ hτ_cc)
            (norm_nonneg _) (le_max_right L_Df 0))
        calc
          h ^ p * τ * ‖(fderiv ℝ f (xTilde τ) - fderiv ℝ f x) (g x)‖
              ≤ h ^ p * h * (L_f * (2 * M₀ * h) * ‖g x‖) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hτ.2 (pow_nonneg hh_pos.le p))
                  (((fderiv ℝ f (xTilde τ) - fderiv ℝ f x).le_opNorm (g x)).trans
                    (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)))
                  (norm_nonneg _) (by positivity)
          _ = (2 * L_f * M₀ * ‖g x‖) * h ^ (p + 2) := by ring
      rw [hR₁_split]
      exact ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
        ((add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by dsimp only [C_I1]; ring))
    exact hi.trans_eq (by ring)
  have hnorm_R₂_int : ‖h ^ p • ∫ τ in (0 : ℝ)..h, R₂ τ‖ ≤ C_I2 * h ^ (p + 3) := by
    have hi := norm_integral_zero_le (f := R₂) hh_pos.le (C := C_I2 * h ^ 2) fun τ hτ ↦ by
      have hτ_cc : τ ∈ Set.Icc 0 h := Set.Ioc_subset_Icc_self hτ
      have hR₂_split : R₂ τ =
          -(g (xTilde τ) - g x - fderiv ℝ g x (xTilde τ - x)) -
            fderiv ℝ g x ((xTilde τ - x) - τ • f x) := by
        simp only [R₂, ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul]; abel
      have ht1 : ‖-(g (xTilde τ) - g x - fderiv ℝ g x (xTilde τ - x))‖ ≤
          (4 * L_g * M₀ ^ 2) * h ^ 2 := by
        rw [norm_neg]
        have h1 := norm_sub_fderiv_le_of_lipschitz hg_diff
          (fun u v ↦ (hg_deriv u v).trans (mul_le_mul_of_nonneg_right (le_max_left L_Dg 0)
            (norm_nonneg _))) x (xTilde τ)
        have h2 : ‖xTilde τ - x‖ ^ 2 ≤ (2 * M₀ * h) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hxTilde_xh τ hτ_cc) 2
        calc
          ‖g (xTilde τ) - g x - fderiv ℝ g x (xTilde τ - x)‖
              ≤ L_g * ‖xTilde τ - x‖ ^ 2 := h1
          _ ≤ L_g * (2 * M₀ * h) ^ 2 := mul_le_mul_of_nonneg_left h2 (le_max_right L_Dg 0)
          _ = (4 * L_g * M₀ ^ 2) * h ^ 2 := by ring
      have ht2 : ‖fderiv ℝ g x ((xTilde τ - x) - τ • f x)‖ ≤ ((K_g : ℝ) * C₃) * h ^ 2 :=
        ((fderiv ℝ g x).le_opNorm _).trans
          ((mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hg (x₀ := x))
            (hxTilde_second τ hτ_cc) (norm_nonneg _) K_g.coe_nonneg).trans_eq (by ring))
      rw [hR₂_split]
      exact (norm_sub_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by dsimp only [C_I2]; ring))
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hh_pos.le p)]
    calc
      h ^ p * ‖∫ τ in (0 : ℝ)..h, R₂ τ‖
          ≤ h ^ p * (C_I2 * h ^ 2 * h) := mul_le_mul_of_nonneg_left hi (pow_nonneg hh_pos.le p)
      _ = C_I2 * h ^ (p + 3) := by ring
  have hnorm_I3_int : ‖h ^ (p + 1) • ∫ τ in (0 : ℝ)..h, (f_next x - f_next (xTilde τ))‖ ≤
      C_I3 * h ^ (p + 3) := by
    have hi := norm_integral_zero_le (f := fun τ ↦ f_next x - f_next (xTilde τ))
      hh_pos.le (C := C_I3 * h) fun τ hτ ↦ by
        rw [norm_sub_rev]
        exact (norm_sub_of_lipschitz hf_next (xTilde τ) x).trans
          ((mul_le_mul_of_nonneg_left (hxTilde_xh τ (Set.Ioc_subset_Icc_self hτ))
            K_next.coe_nonneg).trans_eq (by dsimp only [C_I3]; ring))
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hh_pos.le (p + 1))]
    calc
      h ^ (p + 1) * ‖∫ τ in (0 : ℝ)..h, (f_next x - f_next (xTilde τ))‖
          ≤ h ^ (p + 1) * (C_I3 * h * h) :=
            mul_le_mul_of_nonneg_left hi (pow_nonneg hh_pos.le (p + 1))
      _ = C_I3 * h ^ (p + 3) := by ring
  have hflow_err : ‖(ν h + h ^ (p + 1) • g x + h ^ (p + 2) • δ_next x) - xTilde h‖ ≤
      (C_I1 + C_I2 + C_I3) * h ^ (p + 3) := by
    rw [hmaster]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add hnorm_R₁_int hnorm_R₂_int) hnorm_I3_int).trans_eq (by ring))
  have htri : (η h x + h ^ (p + 1) • N x) - xTilde h =
      (η h x - (ν h + h ^ (p + 1) • δ x + h ^ (p + 2) • δ_next x)) +
        ((ν h + h ^ (p + 1) • g x + h ^ (p + 2) • δ_next x) - xTilde h) := by
    simp only [g, smul_add]; abel
  rw [htri]
  have hCη : C_η * h ^ (p + 3) ≤ max C_η 0 * h ^ (p + 3) :=
    mul_le_mul_of_nonneg_right (le_max_left C_η 0) (pow_nonneg hh_pos.le (p + 3))
  exact (norm_add_le _ _).trans
    ((add_le_add ((hη h ⟨hh_pos, hh_h1⟩).trans hCη) hflow_err).trans_eq (by ring))

end RepairedBackwardErrorAnalysis

end

end Papers.arxiv_2504_05493
