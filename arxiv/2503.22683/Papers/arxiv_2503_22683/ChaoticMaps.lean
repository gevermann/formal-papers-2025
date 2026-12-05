module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chandra Sekhar Sanaboina, "A Novel
   Chaos-Based Cryptographic Scrambling Technique to Secure Medical Images", arXiv:2503.22683,
   https://arxiv.org/abs/2503.22683. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2503_22683.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Dynamical Analysis of the Two 2D Chaotic Maps (`arXiv:2503.22683`)

Rigorous dynamical analysis of the two discrete-time 2D maps proposed in Section III,
Equations (1) and (2) and evaluated in Section IV of `arXiv:2503.22683`.

## Main results

- **Map 1 (Equation (1))**:
  - `map1Step_fst_abs_le_two`, `map1Step_snd_sub_abs_lt`: global `x`-boundedness (`|x_{n+1}| ≤ 2`)
    and `y`-step bound (`|y_{n+1} - y_n| < |r|`).
  - `map1Step_fixedPoint_iff`, `map1Step_fixedPoint_iff_exists_int`: exact fixed-point
    classification `(0, (2k + 1)π/2)` for `r ≠ 0`.
  - `hasFDerivAt_map1Step`, `map1Jacobian_trace`, `map1Jacobian_det`: exact Fréchet derivative
    (reusing `TauCeti.Analysis.SpecialFunctions.Hyperbolic`'s `Real.hasDerivAt_tanh`) and
    Jacobian invariants.
  - `map1Jacobian_pow_mulVec_even`, `map1Jacobian_pow_quadForm_odd`,
    `map1_fixedPoint_exponential_growth`: every fixed point is strictly unstable for all `r > 0`,
    with exact exponential tangent expansion rates `1 + √r > 1` (even branch) and `√(1 + r) > 1`
    (odd branch), and both eigenvalues outside the unit disk for `r > 4` (including `r = 17`).
- **Map 2 (Equation (2))**:
  - `map2Step_fixedPoint_iff`, `map2Step_no_fixedPoint_of_mul_neg`,
    `map2Step_unique_fixedPoint_of_mul_zero`, `map2Step_fixedPoint_iff_of_pos`: complete
    fixed-point classification across all signs of `a * r`.
  - `hasFDerivAt_map2Step`, `map2Jacobian_trace`, `map2Jacobian_det`: exact Fréchet derivative,
    positive fixed-point saddle instability (`map2_pos_fixedPoint_unstable`), and negative
    fixed-point Neimark–Sacker determinant identity (`map2_neg_fixedPoint_det_pow_four`).
  - `map2Orbit_escape_lower_bound`, `map2Orbit_tendsto_atTop_of_escape`: escape-basin divergence
    criterion.
  - `paper_map2_orbit_tendsto_atTop`, `paper_map2_orbit_unbounded`: formal verification that at
    the paper's reported parameters `a = 0.5, b = 0.3, r = 2.35, x₀ = y₀ = 0.1` (Section IV),
    the simultaneous recurrence Equation (2) enters the escape basin at step `5` and diverges to
    `+∞` in both coordinates (Formalization Note 1).
  - `map2SeqOrbit_fst_eq`: the sequential Gauss–Seidel variant decouples into a 1D quartic map
    in `x`.
-/

public section

namespace Papers.arxiv_2503_22683

/-! ### Map 1 (Equation (1)): Bounds, Fixed Points, Jacobian, and Local Instability -/

/-- `Real.tanh x = 0` if and only if `x = 0`. -/
theorem tanh_eq_zero_iff (x : ℝ) : Real.tanh x = 0 ↔ x = 0 := by
  rw [Real.tanh_eq]
  have hden : 0 < Real.exp x + Real.exp (-x) := by positivity
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · have hexp : Real.exp x = Real.exp (-x) := sub_eq_zero.mp h
      have hlin : x = -x := Real.exp_injective hexp
      linarith
    · linarith
  · intro hx
    left
    simp [hx]

/-- Absolute value of `Real.tanh x` is strictly less than `1`. -/
theorem abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  rw [abs_lt]
  refine ⟨?_, Real.tanh_lt_one x⟩
  have h := Real.tanh_lt_one (-x)
  rw [Real.tanh_neg] at h
  linarith

/-- For every parameter `r` and state `p`, the next `x`-coordinate of Map 1 (Equation (1)) lies
in `[-2, 2]`. -/
theorem map1Step_fst_abs_le_two (r : ℝ) (p : ℝ × ℝ) :
    |(map1Step r p).1| ≤ 2 := by
  rw [map1Step_fst]
  calc
    |Real.sin p.1 + Real.cos p.2| ≤ |Real.sin p.1| + |Real.cos p.2| := abs_add_le _ _
    _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one p.1) (Real.abs_cos_le_one p.2)
    _ = 2 := by norm_num

/-- Every iterate `n ≥ 1` of Map 1 (Equation (1)) satisfies `|x_n| ≤ 2`. -/
theorem map1Orbit_fst_abs_le_two (r : ℝ) (p₀ : ℝ × ℝ) {n : ℕ} (hn : 0 < n) :
    |(map1Orbit r p₀ n).1| ≤ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [map1Orbit_succ]
  exact map1Step_fst_abs_le_two r (map1Orbit r p₀ m)

/-- For `r ≠ 0`, each iteration of Map 1 shifts `y` by strictly less than `|r|`. -/
theorem map1Step_snd_sub_abs_lt {r : ℝ} (hr : r ≠ 0) (p : ℝ × ℝ) :
    |(map1Step r p).2 - p.2| < |r| := by
  rw [map1Step_snd]
  have hsub : p.2 - r * Real.tanh p.1 - p.2 = -(r * Real.tanh p.1) := by ring
  rw [hsub, abs_neg, abs_mul]
  have hrpos : 0 < |r| := abs_pos.mpr hr
  calc
    |r| * |Real.tanh p.1| < |r| * 1 := mul_lt_mul_of_pos_left (abs_tanh_lt_one p.1) hrpos
    _ = |r| := mul_one _

/-- Fixed-point characterization for Map 1 (Equation (1)): for `r ≠ 0`, `p` is fixed iff
`p.1 = 0` and `cos p.2 = 0`. -/
theorem map1Step_fixedPoint_iff {r : ℝ} (hr : r ≠ 0) (p : ℝ × ℝ) :
    map1Step r p = p ↔ p.1 = 0 ∧ Real.cos p.2 = 0 := by
  constructor
  · intro h
    have h1 : Real.sin p.1 + Real.cos p.2 = p.1 := by
      simpa [map1Step_fst] using congrArg Prod.fst h
    have h2 : p.2 - r * Real.tanh p.1 = p.2 := by
      simpa [map1Step_snd] using congrArg Prod.snd h
    have hrt : r * Real.tanh p.1 = 0 := by linarith
    have ht : Real.tanh p.1 = 0 := (mul_eq_zero.mp hrt).resolve_left hr
    have hx : p.1 = 0 := (tanh_eq_zero_iff p.1).mp ht
    refine ⟨hx, ?_⟩
    rw [hx, Real.sin_zero, zero_add] at h1
    exact h1
  · rintro ⟨hx, hcos⟩
    ext
    · simp [hx, hcos]
    · simp [hx, Real.tanh_zero]

/-- Explicit integer-indexed fixed-point classification for Map 1 (Equation (1)):
for `r ≠ 0`, the fixed points are precisely `(0, (2k + 1)π / 2)` for `k ∈ ℤ`. -/
theorem map1Step_fixedPoint_iff_exists_int {r : ℝ} (hr : r ≠ 0) (p : ℝ × ℝ) :
    map1Step r p = p ↔ p.1 = 0 ∧ ∃ k : ℤ, p.2 = (2 * k + 1) * Real.pi / 2 := by
  rw [map1Step_fixedPoint_iff hr p, Real.cos_eq_zero_iff]

/-- Jacobian matrix `DT₁(r; x, y)` of Map 1 (Equation (1)). -/
noncomputable def map1Jacobian (r : ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Real.cos p.1
    | 0, 1 => -Real.sin p.2
    | 1, 0 => -r / Real.cosh p.1 ^ 2
    | 1, 1 => 1

/-- Fréchet derivative `DT₁(r; x, y) : ℝ × ℝ →L[ℝ] ℝ × ℝ` of Map 1 (Equation (1)). -/
noncomputable def map1FDeriv (r : ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let fstL := ContinuousLinearMap.fst ℝ ℝ ℝ
  let sndL := ContinuousLinearMap.snd ℝ ℝ ℝ
  ((Real.cos p.1) • fstL + (-Real.sin p.2) • sndL).prod
    ((-r / Real.cosh p.1 ^ 2) • fstL + sndL)

/-- Exact Fréchet differentiability of Map 1 (Equation (1)) at every point `(x, y) ∈ ℝ²`,
reusing `Real.hasDerivAt_tanh` from `TauCeti.Analysis.SpecialFunctions.Hyperbolic`. -/
theorem hasFDerivAt_map1Step (r : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (map1Step r) (map1FDeriv r p) p := by
  have hfun : map1Step r =
      fun q : ℝ × ℝ ↦ (Real.sin q.1 + Real.cos q.2, q.2 - r * Real.tanh q.1) := by
    funext q
    exact Prod.ext (map1Step_fst r q) (map1Step_snd r q)
  rw [hfun]
  have hfst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  have hsin := (Real.hasDerivAt_sin p.1).comp_hasFDerivAt p hfst
  have hcos := (Real.hasDerivAt_cos p.2).comp_hasFDerivAt p hsnd
  have htanh := (Real.hasDerivAt_tanh p.1).comp_hasFDerivAt p hfst
  have hrtanh := htanh.const_mul r
  have h1 := hsin.add hcos
  have h2_raw := hsnd.sub hrtanh
  have h2_eq :
      ContinuousLinearMap.snd ℝ ℝ ℝ -
          r • ((1 / Real.cosh p.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) =
        (-r / Real.cosh p.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ContinuousLinearMap.snd ℝ ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_add,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [h2_eq] at h2_raw
  exact h1.prodMk h2_raw

/-- Consistency between `map1FDeriv` and matrix-vector multiplication by `map1Jacobian`. -/
theorem map1FDeriv_apply_eq_mulVec (r : ℝ) (p : ℝ × ℝ) (v : Fin 2 → ℝ) :
    map1FDeriv r p (v 0, v 1) =
      (Matrix.mulVec (map1Jacobian r p) v 0, Matrix.mulVec (map1Jacobian r p) v 1) := by
  ext
  · simp [map1FDeriv, map1Jacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [map1FDeriv, map1Jacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Trace of the Jacobian of Map 1: `tr(DT₁(r; x, y)) = cos x + 1`. -/
theorem map1Jacobian_trace (r : ℝ) (p : ℝ × ℝ) :
    Matrix.trace (map1Jacobian r p) = Real.cos p.1 + 1 := by
  rw [Matrix.trace_fin_two]
  simp [map1Jacobian]

/-- Determinant of the Jacobian of Map 1: `det(DT₁(r; x, y)) = cos x - r sin y / cosh² x`. -/
theorem map1Jacobian_det (r : ℝ) (p : ℝ × ℝ) :
    Matrix.det (map1Jacobian r p) = Real.cos p.1 - r * Real.sin p.2 / Real.cosh p.1 ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [map1Jacobian, Matrix.of_apply]
  ring

/-- At any fixed point `(0, y)` of Map 1, `tr(DT₁) = 2` and `det(DT₁) = 1 - r sin y`. -/
theorem map1Jacobian_fixedPoint_invariants {r : ℝ} (hr : r ≠ 0) {p : ℝ × ℝ}
    (hp : map1Step r p = p) :
    Matrix.trace (map1Jacobian r p) = 2 ∧
      Matrix.det (map1Jacobian r p) = 1 - r * Real.sin p.2 := by
  have hx : p.1 = 0 := ((map1Step_fixedPoint_iff hr p).mp hp).1
  constructor
  · rw [map1Jacobian_trace, hx, Real.cos_zero]
    norm_num
  · rw [map1Jacobian_det, hx, Real.cos_zero, Real.cosh_zero]
    ring

/-- Even fixed-point branch (`x = 0, sin y = 1`): `![1, -√r]` is an exact eigenvector of
`map1Jacobian r p` with eigenvalue `1 + √r > 1` for all `r > 0`. -/
theorem map1Jacobian_mulVec_even_pos {r : ℝ} (hr : 0 < r) {p : ℝ × ℝ}
    (hx : p.1 = 0) (hsin : Real.sin p.2 = 1) :
    Matrix.mulVec (map1Jacobian r p) ![1, -Real.sqrt r] =
      (1 + Real.sqrt r) • ![1, -Real.sqrt r] := by
  have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt (le_of_lt hr)
  ext i
  fin_cases i
  · simp [map1Jacobian, hx, hsin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp only [map1Jacobian, hx, hsin, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.cosh_zero, one_pow, div_one]
    nlinarith [hsq]

/-- Even fixed-point branch (`x = 0, sin y = 1`): second eigenvector `![1, √r]` with eigenvalue
`1 - √r` (satisfying `|1 - √r| > 1` for `r > 4`, including the paper's `r = 17`). -/
theorem map1Jacobian_mulVec_even_neg {r : ℝ} (hr : 0 < r) {p : ℝ × ℝ}
    (hx : p.1 = 0) (hsin : Real.sin p.2 = 1) :
    Matrix.mulVec (map1Jacobian r p) ![1, Real.sqrt r] =
      (1 - Real.sqrt r) • ![1, Real.sqrt r] := by
  have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt (le_of_lt hr)
  ext i
  fin_cases i
  · simp only [map1Jacobian, hx, hsin, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue, Fin.zero_eta,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.cos_zero]
    ring
  · simp only [map1Jacobian, hx, hsin, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.cosh_zero, one_pow, div_one]
    nlinarith [hsq]

/-- Exact `n`-step exponential growth along the unstable eigenvector on the even fixed-point
branch of Map 1. -/
theorem map1Jacobian_pow_mulVec_even {r : ℝ} (hr : 0 < r) {p : ℝ × ℝ}
    (hx : p.1 = 0) (hsin : Real.sin p.2 = 1) (n : ℕ) :
    Matrix.mulVec ((map1Jacobian r p) ^ n) ![1, -Real.sqrt r] =
      (1 + Real.sqrt r) ^ n • ![1, -Real.sqrt r] := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (map1Jacobian r p) k, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
      map1Jacobian_mulVec_even_pos hr hx hsin, smul_smul, pow_succ']
    ring_nf

/-- Odd fixed-point branch (`x = 0, sin y = -1`): the Jacobian expands the weighted quadratic form
`r * v₀² + v₁²` by the exact factor `1 + r > 1` at every step. -/
theorem map1Jacobian_quadForm_odd {r : ℝ} {p : ℝ × ℝ}
    (hx : p.1 = 0) (hsin : Real.sin p.2 = -1) (v : Fin 2 → ℝ) :
    r * Matrix.mulVec (map1Jacobian r p) v 0 ^ 2 + Matrix.mulVec (map1Jacobian r p) v 1 ^ 2 =
      (1 + r) * (r * v 0 ^ 2 + v 1 ^ 2) := by
  simp only [map1Jacobian, hx, hsin, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Fin.isValue, Real.cos_zero, Real.cosh_zero, one_pow, div_one]
  ring

/-- Exact `n`-step weighted quadratic dilation `(1 + r)^n` on the odd fixed-point branch of Map 1,
giving positive Lyapunov exponent `½ log(1 + r) > 0` for every nonzero tangent vector. -/
theorem map1Jacobian_pow_quadForm_odd {r : ℝ} {p : ℝ × ℝ}
    (hx : p.1 = 0) (hsin : Real.sin p.2 = -1) (v : Fin 2 → ℝ) (n : ℕ) :
    r * Matrix.mulVec ((map1Jacobian r p) ^ n) v 0 ^ 2 +
        Matrix.mulVec ((map1Jacobian r p) ^ n) v 1 ^ 2 =
      (1 + r) ^ n * (r * v 0 ^ 2 + v 1 ^ 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (map1Jacobian r p) k, ← Matrix.mulVec_mulVec,
      map1Jacobian_quadForm_odd hx hsin, ih, pow_succ']
    ring

/-- Unified local instability theorem for Map 1 (Equation (1)): for every `r > 0` and every fixed
point `p` of `map1Step r`, the linearized tangent dynamics expands exponentially along an explicit
nonzero vector, with positive Lyapunov exponent `log μ > 0`. -/
theorem map1_fixedPoint_exponential_growth {r : ℝ} (hr : 0 < r) {p : ℝ × ℝ}
    (hp : map1Step r p = p) :
    ∃ (μ : ℝ) (v : Fin 2 → ℝ), 1 < μ ∧ 0 < Real.log μ ∧ v ≠ 0 ∧
      ∀ n : ℕ,
        r * Matrix.mulVec ((map1Jacobian r p) ^ n) v 0 ^ 2 +
            Matrix.mulVec ((map1Jacobian r p) ^ n) v 1 ^ 2 =
          μ ^ (2 * n) * (r * v 0 ^ 2 + v 1 ^ 2) := by
  have ⟨hx, hcos⟩ := (map1Step_fixedPoint_iff (ne_of_gt hr) p).mp hp
  rcases Real.cos_eq_zero_iff_sin_eq.mp hcos with hsin | hsin
  · refine ⟨1 + Real.sqrt r, ![1, -Real.sqrt r], ?_, ?_, ?_, ?_⟩
    · linarith [Real.sqrt_pos.mpr hr]
    · exact Real.log_pos (by linarith [Real.sqrt_pos.mpr hr])
    · intro h0
      have hval := congrFun h0 0
      simp at hval
    · intro n
      rw [map1Jacobian_pow_mulVec_even hr hx hsin n]
      simp only [Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [mul_comm 2 n, pow_mul]
      ring
  · refine ⟨Real.sqrt (1 + r), ![1, 0], ?_, ?_, ?_, ?_⟩
    · have h1 : (1 : ℝ) < 1 + r := by linarith
      calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt (1 + r) := Real.sqrt_lt_sqrt zero_le_one h1
    · apply Real.log_pos
      calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt (1 + r) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
    · intro h0
      have hval := congrFun h0 0
      simp at hval
    · intro n
      rw [map1Jacobian_pow_quadForm_odd hx hsin ![1, 0] n, pow_mul,
        Real.sq_sqrt (by linarith)]

/-- At the paper's chosen parameter `r₁ = 17` (`paperChaoticSeed.r₁`), both eigenvalues on the
even fixed-point branch satisfy `|λ| > 1` (hyperbolic repeller) and on the odd branch
`det J = 18`. -/
theorem paper_map1_fixedPoint_hyperbolic_repeller {p : ℝ × ℝ}
    (hp : map1Step paperChaoticSeed.r₁ p = p) :
    (Real.sin p.2 = 1 →
      1 < |1 + Real.sqrt paperChaoticSeed.r₁| ∧ 1 < |1 - Real.sqrt paperChaoticSeed.r₁|) ∧
    (Real.sin p.2 = -1 → Matrix.det (map1Jacobian paperChaoticSeed.r₁ p) = 18) := by
  have hr : paperChaoticSeed.r₁ = 17 := paperChaoticSeed_r₁
  have hsqrt_gt : (4 : ℝ) < Real.sqrt 17 := by
    have h16 : (16 : ℝ) < 17 := by norm_num
    calc
      (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ = Real.sqrt 16 := by norm_num
      _ < Real.sqrt 17 := Real.sqrt_lt_sqrt (by norm_num) h16
  constructor
  · intro _
    rw [hr]
    constructor
    · rw [abs_of_pos (by linarith)]
      linarith
    · rw [abs_of_neg (by linarith)]
      linarith
  · intro hsin
    have hinv := (map1Jacobian_fixedPoint_invariants (by rw [hr]; norm_num) hp).2
    rw [hinv, hsin, hr]
    norm_num

/-! ### Map 2 (Equation (2)): Fixed Points, Jacobian, Stability, and Escape Divergence -/

/-- Exact fixed-point characterization for Map 2 (Equation (2)): `p` is fixed iff
`p.2 = b * p.1 ^ 2` and `p.2 ^ 2 = a * r`. -/
theorem map2Step_fixedPoint_iff (a b r : ℝ) (p : ℝ × ℝ) :
    map2Step a b r p = p ↔ p.2 = b * p.1 ^ 2 ∧ p.2 ^ 2 = a * r := by
  constructor
  · intro h
    have h1 : p.1 + p.2 ^ 2 - a * r = p.1 := by
      simpa [map2Step_fst] using congrArg Prod.fst h
    have h2 : b * p.1 ^ 2 = p.2 := by
      simpa [map2Step_snd] using congrArg Prod.snd h
    exact ⟨h2.symm, by linarith⟩
  · rintro ⟨hy, hsq⟩
    ext
    · simp only [map2Step_fst]
      linarith
    · simp only [map2Step_snd]
      exact hy.symm

/-- When `a * r < 0`, Map 2 (Equation (2)) has no real fixed points. -/
theorem map2Step_no_fixedPoint_of_mul_neg {a b r : ℝ} (har : a * r < 0) (p : ℝ × ℝ) :
    map2Step a b r p ≠ p := by
  intro h
  have hsq : p.2 ^ 2 = a * r := ((map2Step_fixedPoint_iff a b r p).mp h).2
  nlinarith [sq_nonneg p.2]

/-- When `a * r = 0` and `b ≠ 0`, Map 2 (Equation (2)) has `(0, 0)` as its unique fixed point. -/
theorem map2Step_unique_fixedPoint_of_mul_zero {a b r : ℝ} (har : a * r = 0) (hb : b ≠ 0)
    (p : ℝ × ℝ) :
    map2Step a b r p = p ↔ p = (0, 0) := by
  rw [map2Step_fixedPoint_iff, har]
  constructor
  · rintro ⟨hy, hsq⟩
    have hy0 : p.2 = 0 := sq_eq_zero_iff.mp hsq
    rw [hy0] at hy
    have hx2 : p.1 ^ 2 = 0 := (mul_eq_zero.mp hy.symm).resolve_left hb
    have hx0 : p.1 = 0 := sq_eq_zero_iff.mp hx2
    exact Prod.ext hx0 hy0
  · intro hp
    subst hp
    simp

/-- For `b > 0` and `a * r > 0`, Map 2 (Equation (2)) has exactly two real fixed points
`(±√(√(a * r) / b), √(a * r))`. -/
theorem map2Step_fixedPoint_iff_of_pos {a b r : ℝ} (hb : 0 < b) (har : 0 < a * r) (p : ℝ × ℝ) :
    map2Step a b r p = p ↔
      p = (Real.sqrt (Real.sqrt (a * r) / b), Real.sqrt (a * r)) ∨
        p = (-Real.sqrt (Real.sqrt (a * r) / b), Real.sqrt (a * r)) := by
  set yStar := Real.sqrt (a * r)
  set xStar := Real.sqrt (yStar / b)
  have hyStar_pos : 0 < yStar := Real.sqrt_pos.mpr har
  have hyStar_sq : yStar ^ 2 = a * r := Real.sq_sqrt (le_of_lt har)
  have hxStar_sq : xStar ^ 2 = yStar / b :=
    Real.sq_sqrt (div_nonneg (le_of_lt hyStar_pos) (le_of_lt hb))
  rw [map2Step_fixedPoint_iff]
  constructor
  · rintro ⟨hy, hsq⟩
    have hy_nonneg : 0 ≤ p.2 := by
      rw [hy]
      exact mul_nonneg (le_of_lt hb) (sq_nonneg p.1)
    have hy_eq : p.2 = yStar := by
      have : p.2 ^ 2 = yStar ^ 2 := by rw [hsq, hyStar_sq]
      nlinarith [sq_nonneg (p.2 - yStar)]
    have hx2 : p.1 ^ 2 = xStar ^ 2 := by
      rw [hxStar_sq, eq_div_iff (ne_of_gt hb)]
      linarith [hy, hy_eq]
    have hx_cases : p.1 = xStar ∨ p.1 = -xStar := sq_eq_sq_iff_eq_or_eq_neg.mp hx2
    rcases hx_cases with hx | hx
    · left; exact Prod.ext hx hy_eq
    · right; exact Prod.ext hx hy_eq
  · rintro (rfl | rfl)
    · refine ⟨?_, hyStar_sq⟩
      simp only
      rw [hxStar_sq, mul_div_cancel₀ _ (ne_of_gt hb)]
    · refine ⟨?_, hyStar_sq⟩
      simp only [neg_sq]
      rw [hxStar_sq, mul_div_cancel₀ _ (ne_of_gt hb)]

/-- Jacobian matrix `DT₂(a, b, r; x, y)` of Map 2 (Equation (2)). -/
def map2Jacobian (b : ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 2 * p.2
    | 1, 0 => 2 * b * p.1
    | 1, 1 => 0

/-- Fréchet derivative `DT₂(a, b, r; x, y) : ℝ × ℝ →L[ℝ] ℝ × ℝ` of Map 2 (Equation (2)). -/
noncomputable def map2FDeriv (b : ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let fstL := ContinuousLinearMap.fst ℝ ℝ ℝ
  let sndL := ContinuousLinearMap.snd ℝ ℝ ℝ
  (fstL + (2 * p.2) • sndL).prod ((2 * b * p.1) • fstL)

/-- Exact Fréchet differentiability of Map 2 (Equation (2)) at every `(x, y) ∈ ℝ²`. -/
theorem hasFDerivAt_map2Step (a b r : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (map2Step a b r) (map2FDeriv b p) p := by
  have hfun : map2Step a b r = fun q : ℝ × ℝ ↦ (q.1 + q.2 ^ 2 - a * r, b * q.1 ^ 2) := by
    funext q
    exact Prod.ext (map2Step_fst a b r q) (map2Step_snd a b r q)
  rw [hfun]
  have hfst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  have hy2 := (hasDerivAt_pow 2 p.2).comp_hasFDerivAt p hsnd
  have hx2 := (hasDerivAt_pow 2 p.1).comp_hasFDerivAt p hfst
  have h1_raw := (hfst.add hy2).sub_const (a * r)
  have h2_raw := hx2.const_mul b
  have h1_eq :
      ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((2 : ℕ) * p.2 ^ (2 - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ =
        ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [FunLike.coe_add, FunLike.coe_smul,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have h2_eq :
      b • (((2 : ℕ) * p.1 ^ (2 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) =
        (2 * b * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [FunLike.coe_smul, ContinuousLinearMap.coe_fst',
      Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  rw [h1_eq] at h1_raw
  rw [h2_eq] at h2_raw
  exact h1_raw.prodMk h2_raw

/-- Consistency between `map2FDeriv` and matrix-vector multiplication by `map2Jacobian`. -/
theorem map2FDeriv_apply_eq_mulVec (b : ℝ) (p : ℝ × ℝ) (v : Fin 2 → ℝ) :
    map2FDeriv b p (v 0, v 1) =
      (Matrix.mulVec (map2Jacobian b p) v 0, Matrix.mulVec (map2Jacobian b p) v 1) := by
  ext
  · simp [map2FDeriv, map2Jacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [map2FDeriv, map2Jacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Trace of the Jacobian of Map 2 is identically `1`. -/
theorem map2Jacobian_trace (b : ℝ) (p : ℝ × ℝ) :
    Matrix.trace (map2Jacobian b p) = 1 := by
  rw [Matrix.trace_fin_two]
  simp [map2Jacobian]

/-- Determinant of the Jacobian of Map 2: `det(DT₂(a, b, r; x, y)) = -4 b x y`. -/
theorem map2Jacobian_det (b : ℝ) (p : ℝ × ℝ) :
    Matrix.det (map2Jacobian b p) = -4 * b * p.1 * p.2 := by
  rw [Matrix.det_fin_two]
  simp only [map2Jacobian, Matrix.of_apply]
  ring

/-- Positive fixed point `(√(√(a r) / b), √(a r))` of Map 2 for `b > 0, a * r > 0`. -/
noncomputable def map2PosFixedPoint (a b r : ℝ) : ℝ × ℝ :=
  (Real.sqrt (Real.sqrt (a * r) / b), Real.sqrt (a * r))

/-- Negative fixed point `(-√(√(a r) / b), √(a r))` of Map 2 for `b > 0, a * r > 0`. -/
noncomputable def map2NegFixedPoint (a b r : ℝ) : ℝ × ℝ :=
  (-Real.sqrt (Real.sqrt (a * r) / b), Real.sqrt (a * r))

/-- Unstable real eigenvalue `(1 + √(1 + 16 b x y)) / 2` of `map2Jacobian b (x, y)` in the
positive quadrant (`b > 0, x > 0, y > 0`). -/
noncomputable def map2PosEigenvalue (b : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 + Real.sqrt (1 + 16 * b * p.1 * p.2)) / 2

/-- At any positive-quadrant point `(x, y)` with `b > 0` (in particular at the positive fixed
point `map2PosFixedPoint a b r`), `map2Jacobian b (x, y)` has real eigenvalue
`map2PosEigenvalue b (x, y) > 1`, proving the positive fixed point is always hyperbolic unstable. -/
theorem map2_pos_fixedPoint_unstable {b : ℝ} (hb : 0 < b) {p : ℝ × ℝ}
    (hx : 0 < p.1) (hy : 0 < p.2) :
    1 < map2PosEigenvalue b p ∧
      Matrix.mulVec (map2Jacobian b p) ![map2PosEigenvalue b p, 2 * b * p.1] =
        map2PosEigenvalue b p • ![map2PosEigenvalue b p, 2 * b * p.1] := by
  simp only [map2PosEigenvalue]
  have hd : 0 < 16 * b * p.1 * p.2 := by positivity
  have hsqrt_gt : (1 : ℝ) < Real.sqrt (1 + 16 * b * p.1 * p.2) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + 16 * b * p.1 * p.2) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hsq : Real.sqrt (1 + 16 * b * p.1 * p.2) ^ 2 = 1 + 16 * b * p.1 * p.2 :=
    Real.sq_sqrt (by linarith)
  refine ⟨by linarith, ?_⟩
  ext i
  fin_cases i
  · simp only [map2Jacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Pi.smul_apply, smul_eq_mul, Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [hsq]
  · simp only [map2Jacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Pi.smul_apply, smul_eq_mul, Fin.isValue, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

/-- Exact fourth-power determinant identity at the negative fixed point `map2NegFixedPoint a b r`:
`det(J)^4 = 256 b^2 (a r)^3`, characterizing the Neimark–Sacker stability boundary `det(J) = 1`. -/
theorem map2_neg_fixedPoint_det_pow_four {a b r : ℝ} (hb : 0 < b) (har : 0 < a * r) :
    0 < Matrix.det (map2Jacobian b (map2NegFixedPoint a b r)) ∧
      (Matrix.det (map2Jacobian b (map2NegFixedPoint a b r))) ^ 4 =
        256 * b ^ 2 * (a * r) ^ 3 := by
  simp only [map2NegFixedPoint]
  set yStar := Real.sqrt (a * r)
  set xStar := Real.sqrt (yStar / b)
  have hy_pos : 0 < yStar := Real.sqrt_pos.mpr har
  have hx_pos : 0 < xStar := Real.sqrt_pos.mpr (div_pos hy_pos hb)
  have hy_sq : yStar ^ 2 = a * r := Real.sq_sqrt (le_of_lt har)
  have hx_sq : xStar ^ 2 = yStar / b := Real.sq_sqrt (div_nonneg (le_of_lt hy_pos) (le_of_lt hb))
  have hdet : Matrix.det (map2Jacobian b (-xStar, yStar)) = 4 * b * xStar * yStar := by
    rw [map2Jacobian_det]
    ring
  rw [hdet]
  refine ⟨by positivity, ?_⟩
  have hbx : b * xStar ^ 2 = yStar := by
    rw [hx_sq, mul_div_cancel₀ _ (ne_of_gt hb)]
  calc
    (4 * b * xStar * yStar) ^ 4 = 256 * b ^ 2 * (b * xStar ^ 2) ^ 2 * yStar ^ 4 := by ring
    _ = 256 * b ^ 2 * yStar ^ 2 * (yStar ^ 2) ^ 2 := by rw [hbx]; ring
    _ = 256 * b ^ 2 * (a * r) ^ 3 := by rw [hy_sq]; ring

/-- General escape-basin invariant for Map 2 (Equation (2)): once `x₀ ≥ M` and `y₀ ≥ yMin ≥ 0`
with `b * M^2 ≥ yMin` and `yMin^2 ≥ a * r + δ` (`δ > 0`), the `x`-coordinate grows by at least
`δ` per iteration while `y` stays above `yMin`. -/
theorem map2Orbit_escape_lower_bound {a b r M yMin δ : ℝ}
    (hb : 0 < b) (hM_pos : 0 < M) (hyMin_nonneg : 0 ≤ yMin) (hδ : 0 < δ)
    (hy_trap : yMin ≤ b * M ^ 2) (hstep : a * r + δ ≤ yMin ^ 2)
    {p₀ : ℝ × ℝ} (hx₀ : M ≤ p₀.1) (hy₀ : yMin ≤ p₀.2) :
    ∀ n : ℕ,
      M + n * δ ≤ (map2Orbit a b r p₀ n).1 ∧ yMin ≤ (map2Orbit a b r p₀ n).2 := by
  intro n
  induction n with
  | zero =>
    simpa using And.intro hx₀ hy₀
  | succ k ih =>
    rcases ih with ⟨hxk, hyk⟩
    have hx_ge_M : M ≤ (map2Orbit a b r p₀ k).1 := by
      have hkn : (0 : ℝ) ≤ (k : ℝ) * δ := by positivity
      linarith
    have hy2_ge : yMin ^ 2 ≤ (map2Orbit a b r p₀ k).2 ^ 2 := by
      nlinarith
    rw [map2Orbit_succ, map2Step_fst, map2Step_snd]
    constructor
    · push_cast
      linarith
    · have hsq_le : M ^ 2 ≤ (map2Orbit a b r p₀ k).1 ^ 2 := by nlinarith
      nlinarith

/-- Any orbit of Map 2 (Equation (2)) entering the escape basin diverges to `+∞` in both
coordinates. -/
theorem map2Orbit_tendsto_atTop_of_escape {a b r M yMin δ : ℝ}
    (hb : 0 < b) (hM_pos : 0 < M) (hyMin_nonneg : 0 ≤ yMin) (hδ : 0 < δ)
    (hy_trap : yMin ≤ b * M ^ 2) (hstep : a * r + δ ≤ yMin ^ 2)
    {p₀ : ℝ × ℝ} (hx₀ : M ≤ p₀.1) (hy₀ : yMin ≤ p₀.2) :
    Filter.Tendsto (fun n ↦ (map2Orbit a b r p₀ n).1) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n ↦ (map2Orbit a b r p₀ n).2) Filter.atTop Filter.atTop := by
  have hlb := map2Orbit_escape_lower_bound hb hM_pos hyMin_nonneg hδ hy_trap hstep hx₀ hy₀
  have hx_tendsto :
      Filter.Tendsto (fun n ↦ (map2Orbit a b r p₀ n).1) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    obtain ⟨N, hN⟩ := exists_nat_gt ((B - M) / δ)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hnR : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hBM : B - M < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
    have h1 := (hlb n).1
    nlinarith
  have hy_tendsto :
      Filter.Tendsto (fun n ↦ (map2Orbit a b r p₀ n).2) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hx_tendsto (max 1 (B / b))
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hm : N ≤ m := Nat.le_of_succ_le_succ hn
    have hxm : max 1 (B / b) ≤ (map2Orbit a b r p₀ m).1 := hN m hm
    have hx1 : 1 ≤ (map2Orbit a b r p₀ m).1 := le_trans (le_max_left _ _) hxm
    have hxB : B / b ≤ (map2Orbit a b r p₀ m).1 := le_trans (le_max_right _ _) hxm
    rw [map2Orbit_succ, map2Step_snd]
    have hsq_ge : (map2Orbit a b r p₀ m).1 ≤ (map2Orbit a b r p₀ m).1 ^ 2 := by nlinarith
    have hbB : B ≤ b * (map2Orbit a b r p₀ m).1 := by
      have := (div_le_iff₀ hb).mp hxB
      linarith
    nlinarith
  exact ⟨hx_tendsto, hy_tendsto⟩

/-- Formalization Note 1 (Map 2 divergence at the paper's parameters, Section IV):
at `a = 0.5, b = 0.3, r = 2.35` and `(x₀, y₀) = (0.1, 0.1)`, the 5th iterate of simultaneous
Equation (2) already satisfies `x₅ ≥ 7` and `y₅ ≥ 7/5`. -/
theorem paper_map2_step5_enters_escape :
    7 ≤ (map2Orbit paperChaoticSeed.a paperChaoticSeed.b paperChaoticSeed.r₂
      (paperChaoticSeed.x₀₂, paperChaoticSeed.y₀₂) 5).1 ∧
    7 / 5 ≤ (map2Orbit paperChaoticSeed.a paperChaoticSeed.b paperChaoticSeed.r₂
      (paperChaoticSeed.x₀₂, paperChaoticSeed.y₀₂) 5).2 := by
  simp only [paperChaoticSeed_a, paperChaoticSeed_b, paperChaoticSeed_r₂,
    paperChaoticSeed_x₀₂, paperChaoticSeed_y₀₂, map2Orbit_succ, map2Orbit_zero,
    map2Step_fst, map2Step_snd]
  constructor <;> norm_num

/-- Formalization Note 1 (Map 2 escape theorem at `paperChaoticSeed`, Section IV):
under the simultaneous recurrence Equation (2) at the paper's stated parameters, both `x_n` and
`y_n` diverge to `+∞`. -/
theorem paper_map2_orbit_tendsto_atTop :
    Filter.Tendsto
      (fun n ↦ (map2Orbit paperChaoticSeed.a paperChaoticSeed.b paperChaoticSeed.r₂
        (paperChaoticSeed.x₀₂, paperChaoticSeed.y₀₂) n).1) Filter.atTop Filter.atTop ∧
    Filter.Tendsto
      (fun n ↦ (map2Orbit paperChaoticSeed.a paperChaoticSeed.b paperChaoticSeed.r₂
        (paperChaoticSeed.x₀₂, paperChaoticSeed.y₀₂) n).2) Filter.atTop Filter.atTop := by
  set p5 := map2Orbit paperChaoticSeed.a paperChaoticSeed.b paperChaoticSeed.r₂
    (paperChaoticSeed.x₀₂, paperChaoticSeed.y₀₂) 5
  have h5 := paper_map2_step5_enters_escape
  have hesc := map2Orbit_tendsto_atTop_of_escape (a := paperChaoticSeed.a)
    (b := paperChaoticSeed.b) (r := paperChaoticSeed.r₂) (M := 7) (yMin := 7 / 5) (δ := 1 / 2)
    (by simp only [paperChaoticSeed_b]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [paperChaoticSeed_b]; norm_num)
    (by simp only [paperChaoticSeed_a, paperChaoticSeed_r₂]; norm_num) h5.1 h5.2
  have hshift : ∀ k : ℕ,
      map2Orbit paperChaoticSeed.a paperChaoticSeed.b paperChaoticSeed.r₂
        (paperChaoticSeed.x₀₂, paperChaoticSeed.y₀₂) (k + 5) =
      map2Orbit paperChaoticSeed.a paperChaoticSeed.b paperChaoticSeed.r₂ p5 k := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.zero_add, map2Orbit_zero, p5]
    | succ j ih =>
      have hidx : j + 1 + 5 = (j + 5) + 1 := by omega
      rw [hidx, map2Orbit_succ, ih, ← map2Orbit_succ]
  constructor
  · rw [← Filter.tendsto_add_atTop_iff_nat 5]
    have hfun : (fun n ↦ (map2Orbit paperChaoticSeed.a paperChaoticSeed.b paperChaoticSeed.r₂
        (paperChaoticSeed.x₀₂, paperChaoticSeed.y₀₂) (n + 5)).1) =
        (fun n ↦ (map2Orbit paperChaoticSeed.a paperChaoticSeed.b paperChaoticSeed.r₂ p5 n).1) :=
      funext fun n ↦ congrArg Prod.fst (hshift n)
    rw [hfun]
    exact hesc.1
  · rw [← Filter.tendsto_add_atTop_iff_nat 5]
    have hfun : (fun n ↦ (map2Orbit paperChaoticSeed.a paperChaoticSeed.b paperChaoticSeed.r₂
        (paperChaoticSeed.x₀₂, paperChaoticSeed.y₀₂) (n + 5)).2) =
        (fun n ↦ (map2Orbit paperChaoticSeed.a paperChaoticSeed.b paperChaoticSeed.r₂ p5 n).2) :=
      funext fun n ↦ congrArg Prod.snd (hshift n)
    rw [hfun]
    exact hesc.2

/-- Corollary (Formalization Note 1): the simultaneous Equation (2) orbit at the paper's parameters
is unbounded (cannot remain inside any bounded chaotic attractor). -/
theorem paper_map2_orbit_unbounded :
    ¬ ∃ B : ℝ, ∀ n : ℕ,
      |(map2Orbit paperChaoticSeed.a paperChaoticSeed.b paperChaoticSeed.r₂
        (paperChaoticSeed.x₀₂, paperChaoticSeed.y₀₂) n).1| ≤ B := by
  rintro ⟨B, hB⟩
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp paper_map2_orbit_tendsto_atTop.1 (B + 1)
  have hge := hN N le_rfl
  have hle := (abs_le.mp (hB N)).2
  linarith

/-- Under the sequential (Gauss–Seidel) update `map2SeqStep`, the `x`-coordinate decouples into
a 1D quartic iteration `x ↦ x + b² x⁴ - a r` independent of `y₀`. -/
theorem map2SeqOrbit_fst_eq (a b r : ℝ) (p₀ : ℝ × ℝ) (n : ℕ) :
    (map2SeqOrbit a b r p₀ n).1 = (fun x ↦ x + b ^ 2 * x ^ 4 - a * r)^[n] p₀.1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [map2SeqOrbit_succ, map2SeqStep_fst, Function.iterate_succ_apply', ← ih]
    ring

end Papers.arxiv_2503_22683
