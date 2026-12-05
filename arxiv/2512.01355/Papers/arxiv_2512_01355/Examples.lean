module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kisun Lee, "A priori bounds for certified
   Krawczyk homotopy tracking", arXiv:2512.01355, https://arxiv.org/abs/2512.01355. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01355.Complexity
public import Papers.arxiv_2512_01355.AlphaRadius
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Univariate Validation Examples, Non-Vacuity Witnesses, and Source Discrepancy Counterexamples

Formalization of Section 5.2 (`\label{tab:iter_per_length}`, lines 671–700) of `arXiv:2512.01355`,
together with joint intended-domain non-vacuity witnesses for Theorems 1–2 and Proposition 5, and
formal counterexamples to two statements in Section 4.1:

- **Univariate quadratic homotopy (`quadHomotopy`, Section 5.2, lines 675–699)**:
  For $m > 1$, $g(x) = x^2 - 1$, $f(x) = x^2 - m$, and $F_t(x) = x^2 - m t + t - 1$, along the
  positive solution path $x(t) = \sqrt{m t - t + 1}$ with constant certification radius
  $r(t) = 0.05 = 1/20$, we verify $F_t(x(t)) = 0$, compute the path velocity
  $\dot{x}(t) = \frac{m - 1}{2 \sqrt{m t - t + 1}}$, and prove the exact weighted path length
  $$L = 20 (\sqrt{m} - 1).$$
- **Joint intended-domain non-vacuity witnesses (`quadHomotopy_nonvacuity_witness`,
  `thm_complexity_nonvacuity_witness`)**:
  Instantiates `IsApproxSol`, `thm_krawczyk` (Theorem 1), `thm_stepsize_bound` (Theorem 2), and
  `prop_radii_bound` (Proposition 5) simultaneously on the $m = 4$ quadratic homotopy at $t_0 = 0$
  with $\rho = 1/8$, $\tau = 7/8$, $y_0 = 1$, and $r_0 = 1/20$, and instantiates
  `AprioriTrackTrace` (Algorithm 3), `thm_complexity` (Theorem 4, exact $t_P = 1$), and
  `thm_complexity_overshoot` simultaneously on $F_t(x) = x - t$ with $\rho = 1/4$, $\tau = 3/4$,
  $r_i = 1$, and $P = 2$.
- **Source discrepancy counterexamples (`errata_eq_eta_counterexample`,
  `errata_terminal_time_overshoot`)**:
  Constructs explicit $1$-dimensional affine linear parameter homotopies demonstrating that:
  1. Condition `\eqref{eq:eta}` (using $JF_{t_i}(z)$ instead of $JF^{(1)}(z)$) holds with
     $\eta = 10$ while $\Delta t_0 = \frac{15}{402} < \frac{15}{22} =
     \frac{(\tau - \rho) r_0}{(1 + \eta) \|Y_0 F^{(1)}(y_0)\|}$, falsifying line 443 of
     `arXiv:2512.01355`.
  2. `AprioriTrack` (`\label{algo:a-priori_track}`, line 327) terminates with $t_P = 3/2 > 1$ on
     $F_t(x) = x - t$ with $r_i = 1$, $\rho = 1/8$, $\tau = 7/8$, rather than $t_P = 1$ (line 411).

## Main declarations

- `Papers.arxiv_2512_01355.quadHomotopy`,
  `Papers.arxiv_2512_01355.quadTarget`,
  `Papers.arxiv_2512_01355.quadStart`,
  `Papers.arxiv_2512_01355.quadHomotopy_eq_convexCombo`,
  `Papers.arxiv_2512_01355.quadSolPath`,
  `Papers.arxiv_2512_01355.quadHomotopy_on_solPath`,
  `Papers.arxiv_2512_01355.quadSolPath_velocity`,
  `Papers.arxiv_2512_01355.quadHomotopy_weightedPathLength`,
  `Papers.arxiv_2512_01355.quadSolPath_isApproxSol`,
  `Papers.arxiv_2512_01355.quadHomotopy_nonvacuity_witness`,
  `Papers.arxiv_2512_01355.thm_complexity_nonvacuity_witness`,
  `Papers.arxiv_2512_01355.errata_eq_eta_counterexample`,
  `Papers.arxiv_2512_01355.errata_terminal_time_overshoot`.

## Source correspondence

From `main.tex` (`arXiv:2512.01355`, Section 5.2, lines 671–700,
and Section 4.1, lines 395–444).
-/

@[expose] public section

namespace Papers.arxiv_2512_01355

open NumericalAnalysis MeasureTheory intervalIntegral

noncomputable section

/-! ### 1. Univariate Box-Norm Helper Identities ($n = 1$) -/

/-- For $n = 1$, `boxNorm v` equals `complexBoxNorm (v 0)`. -/
theorem boxNorm_fin1 (v : Fin 1 → ℂ) : boxNorm v = complexBoxNorm (v 0) := by
  refine le_antisymm ?_ (complexBoxNorm_apply_le_boxNorm v 0)
  rw [boxNorm_le_iff (complexBoxNorm_nonneg (v 0))]
  intro i
  fin_cases i
  exact le_rfl

/-- `complexBoxNorm` of a real scalar multiple `(c : ℂ) * z` is `|c| * complexBoxNorm z`. -/
theorem complexBoxNorm_ofReal_mul (c : ℝ) (z : ℂ) :
    complexBoxNorm ((c : ℂ) * z) = |c| * complexBoxNorm z := by
  simp only [complexBoxNorm_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.mul_im, add_zero, abs_mul, mul_max_of_nonneg _ _ (abs_nonneg c)]

/-- Submultiplicativity factor `2` for `complexBoxNorm` on `ℂ`:
`complexBoxNorm (a * b) ≤ 2 * complexBoxNorm a * complexBoxNorm b`. -/
theorem complexBoxNorm_mul_le (a b : ℂ) :
    complexBoxNorm (a * b) ≤ 2 * complexBoxNorm a * complexBoxNorm b := by
  have ha1 : |a.re| ≤ complexBoxNorm a := le_max_left _ _
  have ha2 : |a.im| ≤ complexBoxNorm a := le_max_right _ _
  have hb1 : |b.re| ≤ complexBoxNorm b := le_max_left _ _
  have hb2 : |b.im| ≤ complexBoxNorm b := le_max_right _ _
  have ha0 : 0 ≤ complexBoxNorm a := complexBoxNorm_nonneg a
  have hb0 : 0 ≤ complexBoxNorm b := complexBoxNorm_nonneg b
  rw [complexBoxNorm_def, Complex.mul_re, Complex.mul_im, max_le_iff]
  refine ⟨?_, ?_⟩
  · calc |a.re * b.re - a.im * b.im|
      _ ≤ |a.re * b.re| + |a.im * b.im| := abs_sub _ _
      _ = |a.re| * |b.re| + |a.im| * |b.im| := by rw [abs_mul, abs_mul]
      _ ≤ complexBoxNorm a * complexBoxNorm b + complexBoxNorm a * complexBoxNorm b := by gcongr
      _ = 2 * complexBoxNorm a * complexBoxNorm b := by ring
  · calc |a.re * b.im + a.im * b.re|
      _ ≤ |a.re * b.im| + |a.im * b.re| := abs_add_le _ _
      _ = |a.re| * |b.im| + |a.im| * |b.re| := by rw [abs_mul, abs_mul]
      _ ≤ complexBoxNorm a * complexBoxNorm b + complexBoxNorm a * complexBoxNorm b := by gcongr
      _ = 2 * complexBoxNorm a * complexBoxNorm b := by ring

/-- Constructor for $1 \times 1$ real-scalar matrices `Matrix.of fun _ _ : Fin 1 ↦ (c : ℂ)`. -/
def realMat1 (c : ℝ) : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of fun _ _ : Fin 1 ↦ (c : ℂ)

/-- Operator norm `matrixBoxNorm (realMat1 c)` equals `|c|`. -/
theorem matrixBoxNorm_realMat1 (c : ℝ) : matrixBoxNorm (realMat1 c) = |c| := by
  refine le_antisymm ?_ ?_
  · refine matrixBoxNorm_le_of_mulVec_le (abs_nonneg c) fun v ↦ ?_
    rw [boxNorm_fin1, boxNorm_fin1]
    have h0 : ((realMat1 c).mulVec v) 0 = (c : ℂ) * v 0 := by
      simp [realMat1, Matrix.mulVec, dotProduct]
    rw [h0, complexBoxNorm_ofReal_mul]
  · let u : Fin 1 → ℂ := fun _ ↦ 1
    have hu : boxNorm u = 1 := by
      rw [boxNorm_fin1]
      simp [u, complexBoxNorm_def]
    have hle := le_matrixBoxNorm_of_unit_mulVec (M := realMat1 c) hu
    rw [boxNorm_fin1] at hle
    have h0 : ((realMat1 c).mulVec u) 0 = (c : ℂ) * 1 := by
      simp [realMat1, u, Matrix.mulVec, dotProduct]
    rw [h0, mul_one] at hle
    simpa [complexBoxNorm_def] using hle

/-- Real scalar multiplication of `realMat1`. -/
theorem smul_realMat1 (s c : ℝ) : s • realMat1 c = realMat1 (s * c) := by
  ext i j
  fin_cases i; fin_cases j
  simp [realMat1, Complex.real_smul]

/-- Matrix multiplication of `realMat1`. -/
theorem realMat1_mul (a b : ℝ) : realMat1 a * realMat1 b = realMat1 (a * b) := by
  ext i j
  fin_cases i; fin_cases j
  simp [realMat1, Matrix.mul_apply]

/-- Inverse of `realMat1 a` for `a ≠ 0` is `realMat1 a⁻¹`. -/
theorem realMat1_inv {a : ℝ} (ha : a ≠ 0) : (realMat1 a)⁻¹ = realMat1 a⁻¹ := by
  have hunit : IsUnit (realMat1 a).det := by
    rw [Matrix.det_fin_one, realMat1, Matrix.of_apply, isUnit_iff_ne_zero]
    exact Complex.ofReal_ne_zero.mpr ha
  refine Matrix.inv_eq_right_inv ?_
  rw [realMat1_mul, mul_inv_cancel₀ ha]
  ext i j
  fin_cases i; fin_cases j
  simp [realMat1]

/-- The restricted supremum of the zero function over `closedBox x r` is `0`. -/
theorem iSup_closedBox_zero {n : ℕ} (x : Fin n → ℂ) (r : ℝ) :
    (⨆ z ∈ closedBox x r, (0 : ℝ)) = 0 := by
  refine le_antisymm ?_ (Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ le_rfl)
  refine Real.iSup_le (fun z ↦ ?_) le_rfl
  by_cases hz : z ∈ closedBox x r
  · rw [ciSup_pos hz]
  · rw [ciSup_neg hz, Real.sSup_empty]

/-! ### 2. Univariate Quadratic Homotopy & Weighted Path Length (Section 5.2, lines 675–699) -/

/-- Univariate quadratic homotopy $F_t(x) = x^2 - m t + t - 1$ interpolating between
$g(x) = x^2 - 1$ and $f(x) = x^2 - m$ (line 677). -/
def quadHomotopy (m : ℝ) (t : ℝ) (x : Fin 1 → ℂ) : Fin 1 → ℂ :=
  fun _ ↦ (x 0) ^ 2 - ((m * t - t + 1 : ℝ) : ℂ)

/-- Target system $f(x) = x^2 - m$ of the univariate quadratic homotopy (line 675). -/
def quadTarget (m : ℝ) (x : Fin 1 → ℂ) : Fin 1 → ℂ :=
  fun _ ↦ (x 0) ^ 2 - (m : ℂ)

/-- B\'ezout start system $g(x) = x^2 - 1$ of the univariate quadratic homotopy (line 675). -/
def quadStart (x : Fin 1 → ℂ) : Fin 1 → ℂ :=
  fun _ ↦ (x 0) ^ 2 - 1

/-- Linear homotopy identity $(1 - t) g(x) + t f(x) = F_t(x) = x^2 - m t + t - 1$
(lines 676–677). -/
theorem quadHomotopy_eq_convexCombo (m t : ℝ) (x : Fin 1 → ℂ) :
    ((1 - t) • quadStart x + t • quadTarget m x) = quadHomotopy m t x := by
  ext i
  fin_cases i
  simp only [quadStart, quadTarget, quadHomotopy, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_add, Complex.ofReal_mul]
  ring

/-- Parameter-linear part $F^{(1)}(x) = -(m - 1)$ of `quadHomotopy m` (line 690). -/
def quadHomotopyF₁ (m : ℝ) (_ : Fin 1 → ℂ) : Fin 1 → ℂ :=
  fun _ ↦ -((m - 1 : ℝ) : ℂ)

/-- Spatial Jacobian $JF_t(x) = [2x]$ of `quadHomotopy m` (line 693). -/
def quadHomotopyJF (_ : ℝ) (x : Fin 1 → ℂ) : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of fun _ _ ↦ 2 * x 0

/-- Spatial Jacobian $JF^{(1)}(x) = [0]$ of `quadHomotopyF₁ m` (line 690). -/
def quadHomotopyJF₁ (_ : Fin 1 → ℂ) : Matrix (Fin 1) (Fin 1) ℂ := 0

/-- Positive real solution path $x(t) = \sqrt{m t - t + 1}$ of `quadHomotopy m` (line 678). -/
def quadSolPath (m t : ℝ) : Fin 1 → ℂ :=
  fun _ ↦ ((Real.sqrt (m * t - t + 1) : ℝ) : ℂ)

/-- `quadHomotopy m` is an affine linear parameter homotopy with parameter-linear part
`quadHomotopyF₁ m`. -/
theorem quadHomotopy_isAffineLinear (m : ℝ) :
    IsAffineLinearHomotopy (quadHomotopy m) (quadHomotopyF₁ m) := by
  intro t dt x
  ext i
  fin_cases i
  simp only [quadHomotopy, quadHomotopyF₁, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one]
  ring

/-- `quadSolPath m t` solves $F_t(x(t)) = 0$ for all $m > 1$ and $t \ge 0$ (line 678). -/
theorem quadHomotopy_on_solPath {m t : ℝ} (hm : 1 < m) (ht : 0 ≤ t) :
    quadHomotopy m t (quadSolPath m t) = 0 := by
  ext i
  fin_cases i
  have harg : 0 ≤ m * t - t + 1 := by nlinarith
  simp only [quadHomotopy, quadSolPath, Pi.zero_apply]
  rw [← Complex.ofReal_pow, Real.sq_sqrt harg, sub_self]

/-- Velocity norm identity along `quadSolPath m t` (lines 687–689):
$$\|JF_t(x(t))^{-1} F^{(1)}(x(t))\| = \frac{m - 1}{2 \sqrt{m t - t + 1}}.$$ -/
theorem quadSolPath_velocity {m t : ℝ} (hm : 1 < m) (ht : 0 ≤ t) :
    boxNorm ((quadHomotopyJF t (quadSolPath m t))⁻¹.mulVec
      (quadHomotopyF₁ m (quadSolPath m t))) =
      (m - 1) / (2 * Real.sqrt (m * t - t + 1)) := by
  have harg_pos : 0 < m * t - t + 1 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (m * t - t + 1) := Real.sqrt_pos.mpr harg_pos
  have h2s_ne : 2 * Real.sqrt (m * t - t + 1) ≠ 0 := mul_ne_zero two_ne_zero hsqrt_pos.ne'
  have hJF_eq : quadHomotopyJF t (quadSolPath m t) =
      realMat1 (2 * Real.sqrt (m * t - t + 1)) := by
    ext i j
    fin_cases i; fin_cases j
    simp [quadHomotopyJF, quadSolPath, realMat1]
  rw [hJF_eq, realMat1_inv h2s_ne, boxNorm_fin1]
  have hmul : ((realMat1 (2 * Real.sqrt (m * t - t + 1))⁻¹).mulVec
      (quadHomotopyF₁ m (quadSolPath m t))) 0 =
      (((2 * Real.sqrt (m * t - t + 1))⁻¹ * (-(m - 1)) : ℝ) : ℂ) := by
    simp [realMat1, quadHomotopyF₁, Matrix.mulVec, dotProduct]
  rw [hmul, complexBoxNorm_def, Complex.ofReal_re, Complex.ofReal_im, abs_zero,
    max_eq_left (abs_nonneg _)]
  have hneg_eq : (2 * Real.sqrt (m * t - t + 1))⁻¹ * (-(m - 1)) =
      -((m - 1) / (2 * Real.sqrt (m * t - t + 1))) := by
    rw [mul_neg, inv_mul_eq_div]
  rw [hneg_eq, abs_neg, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]

/-- `matrixBoxNorm` of the zero matrix is `0`. -/
theorem matrixBoxNorm_zero (n : ℕ) : matrixBoxNorm (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
  have h0 : toBoxCLM (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
    ext x i; simp
  rw [matrixBoxNorm_def, h0, norm_zero]

/-- Exact weighted path length $L = 20 (\sqrt{m} - 1)$ for the quadratic homotopy with
$r(t) = 1/20 = 0.05$ and $m > 1$ (Section 5.2, lines 696–699). -/
theorem quadHomotopy_weightedPathLength {m : ℝ} (hm : 1 < m) :
    weightedPathLength quadHomotopyJF (quadHomotopyF₁ m) quadHomotopyJF₁
      (quadSolPath m) (fun _ ↦ (1 : ℝ) / 20) =
      20 * (Real.sqrt m - 1) := by
  have hfn : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      weightedPathIntegrand quadHomotopyJF (quadHomotopyF₁ m) quadHomotopyJF₁
        (quadSolPath m) (fun _ ↦ (1 : ℝ) / 20) t =
        20 * ((m - 1) / (2 * Real.sqrt (1 + t * (m - 1)))) := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [weightedPathIntegrand_def]
    have hsup0 : (⨆ z ∈ closedBox (quadSolPath m t) ((1 : ℝ) / 20),
        matrixBoxNorm ((quadHomotopyJF t (quadSolPath m t))⁻¹ * quadHomotopyJF₁ z)) = 0 := by
      have hzero : ∀ z, matrixBoxNorm
          ((quadHomotopyJF t (quadSolPath m t))⁻¹ * quadHomotopyJF₁ z) = 0 := by
        intro z
        simp [quadHomotopyJF₁, matrixBoxNorm_zero]
      simp only [hzero]
      exact iSup_closedBox_zero _ _
    rw [hsup0, mul_zero, add_zero, quadSolPath_velocity hm ht.1]
    have harg : m * t - t + 1 = 1 + t * (m - 1) := by ring
    rw [harg]
    ring
  rw [weightedPathLength_def, integral_congr hfn]
  let G : ℝ → ℝ := fun t ↦ 20 * Real.sqrt (1 + t * (m - 1))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt G (20 * ((m - 1) / (2 * Real.sqrt (1 + t * (m - 1))))) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hpos : 0 < 1 + t * (m - 1) := by nlinarith [ht.1]
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s * (m - 1)) (m - 1) t := by
      simpa using ((hasDerivAt_id t).mul_const (m - 1)).const_add 1
    have hsqrt := ((Real.hasDerivAt_sqrt hpos.ne').comp t hlin).const_mul 20
    have hderiv_eq : 20 * (1 / (2 * Real.sqrt (1 + t * (m - 1))) * (m - 1)) =
        20 * ((m - 1) / (2 * Real.sqrt (1 + t * (m - 1)))) := by ring
    rwa [hderiv_eq] at hsqrt
  have hcont : ContinuousOn
      (fun t ↦ 20 * ((m - 1) / (2 * Real.sqrt (1 + t * (m - 1))))) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine continuousOn_const.mul (continuousOn_const.div ?_ fun t ht ↦ ?_)
    · refine continuousOn_const.mul (Continuous.comp_continuousOn Real.continuous_sqrt ?_)
      fun_prop
    · have hpos : 0 < 1 + t * (m - 1) := by nlinarith [ht.1]
      exact mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hpos).ne'
  rw [integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp only [G]
  have h1 : 1 + 1 * (m - 1) = m := by ring
  have h0 : 1 + 0 * (m - 1) = 1 := by ring
  rw [h1, h0, Real.sqrt_one]
  ring

/-! ### 3. Joint Intended-Domain Non-Vacuity Witnesses (Theorems 1–2, 4, and Proposition 5) -/

/-- Differentiability `HasJacobianOn` of `quadHomotopy m t` on any set `S`. -/
theorem quadHomotopy_hasJacobianOn (m t : ℝ) (S : Set (Fin 1 → ℂ)) :
    HasJacobianOn (quadHomotopy m t) (quadHomotopyJF t) S := by
  refine ⟨fun z _ ↦ ?_, ?_⟩
  · rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have hball : Metric.ball (BoxSpace.ofPi z) (c / 2) ∈
        nhdsWithin (BoxSpace.ofPi z) {x | x.toPi ∈ S} :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (half_pos hc))
    filter_upwards [hball] with y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hdiff : BoxSpace.ofPi (quadHomotopy m t y.toPi) - BoxSpace.ofPi (quadHomotopy m t z) -
        (toBoxCLM (quadHomotopyJF t z)) (y - BoxSpace.ofPi z) =
        BoxSpace.ofPi (fun _ ↦ (y.toPi 0 - z 0) ^ 2) := by
      ext i
      fin_cases i
      simp [quadHomotopy, Matrix.mulVec, dotProduct, quadHomotopyJF]
      ring
    have hnorm_sq : ‖BoxSpace.ofPi (fun _ : Fin 1 ↦ (y.toPi 0 - z 0) ^ 2)‖ ≤
        2 * ‖y - BoxSpace.ofPi z‖ ^ 2 := by
      change boxNorm (fun _ : Fin 1 ↦ (y.toPi 0 - z 0) ^ 2) ≤ 2 * boxNorm (y.toPi - z) ^ 2
      rw [boxNorm_fin1, boxNorm_fin1]
      have h1 := complexBoxNorm_mul_le (y.toPi 0 - z 0) (y.toPi 0 - z 0)
      simpa [sq, mul_assoc] using h1
    rw [hdiff]
    calc
      ‖BoxSpace.ofPi (fun _ : Fin 1 ↦ (y.toPi 0 - z 0) ^ 2)‖
        ≤ 2 * ‖y - BoxSpace.ofPi z‖ ^ 2 := hnorm_sq
      _ = (2 * ‖y - BoxSpace.ofPi z‖) * ‖y - BoxSpace.ofPi z‖ := by ring
      _ ≤ c * ‖y - BoxSpace.ofPi z‖ := by
          gcongr
          linarith
  · exact (continuous_matrix fun i j ↦
      continuous_const.mul (continuous_apply 0)).continuousOn

/-- Differentiability `HasJacobianOn` of `quadHomotopyF₁ m` on any set `S`. -/
theorem quadHomotopyF₁_hasJacobianOn (m : ℝ) (S : Set (Fin 1 → ℂ)) :
    HasJacobianOn (quadHomotopyF₁ m) quadHomotopyJF₁ S := by
  refine ⟨fun z _ ↦ ?_, continuousOn_const⟩
  rw [hasFDerivWithinAt_iff_isLittleO]
  have hzero : (fun y : BoxSpace 1 ↦ BoxSpace.ofPi (quadHomotopyF₁ m y.toPi) -
      BoxSpace.ofPi (quadHomotopyF₁ m z) -
      (toBoxCLM (quadHomotopyJF₁ z)) (y - BoxSpace.ofPi z)) = 0 := by
    ext y i
    fin_cases i
    simp [quadHomotopyF₁, quadHomotopyJF₁]
  rw [hzero]
  exact Asymptotics.isLittleO_zero _ _

/-- For $n = 1$, `finRectSum f` reduces to `(ComplexRectInterval.singleton 0).add (f 0)`. -/
theorem finRectSum_fin1 (f : Fin 1 → ComplexRectInterval) :
    finRectSum f = (ComplexRectInterval.singleton 0).add (f 0) := by
  rw [finRectSum_def, Fin.foldl_succ_last]
  rfl

/-- Along the solution path $x(t) = \sqrt{m t - t + 1}$ for $m > 1$ and $t \in [0, 1]$,
$x(t)$ is a certified $\rho$-approximate solution with constant certification radius
$r = 1/20 = 0.05$ and $\rho = 1/8$ (Section 5.2, lines 691–693). -/
theorem quadSolPath_isApproxSol {m t : ℝ} (hm : 1 < m) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ JBox : IntervalMat 1,
      IsApproxSol (quadHomotopy m t) (quadHomotopyJF t) (quadSolPath m t) (1 / 20)
        (quadHomotopyJF t (quadSolPath m t))⁻¹ JBox (1 / 8) := by
  let s : ℝ := Real.sqrt (m * t - t + 1)
  have harg_ge : 1 ≤ m * t - t + 1 := by nlinarith [ht.1]
  have hs_ge : 1 ≤ s := Real.one_le_sqrt.mpr harg_ge
  have hs_pos : 0 < s := by linarith
  have h2s_ne : 2 * s ≠ 0 := by linarith
  have hJF : quadHomotopyJF t (quadSolPath m t) = realMat1 (2 * s) := by
    ext i j; fin_cases i; fin_cases j
    simp [quadHomotopyJF, quadSolPath, realMat1, s]
  have hY : (quadHomotopyJF t (quadSolPath m t))⁻¹ = realMat1 (2 * s)⁻¹ := by
    rw [hJF, realMat1_inv h2s_ne]
  let JBox : IntervalMat 1 := fun _ _ ↦
    ⟨⟨2 * s - 1 / 10, 2 * s + 1 / 10, by linarith⟩, ⟨-1 / 10, 1 / 10, by norm_num⟩⟩
  refine ⟨JBox, by norm_num, by norm_num, ?_, quadHomotopy_hasJacobianOn m t _, ?_, ?_⟩
  · rw [hY, Matrix.det_fin_one, realMat1, Matrix.of_apply, isUnit_iff_ne_zero]
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero h2s_ne)
  · intro z hz i j
    fin_cases i; fin_cases j
    rw [mem_closedBox_iff, boxNorm_fin1, complexBoxNorm_def, max_le_iff] at hz
    simp only [quadHomotopyJF, quadSolPath, JBox, Pi.sub_apply, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at hz ⊢
    have hre : |(z 0).re - s| ≤ 1 / 20 := hz.1
    have him : |(z 0).im| ≤ 1 / 20 := hz.2
    rw [abs_le] at hre him
    refine ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
  · rw [hY]
    have hF0 : quadHomotopy m t (quadSolPath m t) = 0 := quadHomotopy_on_solPath hm ht.1
    have hsub : s⁻¹ * 2⁻¹ * (2 * s - 10⁻¹) = 1 - s⁻¹ * 2⁻¹ * 10⁻¹ := by field_simp [hs_pos.ne']
    have hadd : s⁻¹ * 2⁻¹ * (2 * s + 10⁻¹) = 1 + s⁻¹ * 2⁻¹ * 10⁻¹ := by field_simp [hs_pos.ne']
    have hinv_le : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs_ge
    have hinv_pos : 0 < s⁻¹ := inv_pos.mpr hs_pos
    rw [intervalVecNorm_def]
    refine ciSup_le fun (i : Fin 1) ↦ ?_
    fin_cases i
    simp only [krawczykOperator_def, intervalVecAdd_apply, intervalMatMulVec_apply,
      intervalMatSub_apply, intervalMatId_apply, matIntervalMatMul_apply, scaleBox_apply]
    simp only [realMat1, mul_inv_rev, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat,
      hF0, Fin.zero_eta, Fin.isValue, Matrix.mulVec_zero, Pi.zero_apply, neg_zero,
      Matrix.one_apply, Matrix.of_apply, one_div, finRectSum_fin1, ↓reduceIte,
      complexRectNorm_def, ComplexRectInterval.add_re, ComplexRectInterval.singleton_re,
      Complex.zero_re, ComplexRectInterval.mul_re, ComplexRectInterval.sub_re, Complex.one_re,
      Complex.mul_re, Complex.inv_re, Complex.ofReal_re, Complex.normSq_ofReal,
      div_self_mul_self', Complex.re_ofNat, Complex.normSq_ofNat, Complex.inv_im,
      Complex.ofReal_im, zero_div, Complex.im_ofNat, mul_zero, sub_zero,
      ComplexRectInterval.singleton_im, Complex.mul_im, zero_mul, add_zero,
      ComplexRectInterval.sub_im, Complex.one_im, ComplexRectInterval.add_im, Complex.zero_im,
      ComplexRectInterval.mul_im, RealInterval.abs_hi, RealInterval.add_lo,
      RealInterval.singleton_lo, RealInterval.sub_lo, RealInterval.mul_lo, RealInterval.add_hi,
      RealInterval.singleton_hi, RealInterval.sub_hi, RealInterval.mul_hi, hsub, hadd,
      max_self, min_self, zero_add, RealInterval.ofMidRad_lo, zero_sub, mul_neg,
      RealInterval.ofMidRad_hi, neg_mul, neg_neg, neg_sub, neg_add_rev, sup_le_iff,
      tsub_le_iff_right, add_neg_le_iff_le_add, JBox]
    have h1 : s⁻¹ * 2⁻¹ * (-1 / 10) ≤ s⁻¹ * 2⁻¹ * 10⁻¹ := by linarith
    have h2 : 1 - s⁻¹ * 2⁻¹ * 10⁻¹ ≤ 1 + s⁻¹ * 2⁻¹ * 10⁻¹ := by linarith
    simp only [max_eq_right h1, min_eq_left h1, max_eq_right h2, min_eq_left h2]
    ring_nf
    have h3 : s⁻¹ * (-1 / 400) ≤ s⁻¹ * (1 / 400) := by linarith
    simp only [min_eq_left h3, min_eq_right h3, max_eq_left h3, max_eq_right h3, min_self, max_self]
    rw [show s⁻¹ * (-1 / 400) = -(s⁻¹ * (1 / 400)) by ring]
    repeat' (first | constructor | linarith)

/-- **Joint intended-domain non-vacuity witness (Theorems 1–2 and Proposition 5)**:
On the $m = 4$ quadratic homotopy $F_t(x) = x^2 - 3t - 1$ at $t_0 = 0$ with $\rho = 1/8$,
$\tau = 7/8$, $y_0 = 1$, and $r_0 = 1/20$, all hypotheses of `IsApproxSol` (Theorem 1),
`thm_stepsize_bound` (Theorem 2, yielding positive step $dt = 1/40$), and `prop_radii_bound`
(Proposition 5, with box-norm second-derivative bound $\gamma = 1$ and
$u = 1/20 \le 1 - \sqrt{2}/2$) are jointly inhabited. -/
theorem quadHomotopy_nonvacuity_witness :
    let y₀ : Fin 1 → ℂ := fun _ ↦ 1
    let r₀ : ℝ := 1 / 20
    let ρ : ℝ := 1 / 8
    let τ : ℝ := 7 / 8
    let JBox : IntervalMat 1 := fun _ _ ↦
      ⟨⟨19 / 10, 21 / 10, by norm_num⟩, ⟨-1 / 10, 1 / 10, by norm_num⟩⟩
    let JkF : ℝ → ℕ → (Fin 1 → ℂ) → Matrix (Fin 1) (Fin 1) ℂ :=
      fun _ k _ ↦ if k = 2 then realMat1 4 else 0
    IsApproxSol (quadHomotopy 4 0) (quadHomotopyJF 0) y₀ r₀ (quadHomotopyJF 0 y₀)⁻¹ JBox ρ ∧
      aPrioriStepSize (quadHomotopyF₁ 4) quadHomotopyJF₁ y₀ r₀ (quadHomotopyJF 0 y₀)⁻¹ ρ τ =
        1 / 40 ∧
      BddAbove (Set.range (smaleGammaTerm (quadHomotopyJF 0) (JkF 0) y₀)) ∧
      HasSmaleTaylorBound (quadHomotopyJF 0) (JkF 0) y₀ r₀ ∧
      smaleGamma (quadHomotopyJF 0) (JkF 0) y₀ * r₀ ≤ 1 - Real.sqrt 2 / 2 := by
  intro y₀ r₀ ρ τ JBox JkF
  have hJF0 : quadHomotopyJF 0 y₀ = realMat1 2 := by
    ext i j; fin_cases i; fin_cases j
    simp [quadHomotopyJF, y₀, realMat1]
  have hY0 : (quadHomotopyJF 0 y₀)⁻¹ = realMat1 (1 / 2) := by
    rw [hJF0, realMat1_inv (by norm_num)]
    norm_num
  have hApprox : IsApproxSol (quadHomotopy 4 0) (quadHomotopyJF 0) y₀ r₀
      (quadHomotopyJF 0 y₀)⁻¹ JBox ρ := by
    refine ⟨by norm_num [r₀], by norm_num [ρ], ?_, quadHomotopy_hasJacobianOn 4 0 _, ?_, ?_⟩
    · rw [hY0, Matrix.det_fin_one, realMat1, Matrix.of_apply, isUnit_iff_ne_zero]
      norm_num
    · intro z hz i j
      fin_cases i; fin_cases j
      rw [mem_closedBox_iff, boxNorm_fin1, complexBoxNorm_def, max_le_iff] at hz
      simp only [quadHomotopyJF, JBox, y₀, Pi.sub_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im] at hz ⊢
      have hre : |(z 0).re - 1| ≤ 1 / 20 := hz.1
      have him : |(z 0).im| ≤ 1 / 20 := by simpa [r₀] using hz.2
      rw [abs_le] at hre him
      refine ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
    · rw [hY0]
      have hF0 : quadHomotopy 4 0 y₀ = 0 := by
        ext i; fin_cases i; simp [quadHomotopy, y₀]
      rw [intervalVecNorm_def]
      refine ciSup_le fun (i : Fin 1) ↦ ?_
      fin_cases i
      simp only [krawczykOperator_def, intervalVecAdd_apply, intervalMatMulVec_apply,
        intervalMatSub_apply, intervalMatId_apply, matIntervalMatMul_apply, scaleBox_apply]
      simp [finRectSum_fin1, RealInterval.mul_lo, RealInterval.mul_hi, hF0, realMat1, JBox,
        complexRectNorm_def, Matrix.one_apply, r₀, ρ]
      norm_num
  have hdt : aPrioriStepSize (quadHomotopyF₁ 4) quadHomotopyJF₁ y₀ r₀
      (quadHomotopyJF 0 y₀)⁻¹ ρ τ = 1 / 40 := by
    rw [aPrioriStepSize_def, hY0]
    have hsup0 : (⨆ z ∈ closedBox y₀ r₀,
        matrixBoxNorm (realMat1 (1 / 2) * quadHomotopyJF₁ z)) = 0 := by
      have hzero : ∀ z, matrixBoxNorm (realMat1 (1 / 2) * quadHomotopyJF₁ z) = 0 := by
        intro z; simp [quadHomotopyJF₁, matrixBoxNorm_zero]
      simp only [hzero]
      exact iSup_closedBox_zero _ _
    have hv : boxNorm ((realMat1 (1 / 2)).mulVec (quadHomotopyF₁ 4 y₀)) = 3 / 2 := by
      rw [boxNorm_fin1]
      have h0 : ((realMat1 (1 / 2)).mulVec (quadHomotopyF₁ 4 y₀)) 0 = ((-3 / 2 : ℝ) : ℂ) := by
        simp [realMat1, quadHomotopyF₁, Matrix.mulVec, dotProduct]
        norm_num
      rw [h0]
      simp [complexBoxNorm_def]
      norm_num
    rw [hsup0, hv]
    norm_num [r₀, ρ, τ]
  have hterm : ∀ k : ℕ, smaleGammaTerm (quadHomotopyJF 0) (JkF 0) y₀ k =
      if k = 2 then 1 else 0 := by
    intro k
    rw [smaleGammaTerm_def]
    rcases eq_or_ne k 2 with rfl | hk2
    · simp only [Nat.reduceLeDiff, ↓reduceIte, JkF, hY0, realMat1_mul, matrixBoxNorm_realMat1]
      norm_num
    · split_ifs with hk
      · simp only [JkF, hk2, ↓reduceIte, Matrix.mul_zero, matrixBoxNorm_zero, zero_div]
        exact Real.zero_rpow (by
          have : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
          exact div_ne_zero one_ne_zero (by linarith))
      · rfl
  have hbdd : BddAbove (Set.range (smaleGammaTerm (quadHomotopyJF 0) (JkF 0) y₀)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [hterm k]
    split_ifs <;> norm_num
  have hgamma : smaleGamma (quadHomotopyJF 0) (JkF 0) y₀ = 1 := by
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun k ↦ ?_
      rw [hterm k]
      split_ifs <;> norm_num
    · have h2 := le_ciSup hbdd 2
      rw [hterm 2] at h2
      rw [smaleGamma_def]
      simpa using h2
  have hTaylor : HasSmaleTaylorBound (quadHomotopyJF 0) (JkF 0) y₀ r₀ := by
    intro z hz
    have hdiff : (quadHomotopyJF 0 y₀)⁻¹ * (quadHomotopyJF 0 y₀ - quadHomotopyJF 0 z) =
        realMat1 1 - Matrix.of (fun _ _ : Fin 1 ↦ z 0) := by
      ext i j; fin_cases i; fin_cases j
      rw [hY0]
      simp [quadHomotopyJF, y₀, realMat1, Matrix.mul_apply]
      ring
    have hlhs : matrixBoxNorm ((quadHomotopyJF 0 y₀)⁻¹ *
        (quadHomotopyJF 0 y₀ - quadHomotopyJF 0 z)) ≤ 2 * r₀ := by
      refine matrixBoxNorm_le_of_mulVec_le (by norm_num [r₀]) fun v ↦ ?_
      rw [hdiff, boxNorm_fin1, boxNorm_fin1]
      rw [mem_closedBox_iff, boxNorm_fin1] at hz
      have hhz : complexBoxNorm (z 0 - y₀ 0) ≤ r₀ := by
        simpa only [Pi.sub_apply] using hz
      have hmul0 : ((realMat1 1 - Matrix.of (fun _ _ : Fin 1 ↦ z 0)).mulVec v) 0 =
          (1 - z 0) * v 0 := by
        simp [realMat1, Matrix.mulVec, dotProduct]
      rw [hmul0]
      have hneg : 1 - z 0 = -(z 0 - y₀ 0) := by simp [y₀]
      calc
        complexBoxNorm ((1 - z 0) * v 0)
          ≤ 2 * complexBoxNorm (1 - z 0) * complexBoxNorm (v 0) :=
              complexBoxNorm_mul_le _ _
        _ = 2 * complexBoxNorm (z 0 - y₀ 0) * complexBoxNorm (v 0) := by
              rw [hneg, complexBoxNorm_neg]
        _ ≤ 2 * r₀ * complexBoxNorm (v 0) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhz zero_le_two)
                (complexBoxNorm_nonneg _)
    have hterm2 : (∑' k : ℕ, if 2 ≤ k then
        (k : ℝ) * (matrixBoxNorm ((quadHomotopyJF 0 y₀)⁻¹ * JkF 0 k y₀) /
          (Nat.factorial k : ℝ)) * r₀ ^ (k - 1) else 0) = 2 * r₀ := by
      have hsingle : ∀ k : ℕ, (if 2 ≤ k then
          (k : ℝ) * (matrixBoxNorm ((quadHomotopyJF 0 y₀)⁻¹ * JkF 0 k y₀) /
            (Nat.factorial k : ℝ)) * r₀ ^ (k - 1) else 0) =
          if k = 2 then 2 * r₀ else 0 := by
        intro k
        rcases eq_or_ne k 2 with rfl | hk2
        · simp only [Nat.reduceLeDiff, ↓reduceIte, JkF, hY0, realMat1_mul,
            matrixBoxNorm_realMat1, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
          norm_num [Nat.factorial]
        · simp only [JkF, hk2, ↓reduceIte, matrixBoxNorm_zero, zero_div,
            mul_zero, zero_mul, ite_self]
      simp_rw [hsingle]
      exact tsum_ite_eq 2 (fun _ : ℕ ↦ 2 * r₀)
    rw [hterm2]
    exact hlhs
  have hu : smaleGamma (quadHomotopyJF 0) (JkF 0) y₀ * r₀ ≤ 1 - Real.sqrt 2 / 2 := by
    rw [hgamma]
    have hsqrt_lt : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  exact ⟨hApprox, hdt, hbdd, hTaylor, hu⟩

/-- **Joint intended-domain non-vacuity witness (Algorithm 3 & Theorem 4)**:
On the linear homotopy $F_t(x) = x - t$ in $\mathbb{C}^1$ with solution path $x(t) = t$,
certification radii $r(t) = r_0 = r_1 = 1$, $\rho = 1/4$, $\tau = 3/4$, $\eta = 1$, and $P = 2$,
`AprioriTrack` takes constant step $\Delta t_i = 1/2$ and terminates at $t_2 = 1$ with
weighted path length $L = 1$, satisfying every hypothesis of `thm_complexity` and
`thm_complexity_overshoot` simultaneously. -/
theorem thm_complexity_nonvacuity_witness :
    let F : ℝ → (Fin 1 → ℂ) → (Fin 1 → ℂ) := fun t x _ ↦ x 0 - (t : ℂ)
    let F₁ : (Fin 1 → ℂ) → (Fin 1 → ℂ) := fun _ _ ↦ -1
    let JF : ℝ → (Fin 1 → ℂ) → Matrix (Fin 1) (Fin 1) ℂ := fun _ _ ↦ realMat1 1
    let JF₁ : (Fin 1 → ℂ) → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 0
    let xPath : ℝ → Fin 1 → ℂ := fun t _ ↦ (t : ℂ)
    let rPath : ℝ → ℝ := fun _ ↦ 1
    ∃ tr : AprioriTrackTrace F JF F₁ JF₁ (1 / 4) (3 / 4) 2,
      tr.t 2 = 1 ∧
      weightedPathLength JF F₁ JF₁ xPath rPath = 1 ∧
      (∀ i < 2, HasJacobianOn F₁ JF₁ (closedBox (tr.y i) (tr.r i))) ∧
      (∀ i < 2, ∀ t ∈ Set.Icc (tr.t i) (tr.t (i + 1)),
        tr.y i ∈ closedBox (xPath t) (rPath t) ∧ xPath t ∈ closedBox (tr.y i) (tr.r i) ∧
          HasJacobianOn F₁ JF₁ (closedBox (xPath t) (rPath t))) ∧
      (∀ i < 2,
        tr.r i * (⨆ z ∈ closedBox (tr.y i) (tr.r i),
          matrixBoxNorm ((JF (tr.t i) (tr.y i))⁻¹ * JF₁ z)) ≤
          (1 : ℝ) * boxNorm ((JF (tr.t i) (tr.y i))⁻¹.mulVec (F₁ (tr.y i)))) := by
  intro F F₁ JF JF₁ xPath rPath
  have hJF_lin : ∀ t, HasJacobianOn (F t) (JF t) Set.univ := by
    intro t
    refine ⟨fun z _ ↦ ?_, continuousOn_const⟩
    rw [hasFDerivWithinAt_iff_isLittleO]
    have hz : (fun y : BoxSpace 1 ↦ BoxSpace.ofPi (F t y.toPi) -
        BoxSpace.ofPi (F t z) - (toBoxCLM (JF t z)) (y - BoxSpace.ofPi z)) = 0 := by
      ext y i; fin_cases i
      simp [F, JF, realMat1, Matrix.mulVec, dotProduct]
    rw [hz]
    exact Asymptotics.isLittleO_zero _ _
  have hJF₁_univ : HasJacobianOn F₁ JF₁ Set.univ := by
    refine ⟨fun z _ ↦ ?_, continuousOn_const⟩
    rw [hasFDerivWithinAt_iff_isLittleO]
    have hz : (fun y : BoxSpace 1 ↦ BoxSpace.ofPi (F₁ y.toPi) -
        BoxSpace.ofPi (F₁ z) - (toBoxCLM (JF₁ z)) (y - BoxSpace.ofPi z)) = 0 := by
      ext y i; fin_cases i
      simp [F₁, JF₁]
    rw [hz]
    exact Asymptotics.isLittleO_zero _ _
  have hY : ∀ t x, (JF t x)⁻¹ = realMat1 1 := by
    intro t x; simp [JF, realMat1_inv one_ne_zero]
  have hdt_val : ∀ y : Fin 1 → ℂ,
      aPrioriStepSize F₁ JF₁ y 1 (realMat1 1) (1 / 4) (3 / 4) = 1 / 2 := by
    intro y
    rw [aPrioriStepSize_def]
    have hsup0 : (⨆ z ∈ closedBox y 1, matrixBoxNorm (realMat1 1 * JF₁ z)) = 0 := by
      have h0 : ∀ z, matrixBoxNorm (realMat1 1 * JF₁ z) = 0 := by
        intro z; simp [JF₁, matrixBoxNorm_zero]
      simp only [h0]
      exact iSup_closedBox_zero _ _
    have hv : boxNorm ((realMat1 1).mulVec (F₁ y)) = 1 := by
      rw [boxNorm_fin1]
      have h0 : ((realMat1 1).mulVec (F₁ y)) 0 = (-1 : ℂ) := by
        simp [realMat1, F₁, Matrix.mulVec, dotProduct]
      rw [h0]
      simp [complexBoxNorm_def]
    rw [hsup0, hv]
    norm_num
  let tSeq : ℕ → ℝ := fun i ↦ (i : ℝ) * (1 / 2)
  let ySeq : ℕ → Fin 1 → ℂ := fun i _ ↦ (((i : ℝ) * (1 / 2) : ℝ) : ℂ)
  let tr : AprioriTrackTrace F JF F₁ JF₁ (1 / 4) (3 / 4) 2 :=
    { t := tSeq
      y := ySeq
      r := fun _ ↦ 1
      t_zero := by simp [tSeq]
      t_strictMono := fun i _ ↦ by
        dsimp only [tSeq]
        push_cast
        linarith
      t_lt_one := fun i hi ↦ by
        dsimp only [tSeq]
        have hi1 : i ≤ 1 := Nat.le_of_lt_succ hi
        interval_cases i <;> norm_num
      one_le_t_end := by norm_num [tSeq]
      r_pos := fun _ _ ↦ zero_lt_one
      r_le_one := fun _ _ ↦ le_rfl
      approx_step := fun i _ ↦ by
        rw [hY (tSeq i) (ySeq i)]
        refine ⟨zero_lt_one, by norm_num, ?_,
          ⟨fun z _ ↦ ((hJF_lin (tSeq i)).1 z (Set.mem_univ z)).mono (fun _ _ ↦ Set.mem_univ _),
           (hJF_lin (tSeq i)).2.mono (Set.subset_univ _)⟩,
          fun z _ w _ ↦ ?_⟩
        · rw [Matrix.det_fin_one, realMat1, Matrix.of_apply, isUnit_iff_ne_zero]
          exact one_ne_zero
        · have hFy : F (tSeq i) (ySeq i) = 0 := by
            ext j; fin_cases j; simp [F, tSeq, ySeq]
          have hId : (1 : Matrix (Fin 1) (Fin 1) ℂ) - realMat1 1 * JF (tSeq i) z = 0 := by
            ext a b; fin_cases a; fin_cases b; simp [JF, realMat1, Matrix.mul_apply]
          simp [hFy, hId, boxNorm_def]
      step_eq := fun i _ ↦ by
        rw [hY (tSeq i) (ySeq i), hdt_val]
        dsimp only [tSeq]
        push_cast
        ring }
  refine ⟨tr, by norm_num [tr, tSeq], ?_, ?_, ?_, ?_⟩
  · have hfn : ∀ t : ℝ, weightedPathIntegrand JF F₁ JF₁ xPath rPath t = 1 := by
      intro t
      rw [weightedPathIntegrand_def, hY t (xPath t)]
      have hsup0 : (⨆ z ∈ closedBox (xPath t) (rPath t),
          matrixBoxNorm (realMat1 1 * JF₁ z)) = 0 := by
        have h0 : ∀ z, matrixBoxNorm (realMat1 1 * JF₁ z) = 0 := by
          intro z; simp [JF₁, matrixBoxNorm_zero]
        simp only [h0]
        exact iSup_closedBox_zero _ _
      have hv : boxNorm ((realMat1 1).mulVec (F₁ (xPath t))) = 1 := by
        rw [boxNorm_fin1]
        have h0 : ((realMat1 1).mulVec (F₁ (xPath t))) 0 = (-1 : ℂ) := by
          simp [realMat1, F₁, Matrix.mulVec, dotProduct]
        rw [h0]
        simp [complexBoxNorm_def]
      rw [hsup0, hv]
      simp [rPath]
    simp [weightedPathLength_def, hfn]
  · intro i _
    exact ⟨fun z _ ↦ (hJF₁_univ.1 z (Set.mem_univ z)).mono (fun _ _ ↦ Set.mem_univ _),
      hJF₁_univ.2.mono (Set.subset_univ _)⟩
  · intro i hi t ht
    have hi1 : i ≤ 1 := Nat.le_of_lt_succ hi
    have hdist : |t - tSeq i| ≤ 1 := by
      have ht1 : tSeq i ≤ t := ht.1
      have ht2 : t ≤ tSeq (i + 1) := ht.2
      interval_cases i <;> simp only [tSeq, Nat.cast_zero, Nat.cast_one] at ht1 ht2 ⊢ <;>
        rw [abs_le] <;> constructor <;> linarith
    refine ⟨?_, ?_,
      ⟨fun z _ ↦ (hJF₁_univ.1 z (Set.mem_univ z)).mono (fun _ _ ↦ Set.mem_univ _),
       hJF₁_univ.2.mono (Set.subset_univ _)⟩⟩
    · rw [mem_closedBox_iff, boxNorm_fin1]
      simp only [tr, rPath, ySeq, xPath, Pi.sub_apply, complexBoxNorm_def, Complex.sub_re,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_self, abs_zero]
      exact max_le (by rwa [abs_sub_comm]) zero_le_one
    · rw [mem_closedBox_iff, boxNorm_fin1]
      simp only [tr, ySeq, xPath, Pi.sub_apply, complexBoxNorm_def, Complex.sub_re,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_self, abs_zero]
      exact max_le hdist zero_le_one
  · intro i _
    rw [hY (tr.t i) (tr.y i)]
    have hsup0 : (⨆ z ∈ closedBox (tr.y i) (tr.r i),
        matrixBoxNorm (realMat1 1 * JF₁ z)) = 0 := by
      have h0 : ∀ z, matrixBoxNorm (realMat1 1 * JF₁ z) = 0 := by
        intro z; simp [JF₁, matrixBoxNorm_zero]
      simp only [h0]
      exact iSup_closedBox_zero _ _
    have hv : boxNorm ((realMat1 1).mulVec (F₁ (tr.y i))) = 1 := by
      rw [boxNorm_fin1]
      have h0 : ((realMat1 1).mulVec (F₁ (tr.y i))) 0 = (-1 : ℂ) := by
        simp [realMat1, F₁, Matrix.mulVec, dotProduct]
      rw [h0]
      simp [complexBoxNorm_def]
    rw [hsup0, hv]
    norm_num

/-! ### 4. Source Discrepancy Counterexamples (Section 4.1, lines 395–444) -/

/-- **Counterexample 1 (`README.md#formalization-notes`, Section 4.1, lines 395–399 & 437–444)**:
For $F_t(x) = x - \frac{1}{100} t + 100 t x^2$ on $\mathbb{C}^1$ with
$F^{(1)}(x) = -\frac{1}{100} + 100 x^2$, $JF_t(x) = 1 + 200 t x$, and $JF^{(1)}(x) = 200 x$, at
$t_0 = 0$, $y_0 = 0$, $r_0 = 1/10$, $\rho = 1/8$, $\tau = 7/8$:
1. $y_0 = 0$ is a certified $\rho$-approximate solution to $F_0 = 0$;
2. Eq. `\eqref{eq:eta}` holds at $(t_0, y_0, r_0)$ with $\eta = 10$;
3. Yet the *a priori* stepsize $\Delta t_0$ satisfies
   $\Delta t_0 \le \frac{15}{402} < \frac{15}{22} =
   \frac{(\tau - \rho) r_0}{(1 + \eta) \|Y_0 F^{(1)}(y_0)\|}$,
   directly falsifying line 443 of `arXiv:2512.01355`. -/
theorem errata_eq_eta_counterexample :
    let _F : ℝ → (Fin 1 → ℂ) → (Fin 1 → ℂ) :=
      fun t x _ ↦ x 0 - ((t / 100 : ℝ) : ℂ) + ((100 * t : ℝ) : ℂ) * (x 0) ^ 2
    let F₁ : (Fin 1 → ℂ) → (Fin 1 → ℂ) :=
      fun x _ ↦ -((1 / 100 : ℝ) : ℂ) + 100 * (x 0) ^ 2
    let JF : ℝ → (Fin 1 → ℂ) → Matrix (Fin 1) (Fin 1) ℂ :=
      fun t x ↦ Matrix.of fun _ _ ↦ 1 + ((200 * t : ℝ) : ℂ) * x 0
    let JF₁ : (Fin 1 → ℂ) → Matrix (Fin 1) (Fin 1) ℂ :=
      fun x ↦ Matrix.of fun _ _ ↦ 200 * x 0
    let y₀ : Fin 1 → ℂ := 0
    let r₀ : ℝ := 1 / 10
    let ρ : ℝ := 1 / 8
    let τ : ℝ := 7 / 8
    let η : ℝ := 10
    let JBox : IntervalMat 1 := fun _ _ ↦ ⟨⟨1, 1, le_rfl⟩, ⟨0, 0, le_rfl⟩⟩
    IsAffineLinearHomotopy _F F₁ ∧
      IsApproxSol (_F 0) (JF 0) y₀ r₀ (JF 0 y₀)⁻¹ JBox ρ ∧
      r₀ * (⨆ z ∈ closedBox y₀ r₀, matrixBoxNorm ((JF 0 y₀)⁻¹ * JF 0 z)) ≤
        η * boxNorm ((JF 0 y₀)⁻¹.mulVec (F₁ y₀)) ∧
      aPrioriStepSize F₁ JF₁ y₀ r₀ (JF 0 y₀)⁻¹ ρ τ <
        ((τ - ρ) * r₀) / ((1 + η) * boxNorm ((JF 0 y₀)⁻¹.mulVec (F₁ y₀))) := by
  intro _F F₁ JF JF₁ y₀ r₀ ρ τ η JBox
  have hJF0_const : ∀ z, JF 0 z = realMat1 1 := by
    intro z; ext i j; fin_cases i; fin_cases j
    simp [JF, realMat1]
  have hY0 : (JF 0 y₀)⁻¹ = realMat1 1 := by
    rw [hJF0_const y₀, realMat1_inv one_ne_zero, inv_one]
  have hAff : IsAffineLinearHomotopy _F F₁ := by
    intro t dt x
    ext i; fin_cases i
    simp only [_F, F₁, Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.ofReal_add,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one]
    ring
  have hApprox : IsApproxSol (_F 0) (JF 0) y₀ r₀ (JF 0 y₀)⁻¹ JBox ρ := by
    refine ⟨by norm_num [r₀], by norm_num [ρ], ?_, ?_, ?_, ?_⟩
    · rw [hY0, Matrix.det_fin_one, realMat1, Matrix.of_apply, isUnit_iff_ne_zero]
      norm_num
    · have hJF0_fun : JF 0 = fun _ ↦ realMat1 1 := funext hJF0_const
      refine ⟨fun z _ ↦ ?_, hJF0_fun ▸ continuousOn_const⟩
      rw [hasFDerivWithinAt_iff_isLittleO]
      have hz : (fun y : BoxSpace 1 ↦ BoxSpace.ofPi (_F 0 y.toPi) -
          BoxSpace.ofPi (_F 0 z) - (toBoxCLM (JF 0 z)) (y - BoxSpace.ofPi z)) = 0 := by
        ext y i; fin_cases i
        simp [_F, JF, Matrix.mulVec, dotProduct]
      rw [hz]
      exact Asymptotics.isLittleO_zero _ _
    · intro z _ i j; fin_cases i; fin_cases j
      simp [JF, JBox]
    · have hF0 : _F 0 y₀ = 0 := by
        ext i; fin_cases i; simp [_F, y₀]
      rw [hY0, intervalVecNorm_def]
      refine ciSup_le fun (i : Fin 1) ↦ ?_
      fin_cases i
      simp only [krawczykOperator_def, intervalVecAdd_apply, intervalMatMulVec_apply,
        intervalMatSub_apply, intervalMatId_apply, matIntervalMatMul_apply, scaleBox_apply]
      simp [finRectSum_fin1, RealInterval.mul_lo, RealInterval.mul_hi, hF0, realMat1, JBox,
        complexRectNorm_def, Matrix.one_apply, r₀, ρ]
  have hv : boxNorm ((JF 0 y₀)⁻¹.mulVec (F₁ y₀)) = 1 / 100 := by
    rw [hY0, boxNorm_fin1]
    have h0 : ((realMat1 1).mulVec (F₁ y₀)) 0 = ((-1 / 100 : ℝ) : ℂ) := by
      simp [realMat1, F₁, y₀, Matrix.mulVec, dotProduct]; norm_num
    rw [h0]
    simp [complexBoxNorm_def]; norm_num
  have hsup0 : (⨆ z ∈ closedBox y₀ r₀, matrixBoxNorm ((JF 0 y₀)⁻¹ * JF 0 z)) = 1 := by
    have h1 : ∀ z, matrixBoxNorm ((JF 0 y₀)⁻¹ * JF 0 z) = 1 := fun z ↦ by
      rw [hY0, hJF0_const z, realMat1_mul, one_mul, matrixBoxNorm_realMat1, abs_one]
    simp only [h1]
    refine le_antisymm (Real.iSup_le (fun z ↦ ?_) zero_le_one) ?_
    · by_cases hz : z ∈ closedBox y₀ r₀ <;> simp [hz]
    · have hy0 : y₀ ∈ closedBox y₀ r₀ := self_mem_closedBox y₀ (by norm_num [r₀])
      have hbdd1 : BddAbove (Set.range fun z ↦ ⨆ (_ : z ∈ closedBox y₀ r₀), (1 : ℝ)) :=
        ⟨1, by rintro _ ⟨z, rfl⟩; by_cases hz : z ∈ closedBox y₀ r₀ <;> simp [hz]⟩
      exact le_trans (by simp [hy0]) (le_csSup hbdd1 ⟨y₀, rfl⟩)
  refine ⟨hAff, hApprox, ?_, ?_⟩
  · rw [hsup0, hv]
    norm_num [r₀, η]
  · rw [aPrioriStepSize_def, hv]
    let z₁ : Fin 1 → ℂ := fun _ ↦ ((1 / 10 : ℝ) : ℂ)
    have hz₁_mem : z₁ ∈ closedBox y₀ r₀ := by
      rw [mem_closedBox_iff, boxNorm_fin1]; simp [z₁, y₀, r₀, complexBoxNorm_def]
    have hJF₁_z₁ : (JF 0 y₀)⁻¹ * JF₁ z₁ = realMat1 20 := by
      rw [hY0]; ext i j; fin_cases i; fin_cases j
      simp [realMat1, JF₁, z₁, Matrix.mul_apply]; norm_num
    have hbdd : BddAbove ((fun z ↦ matrixBoxNorm ((JF 0 y₀)⁻¹ * JF₁ z)) '' closedBox y₀ r₀) := by
      refine ⟨40, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      rw [mem_closedBox_iff, boxNorm_fin1] at hz
      have hz_norm : complexBoxNorm (z 0) ≤ r₀ := by simpa [y₀] using hz
      rw [hY0]
      refine matrixBoxNorm_le_of_mulVec_le (by norm_num) fun v ↦ ?_
      rw [boxNorm_fin1, boxNorm_fin1]
      have h0 : ((realMat1 1 * JF₁ z).mulVec v) 0 = (((200 : ℝ) : ℂ) * z 0) * v 0 := by
        simp [realMat1, JF₁, Matrix.mulVec, dotProduct, Matrix.mul_apply]
      rw [h0]
      have h200_le : complexBoxNorm (((200 : ℝ) : ℂ) * z 0) ≤ 200 * r₀ := by
        rw [complexBoxNorm_ofReal_mul, abs_of_pos (by norm_num)]
        exact mul_le_mul_of_nonneg_left hz_norm (by norm_num)
      calc
        complexBoxNorm ((((200 : ℝ) : ℂ) * z 0) * v 0)
          ≤ 2 * complexBoxNorm (((200 : ℝ) : ℂ) * z 0) * complexBoxNorm (v 0) :=
              complexBoxNorm_mul_le _ _
        _ ≤ 2 * (200 * r₀) * complexBoxNorm (v 0) := by gcongr; exact complexBoxNorm_nonneg _
        _ = 40 * complexBoxNorm (v 0) := by dsimp only [r₀]; norm_num
    have hsup1_ge : 20 ≤ ⨆ z ∈ closedBox y₀ r₀, matrixBoxNorm ((JF 0 y₀)⁻¹ * JF₁ z) := by
      have h1 := matrixBoxNorm_mul_le_iSup (JF 0 y₀)⁻¹ y₀ r₀ hbdd hz₁_mem
      rw [hJF₁_z₁, matrixBoxNorm_realMat1, abs_of_pos (by norm_num)] at h1
      exact h1
    have hden_ge : 201 / 100 ≤ 1 / 100 + r₀ * ⨆ z ∈ closedBox y₀ r₀,
        matrixBoxNorm ((JF 0 y₀)⁻¹ * JF₁ z) := by
      nlinarith [show r₀ = 1 / 10 from rfl]
    calc
      ((τ - ρ) * r₀) /
          (1 / 100 + r₀ * ⨆ z ∈ closedBox y₀ r₀, matrixBoxNorm ((JF 0 y₀)⁻¹ * JF₁ z))
        ≤ ((7 / 8 - 1 / 8) * (1 / 10)) / (201 / 100) := by
            gcongr
      _ < ((τ - ρ) * r₀) / ((1 + η) * (1 / 100)) := by
            norm_num [r₀, ρ, τ, η]

/-- **Counterexample 2 (`README.md#formalization-notes`, Section 4.1 line 411 vs Algorithm 3 line
327)**:
On the linear homotopy $F_t(x) = x - t$ in $\mathbb{C}^1$ with $\rho = 1/8$, $\tau = 7/8$, and
certification radii $r_0 = r_1 = 1$, `AprioriTrack` takes constant step $\Delta t_i = 3/4$ and
terminates after $P = 2$ iterations at $t_2 = 3/2 > 1$ (so $t_P \ne 1$). -/
theorem errata_terminal_time_overshoot :
    let F : ℝ → (Fin 1 → ℂ) → (Fin 1 → ℂ) := fun t x _ ↦ x 0 - (t : ℂ)
    let F₁ : (Fin 1 → ℂ) → (Fin 1 → ℂ) := fun _ _ ↦ -1
    let JF : ℝ → (Fin 1 → ℂ) → Matrix (Fin 1) (Fin 1) ℂ := fun _ _ ↦ realMat1 1
    let JF₁ : (Fin 1 → ℂ) → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 0
    ∃ tr : AprioriTrackTrace F JF F₁ JF₁ (1 / 8) (7 / 8) 2,
      tr.t 2 = 3 / 2 ∧ tr.t 2 ≠ 1 := by
  intro F F₁ JF JF₁
  have hAff : IsAffineLinearHomotopy F F₁ := by
    intro t dt x; ext i; fin_cases i
    simp [F, F₁, Complex.real_smul]
    ring
  have hJF_lin : ∀ t, HasJacobianOn (F t) (JF t) Set.univ := by
    intro t
    refine ⟨fun z _ ↦ ?_, continuousOn_const⟩
    rw [hasFDerivWithinAt_iff_isLittleO]
    have hz : (fun y : BoxSpace 1 ↦ BoxSpace.ofPi (F t y.toPi) -
        BoxSpace.ofPi (F t z) - (toBoxCLM (JF t z)) (y - BoxSpace.ofPi z)) = 0 := by
      ext y i; fin_cases i
      simp [F, JF, realMat1, Matrix.mulVec, dotProduct]
    rw [hz]
    exact Asymptotics.isLittleO_zero _ _
  have hY : ∀ t x, (JF t x)⁻¹ = realMat1 1 := by
    intro t x; simp [JF, realMat1_inv one_ne_zero]
  have hdt_val : ∀ y : Fin 1 → ℂ,
      aPrioriStepSize F₁ JF₁ y 1 (realMat1 1) (1 / 8) (7 / 8) = 3 / 4 := by
    intro y
    rw [aPrioriStepSize_def]
    have hsup0 : (⨆ z ∈ closedBox y 1, matrixBoxNorm (realMat1 1 * JF₁ z)) = 0 := by
      have h0 : ∀ z, matrixBoxNorm (realMat1 1 * JF₁ z) = 0 := by
        intro z; simp [JF₁, matrixBoxNorm_zero]
      simp only [h0]
      exact iSup_closedBox_zero _ _
    have hv : boxNorm ((realMat1 1).mulVec (F₁ y)) = 1 := by
      rw [boxNorm_fin1]
      have h0 : ((realMat1 1).mulVec (F₁ y)) 0 = (-1 : ℂ) := by
        simp [realMat1, F₁, Matrix.mulVec, dotProduct]
      rw [h0]
      simp [complexBoxNorm_def]
    rw [hsup0, hv]
    norm_num
  let tSeq : ℕ → ℝ := fun i ↦ (i : ℝ) * (3 / 4)
  let ySeq : ℕ → Fin 1 → ℂ := fun i _ ↦ (((i : ℝ) * (3 / 4) : ℝ) : ℂ)
  refine ⟨{
    t := tSeq
    y := ySeq
    r := fun _ ↦ 1
    t_zero := by simp [tSeq]
    t_strictMono := fun i _ ↦ by
      dsimp only [tSeq]
      push_cast
      linarith
    t_lt_one := fun i hi ↦ by
      dsimp only [tSeq]
      have hi1 : i ≤ 1 := Nat.le_of_lt_succ hi
      interval_cases i <;> norm_num
    one_le_t_end := by norm_num [tSeq]
    r_pos := fun _ _ ↦ zero_lt_one
    r_le_one := fun _ _ ↦ le_rfl
    approx_step := fun i _ ↦ by
      rw [hY (tSeq i) (ySeq i)]
      refine ⟨zero_lt_one, by norm_num, ?_,
        ⟨fun z _ ↦ ((hJF_lin (tSeq i)).1 z (Set.mem_univ z)).mono (fun _ _ ↦ Set.mem_univ _),
         (hJF_lin (tSeq i)).2.mono (Set.subset_univ _)⟩,
        fun z _ w _ ↦ ?_⟩
      · rw [Matrix.det_fin_one, realMat1, Matrix.of_apply, isUnit_iff_ne_zero]
        exact one_ne_zero
      · have hFy : F (tSeq i) (ySeq i) = 0 := by
          ext j; fin_cases j; simp [F, tSeq, ySeq]
        have hId : (1 : Matrix (Fin 1) (Fin 1) ℂ) - realMat1 1 * JF (tSeq i) z = 0 := by
          ext a b; fin_cases a; fin_cases b; simp [JF, realMat1, Matrix.mul_apply]
        simp [hFy, hId, boxNorm_def]
    step_eq := fun i _ ↦ by
      rw [hY (tSeq i) (ySeq i), hdt_val]
      dsimp only [tSeq]
      push_cast
      ring
  }, ?_, ?_⟩
  · norm_num [tSeq]
  · norm_num [tSeq]

end

end Papers.arxiv_2512_01355
