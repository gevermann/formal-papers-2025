module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Lifset and Ryan P. Russell,
   "Advancing Averaged Primer Vector Theory with Bang-Bang Control and Eclipsing",
   arXiv:2505.11660 (v1), https://arxiv.org/abs/2505.11660, DOI:
   https://doi.org/10.2514/1.G009348. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2505_11660.OrbitalElements

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Primer Vector Optimal Control Law, Corner Conditions, and Smooth Heaviside Approximation

Formalizes the Pontryagin optimal control derivation, Weierstrass–Erdmann corner conditions across
eclipse boundaries, and smooth $L^2$-norm Heaviside approximation of Lifset and Russell (2026),
*Advancing Averaged Primer Vector Theory with Bang-Bang Control and Eclipsing*
(`arXiv:2505.11660v1`):

* Minimum-fuel cost functional $J$ and Pontryagin Hamiltonian $H$ (`sec:optimal_control`,
  Eqs. 10–12), bridged to `Dynamics.pontryaginHamiltonian`.
* Optimal primer-vector thrust direction $\hat{\mathbf{u}}^* = -(\bm{\lambda}^T \mathbf{B}) /
  \|\bm{\lambda}^T \mathbf{B}\|$ minimizing $H$ over unit vectors (Eqs. 13–14).
* Full and reduced switching functions $S', S$ and bang-bang optimal thrust modulation
  $\sigma \in \{0, 1\}$ (Eqs. 15–17).
* Weierstrass–Erdmann corner condition $\bm{\lambda}^-(\tau) = \bm{\lambda}^+(\tau) + \pi_e
  \nabla_{\mathbf{x}} E$ at eclipse entry and exit (Eq. 18), proving
  $(\partial \mathbf{r} / \partial \mathbf{x})\mathbf{B}(\mathbf{x}) = 0$ and hence strict
  continuity of the primer vector and reduced switching function $S$ across eclipse transitions.
* Smooth $L^2$-norm Heaviside approximations (`sec:approx_unaveraged`, Eqs. 43–46) for $k_e$,
  cost $J$, Hamiltonian $H$, and unique global optimality of $\sigma^* =
  \frac{1}{2}(1 - S / \sqrt{S^2 + \epsilon_S^2})$.

## Main declarations

* `minimumFuelCost`, `unaveragedHamiltonian`: minimum-fuel objective and Pontryagin Hamiltonian
  (Eqs. 10–11).
* `primerRow`, `primerDirection`, `unaveragedHamiltonian_ge_directionMinimized`: primer vector
  optimality theorem (Eqs. 13–14).
* `fullSwitchingFunction`, `switchingFunction`, `bangBangThrottle`, `bangBangThrottle_optimal`:
  bang-bang optimal throttle law (Eqs. 15–17).
* `radialJacobian`, `radialJacobian_mul_gaussMatrixB_eq_zero`,
  `switchingFunction_corner_invariant`: invariance of primer vector and switching function under
  Weierstrass–Erdmann eclipse jumps (Eq. 18).
* `smoothEclipseFactor`, `smoothUnaveragedHamiltonian`, `smoothBangBangThrottle`,
  `smoothBangBangThrottle_minimizes`: smooth $L^2$-norm Heaviside approximation (Eqs. 43–46).

## Source correspondence

* `sec:optimal_control`, Eqs. (10)–(18), and `sec:approx_unaveraged`, Eqs. (43)–(46) in
  `main_updated.tex`.
-/

namespace Papers.arxiv_2505_11660

noncomputable section

public section

/-! ### 1. Minimum-Fuel Cost and Pontryagin Hamiltonian (Eqs. 10–12) -/

/-- Instantaneous minimum-fuel cost integrand `\alpha T / c` (Eq. 10). -/
def minimumFuelIntegrand (α tMin tMax c ke σ : ℝ) : ℝ :=
  α * (thrustMagnitude tMin tMax ke σ / c)

/-- Minimum-fuel performance index `J = \int_0^1 \alpha (T / c) \, d\tau` (Eq. 10). -/
def minimumFuelCost (α tMin tMax c : ℝ) (ke σ : ℝ → ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..1, minimumFuelIntegrand α tMin tMax c (ke τ) (σ τ)

/-- Unaveraged Pontryagin Hamiltonian `H` for the minimum-fuel problem (Eq. 11). -/
def unaveragedHamiltonian (μ α tMin tMax c ke σ m : ℝ) (x lam : Fin 8 → ℝ)
    (lamM : ℝ) (uHat γ : Fin 3 → ℝ) : ℝ :=
  let T := thrustMagnitude tMin tMax ke σ
  α * (T / c) +
    α * ∑ i : Fin 8, lam i * gaussMatrixA μ x i +
    α * ∑ i : Fin 8, lam i * ∑ j : Fin 3, gaussMatrixB μ x i j * (uHat j * (T / m) + γ j) -
    α * lamM * (T / c)

/-- Bridge relating `unaveragedHamiltonian` to `Dynamics.pontryaginHamiltonian` on
`EuclideanSpace ℝ (Fin 9)` with state `(x, m)` and costate `(lam, -lamM)`. -/
theorem unaveragedHamiltonian_eq_pontryaginHamiltonian (μ α tMin tMax g₀ isp ke σ m : ℝ)
    (x lam : Fin 8 → ℝ) (lamM : ℝ) (uHat γ : Fin 3 → ℝ) :
    let state9 : EuclideanSpace ℝ (Fin 9) :=
      WithLp.toLp 2 (Fin.snoc x m)
    let costate9 : EuclideanSpace ℝ (Fin 9) :=
      WithLp.toLp 2 (Fin.snoc lam lamM)
    let f9 : ℝ → EuclideanSpace ℝ (Fin 9) → (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 9) :=
      fun _ s ctrl ↦
        let xs : Fin 8 → ℝ := Fin.init s.ofLp
        let ms : ℝ := s.ofLp (Fin.last 8)
        WithLp.toLp 2 (Fin.snoc
          (unaveragedStateDeriv μ α tMin tMax ke ctrl.2 ms xs ctrl.1 γ)
          (unaveragedMassDeriv α tMin tMax g₀ isp ke ctrl.2))
    let L9 : ℝ → EuclideanSpace ℝ (Fin 9) → (Fin 3 → ℝ) × ℝ → ℝ :=
      fun _ _ ctrl ↦
        minimumFuelIntegrand α tMin tMax (exhaustVelocity g₀ isp) ke ctrl.2
    Dynamics.pontryaginHamiltonian f9 L9 0 state9 costate9 (uHat, σ) =
      unaveragedHamiltonian μ α tMin tMax (exhaustVelocity g₀ isp) ke σ m x lam lamM uHat γ := by
  dsimp only
  rw [Dynamics.pontryaginHamiltonian_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_castSucc]
  simp only [star_trivial, Fin.snoc_castSucc, Fin.snoc_last, Fin.init_snoc]
  unfold unaveragedHamiltonian minimumFuelIntegrand
  simp only [unaveragedStateDeriv_apply, unaveragedMassDeriv_def, exhaustVelocity_def,
    sub_eq_add_neg, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, add_assoc]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ by ring
  · congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · ring

/-! ### 2. Primer Vector Optimal Thrust Direction (Eqs. 13–14) -/

/-- Primer row vector `\bm{\lambda}^T \mathbf{B}(\mathbf{x}) \in \mathbb{R}^3`. -/
def primerRow (μ : ℝ) (x lam : Fin 8 → ℝ) : Fin 3 → ℝ :=
  fun j ↦ ∑ i : Fin 8, lam i * gaussMatrixB μ x i j

theorem primerRow_apply (μ : ℝ) (x lam : Fin 8 → ℝ) (j : Fin 3) :
    primerRow μ x lam j = ∑ i : Fin 8, lam i * gaussMatrixB μ x i j := by
  unfold primerRow; rfl

/-- Optimal primer-vector thrust direction `\hat{\mathbf{u}}^* = -(\bm{\lambda}^T \mathbf{B}) /
\|\bm{\lambda}^T \mathbf{B}\|` (Eq. 13). -/
def primerDirection (μ : ℝ) (x lam : Fin 8 → ℝ) : Fin 3 → ℝ :=
  let row := primerRow μ x lam
  fun j ↦ -(row j / vecNorm3 row)

theorem primerDirection_apply (μ : ℝ) (x lam : Fin 8 → ℝ) (j : Fin 3) :
    primerDirection μ x lam j = -(primerRow μ x lam j / vecNorm3 (primerRow μ x lam)) := by
  unfold primerDirection; rfl

/-- When `\bm{\lambda}^T \mathbf{B} \neq 0`, `primerDirection` is a unit vector. -/
theorem primerDirection_norm {μ : ℝ} {x lam : Fin 8 → ℝ}
    (hne : vecNorm3 (primerRow μ x lam) ≠ 0) :
    vecNorm3 (primerDirection μ x lam) = 1 := by
  rw [vecNorm3_def, vecNormSq3_def, vecDot3_def]
  unfold primerDirection
  have hsq :
      (-(primerRow μ x lam 0 / vecNorm3 (primerRow μ x lam))) *
          (-(primerRow μ x lam 0 / vecNorm3 (primerRow μ x lam))) +
        (-(primerRow μ x lam 1 / vecNorm3 (primerRow μ x lam))) *
          (-(primerRow μ x lam 1 / vecNorm3 (primerRow μ x lam))) +
        (-(primerRow μ x lam 2 / vecNorm3 (primerRow μ x lam))) *
          (-(primerRow μ x lam 2 / vecNorm3 (primerRow μ x lam))) =
      vecNormSq3 (primerRow μ x lam) / vecNorm3 (primerRow μ x lam) ^ 2 := by
    rw [vecNormSq3_def, vecDot3_def]
    field_simp [hne]
  rw [hsq, vecNorm3_sq, div_self (fun h ↦ hne (by
    have : vecNorm3 (primerRow μ x lam) ^ 2 = 0 := by rw [vecNorm3_sq, h]
    exact sq_eq_zero_iff.mp this)), Real.sqrt_one]

/-- Cauchy–Schwarz inequality on `Fin 3 → ℝ`. -/
theorem vecDot3_sq_le (a b : Fin 3 → ℝ) :
    vecDot3 a b ^ 2 ≤ vecNormSq3 a * vecNormSq3 b := by
  rw [vecDot3_def, vecNormSq3_def, vecDot3_def, vecNormSq3_def, vecDot3_def]
  have hlag :
      (a 0 * a 0 + a 1 * a 1 + a 2 * a 2) * (b 0 * b 0 + b 1 * b 1 + b 2 * b 2) -
        (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) ^ 2 =
      (a 0 * b 1 - a 1 * b 0) ^ 2 + (a 0 * b 2 - a 2 * b 0) ^ 2 +
        (a 1 * b 2 - a 2 * b 1) ^ 2 := by ring
  have hnonneg : 0 ≤ (a 0 * b 1 - a 1 * b 0) ^ 2 + (a 0 * b 2 - a 2 * b 0) ^ 2 +
      (a 1 * b 2 - a 2 * b 1) ^ 2 := by positivity
  linarith

/-- Lower bound `-‖a‖ ≤ a · u` for any unit vector `u` (`‖u‖ = 1`). -/
theorem neg_vecNorm3_le_vecDot3_of_unit (a u : Fin 3 → ℝ) (hu : vecNorm3 u = 1) :
    -vecNorm3 a ≤ vecDot3 a u := by
  have husq : vecNormSq3 u = 1 := by
    calc vecNormSq3 u = vecNorm3 u ^ 2 := (vecNorm3_sq u).symm
      _ = 1 ^ 2 := by rw [hu]
      _ = 1 := one_pow 2
  have hcs : vecDot3 a u ^ 2 ≤ vecNorm3 a ^ 2 := by
    calc vecDot3 a u ^ 2 ≤ vecNormSq3 a * vecNormSq3 u := vecDot3_sq_le a u
      _ = vecNormSq3 a * 1 := by rw [husq]
      _ = vecNorm3 a ^ 2 := by rw [mul_one, vecNorm3_sq]
  have habs : |vecDot3 a u| ≤ vecNorm3 a := by
    nlinarith [abs_nonneg (vecDot3 a u), vecNorm3_nonneg a, sq_abs (vecDot3 a u)]
  linarith [(abs_le.mp habs).1]

/-- Hamiltonian obtained after substituting the optimal primer-vector direction
`\hat{\mathbf{u}}^*` (Eq. 14). -/
def directionMinimizedHamiltonian (μ α tMin tMax c ke σ m : ℝ) (x lam : Fin 8 → ℝ)
    (lamM : ℝ) (γ : Fin 3 → ℝ) : ℝ :=
  let T := thrustMagnitude tMin tMax ke σ
  α * (T / c) +
    α * ∑ i : Fin 8, lam i * gaussMatrixA μ x i -
    α * vecNorm3 (primerRow μ x lam) * (T / m) +
    α * ∑ i : Fin 8, lam i * ∑ j : Fin 3, gaussMatrixB μ x i j * γ j -
    α * lamM * (T / c)

/-- Primer-vector optimality (Eq. 13): for `0 ≤ \alpha`, `0 ≤ T`, `0 < m`, any unit thrust vector
`\hat{\mathbf{u}}` gives `H(\hat{\mathbf{u}}) \ge H^*`, with equality at `primerDirection`. -/
theorem unaveragedHamiltonian_ge_directionMinimized {μ α tMin tMax c ke σ m : ℝ}
    (hα : 0 ≤ α) (hT : 0 ≤ thrustMagnitude tMin tMax ke σ) (hm : 0 < m)
    (x lam : Fin 8 → ℝ) (lamM : ℝ) {uHat : Fin 3 → ℝ} (hu : vecNorm3 uHat = 1)
    (γ : Fin 3 → ℝ) :
    directionMinimizedHamiltonian μ α tMin tMax c ke σ m x lam lamM γ ≤
      unaveragedHamiltonian μ α tMin tMax c ke σ m x lam lamM uHat γ := by
  have hcs := neg_vecNorm3_le_vecDot3_of_unit (primerRow μ x lam) uHat hu
  rw [vecDot3_def] at hcs
  unfold directionMinimizedHamiltonian unaveragedHamiltonian
  unfold primerRow at hcs ⊢
  dsimp only at hcs ⊢
  simp only [Fin.sum_univ_eight, Fin.sum_univ_three] at hcs ⊢
  have hfac : 0 ≤ α * (thrustMagnitude tMin tMax ke σ / m) :=
    mul_nonneg hα (div_nonneg hT hm.le)
  let p0 := lam 0 * gaussMatrixB μ x 0 0 + lam 1 * gaussMatrixB μ x 1 0 +
    lam 2 * gaussMatrixB μ x 2 0 + lam 3 * gaussMatrixB μ x 3 0 +
    lam 4 * gaussMatrixB μ x 4 0 + lam 5 * gaussMatrixB μ x 5 0 +
    lam 6 * gaussMatrixB μ x 6 0 + lam 7 * gaussMatrixB μ x 7 0
  let p1 := lam 0 * gaussMatrixB μ x 0 1 + lam 1 * gaussMatrixB μ x 1 1 +
    lam 2 * gaussMatrixB μ x 2 1 + lam 3 * gaussMatrixB μ x 3 1 +
    lam 4 * gaussMatrixB μ x 4 1 + lam 5 * gaussMatrixB μ x 5 1 +
    lam 6 * gaussMatrixB μ x 6 1 + lam 7 * gaussMatrixB μ x 7 1
  let p2 := lam 0 * gaussMatrixB μ x 0 2 + lam 1 * gaussMatrixB μ x 1 2 +
    lam 2 * gaussMatrixB μ x 2 2 + lam 3 * gaussMatrixB μ x 3 2 +
    lam 4 * gaussMatrixB μ x 4 2 + lam 5 * gaussMatrixB μ x 5 2 +
    lam 6 * gaussMatrixB μ x 6 2 + lam 7 * gaussMatrixB μ x 7 2
  have hpos_diff : 0 ≤ (α * (thrustMagnitude tMin tMax ke σ / m)) *
      ((p0 * uHat 0 + p1 * uHat 1 + p2 * uHat 2) -
        (-vecNorm3 (fun j ↦ lam 0 * gaussMatrixB μ x 0 j + lam 1 * gaussMatrixB μ x 1 j +
          lam 2 * gaussMatrixB μ x 2 j + lam 3 * gaussMatrixB μ x 3 j +
          lam 4 * gaussMatrixB μ x 4 j + lam 5 * gaussMatrixB μ x 5 j +
          lam 6 * gaussMatrixB μ x 6 j + lam 7 * gaussMatrixB μ x 7 j))) :=
    mul_nonneg hfac (by dsimp only [p0, p1, p2]; linarith)
  dsimp only [p0, p1, p2] at hpos_diff
  linarith

/-- Equality in Eq. (13) when `\hat{\mathbf{u}} = primerDirection` and
`\bm{\lambda}^T\mathbf{B} \neq 0`. -/
theorem unaveragedHamiltonian_primerDirection_eq {μ α tMin tMax c ke σ m : ℝ}
    (x lam : Fin 8 → ℝ) (lamM : ℝ) (γ : Fin 3 → ℝ)
    (hne : vecNorm3 (primerRow μ x lam) ≠ 0) :
    unaveragedHamiltonian μ α tMin tMax c ke σ m x lam lamM (primerDirection μ x lam) γ =
      directionMinimizedHamiltonian μ α tMin tMax c ke σ m x lam lamM γ := by
  have hdot : vecDot3 (primerRow μ x lam) (primerDirection μ x lam) =
      -vecNorm3 (primerRow μ x lam) := by
    rw [vecDot3_def]
    unfold primerDirection
    have hnum :
        primerRow μ x lam 0 * -(primerRow μ x lam 0 / vecNorm3 (primerRow μ x lam)) +
          primerRow μ x lam 1 * -(primerRow μ x lam 1 / vecNorm3 (primerRow μ x lam)) +
          primerRow μ x lam 2 * -(primerRow μ x lam 2 / vecNorm3 (primerRow μ x lam)) =
        -(vecNormSq3 (primerRow μ x lam) / vecNorm3 (primerRow μ x lam)) := by
      rw [vecNormSq3_def, vecDot3_def]
      ring
    rw [hnum, ← vecNorm3_sq, sq, mul_div_cancel_right₀ _ hne]
  rw [vecDot3_def] at hdot
  unfold unaveragedHamiltonian directionMinimizedHamiltonian
  unfold primerDirection at hdot ⊢
  dsimp only at hdot ⊢
  unfold primerRow at hdot ⊢
  simp only [Fin.sum_univ_eight, Fin.sum_univ_three] at hdot ⊢
  linear_combination (α * (thrustMagnitude tMin tMax ke σ / m)) * hdot

/-! ### 3. Switching Function and Bang-Bang Optimal Throttle Law (Eqs. 15–17) -/

/-- Full switching coefficient `S'` multiplying `\sigma` in the Hamiltonian (Eq. 15). -/
def fullSwitchingFunction (μ α tMin tMax c ke m : ℝ) (x lam : Fin 8 → ℝ) (lamM : ℝ) : ℝ :=
  α * ke * (tMax - tMin) * (1 / c) * (-(c / m) * vecNorm3 (primerRow μ x lam) - lamM + 1)

/-- Simplified reduced switching function `S = -(c/m)\|\bm{\lambda}^T\mathbf{B}\| - \lambda_m + 1`
(Eq. 16). -/
def switchingFunction (μ c m : ℝ) (x lam : Fin 8 → ℝ) (lamM : ℝ) : ℝ :=
  -(c / m) * vecNorm3 (primerRow μ x lam) - lamM + 1

theorem switchingFunction_def (μ c m : ℝ) (x lam : Fin 8 → ℝ) (lamM : ℝ) :
    switchingFunction μ c m x lam lamM =
      -(c / m) * vecNorm3 (primerRow μ x lam) - lamM + 1 := by
  unfold switchingFunction; rfl

theorem fullSwitchingFunction_eq (μ α tMin tMax c ke m : ℝ) (x lam : Fin 8 → ℝ) (lamM : ℝ) :
    fullSwitchingFunction μ α tMin tMax c ke m x lam lamM =
      α * ke * (tMax - tMin) * (1 / c) * switchingFunction μ c m x lam lamM := by
  unfold fullSwitchingFunction switchingFunction; rfl

/-- Decomposition of `directionMinimizedHamiltonian` isolating the `\sigma`-affine term (Eq. 14). -/
theorem directionMinimizedHamiltonian_decomp {μ α tMin tMax c ke σ m : ℝ} (hc : c ≠ 0)
    (x lam : Fin 8 → ℝ) (lamM : ℝ) (γ : Fin 3 → ℝ) :
    directionMinimizedHamiltonian μ α tMin tMax c ke σ m x lam lamM γ =
      directionMinimizedHamiltonian μ α tMin tMax c ke 0 m x lam lamM γ +
        fullSwitchingFunction μ α tMin tMax c ke m x lam lamM * σ := by
  unfold directionMinimizedHamiltonian fullSwitchingFunction
  rw [thrustMagnitude_def, thrustMagnitude_def]
  field_simp [hc]
  ring

/-- Bang-bang optimal throttle law `\sigma(k_e, S)` (Eq. 17): `1` when `k_e = 1` and `S < 0`,
`0` when `k_e = 1` and `S \ge 0` (or in eclipse `k_e = 0`). -/
def bangBangThrottle (ke S : ℝ) : ℝ :=
  if ke = 1 then (if S < 0 then 1 else 0) else 0

/-- Bang-bang optimality theorem (Eq. 17): for `0 < \alpha`, `tMin < tMax`, `0 < c`, and `k_e = 1`,
`bangBangThrottle 1 S` minimizes `directionMinimizedHamiltonian` over all `\sigma \in [0, 1]`. -/
theorem bangBangThrottle_optimal {μ α tMin tMax c m : ℝ}
    (hα : 0 < α) (ht : tMin < tMax) (hc : 0 < c)
    (x lam : Fin 8 → ℝ) (lamM : ℝ) {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) (γ : Fin 3 → ℝ) :
    let S := switchingFunction μ c m x lam lamM
    directionMinimizedHamiltonian μ α tMin tMax c 1 (bangBangThrottle 1 S) m x lam lamM γ ≤
      directionMinimizedHamiltonian μ α tMin tMax c 1 σ m x lam lamM γ := by
  intro S
  conv_lhs => rw [directionMinimizedHamiltonian_decomp hc.ne' x lam lamM γ]
  conv_rhs => rw [directionMinimizedHamiltonian_decomp hc.ne' x lam lamM γ]
  rw [fullSwitchingFunction_eq]
  have hpos : 0 < α * 1 * (tMax - tMin) * (1 / c) := by positivity
  simp only [bangBangThrottle, ↓reduceIte]
  split_ifs with hS
  · have hmul : α * 1 * (tMax - tMin) * (1 / c) * S * 1 ≤
        α * 1 * (tMax - tMin) * (1 / c) * S * σ := by
      have hneg : α * 1 * (tMax - tMin) * (1 / c) * S < 0 := mul_neg_of_pos_of_neg hpos hS
      nlinarith [hσ.2]
    linarith
  · push Not at hS
    have hmul : α * 1 * (tMax - tMin) * (1 / c) * S * 0 ≤
        α * 1 * (tMax - tMin) * (1 / c) * S * σ := by
      have hnonneg : 0 ≤ α * 1 * (tMax - tMin) * (1 / c) * S := mul_nonneg hpos.le hS
      nlinarith [hσ.1]
    linarith

/-- On an eclipsed arc (`k_e = 0`), `directionMinimizedHamiltonian` is invariant under `\sigma`. -/
theorem directionMinimizedHamiltonian_eclipse_invariant {μ α tMin tMax c m : ℝ} (hc : c ≠ 0)
    (x lam : Fin 8 → ℝ) (lamM σ₁ σ₂ : ℝ) (γ : Fin 3 → ℝ) :
    directionMinimizedHamiltonian μ α tMin tMax c 0 σ₁ m x lam lamM γ =
      directionMinimizedHamiltonian μ α tMin tMax c 0 σ₂ m x lam lamM γ := by
  conv_lhs => rw [directionMinimizedHamiltonian_decomp hc x lam lamM γ]
  conv_rhs => rw [directionMinimizedHamiltonian_decomp hc x lam lamM γ]
  unfold fullSwitchingFunction
  ring

/-! ### 4. Weierstrass–Erdmann Corner Condition and Eclipse Continuity (Eq. 18) -/

/-- Jacobian matrix `\partial \mathbf{r} / \partial \mathbf{x} \in \mathbb{R}^{3 \times 8}` of
the geocentric position vector `\mathbf{r}(p, f, g, h, k, L)` with respect to the expanded
8-state vector `\mathbf{x}`. -/
def radialJacobian (x : Fin 8 → ℝ) : Matrix (Fin 3) (Fin 8) ℝ :=
  let p := x 0
  let f := x 1
  let g := x 2
  let h := x 3
  let k := x 4
  let L := x 5
  let w := equinoctialW f g L
  let s2 := equinoctialS2 h k
  let r := equinoctialRadius p f g L
  let rHat := rtnRadial h k L
  let tHat := rtnTransverse h k L
  Matrix.of fun a col ↦
    match col with
    | 0 => rHat a / w
    | 1 => -(p * Real.cos L / w ^ 2) * rHat a
    | 2 => -(p * Real.sin L / w ^ 2) * rHat a
    | 3 =>
      let drHat_dh : ℝ :=
        match a with
        | 0 => (2 * h * Real.cos L + 2 * k * Real.sin L) / s2 -
            2 * h * ((1 + h ^ 2 - k ^ 2) * Real.cos L + 2 * h * k * Real.sin L) / s2 ^ 2
        | 1 => (-2 * h * Real.sin L + 2 * k * Real.cos L) / s2 -
            2 * h * ((1 - h ^ 2 + k ^ 2) * Real.sin L + 2 * h * k * Real.cos L) / s2 ^ 2
        | 2 => (2 * Real.sin L) / s2 -
            4 * h * (h * Real.sin L - k * Real.cos L) / s2 ^ 2
      r * drHat_dh
    | 4 =>
      let drHat_dk : ℝ :=
        match a with
        | 0 => (-2 * k * Real.cos L + 2 * h * Real.sin L) / s2 -
            2 * k * ((1 + h ^ 2 - k ^ 2) * Real.cos L + 2 * h * k * Real.sin L) / s2 ^ 2
        | 1 => (2 * k * Real.sin L + 2 * h * Real.cos L) / s2 -
            2 * k * ((1 - h ^ 2 + k ^ 2) * Real.sin L + 2 * h * k * Real.cos L) / s2 ^ 2
        | 2 => (-2 * Real.cos L) / s2 -
            4 * k * (h * Real.sin L - k * Real.cos L) / s2 ^ 2
      r * drHat_dk
    | 5 => -(p * (-f * Real.sin L + g * Real.cos L) / w ^ 2) * rHat a + r * tHat a
    | 6 => 0
    | 7 => 0

/-- Fundamental Gauss variational identity: impulsive RTN velocity changes produce zero
instantaneous change in geocentric position, i.e., `(\partial \mathbf{r} / \partial \mathbf{x})
\mathbf{B}(\mathbf{x}) = 0`. -/
theorem radialJacobian_mul_gaussMatrixB_eq_zero {μ : ℝ} {x : Fin 8 → ℝ}
    (hw : equinoctialW (x 1) (x 2) (x 5) ≠ 0) :
    radialJacobian x * gaussMatrixB μ x = 0 := by
  have hs : equinoctialS2 (x 3) (x 4) ≠ 0 := (equinoctialS2_pos (x 3) (x 4)).ne'
  ext a j
  simp only [Matrix.mul_apply, Fin.sum_univ_eight, Matrix.zero_apply, radialJacobian,
    gaussMatrixB_apply, equinoctialRadius_def]
  set L := x 5
  clear_value L
  have hcsL : Real.sin L ^ 2 + Real.cos L ^ 2 = 1 := Real.sin_sq_add_cos_sq L
  fin_cases a <;> fin_cases j <;>
    simp <;>
    field_simp [hw, hs] <;>
    rw [equinoctialW_def, equinoctialS2_def] <;>
    (have hsin2 : Real.sin L ^ 2 = 1 - Real.cos L ^ 2 := by linarith) <;>
    (have hsin3 : Real.sin L ^ 3 = Real.sin L * (1 - Real.cos L ^ 2) := by
      calc Real.sin L ^ 3 = Real.sin L * Real.sin L ^ 2 := by ring
        _ = Real.sin L * (1 - Real.cos L ^ 2) := by rw [hsin2]) <;>
    (have hsin4 : Real.sin L ^ 4 = (1 - Real.cos L ^ 2) ^ 2 := by
      calc Real.sin L ^ 4 = (Real.sin L ^ 2) ^ 2 := by ring
        _ = (1 - Real.cos L ^ 2) ^ 2 := by rw [hsin2]) <;>
    generalize Real.sin L = sL at hsin2 hsin3 hsin4 ⊢ <;>
    ring_nf at hsin2 hsin3 hsin4 ⊢ <;>
    rw [hsin4, hsin3, hsin2] <;>
    ring

/-- Weierstrass–Erdmann corner invariance (Eq. 18): if `\bm{\lambda}^- = \bm{\lambda}^+ + \pi_e
\nabla_{\mathbf{x}} E` where `\nabla_{\mathbf{x}} E` is supported in the span of
`(\partial \mathbf{r}/\partial \mathbf{x})^T` and `\mathbf{e}_6` (time gradient), then the
primer row `\bm{\lambda}^T \mathbf{B}(\mathbf{x})` is strictly invariant across eclipse entry
and exit. -/
theorem primerRow_corner_invariant {μ πE dtE : ℝ} {x lamPlus : Fin 8 → ℝ}
    {gradRE : Fin 3 → ℝ} (hw : equinoctialW (x 1) (x 2) (x 5) ≠ 0) :
    let lamMinus : Fin 8 → ℝ :=
      fun i ↦ lamPlus i + πE * (∑ a : Fin 3, radialJacobian x a i * gradRE a +
        if i = 6 then dtE else 0)
    primerRow μ x lamMinus = primerRow μ x lamPlus := by
  intro lamMinus
  ext j
  unfold primerRow
  have horth : ∑ i : Fin 8, (∑ a : Fin 3, radialJacobian x a i * gradRE a) *
      gaussMatrixB μ x i j = 0 := by
    have hswap :
        ∑ i : Fin 8, (∑ a : Fin 3, radialJacobian x a i * gradRE a) * gaussMatrixB μ x i j =
        ∑ a : Fin 3, gradRE a * (radialJacobian x * gaussMatrixB μ x) a j := by
      simp only [Matrix.mul_apply, Fin.sum_univ_eight, Fin.sum_univ_three]
      ring
    rw [hswap, radialJacobian_mul_gaussMatrixB_eq_zero hw]
    simp
  calc
    ∑ i : Fin 8, lamMinus i * gaussMatrixB μ x i j
        = ∑ i : Fin 8, lamPlus i * gaussMatrixB μ x i j +
            πE * (∑ i : Fin 8, (∑ a : Fin 3, radialJacobian x a i * gradRE a) *
              gaussMatrixB μ x i j) +
            πE * (∑ i : Fin 8, (if i = 6 then dtE else 0) * gaussMatrixB μ x i j) := by
          simp only [lamMinus, Fin.sum_univ_eight]
          ring
    _ = ∑ i : Fin 8, lamPlus i * gaussMatrixB μ x i j := by
          rw [horth]
          simp [Fin.sum_univ_eight]

/-- Continuity of the reduced switching function `S` across Weierstrass–Erdmann eclipse entry
and exit jumps (Eq. 18). -/
theorem switchingFunction_corner_invariant {μ c m πE dtE : ℝ} {x lamPlus : Fin 8 → ℝ}
    {gradRE : Fin 3 → ℝ} (hw : equinoctialW (x 1) (x 2) (x 5) ≠ 0) :
    let lamMinus : Fin 8 → ℝ :=
      fun i ↦ lamPlus i + πE * (∑ a : Fin 3, radialJacobian x a i * gradRE a +
        if i = 6 then dtE else 0)
    switchingFunction μ c m x lamMinus = switchingFunction μ c m x lamPlus := by
  intro lamMinus
  ext lamM
  unfold switchingFunction
  rw [primerRow_corner_invariant hw]

/-! ### 5. Smooth L2-Norm Heaviside Unaveraged Approximation (Section 5.1, Eqs. 43–46) -/

/-- Smooth `L^2`-norm Heaviside approximation `k_e(E; \epsilon_E) = \frac{1}{2}(1 - E /
\sqrt{E^2 + \epsilon_E^2})` for the eclipsing constraint (Eq. 43). -/
def smoothEclipseFactor (E epsE : ℝ) : ℝ :=
  (1 / 2) * (1 - E / Real.sqrt (E ^ 2 + epsE ^ 2))

theorem smoothEclipseFactor_def (E epsE : ℝ) :
    smoothEclipseFactor E epsE = (1 / 2) * (1 - E / Real.sqrt (E ^ 2 + epsE ^ 2)) := by
  unfold smoothEclipseFactor; rfl

/-- Smoothed minimum-fuel cost integrand `\alpha \frac{T_{\min}}{c} + \alpha \frac{T_{\max} -
T_{\min}}{c} k_e [\sigma - \epsilon_S \sqrt{\sigma - \sigma^2}]` (Eq. 44). -/
def smoothMinimumFuelIntegrand (α tMin tMax c ke σ epsS : ℝ) : ℝ :=
  α * (tMin / c) + α * ((tMax - tMin) / c) * ke * (σ - epsS * Real.sqrt (σ - σ ^ 2))

/-- Smoothed unaveraged Hamiltonian with direction-minimized primer term (Eq. 45). -/
def smoothUnaveragedHamiltonian (μ α tMin tMax c ke σ m : ℝ) (x lam : Fin 8 → ℝ)
    (lamM : ℝ) (γ : Fin 3 → ℝ) (epsS : ℝ) : ℝ :=
  let T := thrustMagnitude tMin tMax ke σ
  smoothMinimumFuelIntegrand α tMin tMax c ke σ epsS +
    α * ∑ i : Fin 8, lam i * gaussMatrixA μ x i -
    α * vecNorm3 (primerRow μ x lam) * (T / m) +
    α * ∑ i : Fin 8, lam i * ∑ j : Fin 3, gaussMatrixB μ x i j * γ j -
    α * lamM * (T / c)

/-- Smooth `L^2`-norm Heaviside optimal throttle `\sigma^*(S; \epsilon_S) = \frac{1}{2}(1 - S /
\sqrt{S^2 + \epsilon_S^2})` (Eq. 46). -/
def smoothBangBangThrottle (S epsS : ℝ) : ℝ :=
  (1 / 2) * (1 - S / Real.sqrt (S ^ 2 + epsS ^ 2))

theorem smoothBangBangThrottle_def (S epsS : ℝ) :
    smoothBangBangThrottle S epsS = (1 / 2) * (1 - S / Real.sqrt (S ^ 2 + epsS ^ 2)) := by
  unfold smoothBangBangThrottle; rfl

/-- For `\epsilon_S \neq 0`, `smoothBangBangThrottle S epsS` lies strictly inside `(0, 1)`. -/
theorem smoothBangBangThrottle_mem_Ioo (S : ℝ) {epsS : ℝ} (heps : epsS ≠ 0) :
    smoothBangBangThrottle S epsS ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold smoothBangBangThrottle
  have hpos : 0 < Real.sqrt (S ^ 2 + epsS ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hlt : |S| < Real.sqrt (S ^ 2 + epsS ^ 2) := by
    have hsq : |S| ^ 2 < (Real.sqrt (S ^ 2 + epsS ^ 2)) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt (by positivity)]
      linarith [sq_pos_of_ne_zero heps]
    nlinarith [abs_nonneg S]
  have hdiv : |S / Real.sqrt (S ^ 2 + epsS ^ 2)| < 1 := by
    rw [abs_div, abs_of_pos hpos, div_lt_one hpos]
    exact hlt
  have hbounds := abs_lt.mp hdiv
  constructor <;> linarith

/-- Smooth optimal throttle theorem (Eq. 46): for `0 < \alpha`, `tMin < tMax`, `0 < c`, `0 < ke`,
and `0 < \epsilon_S`, `\sigma^* = smoothBangBangThrottle S \epsilon_S` is the unique global
minimizer of `smoothUnaveragedHamiltonian` on `\sigma \in [0, 1]`. -/
theorem smoothBangBangThrottle_minimizes {μ α tMin tMax c ke m : ℝ}
    (hα : 0 < α) (ht : tMin < tMax) (hc : 0 < c) (hke : 0 < ke)
    (x lam : Fin 8 → ℝ) (lamM : ℝ) (γ : Fin 3 → ℝ) {epsS : ℝ} (heps : 0 < epsS)
    {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    let S := switchingFunction μ c m x lam lamM
    smoothUnaveragedHamiltonian μ α tMin tMax c ke (smoothBangBangThrottle S epsS)
        m x lam lamM γ epsS ≤
      smoothUnaveragedHamiltonian μ α tMin tMax c ke σ m x lam lamM γ epsS := by
  intro S
  have hdecomp : ∀ s : ℝ,
      smoothUnaveragedHamiltonian μ α tMin tMax c ke s m x lam lamM γ epsS =
        smoothUnaveragedHamiltonian μ α tMin tMax c ke 0 m x lam lamM γ epsS +
          α * ((tMax - tMin) / c) * ke * (S * s - epsS * Real.sqrt (s - s ^ 2)) := by
    intro s
    dsimp only [S]
    unfold smoothUnaveragedHamiltonian smoothMinimumFuelIntegrand switchingFunction
    rw [thrustMagnitude_def, thrustMagnitude_def]
    norm_num
    field_simp [hc.ne']
    ring
  rw [hdecomp (smoothBangBangThrottle S epsS), hdecomp σ]
  have hfac : 0 < α * ((tMax - tMin) / c) * ke := by positivity
  -- Reduce to the scalar inequality S * σ* - ε * √(σ* - σ*²) ≤ S * σ - ε * √(σ - σ²)
  suffices hscalar :
      S * smoothBangBangThrottle S epsS -
          epsS * Real.sqrt (smoothBangBangThrottle S epsS - smoothBangBangThrottle S epsS ^ 2) ≤
        S * σ - epsS * Real.sqrt (σ - σ ^ 2) by
    nlinarith
  set R := Real.sqrt (S ^ 2 + epsS ^ 2)
  have hRpos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hRsq : R ^ 2 = S ^ 2 + epsS ^ 2 := Real.sq_sqrt (by positivity)
  have hopt_val :
      S * smoothBangBangThrottle S epsS -
          epsS * Real.sqrt (smoothBangBangThrottle S epsS - smoothBangBangThrottle S epsS ^ 2) =
        (S - R) / 2 := by
    unfold smoothBangBangThrottle
    change S * ((1 / 2) * (1 - S / R)) -
      epsS * Real.sqrt ((1 / 2) * (1 - S / R) - ((1 / 2) * (1 - S / R)) ^ 2) = (S - R) / 2
    have hinside :
        (1 / 2) * (1 - S / R) - ((1 / 2) * (1 - S / R)) ^ 2 = (epsS / (2 * R)) ^ 2 := by
      field_simp [hRpos.ne']
      linarith [hRsq]
    rw [hinside, Real.sqrt_sq (by positivity)]
    field_simp [hRpos.ne']
    linarith [hRsq]
  rw [hopt_val]
  -- By Cauchy–Schwarz, S * (1 - 2σ) + epsS * 2 * √(σ - σ²) ≤ R
  have hnonneg_σ : 0 ≤ σ - σ ^ 2 := by nlinarith [hσ.1, hσ.2]
  have hsq_rad : Real.sqrt (σ - σ ^ 2) ^ 2 = σ - σ ^ 2 := Real.sq_sqrt hnonneg_σ
  have hcs :
      (S * (1 - 2 * σ) + epsS * (2 * Real.sqrt (σ - σ ^ 2))) ^ 2 ≤ R ^ 2 := by
    have hlag :
        (S ^ 2 + epsS ^ 2) * ((1 - 2 * σ) ^ 2 + (2 * Real.sqrt (σ - σ ^ 2)) ^ 2) -
          (S * (1 - 2 * σ) + epsS * (2 * Real.sqrt (σ - σ ^ 2))) ^ 2 =
        (S * (2 * Real.sqrt (σ - σ ^ 2)) - epsS * (1 - 2 * σ)) ^ 2 := by ring
    have hunit : (1 - 2 * σ) ^ 2 + (2 * Real.sqrt (σ - σ ^ 2)) ^ 2 = 1 := by
      calc (1 - 2 * σ) ^ 2 + (2 * Real.sqrt (σ - σ ^ 2)) ^ 2
          = (1 - 2 * σ) ^ 2 + 4 * Real.sqrt (σ - σ ^ 2) ^ 2 := by ring
        _ = (1 - 2 * σ) ^ 2 + 4 * (σ - σ ^ 2) := by rw [hsq_rad]
        _ = 1 := by ring
    have hpos_sq : 0 ≤ (S * (2 * Real.sqrt (σ - σ ^ 2)) - epsS * (1 - 2 * σ)) ^ 2 :=
      sq_nonneg _
    nlinarith [hRsq, hlag, hunit, hpos_sq]
  have hlin : S * (1 - 2 * σ) + epsS * (2 * Real.sqrt (σ - σ ^ 2)) ≤ R := by
    nlinarith [hRpos]
  linarith

end

end

end Papers.arxiv_2505_11660
