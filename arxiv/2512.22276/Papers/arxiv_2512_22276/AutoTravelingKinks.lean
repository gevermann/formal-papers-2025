module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Susanto, N. Karjanto, "Discrete
   equations and auto-traveling kinks of the $ϕ^6$ model", arXiv:2512.22276 (v1),
   https://arxiv.org/abs/2512.22276v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2512_22276.ExceptionalModels
public import Papers.arxiv_2512_22276.SpecialModelsAndKinks
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Auto-Traveling Kinks and Regular-Perturbation Obstruction

Formalization of the analytical and asymptotic arguments of Section IV (`\label{auto}`,
lines 224--288, excluding `\eqref{maxv}`) of H. Susanto and N. Karjanto,
*Discrete equations and auto-traveling kinks of the $\phi^6$ model*, `arXiv:2512.22276v1`.

## Main declarations

- Non-exceptional discretization (`\eqref{g1}`): `nonExceptionalNonlinearity`,
  `nonExceptionalNonlinearity_consistent`, `nonExceptional_vacuum_static_solution`.
- Higher-order continuum expansion (`\eqref{cont1}`): `IsHigherOrderContinuumPhi6Solution`,
  `IsStaticHigherOrderContinuumPhi6Solution`, `continuum_h2_coeff_eq`,
  `discreteLaplacian_taylor_bound`, `siteAverage_one_taylor_bound`,
  `nonExceptional_continuum_expansion_of_bounds`, `nonExceptional_continuum_expansion`.
- Fredholm obstruction (`\eqref{exp}`--`\eqref{corr2}`): `fredholmRHS`,
  `integral_continuumKink_deriv_fourth_mul_deriv`,
  `integral_continuumKink_sq_second_deriv_mul_deriv`, `integral_fredholmRHS_mul_deriv`,
  `no_bounded_correction_solution`, `no_regular_perturbation_static_kink`.
- Collective-coordinate acceleration (`\eqref{post}`): `continuumKink_goldstoneNormSq`,
  `integral_continuumKink_second_deriv_mul_deriv`, `collective_coordinate_ansatz_lhs_integral`,
  `collective_coordinate_ansatz_rhs_integral`, `collective_coordinate_kink_acceleration`.
- Effective-potential heuristic identity and homogeneous equilibria:
  `effective_potential_identity`, `higherOrderContinuum_effective_potential_residual`,
  `higherOrderContinuum_vacuum_equilibria`.

## Source correspondence

- `25Christmas-arXiv.tex`:
  - Section IV (`\label{auto}`, `\eqref{g1}`--`\eqref{post}` and effective potential,
    lines 224--288): all declarations in this module (`\eqref{maxv}` is formalized in
    `DispersionAndFrenkelKontorova.lean`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_22276

open scoped ContDiff

/-! ### Non-Exceptional Discretization (`\eqref{g1}`) -/

/-- Non-exceptional three-point lattice nonlinearity
$f(\phi_{n-1}, \phi_n, \phi_{n+1}) = -\phi_n + 4[\phi_{\mathrm{av}}^{(1)}]^3 - 3\phi_n^5$
(Eq. `\eqref{g1}`). -/
@[expose] def nonExceptionalNonlinearity (φm φ0 φp : ℝ) : ℝ :=
  -φ0 + 4 * siteAverage 1 φm φp ^ 3 - 3 * φ0 ^ 5

theorem nonExceptionalNonlinearity_def :
    nonExceptionalNonlinearity =
      fun φm φ0 φp ↦ -φ0 + 4 * siteAverage 1 φm φp ^ 3 - 3 * φ0 ^ 5 := rfl

@[simp]
theorem nonExceptionalNonlinearity_apply (φm φ0 φp : ℝ) :
    nonExceptionalNonlinearity φm φ0 φp =
      -φ0 + 4 * siteAverage 1 φm φp ^ 3 - 3 * φ0 ^ 5 := rfl

/-- The non-exceptional discretization Eq. `\eqref{g1}` is consistent with the continuum
$\phi^6$ nonlinearity $-U'(\phi) = -\phi + 4\phi^3 - 3\phi^5$. -/
theorem nonExceptionalNonlinearity_consistent :
    IsConsistentNonlinearity nonExceptionalNonlinearity := fun φ ↦ by
  rw [nonExceptionalNonlinearity_apply, siteAverage_def, phi6ContinuumNonlinearity_eq_poly]
  ring

/-- Homogeneous states $\phi \in \{-1, 0, 1\}$ are exact static equilibria of Eq. `\eqref{g1}`. -/
theorem nonExceptional_vacuum_static_solution {h φ₀ : ℝ}
    (hvac : φ₀ = 0 ∨ φ₀ = 1 ∨ φ₀ = -1) :
    IsStaticDiscretePhi6Solution h nonExceptionalNonlinearity (fun _ ↦ φ₀) := fun _ ↦ by
  rw [discreteLaplacian_def, nonExceptionalNonlinearity_consistent φ₀,
    phi6ContinuumNonlinearity_eq_poly]
  rcases hvac with rfl | rfl | rfl <;> ring

/-! ### Higher-Order $O(h^2)$ Continuum Expansion (`\eqref{cont1}`) -/

/-- A scalar field $\phi(x, t)$ solves the $O(h^2)$-corrected continuum $\phi^6$ PDE
$\phi_{tt} = \phi_{xx} - \phi + 4\phi^3 - 3\phi^5 +
\frac{h^2}{12}(\partial_x^4 \phi + 72\phi^2 \phi_{xx})$ (Eq. `\eqref{cont1}`). -/
def IsHigherOrderContinuumPhi6Solution (h : ℝ) (φ : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ, iteratedDeriv 2 (fun τ ↦ φ x τ) t =
    iteratedDeriv 2 (fun ξ ↦ φ ξ t) x - phi6PotentialDeriv (φ x t) +
      (h ^ 2 / 12) * (iteratedDeriv 4 (fun ξ ↦ φ ξ t) x +
        72 * φ x t ^ 2 * iteratedDeriv 2 (fun ξ ↦ φ ξ t) x)

@[simp]
theorem isHigherOrderContinuumPhi6Solution_iff (h : ℝ) (φ : ℝ → ℝ → ℝ) :
    IsHigherOrderContinuumPhi6Solution h φ ↔
      ∀ x t : ℝ, iteratedDeriv 2 (fun τ ↦ φ x τ) t =
        iteratedDeriv 2 (fun ξ ↦ φ ξ t) x - phi6PotentialDeriv (φ x t) +
          (h ^ 2 / 12) * (iteratedDeriv 4 (fun ξ ↦ φ ξ t) x +
            72 * φ x t ^ 2 * iteratedDeriv 2 (fun ξ ↦ φ ξ t) x) := Iff.rfl

/-- At $h = 0$, Eq. `\eqref{cont1}` reduces to Eq. `\eqref{continuumlimit}`. -/
theorem isHigherOrderContinuumPhi6Solution_zero_iff (φ : ℝ → ℝ → ℝ) :
    IsHigherOrderContinuumPhi6Solution 0 φ ↔ IsContinuumPhi6Solution φ := by
  rw [isHigherOrderContinuumPhi6Solution_iff]
  refine ⟨fun h x t ↦ ?_, fun h x t ↦ ?_⟩
  · have ht := h x t
    have hz : ((0 : ℝ) ^ 2 / 12) * (iteratedDeriv 4 (fun ξ ↦ φ ξ t) x +
        72 * φ x t ^ 2 * iteratedDeriv 2 (fun ξ ↦ φ ξ t) x) = 0 := by ring
    rwa [hz, add_zero] at ht
  · have ht : iteratedDeriv 2 (fun τ ↦ φ x τ) t =
        iteratedDeriv 2 (fun ξ ↦ φ ξ t) x - phi6PotentialDeriv (φ x t) := h x t
    rw [ht]; ring

/-- A static profile $\phi(x)$ solves the time-independent $O(h^2)$-corrected continuum
$\phi^6$ ODE $\phi_{xx} - U'(\phi) + \frac{h^2}{12}(\partial_x^4\phi + 72\phi^2\phi_{xx}) = 0$
associated with Eq. `\eqref{cont1}`. -/
def IsStaticHigherOrderContinuumPhi6Solution (h : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, iteratedDeriv 2 φ x - phi6PotentialDeriv (φ x) +
    (h ^ 2 / 12) * (iteratedDeriv 4 φ x + 72 * φ x ^ 2 * iteratedDeriv 2 φ x) = 0

@[simp]
theorem isStaticHigherOrderContinuumPhi6Solution_iff (h : ℝ) (φ : ℝ → ℝ) :
    IsStaticHigherOrderContinuumPhi6Solution h φ ↔
      ∀ x : ℝ, iteratedDeriv 2 φ x - phi6PotentialDeriv (φ x) +
        (h ^ 2 / 12) * (iteratedDeriv 4 φ x + 72 * φ x ^ 2 * iteratedDeriv 2 φ x) = 0 := Iff.rfl

/-- A stationary field $(x, t) \mapsto \phi(x)$ solves Eq. `\eqref{cont1}` if and only if
$\phi$ solves the static fourth-order ODE. -/
theorem isHigherOrderContinuumPhi6Solution_static_iff (h : ℝ) (φ : ℝ → ℝ) :
    IsHigherOrderContinuumPhi6Solution h (fun x _ ↦ φ x) ↔
      IsStaticHigherOrderContinuumPhi6Solution h φ := by
  have hzero : ∀ x t : ℝ, iteratedDeriv 2 (fun _ : ℝ ↦ φ x) t = 0 := fun x t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; simp
  simp only [isHigherOrderContinuumPhi6Solution_iff, isStaticHigherOrderContinuumPhi6Solution_iff]
  refine ⟨fun hsol x ↦ ?_, fun hstat x t ↦ by rw [hzero, hstat x]⟩
  have ht := hsol x 0; rw [hzero] at ht; exact ht.symm

/-- Algebraic identity for the $O(h^2)$ coefficient in Eq. `\eqref{cont1}`:
$\frac{1}{12}\phi^{(4)} + 6\phi^2\phi'' = \frac{1}{12}(\phi^{(4)} + 72\phi^2\phi'')$. -/
theorem continuum_h2_coeff_eq (φ0 φ2 φ4 : ℝ) :
    (1 / 12 : ℝ) * φ4 + 6 * φ0 ^ 2 * φ2 = (1 / 12) * (φ4 + 72 * φ0 ^ 2 * φ2) := by
  ring

private lemma taylorWithinEval_uIcc_eq {φ : ℝ → ℝ} {n : ℕ} (hφ : ContDiff ℝ (n + 1) φ)
    {x y : ℝ} (hxy : x ≠ y) :
    taylorWithinEval φ n (Set.uIcc x y) x y =
      ∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ * (y - x) ^ k * iteratedDeriv k φ x := by
  have hu := uniqueDiffOn_uIcc hxy
  rw [taylor_within_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : (k : ℕ∞ω) ≤ (n : ℕ∞ω) + 1 := by exact_mod_cast (Finset.mem_range.mp hk).le
  rw [smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv hu
    ((hφ.of_le hk_le).contDiffAt) Set.left_mem_uIcc]

private lemma mem_Icc_abs_of_uIoo {x h s ξ : ℝ} (hs : s = 1 ∨ s = -1)
    (hξ : ξ ∈ Set.uIoo x (x + s * h)) : ξ ∈ Set.Icc (x - |h|) (x + |h|) := by
  have hsh : |s * h| = |h| := by rcases hs with rfl | rfl <;> simp
  exact ⟨le_trans (le_min (by linarith [abs_nonneg h]) (by linarith [hsh ▸ neg_abs_le (s * h)]))
      (le_of_lt hξ.1),
    le_trans (le_of_lt hξ.2)
      (max_le (by linarith [abs_nonneg h]) (by linarith [hsh ▸ le_abs_self (s * h)]))⟩

/-- Fourth-order Taylor remainder bound for the central discrete Laplacian:
$\left|\frac{\phi(x + h) - 2\phi(x) + \phi(x - h)}{h^2} - \phi''(x)
- \frac{h^2}{12}\phi^{(4)}(x)\right| \le \frac{M_6}{360} h^4$ whenever $h \neq 0$ and
$|\phi^{(6)}| \le M_6$ on $[x - |h|, x + |h|]$. -/
theorem discreteLaplacian_taylor_bound {φ : ℝ → ℝ} (hφ : ContDiff ℝ 6 φ) {x h M₆ : ℝ}
    (hh : h ≠ 0) (hM₆ : ∀ y ∈ Set.Icc (x - |h|) (x + |h|), |iteratedDeriv 6 φ y| ≤ M₆) :
    |discreteLaplacian h (φ (x - h)) (φ x) (φ (x + h)) - iteratedDeriv 2 φ x -
      (h ^ 2 / 12) * iteratedDeriv 4 φ x| ≤ (M₆ / 360) * h ^ 4 := by
  have hφ6 : ContDiff ℝ ((5 : ℕ) + 1) φ := hφ.of_le (by exact_mod_cast (by decide : 5 + 1 ≤ 6))
  have hxp : x ≠ x + 1 * h := fun heq ↦ hh (by linarith)
  have hxm : x ≠ x + (-1) * h := fun heq ↦ hh (by linarith)
  obtain ⟨ξp, hξp, hp⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 5) hxp hφ6.contDiffOn
  obtain ⟨ξm, hξm, hm⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 5) hxm hφ6.contDiffOn
  rw [taylorWithinEval_uIcc_eq (n := 5) hφ6 hxp] at hp
  rw [taylorWithinEval_uIcc_eq (n := 5) hφ6 hxm] at hm
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at hp hm
  norm_num at hp hm
  have hlap : discreteLaplacian h (φ (x - h)) (φ x) (φ (x + h)) - iteratedDeriv 2 φ x -
      (h ^ 2 / 12) * iteratedDeriv 4 φ x =
      ((iteratedDeriv 6 φ ξp + iteratedDeriv 6 φ ξm) / 720) * h ^ 4 := by
    rw [discreteLaplacian_def]
    have hcomb : φ (x + h) - 2 * φ x + φ (x - h) - h ^ 2 * iteratedDeriv 2 φ x -
        (h ^ 4 / 12) * iteratedDeriv 4 φ x =
        (iteratedDeriv 6 φ ξp + iteratedDeriv 6 φ ξm) * h ^ 6 / 720 := by
      rw [show x - h = x + -h by ring]
      linear_combination hp + hm
    rw [sub_sub, div_sub' (pow_ne_zero 2 hh), div_eq_iff (pow_ne_zero 2 hh)]
    linear_combination hcomb
  have htri : |iteratedDeriv 6 φ ξp + iteratedDeriv 6 φ ξm| ≤ 2 * M₆ :=
    ((abs_add_le _ _).trans (add_le_add (hM₆ ξp (mem_Icc_abs_of_uIoo (Or.inl rfl) hξp))
      (hM₆ ξm (mem_Icc_abs_of_uIoo (Or.inr rfl) hξm)))).trans_eq (two_mul M₆).symm
  rw [hlap, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 720),
    abs_of_nonneg (by positivity : 0 ≤ h ^ 4)]
  calc |iteratedDeriv 6 φ ξp + iteratedDeriv 6 φ ξm| / 720 * h ^ 4
      ≤ (2 * M₆) / 720 * h ^ 4 := by gcongr
    _ = (M₆ / 360) * h ^ 4 := by ring

/-- Fourth-order Taylor remainder bound for the nearest-neighbor average:
$\left|\frac{\phi(x + h) + \phi(x - h)}{2} - \phi(x) - \frac{h^2}{2}\phi''(x)\right|
\le \frac{M_4}{24} h^4$ whenever $|\phi^{(4)}| \le M_4$ on $[x - |h|, x + |h|]$. -/
theorem siteAverage_one_taylor_bound {φ : ℝ → ℝ} (hφ : ContDiff ℝ 4 φ) {x h M₄ : ℝ}
    (hM₄ : ∀ y ∈ Set.Icc (x - |h|) (x + |h|), |iteratedDeriv 4 φ y| ≤ M₄) :
    |siteAverage 1 (φ (x - h)) (φ (x + h)) - (φ x + (h ^ 2 / 2) * iteratedDeriv 2 φ x)| ≤
      (M₄ / 24) * h ^ 4 := by
  by_cases hh : h = 0
  · subst hh; simp [siteAverage_def]; ring
  have hφ4 : ContDiff ℝ ((3 : ℕ) + 1) φ := hφ.of_le (by exact_mod_cast (by decide : 3 + 1 ≤ 4))
  have hxp : x ≠ x + 1 * h := fun heq ↦ hh (by linarith)
  have hxm : x ≠ x + (-1) * h := fun heq ↦ hh (by linarith)
  obtain ⟨ηp, hηp, hp⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hxp hφ4.contDiffOn
  obtain ⟨ηm, hηm, hm⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hxm hφ4.contDiffOn
  rw [taylorWithinEval_uIcc_eq (n := 3) hφ4 hxp] at hp
  rw [taylorWithinEval_uIcc_eq (n := 3) hφ4 hxm] at hm
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at hp hm
  norm_num at hp hm
  have hav : siteAverage 1 (φ (x - h)) (φ (x + h)) - (φ x + (h ^ 2 / 2) * iteratedDeriv 2 φ x) =
      ((iteratedDeriv 4 φ ηp + iteratedDeriv 4 φ ηm) / 48) * h ^ 4 := by
    rw [siteAverage_def, show x - h = x + -h by ring]
    linear_combination (hp + hm) / 2
  have htri : |iteratedDeriv 4 φ ηp + iteratedDeriv 4 φ ηm| ≤ 2 * M₄ :=
    ((abs_add_le _ _).trans (add_le_add (hM₄ ηp (mem_Icc_abs_of_uIoo (Or.inl rfl) hηp))
      (hM₄ ηm (mem_Icc_abs_of_uIoo (Or.inr rfl) hηm)))).trans_eq (two_mul M₄).symm
  rw [hav, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 48),
    abs_of_nonneg (by positivity : 0 ≤ h ^ 4)]
  calc |iteratedDeriv 4 φ ηp + iteratedDeriv 4 φ ηm| / 48 * h ^ 4
      ≤ (2 * M₄) / 48 * h ^ 4 := by gcongr
    _ = (M₄ / 24) * h ^ 4 := by ring

private lemma abs_add_le_add {a b c d : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ d) : |a + b| ≤ c + d :=
  (abs_add_le a b).trans (add_le_add ha hb)

private lemma abs_mul_le_mul {a b c d : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ d) : |a * b| ≤ c * d :=
  (abs_mul a b).symm ▸ mul_le_mul ha hb (abs_nonneg b) (le_trans (abs_nonneg a) ha)

private lemma abs_const_mul_le {c a B : ℝ} (hc : 0 ≤ c) (ha : |a| ≤ B) : |c * a| ≤ c * B := by
  rw [abs_mul, abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_left ha hc

private lemma abs_pow_le_pow {a c : ℝ} (ha : |a| ≤ c) (n : ℕ) : |a ^ n| ≤ c ^ n :=
  (abs_pow a n).symm ▸ pow_le_pow_left₀ (abs_nonneg a) ha n

/-- Explicit $O(h^4)$ remainder estimate for Eq. `\eqref{cont1}` from derivative bounds up to
order $6$ on $[x - |h|, x + |h|]$. -/
theorem nonExceptional_continuum_expansion_of_bounds {φ : ℝ → ℝ} (hφ : ContDiff ℝ 6 φ)
    {x h M₀ M₂ M₄ M₆ : ℝ} (hh : h ≠ 0) (hh1 : |h| ≤ 1)
    (hM₀ : |φ x| ≤ M₀) (hM₂ : |iteratedDeriv 2 φ x| ≤ M₂)
    (hM₄ : ∀ y ∈ Set.Icc (x - |h|) (x + |h|), |iteratedDeriv 4 φ y| ≤ M₄)
    (hM₆ : ∀ y ∈ Set.Icc (x - |h|) (x + |h|), |iteratedDeriv 6 φ y| ≤ M₆) :
    |discreteLaplacian h (φ (x - h)) (φ x) (φ (x + h)) +
        nonExceptionalNonlinearity (φ (x - h)) (φ x) (φ (x + h)) -
        (iteratedDeriv 2 φ x + phi6ContinuumNonlinearity (φ x) +
          (h ^ 2 / 12) * (iteratedDeriv 4 φ x + 72 * φ x ^ 2 * iteratedDeriv 2 φ x))| ≤
      (M₆ / 360 + M₀ ^ 2 * M₄ / 2 + 12 * M₀ * (M₂ / 2 + M₄ / 24) ^ 2 +
        4 * (M₂ / 2 + M₄ / 24) ^ 3) * h ^ 4 := by
  have hM0_nn : 0 ≤ M₀ := le_trans (abs_nonneg _) hM₀
  have hM4_nn : 0 ≤ M₄ := le_trans (abs_nonneg _)
    (hM₄ x ⟨by linarith [abs_nonneg h], by linarith [abs_nonneg h]⟩)
  have hD := discreteLaplacian_taylor_bound hφ hh hM₆
  have hS := siteAverage_one_taylor_bound
    (hφ.of_le (by exact_mod_cast (by decide : 4 ≤ 6))) hM₄
  set D_err := discreteLaplacian h (φ (x - h)) (φ x) (φ (x + h)) - iteratedDeriv 2 φ x -
    (h ^ 2 / 12) * iteratedDeriv 4 φ x
  set S_err := siteAverage 1 (φ (x - h)) (φ (x + h)) - (φ x + (h ^ 2 / 2) * iteratedDeriv 2 φ x)
  set δ := siteAverage 1 (φ (x - h)) (φ (x + h)) - φ x
  have hid : discreteLaplacian h (φ (x - h)) (φ x) (φ (x + h)) +
      nonExceptionalNonlinearity (φ (x - h)) (φ x) (φ (x + h)) -
      (iteratedDeriv 2 φ x + phi6ContinuumNonlinearity (φ x) +
        (h ^ 2 / 12) * (iteratedDeriv 4 φ x + 72 * φ x ^ 2 * iteratedDeriv 2 φ x)) =
      D_err + 12 * φ x ^ 2 * S_err + 12 * φ x * δ ^ 2 + 4 * δ ^ 3 := by
    rw [nonExceptionalNonlinearity_apply, phi6ContinuumNonlinearity_eq_poly]
    dsimp [D_err, S_err, δ]; ring
  have hh2_le1 : h ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg h) hh1 2
  have hh4_le_h2 : h ^ 4 ≤ h ^ 2 := by nlinarith [sq_nonneg h]
  have hh6_le_h4 : h ^ 6 ≤ h ^ 4 := by nlinarith [sq_nonneg h, sq_nonneg (h ^ 2)]
  set K := M₂ / 2 + M₄ / 24
  have hK_nn : 0 ≤ K := by have := le_trans (abs_nonneg _) hM₂; positivity
  have hδ_abs : |δ| ≤ K * h ^ 2 := by
    have ht1 : |(h ^ 2 / 2) * iteratedDeriv 2 φ x| ≤ (M₂ / 2) * h ^ 2 :=
      (abs_const_mul_le (by positivity) hM₂).trans_eq (by ring)
    have ht2 : |S_err| ≤ (M₄ / 24) * h ^ 2 := hS.trans (by gcongr)
    rw [show δ = (h ^ 2 / 2) * iteratedDeriv 2 φ x + S_err by dsimp [δ, S_err]; ring]
    exact (abs_add_le_add ht1 ht2).trans_eq (by dsimp [K]; ring)
  have hδ2 : |δ ^ 2| ≤ K ^ 2 * h ^ 4 := (abs_pow_le_pow hδ_abs 2).trans_eq (by ring)
  have hδ3 : |δ ^ 3| ≤ K ^ 3 * h ^ 4 := (abs_pow_le_pow hδ_abs 3).trans
    (by calc (K * h ^ 2) ^ 3 = K ^ 3 * h ^ 6 := by ring
      _ ≤ K ^ 3 * h ^ 4 := by gcongr)
  have hb1 : |12 * φ x ^ 2 * S_err| ≤ (M₀ ^ 2 * M₄ / 2) * h ^ 4 := by
    calc |12 * φ x ^ 2 * S_err| ≤ (12 * M₀ ^ 2) * ((M₄ / 24) * h ^ 4) :=
          abs_mul_le_mul (abs_const_mul_le (by norm_num : (0 : ℝ) ≤ 12) (abs_pow_le_pow hM₀ 2)) hS
      _ = (M₀ ^ 2 * M₄ / 2) * h ^ 4 := by ring
  have hb2 : |12 * φ x * δ ^ 2| ≤ (12 * M₀ * K ^ 2) * h ^ 4 := by
    calc |12 * φ x * δ ^ 2| ≤ (12 * M₀) * (K ^ 2 * h ^ 4) :=
          abs_mul_le_mul (abs_const_mul_le (by norm_num : (0 : ℝ) ≤ 12) hM₀) hδ2
      _ = (12 * M₀ * K ^ 2) * h ^ 4 := by ring
  have hb3 : |4 * δ ^ 3| ≤ (4 * K ^ 3) * h ^ 4 := by
    calc |4 * δ ^ 3| ≤ 4 * (K ^ 3 * h ^ 4) := abs_const_mul_le (by norm_num : (0 : ℝ) ≤ 4) hδ3
      _ = (4 * K ^ 3) * h ^ 4 := by ring
  rw [hid]
  exact (abs_add_le_add (abs_add_le_add (abs_add_le_add hD hb1) hb2) hb3).trans_eq
    (by dsimp [K]; ring)

/-- Continuum $O(h^2)$ expansion Eq. `\eqref{cont1}` for any $C^6$ spatial profile $\phi$:
for fixed $x \in \mathbb{R}$, the discretization error beyond Eq. `\eqref{cont1}` is $O(h^4)$
for $|h| \le 1$, $h \neq 0$. -/
theorem nonExceptional_continuum_expansion {φ : ℝ → ℝ} (hφ : ContDiff ℝ 6 φ) (x : ℝ) :
    ∃ C ≥ 0, ∀ h : ℝ, h ≠ 0 → |h| ≤ 1 →
      |discreteLaplacian h (φ (x - h)) (φ x) (φ (x + h)) +
          nonExceptionalNonlinearity (φ (x - h)) (φ x) (φ (x + h)) -
          (iteratedDeriv 2 φ x + phi6ContinuumNonlinearity (φ x) +
            (h ^ 2 / 12) * (iteratedDeriv 4 φ x + 72 * φ x ^ 2 * iteratedDeriv 2 φ x))| ≤
        C * h ^ 4 := by
  obtain ⟨M₄, hM₄_top⟩ := (isCompact_Icc (a := x - 1) (b := x + 1)).bddAbove_image
    ((hφ.continuous_iteratedDeriv 4 (by exact_mod_cast (by decide : 4 ≤ 6))).abs.continuousOn)
  obtain ⟨M₆, hM₆_top⟩ := (isCompact_Icc (a := x - 1) (b := x + 1)).bddAbove_image
    ((hφ.continuous_iteratedDeriv' 6).abs.continuousOn)
  have hM4 : ∀ y ∈ Set.Icc (x - 1) (x + 1), |iteratedDeriv 4 φ y| ≤ M₄ := fun _ hy ↦
    hM₄_top (Set.mem_image_of_mem _ hy)
  have hM6 : ∀ y ∈ Set.Icc (x - 1) (x + 1), |iteratedDeriv 6 φ y| ≤ M₆ := fun _ hy ↦
    hM₆_top (Set.mem_image_of_mem _ hy)
  have hx1 : x ∈ Set.Icc (x - 1) (x + 1) := ⟨by linarith, by linarith⟩
  have hM4_nn : 0 ≤ M₄ := le_trans (abs_nonneg _) (hM4 x hx1)
  have hM6_nn : 0 ≤ M₆ := le_trans (abs_nonneg _) (hM6 x hx1)
  refine ⟨M₆ / 360 + |φ x| ^ 2 * M₄ / 2 + 12 * |φ x| * (|iteratedDeriv 2 φ x| / 2 + M₄ / 24) ^ 2 +
    4 * (|iteratedDeriv 2 φ x| / 2 + M₄ / 24) ^ 3, by positivity, fun h hh hh1 ↦ ?_⟩
  have hsub : Set.Icc (x - |h|) (x + |h|) ⊆ Set.Icc (x - 1) (x + 1) :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  exact nonExceptional_continuum_expansion_of_bounds hφ hh hh1 le_rfl le_rfl
    (fun y hy ↦ hM4 y (hsub hy)) (fun y hy ↦ hM6 y (hsub hy))

/-! ### Fredholm Obstruction and Nonexistence of Regular Perturbations
(`\eqref{exp}`--`\eqref{corr2}`) -/

/-- Right-hand side $\frac{1}{12}\partial_x^4 \Phi_K + 6\Phi_K^2 \partial_x^2 \Phi_K$ of the
first-order regular-perturbation correction equation Eq. `\eqref{corr}`. -/
@[expose] def fredholmRHS (x : ℝ) : ℝ :=
  (1 / 12) * iteratedDeriv 4 continuumKink x +
    6 * continuumKink x ^ 2 * iteratedDeriv 2 continuumKink x

theorem fredholmRHS_def :
    fredholmRHS = fun x ↦ (1 / 12) * iteratedDeriv 4 continuumKink x +
      6 * continuumKink x ^ 2 * iteratedDeriv 2 continuumKink x := rfl

@[simp]
theorem fredholmRHS_apply (x : ℝ) :
    fredholmRHS x = (1 / 12) * iteratedDeriv 4 continuumKink x +
      6 * continuumKink x ^ 2 * iteratedDeriv 2 continuumKink x := rfl

private lemma hasDerivAt_iteratedDeriv_continuumKink (k : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv k continuumKink) (iteratedDeriv (k + 1) continuumKink x) x := by
  rw [iteratedDeriv_succ]
  exact ((contDiff_continuumKink.differentiable_iteratedDeriv k
    (WithTop.coe_lt_top _)) x).hasDerivAt

private lemma continuous_iteratedDeriv_continuumKink (k : ℕ) :
    Continuous (iteratedDeriv k continuumKink) :=
  contDiff_continuumKink.continuous_iteratedDeriv k le_top

private lemma continuous_deriv_continuumKink : Continuous (deriv continuumKink) :=
  iteratedDeriv_one (f := continuumKink) ▸ continuous_iteratedDeriv_continuumKink 1

private lemma integrable_of_cont_bound_exp {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ x : ℝ, |f x| ≤ C * Real.exp (-|x|)) : MeasureTheory.Integrable f :=
  (integrable_exp_neg_abs.const_mul C).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

private lemma abs_deriv_continuumKink_le_one (x : ℝ) : |deriv continuumKink x| ≤ 1 :=
  (abs_deriv_continuumKink_le x).trans (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg x]))

private lemma integrable_deriv_continuumKink_sq :
    MeasureTheory.Integrable (fun x : ℝ ↦ (deriv continuumKink x) ^ 2) :=
  integrable_of_cont_bound_exp (continuous_deriv_continuumKink.pow 2) (C := 1) fun x ↦ by
    rw [abs_pow, pow_two, one_mul]
    exact (mul_le_mul (abs_deriv_continuumKink_le_one x) (abs_deriv_continuumKink_le x)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma integrable_kink_d2_d1 :
    MeasureTheory.Integrable
      (fun x : ℝ ↦ iteratedDeriv 2 continuumKink x * deriv continuumKink x) :=
  integrable_of_cont_bound_exp
    ((continuous_iteratedDeriv_continuumKink 2).mul continuous_deriv_continuumKink) (C := 2)
    fun x ↦ (abs_mul_le_mul (abs_iteratedDeriv_two_continuumKink_le x)
      (abs_deriv_continuumKink_le_one x)).trans_eq (mul_one _)

private lemma integrable_kink_d4_d1 :
    MeasureTheory.Integrable
      (fun x : ℝ ↦ iteratedDeriv 4 continuumKink x * deriv continuumKink x) :=
  integrable_of_cont_bound_exp
    ((continuous_iteratedDeriv_continuumKink 4).mul continuous_deriv_continuumKink) (C := 145)
    fun x ↦ (abs_mul_le_mul (abs_iteratedDeriv_four_continuumKink_le x)
      (abs_deriv_continuumKink_le_one x)).trans_eq (mul_one _)

private lemma integrable_kink_sq_d2_d1 :
    MeasureTheory.Integrable (fun x : ℝ ↦
      continuumKink x ^ 2 * iteratedDeriv 2 continuumKink x * deriv continuumKink x) :=
  integrable_of_cont_bound_exp
    (((continuous_continuumKink.pow 2).mul (continuous_iteratedDeriv_continuumKink 2)).mul
      continuous_deriv_continuumKink) (C := 2) fun x ↦ by
    have hk2 : |continuumKink x ^ 2| ≤ 1 := by
      have := continuumKink_pos x; have := continuumKink_lt_one x
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
    exact (abs_mul_le_mul (abs_mul_le_mul hk2 (abs_iteratedDeriv_two_continuumKink_le x))
      (abs_deriv_continuumKink_le_one x)).trans_eq (by ring)

private lemma tendsto_zero_of_exp_bound {f : ℝ → ℝ} {C : ℝ}
    (hC : ∀ x : ℝ, |f x| ≤ C * Real.exp (-|x|)) :
    Filter.Tendsto f Filter.atBot (nhds 0) ∧ Filter.Tendsto f Filter.atTop (nhds 0) := by
  have hexp_bot : Filter.Tendsto (fun x : ℝ ↦ Real.exp (-|x|)) Filter.atBot (nhds 0) :=
    Real.tendsto_exp_atBot.congr' <| by
      filter_upwards [Filter.eventually_lt_atBot (0 : ℝ)] with x hx; simp [abs_of_neg hx]
  have hexp_top : Filter.Tendsto (fun x : ℝ ↦ Real.exp (-|x|)) Filter.atTop (nhds 0) :=
    (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot).congr' <| by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx; simp [abs_of_pos hx]
  exact ⟨squeeze_zero_norm (fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
    (by simpa using hexp_bot.const_mul C),
    squeeze_zero_norm (fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
    (by simpa using hexp_top.const_mul C)⟩

/-- Orthogonality of the fourth derivative of $\Phi_K$ to the Goldstone mode:
$\int_{-\infty}^\infty \Phi_K^{(4)}(x) \Phi_K'(x) \, dx = 0$. -/
theorem integral_continuumKink_deriv_fourth_mul_deriv :
    ∫ x : ℝ, iteratedDeriv 4 continuumKink x * deriv continuumKink x = 0 := by
  let G : ℝ → ℝ := fun x ↦
    iteratedDeriv 3 continuumKink x * deriv continuumKink x -
      (1 / 2) * iteratedDeriv 2 continuumKink x ^ 2
  have hderiv : ∀ x : ℝ,
      HasDerivAt G (iteratedDeriv 4 continuumKink x * deriv continuumKink x) x := fun x ↦ by
    have hd1 : HasDerivAt (deriv continuumKink) (iteratedDeriv 2 continuumKink x) x :=
      iteratedDeriv_one (f := continuumKink) ▸ hasDerivAt_iteratedDeriv_continuumKink 1 x
    refine (((hasDerivAt_iteratedDeriv_continuumKink 3 x).mul hd1).sub
      (((hasDerivAt_iteratedDeriv_continuumKink 2 x).pow 2).const_mul
        (1 / 2 : ℝ))).congr_deriv (by ring)
  have hG_bd : ∀ x : ℝ, |G x| ≤ 18 * Real.exp (-|x|) := fun x ↦ by
    have h2 := abs_iteratedDeriv_two_continuumKink_le x
    have h2_two : |iteratedDeriv 2 continuumKink x| ≤ 2 :=
      h2.trans (by linarith [Real.exp_le_one_iff.mpr (show -|x| ≤ 0 by linarith [abs_nonneg x])])
    have hm2 := abs_const_mul_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (abs_mul_le_mul h2_two h2)
    rw [← pow_two] at hm2
    have hsub := (abs_sub _ _).trans (add_le_add
      (abs_mul_le_mul (abs_iteratedDeriv_three_continuumKink_le x)
        (abs_deriv_continuumKink_le_one x)) hm2)
    dsimp only [G]; linarith
  obtain ⟨hbot, htop⟩ := tendsto_zero_of_exp_bound hG_bd
  rw [MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv integrable_kink_d4_d1 hbot htop,
    sub_self]

/-- Nonvanishing integral of the cubic correction projection onto the Goldstone mode
(Eq. `\eqref{corr2}`):
$\int_{-\infty}^{\infty} \Phi_K(x)^2 \Phi_K''(x) \Phi_K'(x) \, dx = -\frac{1}{24}$. -/
theorem integral_continuumKink_sq_second_deriv_mul_deriv :
    ∫ x : ℝ, continuumKink x ^ 2 * iteratedDeriv 2 continuumKink x * deriv continuumKink x =
      -(1 / 24) := by
  let F : ℝ → ℝ := fun x ↦
    (1 / 4) * continuumKink x ^ 4 - (2 / 3) * continuumKink x ^ 6 + (3 / 8) * continuumKink x ^ 8
  have hderiv : ∀ x : ℝ, HasDerivAt F
      (continuumKink x ^ 2 * iteratedDeriv 2 continuumKink x * deriv continuumKink x) x :=
    fun x ↦ by
      have hk : HasDerivAt continuumKink (deriv continuumKink x) x :=
        (hasDerivAt_continuumKink x).congr_deriv (deriv_continuumKink x).symm
      refine ((((hk.pow 4).const_mul (1 / 4 : ℝ)).sub
        ((hk.pow 6).const_mul (2 / 3 : ℝ))).add
        ((hk.pow 8).const_mul (3 / 8 : ℝ))).congr_deriv ?_
      rw [iteratedDeriv_two_continuumKink, phi6PotentialDeriv_def]; ring
  have hbot : Filter.Tendsto F Filter.atBot (nhds 0) := by
    simpa [F] using (((continuumKink_tendsto_atBot.pow 4).const_mul (1 / 4 : ℝ)).sub
      ((continuumKink_tendsto_atBot.pow 6).const_mul (2 / 3 : ℝ))).add
      ((continuumKink_tendsto_atBot.pow 8).const_mul (3 / 8 : ℝ))
  have htop : Filter.Tendsto F Filter.atTop (nhds (-(1 / 24))) := by
    convert (((continuumKink_tendsto_atTop.pow 4).const_mul (1 / 4 : ℝ)).sub
      ((continuumKink_tendsto_atTop.pow 6).const_mul (2 / 3 : ℝ))).add
      ((continuumKink_tendsto_atTop.pow 8).const_mul (3 / 8 : ℝ)) using 2
    norm_num
  rw [MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv integrable_kink_sq_d2_d1 hbot htop]
  norm_num

/-- Total Fredholm projection $\int_{-\infty}^{\infty} \left(\frac{1}{12}\Phi_K^{(4)} +
6\Phi_K^2 \Phi_K''\right)\Phi_K' \, dx = -\frac{1}{4}$. -/
theorem integral_fredholmRHS_mul_deriv :
    ∫ x : ℝ, fredholmRHS x * deriv continuumKink x = -(1 / 4) := by
  have heq : (fun x : ℝ ↦ fredholmRHS x * deriv continuumKink x) = fun x : ℝ ↦
      (1 / 12 : ℝ) * (iteratedDeriv 4 continuumKink x * deriv continuumKink x) +
      6 * (continuumKink x ^ 2 * iteratedDeriv 2 continuumKink x * deriv continuumKink x) :=
    funext fun x ↦ by rw [fredholmRHS_apply]; ring
  rw [heq, MeasureTheory.integral_add (integrable_kink_d4_d1.const_mul _)
      (integrable_kink_sq_d2_d1.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_continuumKink_deriv_fourth_mul_deriv,
    integral_continuumKink_sq_second_deriv_mul_deriv]
  norm_num

/-- Nonexistence of a bounded $C^2$ solution $u$ to Eq. `\eqref{corr}`:
$-\mathcal{L} u = \frac{1}{12}\partial_x^4\Phi_K + 6\Phi_K^2 \partial_x^2\Phi_K$. -/
theorem no_bounded_correction_solution {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hbu : ∃ C : ℝ, ∀ x : ℝ, |u x| ≤ C ∧ |deriv u x| ≤ C ∧ |iteratedDeriv 2 u x| ≤ C) :
    ¬ ∀ x : ℝ, -linearizedKinkOperator u x = fredholmRHS x := by
  intro hcorr
  have h0 := linearizedKinkOperator_orthogonal_goldstone hu hbu
  have heq : (fun x : ℝ ↦ linearizedKinkOperator u x * deriv continuumKink x) =
      fun x : ℝ ↦ -(fredholmRHS x * deriv continuumKink x) :=
    funext fun x ↦ by rw [← hcorr x]; ring
  rw [heq, MeasureTheory.integral_neg, integral_fredholmRHS_mul_deriv] at h0
  norm_num at h0

private lemma phi6PotentialDeriv_taylor_two (a δ : ℝ) :
    phi6PotentialDeriv (a + δ) - phi6PotentialDeriv a - phi6PotentialSecondDeriv a * δ =
      δ ^ 2 * (-12 * a + 30 * a ^ 3 + (-4 + 30 * a ^ 2) * δ + 15 * a * δ ^ 2 + 3 * δ ^ 3) := by
  rw [phi6PotentialDeriv_def, phi6PotentialDeriv_def, phi6PotentialSecondDeriv_def]; ring

/-- Nonexistence of a regular $O(h^2)$-perturbation static kink family for Eq. `\eqref{cont1}`:
no family $\phi_h(x) = \Phi_K(x) + h^2 u(x) + h^4 r_h(x)$ with $u \in C^4$ having bounded
value, first, and second derivatives and $r_h \in C^4$ having pointwise bounded derivatives
up to order $4$ as $h \to 0$ can solve the static Eq. `\eqref{cont1}` for all sufficiently
small nonzero $h$. -/
theorem no_regular_perturbation_static_kink {h₀ : ℝ} (hh₀ : 0 < h₀)
    {φ rem : ℝ → ℝ → ℝ} {u : ℝ → ℝ} (hu : ContDiff ℝ 4 u)
    (hbu : ∃ C : ℝ, ∀ x : ℝ, |u x| ≤ C ∧ |deriv u x| ≤ C ∧ |iteratedDeriv 2 u x| ≤ C)
    (hrem : ∀ h : ℝ, |h| < h₀ → ContDiff ℝ 4 (rem h))
    (hbrem : ∀ x : ℝ, ∃ M : ℝ, ∀ h : ℝ, |h| < h₀ →
      |rem h x| ≤ M ∧ |iteratedDeriv 2 (rem h) x| ≤ M ∧ |iteratedDeriv 4 (rem h) x| ≤ M)
    (hexp : ∀ h : ℝ, |h| < h₀ → ∀ x : ℝ,
      φ h x = continuumKink x + h ^ 2 * u x + h ^ 4 * rem h x) :
    ¬ ∀ h : ℝ, 0 < |h| → |h| < h₀ → IsStaticHigherOrderContinuumPhi6Solution h (φ h) := by
  intro hsol
  apply no_bounded_correction_solution (hu.of_le (by exact_mod_cast (by decide : 2 ≤ 4))) hbu
  intro x
  obtain ⟨M, hM⟩ := hbrem x
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 (by simpa)).1
  have hderiv_exp : ∀ n : ℕ, n ≤ 4 → ∀ h : ℝ, |h| < h₀ →
      iteratedDeriv n (φ h) x =
        iteratedDeriv n continuumKink x + h ^ 2 * iteratedDeriv n u x +
          h ^ 4 * iteratedDeriv n (rem h) x := fun n hn h hh ↦ by
    have hfun : φ h = (continuumKink + fun y ↦ h ^ 2 * u y) + fun y ↦ h ^ 4 * rem h y := by
      ext y; exact hexp h hh y
    have hn' : (n : ℕ∞ω) ≤ 4 := by exact_mod_cast hn
    have hk_ca : ContDiffAt ℝ n continuumKink x := (contDiff_continuumKink.of_le le_top).contDiffAt
    have hu_ca : ContDiffAt ℝ n (fun y ↦ h ^ 2 * u y) x :=
      (contDiff_const.mul (hu.of_le hn')).contDiffAt
    have hr_ca : ContDiffAt ℝ n (fun y ↦ h ^ 4 * rem h y) x :=
      (contDiff_const.mul ((hrem h hh).of_le hn')).contDiffAt
    rw [hfun, iteratedDeriv_add (f := continuumKink + fun y ↦ h ^ 2 * u y)
        (g := fun y ↦ h ^ 4 * rem h y) (hk_ca.add hu_ca) hr_ca,
      iteratedDeriv_add (f := continuumKink) (g := fun y ↦ h ^ 2 * u y) hk_ca hu_ca,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
  set k₀ := continuumKink x; set k₂ := iteratedDeriv 2 continuumKink x
  set u₀ := u x; set u₂ := iteratedDeriv 2 u x; set u₄ := iteratedDeriv 4 u x
  let errFn : ℝ → ℝ := fun h ↦
    let r₀ := rem h x; let r₂ := iteratedDeriv 2 (rem h) x; let r₄ := iteratedDeriv 4 (rem h) x
    let δ := u₀ + h ^ 2 * r₀; let t := h ^ 2 * δ
    r₂ - phi6PotentialSecondDeriv k₀ * r₀ -
      δ ^ 2 * (-12 * k₀ + 30 * k₀ ^ 3 + (-4 + 30 * k₀ ^ 2) * t + 15 * k₀ * t ^ 2 + 3 * t ^ 3) +
      (1 / 12) * (u₄ + h ^ 2 * r₄) +
      6 * ((2 * k₀ * δ + h ^ 2 * δ ^ 2) * (k₂ + h ^ 2 * (u₂ + h ^ 2 * r₂)) +
        k₀ ^ 2 * (u₂ + h ^ 2 * r₂))
  have hrel : ∀ h : ℝ, 0 < |h| → |h| < h₀ →
      linearizedKinkOperator u x + fredholmRHS x + h ^ 2 * errFn h = 0 := fun h hh_pos hh_lt ↦ by
    have hpot := phi6PotentialDeriv_taylor_two k₀ (h ^ 2 * (u₀ + h ^ 2 * rem h x))
    have harg : continuumKink x + h ^ 2 * u x + h ^ 4 * rem h x =
        k₀ + h ^ 2 * (u₀ + h ^ 2 * rem h x) := by dsimp only [k₀, u₀]; ring
    have hcomb : iteratedDeriv 2 (φ h) x - phi6PotentialDeriv (φ h x) +
        (h ^ 2 / 12) * (iteratedDeriv 4 (φ h) x + 72 * φ h x ^ 2 * iteratedDeriv 2 (φ h) x) =
        (k₂ - phi6PotentialDeriv k₀) +
          h ^ 2 * (linearizedKinkOperator u x + fredholmRHS x + h ^ 2 * errFn h) := by
      rw [hderiv_exp 2 (by norm_num) h hh_lt, hderiv_exp 4 (by norm_num) h hh_lt,
        hexp h hh_lt x, harg, linearizedKinkOperator_apply, fredholmRHS_apply]
      dsimp only [errFn, k₀, k₂, u₀, u₂, u₄]; linear_combination -hpot
    rw [hsol h hh_pos hh_lt x, continuumKink_solves_static_ode x, zero_add] at hcomb
    exact mul_left_cancel₀ (pow_ne_zero 2 (abs_pos.mp hh_pos)) (by linarith)
  set D := |u₀| + M
  set P := |-12 * k₀ + 30 * k₀ ^ 3| + |-4 + 30 * k₀ ^ 2| * D + |15 * k₀| * D ^ 2 + 3 * D ^ 3
  set U₂ := |u₂| + M
  set B := M + |phi6PotentialSecondDeriv k₀| * M + D ^ 2 * P + (|u₄| + M) / 12 +
    6 * ((2 * |k₀| * D + D ^ 2) * (|k₂| + U₂) + k₀ ^ 2 * U₂)
  have hB_nn : 0 ≤ B := by positivity
  have herr_bd : ∀ h : ℝ, |h| < h₀ → |h| ≤ 1 → |errFn h| ≤ B := fun h hh_lt hh1 ↦ by
    have hh2_le1 : h ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg h) hh1 2
    have hh2_abs : |h ^ 2| ≤ 1 := by rwa [abs_of_nonneg (sq_nonneg h)]
    have hr := hM h hh_lt
    have hδ : |u₀ + h ^ 2 * rem h x| ≤ D :=
      abs_add_le_add le_rfl ((abs_mul_le_mul hh2_abs hr.1).trans (by nlinarith))
    have ht : |h ^ 2 * (u₀ + h ^ 2 * rem h x)| ≤ D :=
      (abs_mul_le_mul hh2_abs hδ).trans (by nlinarith [abs_nonneg (u₀ + h ^ 2 * rem h x)])
    have hp : |-12 * k₀ + 30 * k₀ ^ 3 + (-4 + 30 * k₀ ^ 2) * (h ^ 2 * (u₀ + h ^ 2 * rem h x)) +
        15 * k₀ * (h ^ 2 * (u₀ + h ^ 2 * rem h x)) ^ 2 +
        3 * (h ^ 2 * (u₀ + h ^ 2 * rem h x)) ^ 3| ≤ P :=
      abs_add_le_add (abs_add_le_add (abs_add_le_add le_rfl (abs_mul_le_mul le_rfl ht))
        (abs_mul_le_mul le_rfl (abs_pow_le_pow ht 2)))
        (abs_const_mul_le (by norm_num : (0 : ℝ) ≤ 3) (abs_pow_le_pow ht 3))
    have hu2r2 : |u₂ + h ^ 2 * iteratedDeriv 2 (rem h) x| ≤ U₂ :=
      abs_add_le_add le_rfl ((abs_mul_le_mul hh2_abs hr.2.1).trans (by nlinarith))
    have hu4r4 : |u₄ + h ^ 2 * iteratedDeriv 4 (rem h) x| ≤ |u₄| + M :=
      abs_add_le_add le_rfl ((abs_mul_le_mul hh2_abs hr.2.2).trans (by nlinarith))
    have hk2u : |k₂ + h ^ 2 * (u₂ + h ^ 2 * iteratedDeriv 2 (rem h) x)| ≤ |k₂| + U₂ :=
      abs_add_le_add le_rfl ((abs_mul_le_mul hh2_abs hu2r2).trans (by nlinarith [abs_nonneg u₂]))
    have hq : |2 * k₀ * (u₀ + h ^ 2 * rem h x) + h ^ 2 * (u₀ + h ^ 2 * rem h x) ^ 2| ≤
        2 * |k₀| * D + D ^ 2 :=
      abs_add_le_add ((abs_mul_le_mul
        (abs_const_mul_le (by norm_num : (0 : ℝ) ≤ 2) le_rfl) hδ).trans_eq (by ring))
        ((abs_mul_le_mul hh2_abs (abs_pow_le_pow hδ 2)).trans (by nlinarith))
    have h1 := (abs_sub (iteratedDeriv 2 (rem h) x) (phi6PotentialSecondDeriv k₀ * rem h x)).trans
      (add_le_add hr.2.1 (abs_mul_le_mul le_rfl hr.1))
    have h2 := (abs_sub _ _).trans (add_le_add h1 (abs_mul_le_mul (abs_pow_le_pow hδ 2) hp))
    have h3t : |(1 / 12 : ℝ) * (u₄ + h ^ 2 * iteratedDeriv 4 (rem h) x)| ≤ (|u₄| + M) / 12 := by
      calc |(1 / 12 : ℝ) * (u₄ + h ^ 2 * iteratedDeriv 4 (rem h) x)|
          ≤ (1 / 12 : ℝ) * (|u₄| + M) := abs_const_mul_le (by norm_num) hu4r4
        _ = (|u₄| + M) / 12 := by ring
    have h3 := abs_add_le_add h2 h3t
    have h4 := abs_const_mul_le (by norm_num : (0 : ℝ) ≤ 6) (abs_add_le_add
      (abs_mul_le_mul hq hk2u) (abs_const_mul_le (sq_nonneg k₀) hu2r2))
    exact (abs_add_le_add h3 h4).trans_eq (by dsimp only [B])
  by_contra hnz
  have hval_pos : 0 < |linearizedKinkOperator u x + fredholmRHS x| :=
    abs_pos.mpr fun h0 ↦ hnz (by linarith)
  set ε := |linearizedKinkOperator u x + fredholmRHS x| / 2
  have hε : 0 < ε := by positivity
  set m := min (h₀ / 2) (min 1 (ε / (B + 1)))
  have hm_pos : 0 < m := lt_min (by positivity) (lt_min one_pos (by positivity))
  have hm_lt : |m| < h₀ := by
    rw [abs_of_pos hm_pos]; linarith [min_le_left (h₀ / 2) (min 1 (ε / (B + 1)))]
  have hm1 : |m| ≤ 1 := by
    rw [abs_of_pos hm_pos]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have heq_m : linearizedKinkOperator u x + fredholmRHS x = -(m ^ 2 * errFn m) := by
    linarith [hrel m (abs_pos.mpr hm_pos.ne') hm_lt]
  have hm2_le : m ^ 2 ≤ m := by nlinarith [hm_pos.le, abs_of_pos hm_pos ▸ hm1]
  have hbound : |linearizedKinkOperator u x + fredholmRHS x| ≤ ε := by
    rw [heq_m, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg m)]
    calc m ^ 2 * |errFn m| ≤ m * B := mul_le_mul hm2_le (herr_bd m hm_lt hm1)
          (abs_nonneg _) hm_pos.le
      _ ≤ (ε / (B + 1)) * B :=
        mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (min_le_right _ _)) hB_nn
      _ ≤ (ε / (B + 1)) * (B + 1) := by gcongr; linarith
      _ = ε := by field_simp
  dsimp only [ε] at hbound; linarith

/-! ### Collective-Coordinate Acceleration (`\eqref{post}`) -/

/-- Goldstone-mode squared $L^2$ norm $\int_{-\infty}^{\infty} (\Phi_K'(x))^2 \, dx = \frac{1}{4}$
for the continuum $\phi^6$ kink. -/
theorem continuumKink_goldstoneNormSq :
    ∫ x : ℝ, (deriv continuumKink x) ^ 2 = 1 / 4 := by
  let H : ℝ → ℝ := fun x ↦ (1 / 2) * continuumKink x ^ 2 - (1 / 4) * continuumKink x ^ 4
  have hderiv : ∀ x : ℝ, HasDerivAt H ((deriv continuumKink x) ^ 2) x := fun x ↦ by
    have hk : HasDerivAt continuumKink (deriv continuumKink x) x :=
      (hasDerivAt_continuumKink x).congr_deriv (deriv_continuumKink x).symm
    refine (((hk.pow 2).const_mul (1 / 2 : ℝ)).sub
      ((hk.pow 4).const_mul (1 / 4 : ℝ))).congr_deriv ?_
    rw [deriv_continuumKink]; ring
  have hbot : Filter.Tendsto H Filter.atBot (nhds 0) := by
    simpa [H] using ((continuumKink_tendsto_atBot.pow 2).const_mul (1 / 2 : ℝ)).sub
      ((continuumKink_tendsto_atBot.pow 4).const_mul (1 / 4 : ℝ))
  have htop : Filter.Tendsto H Filter.atTop (nhds (1 / 4)) := by
    convert ((continuumKink_tendsto_atTop.pow 2).const_mul (1 / 2 : ℝ)).sub
      ((continuumKink_tendsto_atTop.pow 4).const_mul (1 / 4 : ℝ)) using 2
    norm_num
  rw [MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv integrable_deriv_continuumKink_sq
    hbot htop]
  norm_num

/-- Orthogonality $\int_{-\infty}^{\infty} \Phi_K''(x) \Phi_K'(x) \, dx = 0$, ensuring the
$(\dot{x}_0)^2$ inertial term vanishes in the collective-coordinate projection. -/
theorem integral_continuumKink_second_deriv_mul_deriv :
    ∫ x : ℝ, iteratedDeriv 2 continuumKink x * deriv continuumKink x = 0 := by
  let G : ℝ → ℝ := fun x ↦ (1 / 2) * (deriv continuumKink x) ^ 2
  have hderiv : ∀ x : ℝ,
      HasDerivAt G (iteratedDeriv 2 continuumKink x * deriv continuumKink x) x := fun x ↦ by
    have hd1 : HasDerivAt (deriv continuumKink) (iteratedDeriv 2 continuumKink x) x :=
      iteratedDeriv_one (f := continuumKink) ▸ hasDerivAt_iteratedDeriv_continuumKink 1 x
    exact ((hd1.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  obtain ⟨hbot_d, htop_d⟩ := tendsto_zero_of_exp_bound (C := 1) fun x ↦
    (one_mul (Real.exp (-|x|))).symm ▸ abs_deriv_continuumKink_le x
  have hbot : Filter.Tendsto G Filter.atBot (nhds 0) := by
    simpa [G] using (hbot_d.pow 2).const_mul (1 / 2 : ℝ)
  have htop : Filter.Tendsto G Filter.atTop (nhds 0) := by
    simpa [G] using (htop_d.pow 2).const_mul (1 / 2 : ℝ)
  rw [MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv integrable_kink_d2_d1 hbot htop,
    sub_self]

/-- Pointwise and integral projection of $\partial_t^2 \Phi_K(x - x_0(t))$ onto the
Goldstone mode $\Phi_K'(x - x_0(t))$ for any $x_0 \in C^2(\mathbb{R})$. -/
theorem collective_coordinate_ansatz_lhs_integral {x₀ : ℝ → ℝ} (hx0 : ContDiff ℝ 2 x₀)
    (t : ℝ) :
    ∫ x : ℝ, iteratedDeriv 2 (fun τ ↦ continuumKink (x - x₀ τ)) t *
        deriv continuumKink (x - x₀ t) =
      -(∫ x : ℝ, (deriv continuumKink x) ^ 2) * iteratedDeriv 2 x₀ t := by
  have hx0_diff : Differentiable ℝ x₀ := hx0.differentiable (by norm_num)
  have hdx0_diff : Differentiable ℝ (deriv x₀) := hx0.differentiable_deriv_two
  have hd1_fun : ∀ x : ℝ, deriv (fun τ ↦ continuumKink (x - x₀ τ)) =
      fun τ ↦ -(deriv x₀ τ) * deriv continuumKink (x - x₀ τ) := fun x ↦ by
    ext τ
    have hd_sub : HasDerivAt (fun s ↦ x - x₀ s) (-(deriv x₀ τ)) τ :=
      ((hasDerivAt_const τ x).sub (hx0_diff τ).hasDerivAt).congr_deriv (by ring)
    have hd_comp := ((hasDerivAt_continuumKink (x - x₀ τ)).congr_deriv
      (deriv_continuumKink (x - x₀ τ)).symm).comp τ hd_sub
    exact hd_comp.deriv.trans (by ring)
  have hd2_pt : ∀ x : ℝ, iteratedDeriv 2 (fun τ ↦ continuumKink (x - x₀ τ)) t =
      -(iteratedDeriv 2 x₀ t) * deriv continuumKink (x - x₀ t) +
        (deriv x₀ t) ^ 2 * iteratedDeriv 2 continuumKink (x - x₀ t) := fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_fun x]
    have hd_dx0 : HasDerivAt (fun s ↦ -(deriv x₀ s)) (-(iteratedDeriv 2 x₀ t)) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hdx0_diff t).hasDerivAt.neg
    have hd_sub : HasDerivAt (fun s ↦ x - x₀ s) (-(deriv x₀ t)) t :=
      ((hasDerivAt_const t x).sub (hx0_diff t).hasDerivAt).congr_deriv (by ring)
    have hd_dk : HasDerivAt (deriv continuumKink) (iteratedDeriv 2 continuumKink (x - x₀ t))
        (x - x₀ t) :=
      iteratedDeriv_one (f := continuumKink) ▸
        hasDerivAt_iteratedDeriv_continuumKink 1 (x - x₀ t)
    have hd_comp2 : HasDerivAt (fun s ↦ deriv continuumKink (x - x₀ s))
        (iteratedDeriv 2 continuumKink (x - x₀ t) * -(deriv x₀ t)) t := by
      simpa [Function.comp_def] using hd_dk.comp t hd_sub
    exact ((hd_dx0.fun_mul hd_comp2).congr_deriv (by ring)).deriv
  have heq : (fun x : ℝ ↦
      iteratedDeriv 2 (fun τ ↦ continuumKink (x - x₀ τ)) t * deriv continuumKink (x - x₀ t)) =
      fun x : ℝ ↦
        (-(iteratedDeriv 2 x₀ t) * (deriv continuumKink (x - x₀ t)) ^ 2) +
          ((deriv x₀ t) ^ 2 * (iteratedDeriv 2 continuumKink (x - x₀ t) *
            deriv continuumKink (x - x₀ t))) := funext fun x ↦ by rw [hd2_pt x]; ring
  rw [heq, MeasureTheory.integral_add ((integrable_deriv_continuumKink_sq.comp_sub_right
        (x₀ t)).const_mul _) ((integrable_kink_d2_d1.comp_sub_right (x₀ t)).const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self (fun y ↦ (deriv continuumKink y) ^ 2) (x₀ t),
    MeasureTheory.integral_sub_right_eq_self
      (fun y ↦ iteratedDeriv 2 continuumKink y * deriv continuumKink y) (x₀ t),
    integral_continuumKink_second_deriv_mul_deriv, mul_zero, add_zero]
  ring

/-- Spatial projection of the right-hand side of Eq. `\eqref{cont1}` evaluated on the traveling
kink ansatz $\phi(x, t) = \Phi_K(x - x_0(t))$ onto $\Phi_K'(x - x_0(t))$. -/
theorem collective_coordinate_ansatz_rhs_integral (h : ℝ) (x₀ : ℝ → ℝ) (t : ℝ) :
    ∫ x : ℝ, (iteratedDeriv 2 (fun ξ ↦ continuumKink (ξ - x₀ t)) x -
        phi6PotentialDeriv (continuumKink (x - x₀ t)) +
        (h ^ 2 / 12) * (iteratedDeriv 4 (fun ξ ↦ continuumKink (ξ - x₀ t)) x +
          72 * continuumKink (x - x₀ t) ^ 2 *
            iteratedDeriv 2 (fun ξ ↦ continuumKink (ξ - x₀ t)) x)) *
        deriv continuumKink (x - x₀ t) =
      h ^ 2 * ∫ x : ℝ, fredholmRHS x * deriv continuumKink x := by
  have heq : (fun x : ℝ ↦
      (iteratedDeriv 2 (fun ξ ↦ continuumKink (ξ - x₀ t)) x -
        phi6PotentialDeriv (continuumKink (x - x₀ t)) +
        (h ^ 2 / 12) * (iteratedDeriv 4 (fun ξ ↦ continuumKink (ξ - x₀ t)) x +
          72 * continuumKink (x - x₀ t) ^ 2 *
            iteratedDeriv 2 (fun ξ ↦ continuumKink (ξ - x₀ t)) x)) *
        deriv continuumKink (x - x₀ t)) =
      fun x : ℝ ↦ h ^ 2 * (fredholmRHS (x - x₀ t) * deriv continuumKink (x - x₀ t)) := by
    ext x
    rw [iteratedDeriv_comp_sub_const 2 continuumKink (x₀ t),
      iteratedDeriv_comp_sub_const 4 continuumKink (x₀ t), fredholmRHS_apply]
    linear_combination deriv continuumKink (x - x₀ t) * continuumKink_solves_static_ode (x - x₀ t)
  rw [heq, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self (fun y ↦ fredholmRHS y * deriv continuumKink y)
      (x₀ t)]

/-- Collective-coordinate kink acceleration trajectory $x_0(t) = \frac{h^2}{2} t^2$
(Eq. `\eqref{post}`) for a kink initially at rest ($x_0(0) = \dot{x}_0(0) = 0$) solving the
Goldstone-mode projection of Eq. `\eqref{cont1}`. -/
theorem collective_coordinate_kink_acceleration {h : ℝ} {x₀ : ℝ → ℝ} (hx0 : ContDiff ℝ 2 x₀)
    (heq : ∀ t : ℝ, -(∫ x : ℝ, (deriv continuumKink x) ^ 2) * iteratedDeriv 2 x₀ t =
      h ^ 2 * ∫ x : ℝ, fredholmRHS x * deriv continuumKink x)
    (h0 : x₀ 0 = 0) (hd0 : deriv x₀ 0 = 0) :
    ∀ t : ℝ, x₀ t = (h ^ 2 / 2) * t ^ 2 := by
  have hd2_eq : ∀ t : ℝ, iteratedDeriv 2 x₀ t = h ^ 2 := fun t ↦ by
    have ht := heq t
    rw [continuumKink_goldstoneNormSq, integral_fredholmRHS_mul_deriv] at ht
    linarith
  have hx0_diff : Differentiable ℝ x₀ := hx0.differentiable (by norm_num)
  have hdx0_diff : Differentiable ℝ (deriv x₀) := hx0.differentiable_deriv_two
  let g : ℝ → ℝ := fun τ ↦ deriv x₀ τ - h ^ 2 * τ
  have hdx0_eq : ∀ t : ℝ, deriv x₀ t = h ^ 2 * t := fun t ↦ by
    have hconst := is_const_of_deriv_eq_zero
      (hdx0_diff.sub ((differentiable_id).const_mul (h ^ 2)))
      (fun τ ↦ by
        have hd1 : HasDerivAt (deriv x₀) (h ^ 2) τ := by
          rw [← hd2_eq τ, iteratedDeriv_succ, iteratedDeriv_one]; exact (hdx0_diff τ).hasDerivAt
        have hd2 : HasDerivAt (fun s ↦ h ^ 2 * s) (h ^ 2) τ :=
          ((hasDerivAt_id τ).const_mul (h ^ 2)).congr_deriv (by ring)
        exact ((hd1.sub hd2).congr_deriv (by ring)).deriv) t 0
    change g t = g 0 at hconst
    dsimp only [g] at hconst; rw [hd0, mul_zero, sub_zero] at hconst; linarith
  let q : ℝ → ℝ := fun τ ↦ x₀ τ - (h ^ 2 / 2) * τ ^ 2
  intro t
  have hconst := is_const_of_deriv_eq_zero
    (hx0_diff.sub (((differentiable_id).pow 2).const_mul (h ^ 2 / 2)))
    (fun τ ↦ by
      have hd1 : HasDerivAt x₀ (h ^ 2 * τ) τ := hdx0_eq τ ▸ (hx0_diff τ).hasDerivAt
      have hd2 : HasDerivAt (fun s ↦ (h ^ 2 / 2) * s ^ 2) ((h ^ 2 / 2) * (2 * τ)) τ :=
        (((hasDerivAt_id' τ).pow 2).const_mul (h ^ 2 / 2)).congr_deriv (by ring)
      exact ((hd1.sub hd2).congr_deriv (by ring)).deriv) t 0
  change q t = q 0 at hconst
  dsimp only [q] at hconst; rw [h0] at hconst; linarith

/-! ### Effective-Potential Heuristic Identity and Homogeneous Equilibria -/

/-- Effective-potential factorization identity from Section `\ref{auto}`:
$(1 + 6h^2 \phi^2)(\phi_{xx} - U'(\phi)) =
\phi_{xx} - U'(\phi) + 6h^2 \phi^2 \phi_{xx} - 6h^2 \phi^2 U'(\phi)$. -/
theorem effective_potential_identity (h : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    (1 + 6 * h ^ 2 * φ x ^ 2) * (iteratedDeriv 2 φ x - phi6PotentialDeriv (φ x)) =
      iteratedDeriv 2 φ x - phi6PotentialDeriv (φ x) +
        6 * h ^ 2 * φ x ^ 2 * iteratedDeriv 2 φ x -
        6 * h ^ 2 * φ x ^ 2 * phi6PotentialDeriv (φ x) := by
  ring

/-- Difference between the right-hand side of Eq. `\eqref{cont1}` and the effective-potential
factor $(1 + 6h^2\phi^2)(\phi_{xx} - U'(\phi))$. -/
theorem higherOrderContinuum_effective_potential_residual (h : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 2 φ x - phi6PotentialDeriv (φ x) +
        (h ^ 2 / 12) * (iteratedDeriv 4 φ x + 72 * φ x ^ 2 * iteratedDeriv 2 φ x) -
        (1 + 6 * h ^ 2 * φ x ^ 2) * (iteratedDeriv 2 φ x - phi6PotentialDeriv (φ x)) =
      (h ^ 2 / 12) * iteratedDeriv 4 φ x + 6 * h ^ 2 * φ x ^ 2 * phi6PotentialDeriv (φ x) := by
  ring

/-- Homogeneous states $\phi \in \{-1, 0, 1\}$ remain exact static equilibria of Eq.
`\eqref{cont1}` for every $h \in \mathbb{R}$. -/
theorem higherOrderContinuum_vacuum_equilibria (h : ℝ) {φ₀ : ℝ}
    (hvac : φ₀ = 0 ∨ φ₀ = 1 ∨ φ₀ = -1) :
    IsStaticHigherOrderContinuumPhi6Solution h (fun _ ↦ φ₀) := by
  intro x
  have hd2 : iteratedDeriv 2 (fun _ : ℝ ↦ φ₀) x = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; simp
  have hd4 : iteratedDeriv 4 (fun _ : ℝ ↦ φ₀) x = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]; simp
  rw [hd2, hd4, phi6PotentialDeriv_def]
  rcases hvac with rfl | rfl | rfl <;> ring

end Papers.arxiv_2512_22276
