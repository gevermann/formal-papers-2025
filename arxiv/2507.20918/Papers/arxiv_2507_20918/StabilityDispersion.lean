module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sultan Aitzhan, Benjamin F. Akers, David M.
   Ambrose, "Coherent Structures in Flame Fronts", arXiv:2507.20918,
   https://arxiv.org/abs/2507.20918. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2507_20918.DispersionPolynomial

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Flat-State Linear Stability, Plane-Wave Dispersion, and Nonlinear Leading-Order Frequency

Formalizes the analytical plane-wave dispersion, unstable wavenumber band, superharmonic and
subharmonic flat-state stability classifications, and nonlinear leading-order periodic mode
analysis in Section 4 (`\label{computationSection}`) of Sultan Aitzhan, Benjamin F. Akers, and
David M. Ambrose, *Coherent Structures in Flame Fronts*
(`Traveling_Flames-arxiv.tex`, `arXiv:2507.20918v1`).

All declarations reside in `namespace Papers.arxiv_2507_20918` and rely only on standard Lean
axioms.

## Main declarations

- **Flat-state linear dispersion and plane-wave PDE equivalence**: `flatLinearGrowthRate`,
  `flatExpMode`, `deriv_time_flatExpMode`, `iteratedDeriv_space_flatExpMode`,
  `iteratedDeriv_two_space_flatExpMode`, `iteratedDeriv_four_space_flatExpMode`,
  `flatExpMode_solves_linearizedEvolution_iff`.
- **Unstable wavenumber band and bifurcation-point stability**:
  `flatLinearGrowthRate_nonpos_of_le_one`, `flatLinearGrowthRate_pos_iff`,
  `unstablePosNatModes_bifurcationThreshold`, `flatLinearGrowthRate_five_int_nonpos`,
  `unstableIntModes_five`, `flatLinearGrowthRate_five_half`, `flatLinearGrowthRate_five_half_pos`,
  `unstablePosNatModes_seventeen`, `unstableIntModes_seventeen`,
  `unstablePosNatModes_thirtySeven`, `unstableIntModes_thirtySeven`,
  `unstablePosNatModes_thirtyFive`, `unstableIntModes_thirtyFive`.
- **Nonlinear leading-order frequency, third-order ODE, and radicand signs**: `nonlinLeadingFreq`,
  `nonlinLeadingFreq_pos`, `sq_nonlinLeadingFreq`, `nonlinLeadingMode_solves_ode`,
  `nonlinLeadingFreq_flameAlpha0`, `nonlinLeadingMode_periodic_flameAlpha0`,
  `flameAlpha0_radicand_signs`.

## Source correspondence

- `Traveling_Flames-arxiv.tex` (`arXiv:2507.20918v1`):
  - Section 4, Linear Velocity Model (lines 499, 521, 563–570): `flatLinearGrowthRate`,
    `flatExpMode`, `flatExpMode_solves_linearizedEvolution_iff`, `flatLinearGrowthRate_pos_iff`,
    `unstablePosNatModes_bifurcationThreshold`, `flatLinearGrowthRate_five_int_nonpos`,
    `unstableIntModes_five`, `flatLinearGrowthRate_five_half`, `unstablePosNatModes_seventeen`,
    `unstablePosNatModes_thirtySeven`, `unstablePosNatModes_thirtyFive`.
  - Section 4, Nonlinear Velocity Model (lines 603–609): `nonlinLeadingFreq`,
    `sq_nonlinLeadingFreq`, `nonlinLeadingMode_solves_ode`, `nonlinLeadingFreq_flameAlpha0`,
    `nonlinLeadingMode_periodic_flameAlpha0`, `flameAlpha0_radicand_signs`.
-/

public section

namespace Papers.arxiv_2507_20918

/-! ### 1. Linear velocity flat-state dispersion and plane-wave PDE equivalence -/

/-- Temporal growth rate $\lambda(k) = -4 k^4 + (\alpha - 1) k^2$ of a Fourier mode of wavenumber
$k \in \mathbb{R}$ linearized about the flat state in the linear velocity model. -/
@[expose]
def flatLinearGrowthRate (α k : ℝ) : ℝ :=
  -4 * k ^ 4 + (α - 1) * k ^ 2

/-- Defining formula for `flatLinearGrowthRate`. -/
theorem flatLinearGrowthRate_def (α k : ℝ) :
    flatLinearGrowthRate α k = -4 * k ^ 4 + (α - 1) * k ^ 2 :=
  rfl

/-- At zero wavenumber $k = 0$, the flat-state linear growth rate vanishes. -/
@[simp, grind =]
theorem flatLinearGrowthRate_zero (α : ℝ) : flatLinearGrowthRate α 0 = 0 := by
  simp [flatLinearGrowthRate_def]

/-- Evenness of the flat-state linear growth rate in the wavenumber $k$. -/
@[simp, grind =]
theorem flatLinearGrowthRate_neg (α k : ℝ) :
    flatLinearGrowthRate α (-k) = flatLinearGrowthRate α k := by
  rw [flatLinearGrowthRate_def, flatLinearGrowthRate_def]
  ring

/-- Factored form $k^2 ((\alpha - 1) - 4 k^2)$ of `flatLinearGrowthRate`. -/
theorem flatLinearGrowthRate_eq_factored (α k : ℝ) :
    flatLinearGrowthRate α k = k ^ 2 * ((α - 1) - 4 * k ^ 2) := by
  rw [flatLinearGrowthRate_def]
  ring

/-- Complex plane-wave mode $\theta(\sigma, t) = \exp(i k \sigma + \lambda t)$ with spatial
wavenumber $k \in \mathbb{R}$ and temporal exponent $\lambda \in \mathbb{R}$. -/
@[expose]
noncomputable def flatExpMode (k lam σ t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (σ : ℂ) + (lam : ℂ) * (t : ℂ))

/-- Defining formula for `flatExpMode`. -/
theorem flatExpMode_def (k lam σ t : ℝ) :
    flatExpMode k lam σ t =
      Complex.exp (Complex.I * (k : ℂ) * (σ : ℂ) + (lam : ℂ) * (t : ℂ)) :=
  rfl

/-- Every complex exponential plane-wave mode `flatExpMode` is nowhere vanishing. -/
theorem flatExpMode_ne_zero (k lam σ t : ℝ) : flatExpMode k lam σ t ≠ 0 :=
  Complex.exp_ne_zero _

/-- At $(\sigma, t) = (0, 0)$, `flatExpMode k lam 0 0 = 1`. -/
@[simp]
theorem flatExpMode_zero_zero (k lam : ℝ) : flatExpMode k lam 0 0 = 1 := by
  simp [flatExpMode_def]

private lemma hasDerivAt_cexp_affine (a b : ℝ → ℂ) {c d : ℂ} {u : ℝ}
    (hlin : ∀ s : ℝ, a s + b s = s • c + d) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (a s + b s)) (c * Complex.exp (a u + b u)) u := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s • c + d) c u := by
    simpa using ((hasDerivAt_id u).smul_const c).add_const d
  have h2 : (fun s : ℝ ↦ Complex.exp (a s + b s)) = fun s : ℝ ↦ Complex.exp (s • c + d) :=
    funext fun s ↦ by rw [hlin s]
  rw [h2, hlin u, mul_comm]
  exact h1.cexp

/-- Time derivative of the plane-wave mode:
$\partial_t \theta(\sigma, t) = \lambda \theta(\sigma, t)$. -/
theorem hasDerivAt_time_flatExpMode (k lam σ t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ flatExpMode k lam σ τ)
      ((lam : ℂ) * flatExpMode k lam σ t) t := by
  simpa [flatExpMode_def] using
    hasDerivAt_cexp_affine (fun _ ↦ Complex.I * (k : ℂ) * (σ : ℂ)) (fun τ ↦ (lam : ℂ) * (τ : ℂ))
      (c := (lam : ℂ)) (d := Complex.I * (k : ℂ) * (σ : ℂ)) (u := t)
      (fun s ↦ by rw [Complex.real_smul]; ring)

/-- Pointwise time derivative formula for `flatExpMode`. -/
@[simp]
theorem deriv_time_flatExpMode (k lam σ t : ℝ) :
    _root_.deriv (fun τ : ℝ ↦ flatExpMode k lam σ τ) t =
      (lam : ℂ) * flatExpMode k lam σ t :=
  (hasDerivAt_time_flatExpMode k lam σ t).deriv

/-- First spatial derivative of `flatExpMode`:
$\partial_\sigma \theta(\sigma, t) = i k \theta(\sigma, t)$. -/
theorem hasDerivAt_space_flatExpMode (k lam σ t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ flatExpMode k lam u t)
      ((Complex.I * (k : ℂ)) * flatExpMode k lam σ t) σ := by
  simpa [flatExpMode_def] using
    hasDerivAt_cexp_affine (fun u ↦ Complex.I * (k : ℂ) * (u : ℂ)) (fun _ ↦ (lam : ℂ) * (t : ℂ))
      (c := Complex.I * (k : ℂ)) (d := (lam : ℂ) * (t : ℂ)) (u := σ)
      (fun s ↦ by rw [Complex.real_smul]; ring)

/-- Spatial $n$-th iterated derivative of `flatExpMode`:
$\partial_\sigma^n \theta(\sigma, t) = (i k)^n \theta(\sigma, t)$. -/
theorem iteratedDeriv_space_flatExpMode (n : ℕ) (k lam σ t : ℝ) :
    iteratedDeriv n (fun u : ℝ ↦ flatExpMode k lam u t) σ =
      (Complex.I * (k : ℂ)) ^ n * flatExpMode k lam σ t := by
  induction n generalizing σ with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv n (fun u : ℝ ↦ flatExpMode k lam u t) =
      fun u : ℝ ↦ (Complex.I * (k : ℂ)) ^ n * flatExpMode k lam u t from funext fun u ↦ ih u]
    have hd : HasDerivAt (fun u : ℝ ↦ (Complex.I * (k : ℂ)) ^ n * flatExpMode k lam u t)
        ((Complex.I * (k : ℂ)) ^ n * ((Complex.I * (k : ℂ)) * flatExpMode k lam σ t)) σ :=
      (hasDerivAt_space_flatExpMode k lam σ t).const_mul ((Complex.I * (k : ℂ)) ^ n)
    rw [hd.deriv, pow_succ]
    ring

/-- Second spatial derivative of `flatExpMode`:
$\partial_\sigma^2 \theta(\sigma, t) = -k^2 \theta(\sigma, t)$. -/
theorem iteratedDeriv_two_space_flatExpMode (k lam σ t : ℝ) :
    iteratedDeriv 2 (fun u : ℝ ↦ flatExpMode k lam u t) σ =
      -((k : ℂ) ^ 2) * flatExpMode k lam σ t := by
  rw [iteratedDeriv_space_flatExpMode]
  have hI : (Complex.I * (k : ℂ)) ^ 2 = -((k : ℂ) ^ 2) := by
    rw [mul_pow, Complex.I_sq, neg_one_mul]
  rw [hI]

/-- Fourth spatial derivative of `flatExpMode`:
$\partial_\sigma^4 \theta(\sigma, t) = k^4 \theta(\sigma, t)$. -/
theorem iteratedDeriv_four_space_flatExpMode (k lam σ t : ℝ) :
    iteratedDeriv 4 (fun u : ℝ ↦ flatExpMode k lam u t) σ =
      (k : ℂ) ^ 4 * flatExpMode k lam σ t := by
  rw [iteratedDeriv_space_flatExpMode]
  have hI : (Complex.I * (k : ℂ)) ^ 4 = (k : ℂ) ^ 4 := by
    calc (Complex.I * (k : ℂ)) ^ 4 = (Complex.I ^ 2) ^ 2 * (k : ℂ) ^ 4 := by ring
      _ = (k : ℂ) ^ 4 := by rw [Complex.I_sq]; ring
  rw [hI]

/-- **Plane-wave dispersion relation**: the mode $\theta(\sigma, t) = \exp(i k \sigma + \lambda t)$
satisfies the linearized flame-front evolution equation
$\partial_t \theta = -\bigl((\alpha - 1) \partial_\sigma^2 \theta +
4 \partial_\sigma^4 \theta\bigr)$ for all $(\sigma, t) \in \mathbb{R}^2$ if and only if
$\lambda = -4 k^4 + (\alpha - 1) k^2$. -/
theorem flatExpMode_solves_linearizedEvolution_iff (α k lam : ℝ) :
    (∀ σ t : ℝ,
      _root_.deriv (fun τ : ℝ ↦ flatExpMode k lam σ τ) t =
        -(((α : ℂ) - 1) * iteratedDeriv 2 (fun u : ℝ ↦ flatExpMode k lam u t) σ +
          (4 : ℂ) * iteratedDeriv 4 (fun u : ℝ ↦ flatExpMode k lam u t) σ)) ↔
      lam = flatLinearGrowthRate α k := by
  have hrhs : ∀ σ t : ℝ,
      -(((α : ℂ) - 1) * iteratedDeriv 2 (fun u : ℝ ↦ flatExpMode k lam u t) σ +
          (4 : ℂ) * iteratedDeriv 4 (fun u : ℝ ↦ flatExpMode k lam u t) σ) =
        (flatLinearGrowthRate α k : ℂ) * flatExpMode k lam σ t := fun σ t ↦ by
    rw [iteratedDeriv_two_space_flatExpMode, iteratedDeriv_four_space_flatExpMode,
      flatLinearGrowthRate_def]
    push_cast
    ring
  constructor
  · intro h
    have h00 := h 0 0
    rw [deriv_time_flatExpMode, hrhs, flatExpMode_zero_zero, mul_one, mul_one] at h00
    exact Complex.ofReal_injective h00
  · rintro rfl σ t
    rw [deriv_time_flatExpMode, hrhs]

/-! ### 2. Unstable wavenumber band and superharmonic/subharmonic stability -/

/-- For $\alpha \le 1$, every wavenumber $k \in \mathbb{R}$ has nonpositive linear growth rate
$\lambda(k) \le 0$. -/
theorem flatLinearGrowthRate_nonpos_of_le_one {α : ℝ} (hα : α ≤ 1) (k : ℝ) :
    flatLinearGrowthRate α k ≤ 0 := by
  rw [flatLinearGrowthRate_eq_factored]
  have hk2 : 0 ≤ k ^ 2 := sq_nonneg k
  have hfac : (α - 1) - 4 * k ^ 2 ≤ 0 := by linarith
  exact mul_nonpos_of_nonneg_of_nonpos hk2 hfac

/-- **Unstable wavenumber band**: for $\alpha > 1$ and $k \in \mathbb{R}$, the linear growth rate
`flatLinearGrowthRate α k` is strictly positive if and only if
$0 < |k| < \frac{1}{2} \sqrt{\alpha - 1}$. -/
theorem flatLinearGrowthRate_pos_iff {α : ℝ} (hα : 1 < α) (k : ℝ) :
    0 < flatLinearGrowthRate α k ↔ 0 < |k| ∧ |k| < (1 / 2) * Real.sqrt (α - 1) := by
  rw [flatLinearGrowthRate_eq_factored]
  have hα_sub : 0 < α - 1 := sub_pos.mpr hα
  have hsq_sqrt : Real.sqrt (α - 1) ^ 2 = α - 1 := Real.sq_sqrt hα_sub.le
  constructor
  · intro hpos
    have hk_ne : k ≠ 0 := by
      rintro rfl
      norm_num at hpos
    have hk_abs : 0 < |k| := abs_pos.mpr hk_ne
    have hk2_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk_ne
    have hfac_pos : 0 < (α - 1) - 4 * k ^ 2 :=
      pos_of_mul_pos_right hpos hk2_pos.le
    have hsq_lt : (2 * |k|) ^ 2 < Real.sqrt (α - 1) ^ 2 := by
      rw [hsq_sqrt, mul_pow, sq_abs]
      linarith
    have hlt : 2 * |k| < Real.sqrt (α - 1) := by
      nlinarith [Real.sqrt_nonneg (α - 1), abs_nonneg k]
    exact ⟨hk_abs, by linarith⟩
  · rintro ⟨hk_abs, hlt⟩
    have hk2_pos : 0 < k ^ 2 := by
      rw [← sq_abs]
      exact pow_pos hk_abs 2
    have h2k : 2 * |k| < Real.sqrt (α - 1) := by linarith
    have hsq_lt : 4 * k ^ 2 < α - 1 := by
      calc 4 * k ^ 2 = (2 * |k|) ^ 2 := by rw [mul_pow, sq_abs]; norm_num
        _ < Real.sqrt (α - 1) ^ 2 := by gcongr
        _ = α - 1 := hsq_sqrt
    exact mul_pos hk2_pos (by linarith)

/-- At the bifurcation threshold $\alpha_0 = 4 k_0^2 + 1$ ($k_0 \in \mathbb{N}$), the unstable
positive integer wavenumbers are precisely $\{k \in \mathbb{N} \mid 1 \le k < k_0\}$. -/
theorem unstablePosNatModes_bifurcationThreshold (k₀ : ℕ) :
    {k : ℕ | 1 ≤ k ∧ 0 < flatLinearGrowthRate (4 * (k₀ : ℝ) ^ 2 + 1) (k : ℝ)} =
      {k : ℕ | 1 ≤ k ∧ k < k₀} := by
  ext k
  simp only [Set.mem_ofPred_eq]
  have hid : flatLinearGrowthRate (4 * (k₀ : ℝ) ^ 2 + 1) (k : ℝ) =
      4 * (k : ℝ) ^ 2 * ((k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2) := by
    rw [flatLinearGrowthRate_def]; ring
  rw [hid]
  refine and_congr_right fun hk1 ↦ ?_
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have h4k : 0 < 4 * (k : ℝ) ^ 2 := by positivity
  constructor
  · intro hpos
    have hsub : 0 < (k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2 := pos_of_mul_pos_right hpos h4k.le
    have hltR : (k : ℝ) < (k₀ : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) k₀]
    exact_mod_cast hltR
  · intro hlt
    have hltR : (k : ℝ) < (k₀ : ℝ) := by exact_mod_cast hlt
    exact mul_pos h4k (by nlinarith)

/-- At $\alpha_0 = 5$ ($k_0 = 1$), every integer wavenumber $k \in \mathbb{Z}$ has nonpositive
linear growth rate (`flatLinearGrowthRate 5 (k : ℝ) ≤ 0`), establishing superharmonic linear
stability of the flat state. -/
theorem flatLinearGrowthRate_five_int_nonpos (k : ℤ) :
    flatLinearGrowthRate 5 (k : ℝ) ≤ 0 := by
  have hid : flatLinearGrowthRate 5 (k : ℝ) = 4 * (k : ℝ) ^ 2 * (1 - (k : ℝ) ^ 2) := by
    rw [flatLinearGrowthRate_def]; ring
  rw [hid]
  rcases eq_or_ne k 0 with rfl | hne
  · norm_num
  · have habsR : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have hsq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

/-- At $\alpha_0 = 5$, the set of unstable integer wavenumbers is empty. -/
theorem unstableIntModes_five :
    {k : ℤ | 0 < flatLinearGrowthRate 5 (k : ℝ)} = ∅ := by
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
  exact flatLinearGrowthRate_five_int_nonpos k

/-- Exact growth rate $\lambda(1/2) = 3/4$ of the subharmonic mode $k = 1/2$ at $\alpha_0 = 5$. -/
theorem flatLinearGrowthRate_five_half :
    flatLinearGrowthRate 5 (1 / 2) = 3 / 4 := by
  rw [flatLinearGrowthRate_def]; norm_num

/-- Subharmonic linear instability of the flat state at $\alpha_0 = 5$: the half-integer mode
$k = 1/2$ has strictly positive growth rate. -/
theorem flatLinearGrowthRate_five_half_pos :
    0 < flatLinearGrowthRate 5 (1 / 2) := by
  rw [flatLinearGrowthRate_five_half]; norm_num

private lemma int_ne_zero_and_four_sq_lt {m : ℤ} {k : ℤ}
    (hpos : 0 < flatLinearGrowthRate (m : ℝ) (k : ℝ)) :
    k ≠ 0 ∧ 4 * k ^ 2 < m - 1 := by
  rw [flatLinearGrowthRate_eq_factored] at hpos
  have hk0 : k ≠ 0 := by rintro rfl; norm_num at hpos
  have hk2 : 0 < (k : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hk0)
  have hfac : 0 < (m : ℝ) - 1 - 4 * (k : ℝ) ^ 2 := pos_of_mul_pos_right hpos hk2.le
  exact ⟨hk0, by exact_mod_cast (by linarith : 4 * (k : ℝ) ^ 2 < (m : ℝ) - 1)⟩

/-- At $\alpha_0 = 17$ ($k_0 = 2$), the unique positive unstable integer wavenumber is $k = 1$. -/
theorem unstablePosNatModes_seventeen :
    {k : ℕ | 1 ≤ k ∧ 0 < flatLinearGrowthRate 17 (k : ℝ)} = {1} := by
  rw [show (17 : ℝ) = 4 * ((2 : ℕ) : ℝ) ^ 2 + 1 by norm_num,
    unstablePosNatModes_bifurcationThreshold]
  ext k; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; omega

/-- At $\alpha_0 = 17$, the unstable integer wavenumbers are $\{-1, 1\}$. -/
theorem unstableIntModes_seventeen :
    {k : ℤ | 0 < flatLinearGrowthRate 17 (k : ℝ)} = {-1, 1} := by
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hpos ↦ ?_, ?_⟩
  · obtain ⟨hk0, hsq⟩ := int_ne_zero_and_four_sq_lt (m := 17) hpos
    have hlt : -2 < k ∧ k < 2 := ⟨by nlinarith, by nlinarith⟩
    omega
  · rintro (rfl | rfl) <;> (rw [flatLinearGrowthRate_def]; norm_num)

/-- At $\alpha_0 = 37$ ($k_0 = 3$), the positive unstable integer wavenumbers are $\{1, 2\}$. -/
theorem unstablePosNatModes_thirtySeven :
    {k : ℕ | 1 ≤ k ∧ 0 < flatLinearGrowthRate 37 (k : ℝ)} = {1, 2} := by
  rw [show (37 : ℝ) = 4 * ((3 : ℕ) : ℝ) ^ 2 + 1 by norm_num,
    unstablePosNatModes_bifurcationThreshold]
  ext k; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; omega

/-- At $\alpha_0 = 37$, the unstable integer wavenumbers are $\{-2, -1, 1, 2\}$. -/
theorem unstableIntModes_thirtySeven :
    {k : ℤ | 0 < flatLinearGrowthRate 37 (k : ℝ)} = {-2, -1, 1, 2} := by
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hpos ↦ ?_, ?_⟩
  · obtain ⟨hk0, hsq⟩ := int_ne_zero_and_four_sq_lt (m := 37) hpos
    have hlt : -3 < k ∧ k < 3 := ⟨by nlinarith, by nlinarith⟩
    omega
  · rintro (rfl | rfl | rfl | rfl) <;> (rw [flatLinearGrowthRate_def]; norm_num)

/-- At $\alpha_0 = 35$, the positive unstable integer wavenumbers are also $\{1, 2\}$. -/
theorem unstablePosNatModes_thirtyFive :
    {k : ℕ | 1 ≤ k ∧ 0 < flatLinearGrowthRate 35 (k : ℝ)} = {1, 2} := by
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hk1, hpos⟩ ↦ ?_, ?_⟩
  · obtain ⟨_, hsq⟩ := int_ne_zero_and_four_sq_lt (m := 35) (k := (k : ℤ)) (by simpa using hpos)
    have hlt : (k : ℤ) < 3 := by nlinarith
    omega
  · rintro (rfl | rfl) <;> (rw [flatLinearGrowthRate_def]; norm_num)

/-- At $\alpha_0 = 35$, the unstable integer wavenumbers are $\{-2, -1, 1, 2\}$. -/
theorem unstableIntModes_thirtyFive :
    {k : ℤ | 0 < flatLinearGrowthRate 35 (k : ℝ)} = {-2, -1, 1, 2} := by
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hpos ↦ ?_, ?_⟩
  · obtain ⟨hk0, hsq⟩ := int_ne_zero_and_four_sq_lt (m := 35) hpos
    have hlt : -3 < k ∧ k < 3 := ⟨by nlinarith, by nlinarith⟩
    omega
  · rintro (rfl | rfl | rfl | rfl) <;> (rw [flatLinearGrowthRate_def]; norm_num)

/-! ### 3. Nonlinear leading-order frequency, third-order ODE, and radicand sign analysis -/

/-- Real spatial frequency
$\omega(\alpha_0) = \frac{\sqrt{1 - \alpha_0}}{|\alpha_0| \sqrt{-(\alpha_0 + 3)}}$ of the
leading-order periodic mode in the nonlinear velocity model for $\alpha_0 < -3$. -/
@[expose]
noncomputable def nonlinLeadingFreq (α₀ : ℝ) : ℝ :=
  Real.sqrt (1 - α₀) / (|α₀| * Real.sqrt (-(α₀ + 3)))

/-- Defining formula for `nonlinLeadingFreq`. -/
theorem nonlinLeadingFreq_def (α₀ : ℝ) :
    nonlinLeadingFreq α₀ = Real.sqrt (1 - α₀) / (|α₀| * Real.sqrt (-(α₀ + 3))) :=
  rfl

private lemma one_sub_pos_of_lt_neg_three {α₀ : ℝ} (hα : α₀ < -3) : 0 < 1 - α₀ := by
  linarith

private lemma neg_add_three_pos_of_lt_neg_three {α₀ : ℝ} (hα : α₀ < -3) : 0 < -(α₀ + 3) := by
  linarith

/-- For $\alpha_0 < -3$, `nonlinLeadingFreq α₀` is strictly positive. -/
theorem nonlinLeadingFreq_pos {α₀ : ℝ} (hα : α₀ < -3) : 0 < nonlinLeadingFreq α₀ := by
  rw [nonlinLeadingFreq_def]
  have h1 : 0 < Real.sqrt (1 - α₀) := Real.sqrt_pos.mpr (one_sub_pos_of_lt_neg_three hα)
  have h2 : 0 < |α₀| := abs_pos.mpr (by linarith)
  have h3 : 0 < Real.sqrt (-(α₀ + 3)) := Real.sqrt_pos.mpr (neg_add_three_pos_of_lt_neg_three hα)
  exact div_pos h1 (mul_pos h2 h3)

/-- For $\alpha_0 < -3$, both radicands $1 - \alpha_0$ and $-(\alpha_0 + 3)$ and the resulting
frequency `nonlinLeadingFreq α₀` are strictly positive. -/
theorem nonlinLeadingFreq_radicands_and_pos {α₀ : ℝ} (hα : α₀ < -3) :
    0 < 1 - α₀ ∧ 0 < -(α₀ + 3) ∧ 0 < nonlinLeadingFreq α₀ :=
  ⟨one_sub_pos_of_lt_neg_three hα, neg_add_three_pos_of_lt_neg_three hα,
    nonlinLeadingFreq_pos hα⟩

/-- Squared frequency identity for $\alpha_0 < -3$:
`nonlinLeadingFreq α₀ ^ 2 = (α₀ - 1) / (α₀ ^ 2 * (α₀ + 3))`. -/
theorem sq_nonlinLeadingFreq {α₀ : ℝ} (hα : α₀ < -3) :
    nonlinLeadingFreq α₀ ^ 2 = (α₀ - 1) / (α₀ ^ 2 * (α₀ + 3)) := by
  rw [nonlinLeadingFreq_def, div_pow, mul_pow, sq_abs,
    Real.sq_sqrt (one_sub_pos_of_lt_neg_three hα).le,
    Real.sq_sqrt (neg_add_three_pos_of_lt_neg_three hα).le]
  have hne1 : α₀ ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
  have hne2 : α₀ + 3 ≠ 0 := by linarith
  field_simp
  ring

private lemma hasDerivAt_trig_mode (ω A B u : ℝ) :
    HasDerivAt (fun s : ℝ ↦ A * Real.cos (ω * s) + B * Real.sin (ω * s))
      (ω * (-A * Real.sin (ω * u) + B * Real.cos (ω * u))) u := by
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω u := by
    simpa using (hasDerivAt_id u).const_mul ω
  have hcos : HasDerivAt (fun s : ℝ ↦ A * Real.cos (ω * s)) (-A * Real.sin (ω * u) * ω) u := by
    simpa [mul_assoc, neg_mul, mul_neg] using (hlin.cos).const_mul A
  have hsin : HasDerivAt (fun s : ℝ ↦ B * Real.sin (ω * s)) (B * Real.cos (ω * u) * ω) u := by
    simpa [mul_assoc] using (hlin.sin).const_mul B
  convert hcos.add hsin using 1
  ring

/-- **Leading-order nonlinear ODE solution**: for $\alpha_0 < -3$ and any amplitudes
$A, B \in \mathbb{R}$,
$\theta_1(\sigma) = A \cos(\omega(\alpha_0) \sigma) + B \sin(\omega(\alpha_0) \sigma)$ solves
$(\alpha_0 - 1) \theta_1'(\sigma) + \alpha_0^2 (\alpha_0 + 3) \theta_1'''(\sigma) = 0$ for all
$\sigma \in \mathbb{R}$. -/
theorem nonlinLeadingMode_solves_ode {α₀ : ℝ} (hα : α₀ < -3) (A B σ : ℝ) :
    let θ₁ : ℝ → ℝ :=
      fun u ↦ A * Real.cos (nonlinLeadingFreq α₀ * u) + B * Real.sin (nonlinLeadingFreq α₀ * u)
    (α₀ - 1) * _root_.deriv θ₁ σ +
      α₀ ^ 2 * (α₀ + 3) * _root_.deriv (_root_.deriv (_root_.deriv θ₁)) σ = 0 := by
  intro θ₁
  let ω := nonlinLeadingFreq α₀
  have hd1 : _root_.deriv θ₁ = fun u ↦ (-A * ω) * Real.sin (ω * u) + (B * ω) * Real.cos (ω * u) :=
    funext fun u ↦ by
      rw [(hasDerivAt_trig_mode ω A B u).deriv]
      ring
  have hd2 : _root_.deriv (_root_.deriv θ₁) =
      fun u ↦ (-A * ω ^ 2) * Real.cos (ω * u) + (-B * ω ^ 2) * Real.sin (ω * u) := by
    rw [hd1]
    ext u
    have h := hasDerivAt_trig_mode ω (B * ω) (-A * ω) u
    have hfn : (fun s : ℝ ↦ (-A * ω) * Real.sin (ω * s) + (B * ω) * Real.cos (ω * s)) =
        fun s : ℝ ↦ (B * ω) * Real.cos (ω * s) + (-A * ω) * Real.sin (ω * s) :=
      funext fun _ ↦ add_comm _ _
    rw [hfn, h.deriv]
    ring
  have hd3 : _root_.deriv (_root_.deriv (_root_.deriv θ₁)) σ = -(ω ^ 2) * _root_.deriv θ₁ σ := by
    rw [hd2, (hasDerivAt_trig_mode ω (-A * ω ^ 2) (-B * ω ^ 2) σ).deriv, hd1]
    ring
  rw [hd3]
  have hden : α₀ ^ 2 * (α₀ + 3) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (by linarith)) (by linarith)
  have hrel : α₀ ^ 2 * (α₀ + 3) * ω ^ 2 = α₀ - 1 := by
    rw [show ω ^ 2 = nonlinLeadingFreq α₀ ^ 2 from rfl, sq_nonlinLeadingFreq hα,
      mul_div_cancel₀ _ hden]
  calc (α₀ - 1) * _root_.deriv θ₁ σ + α₀ ^ 2 * (α₀ + 3) * (-(ω ^ 2) * _root_.deriv θ₁ σ)
      = ((α₀ - 1) - α₀ ^ 2 * (α₀ + 3) * ω ^ 2) * _root_.deriv θ₁ σ := by ring
    _ = 0 := by rw [hrel, sub_self, zero_mul]

/-- At the unique real root `flameAlpha0 k₀` ($k_0 \ge 1$) of the cubic dispersion polynomial,
`nonlinLeadingFreq (flameAlpha0 k₀) = k₀`. -/
@[simp]
theorem nonlinLeadingFreq_flameAlpha0 {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    nonlinLeadingFreq (flameAlpha0 k₀) = (k₀ : ℝ) := by
  have hlt : flameAlpha0 k₀ < -3 := flameAlpha0_lt_neg_three hk₀
  have hroot : flameCubicEval k₀ (flameAlpha0 k₀) = 0 := flameCubicEval_flameAlpha0 hk₀
  rw [flameCubicEval_def] at hroot
  have hden : flameAlpha0 k₀ ^ 2 * (flameAlpha0 k₀ + 3) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (by linarith)) (by linarith)
  have hsq : nonlinLeadingFreq (flameAlpha0 k₀) ^ 2 = (k₀ : ℝ) ^ 2 := by
    rw [sq_nonlinLeadingFreq hlt, div_eq_iff hden]
    linarith
  have hpos_freq : 0 ≤ nonlinLeadingFreq (flameAlpha0 k₀) := (nonlinLeadingFreq_pos hlt).le
  have hpos_k : 0 ≤ (k₀ : ℝ) := Nat.cast_nonneg k₀
  nlinarith [sq_nonneg (nonlinLeadingFreq (flameAlpha0 k₀) - (k₀ : ℝ))]

/-- At $\alpha_0 = \mathrm{flameAlpha0}(k_0)$ ($k_0 \ge 1$), the leading-order mode $\theta_1$ is
$2\pi$-periodic. -/
theorem nonlinLeadingMode_periodic_flameAlpha0 {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (A B : ℝ) :
    Function.Periodic
      (fun u : ℝ ↦
        A * Real.cos (nonlinLeadingFreq (flameAlpha0 k₀) * u) +
          B * Real.sin (nonlinLeadingFreq (flameAlpha0 k₀) * u))
      (2 * Real.pi) := by
  intro u
  dsimp only
  rw [nonlinLeadingFreq_flameAlpha0 hk₀]
  have harg : (k₀ : ℝ) * (u + 2 * Real.pi) = (k₀ : ℝ) * u + k₀ * (2 * Real.pi) := by ring
  rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

/-- **Radicand sign analysis at `flameAlpha0 k₀`** ($k_0 \ge 1$): both individual expressions
$\alpha_0 - 1$ and $\alpha_0 + 3$ are strictly negative and admit no real square roots, whereas
their quotient $\frac{\alpha_0 - 1}{\alpha_0^2 (\alpha_0 + 3)}$ is strictly positive. -/
theorem flameAlpha0_radicand_signs {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    (flameAlpha0 k₀ - 1 < 0 ∧ ¬ ∃ r : ℝ, r ^ 2 = flameAlpha0 k₀ - 1) ∧
      (flameAlpha0 k₀ + 3 < 0 ∧ ¬ ∃ r : ℝ, r ^ 2 = flameAlpha0 k₀ + 3) ∧
      0 < (flameAlpha0 k₀ - 1) / (flameAlpha0 k₀ ^ 2 * (flameAlpha0 k₀ + 3)) := by
  have hlt : flameAlpha0 k₀ < -3 := flameAlpha0_lt_neg_three hk₀
  refine ⟨⟨by linarith, ?_⟩, ⟨by linarith, ?_⟩, ?_⟩
  · rintro ⟨r, hr⟩
    nlinarith [sq_nonneg r]
  · rintro ⟨r, hr⟩
    nlinarith [sq_nonneg r]
  · rw [← sq_nonlinLeadingFreq hlt, nonlinLeadingFreq_flameAlpha0 hk₀]
    have hkR : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀
    positivity

end Papers.arxiv_2507_20918
end
