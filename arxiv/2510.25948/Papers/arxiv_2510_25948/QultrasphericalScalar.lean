module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Labriet, Lucia Morey, Luc Vinet,
   "Algebraic interpretation of discrete families of matrix valued orthogonal polynomials",
   arXiv:2510.25948 (v2), https://arxiv.org/abs/2510.25948. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Parameters and Monic $q$-Ultraspherical Polynomials at Roots of Unity

Foundational scalar parameters and monic $q$-ultraspherical polynomial theory for Section 5
(*Discrete Chebyshev type polynomials*, `MVOP_algebrav4.tex`, `lines 870–918`) of
Labriet–Morey–Vinet, *Algebraic interpretation of discrete families of matrix valued orthogonal
polynomials* (`arXiv:2510.25948v2`).

## Main declarations
- Parameters and coefficients at $\omega = \pi/N$, $\beta = (N - d)/2$: `soq3Omega`, `soq3Beta`,
  `soq3Lambda`, `soq3Rho`, `soq3Point`, `soq3Denom`, positivity, symmetries, and trigonometric
  identities (`soq3_diag_identity`, `soq3Lambda_nonadj_ne`, `soq3Lambda_shift_diff`,
  `soq3Lambda_cross_diff`).
- Monic $q$-ultraspherical polynomials: `qUltrasphericalCoeff`, `qUltraspherical`,
  `qUltrasphericalPoly`, `qUltraspherical_monic`, `qUltraspherical_natDegree`.
- Complex $q$-binomial expansion and trigonometric sum: `qUCoeffC`, `qUSum`,
  `qUSum_recurrence`, `qUSum_eq_qUCoeff_mul_eval`, and `qUltraspherical_trig_sum`.

## Source correspondence
- `lines 882–885`: `soq3Omega`, `soq3Beta`, `soq3Lambda`, `soq3Rho`.
- `lines 898–906`: `qUltraspherical`, `qUltrasphericalPoly`, `soq3Point`,
  `qUltraspherical_trig_sum`.

## Formalization Notes
- None in this module (see `QultrasphericalWeights` and `Soq3Representation` for Section 5
  errata).
-/

@[expose] public section

namespace Papers.arxiv_2510_25948

open Complex Real Polynomial

/-! ### 1. Parameters, Coefficients, and Interpolation Nodes -/
section Parameters

/-- Root-of-unity angle `ω = π / N`. -/
noncomputable def soq3Omega (N : ℕ) : ℝ := Real.pi / N

/-- Representation parameter `β = (N - d) / 2`. -/
noncomputable def soq3Beta (N d : ℕ) : ℝ := ((N - d : ℕ) : ℝ) / 2

/-- Eigenvalue `λ_k = cos(ω(k + β)) / sin ω` of `K₀` on `|k⟩` and `K₁` on `|φ_k⟩`. -/
noncomputable def soq3Lambda (N d k : ℕ) : ℝ :=
  Real.cos (soq3Omega N * ((k : ℝ) + soq3Beta N d)) / Real.sin (soq3Omega N)

/-- Off-diagonal tridiagonal coefficient `ρ_k` for `K₁` on `|k⟩` and `K₀` on `|φ_k⟩`. -/
noncomputable def soq3Rho (N d k : ℕ) : ℝ :=
  Real.sqrt ((Real.sin (soq3Omega N * k) *
      Real.sin (soq3Omega N * ((k : ℝ) + 2 * soq3Beta N d - 1))) /
    (4 * (Real.sin (soq3Omega N)) ^ 2 * Real.sin (soq3Omega N * ((k : ℝ) + soq3Beta N d)) *
      Real.sin (soq3Omega N * ((k : ℝ) + soq3Beta N d - 1))))

/-- Discrete interpolation node `x_j = 2 cos(ω(j + β))`. -/
noncomputable def soq3Point (N d j : ℕ) : ℝ :=
  2 * Real.cos (soq3Omega N * ((j : ℝ) + soq3Beta N d))

/-- Equational definition of `soq3Omega`. -/
theorem soq3Omega_def (N : ℕ) : soq3Omega N = Real.pi / N := rfl

/-- Equational definition of `soq3Beta`. -/
theorem soq3Beta_def (N d : ℕ) : soq3Beta N d = ((N - d : ℕ) : ℝ) / 2 := rfl

/-- Equational definition of `soq3Lambda`. -/
theorem soq3Lambda_def (N d k : ℕ) :
    soq3Lambda N d k =
      Real.cos (soq3Omega N * ((k : ℝ) + soq3Beta N d)) / Real.sin (soq3Omega N) := rfl

/-- Equational definition of `soq3Point`. -/
theorem soq3Point_def (N d j : ℕ) :
    soq3Point N d j = 2 * Real.cos (soq3Omega N * ((j : ℝ) + soq3Beta N d)) := rfl

/-- Boundary vanishing `ρ₀ = 0`. -/
theorem soq3Rho_zero (N d : ℕ) : soq3Rho N d 0 = 0 := by simp [soq3Rho]

/-- Boundary vanishing `ρ_{d+1} = 0` for `d ≤ N`. -/
theorem soq3Rho_succ_top {N d : ℕ} (hd : d ≤ N) : soq3Rho N d (d + 1) = 0 := by
  by_cases hN : N = 0
  · subst hN; simp [soq3Rho, soq3Omega]
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have harg : soq3Omega N * (((d + 1 : ℕ) : ℝ) + 2 * soq3Beta N d - 1) = Real.pi := by
      simp only [soq3Omega, soq3Beta, Nat.cast_sub hd, Nat.cast_add, Nat.cast_one]
      field_simp [hN0]; ring
    rw [soq3Rho, harg, Real.sin_pi, mul_zero, zero_div, Real.sqrt_zero]

/-- Positivity `0 < sin(ω t)` when `2 ≤ N` and `0 < t < N`. -/
theorem sin_soq3Omega_mul_pos {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht0 : 0 < t) (htN : t < N) :
    0 < Real.sin (soq3Omega N * t) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  refine Real.sin_pos_of_pos_of_lt_pi (mul_pos (div_pos Real.pi_pos hNpos) ht0) ?_
  rw [soq3Omega, div_mul_eq_mul_div, div_lt_iff₀ hNpos]; nlinarith [Real.pi_pos]

/-- Positivity `0 < sin(π / N)` for `2 ≤ N`. -/
theorem sin_soq3Omega_pos {N : ℕ} (hN : 2 ≤ N) : 0 < Real.sin (soq3Omega N) := by
  simpa using sin_soq3Omega_mul_pos hN one_pos (by exact_mod_cast (by omega : 1 < N))

/-- Positivity of the four sine factors inside `soq3Rho N d k` for `1 ≤ k ≤ d ≤ N - 1`. -/
theorem soq3Rho_sine_pos {N d k : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1) (hk1 : 1 ≤ k)
    (hkd : k ≤ d) : 0 < Real.sin (soq3Omega N * k) ∧
    0 < Real.sin (soq3Omega N * ((k : ℝ) + 2 * soq3Beta N d - 1)) ∧
    0 < Real.sin (soq3Omega N * ((k : ℝ) + soq3Beta N d)) ∧
    0 < Real.sin (soq3Omega N * ((k : ℝ) + soq3Beta N d - 1)) := by
  have hsub : ((N - d : ℕ) : ℝ) = (N : ℝ) - d := Nat.cast_sub (by omega)
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkd' : (k : ℝ) ≤ d := by exact_mod_cast hkd
  have hdN' : (d : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : d + 1 ≤ N)
  refine ⟨sin_soq3Omega_mul_pos hN (by linarith) (by linarith), ?_, ?_, ?_⟩ <;>
    refine sin_soq3Omega_mul_pos hN ?_ ?_ <;> simp only [soq3Beta, hsub] <;> linarith

/-- Positivity `0 < ρ_k` for `1 ≤ k ≤ d` and `2 ≤ N`, `d ≤ N - 1`. -/
theorem soq3Rho_pos {N d k : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1) (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    0 < soq3Rho N d k := by
  obtain ⟨h1, h2, h3, h4⟩ := soq3Rho_sine_pos hN hdN hk1 hkd
  have := sin_soq3Omega_pos hN; exact Real.sqrt_pos.mpr (by positivity)

/-- Closed form of `ρ_k ^ 2` for `1 ≤ k ≤ d ≤ N - 1`. -/
theorem soq3Rho_sq {N d k : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1) (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    soq3Rho N d k ^ 2 = (Real.sin (soq3Omega N * k) *
      Real.sin (soq3Omega N * ((k : ℝ) + 2 * soq3Beta N d - 1))) /
      (4 * (Real.sin (soq3Omega N)) ^ 2 * Real.sin (soq3Omega N * ((k : ℝ) + soq3Beta N d)) *
        Real.sin (soq3Omega N * ((k : ℝ) + soq3Beta N d - 1))) := by
  obtain ⟨h1, h2, h3, h4⟩ := soq3Rho_sine_pos hN hdN hk1 hkd
  have := sin_soq3Omega_pos hN; exact Real.sq_sqrt (by positivity)

/-- Relation `x_j = 2 sin ω * λ_j` between nodes and eigenvalues. -/
theorem soq3Point_eq_mul_lambda {N : ℕ} (hN : 2 ≤ N) (d j : ℕ) :
    soq3Point N d j = 2 * Real.sin (soq3Omega N) * soq3Lambda N d j := by
  have hsin := (sin_soq3Omega_pos hN).ne'
  rw [soq3Point, soq3Lambda]; field_simp [hsin]

/-- Strict monotonicity (decreasing) of nodes `x_j` on `0 ≤ j ≤ d`. -/
theorem soq3Point_strictAnti {N d : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1) :
    StrictAntiOn (fun j : ℕ ↦ soq3Point N d j) {j : ℕ | j ≤ d} := by
  intro i hi j hj hij
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hω : 0 < soq3Omega N := div_pos Real.pi_pos hNpos
  have hsub : ((N - d : ℕ) : ℝ) = (N : ℝ) - d := Nat.cast_sub (by omega)
  have harg (m : ℕ) (hm : m ≤ d) :
      soq3Omega N * ((m : ℝ) + soq3Beta N d) ∈ Set.Icc 0 Real.pi := by
    have hm' : (m : ℝ) ≤ d := by exact_mod_cast hm
    have hdN' : (d : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : d + 1 ≤ N)
    refine ⟨mul_nonneg hω.le (by simp only [soq3Beta, hsub]; linarith), ?_⟩
    rw [soq3Omega, div_mul_eq_mul_div, div_le_iff₀ hNpos]
    nlinarith [Real.pi_pos, show (m : ℝ) + soq3Beta N d ≤ N by simp only [soq3Beta, hsub]; linarith]
  have hlt : soq3Omega N * ((i : ℝ) + soq3Beta N d) < soq3Omega N * ((j : ℝ) + soq3Beta N d) :=
    mul_lt_mul_of_pos_left (by have : (i : ℝ) < j := Nat.cast_lt.mpr hij; linarith) hω
  exact mul_lt_mul_of_pos_left (Real.strictAntiOn_cos (harg i hi) (harg j hj) hlt) two_pos

/-- Injectivity of eigenvalues `λ_j` on `Fin (d + 1)`. -/
theorem soq3Lambda_injOn {N d : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1) :
    Function.Injective (fun j : Fin (d + 1) ↦ soq3Lambda N d j.1) := by
  intro i j hij; dsimp only at hij; by_contra hne
  have hpt : soq3Point N d i.1 = soq3Point N d j.1 := by
    rw [soq3Point_eq_mul_lambda hN, soq3Point_eq_mul_lambda hN, hij]
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · exact (soq3Point_strictAnti hN hdN (Nat.lt_succ_iff.mp i.isLt)
      (Nat.lt_succ_iff.mp j.isLt) hlt).ne hpt.symm
  · exact hne (Fin.ext heq)
  · exact (soq3Point_strictAnti hN hdN (Nat.lt_succ_iff.mp j.isLt)
      (Nat.lt_succ_iff.mp i.isLt) hgt).ne hpt

/-- Reflection antisymmetry `λ_{d - k} = -λ_k` for `k ≤ d ≤ N - 1`. -/
theorem soq3Lambda_symm {N d k : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1) (hk : k ≤ d) :
    soq3Lambda N d (d - k) = -soq3Lambda N d k := by
  have hd : d ≤ N := by omega
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have harg : soq3Omega N * (((d - k : ℕ) : ℝ) + soq3Beta N d) =
      Real.pi - soq3Omega N * ((k : ℝ) + soq3Beta N d) := by
    simp only [soq3Omega, soq3Beta, Nat.cast_sub hk, Nat.cast_sub hd]; field_simp [hN0]; ring
  rw [soq3Lambda, soq3Lambda, harg, Real.cos_pi_sub, neg_div]

/-- Reflection symmetry `ρ_{d + 1 - k} = ρ_k` for `k ≤ d ≤ N - 1`. -/
theorem soq3Rho_symm {N d k : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1) (hkd : k ≤ d) :
    soq3Rho N d (d + 1 - k) = soq3Rho N d k := by
  have hd : d ≤ N := by omega
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hsub : ((d + 1 - k : ℕ) : ℝ) = (d : ℝ) + 1 - k := by
    rw [Nat.cast_sub (by omega : k ≤ d + 1), Nat.cast_add, Nat.cast_one]
  have h1 : soq3Omega N * ((d + 1 - k : ℕ) : ℝ) =
      Real.pi - soq3Omega N * ((k : ℝ) + 2 * soq3Beta N d - 1) := by
    simp only [soq3Omega, soq3Beta, hsub, Nat.cast_sub hd]; field_simp [hN0]; ring
  have h2 : soq3Omega N * (((d + 1 - k : ℕ) : ℝ) + 2 * soq3Beta N d - 1) =
      Real.pi - soq3Omega N * k := by
    simp only [soq3Omega, soq3Beta, hsub, Nat.cast_sub hd]; field_simp [hN0]; ring
  have h3 : soq3Omega N * (((d + 1 - k : ℕ) : ℝ) + soq3Beta N d) =
      Real.pi - soq3Omega N * ((k : ℝ) + soq3Beta N d - 1) := by
    simp only [soq3Omega, soq3Beta, hsub, Nat.cast_sub hd]; field_simp [hN0]; ring
  have h4 : soq3Omega N * (((d + 1 - k : ℕ) : ℝ) + soq3Beta N d - 1) =
      Real.pi - soq3Omega N * ((k : ℝ) + soq3Beta N d) := by
    simp only [soq3Omega, soq3Beta, hsub, Nat.cast_sub hd]; field_simp [hN0]; ring
  rw [soq3Rho, h1, h2, h3, h4, Real.sin_pi_sub, Real.sin_pi_sub, Real.sin_pi_sub, Real.sin_pi_sub]
  simp only [soq3Rho]; congr 2 <;> ring

/-- Quadratic trigonometric identity for eigenvalues at `ω = π / N`. -/
theorem soq3Lambda_poly_factor {N : ℕ} (hN : 2 ≤ N) (θ₁ θ₂ : ℝ) :
    (Real.cos θ₁ / Real.sin (soq3Omega N)) ^ 2 +
      (Real.cos θ₂ / Real.sin (soq3Omega N)) ^ 2 -
      2 * Real.cos (soq3Omega N) * (Real.cos θ₁ / Real.sin (soq3Omega N)) *
        (Real.cos θ₂ / Real.sin (soq3Omega N)) - 1 =
      (Real.cos θ₁ - Real.cos (θ₂ + soq3Omega N)) *
        (Real.cos θ₁ - Real.cos (θ₂ - soq3Omega N)) / Real.sin (soq3Omega N) ^ 2 := by
  have hsin := (sin_soq3Omega_pos hN).ne'
  rw [eq_div_iff (pow_ne_zero 2 hsin), Real.cos_add, Real.cos_sub]
  have h1 := Real.sin_sq_add_cos_sq (soq3Omega N); have h2 := Real.sin_sq_add_cos_sq θ₂
  field_simp [hsin]; nlinarith

/-- Adjacent-angle difference identity `cos ω · cos(ω(u + s)) / sin ω - cos(ω u) / sin ω`. -/
theorem soq3_cos_lambda_diff {N : ℕ} (hN : 2 ≤ N) (u s : ℝ) (hs : s = 1 ∨ s = -1) :
    Real.cos (soq3Omega N) * (Real.cos (soq3Omega N * (u + s)) / Real.sin (soq3Omega N)) -
      Real.cos (soq3Omega N * u) / Real.sin (soq3Omega N) =
      -s * Real.sin (soq3Omega N * (u + s)) := by
  have hsin := (sin_soq3Omega_pos hN).ne'; have h2 := Real.sin_sq_add_cos_sq (soq3Omega N)
  rcases hs with rfl | rfl
  · rw [show soq3Omega N * (u + 1) = soq3Omega N * u + soq3Omega N by ring,
      Real.cos_add, Real.sin_add]; field_simp [hsin]
    linear_combination Real.cos (soq3Omega N * u) * h2
  · rw [show soq3Omega N * (u + -1) = soq3Omega N * u - soq3Omega N by ring,
      Real.cos_sub, Real.sin_sub]; field_simp [hsin]
    linear_combination Real.cos (soq3Omega N * u) * h2

/-- Diagonal commutator identity linking `ρ_k²`, `ρ_{k+1}²`, and `λ_k` for `k ≤ d ≤ N - 1`. -/
theorem soq3_diag_identity {N d k : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1) (hkd : k ≤ d) :
    2 * soq3Rho N d k ^ 2 * Real.sin (soq3Omega N * ((k : ℝ) + soq3Beta N d - 1)) -
      2 * soq3Rho N d (k + 1) ^ 2 * Real.sin (soq3Omega N * ((k : ℝ) + soq3Beta N d + 1)) =
      -soq3Lambda N d k := by
  have hd : d ≤ N := by omega
  have hsub : ((N - d : ℕ) : ℝ) = (N : ℝ) - d := Nat.cast_sub hd
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hsin := (sin_soq3Omega_pos hN).ne'; have hkd' : (k : ℝ) ≤ d := by exact_mod_cast hkd
  have hdN' : (d : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : d + 1 ≤ N)
  have hsink : Real.sin (soq3Omega N * ((k : ℝ) + soq3Beta N d)) ≠ 0 :=
    (sin_soq3Omega_mul_pos hN (by simp only [soq3Beta_def, hsub]; linarith)
      (by simp only [soq3Beta_def, hsub]; linarith)).ne'
  have t1 : 2 * soq3Rho N d k ^ 2 * Real.sin (soq3Omega N * ((k : ℝ) + soq3Beta N d - 1)) =
      Real.sin (soq3Omega N * k) * Real.sin (soq3Omega N * ((k : ℝ) + 2 * soq3Beta N d - 1)) /
        (2 * Real.sin (soq3Omega N) ^ 2 * Real.sin (soq3Omega N * ((k : ℝ) + soq3Beta N d))) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp [soq3Rho_zero]
    · have hne := (soq3Rho_sine_pos hN hdN hk1 hkd).2.2.2.ne'
      rw [soq3Rho_sq hN hdN hk1 hkd]; field_simp [hsin, hsink, hne]; ring
  have t2 : 2 * soq3Rho N d (k + 1) ^ 2 * Real.sin (soq3Omega N * ((k : ℝ) + soq3Beta N d + 1)) =
      Real.sin (soq3Omega N * ((k : ℝ) + 1)) * Real.sin (soq3Omega N * ((k : ℝ) + 2 * soq3Beta N d))
        / (2 * Real.sin (soq3Omega N) ^ 2 * Real.sin (soq3Omega N * ((k : ℝ) + soq3Beta N d))) := by
    rcases eq_or_lt_of_le hkd with hke | hkl
    · have harg : soq3Omega N * ((k : ℝ) + 2 * soq3Beta N d) = Real.pi := by
        simp only [soq3Omega_def, soq3Beta_def, hke, hsub]; field_simp [hN0]; ring
      rw [show soq3Rho N d (k + 1) = 0 by rw [hke]; exact soq3Rho_succ_top hd, harg, Real.sin_pi]
      ring
    · have hne := (soq3Rho_sine_pos hN hdN (by omega : 1 ≤ k + 1) hkl).2.2.1.ne'
      have hsq := soq3Rho_sq hN hdN (by omega : 1 ≤ k + 1) hkl
      simp only [Nat.cast_add, Nat.cast_one] at hsq hne
      rw [show (k : ℝ) + 1 + 2 * soq3Beta N d - 1 = k + 2 * soq3Beta N d by ring,
        show (k : ℝ) + 1 + soq3Beta N d - 1 = k + soq3Beta N d by ring] at hsq
      rw [show (k : ℝ) + 1 + soq3Beta N d = k + soq3Beta N d + 1 by ring] at hsq hne
      rw [hsq]; field_simp [hsin, hsink, hne]; ring
  have htrig (x y w : ℝ) : Real.sin x * Real.sin y - Real.sin (x + w) * Real.sin (y + w) =
      -Real.sin (x + y + w) * Real.sin w := by
    rw [Real.sin_add x w, Real.sin_add y w, show x + y + w = (x + y) + w by ring,
      Real.sin_add (x + y) w, Real.sin_add x y, Real.cos_add x y]
    linear_combination -(Real.sin x * Real.sin y) * Real.sin_sq_add_cos_sq w
  have hnum := htrig (soq3Omega N * k)
    (soq3Omega N * ((k : ℝ) + 2 * soq3Beta N d - 1)) (soq3Omega N)
  rw [show soq3Omega N * k + soq3Omega N = soq3Omega N * ((k : ℝ) + 1) by ring,
    show soq3Omega N * ((k : ℝ) + 2 * soq3Beta N d - 1) + soq3Omega N =
      soq3Omega N * ((k : ℝ) + 2 * soq3Beta N d) by ring,
    show soq3Omega N * k + soq3Omega N * ((k : ℝ) + 2 * soq3Beta N d - 1) + soq3Omega N =
      2 * (soq3Omega N * ((k : ℝ) + soq3Beta N d)) by ring, Real.sin_two_mul] at hnum
  rw [t1, t2, soq3Lambda_def, ← sub_div, hnum]; field_simp [hsin, hsink]

/-- Three-term cosine recurrence `2 cos ω · λ_{a+1} - λ_{a+2} - λ_a = 0`. -/
theorem soq3Lambda_three_term (N d a : ℕ) :
    2 * Real.cos (soq3Omega N) * soq3Lambda N d (a + 1) -
      soq3Lambda N d (a + 2) - soq3Lambda N d a = 0 := by
  have hc := Real.cos_add (soq3Omega N * ((a : ℝ) + 1 + soq3Beta N d)) (soq3Omega N)
  have hs := Real.cos_sub (soq3Omega N * ((a : ℝ) + 1 + soq3Beta N d)) (soq3Omega N)
  rw [show soq3Omega N * ((a : ℝ) + 1 + soq3Beta N d) + soq3Omega N =
    soq3Omega N * ((a : ℝ) + 2 + soq3Beta N d) by ring] at hc
  rw [show soq3Omega N * ((a : ℝ) + 1 + soq3Beta N d) - soq3Omega N =
    soq3Omega N * ((a : ℝ) + soq3Beta N d) by ring] at hs
  simp only [soq3Lambda_def, div_eq_mul_inv, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  linear_combination -(hc + hs) / Real.sin (soq3Omega N)

/-- Adjacent quadratic identity `2 cos ω · λ_a λ_{a+1} - λ_a² - λ_{a+1}² = -1`. -/
theorem soq3Lambda_adj_sq {N : ℕ} (hN : 2 ≤ N) (d a : ℕ) :
    2 * Real.cos (soq3Omega N) * soq3Lambda N d a * soq3Lambda N d (a + 1) -
      soq3Lambda N d a ^ 2 - soq3Lambda N d (a + 1) ^ 2 = -1 := by
  have h := soq3Lambda_poly_factor hN (soq3Omega N * ((a + 1 : ℕ) + soq3Beta N d))
    (soq3Omega N * ((a : ℝ) + soq3Beta N d))
  rw [sub_eq_zero.mpr (congrArg Real.cos (by push_cast; ring)), zero_mul, zero_div] at h
  simp only [soq3Lambda_def]; linear_combination -h

/-- Non-vanishing of `λ_i² + λ_j² - 2 cos ω · λ_i λ_j - 1` when `|i - j| ≥ 2`. -/
theorem soq3Lambda_nonadj_ne {N d i j : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1) (hi : i ≤ d)
    (hj : j ≤ d) (h0 : i ≠ j) (h1 : i + 1 ≠ j) (h2 : j + 1 ≠ i) :
    soq3Lambda N d i ^ 2 + soq3Lambda N d j ^ 2 -
      2 * Real.cos (soq3Omega N) * soq3Lambda N d i * soq3Lambda N d j - 1 ≠ 0 := by
  have hcos_ne (s : ℝ) (hs1 : s = 1 ∨ s = -1) (hs : (i : ℝ) ≠ j + s) :
      Real.cos (soq3Omega N * ((i : ℝ) + soq3Beta N d)) ≠
        Real.cos (soq3Omega N * ((j : ℝ) + s + soq3Beta N d)) := by
    rw [← sub_ne_zero, Real.cos_sub_cos]
    have hsub : ((N - d : ℕ) : ℝ) = (N : ℝ) - d := Nat.cast_sub (by omega)
    have hi' : (i : ℝ) ≤ d := by exact_mod_cast hi
    have hj' : (j : ℝ) ≤ d := by exact_mod_cast hj
    have hd' : (d : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : d + 1 ≤ N)
    have hij : (1 : ℝ) ≤ i + j ∧ (i : ℝ) + j + 1 ≤ 2 * d :=
      ⟨by exact_mod_cast (show 1 ≤ i + j by omega),
       by exact_mod_cast (show i + j + 1 ≤ 2 * d by omega)⟩
    have ha : 0 < ((i : ℝ) + j + s + 2 * soq3Beta N d) / 2 ∧
        ((i : ℝ) + j + s + 2 * soq3Beta N d) / 2 < N := by
      rcases hs1 with rfl | rfl <;> constructor <;> simp only [soq3Beta_def, hsub] <;> linarith
    have hsin1 : Real.sin ((soq3Omega N * ((i : ℝ) + soq3Beta N d) +
        soq3Omega N * ((j : ℝ) + s + soq3Beta N d)) / 2) ≠ 0 := by
      rw [show (soq3Omega N * ((i : ℝ) + soq3Beta N d) + soq3Omega N * ((j : ℝ) + s +
        soq3Beta N d)) / 2 = soq3Omega N * (((i : ℝ) + j + s + 2 * soq3Beta N d) / 2) by ring]
      exact (sin_soq3Omega_mul_pos hN ha.1 ha.2).ne'
    let u : ℝ := ((i : ℝ) - j - s) / 2
    have hsin2p : Real.sin (soq3Omega N * |u|) ≠ 0 := (sin_soq3Omega_mul_pos hN
      (abs_pos.mpr (div_ne_zero (sub_ne_zero.mpr fun h ↦ hs (by linarith)) two_ne_zero))
      (abs_lt.mpr (by rcases hs1 with rfl | rfl <;> constructor <;> linarith))).ne'
    have hsin2 : Real.sin ((soq3Omega N * ((i : ℝ) + soq3Beta N d) -
        soq3Omega N * ((j : ℝ) + s + soq3Beta N d)) / 2) ≠ 0 := by
      rw [show (soq3Omega N * ((i : ℝ) + soq3Beta N d) - soq3Omega N * ((j : ℝ) + s +
        soq3Beta N d)) / 2 = soq3Omega N * u by ring]
      rcases abs_cases u with ⟨hu, _⟩ | ⟨hu, _⟩
      · rwa [← hu]
      · rw [← neg_ne_zero, ← Real.sin_neg, ← mul_neg, ← hu]; exact hsin2p
    exact mul_ne_zero (mul_ne_zero (by norm_num) hsin1) hsin2
  simp only [soq3Lambda_def]; rw [soq3Lambda_poly_factor hN,
    show soq3Omega N * ((j : ℝ) + soq3Beta N d) + soq3Omega N =
      soq3Omega N * ((j : ℝ) + 1 + soq3Beta N d) by ring,
    show soq3Omega N * ((j : ℝ) + soq3Beta N d) - soq3Omega N =
      soq3Omega N * ((j : ℝ) + -1 + soq3Beta N d) by ring]
  exact div_ne_zero (mul_ne_zero
    (sub_ne_zero.mpr (hcos_ne 1 (Or.inl rfl) (by exact_mod_cast h2.symm)))
    (sub_ne_zero.mpr (hcos_ne (-1) (Or.inr rfl)
      (fun heq ↦ h1 (by exact_mod_cast (by linarith : (i : ℝ) + 1 = j))))))
    (pow_ne_zero 2 (sin_soq3Omega_pos hN).ne')

/-- Difference identity `λ_{j+1} - cos(ω(j - 1 + β)) / sin ω = -2 sin(ω(j + β))`. -/
theorem soq3Lambda_shift_diff {N : ℕ} (hN : 2 ≤ N) (d j : ℕ) :
    soq3Lambda N d (j + 1) - Real.cos (soq3Omega N * ((j : ℝ) - 1 + soq3Beta N d)) /
      Real.sin (soq3Omega N) = -2 * Real.sin (soq3Omega N * ((j : ℝ) + soq3Beta N d)) := by
  have hsin := (sin_soq3Omega_pos hN).ne'
  simp only [soq3Lambda_def, Nat.cast_add, Nat.cast_one]
  rw [show soq3Omega N * ((j : ℝ) + 1 + soq3Beta N d) =
    soq3Omega N * ((j : ℝ) + soq3Beta N d) + soq3Omega N by ring,
    show soq3Omega N * ((j : ℝ) - 1 + soq3Beta N d) =
    soq3Omega N * ((j : ℝ) + soq3Beta N d) - soq3Omega N by ring,
    Real.cos_add, Real.cos_sub]; field_simp [hsin]; ring

/-- Cross identity `λ₁ λ_j - λ₀ cos(ω(j - 1 + β)) / sin ω = -sin(ω(j + 2β)) / sin ω`. -/
theorem soq3Lambda_cross_diff {N : ℕ} (hN : 2 ≤ N) (d j : ℕ) :
    soq3Lambda N d 1 * soq3Lambda N d j - soq3Lambda N d 0 *
      (Real.cos (soq3Omega N * ((j : ℝ) - 1 + soq3Beta N d)) / Real.sin (soq3Omega N)) =
      -(Real.sin (soq3Omega N * ((j : ℝ) + 2 * soq3Beta N d)) / Real.sin (soq3Omega N)) := by
  have hsin := (sin_soq3Omega_pos hN).ne'
  let θ := soq3Omega N * ((j : ℝ) + soq3Beta N d); let α := soq3Omega N * soq3Beta N d
  simp only [soq3Lambda_def, Nat.cast_zero, Nat.cast_one, zero_add]
  rw [show soq3Omega N * (1 + soq3Beta N d) = α + soq3Omega N by ring,
    show soq3Omega N * ((j : ℝ) - 1 + soq3Beta N d) = θ - soq3Omega N by ring,
    show soq3Omega N * ((j : ℝ) + 2 * soq3Beta N d) = α + θ by ring,
    Real.cos_add, Real.cos_sub, Real.sin_add]
  field_simp [hsin]; dsimp [α, θ]; ring

/-- Recursive normalization denominator `D₀ = 1`, `D_{k+1} = D_k · (2 sin ω · ρ_{k+1})`. -/
noncomputable def soq3Denom (N d : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => soq3Denom N d k * (2 * Real.sin (soq3Omega N) * soq3Rho N d (k + 1))

/-- Base value `D₀ = 1`. -/
theorem soq3Denom_zero (N d : ℕ) : soq3Denom N d 0 = 1 := rfl

/-- Step recurrence `D_{k+1} = D_k · (2 sin ω · ρ_{k+1})`. -/
theorem soq3Denom_succ (N d k : ℕ) :
    soq3Denom N d (k + 1) =
      soq3Denom N d k * (2 * Real.sin (soq3Omega N) * soq3Rho N d (k + 1)) := rfl

/-- Positivity `0 < D_k` for `2 ≤ N` and `k ≤ d ≤ N - 1`. -/
theorem soq3Denom_pos {N d k : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1) (hkd : k ≤ d) :
    0 < soq3Denom N d k := by
  induction k with
  | zero => simp [soq3Denom]
  | succ k ih =>
    exact mul_pos (ih (by omega)) (mul_pos (mul_pos two_pos (sin_soq3Omega_pos hN))
      (soq3Rho_pos hN hdN (by omega) hkd))

end Parameters

/-! ### 2. Monic $q$-Ultraspherical Polynomials and Trigonometric Expansion -/
section QUltraspherical

/-- Three-term recurrence coefficient `α_k = 4 sin² ω · ρ_k²` of monic $q$-ultraspherical
polynomials. -/
noncomputable def qUltrasphericalCoeff (β ω : ℝ) (k : ℕ) : ℝ :=
  (Real.sin (ω * k) * Real.sin (ω * ((k : ℝ) + 2 * β - 1))) /
    (Real.sin (ω * ((k : ℝ) + β)) * Real.sin (ω * ((k : ℝ) + β - 1)))

/-- Equational definition of `qUltrasphericalCoeff`. -/
theorem qUltrasphericalCoeff_def (β ω : ℝ) (k : ℕ) :
    qUltrasphericalCoeff β ω k = (Real.sin (ω * k) * Real.sin (ω * ((k : ℝ) + 2 * β - 1))) /
      (Real.sin (ω * ((k : ℝ) + β)) * Real.sin (ω * ((k : ℝ) + β - 1))) := rfl

/-- Relation `4 sin² ω · ρ_k² = qUltrasphericalCoeff β ω k` for `1 ≤ k ≤ d ≤ N - 1`. -/
theorem qUltrasphericalCoeff_eq_four_sin_sq_mul_rho_sq {N d k : ℕ} (hN : 2 ≤ N)
    (hdN : d ≤ N - 1) (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    4 * Real.sin (soq3Omega N) ^ 2 * soq3Rho N d k ^ 2 =
      qUltrasphericalCoeff (soq3Beta N d) (soq3Omega N) k := by
  have hsin := (sin_soq3Omega_pos hN).ne'
  rw [soq3Rho_sq hN hdN hk1 hkd, qUltrasphericalCoeff]; field_simp [hsin]

/-- Monic $q$-ultraspherical polynomials `P_k^{(β)}(x; q)` defined by the three-term recurrence
`P₀ = 1`, `P₁ = X`, `P_{k+2} = X P_{k+1} - α_{k+1} P_k`. -/
noncomputable def qUltraspherical (β ω : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | k + 2 => Polynomial.X * qUltraspherical β ω (k + 1) -
      Polynomial.C (qUltrasphericalCoeff β ω (k + 1)) * qUltraspherical β ω k

/-- Representation-parameterized monic $q$-ultraspherical polynomial `P_k`. -/
noncomputable def qUltrasphericalPoly (N d : ℕ) : ℕ → Polynomial ℝ :=
  qUltraspherical (soq3Beta N d) (soq3Omega N)

/-- Base case `P₀ = 1`. -/
theorem qUltraspherical_zero (β ω : ℝ) : qUltraspherical β ω 0 = 1 := rfl

/-- Linear case `P₁ = X`. -/
theorem qUltraspherical_one (β ω : ℝ) : qUltraspherical β ω 1 = Polynomial.X := rfl

/-- Three-term recurrence `P_{k+2} = X P_{k+1} - α_{k+1} P_k`. -/
theorem qUltraspherical_add_two (β ω : ℝ) (k : ℕ) :
    qUltraspherical β ω (k + 2) =
      Polynomial.X * qUltraspherical β ω (k + 1) -
        Polynomial.C (qUltrasphericalCoeff β ω (k + 1)) * qUltraspherical β ω k := rfl

/-- Equational definition of `qUltrasphericalPoly`. -/
theorem qUltrasphericalPoly_def (N d : ℕ) :
    qUltrasphericalPoly N d = qUltraspherical (soq3Beta N d) (soq3Omega N) := rfl

private lemma qUltraspherical_monic_and_natDegree (β ω : ℝ) :
    ∀ k : ℕ, (qUltraspherical β ω k).Monic ∧ (qUltraspherical β ω k).natDegree = k := by
  intro k; induction k using Nat.twoStepInduction with
  | zero => exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩
  | one => exact ⟨Polynomial.monic_X, Polynomial.natDegree_X⟩
  | more k ih0 ih1 =>
    have hX : (Polynomial.X * qUltraspherical β ω (k + 1)).Monic :=
      Polynomial.monic_X.mul ih1.1
    have hdeg1 : (Polynomial.X * qUltraspherical β ω (k + 1)).natDegree = k + 2 := by
      rw [Polynomial.natDegree_X_mul ih1.1.ne_zero, ih1.2]
    have hdeg2 : (Polynomial.C (qUltrasphericalCoeff β ω (k + 1)) *
        qUltraspherical β ω k).natDegree < k + 2 :=
      (Polynomial.natDegree_C_mul_le _ _).trans_lt (by omega)
    rw [qUltraspherical]
    exact ⟨hX.sub_of_left (Polynomial.degree_lt_degree (by rw [hdeg1]; exact hdeg2)),
      by rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [hdeg1]; exact hdeg2), hdeg1]⟩

/-- Every `qUltraspherical β ω k` is monic. -/
theorem qUltraspherical_monic (β ω : ℝ) (k : ℕ) : (qUltraspherical β ω k).Monic :=
  (qUltraspherical_monic_and_natDegree β ω k).1

/-- Degree `natDegree (qUltraspherical β ω k) = k`. -/
theorem qUltraspherical_natDegree (β ω : ℝ) (k : ℕ) :
    (qUltraspherical β ω k).natDegree = k :=
  (qUltraspherical_monic_and_natDegree β ω k).2

/-- Complex $q$-binomial weight `(γ; q)_r / (q; q)_r` appearing in Rogers–Szegő expansions. -/
noncomputable def qUCoeffC (q γ : ℂ) (r : ℕ) : ℂ :=
  ∏ s ∈ Finset.range r, (1 - γ * q ^ s) / (1 - q ^ (s + 1))

/-- Equational definition of `qUCoeffC`. -/
theorem qUCoeffC_def (q γ : ℂ) (r : ℕ) :
    qUCoeffC q γ r = ∏ s ∈ Finset.range r, (1 - γ * q ^ s) / (1 - q ^ (s + 1)) := rfl

/-- Base value `qUCoeffC q γ 0 = 1`. -/
theorem qUCoeffC_zero (q γ : ℂ) : qUCoeffC q γ 0 = 1 := by simp [qUCoeffC]

/-- Complex $q$-ultraspherical generating sum `∑_{r=0}^n c_r c_{n-r} u^{n-r} v^r`. -/
noncomputable def qUSum (q γ u v : ℂ) (n : ℕ) : ℂ :=
  ∑ r ∈ Finset.range (n + 1), qUCoeffC q γ r * qUCoeffC q γ (n - r) * u ^ (n - r) * v ^ r

/-- Base value `qUSum q γ u v 0 = 1`. -/
theorem qUSum_zero (q γ u v : ℂ) : qUSum q γ u v 0 = 1 := by simp [qUSum, qUCoeffC]

/-- Linear value `qUSum q γ u v 1 = (1 - γ) / (1 - q) * (u + v)`. -/
theorem qUSum_one (q γ u v : ℂ) : qUSum q γ u v 1 = (1 - γ) / (1 - q) * (u + v) := by
  simp [qUSum, Finset.sum_range_succ, qUCoeffC]; ring

/-- Three-term recurrence for the complex $q$-ultraspherical sum `qUSum`. -/
theorem qUSum_recurrence {q γ u v : ℂ} (huv : u * v = 1) (k : ℕ)
    (hq : ∀ s ∈ Finset.Icc 1 (k + 2), 1 - q ^ s ≠ 0) :
    (1 - q ^ (k + 2)) * qUSum q γ u v (k + 2) =
      (1 - γ * q ^ (k + 1)) * (u + v) * qUSum q γ u v (k + 1) -
        (1 - γ ^ 2 * q ^ k) * qUSum q γ u v k := by
  have h1 : qUSum q γ u v (k + 2) = qUCoeffC q γ (k + 2) * u ^ (k + 2) +
      qUCoeffC q γ (k + 2) * v ^ (k + 2) + ∑ s ∈ Finset.range (k + 1),
        qUCoeffC q γ (s + 1) * qUCoeffC q γ (k + 1 - s) * u ^ (k + 1 - s) * v ^ (s + 1) := by
    rw [qUSum, Finset.sum_range_succ, Nat.sub_self, qUCoeffC_zero, mul_one, pow_zero, mul_one,
      Finset.sum_range_succ']
    simp only [Nat.sub_zero, qUCoeffC_zero, one_mul, pow_zero, mul_one,
      show ∀ s, k + 2 - (s + 1) = k + 1 - s by intro s; omega]; ring
  have hu : u * qUSum q γ u v (k + 1) = qUCoeffC q γ (k + 1) * u ^ (k + 2) +
      ∑ s ∈ Finset.range (k + 1),
        qUCoeffC q γ (s + 1) * qUCoeffC q γ (k - s) * u ^ (k + 1 - s) * v ^ (s + 1) := by
    rw [qUSum, Finset.sum_range_succ', mul_add, Finset.mul_sum]
    simp only [Nat.sub_zero, qUCoeffC_zero, one_mul, pow_zero, mul_one,
      show ∀ s, k + 1 - (s + 1) = k - s by intro s; omega]; rw [add_comm]
    refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun s hs ↦ ?_)
    have hs' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [show k + 1 - s = (k - s) + 1 by omega, pow_succ]; ring
  have hv : v * qUSum q γ u v (k + 1) = qUCoeffC q γ (k + 1) * v ^ (k + 2) +
      ∑ s ∈ Finset.range (k + 1),
        qUCoeffC q γ s * qUCoeffC q γ (k + 1 - s) * u ^ (k + 1 - s) * v ^ (s + 1) := by
    rw [qUSum, Finset.sum_range_succ, mul_add, Finset.mul_sum]
    simp only [Nat.sub_self, qUCoeffC_zero, mul_one, pow_zero, mul_one]; rw [add_comm]
    exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun s _ ↦ by rw [pow_succ v s]; ring)
  have hs3 : qUSum q γ u v k = ∑ s ∈ Finset.range (k + 1),
      qUCoeffC q γ s * qUCoeffC q γ (k - s) * u ^ (k + 1 - s) * v ^ (s + 1) := by
    rw [qUSum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [show k + 1 - s = (k - s) + 1 by omega, pow_succ, pow_succ v s]
    calc qUCoeffC q γ s * qUCoeffC q γ (k - s) * u ^ (k - s) * v ^ s
        = qUCoeffC q γ s * qUCoeffC q γ (k - s) * u ^ (k - s) * v ^ s * (u * v) := by
          rw [huv, mul_one]
      _ = _ := by ring
  have htop : (1 - q ^ (k + 2)) * qUCoeffC q γ (k + 2) =
      (1 - γ * q ^ (k + 1)) * qUCoeffC q γ (k + 1) := by
    rw [qUCoeffC, Finset.prod_range_succ, ← qUCoeffC]
    field_simp [hq (k + 2) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)]
  rw [h1, show (1 - γ * q ^ (k + 1)) * (u + v) * qUSum q γ u v (k + 1) =
    (1 - γ * q ^ (k + 1)) * (u * qUSum q γ u v (k + 1) + v * qUSum q γ u v (k + 1)) by ring,
    hu, hv, hs3]
  have hmid : ∑ s ∈ Finset.range (k + 1),
      ((1 - q ^ (k + 2)) * (qUCoeffC q γ (s + 1) * qUCoeffC q γ (k + 1 - s) *
          u ^ (k + 1 - s) * v ^ (s + 1)) -
        (1 - γ * q ^ (k + 1)) * (qUCoeffC q γ (s + 1) * qUCoeffC q γ (k - s) *
          u ^ (k + 1 - s) * v ^ (s + 1) +
        qUCoeffC q γ s * qUCoeffC q γ (k + 1 - s) * u ^ (k + 1 - s) * v ^ (s + 1)) +
        (1 - γ ^ 2 * q ^ k) * (qUCoeffC q γ s * qUCoeffC q γ (k - s) *
          u ^ (k + 1 - s) * v ^ (s + 1))) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hs' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hne1 := hq (s + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hne2 := hq (k - s + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hstep1 : qUCoeffC q γ (s + 1) =
        qUCoeffC q γ s * ((1 - γ * q ^ s) / (1 - q ^ (s + 1))) := Finset.prod_range_succ _ s
    have hstep2 : qUCoeffC q γ (k + 1 - s) =
        qUCoeffC q γ (k - s) * ((1 - γ * q ^ (k - s)) / (1 - q ^ (k - s + 1))) := by
      rw [show k + 1 - s = (k - s) + 1 by omega]; exact Finset.prod_range_succ _ (k - s)
    rw [hstep1, hstep2]
    have hp0 : q ^ k = q ^ s * q ^ (k - s) := by rw [← pow_add, Nat.add_sub_of_le hs']
    field_simp [hne1, hne2]
    rw [show q ^ (k + 2) = q ^ 2 * (q ^ s * q ^ (k - s)) by rw [pow_add, hp0]; ring,
      show q ^ (k + 1) = q * (q ^ s * q ^ (k - s)) by rw [pow_succ', hp0], hp0,
      pow_succ' q s, pow_succ' q (k - s)]; ring
  simp only [mul_add, Finset.mul_sum]
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hmid
  linear_combination hmid + u ^ (k + 2) * htop + v ^ (k + 2) * htop

private lemma one_sub_exp_two_mul_I_eq (t : ℝ) :
    1 - Complex.exp (2 * I * (t : ℂ)) =
      -2 * I * Complex.exp (I * (t : ℂ)) * (Real.sin t : ℂ) := by
  have h1 : Complex.exp (I * (t : ℂ)) * Complex.exp (-(I * (t : ℂ))) = 1 := by
    simp [← Complex.exp_add]
  have hdiff : Complex.exp (I * (t : ℂ)) - Complex.exp (-(I * (t : ℂ))) =
      2 * I * (Real.sin t : ℂ) := by
    rw [mul_comm I (t : ℂ), show -((t : ℂ) * I) = ((-t : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring
  rw [show 2 * I * (t : ℂ) = I * (t : ℂ) + I * (t : ℂ) by ring, Complex.exp_add, ← h1]
  linear_combination -(Complex.exp (I * (t : ℂ))) * hdiff

private lemma one_sub_exp_two_mul_I_ne_zero {t : ℝ} (ht0 : 0 < t) (htπ : t < Real.pi) :
    1 - Complex.exp (2 * I * (t : ℂ)) ≠ 0 := by
  rw [one_sub_exp_two_mul_I_eq]
  exact mul_ne_zero (mul_ne_zero (by simp) (Complex.exp_ne_zero _))
    (Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi ht0 htπ).ne')

/-- Polynomial-to-sum identity `qUCoeffC * P_n(2 cos θ) = qUSum` under `0 < ω, β` and
`ω n, ω (r + β) < π`. -/
theorem qUSum_eq_qUCoeff_mul_eval {β ω : ℝ} {n : ℕ} (hω : 0 < ω) (hβ : 0 < β)
    (hn : ω * n < Real.pi) (hnβ : ∀ r < n, ω * ((r : ℝ) + β) < Real.pi) (θ : ℝ) :
    qUCoeffC (Complex.exp (2 * I * ω)) (Complex.exp (2 * I * ω * β)) n *
        (((qUltraspherical β ω n).eval (2 * Real.cos θ) : ℝ) : ℂ) =
      qUSum (Complex.exp (2 * I * ω)) (Complex.exp (2 * I * ω * β))
        (Complex.exp (I * θ)) (Complex.exp (-(I * θ))) n := by
  let q := Complex.exp (2 * I * (ω : ℂ))
  let γ := Complex.exp (2 * I * (ω : ℂ) * (β : ℂ))
  let u := Complex.exp (I * (θ : ℂ)); let v := Complex.exp (-(I * (θ : ℂ)))
  have huv : u * v = 1 := by simp [u, v, ← Complex.exp_add]
  have hcos : (2 * Real.cos θ : ℂ) = u + v := by
    dsimp only [u, v]
    rw [mul_comm I (θ : ℂ), show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring
  induction n using Nat.twoStepInduction with
  | zero => simp [qUCoeffC, qUSum, qUltraspherical]
  | one =>
    simp only [qUCoeffC, Finset.prod_range_one, pow_zero, mul_one, pow_one, qUltraspherical,
      Polynomial.eval_X, qUSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.sub_zero, Nat.sub_self, Finset.prod_range_zero, one_mul]
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, hcos]; ring
  | more k ih0 ih1 =>
    have hk_lt : ω * (k : ℝ) < Real.pi := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : k ≤ k + 2)) hω.le) hn
    have hk1_lt : ω * ((k + 1 : ℕ) : ℝ) < Real.pi := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : k + 1 ≤ k + 2)) hω.le) hn
    have hq : ∀ s ∈ Finset.Icc 1 (k + 2), 1 - q ^ s ≠ 0 := fun s hs ↦ by
      obtain ⟨hs1, hsk⟩ := Finset.mem_Icc.mp hs
      rw [show q ^ s = Complex.exp (2 * I * ((ω * (s : ℝ) : ℝ) : ℂ)) by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring]
      exact one_sub_exp_two_mul_I_ne_zero (mul_pos hω (by exact_mod_cast hs1))
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by exact_mod_cast hsk) hω.le) hn)
    have hrec := qUSum_recurrence (γ := γ) huv k hq
    rw [← ih0 hk_lt (fun r hr ↦ hnβ r (by omega)),
      ← ih1 hk1_lt (fun r hr ↦ hnβ r (by omega))] at hrec
    have ha2 : qUCoeffC q γ (k + 2) =
        qUCoeffC q γ (k + 1) * ((1 - γ * q ^ (k + 1)) / (1 - q ^ (k + 2))) :=
      Finset.prod_range_succ _ (k + 1)
    have ha1 : qUCoeffC q γ (k + 1) =
        qUCoeffC q γ k * ((1 - γ * q ^ k) / (1 - q ^ (k + 1))) := Finset.prod_range_succ _ k
    have hne2 := hq (k + 2) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hne1 := hq (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hcoeff : (1 - γ * q ^ (k + 1)) * (1 - γ * q ^ k) / (1 - q ^ (k + 1)) *
        ((qUltrasphericalCoeff β ω (k + 1) : ℝ) : ℂ) = 1 - γ ^ 2 * q ^ k := by
      have hs1 : (Real.sin (ω * ((k : ℝ) + β)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (Real.sin_pos_of_pos_of_lt_pi (mul_pos hω (by positivity)) (hnβ k (by omega))).ne'
      have hs2 : (Real.sin (ω * ((k : ℝ) + 1 + β)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (Real.sin_pos_of_pos_of_lt_pi (mul_pos hω (by positivity))
          (by simpa [Nat.cast_add, Nat.cast_one] using hnβ (k + 1) (by omega))).ne'
      have hsin1 : (Real.sin (ω * ((k + 1 : ℕ) : ℝ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (Real.sin_pos_of_pos_of_lt_pi (mul_pos hω (by positivity)) hk1_lt).ne'
      have hq1 : q ^ (k + 1) = Complex.exp (2 * I * ((ω * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ)) := by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have hg1 : γ * q ^ (k + 1) = Complex.exp (2 * I * ((ω * ((k : ℝ) + 1 + β) : ℝ) : ℂ)) := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
      have hg0 : γ * q ^ k = Complex.exp (2 * I * ((ω * ((k : ℝ) + β) : ℝ) : ℂ)) := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
      have hg2 : γ ^ 2 * q ^ k = Complex.exp (2 * I * ((ω * ((k : ℝ) + 2 * β) : ℝ) : ℂ)) := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1; push_cast; ring
      have hphase : Complex.exp (I * ↑ω * ((k : ℂ) + 1 + ↑β)) *
            Complex.exp (I * ↑ω * ((k : ℂ) + ↑β)) =
          Complex.exp (I * ↑ω * ((k : ℂ) + 1)) * Complex.exp (I * ↑ω * ((k : ℂ) + 2 * ↑β)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      simp only [qUltrasphericalCoeff, Nat.cast_add, Nat.cast_one,
        show (k : ℝ) + 1 + 2 * β - 1 = k + 2 * β by ring,
        show (k : ℝ) + 1 + β - 1 = k + β by ring]
      rw [hg1, hg0, hg2, hq1, one_sub_exp_two_mul_I_eq, one_sub_exp_two_mul_I_eq,
        one_sub_exp_two_mul_I_eq, one_sub_exp_two_mul_I_eq]
      push_cast at hs1 hs2 hsin1 ⊢; field_simp [hne1, hs1, hs2, hsin1]
      linear_combination -(Complex.sin (↑ω * (↑k + 2 * ↑β))) * hphase
    have hmul : (1 - q ^ (k + 2)) * (qUCoeffC q γ (k + 2) *
        (((qUltraspherical β ω (k + 2)).eval (2 * Real.cos θ) : ℝ) : ℂ)) =
        (1 - q ^ (k + 2)) * qUSum q γ u v (k + 2) := by
      rw [hrec, qUltraspherical, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, hcos, ha2]
      have hdiv : (1 - q ^ (k + 2)) * (qUCoeffC q γ (k + 1) * ((1 - γ * q ^ (k + 1)) /
            (1 - q ^ (k + 2))) * ((u + v) * ↑((qUltraspherical β ω (k + 1)).eval (2 * Real.cos θ)) -
              ↑(qUltrasphericalCoeff β ω (k + 1)) *
                ↑((qUltraspherical β ω k).eval (2 * Real.cos θ)))) =
          (1 - γ * q ^ (k + 1)) * (u + v) * (qUCoeffC q γ (k + 1) *
            ↑((qUltraspherical β ω (k + 1)).eval (2 * Real.cos θ))) -
          ((1 - γ * q ^ (k + 1)) * (1 - γ * q ^ k) / (1 - q ^ (k + 1)) *
            ↑(qUltrasphericalCoeff β ω (k + 1))) *
            (qUCoeffC q γ k * ↑((qUltraspherical β ω k).eval (2 * Real.cos θ))) := by
        rw [ha1]; field_simp [hne2]
      rw [hdiv, hcoeff]
    exact mul_left_cancel₀ hne2 hmul

private lemma qUCoeffC_eq_phase_mul_sinProd (β ω : ℝ) (r : ℕ) :
    qUCoeffC (Complex.exp (2 * I * ω)) (Complex.exp (2 * I * ω * β)) r =
      Complex.exp (I * (ω : ℂ) * ((β : ℂ) - 1) * r) *
        ((∏ s ∈ Finset.range r, Real.sin (ω * ((s : ℝ) + β)) /
          Real.sin (ω * ((s : ℝ) + 1)) : ℝ) : ℂ) := by
  induction r with
  | zero => simp [qUCoeffC]
  | succ r ih =>
    rw [qUCoeffC, Finset.prod_range_succ, ← qUCoeffC, ih, Finset.prod_range_succ]
    have h1 : 1 - Complex.exp (2 * I * ↑ω * ↑β) * Complex.exp (2 * I * ↑ω) ^ r =
        -2 * I * Complex.exp (I * ↑(ω * ((r : ℝ) + β))) * (Real.sin (ω * ((r : ℝ) + β)) : ℂ) := by
      rw [← one_sub_exp_two_mul_I_eq, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 2; push_cast; ring
    have h2 : 1 - Complex.exp (2 * I * ↑ω) ^ (r + 1) =
        -2 * I * Complex.exp (I * ↑(ω * ((r : ℝ) + 1))) * (Real.sin (ω * ((r : ℝ) + 1)) : ℂ) := by
      rw [← one_sub_exp_two_mul_I_eq, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
    rw [h1, h2]
    have hne : (-2 * I * Complex.exp (I * ↑(ω * ((r : ℝ) + 1))) : ℂ) ≠ 0 :=
      mul_ne_zero (by simp) (Complex.exp_ne_zero _)
    have hph : Complex.exp (I * ↑ω * (↑β - 1) * ↑r) *
        (Complex.exp (I * ↑(ω * ((r : ℝ) + β))) / Complex.exp (I * ↑(ω * ((r : ℝ) + 1)))) =
        Complex.exp (I * ↑ω * (↑β - 1) * ↑(r + 1)) := by
      rw [← Complex.exp_sub, ← Complex.exp_add]; congr 1; push_cast; ring
    by_cases hs : Real.sin (ω * ((r : ℝ) + 1)) = 0
    · simp [hs]
    · have hsc : (Real.sin (ω * ((r : ℝ) + 1)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
      rw [← hph, show (((∏ s ∈ Finset.range r, Real.sin (ω * ((s : ℝ) + β)) /
            Real.sin (ω * ((s : ℝ) + 1))) *
          (Real.sin (ω * ((r : ℝ) + β)) / Real.sin (ω * ((r : ℝ) + 1))) : ℝ) : ℂ) =
        ((∏ s ∈ Finset.range r, Real.sin (ω * ((s : ℝ) + β)) /
            Real.sin (ω * ((s : ℝ) + 1)) : ℝ) : ℂ) *
          ((Real.sin (ω * ((r : ℝ) + β)) : ℂ) / (Real.sin (ω * ((r : ℝ) + 1)) : ℂ)) by
        push_cast; rfl]
      field_simp [hne, hsc]

/-- Trigonometric sum representation of monic $q$-ultraspherical polynomials `P_n^{(β)}(2 cos θ)`
when `0 < ω`, `0 < β`, `ω n < π`, and `ω (r + β) < π` for `r < n`. -/
theorem qUltraspherical_trig_sum {β ω : ℝ} {n : ℕ} (hω : 0 < ω) (hβ : 0 < β)
    (hn : ω * n < Real.pi) (hnβ : ∀ r < n, ω * ((r : ℝ) + β) < Real.pi) (θ : ℝ) :
    (∏ s ∈ Finset.range n, Real.sin (ω * ((s : ℝ) + β)) / Real.sin (ω * ((s : ℝ) + 1))) *
        (qUltraspherical β ω n).eval (2 * Real.cos θ) =
      ∑ r ∈ Finset.range (n + 1),
        (∏ s ∈ Finset.range r, Real.sin (ω * ((s : ℝ) + β)) / Real.sin (ω * ((s : ℝ) + 1))) *
        (∏ s ∈ Finset.range (n - r),
          Real.sin (ω * ((s : ℝ) + β)) / Real.sin (ω * ((s : ℝ) + 1))) *
        Real.cos (((n : ℝ) - 2 * r) * θ) := by
  have hC := qUSum_eq_qUCoeff_mul_eval hω hβ hn hnβ θ
  let ph := Complex.exp (I * (ω : ℂ) * ((β : ℂ) - 1) * n)
  have hlhs : qUCoeffC (Complex.exp (2 * I * ω)) (Complex.exp (2 * I * ω * β)) n *
      (((qUltraspherical β ω n).eval (2 * Real.cos θ) : ℝ) : ℂ) = ph *
      (((∏ s ∈ Finset.range n, Real.sin (ω * ((s : ℝ) + β)) / Real.sin (ω * ((s : ℝ) + 1))) *
        (qUltraspherical β ω n).eval (2 * Real.cos θ) : ℝ) : ℂ) := by
    rw [qUCoeffC_eq_phase_mul_sinProd, Complex.ofReal_mul]; ring
  have hrhs : qUSum (Complex.exp (2 * I * ω)) (Complex.exp (2 * I * ω * β))
      (Complex.exp (I * θ)) (Complex.exp (-(I * θ))) n = ph *
      ∑ r ∈ Finset.range (n + 1),
        ((∏ s ∈ Finset.range r, Real.sin (ω * ((s : ℝ) + β)) / Real.sin (ω * ((s : ℝ) + 1))) *
          (∏ s ∈ Finset.range (n - r),
            Real.sin (ω * ((s : ℝ) + β)) / Real.sin (ω * ((s : ℝ) + 1))) : ℝ) *
        Complex.exp (I * ((((n : ℝ) - 2 * r) * θ : ℝ) : ℂ)) := by
    rw [qUSum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [qUCoeffC_eq_phase_mul_sinProd, qUCoeffC_eq_phase_mul_sinProd]
    have hex1 : Complex.exp (I * ↑ω * (↑β - 1) * ↑r) *
        Complex.exp (I * ↑ω * (↑β - 1) * ↑(n - r)) = ph := by
      rw [← Complex.exp_add]; congr 1; push_cast [Nat.cast_sub hrn]; ring
    have hex2 : Complex.exp (I * ↑θ) ^ (n - r) * Complex.exp (-(I * ↑θ)) ^ r =
        Complex.exp (I * ((((n : ℝ) - 2 * r) * θ : ℝ) : ℂ)) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; push_cast [Nat.cast_sub hrn]; ring
    calc _ = (Complex.exp (I * ↑ω * (↑β - 1) * ↑r) *
          Complex.exp (I * ↑ω * (↑β - 1) * ↑(n - r))) *
        (↑(∏ s ∈ Finset.range r, Real.sin (ω * (↑s + β)) / Real.sin (ω * (↑s + 1))) *
          ↑(∏ s ∈ Finset.range (n - r), Real.sin (ω * (↑s + β)) / Real.sin (ω * (↑s + 1)))) *
        (Complex.exp (I * ↑θ) ^ (n - r) * Complex.exp (-(I * ↑θ)) ^ r) := by ring
      _ = _ := by rw [hex1, hex2]; push_cast; ring
  rw [hlhs, hrhs] at hC
  have heq := congrArg Complex.re (mul_left_cancel₀ (Complex.exp_ne_zero _) hC)
  rw [Complex.ofReal_re, Complex.re_sum] at heq; rw [heq]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    mul_comm I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

end QUltraspherical

end Papers.arxiv_2510_25948
