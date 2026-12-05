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

public import Papers.arxiv_2510_25948.DiscreteChebyshevMatrix

/-!
# Explicit $2 \times 2$ Discrete Chebyshev and $q$-Ultraspherical MVOPs

Explicit $2 \times 2$ formulas and $\beta = 1$ discrete Chebyshev specialization for Section 5.1
(*A $2\times 2$ discrete Chebyshev type*, `MVOP_algebrav4.tex`, `lines 919–1003`) of
Labriet–Morey–Vinet, *Algebraic interpretation of discrete families of matrix valued orthogonal
polynomials* (`arXiv:2510.25948v2`).

## Main declarations
- Explicit $2 \times 2$ block recurrence matrices: `soq3A_two_eq`, `soq3B_two_eq`,
  `soq3HA_two_eq`, `soq3HB_two_eq`.
- $\beta = 1$ discrete Chebyshev specialization (`d = N - 2`): `soq3A_chebyshev_two_eq`,
  `soq3B_chebyshev_interior_two_eq`, `soq3B_chebyshev_zero_two_eq`,
  `soq3B_chebyshev_top_two_eq`.
- Explicit $2 \times 2$ alternant, repaired inverse, weight, and MVOPs: `soq3AlternantL_two_eq`,
  `soq3AlternantL_two_inv_eq`, `soq3WeightMat_two_eq`, `soq3AlternantR_two_eq`,
  `soq3Poly_two_eval_eq`.

## Source correspondence
- `lines 932, 934–947`: `soq3A_two_eq`, `soq3B_two_eq`, `soq3HA_two_eq`, `soq3HB_two_eq`.
- `lines 948–957`: `soq3A_chebyshev_two_eq`, `soq3B_chebyshev_*_two_eq`.
- `lines 966–983, 991, 997–1003`: `soq3AlternantL_two_eq`, `soq3AlternantL_two_inv_eq`,
  `soq3WeightMat_two_eq`, `soq3AlternantR_two_eq`, `soq3Poly_two_eval_eq`.

## Formalization notes
- `lines 932, 948–957, 976–983`: repaired explicit formulas for `soq3HA, soq3HB`, the $\beta = 1$
  recurrence blocks `soq3A, soq3B` (where `B_k` varies at boundary blocks `k = 0, m` and `ρ_k =
  1/(2 sin ω)`), and the adjugated inverse `soq3AlternantL_two_inv_eq` (with explicit
  counterexamples in `DiscreteChebyshevErrata`).
-/

@[expose] public section

namespace Papers.arxiv_2510_25948

open Matrix Polynomial
open scoped ComplexConjugate InnerProductSpace Matrix.Module

/-! ### 1. Generic Symmetric Tridiagonal Square Matrix Elements -/

section TridiagSq

private lemma inner_tridiag_sq {N d : ℕ} (hdN : d ≤ N) (u : Fin (d + 1) → Soq3Space d)
    (hu : Orthonormal ℂ u) (T : Soq3Space d →ₗ[ℂ] Soq3Space d) (hTsym : T.IsSymmetric)
    (b : ℝ)
    (hT : ∀ s : Fin (d + 1), T (u s) =
      (if hs1 : s.1 + 1 ≤ d then
        (soq3Rho N d (s.1 + 1) : ℂ) • u ⟨s.1 + 1, by omega⟩ else 0) +
      (b : ℂ) • u s +
      (if hs0 : 0 < s.1 then (soq3Rho N d s.1 : ℂ) • u ⟨s.1 - 1, by omega⟩ else 0))
    {t s : ℕ} (ht : t ≤ d) (hs : s ≤ d) :
    let δ := fun p q : ℕ ↦ if p = q then (1 : ℝ) else 0
    let ρ := soq3Rho N d
    ⟪u ⟨t, by omega⟩, (T ^ 2) (u ⟨s, by omega⟩)⟫_ℂ =
      ((ρ (t + 1) * ρ (s + 1) * δ (t + 1) (s + 1) + ρ (t + 1) * b * δ (t + 1) s +
        ρ (t + 1) * ρ s * δ (t + 1) (s - 1) + b * ρ (s + 1) * δ t (s + 1) + b * b * δ t s +
        b * ρ s * δ t (s - 1) + ρ t * ρ (s + 1) * δ (t - 1) (s + 1) +
        ρ t * b * δ (t - 1) s + ρ t * ρ s * δ (t - 1) (s - 1) : ℝ) : ℂ) := by
  intro δ ρ
  let extU : ℕ → Soq3Space d := fun r ↦ if hr : r ≤ d then u ⟨r, by omega⟩ else 0
  have hT_ext : ∀ (r : ℕ) (hr : r ≤ d), T (u ⟨r, Nat.lt_succ_of_le hr⟩) =
      (ρ (r + 1) : ℂ) • extU (r + 1) + (b : ℂ) • extU r + (ρ r : ℂ) • extU (r - 1) := by
    intro r hr
    rw [hT ⟨r, Nat.lt_succ_of_le hr⟩]
    have h1 : (if hr1 : r + 1 ≤ d then (ρ (r + 1) : ℂ) • u ⟨r + 1, by omega⟩ else 0) =
        (ρ (r + 1) : ℂ) • extU (r + 1) := by
      by_cases hr1 : r + 1 ≤ d
      · simp [extU, hr1]
      · have hr_top : r = d := by omega
        simp [extU, hr_top, ρ, soq3Rho_succ_top hdN]
    have h2 : (if hr0 : 0 < r then (ρ r : ℂ) • u ⟨r - 1, by omega⟩ else 0) =
        (ρ r : ℂ) • extU (r - 1) := by
      by_cases hr0 : 0 < r
      · simp [extU, hr0, show r - 1 ≤ d by omega]
      · have hr_zero : r = 0 := by omega
        simp [extU, hr_zero, ρ, soq3Rho_zero]
    rw [h1, h2]
    simp only [extU, hr, ↓reduceDIte]
  have hinner : ∀ p q : ℕ, p ≤ d → q ≤ d → ⟪extU p, extU q⟫_ℂ = ((δ p q : ℝ) : ℂ) := by
    intro p q hp hq
    simp only [extU, hp, hq, ↓reduceDIte, orthonormal_iff_ite.mp hu, Fin.ext_iff, δ]
    split_ifs <;> simp
  have hterm : ∀ p q : ℕ, ∀ cq cp : ℝ, p ≤ d + 1 → q ≤ d + 1 →
      (q = d + 1 → cq = 0) → (p = d + 1 → cp = 0) →
      (cq : ℂ) * ((cp : ℂ) * ⟪extU p, extU q⟫_ℂ) = ((cp * cq * δ p q : ℝ) : ℂ) := by
    intro p q cq cp hp hq hq0 hp0
    by_cases hpd : p = d + 1
    · simp [hp0 hpd]
    · by_cases hqd : q = d + 1
      · simp [hq0 hqd]
      · rw [hinner p q (by omega) (by omega), ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        exact congrArg Complex.ofReal (by ring)
  rw [sq, mul_apply_eq_comp, ← hTsym, hT_ext t ht, hT_ext s hs]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, mul_add]
  have hp_kill : ∀ r, r ≤ d → r + 1 = d + 1 → ρ (r + 1) = 0 := fun r _ hr ↦ by
    rw [hr]; exact soq3Rho_succ_top hdN
  rw [hterm (t + 1) (s + 1) (ρ (s + 1)) (ρ (t + 1)) (by omega) (by omega)
      (hp_kill s hs) (hp_kill t ht),
    hterm t (s + 1) (ρ (s + 1)) b (by omega) (by omega) (hp_kill s hs) (fun h ↦ by omega),
    hterm (t - 1) (s + 1) (ρ (s + 1)) (ρ t) (by omega) (by omega)
      (hp_kill s hs) (fun h ↦ by omega),
    hterm (t + 1) s b (ρ (t + 1)) (by omega) (by omega) (fun h ↦ by omega) (hp_kill t ht),
    hterm t s b b (by omega) (by omega) (fun h ↦ by omega) (fun h ↦ by omega),
    hterm (t - 1) s b (ρ t) (by omega) (by omega) (fun h ↦ by omega) (fun h ↦ by omega),
    hterm (t + 1) (s - 1) (ρ s) (ρ (t + 1)) (by omega) (by omega)
      (fun h ↦ by omega) (hp_kill t ht),
    hterm t (s - 1) (ρ s) b (by omega) (by omega) (fun h ↦ by omega) (fun h ↦ by omega),
    hterm (t - 1) (s - 1) (ρ s) (ρ t) (by omega) (by omega)
      (fun h ↦ by omega) (fun h ↦ by omega)]
  push_cast; ring

private lemma inner_tridiag_sq_diag {N d : ℕ} (hdN : d ≤ N) (u : Fin (d + 1) → Soq3Space d)
    (hu : Orthonormal ℂ u) (T : Soq3Space d →ₗ[ℂ] Soq3Space d) (hTsym : T.IsSymmetric)
    (b : ℝ)
    (hT : ∀ s : Fin (d + 1), T (u s) =
      (if hs1 : s.1 + 1 ≤ d then
        (soq3Rho N d (s.1 + 1) : ℂ) • u ⟨s.1 + 1, by omega⟩ else 0) +
      (b : ℂ) • u s +
      (if hs0 : 0 < s.1 then (soq3Rho N d s.1 : ℂ) • u ⟨s.1 - 1, by omega⟩ else 0))
    {i j : Fin (d + 1)} {t : ℕ} (ht : t ≤ d) (hi : i.1 = t) (hj : j.1 = t) :
    ⟪u i, (T ^ 2) (u j)⟫_ℂ =
      ((soq3Rho N d t ^ 2 + soq3Rho N d (t + 1) ^ 2 + b ^ 2 : ℝ) : ℂ) := by
  have hi_eq : u i = u ⟨t, by omega⟩ := congrArg u (Fin.ext hi)
  have hj_eq : u j = u ⟨t, by omega⟩ := congrArg u (Fin.ext hj)
  rw [hi_eq, hj_eq, inner_tridiag_sq hdN u hu T hTsym b hT ht ht]
  refine congrArg Complex.ofReal ?_
  dsimp only
  cases t with
  | zero => simp [soq3Rho_zero]; ring
  | succ m => simp [add_assoc]; ring

private lemma inner_tridiag_sq_add_one {N d : ℕ} (hdN : d ≤ N) (u : Fin (d + 1) → Soq3Space d)
    (hu : Orthonormal ℂ u) (T : Soq3Space d →ₗ[ℂ] Soq3Space d) (hTsym : T.IsSymmetric)
    (b : ℝ)
    (hT : ∀ s : Fin (d + 1), T (u s) =
      (if hs1 : s.1 + 1 ≤ d then
        (soq3Rho N d (s.1 + 1) : ℂ) • u ⟨s.1 + 1, by omega⟩ else 0) +
      (b : ℂ) • u s +
      (if hs0 : 0 < s.1 then (soq3Rho N d s.1 : ℂ) • u ⟨s.1 - 1, by omega⟩ else 0))
    {i j : Fin (d + 1)} {t : ℕ} (ht : t + 1 ≤ d) (hi : i.1 = t) (hj : j.1 = t + 1) :
    ⟪u i, (T ^ 2) (u j)⟫_ℂ = ((2 * b * soq3Rho N d (t + 1) : ℝ) : ℂ) := by
  have hi_eq : u i = u ⟨t, by omega⟩ := congrArg u (Fin.ext hi)
  have hj_eq : u j = u ⟨t + 1, by omega⟩ := congrArg u (Fin.ext hj)
  rw [hi_eq, hj_eq, inner_tridiag_sq hdN u hu T hTsym b hT (by omega) ht]
  refine congrArg Complex.ofReal ?_
  dsimp only
  cases t with
  | zero => simp [soq3Rho_zero]; ring
  | succ m => simp [add_assoc]; ring

private lemma inner_tridiag_sq_add_two {N d : ℕ} (hdN : d ≤ N) (u : Fin (d + 1) → Soq3Space d)
    (hu : Orthonormal ℂ u) (T : Soq3Space d →ₗ[ℂ] Soq3Space d) (hTsym : T.IsSymmetric)
    (b : ℝ)
    (hT : ∀ s : Fin (d + 1), T (u s) =
      (if hs1 : s.1 + 1 ≤ d then
        (soq3Rho N d (s.1 + 1) : ℂ) • u ⟨s.1 + 1, by omega⟩ else 0) +
      (b : ℂ) • u s +
      (if hs0 : 0 < s.1 then (soq3Rho N d s.1 : ℂ) • u ⟨s.1 - 1, by omega⟩ else 0))
    {i j : Fin (d + 1)} {t : ℕ} (ht : t + 2 ≤ d) (hi : i.1 = t) (hj : j.1 = t + 2) :
    ⟪u i, (T ^ 2) (u j)⟫_ℂ =
      ((soq3Rho N d (t + 1) * soq3Rho N d (t + 2) : ℝ) : ℂ) := by
  have hi_eq : u i = u ⟨t, by omega⟩ := congrArg u (Fin.ext hi)
  have hj_eq : u j = u ⟨t + 2, by omega⟩ := congrArg u (Fin.ext hj)
  rw [hi_eq, hj_eq, inner_tridiag_sq hdN u hu T hTsym b hT (by omega) ht]
  refine congrArg Complex.ofReal ?_
  dsimp only
  cases t with
  | zero => simp [soq3Rho_zero]
  | succ m => simp [add_assoc]

private lemma inner_tridiag_sq_add_three_zero {N d : ℕ} (hdN : d ≤ N)
    (u : Fin (d + 1) → Soq3Space d) (hu : Orthonormal ℂ u) (T : Soq3Space d →ₗ[ℂ] Soq3Space d)
    (hTsym : T.IsSymmetric) (b : ℝ)
    (hT : ∀ s : Fin (d + 1), T (u s) =
      (if hs1 : s.1 + 1 ≤ d then
        (soq3Rho N d (s.1 + 1) : ℂ) • u ⟨s.1 + 1, by omega⟩ else 0) +
      (b : ℂ) • u s +
      (if hs0 : 0 < s.1 then (soq3Rho N d s.1 : ℂ) • u ⟨s.1 - 1, by omega⟩ else 0))
    {i j : Fin (d + 1)} {t : ℕ} (ht : t + 3 ≤ d) (hi : i.1 = t) (hj : j.1 = t + 3) :
    ⟪u i, (T ^ 2) (u j)⟫_ℂ = 0 := by
  have hi_eq : u i = u ⟨t, by omega⟩ := congrArg u (Fin.ext hi)
  have hj_eq : u j = u ⟨t + 3, by omega⟩ := congrArg u (Fin.ext hj)
  rw [hi_eq, hj_eq, inner_tridiag_sq hdN u hu T hTsym b hT (by omega) ht]
  refine (congrArg Complex.ofReal ?_).trans Complex.ofReal_zero
  dsimp only; split_ifs <;> first | omega | ring

end TridiagSq

/-! ### 2. Explicit $2 \times 2$ Recurrence Matrices and $\beta = 1$ Specialization -/

section TwoByTwoMatrices

/-- Explicit $2 \times 2$ upper-triangular block matrix `A_k` (`1 ≤ k`, `lines 936–940`). -/
theorem soq3A_two_eq (m d : ℕ) {N : ℕ} (hdN : d ≤ N) (b : ℝ) (hd : 2 * (m + 1) = d + 1)
    {k : Fin (m + 1)} (hk : 1 ≤ k.1) :
    soq3A 2 m d N b hd k = Matrix.of
      ![![((soq3Rho N d (2 * k.1) * soq3Rho N d (2 * k.1 - 1) : ℝ) : ℂ),
          ((2 * b * soq3Rho N d (2 * k.1) : ℝ) : ℂ)],
        ![0, ((soq3Rho N d (2 * k.1) * soq3Rho N d (2 * k.1 + 1) : ℝ) : ℂ)]] := by
  have hk_le : k.1 ≤ m := Nat.lt_succ_iff.mp k.2
  have hk0 : 0 < k.1 := hk
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_of_gt hk)
  have h21 : 2 * k.1 - 1 = 2 * r + 1 := by omega
  have h20 : 2 * k.1 = 2 * r + 2 := by omega
  ext row col
  rw [soq3A_apply_pos _ _ _ _ _ _ hk0, soq3Pn_def]
  simp only [matInner_fun_apply, LinearMap.mapMatrixModule_apply, LinearMap.compLeft_apply,
    Function.comp_apply, soq3E_apply]
  fin_cases row <;> fin_cases col <;> dsimp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one]
  · rw [inner_tridiag_sq_add_two hdN (soq3Ket d) (soq3Ket d).orthonormal (soq3P N d b)
      (soq3P_isSymmetric N d b) b (soq3P_apply_ket N d b) (t := 2 * r)
      (by omega) (by dsimp only; omega) (by dsimp only; omega), h21, h20]
    exact congrArg Complex.ofReal (by ring)
  · rw [inner_tridiag_sq_add_one hdN (soq3Ket d) (soq3Ket d).orthonormal (soq3P N d b)
      (soq3P_isSymmetric N d b) b (soq3P_apply_ket N d b) (t := 2 * r + 1)
      (by omega) (by dsimp only; omega) (by dsimp only; omega),
      show 2 * r + 1 + 1 = 2 * k.1 by omega]
  · exact inner_tridiag_sq_add_three_zero hdN (soq3Ket d) (soq3Ket d).orthonormal (soq3P N d b)
      (soq3P_isSymmetric N d b) b (soq3P_apply_ket N d b) (t := 2 * r)
      (by omega) (by dsimp only; omega) (by dsimp only; omega)
  · rw [inner_tridiag_sq_add_two hdN (soq3Ket d) (soq3Ket d).orthonormal (soq3P N d b)
      (soq3P_isSymmetric N d b) b (soq3P_apply_ket N d b) (t := 2 * r + 1)
      (by omega) (by dsimp only; omega) (by dsimp only; omega),
      show 2 * r + 1 + 1 = 2 * k.1 by omega, show 2 * r + 1 + 2 = 2 * k.1 + 1 by omega]

/-- Explicit $2 \times 2$ Hermitian block matrix `B_k` (`0 ≤ k ≤ m`, `lines 942–946`). -/
theorem soq3B_two_eq (m d : ℕ) {N : ℕ} (hdN : d ≤ N) (b : ℝ) (hd : 2 * (m + 1) = d + 1)
    (k : Fin (m + 1)) :
    soq3B 2 m d N b hd k = Matrix.of
      ![![((soq3Rho N d (2 * k.1) ^ 2 + soq3Rho N d (2 * k.1 + 1) ^ 2 + b ^ 2 : ℝ) : ℂ),
          ((2 * b * soq3Rho N d (2 * k.1 + 1) : ℝ) : ℂ)],
        ![((2 * b * soq3Rho N d (2 * k.1 + 1) : ℝ) : ℂ),
          ((soq3Rho N d (2 * k.1 + 1) ^ 2 + soq3Rho N d (2 * k.1 + 2) ^ 2 + b ^ 2 : ℝ) : ℂ)]] := by
  have hk_le : k.1 ≤ m := Nat.lt_succ_iff.mp k.2
  have hsym2 : (soq3P N d b ^ 2).IsSymmetric := fun x y ↦ by
    simp only [sq, mul_apply_eq_comp]
    rw [soq3P_isSymmetric, soq3P_isSymmetric]
  ext row col
  rw [soq3B_def, soq3Pn_def]
  simp only [matInner_fun_apply, LinearMap.mapMatrixModule_apply, LinearMap.compLeft_apply,
    Function.comp_apply, soq3E_apply]
  fin_cases row <;> fin_cases col <;> dsimp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one]
  · exact inner_tridiag_sq_diag hdN (soq3Ket d) (soq3Ket d).orthonormal (soq3P N d b)
      (soq3P_isSymmetric N d b) b (soq3P_apply_ket N d b) (t := 2 * k.1)
      (by omega) (by dsimp only; omega) (by dsimp only; omega)
  · rw [← inner_conj_symm, hsym2,
      inner_tridiag_sq_add_one hdN (soq3Ket d) (soq3Ket d).orthonormal (soq3P N d b)
        (soq3P_isSymmetric N d b) b (soq3P_apply_ket N d b) (t := 2 * k.1)
        (by omega) (by dsimp only; omega) (by rfl),
      Complex.conj_ofReal]
  · exact inner_tridiag_sq_add_one hdN (soq3Ket d) (soq3Ket d).orthonormal (soq3P N d b)
      (soq3P_isSymmetric N d b) b (soq3P_apply_ket N d b) (t := 2 * k.1)
      (by omega) (by dsimp only; omega) (by rfl)
  · exact inner_tridiag_sq_diag hdN (soq3Ket d) (soq3Ket d).orthonormal (soq3P N d b)
      (soq3P_isSymmetric N d b) b (soq3P_apply_ket N d b) (t := 2 * k.1 + 1)
      (by omega) (by rfl) (by rfl)

/-- Explicit $2 \times 2$ dual off-diagonal matrix `A^{(H)}_j` (`1 ≤ j ≤ m`, `b = 0`). -/
theorem soq3HA_two_eq (m d : ℕ) {N : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1)
    (hd : 2 * (m + 1) = d + 1) {j : Fin (m + 1)} (hj : 1 ≤ j.1) :
    soq3HA 2 m d hN hdN hd j = Matrix.of
      ![![((soq3Rho N d (2 * j.1) * soq3Rho N d (2 * j.1 - 1) : ℝ) : ℂ), 0],
        ![0, ((soq3Rho N d (2 * j.1) * soq3Rho N d (2 * j.1 + 1) : ℝ) : ℂ)]] := by
  have hj_le : j.1 ≤ m := Nat.lt_succ_iff.mp j.2
  have hj0 : 0 < j.1 := hj
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_of_gt hj)
  have h21 : 2 * j.1 - 1 = 2 * r + 1 := by omega
  have h20 : 2 * j.1 = 2 * r + 2 := by omega
  have hK0phi : ∀ s : Fin (d + 1), soq3K0 N d (soq3Phi N d s) =
      (if hs1 : s.1 + 1 ≤ d then
        (soq3Rho N d (s.1 + 1) : ℂ) • soq3Phi N d ⟨s.1 + 1, by omega⟩ else 0) +
      ((0 : ℝ) : ℂ) • soq3Phi N d s +
      (if hs0 : 0 < s.1 then (soq3Rho N d s.1 : ℂ) • soq3Phi N d ⟨s.1 - 1, by omega⟩ else 0) :=
    fun s ↦ by rw [soq3K0_apply_phi hN hdN s]; simp
  ext row col
  rw [soq3HA_apply_pos _ _ _ _ _ _ hj0, soq3Hn_def]
  simp only [matInner_fun_apply, LinearMap.mapMatrixModule_apply, LinearMap.compLeft_apply,
    Function.comp_apply, soq3PhiE_apply]
  fin_cases row <;> fin_cases col <;> dsimp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one]
  · rw [inner_tridiag_sq_add_two (by omega) (soq3Phi N d) (soq3Phi_orthonormal hN hdN)
      (soq3K0 N d) (soq3K0_isSymmetric N d) 0 hK0phi (t := 2 * r)
      (by omega) (by dsimp only; omega) (by dsimp only; omega), h21, h20]
    exact congrArg Complex.ofReal (by ring)
  · rw [inner_tridiag_sq_add_one (by omega) (soq3Phi N d) (soq3Phi_orthonormal hN hdN)
      (soq3K0 N d) (soq3K0_isSymmetric N d) 0 hK0phi (t := 2 * r + 1)
      (by omega) (by dsimp only; omega) (by dsimp only; omega)]
    simp
  · exact inner_tridiag_sq_add_three_zero (by omega) (soq3Phi N d) (soq3Phi_orthonormal hN hdN)
      (soq3K0 N d) (soq3K0_isSymmetric N d) 0 hK0phi (t := 2 * r)
      (by omega) (by dsimp only; omega) (by dsimp only; omega)
  · rw [inner_tridiag_sq_add_two (by omega) (soq3Phi N d) (soq3Phi_orthonormal hN hdN)
      (soq3K0 N d) (soq3K0_isSymmetric N d) 0 hK0phi (t := 2 * r + 1)
      (by omega) (by dsimp only; omega) (by dsimp only; omega),
      show 2 * r + 1 + 1 = 2 * j.1 by omega, show 2 * r + 1 + 2 = 2 * j.1 + 1 by omega]

/-- Explicit $2 \times 2$ dual diagonal matrix `B^{(H)}_j` (`0 ≤ j ≤ m`, `b = 0`). -/
theorem soq3HB_two_eq (m d : ℕ) {N : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1)
    (hd : 2 * (m + 1) = d + 1) (j : Fin (m + 1)) :
    soq3HB 2 m d hN hdN hd j = Matrix.of
      ![![((soq3Rho N d (2 * j.1) ^ 2 + soq3Rho N d (2 * j.1 + 1) ^ 2 : ℝ) : ℂ), 0],
        ![0, ((soq3Rho N d (2 * j.1 + 1) ^ 2 + soq3Rho N d (2 * j.1 + 2) ^ 2 : ℝ) : ℂ)]] := by
  have hj_le : j.1 ≤ m := Nat.lt_succ_iff.mp j.2
  have hsym2 : (soq3K0 N d ^ 2).IsSymmetric := fun x y ↦ by
    simp only [sq, mul_apply_eq_comp]
    rw [soq3K0_isSymmetric, soq3K0_isSymmetric]
  have hK0phi : ∀ s : Fin (d + 1), soq3K0 N d (soq3Phi N d s) =
      (if hs1 : s.1 + 1 ≤ d then
        (soq3Rho N d (s.1 + 1) : ℂ) • soq3Phi N d ⟨s.1 + 1, by omega⟩ else 0) +
      ((0 : ℝ) : ℂ) • soq3Phi N d s +
      (if hs0 : 0 < s.1 then (soq3Rho N d s.1 : ℂ) • soq3Phi N d ⟨s.1 - 1, by omega⟩ else 0) :=
    fun s ↦ by rw [soq3K0_apply_phi hN hdN s]; simp
  ext row col
  rw [soq3HB_def, soq3Hn_def]
  simp only [matInner_fun_apply, LinearMap.mapMatrixModule_apply, LinearMap.compLeft_apply,
    Function.comp_apply, soq3PhiE_apply]
  fin_cases row <;> fin_cases col <;> dsimp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one]
  · rw [inner_tridiag_sq_diag (by omega) (soq3Phi N d) (soq3Phi_orthonormal hN hdN) (soq3K0 N d)
      (soq3K0_isSymmetric N d) 0 hK0phi (t := 2 * j.1)
      (by omega) (by dsimp only; omega) (by dsimp only; omega)]
    simp
  · rw [← inner_conj_symm, hsym2,
      inner_tridiag_sq_add_one (by omega) (soq3Phi N d) (soq3Phi_orthonormal hN hdN) (soq3K0 N d)
        (soq3K0_isSymmetric N d) 0 hK0phi (t := 2 * j.1)
        (by omega) (by dsimp only; omega) (by rfl)]
    simp
  · rw [inner_tridiag_sq_add_one (by omega) (soq3Phi N d) (soq3Phi_orthonormal hN hdN)
      (soq3K0 N d) (soq3K0_isSymmetric N d) 0 hK0phi (t := 2 * j.1)
      (by omega) (by dsimp only; omega) (by rfl)]
    simp
  · rw [inner_tridiag_sq_diag (by omega) (soq3Phi N d) (soq3Phi_orthonormal hN hdN) (soq3K0 N d)
      (soq3K0_isSymmetric N d) 0 hK0phi (t := 2 * j.1 + 1)
      (by omega) (by rfl) (by rfl)]
    simp

/-- Repaired $\beta = 1$ discrete Chebyshev matrix `A_k` (`1 ≤ k ≤ m`, `lines 949–953`):
`![![1 / (4 sin² ω), b / sin ω], ![0, 1 / (4 sin² ω)]]`. -/
theorem soq3A_chebyshev_two_eq (m : ℕ) {N : ℕ} (hN : 3 ≤ N) (b : ℝ)
    (hd : 2 * (m + 1) = (N - 2) + 1) {k : Fin (m + 1)} (hk : 1 ≤ k.1) :
    soq3A 2 m (N - 2) N b hd k = Matrix.of
      ![![((1 / (4 * Real.sin (soq3Omega N) ^ 2) : ℝ) : ℂ),
          ((b / Real.sin (soq3Omega N) : ℝ) : ℂ)],
        ![0, ((1 / (4 * Real.sin (soq3Omega N) ^ 2) : ℝ) : ℂ)]] := by
  have hk_le : k.1 ≤ m := Nat.lt_succ_iff.mp k.2
  have h1 := soq3Rho_chebyshev hN (by omega : 1 ≤ 2 * k.1 - 1) (by omega)
  have h2 := soq3Rho_chebyshev hN (by omega : 1 ≤ 2 * k.1) (by omega)
  have h3 := soq3Rho_chebyshev hN (by omega : 1 ≤ 2 * k.1 + 1) (by omega)
  rw [soq3A_two_eq m (N - 2) (by omega) b hd hk, h1, h2, h3, ← soq3Omega_def]
  congr 1; ext row col
  fin_cases row <;> fin_cases col
  · exact congrArg Complex.ofReal (by ring)
  · exact congrArg Complex.ofReal (by ring)
  · rfl
  · exact congrArg Complex.ofReal (by ring)

/-- Repaired $\beta = 1$ interior discrete Chebyshev matrix `B_k` (`0 < k < m`, `lines 953–956`):
`![![1 / (2 sin² ω) + b², b / sin ω], ![b / sin ω, 1 / (2 sin² ω) + b²]]`. -/
theorem soq3B_chebyshev_interior_two_eq (m : ℕ) {N : ℕ} (hN : 3 ≤ N) (b : ℝ)
    (hd : 2 * (m + 1) = (N - 2) + 1) {k : Fin (m + 1)} (hk0 : 0 < k.1) (hkm : k.1 < m) :
    soq3B 2 m (N - 2) N b hd k = Matrix.of
      ![![((1 / (2 * Real.sin (soq3Omega N) ^ 2) + b ^ 2 : ℝ) : ℂ),
          ((b / Real.sin (soq3Omega N) : ℝ) : ℂ)],
        ![((b / Real.sin (soq3Omega N) : ℝ) : ℂ),
          ((1 / (2 * Real.sin (soq3Omega N) ^ 2) + b ^ 2 : ℝ) : ℂ)]] := by
  have h0 := soq3Rho_chebyshev hN (by omega : 1 ≤ 2 * k.1) (by omega)
  have h1 := soq3Rho_chebyshev hN (by omega : 1 ≤ 2 * k.1 + 1) (by omega)
  have h2 := soq3Rho_chebyshev hN (by omega : 1 ≤ 2 * k.1 + 2) (by omega)
  rw [soq3B_two_eq m (N - 2) (by omega) b hd k, h0, h1, h2, ← soq3Omega_def]
  congr 1; ext row col
  fin_cases row <;> fin_cases col <;> exact congrArg Complex.ofReal (by ring)

/-- Repaired $\beta = 1$ left-boundary matrix `B_0` when `1 ≤ m` (`0 < k` boundary discrepancy):
`B_0(0,0) = 1 / (4 sin² ω) + b² ≠ B_0(1,1) = 1 / (2 sin² ω) + b²`. -/
theorem soq3B_chebyshev_zero_two_eq (m : ℕ) {N : ℕ} (hN : 3 ≤ N) (hm : 1 ≤ m) (b : ℝ)
    (hd : 2 * (m + 1) = (N - 2) + 1) :
    soq3B 2 m (N - 2) N b hd 0 = Matrix.of
      ![![((1 / (4 * Real.sin (soq3Omega N) ^ 2) + b ^ 2 : ℝ) : ℂ),
          ((b / Real.sin (soq3Omega N) : ℝ) : ℂ)],
        ![((b / Real.sin (soq3Omega N) : ℝ) : ℂ),
          ((1 / (2 * Real.sin (soq3Omega N) ^ 2) + b ^ 2 : ℝ) : ℂ)]] := by
  have h1 := soq3Rho_chebyshev hN (by omega : 1 ≤ 1) (by omega)
  have h2 := soq3Rho_chebyshev hN (by omega : 1 ≤ 2) (by omega)
  rw [soq3B_two_eq m (N - 2) (by omega) b hd 0]
  simp only [Fin.val_zero, mul_zero, zero_add, soq3Rho_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, h1, h2, ← soq3Omega_def]
  congr 1; ext row col
  fin_cases row <;> fin_cases col <;> exact congrArg Complex.ofReal (by ring)

/-- Repaired $\beta = 1$ right-boundary matrix `B_m` when `1 ≤ m`:
`B_m(0,0) = 1 / (2 sin² ω) + b²` and `B_m(1,1) = 1 / (4 sin² ω) + b²`. -/
theorem soq3B_chebyshev_top_two_eq (m : ℕ) {N : ℕ} (hN : 3 ≤ N) (hm : 1 ≤ m) (b : ℝ)
    (hd : 2 * (m + 1) = (N - 2) + 1) :
    soq3B 2 m (N - 2) N b hd ⟨m, Nat.lt_succ_self m⟩ = Matrix.of
      ![![((1 / (2 * Real.sin (soq3Omega N) ^ 2) + b ^ 2 : ℝ) : ℂ),
          ((b / Real.sin (soq3Omega N) : ℝ) : ℂ)],
        ![((b / Real.sin (soq3Omega N) : ℝ) : ℂ),
          ((1 / (4 * Real.sin (soq3Omega N) ^ 2) + b ^ 2 : ℝ) : ℂ)]] := by
  have h0 := soq3Rho_chebyshev hN (by omega : 1 ≤ 2 * m) (by omega)
  have h1 := soq3Rho_chebyshev hN (by omega : 1 ≤ 2 * m + 1) (by omega)
  have htop : soq3Rho N (N - 2) (2 * m + 2) = 0 := by
    rw [show 2 * m + 2 = (N - 2) + 1 by omega]
    exact soq3Rho_succ_top (by omega)
  rw [soq3B_two_eq m (N - 2) (by omega) b hd ⟨m, Nat.lt_succ_self m⟩]
  dsimp only
  rw [h0, h1, htop, ← soq3Omega_def]
  congr 1; ext row col
  fin_cases row <;> fin_cases col <;> exact congrArg Complex.ofReal (by ring)

end TwoByTwoMatrices

/-! ### 3. Explicit $2 \times 2$ Alternant, Inverse, Weight, and Polynomials -/

section TwoByTwoAlternant

/-- Explicit $2 \times 2$ alternant matrix `L(j)`. -/
theorem soq3AlternantL_two_eq (N d j : ℕ) :
    soq3AlternantL 2 N d j =
      Matrix.diagonal ![((soq3Norm N d 0 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ),
          ((soq3Norm N d 1 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)] *
        Matrix.of ![![1, 1],
          ![(((qUltrasphericalPoly N d 1).eval (soq3Point N d (2 * j)) : ℝ) : ℂ),
            (((qUltrasphericalPoly N d 1).eval (soq3Point N d (2 * j + 1)) : ℝ) : ℂ)]] := by
  ext row col
  rw [soq3AlternantL_apply, Matrix.diagonal_mul]
  fin_cases row <;> fin_cases col <;>
    simp [soq3AlternantS_def, qUltrasphericalPoly_def, qUltraspherical_zero, mul_comm]

/-- Repaired $2 \times 2$ inverse alternant matrix `L(j)⁻¹` (`lines 976–983`): inserting the
adjugate `[[-P_1(x_{2j+1}), 1], [P_1(x_{2j}), -1]]` and `diag(h_0^{1/2}, h_1^{1/2})`. -/
theorem soq3AlternantL_two_inv_eq {N d j : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1)
    (hj : 2 * j + 1 ≤ d) :
    (soq3AlternantL 2 N d j)⁻¹ =
      (((1 / (2 * (Real.cos (soq3Omega N * ((2 * j : ℕ) + soq3Beta N d)) -
        Real.cos (soq3Omega N * ((2 * j + 1 : ℕ) + soq3Beta N d)))) : ℝ) : ℂ)) •
        (Matrix.of
            ![![(-(((qUltrasphericalPoly N d 1).eval (soq3Point N d (2 * j + 1)) : ℝ) : ℂ)), 1],
              ![(((qUltrasphericalPoly N d 1).eval (soq3Point N d (2 * j)) : ℝ) : ℂ), -1]] *
          Matrix.diagonal ![((soq3Norm N d 0 ^ (1 / 2 : ℝ) : ℝ) : ℂ),
            ((soq3Norm N d 1 ^ (1 / 2 : ℝ) : ℝ) : ℂ)]) := by
  refine Matrix.inv_eq_right_inv ?_
  have h1d : 1 ≤ d := by omega
  have hdiff_pos : 0 < soq3Point N d (2 * j) - soq3Point N d (2 * j + 1) :=
    sub_pos.mpr (soq3Point_strictAnti hN hdN (a := 2 * j) (b := 2 * j + 1)
      (show 2 * j ≤ d by omega) hj (by omega))
  have hdiff_eq : 2 * (Real.cos (soq3Omega N * ((2 * j : ℕ) + soq3Beta N d)) -
      Real.cos (soq3Omega N * ((2 * j + 1 : ℕ) + soq3Beta N d))) =
      soq3Point N d (2 * j) - soq3Point N d (2 * j + 1) := by
    simp only [soq3Point_def]; ring
  have hdiag : ∀ r : ℕ, r ≤ d →
      soq3Norm N d r ^ (-(1 / 2 : ℝ)) * soq3Norm N d r ^ (1 / 2 : ℝ) = 1 := fun r hr ↦ by
    rw [← Real.rpow_add (soq3Norm_pos hN hdN hr), neg_add_cancel, Real.rpow_zero]
  have hp1 (s : ℕ) : (qUltrasphericalPoly N d 1).eval (soq3Point N d s) = soq3Point N d s := by
    simp [qUltrasphericalPoly_def, qUltraspherical_one]
  let Dinv := Matrix.diagonal ![((soq3Norm N d 0 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ),
    ((soq3Norm N d 1 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)]
  let D := Matrix.diagonal ![((soq3Norm N d 0 ^ (1 / 2 : ℝ) : ℝ) : ℂ),
    ((soq3Norm N d 1 ^ (1 / 2 : ℝ) : ℝ) : ℂ)]
  let M1 := Matrix.of ![![(1 : ℂ), 1],
    ![(((qUltrasphericalPoly N d 1).eval (soq3Point N d (2 * j)) : ℝ) : ℂ),
      (((qUltrasphericalPoly N d 1).eval (soq3Point N d (2 * j + 1)) : ℝ) : ℂ)]]
  let M2 := Matrix.of
    ![![(-(((qUltrasphericalPoly N d 1).eval (soq3Point N d (2 * j + 1)) : ℝ) : ℂ)), 1],
      ![(((qUltrasphericalPoly N d 1).eval (soq3Point N d (2 * j)) : ℝ) : ℂ), -1]]
  have hM12 : M1 * M2 =
      ((soq3Point N d (2 * j) - soq3Point N d (2 * j + 1) : ℝ) : ℂ) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext row col
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases row <;> fin_cases col <;> simp [M1, M2, hp1] <;> ring
  have hDD : Dinv * D = 1 := by
    dsimp only [Dinv, D]
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i
    · change ((soq3Norm N d 0 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((soq3Norm N d 0 ^ (1 / 2 : ℝ) : ℝ) : ℂ) = 1
      rw [← Complex.ofReal_mul, hdiag 0 (by omega), Complex.ofReal_one]
    · change ((soq3Norm N d 1 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((soq3Norm N d 1 ^ (1 / 2 : ℝ) : ℝ) : ℂ) = 1
      rw [← Complex.ofReal_mul, hdiag 1 h1d, Complex.ofReal_one]
  rw [soq3AlternantL_two_eq, hdiff_eq]
  change (Dinv * M1) *
    (((1 / (soq3Point N d (2 * j) - soq3Point N d (2 * j + 1)) : ℝ) : ℂ) • (M2 * D)) = 1
  calc (Dinv * M1) *
        (((1 / (soq3Point N d (2 * j) - soq3Point N d (2 * j + 1)) : ℝ) : ℂ) • (M2 * D))
      = (((1 / (soq3Point N d (2 * j) - soq3Point N d (2 * j + 1)) : ℝ) : ℂ)) •
          (Dinv * (M1 * M2) * D) := by
        rw [Matrix.mul_smul]; congr 1; simp only [Matrix.mul_assoc]
    _ = (((1 / (soq3Point N d (2 * j) - soq3Point N d (2 * j + 1)) : ℝ) : ℂ)) •
          (((soq3Point N d (2 * j) - soq3Point N d (2 * j + 1) : ℝ) : ℂ) • (Dinv * D)) := by
        rw [hM12, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    _ = 1 := by
        rw [hDD, smul_smul, ← Complex.ofReal_mul, one_div_mul_cancel hdiff_pos.ne',
          Complex.ofReal_one, one_smul]

/-- Explicit $2 \times 2$ weight factorization `W(j) = L(j) diag(w_{2j}, w_{2j+1}) L(j)^ᴴ`
(`line 991`). -/
theorem soq3WeightMat_two_eq (m d : ℕ) {N : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1)
    (hd : 2 * (m + 1) = d + 1) (j : Fin (m + 1)) :
    soq3WeightMat 2 m d hN hdN hd j =
      soq3AlternantL 2 N d j.1 *
        Matrix.diagonal ![(soq3Weight N d (2 * j.1) : ℂ), (soq3Weight N d (2 * j.1 + 1) : ℂ)] *
        (soq3AlternantL 2 N d j.1)ᴴ := by
  rw [soq3WeightMat_eq_alternant]; congr 2
  ext row col; fin_cases row <;> fin_cases col <;> simp [diagW_apply]

/-- Explicit $2 \times 2$ polynomial block `R_k(j)` (`lines 998–1003`). -/
theorem soq3AlternantR_two_eq (N d k j : ℕ) :
    soq3AlternantR 2 N d k j = Matrix.of
      ![![((soq3Norm N d (2 * k) ^ (-(1 / 2 : ℝ)) *
            (qUltrasphericalPoly N d (2 * k)).eval (soq3Point N d (2 * j)) : ℝ) : ℂ),
          ((soq3Norm N d (2 * k) ^ (-(1 / 2 : ℝ)) *
            (qUltrasphericalPoly N d (2 * k)).eval (soq3Point N d (2 * j + 1)) : ℝ) : ℂ)],
        ![((soq3Norm N d (2 * k + 1) ^ (-(1 / 2 : ℝ)) *
            (qUltrasphericalPoly N d (2 * k + 1)).eval (soq3Point N d (2 * j)) : ℝ) : ℂ),
          ((soq3Norm N d (2 * k + 1) ^ (-(1 / 2 : ℝ)) *
            (qUltrasphericalPoly N d (2 * k + 1)).eval
              (soq3Point N d (2 * j + 1)) : ℝ) : ℂ)]] := by
  ext row col; fin_cases row <;> fin_cases col <;>
    simp only [soq3AlternantR_apply, soq3AlternantS_def, Matrix.of_apply, add_zero] <;>
    exact congrArg Complex.ofReal (mul_comm _ _)

/-- Explicit $2 \times 2$ alternant evaluation `Π_k(θ_j) = R_k(j) L(j)⁻¹` (`line 997`). -/
theorem soq3Poly_two_eval_eq (m d : ℕ) {N : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1)
    (b : ℝ) (hd : 2 * (m + 1) = d + 1) (k j : Fin (m + 1)) :
    (soq3Poly 2 m d N b hd k.1).eval (soq3Theta 2 m d hN hdN b hd j) =
      soq3AlternantR 2 N d k.1 j.1 * (soq3AlternantL 2 N d j.1)⁻¹ :=
  soq3Poly_eval_eq_alternantR_mul_inv 2 m d hN hdN b hd k j

end TwoByTwoAlternant

end Papers.arxiv_2510_25948
