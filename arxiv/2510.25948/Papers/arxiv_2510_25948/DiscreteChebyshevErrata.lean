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

public import Papers.arxiv_2510_25948.DiscreteChebyshev2x2

/-!
# Errata Counterexamples for §5.1 Discrete Chebyshev MVOPs

Compiling counterexamples on canonical $\mathfrak{so}_q(3)$ and discrete Chebyshev objects for the
printed formulas in Section 5.1 (*A $2\times 2$ discrete Chebyshev type*, `lines 919–1003`) of
Labriet–Morey–Vinet, *Algebraic interpretation of discrete families of matrix valued orthogonal
polynomials* (`arXiv:2510.25948v2`).

## Main declarations
- `soq3LambdaBlock_index_counterexample` (`line 929`): `Λ_k` depends on `k` (`Λ_0 ≠ Λ_1`).
- `soq3H_dual_tridiag_counterexample` (`line 932`): `H^2` on `Φ_0` disagrees with the printed
  `P^2`-coefficient formula at `N = 4, d = 3, m = 1, b = 1`.
- `soq3_chebyshev_AB_counterexample` (`lines 948–957`): at `β = 1` (`N = 5, d = 3, b = 1`),
  `A_k, B_k` differ from the printed matrices and `B_0 ≠ B_1`.
- `soq3AlternantL_inv_counterexample` (`lines 976–983`): the printed `L(j)⁻¹` without adjugation
  and with negative exponents `h_0^{-1/2}, h_1^{-1/2}` fails at `N = 3, d = 1, j = 0`.
- `soq3Poly_orthogonality_range_counterexample` (`line 991`): the upper bound `N` strictly exceeds
  `m` and summing `R_0(j) D(j) R_0(j)^ᴴ` up to `N = 3` gives `(0,0)`-entry `3 ≠ 1`.
- `soq3Poly_diff_eq_counterexample` (`lines 994–996`): the difference equation fails both with
  `P^2`-blocks `A, B` (`b = 1`) and with un-inverted `(e_0, Φ_j)` even at `b = 0` (`N = 5, d = 3`).
-/

@[expose] public section

namespace Papers.arxiv_2510_25948

open Matrix Polynomial
open scoped ComplexConjugate InnerProductSpace Matrix.Module

section DiscreteChebyshevErrata

private lemma matInner_soq3PhiE {n m d N : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1)
    (hd : n * (m + 1) = d + 1) (k l : Fin (m + 1)) :
    matInner (n := n) (soq3PhiE n m d hN hdN hd k) (soq3PhiE n m d hN hdN hd l) =
      if k = l then 1 else 0 := by
  have ho := orthonormal_iff_ite.mp (soq3Phi_orthonormal hN hdN)
  ext r c
  rw [matInner_fun_apply, soq3PhiE_apply, soq3PhiE_apply, ho]
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte, Fin.ext_iff, Nat.add_left_cancel_iff]
    by_cases hrc : r = c
    · subst hrc; simp
    · simp only [Fin.val_ne_of_ne (Ne.symm hrc), ↓reduceIte]
      exact (Matrix.one_apply_ne hrc).symm
  · simp only [hkl, ↓reduceIte, Matrix.zero_apply]
    split_ifs with hidx
    · exfalso
      have hval := congrArg Fin.val hidx
      dsimp at hval
      have hr := r.isLt; have hc := c.isLt
      exact hkl (Fin.ext (by nlinarith))
    · rfl

/-- Counterexample for `line 929` (`Λ_k = diag(λ_{2j}^2, λ_{2j+1}^2)` subscript typo):
at `N = 4, d = 3`, `soq3LambdaBlock 2 4 3 0 ≠ soq3LambdaBlock 2 4 3 1`. -/
theorem soq3LambdaBlock_index_counterexample :
    soq3LambdaBlock 2 4 3 0 ≠ soq3LambdaBlock 2 4 3 1 := by
  intro heq
  have h00 := congr_fun (congr_fun heq 0) 0
  simp only [soq3LambdaBlock_apply, ↓reduceIte, mul_zero, add_zero, mul_one, Fin.val_zero] at h00
  have hre := Complex.ofReal_injective h00
  have hsin := (sin_soq3Omega_pos (N := 4) (by omega)).ne'
  have hlam0 : soq3Lambda 4 3 0 = Real.cos (Real.pi / 8) / Real.sin (soq3Omega 4) := by
    rw [soq3Lambda_def, soq3Omega_def, soq3Beta_def]
    congr 2; push_cast; ring
  have hlam2 : soq3Lambda 4 3 2 = -Real.sin (Real.pi / 8) / Real.sin (soq3Omega 4) := by
    rw [soq3Lambda_def, soq3Omega_def, soq3Beta_def]
    have harg : Real.pi / (4 : ℕ) * (((2 : ℕ) : ℝ) + ((4 - 3 : ℕ) : ℝ) / 2) =
        Real.pi / 8 + Real.pi / 2 := by norm_num; ring
    rw [harg, Real.cos_add_pi_div_two]
  rw [hlam0, hlam2] at hre
  have hsq : Real.cos (Real.pi / 8) ^ 2 - Real.sin (Real.pi / 8) ^ 2 = 0 := by
    have hmul := congrArg (· * Real.sin (soq3Omega 4) ^ 2) hre
    field_simp [hsin] at hmul; linarith
  rw [← Real.cos_two_mul', show 2 * (Real.pi / 8) = Real.pi / 4 by ring,
    Real.cos_pi_div_four] at hsq
  have h2pos : (0 : ℝ) < Real.sqrt 2 := by positivity
  linarith

/-- Erratum counterexample for `line 932`: `H^2` acting on `Φ_j` does not use the `P^2` matrices
`A, B` (since `b ≠ 0`) nor the unshifted `Φ_j` term in `A_{k+1}^* Φ_j`; at `N = 4, d = 3, m = 1,
b = 1, j = 0`, both fail. -/
theorem soq3H_dual_tridiag_counterexample :
    let hN : 2 ≤ 4 := by decide
    let hdN : 3 ≤ 4 - 1 := by decide
    let hd : 2 * (1 + 1) = 3 + 1 := rfl
    let Φ := soq3PhiE 2 1 3 hN hdN hd
    let Hn := soq3Hn 2 4 3
    Hn (Φ 0) ≠ (soq3A 2 1 3 4 1 hd 1)ᴴ • Φ 0 + soq3B 2 1 3 4 1 hd 0 • Φ 0 ∧
    Hn (Φ 0) ≠ (soq3A 2 1 3 4 1 hd 1)ᴴ • Φ 1 + soq3B 2 1 3 4 1 hd 0 • Φ 0 := by
  intro hN hdN hd Φ Hn
  have hactH := (soq3H_pow_action 2 1 3 hN hdN hd).2.2.1 0
  simp only [Fin.val_zero, zero_add, le_refl, ↓reduceDIte, lt_self_iff_false, add_zero] at hactH
  have h1fin : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
  rw [h1fin] at hactH
  have hLHS : matInner (n := 2) (Hn (Φ 0)) (Φ 0) = soq3HB 2 1 3 hN hdN hd 0 := by
    change matInner (n := 2) (soq3Hn 2 4 3 (Φ 0)) (Φ 0) = _
    rw [hactH, add_matInner, smul_matInner, smul_matInner, matInner_soq3PhiE hN hdN hd 1 0,
      matInner_soq3PhiE hN hdN hd 0 0]
    simp
  have hHB10 : soq3HB 2 1 3 hN hdN hd 0 1 0 = 0 := by
    rw [soq3HB_two_eq 1 3 hN hdN hd 0]; rfl
  have hρ1 : 0 < soq3Rho 4 3 1 := soq3Rho_pos hN hdN (by omega) (by omega)
  have hρ2 : 0 < soq3Rho 4 3 2 := soq3Rho_pos hN hdN (by omega) (by omega)
  have hA10 : (soq3A 2 1 3 4 1 hd 1)ᴴ 1 0 = ((2 * 1 * soq3Rho 4 3 2 : ℝ) : ℂ) := by
    rw [soq3A_two_eq 1 3 (by omega) 1 hd (k := 1) le_rfl]
    simp [conjTranspose_apply]
  have hB10 : soq3B 2 1 3 4 1 hd 0 1 0 = ((2 * 1 * soq3Rho 4 3 1 : ℝ) : ℂ) := by
    rw [soq3B_two_eq 1 3 (by omega) 1 hd 0]; rfl
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hm := congrArg (fun v ↦ matInner (n := 2) v (Φ 0)) h
    dsimp only [Hn] at hLHS
    rw [hLHS, add_matInner, smul_matInner, smul_matInner, matInner_soq3PhiE hN hdN hd 0 0] at hm
    simp only [↓reduceIte, mul_one] at hm
    have h10 := congr_fun (congr_fun hm 1) 0
    rw [Matrix.add_apply, hHB10, hA10, hB10, ← Complex.ofReal_add] at h10
    have hreal := Complex.ofReal_injective h10
    linarith
  · have hm := congrArg (fun v ↦ matInner (n := 2) v (Φ 0)) h
    dsimp only [Hn] at hLHS
    rw [hLHS, add_matInner, smul_matInner, smul_matInner, matInner_soq3PhiE hN hdN hd 1 0,
      matInner_soq3PhiE hN hdN hd 0 0] at hm
    simp only [Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, mul_one] at hm
    have h10 := congr_fun (congr_fun hm 1) 0
    rw [hHB10, hB10] at h10
    have hreal := Complex.ofReal_injective h10
    linarith

/-- Erratum counterexample for `lines 948–957`: in the `β = 1` discrete Chebyshev case (`N = 5,
d = 3 = N - 2, m = 1, b = 1`), `A_1` and `B_0, B_1` disagree with the printed `k`-independent
matrices and `B_0 ≠ B_1`. -/
theorem soq3_chebyshev_AB_counterexample :
    let hd : 2 * (1 + 1) = (5 - 2) + 1 := rfl
    soq3A 2 1 (5 - 2) 5 1 hd 1 ≠ Matrix.of ![![1 / 4, -1], ![0, 1 / 4]] ∧
    soq3B 2 1 (5 - 2) 5 1 hd 0 ≠ soq3B 2 1 (5 - 2) 5 1 hd 1 ∧
    soq3B 2 1 (5 - 2) 5 1 hd 0 ≠ Matrix.of ![![1 / 2 + 1, -1], ![-1, 1 / 2 + 1]] ∧
    soq3B 2 1 (5 - 2) 5 1 hd 1 ≠ Matrix.of ![![1 / 2 + 1, -1], ![-1, 1 / 2 + 1]] := by
  intro hd
  have hsin_pos : 0 < Real.sin (soq3Omega 5) := sin_soq3Omega_pos (N := 5) (by omega)
  have h1fin : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
  have hA := soq3A_chebyshev_two_eq 1 (N := 5) (by omega) 1 hd (k := 1) le_rfl
  have hB0 := soq3B_chebyshev_zero_two_eq 1 (N := 5) (by omega) le_rfl 1 hd
  have hB1 := soq3B_chebyshev_top_two_eq 1 (N := 5) (by omega) le_rfl 1 hd
  rw [h1fin] at hB1
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h01 := congr_fun (congr_fun h 0) 1
    rw [hA] at h01
    have hre := Complex.ofReal_injective (by simpa using h01 :
      ((1 / Real.sin (soq3Omega 5) : ℝ) : ℂ) = ((-1 : ℝ) : ℂ))
    have hdiv : 0 < 1 / Real.sin (soq3Omega 5) := by positivity
    linarith
  · have h00 := congr_fun (congr_fun h 0) 0
    rw [hB0, hB1] at h00
    have hre := Complex.ofReal_injective (by simpa using h00 :
      ((1 / (4 * Real.sin (soq3Omega 5) ^ 2) + 1 ^ 2 : ℝ) : ℂ) =
        ((1 / (2 * Real.sin (soq3Omega 5) ^ 2) + 1 ^ 2 : ℝ) : ℂ))
    have hmul := congrArg (· * Real.sin (soq3Omega 5) ^ 2) (by linarith :
      1 / (4 * Real.sin (soq3Omega 5) ^ 2) = 1 / (2 * Real.sin (soq3Omega 5) ^ 2))
    field_simp [hsin_pos.ne'] at hmul; linarith
  · have h01 := congr_fun (congr_fun h 0) 1
    rw [hB0] at h01
    have hre := Complex.ofReal_injective (by simpa using h01 :
      ((1 / Real.sin (soq3Omega 5) : ℝ) : ℂ) = ((-1 : ℝ) : ℂ))
    have hdiv : 0 < 1 / Real.sin (soq3Omega 5) := by positivity
    linarith
  · have h01 := congr_fun (congr_fun h 0) 1
    rw [hB1] at h01
    have hre := Complex.ofReal_injective (by simpa using h01 :
      ((1 / Real.sin (soq3Omega 5) : ℝ) : ℂ) = ((-1 : ℝ) : ℂ))
    have hdiv : 0 < 1 / Real.sin (soq3Omega 5) := by positivity
    linarith

/-- Erratum counterexample for `lines 976–983`: the printed formula for `L(j)⁻¹` uses the
un-adjugated matrix and `h_0^{-1/2}, h_1^{-1/2}`, failing already at `N = 3, d = 1, j = 0`. -/
theorem soq3AlternantL_inv_counterexample :
    let L := soq3AlternantL 2 3 1 0
    let M_paper : Matrix (Fin 2) (Fin 2) ℂ :=
      (((1 / (2 * (Real.cos (soq3Omega 3 * ((0 : ℕ) + soq3Beta 3 1)) -
          Real.cos (soq3Omega 3 * ((1 : ℕ) + soq3Beta 3 1)))) : ℝ) : ℂ)) •
        (Matrix.of ![![1, 1],
            ![(((qUltrasphericalPoly 3 1 1).eval (soq3Point 3 1 0) : ℝ) : ℂ),
              (((qUltrasphericalPoly 3 1 1).eval (soq3Point 3 1 1) : ℝ) : ℂ)]] *
          Matrix.diagonal ![((soq3Norm 3 1 0 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ),
            ((soq3Norm 3 1 1 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)])
    L * M_paper ≠ 1 ∧ L⁻¹ ≠ M_paper := by
  intro L M_paper
  have hβ : soq3Beta 3 1 = 1 := soq3Beta_chebyshev (N := 3) (by omega)
  have hx0 : soq3Point 3 1 0 = 1 := by
    rw [soq3Point_def, soq3Omega_def, hβ]
    norm_num [Real.cos_pi_div_three]
  have hp10 : (qUltrasphericalPoly 3 1 1).eval (soq3Point 3 1 0) = 1 := by
    rw [qUltrasphericalPoly_def, qUltraspherical_one, Polynomial.eval_X, hx0]
  have hden : 2 * (Real.cos (soq3Omega 3 * ((0 : ℕ) + soq3Beta 3 1)) -
      Real.cos (soq3Omega 3 * ((1 : ℕ) + soq3Beta 3 1))) = 2 := by
    rw [soq3Omega_def, hβ, show (Real.pi / (3 : ℕ) * (((1 : ℕ) : ℝ) + 1)) =
      Real.pi - Real.pi / 3 by norm_num; ring, Real.cos_pi_sub]
    norm_num [Real.cos_pi_div_three]
  have hn0 : soq3Norm 3 1 0 = 3 / 2 := soq3Norm_chebyshev (N := 3) (k := 0) le_rfl (by omega)
  have h00_val : (L * M_paper) 0 0 = (2 / 3 : ℂ) := by
    dsimp only [L, M_paper]
    rw [soq3AlternantL_two_eq, hden, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Fin.reduceEq,
      mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, hp10, Complex.ofReal_one]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_mul,
      ← Real.rpow_add (soq3Norm_pos (N := 3) (d := 1) (k := 0) (by omega) (by omega) (by omega)),
      show (-(1 / 2 : ℝ)) + (-(1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one, hn0]
    norm_num
  have hLM : L * M_paper ≠ 1 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0
    rw [h00_val, Matrix.one_apply_eq] at h00; norm_num at h00
  refine ⟨hLM, fun hinv ↦ hLM ?_⟩
  have hLunit : IsUnit L := isUnit_soq3AlternantL 2 0 1 (N := 3) (by omega) (by omega) rfl 0
  rw [← hinv, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hLunit)]

/-- Erratum counterexample for `line 991`: for `2 ≤ N, d ≤ N - 1, 2 * (m + 1) = d + 1`, the
orthogonality upper limit `m` is strictly less than `N`, and at `N = 3, d = 1` summing
`R_0(j) D(j) R_0(j)^ᴴ` over `0 ≤ j ≤ N` yields `(0,0)`-entry `3 ≠ 1`. -/
theorem soq3Poly_orthogonality_range_counterexample :
    (∀ {N d m : ℕ}, 2 ≤ N → d ≤ N - 1 → 2 * (m + 1) = d + 1 → m < N) ∧
    (∑ j ∈ Finset.range (3 + 1),
      soq3AlternantR 2 3 1 0 j * diagW 2 (soq3Weight 3 1) j *
        (soq3AlternantR 2 3 1 0 j)ᴴ) ≠ 1 := by
  refine ⟨fun _ hdN hd ↦ by omega, fun hsum ↦ ?_⟩
  have h00 := congr_fun (congr_fun hsum 0) 0
  rw [Matrix.sum_apply, Matrix.one_apply_eq] at h00
  have hn0 : soq3Norm 3 1 0 = 3 / 2 := soq3Norm_chebyshev (N := 3) (k := 0) le_rfl (by omega)
  have hp0 (s : ℕ) : (qUltrasphericalPoly 3 1 0).eval (soq3Point 3 1 s) = 1 := by
    rw [qUltrasphericalPoly_def, qUltraspherical_zero, Polynomial.eval_one]
  have hterm (j : ℕ) :
      (soq3AlternantR 2 3 1 0 j * diagW 2 (soq3Weight 3 1) j *
          (soq3AlternantR 2 3 1 0 j)ᴴ) 0 0 =
        (((2 / 3 : ℝ) * (soq3Weight 3 1 (2 * j) + soq3Weight 3 1 (2 * j + 1)) : ℝ) : ℂ) := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [soq3AlternantR_apply, diagW_apply, conjTranspose_apply, Fin.isValue,
      Fin.val_zero, Fin.val_one, mul_zero, zero_add, ↓reduceIte, Fin.reduceEq,
      add_zero, soq3AlternantS_def, hp0, one_mul, RCLike.star_def, Complex.conj_ofReal]
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_add]
    refine congrArg Complex.ofReal ?_
    have hsq : soq3Norm 3 1 0 ^ (-(1 / 2 : ℝ)) * soq3Norm 3 1 0 ^ (-(1 / 2 : ℝ)) = 2 / 3 := by
      rw [← Real.rpow_add (soq3Norm_pos (N := 3) (d := 1) (k := 0) (by omega) (by omega)
        (by omega)), show (-(1 / 2 : ℝ)) + (-(1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one, hn0]
      norm_num
    linear_combination (soq3Weight 3 1 (2 * j) + soq3Weight 3 1 (2 * j + 1)) * hsq
  have hw (s : ℕ) : soq3Weight 3 1 s = Real.sin (Real.pi / 3 * ((s : ℝ) + 1)) ^ 2 := by
    simpa [soq3Omega_def] using soq3Weight_chebyshev (N := 3) (by decide) s
  have hw_mod : ∀ s : ℕ, soq3Weight 3 1 (s + 3) = soq3Weight 3 1 s := fun s ↦ by
    rw [hw, hw, show Real.pi / 3 * (((s + 3 : ℕ) : ℝ) + 1) =
      Real.pi / 3 * ((s : ℝ) + 1) + Real.pi by push_cast; ring, Real.sin_add_pi, neg_sq]
  have hw0 : soq3Weight 3 1 0 = 3 / 4 := by
    rw [hw]; simp [Real.sin_pi_div_three, div_pow]; norm_num
  have hw1 : soq3Weight 3 1 1 = 3 / 4 := by
    rw [hw, show Real.pi / 3 * (((1 : ℕ) : ℝ) + 1) = Real.pi - Real.pi / 3 by norm_num; ring,
      Real.sin_pi_sub]; simp [Real.sin_pi_div_three, div_pow]; norm_num
  have hw2 : soq3Weight 3 1 2 = 0 := by
    rw [hw, show Real.pi / 3 * (((2 : ℕ) : ℝ) + 1) = Real.pi by norm_num, Real.sin_pi]
    norm_num
  simp_rw [hterm] at h00
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at h00
  have h3 := hw_mod 0; have h4 := hw_mod 1; have h5 := hw_mod 2
  have h6 := hw_mod 3; have h7 := hw_mod 4
  simp only [← Complex.ofReal_add] at h00
  have hre := Complex.ofReal_injective h00
  linarith

/-- First component of `soq3Poly_diff_eq_counterexample` (`lines 994–996`, `b = 1` at `N = 3`). -/
private lemma soq3Poly_diff_eq_ce_part1 :
    let hd : 2 * (0 + 1) = 1 + 1 := rfl
    let hN : 2 ≤ 3 := by decide
    let hdN : 1 ≤ 3 - 1 := by decide
    let M0 := fun r : Fin 1 ↦ matInner (n := 2) (soq3E 2 0 1 hd 0) (soq3PhiE 2 0 1 hN hdN hd r)
    let P0 := fun r : Fin 1 ↦ (soq3Poly 2 0 1 3 1 hd 0).eval (soq3Theta 2 0 1 hN hdN 1 hd r)
    soq3LambdaBlock 2 3 1 0 * P0 0 ≠
      P0 0 * (M0 0 * soq3B 2 0 1 3 1 hd 0 * M0 0) ∧
    soq3LambdaBlock 2 3 1 0 * P0 0 ≠
      P0 0 * (M0 0 * soq3B 2 0 1 3 1 hd 0 * (M0 0)⁻¹) := by
  intro hd hN hdN M0 P0
  have hp0 : P0 0 = 1 := by simp [P0, soq3Poly_zero]
  have hW1 : soq3WeightMat 2 0 1 hN hdN hd 0 = 1 := by
    have h := soq3Poly_orthogonality 2 0 1 hN hdN 1 hd 0 0
    simpa [Finset.univ_unique, soq3Poly_zero] using h
  have hMM : M0 0 * (M0 0)ᴴ = 1 := by
    let Dsq : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal fun ℓ : Fin 2 ↦ (Real.sqrt (soq3Weight 3 1 (2 * 0 + ℓ.1)) : ℂ)
    have hfac := matInner_soq3E_zero_phiE 2 0 1 hN hdN hd 0
    have hD : Dsq * Dsqᴴ = diagW 2 (soq3Weight 3 1) 0 := by
      ext r c
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases r <;> fin_cases c <;>
        simp only [Dsq, diagW_apply, conjTranspose_apply, Matrix.diagonal_apply, Fin.zero_eta,
          Fin.mk_one, Fin.val_zero, Fin.val_one, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul,
          add_zero, zero_add, RCLike.star_def, Complex.conj_ofReal, map_zero,
          ← Complex.ofReal_mul]
      · exact congrArg Complex.ofReal
          (Real.mul_self_sqrt (soq3Weight_pos hN hdN (by omega : 2 * 0 + 0 ≤ 1)).le)
      · exact congrArg Complex.ofReal
          (Real.mul_self_sqrt (soq3Weight_pos hN hdN (by omega : 2 * 0 + 1 ≤ 1)).le)
    calc M0 0 * (M0 0)ᴴ = (soq3AlternantL 2 3 1 0 * Dsq) * (soq3AlternantL 2 3 1 0 * Dsq)ᴴ := by
          rw [show M0 0 = soq3AlternantL 2 3 1 0 * Dsq from hfac]
      _ = soq3AlternantL 2 3 1 0 * (Dsq * Dsqᴴ) * (soq3AlternantL 2 3 1 0)ᴴ := by
          rw [conjTranspose_mul]; noncomm_ring
      _ = soq3WeightMat 2 0 1 hN hdN hd 0 := by
          rw [hD]; simpa using (soq3WeightMat_eq_alternant 2 0 1 hN hdN hd 0).symm
      _ = 1 := hW1
  have hdetM : Complex.normSq (M0 0).det = 1 := by
    have h := congrArg Matrix.det hMM
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one, Complex.star_def,
      Complex.mul_conj] at h
    exact Complex.ofReal_injective h
  have hdetL : (soq3LambdaBlock 2 3 1 0).det = 1 / 9 := by
    have hβ : soq3Beta 3 1 = 1 := soq3Beta_chebyshev (N := 3) (by omega)
    have hlam0 : soq3Lambda 3 1 0 = 1 / Real.sqrt 3 := by
      rw [soq3Lambda_def, soq3Omega_def, hβ]
      norm_num [Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
    have hlam1 : soq3Lambda 3 1 1 = -1 / Real.sqrt 3 := by
      rw [soq3Lambda_def, soq3Omega_def, hβ, show Real.pi / (3 : ℕ) * (((1 : ℕ) : ℝ) + 1) =
        Real.pi - Real.pi / 3 by norm_num; ring, Real.cos_pi_sub]
      norm_num [Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
    rw [soq3LambdaBlock_def, Matrix.det_diagonal, Fin.prod_univ_two]
    simp only [Fin.val_zero, Fin.val_one, mul_zero, add_zero, hlam0, hlam1]
    rw [← Complex.ofReal_mul, show (1 / 9 : ℂ) = ((1 / 9 : ℝ) : ℂ) by norm_num]
    refine congrArg Complex.ofReal ?_
    rw [div_pow, div_pow, one_pow, neg_sq, Real.sq_sqrt (by norm_num)]; norm_num
  have hdetB : (soq3B 2 0 1 3 1 hd 0).det = 4 / 9 := by
    have hρ1 : soq3Rho 3 1 1 = 1 / Real.sqrt 3 := by
      have h := soq3Rho_chebyshev (N := 3) (k := 1) le_rfl le_rfl le_rfl
      norm_num [Real.sin_pi_div_three] at h; rw [h]; ring
    rw [soq3B_two_eq 0 1 (by omega) 1 hd 0, Matrix.det_fin_two]
    simp only [Fin.val_zero, mul_zero, zero_add, soq3Rho_zero,
      soq3Rho_succ_top (by omega : 1 ≤ 3), hρ1, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    rw [show (4 / 9 : ℂ) = ((4 / 9 : ℝ) : ℂ) by norm_num]
    refine congrArg Complex.ofReal ?_
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [h3]; nlinarith [h3]
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · rw [hp0, mul_one, one_mul] at heq
    have hdet := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ Complex.normSq M.det) heq
    simp only [Matrix.det_mul, Complex.normSq_mul, hdetL, hdetB, hdetM] at hdet
    norm_num [Complex.normSq] at hdet
  · rw [hp0, mul_one, one_mul] at heq
    have hdet := congrArg Matrix.det heq
    have hMunit : IsUnit (M0 0).det := (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_matInner_soq3E_zero_phiE 2 0 1 hN hdN hd 0)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, mul_comm _ (Ring.inverse _),
      ← mul_assoc, Ring.inverse_mul_cancel _ hMunit, one_mul, hdetL, hdetB] at hdet
    norm_num at hdet

private lemma soq3Poly_diff_eq_ce_part2 :
    let hd : 2 * (1 + 1) = 3 + 1 := rfl
    let hN : 2 ≤ 5 := by decide
    let hdN : 3 ≤ 5 - 1 := by decide
    let M0 := fun r : Fin 2 ↦ matInner (n := 2) (soq3E 2 1 3 hd 0) (soq3PhiE 2 1 3 hN hdN hd r)
    let P0 := fun r : Fin 2 ↦ (soq3Poly 2 1 3 5 0 hd 0).eval (soq3Theta 2 1 3 hN hdN 0 hd r)
    soq3LambdaBlock 2 5 3 0 * P0 0 ≠
      P0 1 * (M0 1 * soq3A 2 1 3 5 0 hd 1 * M0 0) +
        P0 0 * (M0 0 * soq3B 2 1 3 5 0 hd 0 * M0 0) := by
  intro hd hN hdN M0 P0 heq
  have hp0 : ∀ r : Fin 2, P0 r = 1 := fun r ↦ by simp [P0, soq3Poly_zero]
  have hdiff := soq3Poly_diff_eq 2 1 3 hN hdN 0 hd 0 0
  dsimp only at hdiff
  simp only [Fin.val_zero, zero_add, le_refl, ↓reduceDIte, lt_self_iff_false, add_zero] at hdiff
  have h1fin : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
  have hHA : soq3HA 2 1 3 hN hdN hd 1 = soq3A 2 1 3 5 0 hd 1 := by
    rw [soq3HA_two_eq 1 3 hN hdN hd le_rfl, soq3A_two_eq 1 3 (by omega) 0 hd le_rfl]; simp
  have hHB : soq3HB 2 1 3 hN hdN hd 0 = soq3B 2 1 3 5 0 hd 0 := by
    rw [soq3HB_two_eq 1 3 hN hdN hd 0, soq3B_two_eq 1 3 (by omega) 0 hd 0]; simp
  rw [h1fin, hHA, hHB] at hdiff
  change soq3LambdaBlock 2 5 3 0 * P0 0 =
    P0 1 * (M0 1 * soq3A 2 1 3 5 0 hd 1 * (M0 0)⁻¹) +
      P0 0 * (M0 0 * soq3B 2 1 3 5 0 hd 0 * (M0 0)⁻¹) at hdiff
  rw [hp0 0, hp0 1, mul_one, one_mul, one_mul] at hdiff heq
  have hM0_unit := isUnit_matInner_soq3E_zero_phiE 2 1 3 hN hdN hd 0
  have hM0_det := (Matrix.isUnit_iff_isUnit_det _).mp hM0_unit
  have hmul_M0 := congrArg (· * M0 0) hdiff
  rw [add_mul, mul_assoc (M0 1 * _), mul_assoc (M0 0 * _), Matrix.nonsing_inv_mul _ hM0_det,
    mul_one, mul_one] at hmul_M0
  have hsq : soq3LambdaBlock 2 5 3 0 * (M0 0 * M0 0) = soq3LambdaBlock 2 5 3 0 := by
    rw [← mul_assoc, hmul_M0, add_mul, ← heq]
  have hω : soq3Omega 5 = Real.pi / 5 := soq3Omega_def 5
  have hβ : soq3Beta 5 3 = 1 := soq3Beta_chebyshev (N := 5) (by omega)
  have hcos1 : 0 < Real.cos (soq3Omega 5) :=
    Real.cos_pos_of_mem_Ioo ⟨by rw [hω]; linarith [Real.pi_pos],
      by rw [hω]; linarith [Real.pi_pos]⟩
  have hcos2 : 0 < Real.cos (2 * soq3Omega 5) :=
    Real.cos_pos_of_mem_Ioo ⟨by rw [hω]; linarith [Real.pi_pos],
      by rw [hω]; linarith [Real.pi_pos]⟩
  have hsin1 : 0 < Real.sin (soq3Omega 5) := sin_soq3Omega_pos (N := 5) (by omega)
  have hsin2 : 0 < Real.sin (2 * soq3Omega 5) := by
    rw [mul_comm]
    exact sin_soq3Omega_mul_pos (N := 5) (t := 2) (by omega) (by norm_num) (by norm_num)
  have hΛ_unit : IsUnit (soq3LambdaBlock 2 5 3 0) := by
    rw [soq3LambdaBlock_def, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, Fin.prod_univ_two]
    refine isUnit_iff_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 ?_))
      (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 ?_)))
    · rw [soq3Lambda_def, hβ]; simp [div_ne_zero hcos1.ne' hsin1.ne']
    · rw [soq3Lambda_def, hβ, show soq3Omega 5 * (((((2 * 0 + (1 : Fin 2).1 : ℕ)) : ℝ) + 1)) =
        2 * soq3Omega 5 by simp; ring]
      exact div_ne_zero hcos2.ne' hsin1.ne'
  have hM_sq_one : M0 0 * M0 0 = 1 := by
    have h := congrArg ((soq3LambdaBlock 2 5 3 0)⁻¹ * ·) hsq
    rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp hΛ_unit), Matrix.one_mul] at h
  have h00_one := congr_fun (congr_fun hM_sq_one 0) 0
  rw [Matrix.one_apply_eq, Matrix.mul_apply, Fin.sum_univ_two] at h00_one
  have hfac := matInner_soq3E_zero_phiE 2 1 3 hN hdN hd 0
  have hm00 : M0 0 0 0 = ((soq3Norm 5 3 0 ^ (-(1 / 2 : ℝ)) *
      Real.sqrt (soq3Weight 5 3 0) : ℝ) : ℂ) := by
    dsimp only [M0]; rw [hfac, Matrix.mul_diagonal, soq3AlternantL_two_eq]
    simp [Complex.ofReal_mul]
  have hm01 : M0 0 0 1 = ((soq3Norm 5 3 0 ^ (-(1 / 2 : ℝ)) *
      Real.sqrt (soq3Weight 5 3 1) : ℝ) : ℂ) := by
    dsimp only [M0]; rw [hfac, Matrix.mul_diagonal, soq3AlternantL_two_eq]
    simp [Complex.ofReal_mul]
  have hm10 : M0 0 1 0 = (((qUltrasphericalPoly 5 3 1).eval (soq3Point 5 3 0) *
      soq3Norm 5 3 1 ^ (-(1 / 2 : ℝ)) * Real.sqrt (soq3Weight 5 3 0) : ℝ) : ℂ) := by
    dsimp only [M0]; rw [hfac, Matrix.mul_diagonal, soq3AlternantL_two_eq]
    simp [Complex.ofReal_mul, mul_comm, mul_assoc]
  have hn0 : soq3Norm 5 3 0 = 5 / 2 := soq3Norm_chebyshev (N := 5) (k := 0) (by omega) (by omega)
  have hn1 : soq3Norm 5 3 1 = 5 / 2 := soq3Norm_chebyshev (N := 5) (k := 1) (by omega) (by omega)
  have hw0 : soq3Weight 5 3 0 = Real.sin (soq3Omega 5) ^ 2 := by
    rw [show (3 : ℕ) = 5 - 2 from rfl, soq3Weight_chebyshev (N := 5) (by omega) 0]; simp
  have hw1 : soq3Weight 5 3 1 = Real.sin (2 * soq3Omega 5) ^ 2 := by
    rw [show (3 : ℕ) = 5 - 2 from rfl, soq3Weight_chebyshev (N := 5) (by omega) 1]
    norm_num; ring_nf
  have hp10 : (qUltrasphericalPoly 5 3 1).eval (soq3Point 5 3 0) =
      2 * Real.cos (soq3Omega 5) := by
    rw [qUltrasphericalPoly_def, qUltraspherical_one, Polynomial.eval_X, soq3Point_def, hβ]
    norm_num
  have hnorm5 : soq3Norm 5 3 0 = 2 * (soq3Weight 5 3 0 + soq3Weight 5 3 1) := by
    rw [soq3Norm_def, Fin.sum_univ_four]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 4) : ℕ) = 3 from rfl, qUltrasphericalPoly_def, qUltraspherical_zero,
      Polynomial.eval_one, one_pow, one_mul]
    have hw2 : soq3Weight 5 3 2 = soq3Weight 5 3 1 := by
      rw [show (3 : ℕ) = 5 - 2 from rfl, soq3Weight_chebyshev (N := 5) (by omega) 2, hw1,
        show soq3Omega 5 * (((2 : ℕ) : ℝ) + 1) = Real.pi - 2 * soq3Omega 5 by
          rw [hω]; push_cast; ring,
        Real.sin_pi_sub]
    have hw3 : soq3Weight 5 3 3 = soq3Weight 5 3 0 := by
      rw [show (3 : ℕ) = 5 - 2 from rfl, soq3Weight_chebyshev (N := 5) (by omega) 3, hw0,
        show soq3Omega 5 * (((3 : ℕ) : ℝ) + 1) = Real.pi - soq3Omega 5 by
          rw [hω]; push_cast; ring,
        Real.sin_pi_sub]
    rw [hw2, hw3]; ring
  have hwsum : soq3Weight 5 3 0 + soq3Weight 5 3 1 = 5 / 4 := by linarith [hn0, hnorm5]
  rw [hm00, hm01, hm10, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    at h00_one
  have hre := Complex.ofReal_injective (h00_one.trans Complex.ofReal_one.symm)
  have hprod1 : soq3Norm 5 3 0 ^ (-(1 / 2 : ℝ)) * Real.sqrt (soq3Weight 5 3 0) *
      (soq3Norm 5 3 0 ^ (-(1 / 2 : ℝ)) * Real.sqrt (soq3Weight 5 3 0)) =
      (2 / 5 : ℝ) * soq3Weight 5 3 0 := by
    have hsq : soq3Norm 5 3 0 ^ (-(1 / 2 : ℝ)) * soq3Norm 5 3 0 ^ (-(1 / 2 : ℝ)) = 2 / 5 := by
      rw [← Real.rpow_add (soq3Norm_pos (N := 5) (d := 3) (k := 0) hN hdN (by omega)),
        show (-(1 / 2 : ℝ)) + (-(1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one, hn0]
      norm_num
    have hws : Real.sqrt (soq3Weight 5 3 0) * Real.sqrt (soq3Weight 5 3 0) = soq3Weight 5 3 0 :=
      Real.mul_self_sqrt (soq3Weight_pos hN hdN (by omega)).le
    calc soq3Norm 5 3 0 ^ (-(1 / 2 : ℝ)) * Real.sqrt (soq3Weight 5 3 0) *
          (soq3Norm 5 3 0 ^ (-(1 / 2 : ℝ)) * Real.sqrt (soq3Weight 5 3 0))
        = (soq3Norm 5 3 0 ^ (-(1 / 2 : ℝ)) * soq3Norm 5 3 0 ^ (-(1 / 2 : ℝ))) *
            (Real.sqrt (soq3Weight 5 3 0) * Real.sqrt (soq3Weight 5 3 0)) := by ring
      _ = (2 / 5 : ℝ) * soq3Weight 5 3 0 := by rw [hsq, hws]
  have hprod2 : soq3Norm 5 3 0 ^ (-(1 / 2 : ℝ)) * Real.sqrt (soq3Weight 5 3 1) *
      ((qUltrasphericalPoly 5 3 1).eval (soq3Point 5 3 0) * soq3Norm 5 3 1 ^ (-(1 / 2 : ℝ)) *
        Real.sqrt (soq3Weight 5 3 0)) = (2 / 5 : ℝ) * soq3Weight 5 3 1 := by
    have hsq : soq3Norm 5 3 0 ^ (-(1 / 2 : ℝ)) * soq3Norm 5 3 1 ^ (-(1 / 2 : ℝ)) = 2 / 5 := by
      rw [hn0, hn1, ← Real.rpow_add (by norm_num : (0 : ℝ) < 5 / 2),
        show (-(1 / 2 : ℝ)) + (-(1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
      norm_num
    have hws : Real.sqrt (soq3Weight 5 3 1) *
        ((qUltrasphericalPoly 5 3 1).eval (soq3Point 5 3 0) * Real.sqrt (soq3Weight 5 3 0)) =
        soq3Weight 5 3 1 := by
      rw [hw1, hw0, Real.sqrt_sq hsin2.le, Real.sqrt_sq hsin1.le, hp10,
        show Real.sin (2 * soq3Omega 5) * (2 * Real.cos (soq3Omega 5) * Real.sin (soq3Omega 5)) =
          Real.sin (2 * soq3Omega 5) * Real.sin (2 * soq3Omega 5) by rw [Real.sin_two_mul]; ring,
        sq]
    calc soq3Norm 5 3 0 ^ (-(1 / 2 : ℝ)) * Real.sqrt (soq3Weight 5 3 1) *
          ((qUltrasphericalPoly 5 3 1).eval (soq3Point 5 3 0) *
            soq3Norm 5 3 1 ^ (-(1 / 2 : ℝ)) * Real.sqrt (soq3Weight 5 3 0))
        = (soq3Norm 5 3 0 ^ (-(1 / 2 : ℝ)) * soq3Norm 5 3 1 ^ (-(1 / 2 : ℝ))) *
            (Real.sqrt (soq3Weight 5 3 1) * ((qUltrasphericalPoly 5 3 1).eval (soq3Point 5 3 0) *
              Real.sqrt (soq3Weight 5 3 0))) := by ring
      _ = (2 / 5 : ℝ) * soq3Weight 5 3 1 := by rw [hsq, hws]
  rw [hprod1, hprod2] at hre
  linarith [hwsum]

/-- Erratum counterexample for the difference equation (`lines 994–996`):
1. At `N = 3, d = 1, m = 0, b = 1, k = 0, j = 0`, using `B_0` (with `b = 1` instead of `B^{(H)}_0`)
   fails both with un-inverted `M_0(0)` and with `(M_0(0))⁻¹`.
2. Even at `b = 0` (`A = A^{(H)}, B = B^{(H)}`), the un-inverted right factor `M_0(0)` fails at
   `N = 5, d = 3, m = 1, k = 0, j = 0`. -/
theorem soq3Poly_diff_eq_counterexample :
    (let hd : 2 * (0 + 1) = 1 + 1 := rfl
     let hN : 2 ≤ 3 := by decide
     let hdN : 1 ≤ 3 - 1 := by decide
     let M0 := fun r : Fin 1 ↦ matInner (n := 2) (soq3E 2 0 1 hd 0) (soq3PhiE 2 0 1 hN hdN hd r)
     let P0 := fun r : Fin 1 ↦ (soq3Poly 2 0 1 3 1 hd 0).eval (soq3Theta 2 0 1 hN hdN 1 hd r)
     soq3LambdaBlock 2 3 1 0 * P0 0 ≠
       P0 0 * (M0 0 * soq3B 2 0 1 3 1 hd 0 * M0 0) ∧
     soq3LambdaBlock 2 3 1 0 * P0 0 ≠
       P0 0 * (M0 0 * soq3B 2 0 1 3 1 hd 0 * (M0 0)⁻¹)) ∧
    (let hd : 2 * (1 + 1) = 3 + 1 := rfl
     let hN : 2 ≤ 5 := by decide
     let hdN : 3 ≤ 5 - 1 := by decide
     let M0 := fun r : Fin 2 ↦ matInner (n := 2) (soq3E 2 1 3 hd 0) (soq3PhiE 2 1 3 hN hdN hd r)
     let P0 := fun r : Fin 2 ↦ (soq3Poly 2 1 3 5 0 hd 0).eval (soq3Theta 2 1 3 hN hdN 0 hd r)
     soq3LambdaBlock 2 5 3 0 * P0 0 ≠
       P0 1 * (M0 1 * soq3A 2 1 3 5 0 hd 1 * M0 0) +
         P0 0 * (M0 0 * soq3B 2 1 3 5 0 hd 0 * M0 0)) :=
  ⟨soq3Poly_diff_eq_ce_part1, soq3Poly_diff_eq_ce_part2⟩

end DiscreteChebyshevErrata

end Papers.arxiv_2510_25948
