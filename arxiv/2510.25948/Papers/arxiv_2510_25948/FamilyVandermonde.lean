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

public import Papers.arxiv_2510_25948.BlockVandermonde
public import Papers.arxiv_2510_25948.DiscreteChebyshevMatrix
public import Papers.arxiv_2510_25948.KrawtchoukSecond2x2
public import Papers.arxiv_2510_25948.MeixnerMatrix

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Family-Level Block Vandermonde Conditions and Section 4.2 Counterexample

Verification of the block Vandermonde condition (`Definition \ref{def:vandermonde}`) across the
explicit MVOP families of Labriet–Morey–Vinet, *Algebraic interpretation of discrete families of
matrix valued orthogonal polynomials* (`arXiv:2510.25948v2`, `MVOP_algebrav4.tex`), under standard
Lean axioms:

1. **Section 4.1 (`lines 558–565, 714–737`)**: spectral conjugation
   `krawtchoukTheta_eq_alternantL_conj` and full block Vandermonde invertibility for the
   $n \times n$ Krawtchouk family (`krawtchoukTheta_blockVandermonde_isUnit`,
   `krawtchoukTheta_satisfiesBlockVandermonde`).
2. **Section 5 (`lines 558–565, 920–990`)**: full block Vandermonde invertibility for the
   $n \times n$ discrete Chebyshev / $q$-ultraspherical family (`soq3Theta_blockVandermonde_isUnit`,
   `soq3Theta_satisfiesBlockVandermonde`).
3. **Section 4.2 (`lines 826–843`)**: finiteness of singular parameters
   `krawtchoukSecondL_finite_singular_p`, unconditional top-level block Vandermonde invertibility
   `krawtchoukSecond_topBlockVandermonde_isUnit`, a concrete Case-2 refutation
   `krawtchoukSecond_vandermonde_counterexample` of the full Vandermonde claim at `lines 841–843`
   (where `N = 2`, `t = (27 + 3√41)/4`, every `L(j)` and `V(θ_0, θ_1, θ_2)` are invertible yet
   `V(θ_0, θ_1)` is singular), and a positive witness
   `krawtchoukSecond_vandermonde_pi_div_two_holds` at `N = 2, a = π / 2`.
4. **Section 6 (`lines 558–565, 1054–1077`)**: full block Vandermonde invertibility for the
   $n \times n$ Meixner family (`meixnerTheta_blockVandermonde_isUnit`,
   `meixnerTheta_satisfiesBlockVandermonde`).
-/

@[expose] public section

namespace Papers.arxiv_2510_25948

open Matrix Polynomial
open scoped ComplexConjugate InnerProductSpace Matrix.Module

/-! ### 1. Section 4.1: $n \times n$ Krawtchouk Block Vandermonde Condition -/

section KrawtchoukVandermonde

private noncomputable def krawtchoukRowPolyC (m : ℕ) (a : ℝ) (i : ℕ) : Polynomial ℂ :=
  ∑ r ∈ Finset.range (i + 1),
    Polynomial.C (((Real.sqrt (krawtchoukNorm m (krawtchoukPParam a) i))⁻¹ *
      ((-1 : ℝ) ^ r * (i.choose r : ℝ)) /
      ((m.choose r : ℝ) * (krawtchoukPParam a) ^ r * (Nat.factorial r : ℝ)) : ℝ) : ℂ) *
      descPochhammer ℂ r

private lemma krawtchoukRowPolyC_eval_nat (m : ℕ) (a : ℝ) (i x : ℕ) (hi : i ≤ m) :
    (krawtchoukRowPolyC m a i).eval (x : ℂ) = (krawtchoukKNormalized m a i x : ℂ) := by
  have hev : ∀ k : ℕ, (descPochhammer ℂ k).eval (x : ℂ) =
      Complex.ofReal ((descPochhammer ℝ k).eval (x : ℝ)) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_right, eval_mul, eval_sub, eval_X, eval_natCast, ih,
        descPochhammer_succ_right, eval_mul, eval_sub, eval_X, eval_natCast]
      simp [Complex.ofReal_sub, Complex.ofReal_mul]
  rw [krawtchoukRowPolyC, eval_finsetSum, krawtchoukKNormalized_def,
    scalarKrawtchoukPoly_eq_sum _ hi, Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [eval_mul, eval_C, Nat.cast_choose_eq_descPochhammer_div ℝ x r, hev]
  have hrf : (Nat.factorial r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  push_cast; field_simp

private lemma krawtchoukRowPolyC_natDegree_le (m : ℕ) (a : ℝ) (i : ℕ) :
    (krawtchoukRowPolyC m a i).natDegree ≤ i := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_
  rw [krawtchoukRowPolyC, ← Polynomial.lcoeff_apply, map_sum]
  refine Finset.sum_eq_zero fun r hr ↦ Polynomial.coeff_eq_zero_of_natDegree_lt
    ((Polynomial.natDegree_C_mul_le _ _).trans_lt ?_)
  simpa [descPochhammer_natDegree] using
    Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hN

private lemma krawtchoukRowPolyC_coeff_self (m : ℕ) (a : ℝ) (i : ℕ) :
    (krawtchoukRowPolyC m a i).coeff i =
      (((Real.sqrt (krawtchoukNorm m (krawtchoukPParam a) i))⁻¹ * ((-1 : ℝ) ^ i) /
        ((m.choose i : ℝ) * (krawtchoukPParam a) ^ i * (Nat.factorial i : ℝ)) : ℝ) : ℂ) := by
  rw [krawtchoukRowPolyC, ← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single i]
  · have hdesc : (descPochhammer ℂ i).coeff i = 1 := by
      simpa [descPochhammer_natDegree] using (monic_descPochhammer ℂ i).coeff_natDegree
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, hdesc, mul_one, Nat.choose_self,
      Nat.cast_one, mul_one]
  · intro r hr hri
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_C_mul_le _ _).trans_lt
      (by simpa [descPochhammer_natDegree] using
        lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hri))
  · intro hi; exact absurd (Finset.mem_range.mpr (lt_add_one i)) hi

private lemma krawtchoukRowPolyC_deg_and_lead {m i : ℕ} {a : ℝ} (ha0 : 0 < a) (haπ : a < Real.pi)
    (hi : i ≤ m) :
    (krawtchoukRowPolyC m a i).natDegree = i ∧ (krawtchoukRowPolyC m a i).leadingCoeff ≠ 0 := by
  have hp0 := krawtchoukPParam_pos ha0 haπ
  have hp1 := krawtchoukPParam_lt_one ha0 haπ
  have hc : (krawtchoukRowPolyC m a i).coeff i ≠ 0 := by
    rw [krawtchoukRowPolyC_coeff_self]
    exact Complex.ofReal_ne_zero.mpr (div_ne_zero
      (mul_ne_zero (inv_ne_zero (Real.sqrt_ne_zero'.mpr (krawtchoukNorm_pos hp0 hp1 hi)))
        (pow_ne_zero i (by norm_num)))
      (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos hi).ne')
        (pow_ne_zero i hp0.ne')) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))))
  have hdeg : (krawtchoukRowPolyC m a i).natDegree = i :=
    le_antisymm (krawtchoukRowPolyC_natDegree_le m a i) (Polynomial.le_natDegree_of_ne_zero hc)
  exact ⟨hdeg, by rw [Polynomial.leadingCoeff, hdeg]; exact hc⟩

private lemma linear_poly_deg_and_lead (c d : ℂ) (hd : d ≠ 0) :
    (Polynomial.C c + Polynomial.C d * Polynomial.X).natDegree = 1 ∧
      (Polynomial.C c + Polynomial.C d * Polynomial.X).leadingCoeff = d := by
  have h1 : (Polynomial.C c + Polynomial.C d * Polynomial.X).coeff 1 = d := by
    simp [Polynomial.coeff_C]
  have hle : (Polynomial.C c + Polynomial.C d * Polynomial.X).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hdeg : (Polynomial.C c + Polynomial.C d * Polynomial.X).natDegree = 1 :=
    le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by rw [h1]; exact hd))
  exact ⟨hdeg, by rw [Polynomial.leadingCoeff, hdeg, h1]⟩

private lemma comp_linear_deg_and_lead (P : Polynomial ℂ) (c d : ℂ) (hd : d ≠ 0)
    (hP : P.leadingCoeff ≠ 0) :
    (P.comp (Polynomial.C c + Polynomial.C d * Polynomial.X)).natDegree = P.natDegree ∧
      (P.comp (Polynomial.C c + Polynomial.C d * Polynomial.X)).leadingCoeff ≠ 0 := by
  obtain ⟨hdegL, hleadL⟩ := linear_poly_deg_and_lead c d hd
  refine ⟨?_, ?_⟩
  · rw [Polynomial.natDegree_comp, hdegL, mul_one]
  · rw [Polynomial.leadingCoeff_comp (by rw [hdegL]; exact Nat.one_ne_zero), hleadL]
    exact mul_ne_zero hP (pow_ne_zero _ hd)

private noncomputable def krawtchoukScaledPoly (m : ℕ) (a : ℝ) (i : ℕ) : Polynomial ℂ :=
  (krawtchoukRowPolyC m a i).comp (Polynomial.C ((m : ℂ) / 2) + Polynomial.C (-(1 / 2 : ℂ)) * X)

/-- Spectral simplification `θ_j = L(j) α_j L(j)⁻¹` for the $n \times n$ Krawtchouk family
(`MVOP_algebrav4.tex`, `line 715`). -/
theorem krawtchoukTheta_eq_alternantL_conj (n N : ℕ) [NeZero n] (a : ℝ) (ha0 : 0 < a)
    (haπ : a < Real.pi) (j : Fin (N + 1)) :
    krawtchoukTheta n N a ha0 haπ j =
      krawtchoukAlternantL n N a j.1 * krawtchoukAlpha n N j *
        (krawtchoukAlternantL n N a j.1)⁻¹ := by
  let m := n * N + n - 1
  let p := krawtchoukPParam a
  let L := krawtchoukAlternantL n N a j.1
  have hp0 := krawtchoukPParam_pos ha0 haπ
  have hp1 := krawtchoukPParam_lt_one ha0 haπ
  let Dsq : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal fun ℓ : Fin n ↦ (Real.sqrt (krawtchoukWeight m p (n * j.1 + ℓ.1)) : ℂ)
  have hDsq : IsUnit Dsq := (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr <| Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦
      Complex.ofReal_ne_zero.mpr <| Real.sqrt_ne_zero'.mpr <| krawtchoukWeight_pos hp0 hp1 <| by
        have hlt : n * j.1 + ℓ.1 < n * (N + 1) := by nlinarith [j.2, ℓ.2]
        have := krawtchoukDim_succ n N; omega
  have hfac : matInner (n := n) (krawtchoukBlockE n N 0) (krawtchoukBlockPhi n N a ha0 haπ j) =
      L * Dsq := (krawtchoukAlternant_factorization n N a ha0 haπ).1 j
  have hαh : (krawtchoukAlpha n N j)ᴴ = krawtchoukAlpha n N j := by
    ext r c; by_cases hrc : r = c
    · subst hrc; simp [krawtchoukAlpha_def, conjTranspose_apply]
    · simp [krawtchoukAlpha_def, hrc, Ne.symm hrc]
  have hcomm : Dsq * krawtchoukAlpha n N j = krawtchoukAlpha n N j * Dsq := by
    ext r c; by_cases hrc : r = c <;> simp [Dsq, krawtchoukAlpha_def, hrc, mul_comm]
  have hL : IsUnit L := krawtchoukAlternantL_isUnit n N a ha0 haπ j.1
  change matInner (n := n) (krawtchoukBlockE n N 0) (krawtchoukBlockPhi n N a ha0 haπ j) *
      (krawtchoukAlpha n N j)ᴴ *
      Ring.inverse (matInner (n := n) (krawtchoukBlockE n N 0)
        (krawtchoukBlockPhi n N a ha0 haπ j)) = _
  rw [hfac, hαh, Ring.inverse_mul (Or.inl hL), Matrix.nonsing_inv_eq_ringInverse]
  change L * Dsq * krawtchoukAlpha n N j * (Ring.inverse Dsq * Ring.inverse L) = _
  calc L * Dsq * krawtchoukAlpha n N j * (Ring.inverse Dsq * Ring.inverse L)
      = L * (Dsq * krawtchoukAlpha n N j) * Ring.inverse Dsq * Ring.inverse L := by noncomm_ring
    _ = L * (krawtchoukAlpha n N j * Dsq) * Ring.inverse Dsq * Ring.inverse L := by rw [hcomm]
    _ = L * krawtchoukAlpha n N j * (Dsq * Ring.inverse Dsq) * Ring.inverse L := by noncomm_ring
    _ = L * krawtchoukAlpha n N j * Ring.inverse L := by
      rw [Ring.mul_inverse_cancel _ hDsq, mul_one]

/-- Block Vandermonde invertibility for all `k ≤ N` in the $n \times n$ Krawtchouk family
(`MVOP_algebrav4.tex`, `lines 558–565, 714–737`). -/
theorem krawtchoukTheta_blockVandermonde_isUnit (n N : ℕ) [NeZero n] (a : ℝ) (ha0 : 0 < a)
    (haπ : a < Real.pi) :
    ∀ k ≤ N, IsUnit (blockVandermonde
      (fun j ↦ if hj : j ≤ N then krawtchoukTheta n N a ha0 haπ ⟨j, Nat.lt_succ_of_le hj⟩ else 0)
      k) := by
  let m := n * N + n - 1
  let p : ℕ → Polynomial ℂ := fun i ↦ krawtchoukScaledPoly m a i
  let μ : ℕ → ℂ := fun s ↦ (m : ℂ) - 2 * (s : ℂ)
  have hm_lt : ∀ i < n, i ≤ m := fun i hi ↦ by
    have := krawtchoukDim_succ n N; nlinarith
  have hdeg : ∀ i < n, (p i).natDegree = i := fun i hi ↦ by
    obtain ⟨hd, hl⟩ := krawtchoukRowPolyC_deg_and_lead ha0 haπ (hm_lt i hi)
    have hc := (comp_linear_deg_and_lead (krawtchoukRowPolyC m a i) ((m : ℂ) / 2)
      (-(1 / 2 : ℂ)) (by norm_num) hl).1
    simpa [p, krawtchoukScaledPoly, hd] using hc
  have hlead : ∀ i < n, (p i).leadingCoeff ≠ 0 := fun i hi ↦ by
    obtain ⟨_, hl⟩ := krawtchoukRowPolyC_deg_and_lead ha0 haπ (hm_lt i hi)
    exact (comp_linear_deg_and_lead (krawtchoukRowPolyC m a i) ((m : ℂ) / 2)
      (-(1 / 2 : ℂ)) (by norm_num) hl).2
  have hμ : ∀ u v : Fin (n * (N + 1)), u ≠ v → μ u.1 ≠ μ v.1 := by
    intro u v huv heq
    have h2 : (2 : ℂ) * (u.1 : ℂ) = 2 * (v.1 : ℂ) := by
      dsimp only [μ] at heq; linear_combination -heq
    have hc : (u.1 : ℂ) = (v.1 : ℂ) := mul_left_cancel₀ (by norm_num) h2
    exact huv (Fin.ext (Nat.cast_injective hc))
  have hV := alternant_blockVandermonde_isUnit (n := n) (N := N) p hdeg hlead μ hμ
  intro k hk
  have hcongr : blockVandermonde
      (fun j ↦ if hj : j ≤ N then krawtchoukTheta n N a ha0 haπ ⟨j, Nat.lt_succ_of_le hj⟩ else 0)
      k = blockVandermonde (fun j ↦
        alternantL n (fun i s ↦ (p i).eval (μ s)) j *
          (Matrix.diagonal fun i : Fin n ↦ μ (n * j + i.1) ^ n) *
          (alternantL n (fun i s ↦ (p i).eval (μ s)) j)⁻¹) k := by
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    have hcN : c1.1 ≤ N := by omega
    simp only [blockVandermonde_apply, hcN, ↓reduceDIte]
    have hL : krawtchoukAlternantL n N a c1.1 =
        alternantL n (fun i s ↦ (p i).eval (μ s)) c1.1 := by
      ext i ℓ
      simp only [krawtchoukAlternantL_apply, alternantL_apply, p, krawtchoukScaledPoly,
        Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X, μ]
      rw [show (m : ℂ) / 2 + -(1 / 2 : ℂ) * ((m : ℂ) - 2 * ((n * c1.1 + ℓ.1 : ℕ) : ℂ)) =
          ((n * c1.1 + ℓ.1 : ℕ) : ℂ) by ring]
      exact (krawtchoukRowPolyC_eval_nat m a i.1 (n * c1.1 + ℓ.1) (hm_lt i.1 i.2)).symm
    have hα : krawtchoukAlpha n N ⟨c1.1, Nat.lt_succ_of_le hcN⟩ =
        Matrix.diagonal fun i : Fin n ↦ μ (n * c1.1 + i.1) ^ n := by
      ext i ℓ; by_cases h : i = ℓ <;> simp [krawtchoukAlpha_def, μ, m, h]
    rw [krawtchoukTheta_eq_alternantL_conj, hL, hα]
  rw [hcongr]
  exact hV k hk

/-- The $n \times n$ Krawtchouk spectral arguments `(θ_j)` satisfy `SatisfiesBlockVandermonde`
up to `N` (`MVOP_algebrav4.tex`, `lines 558–565, 714–737`). -/
theorem krawtchoukTheta_satisfiesBlockVandermonde (n N : ℕ) [NeZero n] (a : ℝ) (ha0 : 0 < a)
    (haπ : a < Real.pi) :
    SatisfiesBlockVandermonde N
      (fun j ↦ if hj : j ≤ N then krawtchoukTheta n N a ha0 haπ ⟨j, Nat.lt_succ_of_le hj⟩
        else 0) :=
  fun k _ hk ↦ krawtchoukTheta_blockVandermonde_isUnit n N a ha0 haπ k hk

end KrawtchoukVandermonde

/-! ### 2. Section 5: Discrete Chebyshev / $q$-Ultraspherical Block Vandermonde Condition -/

section Soq3Vandermonde

/-- Block Vandermonde invertibility for all `k ≤ m` in the $n \times n$ discrete Chebyshev /
$q$-ultraspherical family (`MVOP_algebrav4.tex`, `lines 558–565, 920–990`). -/
theorem soq3Theta_blockVandermonde_isUnit (n m d : ℕ) {N : ℕ} (hN : 2 ≤ N)
    (hdN : d ≤ N - 1) (b : ℝ) (hd : n * (m + 1) = d + 1) :
    ∀ k ≤ m, IsUnit (blockVandermonde
      (fun j ↦ if hj : j ≤ m then soq3Theta n m d hN hdN b hd ⟨j, Nat.lt_succ_of_le hj⟩ else 0)
      k) := by
  let c : ℂ := ((2 * Real.sin (soq3Omega N) : ℝ) : ℂ)
  have hc0 : c ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero (sin_soq3Omega_pos hN).ne')
  let lin : Polynomial ℂ := Polynomial.C (-c * (b : ℂ)) + Polynomial.C c * Polynomial.X
  let p : ℕ → Polynomial ℂ := fun i ↦
    Polynomial.C ((soq3Norm N d i ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ((qUltrasphericalPoly N d i).map Complex.ofRealHom).comp lin
  let μ : ℕ → ℂ := fun s ↦ ((soq3Lambda N d s + b : ℝ) : ℂ)
  have hscale : ∀ i < n, ((soq3Norm N d i ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) ≠ 0 := fun i hi ↦ by
    have hid : i ≤ d := by
      have : i < n * (m + 1) := lt_of_lt_of_le hi (Nat.le_mul_of_pos_right n (Nat.succ_pos m))
      omega
    exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (soq3Norm_pos hN hdN hid) _).ne'
  have hQ_deg : ∀ i, ((qUltrasphericalPoly N d i).map Complex.ofRealHom).natDegree = i := fun i ↦ by
    rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective,
      qUltrasphericalPoly_def, qUltraspherical_natDegree]
  have hQ_lead : ∀ i, ((qUltrasphericalPoly N d i).map Complex.ofRealHom).leadingCoeff ≠ 0 :=
    fun i ↦ by
      rw [Polynomial.leadingCoeff_map_of_injective Complex.ofReal_injective,
        qUltrasphericalPoly_def, (qUltraspherical_monic _ _ i).leadingCoeff, map_one]
      exact one_ne_zero
  have hdeg : ∀ i < n, (p i).natDegree = i := fun i hi ↦ by
    obtain ⟨hdL, _⟩ := comp_linear_deg_and_lead ((qUltrasphericalPoly N d i).map Complex.ofRealHom)
      (-c * (b : ℂ)) c hc0 (hQ_lead i)
    rw [show p i = Polynomial.C ((soq3Norm N d i ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ((qUltrasphericalPoly N d i).map Complex.ofRealHom).comp lin from rfl,
      Polynomial.natDegree_C_mul (hscale i hi), hdL, hQ_deg]
  have hlead : ∀ i < n, (p i).leadingCoeff ≠ 0 := fun i hi ↦ by
    obtain ⟨_, hlL⟩ := comp_linear_deg_and_lead ((qUltrasphericalPoly N d i).map Complex.ofRealHom)
      (-c * (b : ℂ)) c hc0 (hQ_lead i)
    rw [show p i = Polynomial.C ((soq3Norm N d i ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ((qUltrasphericalPoly N d i).map Complex.ofRealHom).comp lin from rfl,
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact mul_ne_zero (hscale i hi) hlL
  have hμ : ∀ u v : Fin (n * (m + 1)), u ≠ v → μ u.1 ≠ μ v.1 := by
    intro u v huv heq
    have hlam : soq3Lambda N d u.1 = soq3Lambda N d v.1 := by
      have hr := Complex.ofReal_injective heq
      linarith
    have hpt : soq3Point N d u.1 = soq3Point N d v.1 := by
      rw [soq3Point_eq_mul_lambda hN, soq3Point_eq_mul_lambda hN, hlam]
    have hu : u.1 ≤ d := by omega
    have hv : v.1 ≤ d := by omega
    rcases lt_trichotomy u.1 v.1 with h | h | h
    · exact (soq3Point_strictAnti hN hdN hu hv h).ne hpt.symm
    · exact huv (Fin.ext h)
    · exact (soq3Point_strictAnti hN hdN hv hu h).ne hpt
  have hV := alternant_blockVandermonde_isUnit (n := n) (N := m) p hdeg hlead μ hμ
  intro k hk
  have hcongr : blockVandermonde
      (fun j ↦ if hj : j ≤ m then soq3Theta n m d hN hdN b hd ⟨j, Nat.lt_succ_of_le hj⟩ else 0) k =
      blockVandermonde (fun j ↦
        alternantL n (fun i s ↦ (p i).eval (μ s)) j *
          (Matrix.diagonal fun i : Fin n ↦ μ (n * j + i.1) ^ n) *
          (alternantL n (fun i s ↦ (p i).eval (μ s)) j)⁻¹) k := by
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    have hcm : c1.1 ≤ m := by omega
    simp only [blockVandermonde_apply, hcm, ↓reduceDIte]
    have hL : soq3AlternantL n N d c1.1 = alternantL n (fun i s ↦ (p i).eval (μ s)) c1.1 := by
      ext i ℓ
      simp only [soq3AlternantL_apply, alternantL_apply, p, lin, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, μ, c]
      have harg : -((2 * Real.sin (soq3Omega N) : ℝ) : ℂ) * (b : ℂ) +
          ((2 * Real.sin (soq3Omega N) : ℝ) : ℂ) * ((soq3Lambda N d (n * c1.1 + ℓ.1) + b : ℝ) : ℂ) =
          (soq3Point N d (n * c1.1 + ℓ.1) : ℂ) := by
        rw [soq3Point_eq_mul_lambda hN]
        push_cast; ring
      rw [harg, Polynomial.eval_map]
      change soq3AlternantS N d i.1 (n * c1.1 + ℓ.1) = _ *
        (qUltrasphericalPoly N d i.1).eval₂ Complex.ofRealHom
          (Complex.ofRealHom (soq3Point N d (n * c1.1 + ℓ.1)))
      rw [Polynomial.eval₂_hom, Complex.ofRealHom_eq_coe, ← Complex.ofReal_mul,
        soq3AlternantS_def, mul_comm]
    have hα : soq3MuBlock n N d b c1.1 =
        Matrix.diagonal fun i : Fin n ↦ μ (n * c1.1 + i.1) ^ n := by
      change Matrix.diagonal _ = _
      congr 1; ext i; exact Complex.ofReal_pow _ n
    rw [soq3Theta_eq_alternantL_conj, hL, hα]
  rw [hcongr]
  exact hV k hk

/-- The $n \times n$ discrete Chebyshev / $q$-ultraspherical spectral arguments `(θ_j)` satisfy
`SatisfiesBlockVandermonde` up to `m` (`MVOP_algebrav4.tex`, `lines 558–565, 920–990`). -/
theorem soq3Theta_satisfiesBlockVandermonde (n m d : ℕ) {N : ℕ} (hN : 2 ≤ N)
    (hdN : d ≤ N - 1) (b : ℝ) (hd : n * (m + 1) = d + 1) :
    SatisfiesBlockVandermonde m
      (fun j ↦ if hj : j ≤ m then soq3Theta n m d hN hdN b hd ⟨j, Nat.lt_succ_of_le hj⟩
        else 0) :=
  fun k _ hk ↦ soq3Theta_blockVandermonde_isUnit n m d hN hdN b hd k hk

end Soq3Vandermonde

/-! ### 3. Section 4.2: Second $2 \times 2$ Krawtchouk Vandermonde Analysis & Disproof -/

section SecondKrawtchoukVandermonde

/-- Finiteness of singular parameters (`MVOP_algebrav4.tex`, `lines 826–834`): for every `N`,
there is a finite set `S : Finset ℝ` such that whenever `krawtchoukPParam a ∉ S` (`0 < a < π`),
every alternant `L₂(j)` and `(f_0, Φ'_j)` (`j : Fin (N + 1)`) is invertible. -/
theorem krawtchoukSecondL_finite_singular_p (N : ℕ) :
    ∃ S : Finset ℝ, ∀ (a : ℝ) (ha0 : 0 < a) (haπ : a < Real.pi),
      krawtchoukPParam a ∉ S → ∀ j : Fin (N + 1),
        IsUnit (krawtchoukSecondL N a j.1) ∧
          IsUnit (matInner (n := 2) (krawtchoukSecondF N 0)
            (krawtchoukSecondPhi N a ha0 haπ j)) := by
  classical
  refine ⟨Finset.univ.biUnion fun j : Fin (N + 1) ↦
    (krawtchoukSecondDetPoly N j.1).roots.toFinset.image (1 / ·), ?_⟩
  intro a ha0 haπ hpS j
  have hp0 : krawtchoukPParam a ≠ 0 := (krawtchoukPParam_pos ha0 haπ).ne'
  have hdiff : scalarKrawtchoukPoly (N + 1) (j.1 + N + 1) (krawtchoukPParam a) (2 * N + 1) ≠
      scalarKrawtchoukPoly (N + 1) j.1 (krawtchoukPParam a) (2 * N + 1) := by
    intro heq
    have hroot : (krawtchoukSecondDetPoly N j.1).eval (1 / krawtchoukPParam a) = 0 := by
      rw [krawtchoukSecondDetPoly_eval N j.1 hp0, heq, sub_self]
    have hmem : 1 / krawtchoukPParam a ∈ (krawtchoukSecondDetPoly N j.1).roots.toFinset :=
      Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots (krawtchoukSecondDetPoly_natDegree N j.1).2).mpr hroot)
    refine hpS (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image.mpr
      ⟨1 / krawtchoukPParam a, hmem, by field_simp [hp0]⟩⟩)
  have hiff := (krawtchoukSecond_alternant_factorization N a ha0 haπ).2.2.2.2 j
  exact ⟨hiff.1.mpr hdiff, hiff.2.mpr hdiff⟩

private lemma second_conj_pow_eq (L α : Matrix (Fin 2) (Fin 2) ℂ) (hL : IsUnit L) (r : ℕ) :
    (L * α * L⁻¹) ^ r = L * α ^ r * L⁻¹ := by
  have hLinv : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul L ((Matrix.isUnit_iff_isUnit_det _).mp hL)
  have hLmul : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L ((Matrix.isUnit_iff_isUnit_det _).mp hL)
  induction r with
  | zero => simp [hLmul]
  | succ m ih =>
    rw [pow_succ, ih, pow_succ]
    calc L * α ^ m * L⁻¹ * (L * α * L⁻¹)
        = L * α ^ m * (L⁻¹ * L) * α * L⁻¹ := by noncomm_ring
      _ = L * (α ^ m * α) * L⁻¹ := by rw [hLinv]; noncomm_ring

private lemma second_blockDiag_isUnit {N : ℕ} (B : Fin (N + 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (hB : ∀ j : Fin (N + 1), IsUnit (B j)) :
    IsUnit (Matrix.of fun (r c : Fin (N + 1) × Fin 2) ↦
      if r.1 = c.1 then B c.1 r.2 c.2 else 0) := by
  let M : Matrix (Fin (N + 1) × Fin 2) (Fin (N + 1) × Fin 2) ℂ :=
    Matrix.of fun r c ↦ if r.1 = c.1 then B c.1 r.2 c.2 else 0
  let Minv : Matrix (Fin (N + 1) × Fin 2) (Fin (N + 1) × Fin 2) ℂ :=
    Matrix.of fun r c ↦ if r.1 = c.1 then (B c.1)⁻¹ r.2 c.2 else 0
  have hmul : M * Minv = 1 := by
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hrc : r1 = c1
    · subst hrc
      rw [Finset.sum_eq_single r1]
      · simp only [M, Minv, Matrix.of_apply, ↓reduceIte]
        have hBB : B r1 * (B r1)⁻¹ = 1 :=
          Matrix.mul_nonsing_inv (B r1) ((Matrix.isUnit_iff_isUnit_det _).mp (hB r1))
        simpa [Matrix.mul_apply, Matrix.one_apply] using
          congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ X r2 c2) hBB
      · intro x _ hx; simp [M, Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ r1) h
    · simp only [Matrix.one_apply, Prod.mk.injEq, hrc, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hrx : r1 = x
      · subst hrx; simp [Minv, hrc]
      · simp [M, hrx]
  have hmul' : Minv * M = 1 := by
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hrc : r1 = c1
    · subst hrc
      rw [Finset.sum_eq_single r1]
      · simp only [M, Minv, Matrix.of_apply, ↓reduceIte]
        have hBB : (B r1)⁻¹ * B r1 = 1 :=
          Matrix.nonsing_inv_mul (B r1) ((Matrix.isUnit_iff_isUnit_det _).mp (hB r1))
        simpa [Matrix.mul_apply, Matrix.one_apply] using
          congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ X r2 c2) hBB
      · intro x _ hx; simp [Minv, Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ r1) h
    · simp only [Matrix.one_apply, Prod.mk.injEq, hrc, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hrx : r1 = x
      · subst hrx; simp [M, hrc]
      · simp [Minv, hrx]
  exact ⟨⟨M, Minv, hmul, hmul'⟩, rfl⟩

private lemma second_topBlockVandermonde_isUnit_of_sign (N : ℕ) (a : ℝ) (ha0 : 0 < a)
    (haπ : a < Real.pi) (hL : ∀ j : Fin (N + 1), IsUnit (krawtchoukSecondL N a j.1))
    (σ : ℂ) (hσ : σ ≠ 0) :
    let μ : ℕ → ℂ := fun s ↦ σ * (2 * (s : ℂ) - ((2 * N + 1 : ℕ) : ℂ))
    let α : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun j ↦ Matrix.diagonal ![μ j, μ (j + N + 1)]
    let θ : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun j ↦
      krawtchoukSecondL N a j * α j * (krawtchoukSecondL N a j)⁻¹
    IsUnit (blockVandermonde θ N) := by
  intro μ α θ
  let q1 : Polynomial ℂ :=
    (krawtchoukRowPolyC (2 * N + 1) a (N + 1)).comp
      (Polynomial.C (((2 * N + 1 : ℕ) : ℂ) / 2) + Polynomial.C ((2 * σ)⁻¹) * Polynomial.X)
  have hq1_eval : ∀ s : ℕ, q1.eval (μ s) = (krawtchoukKNormalized (2 * N + 1) a (N + 1) s : ℂ) := by
    intro s
    simp only [q1, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul,
      Polynomial.eval_X, μ]
    have hlin : ((2 * N + 1 : ℕ) : ℂ) / 2 + (2 * σ)⁻¹ * (σ * (2 * (s : ℂ) - ((2 * N +
      1 : ℕ) : ℂ))) =
        (s : ℂ) := by field_simp [hσ]; ring
    rw [hlin]
    exact krawtchoukRowPolyC_eval_nat (2 * N + 1) a (N + 1) s (by omega)
  obtain ⟨hd1, hl1⟩ := krawtchoukRowPolyC_deg_and_lead ha0 haπ (by omega : N + 1 ≤ 2 * N + 1)
  obtain ⟨hq1_deg, hq1_lead⟩ := comp_linear_deg_and_lead (krawtchoukRowPolyC (2 * N + 1) a (N + 1))
    (((2 * N + 1 : ℕ) : ℂ) / 2) ((2 * σ)⁻¹) (inv_ne_zero (mul_ne_zero two_ne_zero hσ)) hl1
  rw [hd1] at hq1_deg
  let e : Fin (N + 1) × Fin 2 ≃ Fin (2 * N + 1 + 1) := krawtchoukSecondIndexEquiv N
  let poly : Fin (2 * N + 1 + 1) → Polynomial ℂ := fun d ↦
    let p := e.symm d
    if p.2 = 0 then Polynomial.X ^ p.1.1 else q1 * Polynomial.X ^ p.1.1
  have hpoly_deg : ∀ d : Fin (2 * N + 1 + 1), (poly d).natDegree = d.1 := by
    intro d
    have hval : (e.symm d).1.1 + (e.symm d).2.1 * (N + 1) = d.1 := by
      rw [← krawtchoukSecondIndexEquiv_val,
        show krawtchoukSecondIndexEquiv N (e.symm d) = d from e.apply_symm_apply d]
    dsimp only [poly]
    split_ifs with h0
    · rw [Polynomial.natDegree_X_pow]
      simp only [h0, Fin.val_zero, zero_mul, add_zero] at hval
      exact hval
    · have h1 : (e.symm d).2 = 1 := by
        have := (e.symm d).2.2; ext; omega
      have hq1_ne : q1 ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hq1_lead
      rw [Polynomial.natDegree_mul hq1_ne (pow_ne_zero _ Polynomial.X_ne_zero), hq1_deg,
        Polynomial.natDegree_X_pow]
      simp only [h1, Fin.val_one, one_mul] at hval
      omega
  have hpoly_lead : ∀ d : Fin (2 * N + 1 + 1), (poly d).leadingCoeff ≠ 0 := by
    intro d
    dsimp only [poly]
    split_ifs with h0
    · simp
    · rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_pow, mul_one]
      exact hq1_lead
  let M : Matrix (Fin (N + 1) × Fin 2) (Fin (N + 1) × Fin 2) ℂ :=
    Matrix.of fun r c ↦ (krawtchoukSecondL N a c.1.1 * α c.1.1 ^ r.1.1) r.2 c.2
  let Dinv : Matrix (Fin (N + 1) × Fin 2) (Fin (N + 1) × Fin 2) ℂ :=
    Matrix.of fun r c ↦ if r.1 = c.1 then (krawtchoukSecondL N a c.1.1)⁻¹ r.2 c.2 else 0
  have hD_unit : IsUnit Dinv := by
    refine second_blockDiag_isUnit (fun j : Fin (N + 1) ↦ (krawtchoukSecondL N a j.1)⁻¹) fun j ↦ ?_
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hL j)
    exact IsUnit.of_mul_eq_one (krawtchoukSecondL N a j.1).det
      (by rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _ hdet, Matrix.det_one])
  have hM_unit : IsUnit M := by
    let v : Fin (2 * N + 1 + 1) → ℂ := fun s ↦ μ s.1
    have hT : (M.reindex e e)ᵀ = Matrix.of fun s d ↦ (poly d).eval (v s) := by
      ext s d
      rw [Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
      dsimp only [M]
      rw [Matrix.of_apply]
      have hs : (e.symm s).1.1 + (e.symm s).2.1 * (N + 1) = s.1 := by
        rw [← krawtchoukSecondIndexEquiv_val,
          show krawtchoukSecondIndexEquiv N (e.symm s) = s from e.apply_symm_apply s]
      have hαpow : ∀ r : ℕ, (α (e.symm s).1.1 ^ r) =
          Matrix.diagonal ![μ (e.symm s).1.1 ^ r, μ ((e.symm s).1.1 + N + 1) ^ r] := fun r ↦ by
        simp only [α, Matrix.diagonal_pow]; ext x y; fin_cases x <;> fin_cases y <;> simp
      rw [hαpow, Matrix.mul_diagonal]
      dsimp only [poly, v]
      have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
      rcases hfin2 (e.symm d).2 with h0 | h1
      · simp only [h0, ↓reduceIte, Polynomial.eval_pow, Polynomial.eval_X]
        rcases hfin2 (e.symm s).2 with hs0 | hs1
        · simp [krawtchoukSecondL_def, hs0, show s.1 = (e.symm s).1.1 by
            simp only [hs0, Fin.val_zero, zero_mul, add_zero] at hs; omega]
        · simp [krawtchoukSecondL_def, hs1, show s.1 = (e.symm s).1.1 + N + 1 by
            simp only [hs1, Fin.val_one, one_mul] at hs; omega]
      · simp only [h1, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X]
        rcases hfin2 (e.symm s).2 with hs0 | hs1
        · have hidx : s.1 = (e.symm s).1.1 := by
            simp only [hs0, Fin.val_zero, zero_mul, add_zero] at hs; omega
          simp [krawtchoukSecondL_def, hs0, hidx, hq1_eval]
        · have hidx : s.1 = (e.symm s).1.1 + N + 1 := by
            simp only [hs1, Fin.val_one, one_mul] at hs; omega
          simp [krawtchoukSecondL_def, hs1, hidx, hq1_eval]
    rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_reindex_self e M, ← Matrix.det_transpose, hT,
      Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials v poly
        (fun d ↦ (hpoly_deg d).le), Matrix.det_mul, isUnit_iff_ne_zero]
    refine mul_ne_zero ?_ ?_
    · rw [Matrix.det_vandermonde_ne_zero_iff]
      intro a' b' hab
      by_contra hne
      have h2 : (2 : ℂ) * (a'.1 : ℂ) = 2 * (b'.1 : ℂ) := by
        have h' := mul_left_cancel₀ hσ hab
        linear_combination h'
      exact hne (Fin.ext (Nat.cast_injective (mul_left_cancel₀ (by norm_num) h2)))
    · let U : Matrix (Fin (2 * N + 1 + 1)) (Fin (2 * N + 1 + 1)) ℂ :=
        Matrix.of fun r c ↦ (poly c).coeff r.1
      have hU_tri : U.BlockTriangular id := fun r c hcr ↦
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hpoly_deg c]; exact hcr)
      change U.det ≠ 0
      rw [hU_tri.det, Finset.image_id]
      refine Finset.prod_ne_zero_iff.mpr fun d _ ↦ ?_
      rw [Matrix.det_toSquareBlock_id]
      simpa [U, Polynomial.leadingCoeff, hpoly_deg d] using hpoly_lead d
  have hfact : blockVandermonde θ N = M * Dinv := by
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single c1]
    · simp only [Dinv, M, Matrix.of_apply, ↓reduceIte, blockVandermonde_apply]
      rw [second_conj_pow_eq _ _ (hL c1) r1.1, Matrix.mul_apply]
    · intro x _ hx; simp [Dinv, hx]
    · intro h; exact absurd (Finset.mem_univ c1) h
  rw [hfact]
  exact hM_unit.mul hD_unit

/-- Top-level block Vandermonde invertibility (`k = N`) for the Section 4.2 second $2 \times 2$
Krawtchouk family (`MVOP_algebrav4.tex`, `lines 841–843`), for both the canonical spectral
argument `krawtchoukSecondTheta` and the negated paper convention `θ_paper`. -/
theorem krawtchoukSecond_topBlockVandermonde_isUnit (N : ℕ) (a : ℝ) (ha0 : 0 < a)
    (haπ : a < Real.pi) (hL : ∀ j : Fin (N + 1), IsUnit (krawtchoukSecondL N a j.1)) :
    let θ_can : ℕ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun j ↦ if hj : j ≤ N then krawtchoukSecondTheta N a ha0 haπ ⟨j, Nat.lt_succ_of_le hj⟩ else 0
    let θ_paper : ℕ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun j ↦ krawtchoukSecondL N a j *
        Matrix.diagonal ![((2 * (j : ℂ) - ((2 * N + 1 : ℕ) : ℂ))),
          ((2 * ((j + N + 1 : ℕ) : ℂ) - ((2 * N + 1 : ℕ) : ℂ)))] *
        (krawtchoukSecondL N a j)⁻¹
    IsUnit (blockVandermonde θ_can N) ∧ IsUnit (blockVandermonde θ_paper N) := by
  intro θ_can θ_paper
  have hnondeg : ∀ j : Fin (N + 1),
      scalarKrawtchoukPoly (N + 1) (j.1 + N + 1) (krawtchoukPParam a) (2 * N + 1) ≠
        scalarKrawtchoukPoly (N + 1) j.1 (krawtchoukPParam a) (2 * N + 1) :=
    fun j ↦ (krawtchoukSecond_alternant_factorization N a ha0 haπ).2.2.2.2 j |>.1.mp (hL j)
  have hθ_conj := (krawtchoukSecond_orthogonality N a ha0 haπ hnondeg).2.2.1
  have hcan_eq : blockVandermonde θ_can N =
      blockVandermonde (fun j ↦ krawtchoukSecondL N a j *
        Matrix.diagonal ![(-1 : ℂ) * (2 * (j : ℂ) - ((2 * N + 1 : ℕ) : ℂ)),
          (-1 : ℂ) * (2 * ((j + N + 1 : ℕ) : ℂ) - ((2 * N + 1 : ℕ) : ℂ))] *
        (krawtchoukSecondL N a j)⁻¹) N := by
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    have hcN : c1.1 ≤ N := Nat.lt_succ_iff.mp c1.2
    simp only [blockVandermonde_apply, θ_can, hcN, ↓reduceDIte]
    rw [hθ_conj ⟨c1.1, Nat.lt_succ_of_le hcN⟩]
    have hα : krawtchoukSecondAlpha N ⟨c1.1, Nat.lt_succ_of_le hcN⟩ =
        Matrix.diagonal ![(-1 : ℂ) * (2 * (c1.1 : ℂ) - ((2 * N + 1 : ℕ) : ℂ)),
          (-1 : ℂ) * (2 * ((c1.1 + N + 1 : ℕ) : ℂ) - ((2 * N + 1 : ℕ) : ℂ))] := by
      ext i ℓ; fin_cases i <;> fin_cases ℓ <;>
        simp [krawtchoukSecondAlpha_def]
    rw [hα]
  have hpap_eq : blockVandermonde θ_paper N =
      blockVandermonde (fun j ↦ krawtchoukSecondL N a j *
        Matrix.diagonal ![(1 : ℂ) * (2 * (j : ℂ) - ((2 * N + 1 : ℕ) : ℂ)),
          (1 : ℂ) * (2 * ((j + N + 1 : ℕ) : ℂ) - ((2 * N + 1 : ℕ) : ℂ))] *
        (krawtchoukSecondL N a j)⁻¹) N := by
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    simp only [blockVandermonde_apply, θ_paper, one_mul]
  rw [hcan_eq, hpap_eq]
  exact ⟨second_topBlockVandermonde_isUnit_of_sign N a ha0 haπ hL (-1) (by norm_num),
    second_topBlockVandermonde_isUnit_of_sign N a ha0 haπ hL 1 one_ne_zero⟩

private lemma det_blockVandermonde_one_fin2 (θ : ℕ → Matrix (Fin 2) (Fin 2) ℂ) :
    (blockVandermonde θ 1).det = (θ 1 - θ 0).det := by
  let e : Fin 2 × Fin 2 ≃ Fin 2 ⊕ Fin 2 :=
    { toFun := fun p ↦ if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
      invFun := Sum.elim (fun i ↦ (0, i)) (fun i ↦ (1, i))
      left_inv := fun ⟨a, b⟩ ↦ by fin_cases a <;> simp
      right_inv := fun x ↦ by cases x <;> simp }
  let U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := Matrix.fromBlocks 1 (-1) 0 1
  have hU_det : U.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  have hre : (blockVandermonde θ 1).reindex e e = Matrix.fromBlocks 1 1 (θ 0) (θ 1) := by
    ext x y
    cases x <;> cases y <;> simp [e, blockVandermonde_apply]
  have hprod : Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 (θ 0) (θ 1) * U =
      Matrix.fromBlocks 1 0 (θ 0) (θ 1 - θ 0) := by
    rw [Matrix.fromBlocks_multiply]
    simp [sub_eq_add_neg, add_comm]
  calc (blockVandermonde θ 1).det
      = ((blockVandermonde θ 1).reindex e e).det := (Matrix.det_reindex_self e _).symm
    _ = ((blockVandermonde θ 1).reindex e e).det * U.det := by rw [hU_det, mul_one]
    _ = (((blockVandermonde θ 1).reindex e e) * U).det := (Matrix.det_mul _ _).symm
    _ = (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 (θ 0) (θ 1 - θ 0)).det := by
        rw [hre, hprod]
    _ = (θ 1 - θ 0).det := by rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

private lemma scalarKrawtchoukPoly_N2_values {p : ℝ} (hp : p ≠ 0) :
    let t := p⁻¹
    scalarKrawtchoukPoly 3 0 p 5 = 1 ∧
    scalarKrawtchoukPoly 3 1 p 5 = 1 - 3 * t / 5 ∧
    scalarKrawtchoukPoly 3 2 p 5 = 1 - 6 * t / 5 + 3 * t ^ 2 / 10 ∧
    scalarKrawtchoukPoly 3 3 p 5 = 1 - 9 * t / 5 + 9 * t ^ 2 / 10 - t ^ 3 / 10 ∧
    scalarKrawtchoukPoly 3 4 p 5 = 1 - 12 * t / 5 + 9 * t ^ 2 / 5 - 2 * t ^ 3 / 5 ∧
    scalarKrawtchoukPoly 3 5 p 5 = 1 - 3 * t + 3 * t ^ 2 - t ^ 3 := by
  intro t
  have hval (x : ℕ) : scalarKrawtchoukPoly 3 x p 5 =
      ∑ i ∈ Finset.range 4,
        (-1 : ℝ) ^ i * (x.choose i : ℝ) * (Nat.choose 3 i : ℝ) /
          ((Nat.choose 5 i : ℝ) * p ^ i) :=
    scalarKrawtchoukPoly_eq_sum (k := 3) (j := x) (m := 5) p (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hval]; simp [Finset.sum_range_succ]
  all_goals
    rw [hval]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]
    dsimp only [t]; field_simp [hp]; ring

private lemma krawtchoukSecond_N2_det_diff (a : ℝ) (ha0 : 0 < a) (haπ : a < Real.pi)
    (h0 : scalarKrawtchoukPoly 3 3 (krawtchoukPParam a) 5 ≠
      scalarKrawtchoukPoly 3 0 (krawtchoukPParam a) 5)
    (h1 : scalarKrawtchoukPoly 3 4 (krawtchoukPParam a) 5 ≠
      scalarKrawtchoukPoly 3 1 (krawtchoukPParam a) 5)
    (h2 : scalarKrawtchoukPoly 3 5 (krawtchoukPParam a) 5 ≠
      scalarKrawtchoukPoly 3 2 (krawtchoukPParam a) 5) :
    let t := (krawtchoukPParam a)⁻¹
    (krawtchoukSecondTheta 2 a ha0 haπ 1 - krawtchoukSecondTheta 2 a ha0 haπ 0).det =
      ((4 * t ^ 2 * (2 * t ^ 2 - 27 * t + 45) /
        ((t - 6) * (t - 3) ^ 2 * (2 * t - 3)) : ℝ) : ℂ) := by
  intro t
  let p := krawtchoukPParam a
  have hp0 := krawtchoukPParam_pos ha0 haπ
  have hp1 := krawtchoukPParam_lt_one ha0 haπ
  have hnondeg : ∀ j : Fin 3,
      scalarKrawtchoukPoly 3 (j.1 + 2 + 1) p 5 ≠ scalarKrawtchoukPoly 3 j.1 p 5 := by
    intro j; fin_cases j <;> [exact h0; exact h1; exact h2]
  have hθ := (krawtchoukSecond_orthogonality 2 a ha0 haπ hnondeg).2.2.1
  have hsqrt : Real.sqrt (krawtchoukNorm 5 p 3) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (krawtchoukNorm_pos hp0 hp1 (by decide))
  let S : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal ![1, ((Real.sqrt (krawtchoukNorm 5 p 3))⁻¹ : ℂ)]
  have hS : IsUnit S := (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    exact isUnit_iff_ne_zero.mpr (by simpa using inv_ne_zero hsqrt)
  let Lrat : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun j ↦
    Matrix.of ![![1, 1],
      ![(scalarKrawtchoukPoly 3 j p 5 : ℂ), (scalarKrawtchoukPoly 3 (j + 3) p 5 : ℂ)]]
  have hLfac : ∀ j : ℕ, krawtchoukSecondL 2 a j = S * Lrat j := fun j ↦ by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [krawtchoukSecondL_def, S, Lrat, krawtchoukKNormalized_def, p]
  have hLrat_unit : ∀ j : Fin 3, IsUnit (Lrat j.1) := fun j ↦ by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp only [Lrat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
      ← Complex.ofReal_sub, isUnit_iff_ne_zero, Complex.ofReal_ne_zero, sub_ne_zero]
    exact hnondeg j
  have hconj (j : Fin 3) :
      krawtchoukSecondTheta 2 a ha0 haπ j =
        S * (Lrat j.1 * krawtchoukSecondAlpha 2 j * (Lrat j.1)⁻¹) * S⁻¹ := by
    rw [hθ j, hLfac j.1, Matrix.nonsing_inv_eq_ringInverse, Matrix.nonsing_inv_eq_ringInverse,
      Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_mul (Or.inl hS)]
    noncomm_ring
  have hdiff : krawtchoukSecondTheta 2 a ha0 haπ 1 - krawtchoukSecondTheta 2 a ha0 haπ 0 =
      S * ((Lrat 1 * krawtchoukSecondAlpha 2 1 * (Lrat 1)⁻¹) -
        (Lrat 0 * krawtchoukSecondAlpha 2 0 * (Lrat 0)⁻¹)) * S⁻¹ := by
    rw [hconj 1, hconj 0]; noncomm_ring
  have hdet_eq :
      (krawtchoukSecondTheta 2 a ha0 haπ 1 - krawtchoukSecondTheta 2 a ha0 haπ 0).det =
      ((Lrat 1 * krawtchoukSecondAlpha 2 1 * (Lrat 1)⁻¹) -
        (Lrat 0 * krawtchoukSecondAlpha 2 0 * (Lrat 0)⁻¹)).det := by
    rw [hdiff, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
      Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det _).mp hS), Matrix.det_one, one_mul]
  obtain ⟨hk0, hk1, _, hk3, hk4, _⟩ := scalarKrawtchoukPoly_N2_values hp0.ne'
  have ht0 : t ≠ 0 := inv_ne_zero hp0.ne'
  have ht6 : t - 6 ≠ 0 := by
    intro h; apply h0; rw [hk3, hk0]; dsimp only [p, t] at h ⊢
    linear_combination -(t ^ 2 - 3 * t) / 10 * h
  have ht3 : t - 3 ≠ 0 := by
    intro h; apply h0; rw [hk3, hk0]; dsimp only [p, t] at h ⊢
    linear_combination -(t ^ 2 - 6 * t) / 10 * h
  have h2t3 : 2 * t - 3 ≠ 0 := by
    intro h; apply h1; rw [hk4, hk1]; dsimp only [p, t] at h ⊢
    linear_combination -(t ^ 2 - 3 * t) / 5 * h
  let D0 : ℝ := t * (t - 6) * (t - 3)
  let D1 : ℝ := t * (t - 3) * (2 * t - 3)
  let D : ℝ := (t - 6) * (t - 3) * (2 * t - 3)
  have hD0 : D0 ≠ 0 := mul_ne_zero (mul_ne_zero ht0 ht6) ht3
  have hD1 : D1 ≠ 0 := mul_ne_zero (mul_ne_zero ht0 ht3) h2t3
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero ht6 ht3) h2t3
  let T0 : Matrix (Fin 2) (Fin 2) ℂ :=
    ((D0⁻¹ : ℝ) : ℂ) • Matrix.of
      ![![((5 * (t ^ 3 - 9 * t ^ 2 + 18 * t - 12) : ℝ) : ℂ), ((60 : ℝ) : ℂ)],
        ![((6 * (t ^ 3 - 9 * t ^ 2 + 18 * t - 10) : ℝ) : ℂ),
          ((-t ^ 3 + 9 * t ^ 2 - 18 * t + 60 : ℝ) : ℂ)]]
  let T1 : Matrix (Fin 2) (Fin 2) ℂ :=
    ((D1⁻¹ : ℝ) : ℂ) • Matrix.of
      ![![((3 * (2 * t ^ 3 - 9 * t ^ 2 + 15 * t - 10) : ℝ) : ℂ), ((30 : ℝ) : ℂ)],
        ![((6 * (-6 * t ^ 4 + 37 * t ^ 3 - 81 * t ^ 2 + 75 * t - 25) / 5 : ℝ) : ℂ),
          ((3 * (-2 * t ^ 3 + 9 * t ^ 2 - 15 * t + 10) : ℝ) : ℂ)]]
  let e00 : ℝ := 2 * (-2 * t ^ 3 + 21 * t ^ 2 - 54 * t + 45)
  let e01 : ℝ := -90
  let e10 : ℝ := 18 * (-2 * t ^ 4 + 21 * t ^ 3 - 66 * t ^ 2 + 82 * t - 35) / 5
  let e11 : ℝ := 2 * (-2 * t ^ 3 + 21 * t ^ 2 - 72 * t + 63)
  let Tdiff : Matrix (Fin 2) (Fin 2) ℂ :=
    ((D⁻¹ : ℝ) : ℂ) • Matrix.of ![![(e00 : ℂ), (e01 : ℂ)], ![(e10 : ℂ), (e11 : ℂ)]]
  have hT0_mul : T0 * Lrat 0 = Lrat 0 * krawtchoukSecondAlpha 2 0 := by
    ext r c
    rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases r <;> fin_cases c <;>
      simp only [Fin.zero_eta, Fin.mk_one, Lrat, krawtchoukSecondAlpha_def, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.diagonal_apply, ↓reduceIte, Fin.reduceEq,
        Fin.val_zero, mul_zero, add_zero, zero_add, one_mul, mul_one,
        Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
        ← Complex.ofReal_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_zero, ← Complex.ofReal_sub,
        ← Complex.ofReal_add, ← Complex.ofReal_mul] <;>
      refine congrArg Complex.ofReal ?_
    · dsimp only [p]; rw [hk0]; refine mul_left_cancel₀ hD0 ?_
      rw [← mul_assoc, mul_inv_cancel₀ hD0, one_mul]; dsimp only [D0, t]; ring
    · dsimp only [p]; rw [hk3]; refine mul_left_cancel₀ hD0 ?_
      rw [← mul_assoc, mul_inv_cancel₀ hD0, one_mul]; dsimp only [D0, t]; ring
    · dsimp only [p]; rw [hk0]; refine mul_left_cancel₀ hD0 ?_
      rw [← mul_assoc, mul_inv_cancel₀ hD0, one_mul]; dsimp only [D0, t]; ring
    · dsimp only [p]; rw [hk3]; refine mul_left_cancel₀ hD0 ?_
      rw [← mul_assoc, mul_inv_cancel₀ hD0, one_mul]; dsimp only [D0, t]; ring
  have hT1_mul : T1 * Lrat 1 = Lrat 1 * krawtchoukSecondAlpha 2 1 := by
    ext r c
    rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases r <;> fin_cases c <;>
      simp only [Fin.zero_eta, Fin.mk_one, Lrat, krawtchoukSecondAlpha_def, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.diagonal_apply, ↓reduceIte, Fin.reduceEq,
        Fin.val_one, mul_zero, add_zero, zero_add, one_mul, mul_one,
        Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
        ← Complex.ofReal_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_add, ← Complex.ofReal_mul] <;>
      refine congrArg Complex.ofReal ?_
    · dsimp only [p]; rw [hk1]; refine mul_left_cancel₀ hD1 ?_
      rw [← mul_assoc, mul_inv_cancel₀ hD1, one_mul]; dsimp only [D1, t]; ring
    · dsimp only [p]; rw [show (1 : ℕ) + 3 = 4 by decide, hk4]; refine mul_left_cancel₀ hD1 ?_
      rw [← mul_assoc, mul_inv_cancel₀ hD1, one_mul]; dsimp only [D1, t]; ring
    · dsimp only [p]; rw [hk1]; refine mul_left_cancel₀ hD1 ?_
      rw [← mul_assoc, mul_inv_cancel₀ hD1, one_mul]; dsimp only [D1, t]; ring
    · dsimp only [p]; rw [show (1 : ℕ) + 3 = 4 by decide, hk4]; refine mul_left_cancel₀ hD1 ?_
      rw [← mul_assoc, mul_inv_cancel₀ hD1, one_mul]; dsimp only [D1, t]; ring
  have hL0u : IsUnit (Lrat 0) := hLrat_unit 0
  have hL1u : IsUnit (Lrat 1) := hLrat_unit 1
  have hT0 : Lrat 0 * krawtchoukSecondAlpha 2 0 * (Lrat 0)⁻¹ = T0 := by
    rw [← hT0_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hL0u), Matrix.mul_one]
  have hT1 : Lrat 1 * krawtchoukSecondAlpha 2 1 * (Lrat 1)⁻¹ = T1 := by
    rw [← hT1_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hL1u), Matrix.mul_one]
  have hTdiff : T1 - T0 = Tdiff := by
    have hfrac (x y z : ℝ) (h : D0 * D * x - D1 * D * y = D0 * D1 * z) :
        D1⁻¹ * x - D0⁻¹ * y = D⁻¹ * z := by
      refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hD0 hD1) hD) ?_
      have h0c : D0 * D0⁻¹ = 1 := mul_inv_cancel₀ hD0
      have h1c : D1 * D1⁻¹ = 1 := mul_inv_cancel₀ hD1
      have hdc : D * D⁻¹ = 1 := mul_inv_cancel₀ hD
      calc D0 * D1 * D * (D1⁻¹ * x - D0⁻¹ * y)
          = (D1 * D1⁻¹) * (D0 * D * x) - (D0 * D0⁻¹) * (D1 * D * y) := by ring
        _ = D0 * D * x - D1 * D * y := by rw [h1c, h0c]; ring
        _ = (D * D⁻¹) * (D0 * D1 * z) := by rw [hdc, h]; ring
        _ = D0 * D1 * D * (D⁻¹ * z) := by ring
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp only [Fin.zero_eta, Fin.mk_one, T1, T0, Tdiff, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        ← Complex.ofReal_mul, ← Complex.ofReal_sub] <;>
      refine congrArg Complex.ofReal (hfrac _ _ _ (by
        dsimp only [D0, D1, D, e00, e01, e10, e11]; ring))
  rw [hdet_eq, hT1, hT0, hTdiff, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  refine congrArg Complex.ofReal ?_
  have hDsq : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
  refine mul_left_cancel₀ hDsq ?_
  have h1 : D ^ 2 * (D⁻¹) ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hD, one_pow]
  have hR : (t - 6) * (t - 3) ^ 2 * (2 * t - 3) ≠ 0 :=
    mul_ne_zero (mul_ne_zero ht6 (pow_ne_zero 2 ht3)) h2t3
  calc D ^ 2 * ((D⁻¹) ^ 2 * (e00 * e11 - e01 * e10))
      = (D ^ 2 * (D⁻¹) ^ 2) * (e00 * e11 - e01 * e10) := by ring
    _ = 4 * t ^ 2 * (2 * t ^ 2 - 27 * t + 45) * (t - 6) * (2 * t - 3) := by
        rw [h1]; dsimp only [e00, e01, e10, e11]; ring
    _ = D ^ 2 * (4 * t ^ 2 * (2 * t ^ 2 - 27 * t + 45) /
          ((t - 6) * (t - 3) ^ 2 * (2 * t - 3))) := by
        rw [mul_div_assoc', eq_div_iff hR]; dsimp only [D]; ring

/-- Case-2 refutation of `MVOP_algebrav4.tex:841–843`: at `N = 2` and `t = (27 + 3√41)/4`
(`p = 1/t`, `a = arccos(2p - 1) ∈ (0, π)`), every alternant `L₂(j)` and `(f_0, Φ'_j)` (`j < 3`)
and the top block Vandermonde matrices `V(θ_0, θ_1, θ_2)` are invertible, yet `V(θ_0, θ_1)` is
singular for both the canonical spectral parameter `θ_can` and the paper parameter `θ_paper`, so
neither family satisfies `SatisfiesBlockVandermonde 2`. -/
theorem krawtchoukSecond_vandermonde_counterexample :
    ∃ (a : ℝ) (ha0 : 0 < a) (haπ : a < Real.pi),
      let θ_can : ℕ → Matrix (Fin 2) (Fin 2) ℂ :=
        fun j ↦ if hj : j ≤ 2 then krawtchoukSecondTheta 2 a ha0 haπ ⟨j, Nat.lt_succ_of_le hj⟩
          else 0
      let θ_paper : ℕ → Matrix (Fin 2) (Fin 2) ℂ :=
        fun j ↦ krawtchoukSecondL 2 a j *
          Matrix.diagonal ![((2 * (j : ℂ) - ((5 : ℕ) : ℂ))),
            ((2 * ((j + 3 : ℕ) : ℂ) - ((5 : ℕ) : ℂ)))] *
          (krawtchoukSecondL 2 a j)⁻¹
      (∀ j : Fin 3, IsUnit (krawtchoukSecondL 2 a j.1) ∧
        IsUnit (matInner (n := 2) (krawtchoukSecondF 2 0)
          (krawtchoukSecondPhi 2 a ha0 haπ j))) ∧
      (IsUnit (blockVandermonde θ_can 2) ∧ IsUnit (blockVandermonde θ_paper 2)) ∧
      (¬ IsUnit (blockVandermonde θ_can 1) ∧ ¬ SatisfiesBlockVandermonde 2 θ_can ∧
        ¬ IsUnit (blockVandermonde θ_paper 1) ∧ ¬ SatisfiesBlockVandermonde 2 θ_paper) := by
  let t : ℝ := (27 + 3 * Real.sqrt 41) / 4
  have hsqrt41 : 6 < Real.sqrt 41 := by
    rw [show (6 : ℝ) = Real.sqrt 36 by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have ht6 : 6 < t := by dsimp only [t]; linarith
  have ht0 : 0 < t := by linarith
  have htquad : 2 * t ^ 2 - 27 * t + 45 = 0 := by
    dsimp only [t]
    have hsq : Real.sqrt 41 ^ 2 = 41 := Real.sq_sqrt (by norm_num)
    linear_combination (9 / 8 : ℝ) * hsq
  let p : ℝ := 1 / t
  have hp0 : 0 < p := div_pos one_pos ht0
  have hp1 : p < 1 := (div_lt_one ht0).mpr (by linarith)
  let a : ℝ := Real.arccos (2 * p - 1)
  have ha0 : 0 < a := Real.arccos_pos.mpr (by linarith)
  have haπ : a < Real.pi := Real.arccos_lt_pi.mpr (by linarith)
  have hpa : krawtchoukPParam a = p := by
    rw [krawtchoukPParam_def, Real.cos_arccos (by linarith) (by linarith)]
    ring
  have htin : (krawtchoukPParam a)⁻¹ = t := by
    rw [hpa]; simp [p]
  obtain ⟨hk0, hk1, hk2, hk3, hk4, hk5⟩ :=
    scalarKrawtchoukPoly_N2_values (krawtchoukPParam_pos ha0 haπ).ne'
  rw [htin] at hk1 hk2 hk3 hk4 hk5
  have h0 : scalarKrawtchoukPoly 3 3 (krawtchoukPParam a) 5 ≠
      scalarKrawtchoukPoly 3 0 (krawtchoukPParam a) 5 := by
    rw [hk3, hk0]; intro h
    have hfac : -t * (t - 6) * (t - 3) / 10 = 0 := by linarith
    have : t * (t - 6) * (t - 3) > 0 := by nlinarith
    linarith
  have h1 : scalarKrawtchoukPoly 3 4 (krawtchoukPParam a) 5 ≠
      scalarKrawtchoukPoly 3 1 (krawtchoukPParam a) 5 := by
    rw [hk4, hk1]; intro h
    have hfac : -t * (t - 3) * (2 * t - 3) / 5 = 0 := by linarith
    have : t * (t - 3) * (2 * t - 3) > 0 := by nlinarith
    linarith
  have h2 : scalarKrawtchoukPoly 3 5 (krawtchoukPParam a) 5 ≠
      scalarKrawtchoukPoly 3 2 (krawtchoukPParam a) 5 := by
    rw [hk5, hk2]; intro h
    have hfac : -t * (2 * t - 3) * (5 * t - 6) / 10 = 0 := by linarith
    have : t * (2 * t - 3) * (5 * t - 6) > 0 := by nlinarith
    linarith
  have hnondeg : ∀ j : Fin 3,
      scalarKrawtchoukPoly 3 (j.1 + 2 + 1) (krawtchoukPParam a) 5 ≠
        scalarKrawtchoukPoly 3 j.1 (krawtchoukPParam a) 5 := by
    intro j; fin_cases j <;> [exact h0; exact h1; exact h2]
  have hLall : ∀ j : Fin 3, IsUnit (krawtchoukSecondL 2 a j.1) ∧
      IsUnit (matInner (n := 2) (krawtchoukSecondF 2 0)
        (krawtchoukSecondPhi 2 a ha0 haπ j)) := fun j ↦
    ⟨(krawtchoukSecond_alternant_factorization 2 a ha0 haπ).2.2.2.2 j |>.1.mpr (hnondeg j),
      (krawtchoukSecond_alternant_factorization 2 a ha0 haπ).2.2.2.2 j |>.2.mpr (hnondeg j)⟩
  refine ⟨a, ha0, haπ, hLall, ?_, ?_⟩
  · exact krawtchoukSecond_topBlockVandermonde_isUnit 2 a ha0 haπ (fun j ↦ (hLall j).1)
  · have hdet0 : (krawtchoukSecondTheta 2 a ha0 haπ 1 -
        krawtchoukSecondTheta 2 a ha0 haπ 0).det = 0 := by
      have h := krawtchoukSecond_N2_det_diff a ha0 haπ h0 h1 h2
      dsimp only at h
      rw [h, htin, htquad]
      simp
    have hcan1 : ¬ IsUnit (blockVandermonde
        (fun j ↦ if hj : j ≤ 2 then krawtchoukSecondTheta 2 a ha0 haπ ⟨j, Nat.lt_succ_of_le hj⟩
          else 0) 1) := by
      rw [Matrix.isUnit_iff_isUnit_det, det_blockVandermonde_one_fin2]
      simpa using hdet0
    have hθ_neg : ∀ j : Fin 3,
        krawtchoukSecondL 2 a j.1 *
          Matrix.diagonal ![((2 * (j.1 : ℂ) - ((5 : ℕ) : ℂ))),
            ((2 * ((j.1 + 3 : ℕ) : ℂ) - ((5 : ℕ) : ℂ)))] *
          (krawtchoukSecondL 2 a j.1)⁻¹ =
        -krawtchoukSecondTheta 2 a ha0 haπ j := by
      intro j
      rw [(krawtchoukSecond_orthogonality 2 a ha0 haπ hnondeg).2.2.1 j]
      have hα : Matrix.diagonal ![((2 * (j.1 : ℂ) - ((5 : ℕ) : ℂ))),
            ((2 * ((j.1 + 3 : ℕ) : ℂ) - ((5 : ℕ) : ℂ)))] =
          -krawtchoukSecondAlpha 2 j := by
        ext r c; fin_cases r <;> fin_cases c
        · simp [krawtchoukSecondAlpha_def]; ring
        · simp [krawtchoukSecondAlpha_def]
        · simp [krawtchoukSecondAlpha_def]
        · simp [krawtchoukSecondAlpha_def]; ring
      rw [hα]; noncomm_ring
    have hpap1 : ¬ IsUnit (blockVandermonde
        (fun j ↦ krawtchoukSecondL 2 a j *
          Matrix.diagonal ![((2 * (j : ℂ) - ((5 : ℕ) : ℂ))),
            ((2 * ((j + 3 : ℕ) : ℂ) - ((5 : ℕ) : ℂ)))] *
          (krawtchoukSecondL 2 a j)⁻¹) 1) := by
      rw [Matrix.isUnit_iff_isUnit_det, det_blockVandermonde_one_fin2]
      have h1' := hθ_neg 1
      have h0' := hθ_neg 0
      dsimp only [Fin.val_one, Fin.val_zero] at h1' h0'
      rw [h1', h0', show -krawtchoukSecondTheta 2 a ha0 haπ 1 -
        -krawtchoukSecondTheta 2 a ha0 haπ 0 =
        -(krawtchoukSecondTheta 2 a ha0 haπ 1 - krawtchoukSecondTheta 2 a ha0 haπ 0) by abel,
        Matrix.det_neg, Fintype.card_fin]
      simpa using hdet0
    exact ⟨hcan1, fun hs ↦ hcan1 (hs 1 le_rfl (by omega)),
      hpap1, fun hs ↦ hpap1 (hs 1 le_rfl (by omega))⟩

/-- Positive witness at `N = 2, a = π / 2` (`p = 1/2`, `t = 2`): every alternant
`krawtchoukSecondL 2 (π / 2) j` (`j : Fin 3`) is invertible and `SatisfiesBlockVandermonde 2`
holds for the canonical Section 4.2 Krawtchouk spectral arguments. -/
theorem krawtchoukSecond_vandermonde_pi_div_two_holds :
    let a := Real.pi / 2
    let ha0 : 0 < a := Real.pi_div_two_pos
    let haπ : a < Real.pi := by dsimp [a]; linarith [Real.pi_pos]
    let θ_can : ℕ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun j ↦ if hj : j ≤ 2 then krawtchoukSecondTheta 2 a ha0 haπ ⟨j, Nat.lt_succ_of_le hj⟩
        else 0
    (∀ j : Fin 3, IsUnit (krawtchoukSecondL 2 a j.1)) ∧
      SatisfiesBlockVandermonde 2 θ_can := by
  intro a ha0 haπ θ_can
  have hpa : krawtchoukPParam a = 1 / 2 := by
    simp [krawtchoukPParam_def, a, Real.cos_pi_div_two]
  have htin : (krawtchoukPParam a)⁻¹ = 2 := by rw [hpa]; norm_num
  obtain ⟨hk0, hk1, hk2, hk3, hk4, hk5⟩ :=
    scalarKrawtchoukPoly_N2_values (krawtchoukPParam_pos ha0 haπ).ne'
  rw [htin] at hk1 hk2 hk3 hk4 hk5
  have h0 : scalarKrawtchoukPoly 3 3 (krawtchoukPParam a) 5 ≠
      scalarKrawtchoukPoly 3 0 (krawtchoukPParam a) 5 := by rw [hk3, hk0]; norm_num
  have h1 : scalarKrawtchoukPoly 3 4 (krawtchoukPParam a) 5 ≠
      scalarKrawtchoukPoly 3 1 (krawtchoukPParam a) 5 := by rw [hk4, hk1]; norm_num
  have h2 : scalarKrawtchoukPoly 3 5 (krawtchoukPParam a) 5 ≠
      scalarKrawtchoukPoly 3 2 (krawtchoukPParam a) 5 := by rw [hk5, hk2]; norm_num
  have hL : ∀ j : Fin 3, IsUnit (krawtchoukSecondL 2 a j.1) := fun j ↦
    (krawtchoukSecond_alternant_factorization 2 a ha0 haπ).2.2.2.2 j |>.1.mpr
      (by fin_cases j <;> [exact h0; exact h1; exact h2])
  refine ⟨hL, fun k hk1 hk2 ↦ ?_⟩
  have hk_cases : k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl
  · rw [Matrix.isUnit_iff_isUnit_det, det_blockVandermonde_one_fin2]
    have hdet := krawtchoukSecond_N2_det_diff a ha0 haπ h0 h1 h2
    dsimp only at hdet
    simp only [θ_can, show (1 : ℕ) ≤ 2 by decide, show (0 : ℕ) ≤ 2 by decide, ↓reduceDIte]
    change IsUnit (krawtchoukSecondTheta 2 a ha0 haπ 1 - krawtchoukSecondTheta 2 a ha0 haπ 0).det
    rw [hdet, htin]
    norm_num
  · exact (krawtchoukSecond_topBlockVandermonde_isUnit 2 a ha0 haπ hL).1

end SecondKrawtchoukVandermonde

/-! ### 4. Section 6: $n \times n$ Meixner Block Vandermonde Condition -/

section MeixnerVandermonde

private lemma meixnerLambda_eq (β : ℝ) (k : ℕ) : meixnerLambda β k = β / 2 + k := rfl

private lemma meixnerAlternantS_eq (β c : ℝ) (r s : ℕ) :
    meixnerAlternantS β c r s =
      ((scalarMeixnerPoly r s β c * meixnerNorm β c r ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := rfl

private noncomputable def meixnerRowPolyC (β c : ℝ) (i : ℕ) : Polynomial ℂ :=
  Polynomial.C ((meixnerNorm β c i ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ∑ m ∈ Finset.range (i + 1),
    Polynomial.C ((((Nat.factorial m : ℝ)⁻¹ * (ascPochhammer ℝ m).eval (-(i : ℝ)) *
      ((ascPochhammer ℝ m).eval β)⁻¹ * (1 - 1 / c) ^ m : ℝ) : ℂ)) *
      ((ascPochhammer ℂ m).comp (-Polynomial.X))

private lemma meixnerRowPolyC_eval (β c : ℝ) (i s : ℕ) :
    (meixnerRowPolyC β c i).eval (s : ℂ) = meixnerAlternantS β c i s := by
  have hev : ∀ m : ℕ, ((ascPochhammer ℂ m).comp (-Polynomial.X)).eval (s : ℂ) =
      (((ascPochhammer ℝ m).eval (-(s : ℝ)) : ℝ) : ℂ) := fun m ↦ by
    rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
      ← ascPochhammer_map Complex.ofRealHom m, Polynomial.eval_map, ← Complex.ofReal_natCast,
      ← Complex.ofReal_neg]
    exact Polynomial.eval₂_hom _ _
  rw [meixnerRowPolyC, Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.coe_evalRingHom,
    map_sum, meixnerAlternantS_eq, scalarMeixnerPoly_symm, scalarMeixnerPoly_eq_sum]
  push_cast; rw [mul_comm]; refine congrArg (· * _) (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, hev]; ring

private lemma meixnerPochNegC_natDegree (m : ℕ) :
    ((ascPochhammer ℂ m).comp (-Polynomial.X)).natDegree = m := by
  rw [Polynomial.natDegree_comp, ascPochhammer_natDegree, Polynomial.natDegree_neg,
    Polynomial.natDegree_X, mul_one]

private lemma meixnerRowPolyC_natDegree_le (β c : ℝ) (i : ℕ) :
    (meixnerRowPolyC β c i).natDegree ≤ i :=
  (Polynomial.natDegree_C_mul_le _ _).trans <| Polynomial.natDegree_sum_le_of_forall_le _ _
    fun m hm ↦ (Polynomial.natDegree_C_mul_le _ _).trans <|
      (meixnerPochNegC_natDegree m).le.trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))

private lemma meixnerRowPolyC_coeff_self (β c : ℝ) (i : ℕ) :
    (meixnerRowPolyC β c i).coeff i = ((((ascPochhammer ℝ i).eval β)⁻¹ * (1 - 1 / c) ^ i *
      meixnerNorm β c i ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  rw [meixnerRowPolyC, Polynomial.coeff_C_mul, ← Polynomial.lcoeff_apply, map_sum,
    Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (lt_add_one i))]
  · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
    have hcoeff : ((ascPochhammer ℂ i).comp (-Polynomial.X)).coeff i = (-1 : ℂ) ^ i := by
      conv_lhs => arg 2; rw [← meixnerPochNegC_natDegree i]
      rw [Polynomial.coeff_natDegree, Polynomial.comp_neg_X_leadingCoeff_eq,
        ascPochhammer_natDegree, (monic_ascPochhammer ℂ i).leadingCoeff, mul_one]
    have hneg : (Nat.factorial i : ℝ)⁻¹ * (ascPochhammer ℝ i).eval (-(i : ℝ)) * (-1 : ℝ) ^ i =
      1 := by
      rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_self]
      field_simp [Nat.cast_ne_zero.mpr i.factorial_ne_zero]
      rw [← pow_mul, mul_comm i 2, pow_mul]; norm_num
    rw [hcoeff, ← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (by linear_combination (((ascPochhammer ℝ i).eval β)⁻¹ *
      (1 - 1 / c) ^ i * meixnerNorm β c i ^ (-(1 / 2 : ℝ))) * hneg)
  · intro m hm hmi; rw [Polynomial.lcoeff_apply]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_C_mul_le _ _).trans_lt
      ((meixnerPochNegC_natDegree m).trans_lt
        (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hmi)))

private lemma meixnerRowPolyC_deg_and_lead {β c : ℝ} (hβ : 0 < β) (hc0 : 0 < c) (hc1 : c < 1)
    (i : ℕ) :
    (meixnerRowPolyC β c i).natDegree = i ∧ (meixnerRowPolyC β c i).leadingCoeff ≠ 0 := by
  have h1c : 1 - 1 / c ≠ 0 := by
    have : 1 < 1 / c := (one_lt_div hc0).mpr hc1
    linarith
  have hc : (meixnerRowPolyC β c i).coeff i ≠ 0 := by
    rw [meixnerRowPolyC_coeff_self]
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero
      (inv_ne_zero (ascPochhammer_pos i β hβ).ne') (pow_ne_zero i h1c))
      (Real.rpow_pos_of_pos (meixnerNorm_pos hβ hc0 hc1 i) _).ne')
  have hdeg : (meixnerRowPolyC β c i).natDegree = i :=
    le_antisymm (meixnerRowPolyC_natDegree_le β c i) (Polynomial.le_natDegree_of_ne_zero hc)
  exact ⟨hdeg, by rw [Polynomial.leadingCoeff, hdeg]; exact hc⟩

/-- Block Vandermonde invertibility for every `k : ℕ` in the $n \times n$ Meixner family
(`MVOP_algebrav4.tex`, `lines 558–565, 1054–1077`). -/
theorem meixnerTheta_blockVandermonde_isUnit (n : ℕ) {β a : ℝ} (hβ : 0 < β)
    (ha : 0 < a) (k : ℕ) :
    IsUnit (blockVandermonde (meixnerTheta n β a hβ ha) k) := by
  let c := meixnerC a
  have hc0 : 0 < c := meixnerC_pos ha
  have hc1 : c < 1 := meixnerC_lt_one a
  let shift : Polynomial ℂ := Polynomial.C (-((β / 2 : ℝ) : ℂ)) + Polynomial.C 1 * Polynomial.X
  let p : ℕ → Polynomial ℂ := fun i ↦ (meixnerRowPolyC β c i).comp shift
  let μ : ℕ → ℂ := fun s ↦ ((meixnerLambda β s : ℝ) : ℂ)
  have hdeg : ∀ i < n, (p i).natDegree = i := fun i _ ↦ by
    obtain ⟨hd, hl⟩ := meixnerRowPolyC_deg_and_lead hβ hc0 hc1 i
    have hcomp := (comp_linear_deg_and_lead (meixnerRowPolyC β c i)
      (-((β / 2 : ℝ) : ℂ)) 1 one_ne_zero hl).1
    simpa [p, shift, hd] using hcomp
  have hlead : ∀ i < n, (p i).leadingCoeff ≠ 0 := fun i _ ↦ by
    obtain ⟨_, hl⟩ := meixnerRowPolyC_deg_and_lead hβ hc0 hc1 i
    exact (comp_linear_deg_and_lead (meixnerRowPolyC β c i)
      (-((β / 2 : ℝ) : ℂ)) 1 one_ne_zero hl).2
  have hμ : ∀ u v : Fin (n * (k + 1)), u ≠ v → μ u.1 ≠ μ v.1 := by
    intro u v huv heq
    have hr := Complex.ofReal_injective heq
    rw [meixnerLambda_eq, meixnerLambda_eq] at hr
    exact huv (Fin.ext (Nat.cast_injective (add_left_cancel hr)))
  have hV := alternant_blockVandermonde_isUnit (n := n) (N := k) p hdeg hlead μ hμ k le_rfl
  have hcongr : blockVandermonde (meixnerTheta n β a hβ ha) k =
      blockVandermonde (fun j ↦
        alternantL n (fun i s ↦ (p i).eval (μ s)) j *
          (Matrix.diagonal fun i : Fin n ↦ μ (n * j + i.1) ^ n) *
          (alternantL n (fun i s ↦ (p i).eval (μ s)) j)⁻¹) k := by
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    simp only [blockVandermonde_apply]
    have hL : meixnerAlternantL n β c c1.1 =
        alternantL n (fun i s ↦ (p i).eval (μ s)) c1.1 := by
      ext i ℓ
      change meixnerAlternantS β c i.1 (n * c1.1 + ℓ.1) = (p i.1).eval (μ (n * c1.1 + ℓ.1))
      simp only [p, shift, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X, μ, meixnerLambda_eq]
      rw [show -((β / 2 : ℝ) : ℂ) + 1 * ((β / 2 + ((n * c1.1 + ℓ.1 : ℕ) : ℝ) : ℝ) : ℂ) =
          ((n * c1.1 + ℓ.1 : ℕ) : ℂ) by push_cast; ring]
      exact (meixnerRowPolyC_eval β c i.1 (n * c1.1 + ℓ.1)).symm
    have hα : meixnerBlockEig n β c1.1 =
        Matrix.diagonal fun i : Fin n ↦ μ (n * c1.1 + i.1) ^ n := by
      change Matrix.diagonal _ = _
      congr 1; ext i; exact Complex.ofReal_pow _ n
    rw [meixnerTheta_eq_alternantL_conj, hL, hα]
  rw [hcongr]
  exact hV

/-- The $n \times n$ Meixner spectral arguments `(θ_j)` satisfy `SatisfiesBlockVandermonde` for
every truncation level `N` (`MVOP_algebrav4.tex`, `lines 558–565, 1054–1077`). -/
theorem meixnerTheta_satisfiesBlockVandermonde (n : ℕ) {β a : ℝ} (hβ : 0 < β)
    (ha : 0 < a) (N : ℕ) :
    SatisfiesBlockVandermonde N (meixnerTheta n β a hβ ha) :=
  fun k _ _ ↦ meixnerTheta_blockVandermonde_isUnit n hβ ha k

end MeixnerVandermonde

end Papers.arxiv_2510_25948
