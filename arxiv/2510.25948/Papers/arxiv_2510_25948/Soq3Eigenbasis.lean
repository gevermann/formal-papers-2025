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

public import Papers.arxiv_2510_25948.QultrasphericalWeights
public import Papers.arxiv_2510_25948.Soq3Representation

/-!
# $\mathfrak{so}_q(3)$ Eigenbasis, Dual Tridiagonal Action, and Transition Overlaps

Orthonormal eigenbasis diagonalizing $K_1$ and $P = K_1 + b I$, dual tridiagonal action of $K_0$,
and exact $q$-ultraspherical transition overlaps for Section 5 (*Discrete Chebyshev type
polynomials*, `MVOP_algebrav4.tex`, `lines 890–901`) of Labriet–Morey–Vinet, *Algebraic
interpretation of discrete families of matrix valued orthogonal polynomials*
(`arXiv:2510.25948v2`).

## Main declarations
- Normalized eigenbasis `{|φ_j⟩}`: `soq3UnnormPhi`, `soq3Phi`, `soq3Phi_apply`,
  `soq3Phi_zero_pos`, `soq3Phi_norm`, `soq3Phi_orthonormal`, `soq3PhiBasis`, `soq3PhiBasis_apply`.
- Spectral action of `K₁` and `P = K₁ + b I`: `soq3K1_apply_phi`, `soq3P_apply_phi`.
- Dual tridiagonal action of `K₀` and overlaps: `soq3K0_apply_phi`, `soq3_ket_inner_phi`.

## Source correspondence
- `lines 890–893`: `soq3Phi`, `soq3PhiBasis`, `soq3K1_apply_phi`, `soq3P_apply_phi`.
- `lines 894–900`: `soq3K0_apply_phi`, `soq3_ket_inner_phi`.

## Formalization Notes
- None in this module (see `Soq3Representation` and `QultrasphericalWeights`).
-/

@[expose] public section

namespace Papers.arxiv_2510_25948

open Complex Real Polynomial
open scoped InnerProductSpace

/-! ### 1. Orthonormal Eigenbasis, Dual Tridiagonal Action, and Transition Overlaps -/
section Soq3Eigenbasis

/-- Unnormalized `K₁`-eigenvector `u_j` with coordinates `P_k(x_j) / D_k`. -/
noncomputable def soq3UnnormPhi (N d : ℕ) (j : Fin (d + 1)) : Soq3Space d :=
  (EuclideanSpace.equiv (Fin (d + 1)) ℂ).symm fun k ↦
    (((qUltrasphericalPoly N d k.1).eval (soq3Point N d j.1) / soq3Denom N d k.1 : ℝ) : ℂ)

private lemma soq3UnnormPhi_apply (N d : ℕ) (j k : Fin (d + 1)) :
    soq3UnnormPhi N d j k = (((qUltrasphericalPoly N d k.1).eval (soq3Point N d j.1) /
      soq3Denom N d k.1 : ℝ) : ℂ) := rfl

private lemma soq3K1_apply_unnormPhi {N d : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1) (j : Fin (d + 1)) :
    soq3K1 N d (soq3UnnormPhi N d j) = (soq3Lambda N d j.1 : ℂ) • soq3UnnormPhi N d j := by
  ext k; obtain ⟨kv, hkv⟩ := k
  rw [← soq3Ket_inner d ⟨kv, hkv⟩, ← soq3Ket_inner d ⟨kv, hkv⟩,
    ← soq3K1_isSymmetric N d (soq3Ket d ⟨kv, hkv⟩), soq3K1_apply_ket, inner_add_left]
  have hterm (P : Prop) [Decidable P] (c : ℝ) (r : P → Fin (d + 1)) :
      ⟪if h : P then (c : ℂ) • soq3Ket d (r h) else 0, soq3UnnormPhi N d j⟫_ℂ =
        ((if h : P then c * ((qUltrasphericalPoly N d (r h).1).eval (soq3Point N d j.1) /
          soq3Denom N d (r h).1) else 0 : ℝ) : ℂ) := by
    by_cases h : P <;> simp only [h, ↓reduceDIte, inner_zero_left, Complex.ofReal_zero]
    simp only [inner_smul_left, Complex.conj_ofReal, soq3Ket_inner, soq3UnnormPhi_apply,
      Complex.ofReal_mul]
  rw [hterm, hterm, inner_smul_right, soq3Ket_inner, soq3UnnormPhi_apply, ← Complex.ofReal_add,
    ← Complex.ofReal_mul]; refine congrArg Complex.ofReal ?_; have hsin := sin_soq3Omega_pos hN
  cases kv with
  | zero =>
    simp only [zero_add, lt_self_iff_false, ↓reduceDIte, add_zero, qUltrasphericalPoly_def,
      qUltraspherical_zero, Polynomial.eval_one, soq3Denom_zero, div_one, mul_one]
    split_ifs with hd
    · simp only [qUltraspherical_one, Polynomial.eval_X, soq3Denom_succ, soq3Denom_zero, one_mul,
        soq3Point_eq_mul_lambda hN]; field_simp [hsin.ne', (soq3Rho_pos hN hdN le_rfl hd).ne']
    · have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      rw [show j.1 = 0 by omega, soq3Lambda_def,
        show soq3Omega N * ((0 : ℕ) + soq3Beta N d) = Real.pi / 2 by
          simp [soq3Omega_def, soq3Beta_def, show d = 0 by omega]; field_simp [hN0],
        Real.cos_pi_div_two, zero_div]
  | succ m =>
    have hmd : m + 1 ≤ d := by omega
    have hD0 := (soq3Denom_pos hN hdN (by omega : m ≤ d)).ne'
    have hD1 := (soq3Denom_pos hN hdN hmd).ne'
    have hρ1 := (soq3Rho_pos hN hdN (by omega : 1 ≤ m + 1) hmd).ne'
    simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]
    have hlow : soq3Rho N d (m + 1) * ((qUltrasphericalPoly N d m).eval (soq3Point N d j.1) /
        soq3Denom N d m) = qUltrasphericalCoeff (soq3Beta N d) (soq3Omega N) (m + 1) *
        (qUltrasphericalPoly N d m).eval (soq3Point N d j.1) /
        (2 * Real.sin (soq3Omega N) * soq3Denom N d (m + 1)) := by
      rw [← qUltrasphericalCoeff_eq_four_sin_sq_mul_rho_sq hN hdN (by omega) hmd, soq3Denom_succ]
      field_simp [hD0, hsin.ne', hρ1]; ring
    have hhigh : (if hm2 : m + 1 + 1 ≤ d then soq3Rho N d (m + 1 + 1) *
        ((qUltrasphericalPoly N d (m + 1 + 1)).eval (soq3Point N d j.1) /
          soq3Denom N d (m + 1 + 1)) else 0) = (qUltrasphericalPoly N d (m + 2)).eval
          (soq3Point N d j.1) / (2 * Real.sin (soq3Omega N) * soq3Denom N d (m + 1)) := by
      split_ifs with hm2
      · rw [soq3Denom_succ]; field_simp [hD1, hsin.ne', (soq3Rho_pos hN hdN (by omega) hm2).ne']
      · rw [show m + 2 = d + 1 by omega,
          qUltrasphericalPoly_eval_root hN hdN (Nat.lt_succ_iff.mp j.isLt)]; simp
    have hrec := congrArg (Polynomial.eval (soq3Point N d j.1))
      (qUltraspherical_add_two (soq3Beta N d) (soq3Omega N) m)
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      ← qUltrasphericalPoly_def] at hrec
    rw [hhigh, hlow]; rw [soq3Point_eq_mul_lambda hN] at hrec ⊢
    field_simp [hD1, hsin.ne']; linarith [hrec]

/-- Normalized `K₁`-eigenvector `|φ_j⟩` (`0 ≤ j ≤ d`, with `(φ_j)₀ > 0`). -/
noncomputable def soq3Phi (N d : ℕ) (j : Fin (d + 1)) : Soq3Space d :=
  (‖soq3UnnormPhi N d j‖⁻¹ : ℂ) • soq3UnnormPhi N d j

private lemma norm_soq3UnnormPhi_pos (N d : ℕ) (j : Fin (d + 1)) :
    0 < ‖soq3UnnormPhi N d j‖ := norm_pos_iff.mpr fun h ↦ by
  have h0 := congrArg (fun v : Soq3Space d ↦ v 0) h
  simp [soq3UnnormPhi_apply, qUltrasphericalPoly_def, qUltraspherical_zero, soq3Denom_zero] at h0

/-- Coordinate formula for `soq3Phi N d j`. -/
theorem soq3Phi_apply (N d : ℕ) (j k : Fin (d + 1)) :
    soq3Phi N d j k = ((‖soq3UnnormPhi N d j‖⁻¹ *
      ((qUltrasphericalPoly N d k.1).eval (soq3Point N d j.1) / soq3Denom N d k.1) : ℝ) : ℂ) := by
  simp [soq3Phi, soq3UnnormPhi_apply]

/-- Sign normalization of `|φ_j⟩`: real positive `0`-th coordinate `(φ_j)₀ > 0`. -/
theorem soq3Phi_zero_pos (N d : ℕ) (j : Fin (d + 1)) :
    0 < (soq3Phi N d j 0).re ∧ (soq3Phi N d j 0).im = 0 := by
  rw [soq3Phi_apply]
  simp [qUltrasphericalPoly_def, qUltraspherical_zero, soq3Denom_zero, norm_soq3UnnormPhi_pos N d j]

/-- Unit normalization `‖|φ_j⟩‖ = 1`. -/
theorem soq3Phi_norm (N d : ℕ) (j : Fin (d + 1)) : ‖soq3Phi N d j‖ = 1 := by
  rw [soq3Phi, norm_smul, norm_inv, Complex.norm_real, norm_norm,
    inv_mul_cancel₀ (norm_soq3UnnormPhi_pos N d j).ne']

/-- Eigenvalue equation `K₁ |φ_j⟩ = λ_j |φ_j⟩` (`line 890`). -/
theorem soq3K1_apply_phi {N d : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1) (j : Fin (d + 1)) :
    soq3K1 N d (soq3Phi N d j) = (soq3Lambda N d j.1 : ℂ) • soq3Phi N d j := by
  rw [soq3Phi, LinearMap.map_smul, soq3K1_apply_unnormPhi hN hdN j, smul_comm]

/-- Spectrum of `P = K₁ + b I`: `P |φ_j⟩ = (λ_j + b) |φ_j⟩` (`line 892`). -/
theorem soq3P_apply_phi {N d : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1) (b : ℝ) (j : Fin (d + 1)) :
    soq3P N d b (soq3Phi N d j) = ((soq3Lambda N d j.1 + b : ℝ) : ℂ) • soq3Phi N d j := by
  simp only [soq3P_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    soq3K1_apply_phi hN hdN j, Complex.ofReal_add, add_smul]

/-- Orthonormality of `{|φ_j⟩}` for `2 ≤ N`, `d ≤ N - 1`. -/
theorem soq3Phi_orthonormal {N d : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1) :
    Orthonormal ℂ (soq3Phi N d) := by
  rw [orthonormal_iff_ite]; intro i j; split_ifs with hij
  · subst hij; simp [inner_self_eq_norm_sq_to_K, soq3Phi_norm]
  · have hsym := soq3K1_isSymmetric N d (soq3Phi N d i) (soq3Phi N d j)
    rw [soq3K1_apply_phi hN hdN i, soq3K1_apply_phi hN hdN j, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal] at hsym
    have hne : (soq3Lambda N d i.1 - soq3Lambda N d j.1 : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero]
      exact sub_ne_zero.mpr fun h ↦ hij (soq3Lambda_injOn hN hdN h)
    exact mul_left_cancel₀ hne (by rw [mul_zero]; linear_combination hsym)

/-- Orthonormal eigenbasis `soq3PhiBasis` of `Soq3Space d` diagonalizing `K₁` and `P`. -/
noncomputable def soq3PhiBasis {N d : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1) :
    OrthonormalBasis (Fin (d + 1)) ℂ (Soq3Space d) :=
  OrthonormalBasis.mk (soq3Phi_orthonormal hN hdN) (by
    rw [← coe_basisOfOrthonormalOfCardEqFinrank (soq3Phi_orthonormal hN hdN) (by simp)]
    exact (basisOfOrthonormalOfCardEqFinrank (soq3Phi_orthonormal hN hdN) (by simp)).span_eq.ge)

@[simp] theorem soq3PhiBasis_apply {N d : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1) (j : Fin (d + 1)) :
    soq3PhiBasis hN hdN j = soq3Phi N d j :=
  congrFun (OrthonormalBasis.coe_mk (soq3Phi_orthonormal hN hdN) _) j

private lemma eq_of_inner_phi {N d : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1) {u v : Soq3Space d}
    (h : ∀ i, ⟪soq3Phi N d i, u⟫_ℂ = ⟪soq3Phi N d i, v⟫_ℂ) : u = v := by
  rw [← (soq3PhiBasis hN hdN).sum_repr' u, ← (soq3PhiBasis hN hdN).sum_repr' v]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [soq3PhiBasis_apply, h i]

private noncomputable def soq3J (d : ℕ) : Soq3Space d →ₗ[ℂ] Soq3Space d :=
  (soq3Ket d).toBasis.constr ℂ fun k ↦ soq3Ket d ⟨d - k.1, by omega⟩

private lemma soq3J_apply_ket (d : ℕ) (k : Fin (d + 1)) :
    soq3J d (soq3Ket d k) = soq3Ket d ⟨d - k.1, by omega⟩ :=
  (soq3Ket d).toBasis.constr_basis ℂ _ k

private lemma soq3J_isSymmetric (d : ℕ) : (soq3J d).IsSymmetric := by
  refine soq3_isSymmetric_of_ket _ fun i j ↦ ?_
  simp only [soq3J_apply_ket, orthonormal_iff_ite.mp (soq3Ket d).orthonormal, Fin.ext_iff]
  split_ifs with h1 h2 <;> simp_all <;> omega

private lemma soq3J_sq (d : ℕ) (v : Soq3Space d) : soq3J d (soq3J d v) = v := by
  suffices h : soq3J d ∘ₗ soq3J d = LinearMap.id from congrArg (· v) h
  refine (soq3Ket d).toBasis.ext fun k ↦ ?_
  simp [soq3J_apply_ket, show (⟨d - (d - k.1), by omega⟩ : Fin (d + 1)) = k from
    Fin.ext (by dsimp; omega)]

private lemma soq3K0_comp_J {N d : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1) :
    soq3K0 N d ∘ₗ soq3J d = -(soq3J d ∘ₗ soq3K0 N d) := by
  refine (soq3Ket d).toBasis.ext fun k ↦ ?_
  simp [soq3J_apply_ket, soq3Lambda_symm hN hdN (Nat.lt_succ_iff.mp k.isLt)]

private lemma soq3K1_comp_J {N d : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1) :
    soq3K1 N d ∘ₗ soq3J d = soq3J d ∘ₗ soq3K1 N d := by
  refine (soq3Ket d).toBasis.ext fun k ↦ ?_
  simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, soq3J_apply_ket,
    soq3K1_apply_ket, map_add]; rw [add_comm]; congr 1
  · by_cases hk : k.1 + 1 ≤ d
    · simp only [hk, show 0 < d - k.1 by omega, ↓reduceDIte, LinearMap.map_smul, soq3J_apply_ket]
      refine congrArg₂ (· • ·) (congrArg Complex.ofReal ?_) (congrArg (soq3Ket d) (Fin.ext ?_))
      · rw [show d - k.1 = d + 1 - (k.1 + 1) by omega]; exact soq3Rho_symm hN hdN hk
      · dsimp; omega
    · simp [hk, show ¬(0 < d - k.1) by omega]
  · by_cases hk0 : 0 < k.1
    · simp only [hk0, show d - k.1 + 1 ≤ d by omega, ↓reduceDIte, LinearMap.map_smul,
        soq3J_apply_ket]
      refine congrArg₂ (· • ·) (congrArg Complex.ofReal ?_) (congrArg (soq3Ket d) (Fin.ext ?_))
      · rw [show d - k.1 + 1 = d + 1 - k.1 by omega]
        exact soq3Rho_symm hN hdN (Nat.lt_succ_iff.mp k.isLt)
      · dsimp; omega
    · simp [hk0, show ¬(d - k.1 + 1 ≤ d) by omega]

private lemma soq3K0_phi_inner_eq_re (N d : ℕ) (i j : Fin (d + 1)) :
    ⟪soq3Phi N d i, soq3K0 N d (soq3Phi N d j)⟫_ℂ =
      ((⟪soq3Phi N d i, soq3K0 N d (soq3Phi N d j)⟫_ℂ).re : ℂ) := by
  refine Complex.ext rfl ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.im_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hk : (soq3K0 N d (soq3Phi N d j)).ofLp k =
      ((soq3Lambda N d k.1 * (soq3Phi N d j k).re : ℝ) : ℂ) := by
    rw [← soq3Ket_inner d k, ← soq3K0_isSymmetric N d, soq3K0_apply_ket, inner_smul_left,
      Complex.conj_ofReal, soq3Ket_inner, soq3Phi_apply N d j k, Complex.ofReal_re]
    push_cast; rfl
  rw [hk, Pi.star_apply, soq3Phi_apply N d i k, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, Complex.ofReal_im]

private lemma soq3K0_phi_inner_tridiag {N d : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1)
    {i j : Fin (d + 1)} (h0 : i ≠ j) (h1 : i.1 + 1 ≠ j.1) (h2 : j.1 + 1 ≠ i.1) :
    ⟪soq3Phi N d i, soq3K0 N d (soq3Phi N d j)⟫_ℂ = 0 := by
  have hbr := congrArg (fun T ↦ ⟪soq3Phi N d i, T (soq3Phi N d j)⟫_ℂ) (soq3_bracket_K1_K2 hN hdN)
  have hK1L (v : Soq3Space d) : ⟪soq3Phi N d i, soq3K1 N d v⟫_ℂ =
      (soq3Lambda N d i.1 : ℂ) * ⟪soq3Phi N d i, v⟫_ℂ := by
    rw [← soq3K1_isSymmetric N d, soq3K1_apply_phi hN hdN i, inner_smul_left, Complex.conj_ofReal]
  simp only [← soq3_bracket_K0_K1, (qBracket_expand (soq3Omega N) _ _).1, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.neg_apply, inner_sub_right,
    inner_smul_right, inner_neg_right, hK1L, soq3K1_apply_phi hN hdN j, LinearMap.map_smul] at hbr
  have hzero : ((soq3Lambda N d i.1 ^ 2 + soq3Lambda N d j.1 ^ 2 -
      2 * Real.cos (soq3Omega N) * soq3Lambda N d i.1 * soq3Lambda N d j.1 - 1 : ℝ) : ℂ) *
      ⟪soq3Phi N d i, soq3K0 N d (soq3Phi N d j)⟫_ℂ = 0 := by
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat, Complex.ofReal_one]; linear_combination -hbr
  exact (mul_eq_zero.mp hzero).resolve_left (Complex.ofReal_ne_zero.mpr (soq3Lambda_nonadj_ne hN hdN
    (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp j.isLt) (fun h ↦ h0 (Fin.ext h)) h1 h2))

private lemma soq3K0_phi_inner_diag {N d : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1) (j : Fin (d + 1)) :
    ⟪soq3Phi N d j, soq3K0 N d (soq3Phi N d j)⟫_ℂ = 0 := by
  let c : ℂ := ⟪soq3Phi N d j, soq3J d (soq3Phi N d j)⟫_ℂ
  have hJphi : soq3J d (soq3Phi N d j) = c • soq3Phi N d j := by
    rw [← (soq3PhiBasis hN hdN).sum_repr' (soq3J d (soq3Phi N d j))]; simp_rw [soq3PhiBasis_apply]
    refine Finset.sum_eq_single j (fun i _ hij ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j) h)
    have hL : (soq3Lambda N d i.1 : ℂ) * ⟪soq3Phi N d i, soq3J d (soq3Phi N d j)⟫_ℂ =
        ⟪soq3Phi N d i, soq3K1 N d (soq3J d (soq3Phi N d j))⟫_ℂ := by
      rw [← soq3K1_isSymmetric N d, soq3K1_apply_phi hN hdN i, inner_smul_left, Complex.conj_ofReal]
    have hR : (soq3Lambda N d j.1 : ℂ) * ⟪soq3Phi N d i, soq3J d (soq3Phi N d j)⟫_ℂ =
        ⟪soq3Phi N d i, soq3K1 N d (soq3J d (soq3Phi N d j))⟫_ℂ := by
      rw [← LinearMap.comp_apply, soq3K1_comp_J hN hdN, LinearMap.comp_apply,
        soq3K1_apply_phi hN hdN j, LinearMap.map_smul, inner_smul_right]
    have hne : (soq3Lambda N d i.1 - soq3Lambda N d j.1 : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero]
      exact sub_ne_zero.mpr fun h ↦ hij (soq3Lambda_injOn hN hdN h)
    have h0 : ⟪soq3Phi N d i, soq3J d (soq3Phi N d j)⟫_ℂ = 0 :=
      mul_left_cancel₀ hne (by rw [mul_zero]; linear_combination hL - hR)
    rw [h0, zero_smul]
  have hc1 : starRingEnd ℂ c * c = 1 := by
    have h1 : ⟪soq3J d (soq3Phi N d j), soq3J d (soq3Phi N d j)⟫_ℂ = 1 := by
      rw [← soq3J_isSymmetric d, soq3J_sq]; simp [inner_self_eq_norm_sq_to_K, soq3Phi_norm]
    rw [hJphi, inner_smul_left, inner_smul_right] at h1
    simpa [inner_self_eq_norm_sq_to_K, soq3Phi_norm] using h1
  have hneg : ⟪soq3Phi N d j, soq3K0 N d (soq3Phi N d j)⟫_ℂ =
      -⟪soq3Phi N d j, soq3K0 N d (soq3Phi N d j)⟫_ℂ := calc
    _ = (starRingEnd ℂ c * c) * ⟪soq3Phi N d j, soq3K0 N d (soq3Phi N d j)⟫_ℂ := by
        rw [hc1, one_mul]
    _ = ⟪soq3Phi N d j, soq3J d (soq3K0 N d (soq3J d (soq3Phi N d j)))⟫_ℂ := by
        rw [← soq3J_isSymmetric d, hJphi, inner_smul_left, LinearMap.map_smul, inner_smul_right]
        ring
    _ = -⟪soq3Phi N d j, soq3K0 N d (soq3Phi N d j)⟫_ℂ := by
        rw [← LinearMap.comp_apply (soq3K0 N d), soq3K0_comp_J hN hdN]; simp [soq3J_sq]
  exact (mul_eq_zero.mp (show (2 : ℂ) * ⟪soq3Phi N d j, soq3K0 N d (soq3Phi N d j)⟫_ℂ = 0 by
    linear_combination hneg)).resolve_left (by norm_num)

private lemma soq3_phi_zero_recurrence {N d : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1)
    (j : Fin (d + 1)) (hj : j.1 + 1 ≤ d) (g1 g0 : ℝ)
    (hg : soq3K0 N d (soq3Phi N d j) = (g1 : ℂ) • soq3Phi N d ⟨j.1 + 1, by omega⟩ +
      (if hj0 : 0 < j.1 then (g0 : ℂ) • soq3Phi N d ⟨j.1 - 1, by omega⟩ else 0)) :
    g1 * (2 * Real.sin (soq3Omega N * ((j.1 : ℝ) + soq3Beta N d))) *
        (soq3Phi N d ⟨j.1 + 1, by omega⟩ 0).re = (Real.sin (soq3Omega N * ((j.1 : ℝ) +
          2 * soq3Beta N d)) / Real.sin (soq3Omega N)) * (soq3Phi N d j 0).re := by
  have hd1 : 1 ≤ d := by omega
  let k0 : Fin (d + 1) := ⟨0, by omega⟩; let k1 : Fin (d + 1) := ⟨1, by omega⟩
  have hsin := (sin_soq3Omega_pos hN).ne'; have hρ1 := (soq3Rho_pos hN hdN le_rfl hd1).ne'
  have hphi0 (r : Fin (d + 1)) : ⟪soq3Ket d k0, soq3Phi N d r⟫_ℂ = ((soq3Phi N d r 0).re : ℂ) := by
    rw [soq3Ket_inner, show k0 = 0 from rfl, soq3Phi_apply, Complex.ofReal_re]
  have hphi1 (r : Fin (d + 1)) : ⟪soq3Ket d k1, soq3Phi N d r⟫_ℂ =
      (((soq3Lambda N d r.1 / soq3Rho N d 1) * (soq3Phi N d r 0).re : ℝ) : ℂ) := by
    rw [soq3Ket_inner, soq3Phi_apply, show (soq3Phi N d r 0).re = ‖soq3UnnormPhi N d r‖⁻¹ by
      rw [soq3Phi_apply]; simp [qUltrasphericalPoly_def, qUltraspherical_zero, soq3Denom_zero]]
    congr 1; simp only [k1, qUltrasphericalPoly_def, qUltraspherical_one, Polynomial.eval_X,
      soq3Denom_succ, soq3Denom_zero, one_mul, soq3Point_eq_mul_lambda hN]; field_simp [hsin, hρ1]
  let lamPrev : ℝ :=
    Real.cos (soq3Omega N * ((j.1 : ℝ) - 1 + soq3Beta N d)) / Real.sin (soq3Omega N)
  let lhs : ℂ := (soq3Rho N d 1 : ℂ) * ⟪soq3Ket d k1, soq3K0 N d (soq3Phi N d j)⟫_ℂ -
    (lamPrev : ℂ) * ⟪soq3Ket d k0, soq3K0 N d (soq3Phi N d j)⟫_ℂ
  have hL : lhs = (((soq3Lambda N d 1 * soq3Lambda N d j.1 - soq3Lambda N d 0 * lamPrev) *
      (soq3Phi N d j 0).re : ℝ) : ℂ) := by
    simp only [lhs, ← soq3K0_isSymmetric N d (soq3Ket d _), soq3K0_apply_ket, inner_smul_left,
      Complex.conj_ofReal, hphi1, hphi0, show k1.1 = 1 from rfl, show k0.1 = 0 from rfl]
    push_cast; field_simp [hρ1]
  have hR : lhs = ((g1 * (soq3Lambda N d (j.1 + 1) - lamPrev) *
      (soq3Phi N d ⟨j.1 + 1, by omega⟩ 0).re : ℝ) : ℂ) := by
    simp only [lhs, hg, inner_add_right, inner_smul_right, hphi1, hphi0]
    have hvan : (soq3Rho N d 1 : ℂ) * ⟪soq3Ket d k1,
        if hj0 : 0 < j.1 then (g0 : ℂ) • soq3Phi N d ⟨j.1 - 1, by omega⟩ else 0⟫_ℂ -
        (lamPrev : ℂ) * ⟪soq3Ket d k0,
        if hj0 : 0 < j.1 then (g0 : ℂ) • soq3Phi N d ⟨j.1 - 1, by omega⟩ else 0⟫_ℂ = 0 := by
      split_ifs with hj0
      · rw [inner_smul_right, inner_smul_right, hphi1, hphi0,
          show soq3Lambda N d (j.1 - 1) = lamPrev by
            simp [lamPrev, soq3Lambda_def, Nat.cast_sub hj0]]
        push_cast; field_simp [hρ1]; ring
      · simp
    have hmain : (soq3Rho N d 1 : ℂ) * ((g1 : ℂ) * (((soq3Lambda N d (j.1 + 1) / soq3Rho N d 1) *
        (soq3Phi N d ⟨j.1 + 1, by omega⟩ 0).re : ℝ) : ℂ)) -
        (lamPrev : ℂ) * ((g1 : ℂ) * ((soq3Phi N d ⟨j.1 + 1, by omega⟩ 0).re : ℂ)) =
        ((g1 * (soq3Lambda N d (j.1 + 1) - lamPrev) *
          (soq3Phi N d ⟨j.1 + 1, by omega⟩ 0).re : ℝ) : ℂ) := by push_cast; field_simp [hρ1]
    linear_combination hmain + hvan
  have hLR := Complex.ofReal_injective (hL.symm.trans hR)
  rw [soq3Lambda_shift_diff hN d j.1, soq3Lambda_cross_diff hN d j.1] at hLR; linarith

private noncomputable def soq3Gamma (N d k : ℕ) : ℝ :=
  if hk : 1 ≤ k ∧ k ≤ d then
    (⟪soq3Phi N d ⟨k, by omega⟩, soq3K0 N d (soq3Phi N d ⟨k - 1, by omega⟩)⟫_ℂ).re else 0

private lemma inner_phi_ite {N d : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1) (i : Fin (d + 1))
    (P : Prop) [Decidable P] (c : ℝ) (r : P → Fin (d + 1)) :
    ⟪soq3Phi N d i, if h : P then (c : ℂ) • soq3Phi N d (r h) else 0⟫_ℂ =
      if h : P then if i = r h then (c : ℂ) else 0 else 0 := by
  by_cases h : P
  · have ho := orthonormal_iff_ite.mp (soq3Phi_orthonormal hN hdN)
    simp only [h, ↓reduceDIte, inner_smul_right, ho]; split_ifs <;> simp
  · simp [h]

private lemma soq3Gamma_eq {N d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    soq3Gamma N d k =
      (⟪soq3Phi N d ⟨k, by omega⟩, soq3K0 N d (soq3Phi N d ⟨k - 1, by omega⟩)⟫_ℂ).re := by
  simp only [soq3Gamma, hk1, hkd, and_self, ↓reduceDIte]

private lemma soq3K0_gamma_form {N d : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1) (r : Fin (d + 1)) :
    soq3K0 N d (soq3Phi N d r) = (if hr : r.1 + 1 ≤ d then (soq3Gamma N d (r.1 + 1) : ℂ) •
      soq3Phi N d ⟨r.1 + 1, by omega⟩ else 0) + (if hr0 : 0 < r.1 then
        (soq3Gamma N d r.1 : ℂ) • soq3Phi N d ⟨r.1 - 1, by omega⟩ else 0) := by
  refine eq_of_inner_phi hN hdN fun i ↦ ?_; have hr_le := Nat.lt_succ_iff.mp r.isLt
  rw [inner_add_right, inner_phi_ite hN hdN, inner_phi_ite hN hdN]
  have hfirst (hup : i.1 ≠ r.1 + 1) : (if hr : r.1 + 1 ≤ d then
      if i = ⟨r.1 + 1, by omega⟩ then (soq3Gamma N d (r.1 + 1) : ℂ) else 0 else 0) = 0 := by
    split_ifs with hr h <;> [exact absurd (congrArg Fin.val h) hup; rfl; rfl]
  have hsecond (hdn : i.1 + 1 ≠ r.1) : (if hr0 : 0 < r.1 then
      if i = ⟨r.1 - 1, by omega⟩ then (soq3Gamma N d r.1 : ℂ) else 0 else 0) = 0 := by
    split_ifs with hr0 h <;> [exact absurd (congrArg Fin.val h) (by dsimp; omega); rfl; rfl]
  by_cases hi_up : i.1 = r.1 + 1
  · have hr : r.1 + 1 ≤ d := by omega
    have hr1 : (⟨r.1 + 1, by omega⟩ : Fin (d + 1)) = i := Fin.ext hi_up.symm
    have hr0 : (⟨r.1 + 1 - 1, by omega⟩ : Fin (d + 1)) = r := rfl
    rw [hsecond (by omega), add_zero]
    simp only [hr, ↓reduceDIte, hr1, ↓reduceIte, soq3Gamma_eq (by omega : 1 ≤ r.1 + 1) hr, hr0,
      ← soq3K0_phi_inner_eq_re]
  · by_cases hi_dn : i.1 + 1 = r.1
    · have hr0 : 0 < r.1 := by omega
      have hsym : ⟪soq3Phi N d i, soq3K0 N d (soq3Phi N d r)⟫_ℂ =
          ⟪soq3Phi N d r, soq3K0 N d (soq3Phi N d i)⟫_ℂ := by
        rw [← soq3K0_isSymmetric N d, ← inner_conj_symm, soq3K0_phi_inner_eq_re,
          Complex.conj_ofReal, ← soq3K0_phi_inner_eq_re]
      have hd1 : (⟨r.1 - 1, by omega⟩ : Fin (d + 1)) = i := Fin.ext (by dsimp; omega)
      have hr_fin : (⟨r.1, by omega⟩ : Fin (d + 1)) = r := rfl
      rw [hfirst hi_up, zero_add, hsym]
      simp only [hr0, ↓reduceDIte, hd1, ↓reduceIte, soq3Gamma_eq hr0 hr_le, hr_fin,
        ← soq3K0_phi_inner_eq_re]
    · rw [if hir : i = r then hir ▸ soq3K0_phi_inner_diag hN hdN i else
        soq3K0_phi_inner_tridiag hN hdN hir hi_dn (Ne.symm hi_up), hfirst hi_up,
        hsecond hi_dn, add_zero]

private lemma soq3K0_gamma_quad {N d m : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1) (hm : m < d)
    (T : Soq3Space d →ₗ[ℂ] Soq3Space d) (f : ℕ → ℝ)
    (hT : ∀ r : Fin (d + 1), T (soq3Phi N d r) = (f r.1 : ℂ) • soq3Phi N d r) :
    ⟪soq3K0 N d (soq3Phi N d ⟨m, by omega⟩), T (soq3K0 N d (soq3Phi N d ⟨m, by omega⟩))⟫_ℂ =
      ((f (m + 1) * soq3Gamma N d (m + 1) ^ 2 + f (m - 1) * soq3Gamma N d m ^ 2 : ℝ) : ℂ) := by
  have ho := orthonormal_iff_ite.mp (soq3Phi_orthonormal hN hdN)
  have hγ0 : soq3Gamma N d 0 = 0 := by simp [soq3Gamma]
  rw [soq3K0_gamma_form hN hdN ⟨m, by omega⟩]
  simp only [show (⟨m, by omega⟩ : Fin (d + 1)).1 + 1 ≤ d from hm, ↓reduceDIte]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp only [lt_self_iff_false, ↓reduceDIte, add_zero, LinearMap.map_smul, hT, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, ho, ↓reduceIte, mul_one, hγ0]; push_cast; ring
  · have hne : (⟨m + 1, by omega⟩ : Fin (d + 1)) ≠ ⟨m - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [show 0 < (⟨m, by omega⟩ : Fin (d + 1)).1 from hm0, ↓reduceDIte, map_add,
      LinearMap.map_smul, hT, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, ho, hne.symm, hne, ↓reduceIte, mul_zero, add_zero]; push_cast; ring

private lemma soq3K0_gamma_sq {N d k : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1) (hk : k ≤ d + 1) :
    soq3Gamma N d k ^ 2 = soq3Rho N d k ^ 2 := by
  have hγ0 : soq3Gamma N d 0 = 0 := by simp [soq3Gamma]
  have hγ_top : soq3Gamma N d (d + 1) = 0 := by simp [soq3Gamma]
  induction k with
  | zero => simp [hγ0, soq3Rho_zero]
  | succ m ih =>
    rcases eq_or_lt_of_le (by omega : m ≤ d) with hmd | hm
    · rw [hmd, hγ_top, soq3Rho_succ_top (by omega)]
    · have ho := orthonormal_iff_ite.mp (soq3Phi_orthonormal hN hdN)
      let r : Fin (d + 1) := ⟨m, by omega⟩
      have hbr := congrArg (fun T ↦ ⟪soq3Phi N d r, T (soq3Phi N d r)⟫_ℂ) (soq3_bracket_K2_K0 hN)
      simp only [← soq3_bracket_K0_K1, (qBracket_expand (soq3Omega N) _ _).2, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.neg_apply, inner_sub_right,
        inner_smul_right, inner_neg_right, ← soq3K0_isSymmetric N d (soq3Phi N d r),
        soq3K1_apply_phi hN hdN r] at hbr
      have hK0_norm := soq3K0_gamma_quad hN hdN hm LinearMap.id (fun _ ↦ 1) (fun _ ↦ by simp)
      have hK0_K1 := soq3K0_gamma_quad hN hdN hm (soq3K1 N d) (soq3Lambda N d)
        (fun s ↦ soq3K1_apply_phi hN hdN s)
      have hK0_mid : ⟪soq3Phi N d r, soq3K1 N d (soq3K0 N d (soq3K0 N d (soq3Phi N d r)))⟫_ℂ =
          (soq3Lambda N d m : ℂ) * ⟪soq3K0 N d (soq3Phi N d r), soq3K0 N d (soq3Phi N d r)⟫_ℂ := by
        rw [← soq3K1_isSymmetric N d (soq3Phi N d r), soq3K1_apply_phi hN hdN r, inner_smul_left,
          Complex.conj_ofReal, ← soq3K0_isSymmetric N d (soq3Phi N d r)]
      have hK0_r : ⟪soq3K0 N d (soq3Phi N d r), soq3K0 N d ((soq3Lambda N d m : ℂ) •
          soq3Phi N d r)⟫_ℂ = (soq3Lambda N d m : ℂ) *
            ⟪soq3K0 N d (soq3Phi N d r), soq3K0 N d (soq3Phi N d r)⟫_ℂ := by
        rw [LinearMap.map_smul, inner_smul_right]
      dsimp only [r, LinearMap.id_apply, one_mul] at hK0_norm hK0_K1
      rw [hK0_mid, hK0_K1, hK0_r, hK0_norm, show ⟪soq3Phi N d r, soq3Phi N d r⟫_ℂ = 1 by
        rw [ho]; simp] at hbr
      have hre := congrArg Complex.re hbr; dsimp only [r] at hre
      simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, mul_zero, Complex.re_ofNat, Complex.one_re] at hre
      have hd1 : Real.cos (soq3Omega N) * soq3Lambda N d (m + 1) - soq3Lambda N d m =
          -Real.sin (soq3Omega N * ((m : ℝ) + soq3Beta N d + 1)) := by
        have h := soq3_cos_lambda_diff hN ((m : ℝ) + soq3Beta N d) 1 (Or.inl rfl)
        simp only [soq3Lambda_def, Nat.cast_add, Nat.cast_one]
        rw [show (m : ℝ) + 1 + soq3Beta N d = (m : ℝ) + soq3Beta N d + 1 by ring]; linarith [h]
      have hreal : 2 * soq3Gamma N d m ^ 2 * Real.sin (soq3Omega N * ((m : ℝ) + soq3Beta N d - 1)) -
          2 * soq3Gamma N d (m + 1) ^ 2 * Real.sin (soq3Omega N * ((m : ℝ) + soq3Beta N d + 1)) =
          -soq3Lambda N d m := by
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · rw [hγ0] at hre ⊢; linear_combination hre - 2 * soq3Gamma N d 1 ^ 2 * hd1
        · have hd2 : Real.cos (soq3Omega N) * soq3Lambda N d (m - 1) - soq3Lambda N d m =
              Real.sin (soq3Omega N * ((m : ℝ) + soq3Beta N d - 1)) := by
            have h := soq3_cos_lambda_diff hN ((m : ℝ) + soq3Beta N d) (-1) (Or.inr rfl)
            simp only [soq3Lambda_def, Nat.cast_sub hm0, Nat.cast_one]
            rw [show (m : ℝ) - 1 + soq3Beta N d = (m : ℝ) + soq3Beta N d + -1 by ring,
              show (m : ℝ) + soq3Beta N d - 1 = (m : ℝ) + soq3Beta N d + -1 by ring]; linarith [h]
          linear_combination hre - 2 * soq3Gamma N d (m + 1) ^ 2 * hd1 -
            2 * soq3Gamma N d m ^ 2 * hd2
      have hdiag := soq3_diag_identity hN hdN (by omega : m ≤ d); rw [ih (by omega)] at hreal
      have hsin1 := (soq3Rho_sine_pos hN hdN (by omega : 1 ≤ m + 1) hm).2.2.1
      rw [Nat.cast_add, Nat.cast_one, show (m : ℝ) + 1 + soq3Beta N d =
        (m : ℝ) + soq3Beta N d + 1 by ring] at hsin1
      nlinarith [hreal, hdiag, hsin1]

/-- Dual tridiagonal action (`line 896`):
`K₀ |φ_j⟩ = ρ_{j+1} |φ_{j+1}⟩ + ρ_j |φ_{j-1}⟩`. -/
theorem soq3K0_apply_phi {N d : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1) (j : Fin (d + 1)) :
    soq3K0 N d (soq3Phi N d j) =
      (if hj : j.1 + 1 ≤ d then
        (soq3Rho N d (j.1 + 1) : ℂ) • soq3Phi N d ⟨j.1 + 1, by omega⟩ else 0) +
      (if hj0 : 0 < j.1 then
        (soq3Rho N d j.1 : ℂ) • soq3Phi N d ⟨j.1 - 1, by omega⟩ else 0) := by
  have hγ_eq (r : Fin (d + 1)) (hr : r.1 + 1 ≤ d) :
      soq3Gamma N d (r.1 + 1) = soq3Rho N d (r.1 + 1) := by
    have hg := soq3K0_gamma_form hN hdN r; simp only [hr, ↓reduceDIte] at hg
    have hrec := soq3_phi_zero_recurrence hN hdN r hr
      (soq3Gamma N d (r.1 + 1)) (soq3Gamma N d r.1) hg
    have hsub : ((N - d : ℕ) : ℝ) = (N : ℝ) - d := Nat.cast_sub (by omega)
    have hr' : (r.1 : ℝ) + 1 ≤ d := by exact_mod_cast hr
    have hd' : (d : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : d + 1 ≤ N)
    have hsin1 : 0 < Real.sin (soq3Omega N * ((r.1 : ℝ) + soq3Beta N d)) :=
      sin_soq3Omega_mul_pos hN (by simp only [soq3Beta_def, hsub]; linarith)
        (by simp only [soq3Beta_def, hsub]; linarith)
    have hsin2 : 0 < Real.sin (soq3Omega N * ((r.1 : ℝ) + 2 * soq3Beta N d)) :=
      sin_soq3Omega_mul_pos hN (by simp only [soq3Beta_def, hsub]; linarith)
        (by simp only [soq3Beta_def, hsub]; linarith)
    have hrhs : 0 < Real.sin (soq3Omega N * ((r.1 : ℝ) + 2 * soq3Beta N d)) /
        Real.sin (soq3Omega N) * (soq3Phi N d r 0).re :=
      mul_pos (div_pos hsin2 (sin_soq3Omega_pos hN)) (soq3Phi_zero_pos N d r).1
    have hmul : 0 < soq3Gamma N d (r.1 + 1) *
        (2 * Real.sin (soq3Omega N * ((r.1 : ℝ) + soq3Beta N d)) *
          (soq3Phi N d ⟨r.1 + 1, by omega⟩ 0).re) := by linarith [hrec, hrhs]
    have hpos : 0 < soq3Gamma N d (r.1 + 1) := pos_of_mul_pos_left hmul
      (mul_pos (mul_pos two_pos hsin1) (soq3Phi_zero_pos N d ⟨r.1 + 1, by omega⟩).1).le
    exact (sq_eq_sq₀ hpos.le (soq3Rho_pos hN hdN (by omega) hr).le).mp
      (soq3K0_gamma_sq hN hdN (by omega))
  rw [soq3K0_gamma_form hN hdN j]; congr 1
  · split_ifs with hj <;> [rw [hγ_eq j hj]; rfl]
  · split_ifs with hj0
    · have heq := hγ_eq ⟨j.1 - 1, by omega⟩ (by dsimp; omega)
      simp only [Nat.sub_add_cancel hj0] at heq; rw [heq]
    · rfl

/-- Exact transition overlaps (`line 900`):
`⟪|k⟩, |φ_j⟩⟫ = P_k(x_j) h_k^{-1/2} w_j^{1/2}`. -/
theorem soq3_ket_inner_phi {N d : ℕ} (hN : 2 ≤ N) (hdN : d ≤ N - 1) (k j : Fin (d + 1)) :
    ⟪soq3Ket d k, soq3Phi N d j⟫_ℂ =
      (((qUltrasphericalPoly N d k.1).eval (soq3Point N d j.1) *
        (soq3Norm N d k.1) ^ (-(1 / 2 : ℝ)) * (soq3Weight N d j.1) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
  let p : ℕ → ℝ := fun m ↦ if hm : m ≤ d then (soq3Phi N d ⟨m, by omega⟩ 0).re else 0
  have hp_pos (m : ℕ) (hm : m ≤ d) : 0 < p m := by
    simp only [p, hm, ↓reduceDIte]; exact (soq3Phi_zero_pos N d ⟨m, by omega⟩).1
  have hw0 := (soq3Weight_pos hN hdN (by omega : 0 ≤ d)).ne'
  have hratio (m : ℕ) (hm : m + 1 ≤ d) :
      p (m + 1) ^ 2 / p m ^ 2 = soq3Weight N d (m + 1) / soq3Weight N d m := by
    have hg := soq3K0_apply_phi hN hdN ⟨m, by omega⟩; simp only [hm, ↓reduceDIte] at hg
    have hr := soq3_phi_zero_recurrence hN hdN ⟨m, by omega⟩ hm
      (soq3Rho N d (m + 1)) (soq3Rho N d m) hg
    have hsin := (sin_soq3Omega_pos hN).ne'
    have hsq0 := congrArg (· ^ 2) hr; dsimp only at hsq0; field_simp [hsin] at hsq0
    have hρsq := soq3Rho_sq hN hdN (by omega : 1 ≤ m + 1) hm
    have hs := soq3Rho_sine_pos hN hdN (by omega : 1 ≤ m + 1) hm
    rw [Nat.cast_add, Nat.cast_one, show (m : ℝ) + 1 + 2 * soq3Beta N d - 1 =
      m + 2 * soq3Beta N d by ring, show (m : ℝ) + 1 + soq3Beta N d =
      m + soq3Beta N d + 1 by ring, add_sub_cancel_right] at hρsq hs
    have hsq : soq3Rho N d (m + 1) ^ 2 * (4 * Real.sin (soq3Omega N) ^ 2 *
        Real.sin (soq3Omega N * ((m : ℝ) + soq3Beta N d)) ^ 2) * p (m + 1) ^ 2 =
        Real.sin (soq3Omega N * ((m : ℝ) + 2 * soq3Beta N d)) ^ 2 * p m ^ 2 := by
      rw [show p (m + 1) = (soq3Phi N d ⟨m + 1, by omega⟩ 0).re by simp [p, hm],
        show p m = (soq3Phi N d ⟨m, by omega⟩ 0).re by simp [p, show m ≤ d by omega]]
      linear_combination hsq0
    rw [hρsq] at hsq; rw [soq3Weight_ratio hN hdN hm]
    field_simp [(hp_pos m (by omega)).ne', hsin, hs.1.ne', hs.2.1.ne', hs.2.2.1.ne',
      hs.2.2.2.ne'] at hsq ⊢; linear_combination hsq
  let c : ℝ := p 0 ^ 2 / soq3Weight N d 0
  have hprop (m : ℕ) (hm : m ≤ d) : p m ^ 2 = c * soq3Weight N d m := by
    induction m with
    | zero => dsimp only [c]; field_simp [hw0]
    | succ m ih =>
      have h1 := hratio m hm; have h2 := ih (by omega)
      have hwm := (soq3Weight_pos hN hdN (by omega : m ≤ d)).ne'
      dsimp only [c] at h1 h2 ⊢; field_simp [(hp_pos m (by omega)).ne', hwm] at h1
      rw [h2] at h1; field_simp [hwm, hw0] at h1 ⊢; linear_combination h1
  have hparseval : (1 : ℝ) = (c / soq3Denom N d k.1 ^ 2) * soq3Norm N d k.1 := by
    have hp := (soq3PhiBasis hN hdN).sum_sq_norm_inner_right (soq3Ket d k)
    rw [(soq3Ket d).orthonormal.norm_eq_one, one_pow] at hp
    rw [← hp, soq3Norm_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr := Nat.lt_succ_iff.mp r.isLt
    have hinner : ⟪soq3PhiBasis hN hdN r, soq3Ket d k⟫_ℂ =
        ((p r.1 * ((qUltrasphericalPoly N d k.1).eval (soq3Point N d r.1) /
          soq3Denom N d k.1) : ℝ) : ℂ) := by
      rw [soq3PhiBasis_apply, ← inner_conj_symm, soq3Ket_inner, soq3Phi_apply, Complex.conj_ofReal]
      congr 1; simp [p, hr, soq3Phi_apply, qUltrasphericalPoly_def, qUltraspherical_zero,
        soq3Denom_zero]
    rw [hinner, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      show (p r.1 * ((qUltrasphericalPoly N d k.1).eval (soq3Point N d r.1) /
        soq3Denom N d k.1)) ^ 2 = p r.1 ^ 2 * ((qUltrasphericalPoly N d k.1).eval
        (soq3Point N d r.1) ^ 2 / soq3Denom N d k.1 ^ 2) by ring, hprop r.1 hr]; ring
  have hDk := soq3Denom_pos hN hdN (Nat.lt_succ_iff.mp k.isLt)
  have hhk := soq3Norm_pos hN hdN (Nat.lt_succ_iff.mp k.isLt)
  have hwj := soq3Weight_pos hN hdN (Nat.lt_succ_iff.mp j.isLt)
  have hpj := hp_pos j.1 (Nat.lt_succ_iff.mp j.isLt)
  have hsq_eq : (p j.1 / soq3Denom N d k.1) ^ 2 =
      ((soq3Norm N d k.1) ^ (-(1 / 2 : ℝ)) * (soq3Weight N d j.1) ^ (1 / 2 : ℝ)) ^ 2 := by
    have hpar' : p 0 ^ 2 * soq3Norm N d k.1 = soq3Weight N d 0 * soq3Denom N d k.1 ^ 2 := by
      dsimp only [c] at hparseval; field_simp [hhk.ne', hDk.ne', hw0] at hparseval
      exact hparseval.symm
    rw [div_pow, hprop j.1 (Nat.lt_succ_iff.mp j.isLt), mul_pow,
      ← Real.rpow_natCast (soq3Norm N d k.1 ^ _), ← Real.rpow_mul hhk.le,
      ← Real.rpow_natCast (soq3Weight N d j.1 ^ _), ← Real.rpow_mul hwj.le]
    dsimp only [c]; norm_num [Real.rpow_neg_one]; field_simp [hhk.ne', hDk.ne', hw0]; rw [hpar']
  have hval : p j.1 / soq3Denom N d k.1 =
      (soq3Norm N d k.1) ^ (-(1 / 2 : ℝ)) * (soq3Weight N d j.1) ^ (1 / 2 : ℝ) :=
    (sq_eq_sq₀ (div_pos hpj hDk).le (by positivity)).mp hsq_eq
  rw [soq3Ket_inner, soq3Phi_apply]; congr 1
  have hpj_norm : ‖soq3UnnormPhi N d j‖⁻¹ = p j.1 := by
    rw [show p j.1 = (soq3Phi N d j 0).re by simp [p, Nat.lt_succ_iff.mp j.isLt],
      soq3Phi_apply]; simp [qUltrasphericalPoly_def, qUltraspherical_zero, soq3Denom_zero]
  rw [hpj_norm, show p j.1 * ((qUltrasphericalPoly N d k.1).eval (soq3Point N d j.1) /
    soq3Denom N d k.1) = (qUltrasphericalPoly N d k.1).eval (soq3Point N d j.1) *
    (p j.1 / soq3Denom N d k.1) by ring, hval]; ring

end Soq3Eigenbasis

end Papers.arxiv_2510_25948
