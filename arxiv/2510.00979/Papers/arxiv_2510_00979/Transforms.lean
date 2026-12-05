module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Koopman, Rob H. Bisseling, Sven-Bodo
   Scholz, "Category Theory for Supercomputing: The Tensor Product of Linear BSP Algorithms",
   arXiv:2510.00979, https://arxiv.org/abs/2510.00979. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Prod

/-!
# Discrete Fourier Transform, Sequential Four-Step FFT, and Makhoul DCT-II

This module formalizes the sequential transform definitions, multilinear tensor product
factorizations, strided subarray operations, sequential four-step fast Fourier transform
framework, and Makhoul's mirror-extension Discrete Cosine Transform (DCT-II) decomposition in Lean
with standard axioms.

## Main declarations

- `omega`, `omega_pow_eq_exp`, `omega_pow_self`, `omega_pow_mul_self`, `omega_div_eq_pow`,
  `omega_quot_eq_pow`: root of unity $\omega_n = e^{-2\pi i / n}$ and radix identities.
- `halfOmega2n`, `halfOmega2n_eq_omega_four_mul_pow`, `halfOmega2n_sq`,
  `halfOmega2n_mul_omega_pair_eq_cos`: half-phase factor $\omega_{2n}^{k/2}$ and mirror cosine
  identity.
- `dvd_of_sq_dvd`, `dvd_of_sq_dvd_two_mul`: divisibility lemmas $p^2 \mid n \implies p \mid n$ and
  $p^2 \mid 2n \implies p \mid n$.
- `dft1D`, `dft1D_eq_zmod_dft`, `dftRankD`, `existsUnique_linear_comp_tprod_eq`,
  `piTensorMap_tprod_eq`, `piTensor_dft1D_eq_dftRankD`: rank-1 and rank-$d$ DFTs, bridge to
  Mathlib's `ZMod.dft`, universal multilinear and functorial tensor diagrams, and tensor product
  factorization $\bigotimes_{l=1}^d F_{n_l}$.
- `stridedSubarray`, `contiguousSubarray`, `stridedSlice`, `stridedIndexEquiv`,
  `stridedSliceLinearEquiv`, `sequentialFourStepFFT`, `sequentialFourStepFFT_eq_dft1D`: subarray
  views, cyclic slice equivalence, and sequential four-step FFT correctness for $p^2 \mid n$.
- `dctII1D`, `dctIIRankD`, `piTensor_dctII1D_eq_dctIIRankD`, `reversalMap`, `concatLinearEquiv`,
  `makhoulExtend`, `makhoulPhaseScale`, `makhoulExtract`, `makhoul_dctII_eq`: rank-1 and rank-$d$
  DCT-II, tensor product factorization $\bigotimes_{l=1}^d C_{n_l}$, and Makhoul's decomposition.

## Source correspondence

- Section 1.1 (`paper.tex`, lines 131–187): `dft1D`, `dft1D_eq_zmod_dft`, `dft1D_apply_zero_freq`,
  `dftRankD`, `existsUnique_linear_comp_tprod_eq`,
  `piTensorMap_tprod_eq`, `piTensorMap_eq_lift_compLinearMap`, `piTensor_dft1D_eq_dftRankD`,
  `piTensor_dft1D_apply_eq_dftRankD`.
- Section 2, sequential part (`paper.tex`, lines 294–336): `stridedSubarray`,
  `contiguous_index_lt`, `contiguousSubarray`, `strided_index_lt`, `dual_strided_index_lt`,
  `stridedSlice`, `stridedIndexEquiv`, `stridedSliceLinearEquiv`, `fourStepStep1`, `fourStepStep2`,
  `fourStepStep3`, `fourStepStep3_strided`, `sequentialFourStepFFT`,
  `sequentialFourStepFFT_strided_apply`, `sequentialFourStepFFT_eq_dft1D`
  (Algorithm 2.1 `\label{chp1:four step sequential}`).
- Section 5.2, sequential part (`paper.tex`, lines 714–768 and line 835): `dctII1D`,
  `dctII1D_apply_real_cos`, `dctII1D_apply_zero_freq`, `dctIIRankD`,
  `dctIIRankD_apply_real_cos`, `piTensor_dctII1D_eq_dctIIRankD`,
  `piTensor_dctII1D_apply_eq_dctIIRankD`, `reversalMap`, `concatLinearEquiv`, `makhoulExtend`,
  `makhoulExtend_apply`, `makhoulPhaseScale`, `makhoulExtract`, `makhoul_dctII_eq`,
  `makhoul_dctII_apply_eq`, `dvd_of_sq_dvd_two_mul` (Algorithm 5.2 `\label{alg:dct:tensor}`).

## Formalization notes

None.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2510_00979

/-! ### Roots of unity, half-phase factors, and divisibility -/

/-- The complex $n$-th root of unity $\omega_n = e^{-2\pi i / n}$ used in the forward Discrete
Fourier Transform. -/
noncomputable def omega (n : ℕ) : ℂ :=
  Complex.exp (-2 * ↑Real.pi * Complex.I / ↑n)

/-- Unfolding identity for `omega`. -/
theorem omega_def (n : ℕ) : omega n = Complex.exp (-2 * ↑Real.pi * Complex.I / ↑n) := rfl

/-- `omega n` is always nonzero. -/
theorem omega_ne_zero (n : ℕ) : omega n ≠ 0 := Complex.exp_ne_zero _

/-- At $n = 0$, `omega 0 = 1` by division by zero in `ℂ`. -/
@[simp, grind =]
theorem omega_zero : omega 0 = 1 := by simp [omega]

/-- At $n = 1$, $\omega_1 = e^{-2\pi i} = 1$. -/
@[simp, grind =]
theorem omega_one : omega 1 = 1 := by
  rw [omega_def, Nat.cast_one, div_one]
  have h : -2 * (↑Real.pi : ℂ) * Complex.I = ((-1 : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I (-1)

/-- Explicit exponential formula for powers $\omega_n^m = e^{-2\pi i m / n}$. -/
theorem omega_pow_eq_exp (n m : ℕ) :
    omega n ^ m = Complex.exp (-2 * ↑Real.pi * Complex.I * ↑m / ↑n) := by
  rw [omega_def, ← Complex.exp_nat_mul]; congr 1; ring

/-- For $n > 0$, $\omega_n^n = 1$. -/
@[simp, grind =]
theorem omega_pow_self {n : ℕ} (hn : 0 < n) : omega n ^ n = 1 := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [omega_pow_eq_exp, mul_div_cancel_right₀ _ hn_ne]
  have h : -2 * (↑Real.pi : ℂ) * Complex.I = ((-1 : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I (-1)

/-- For $n > 0$ and any $m \in \mathbb{N}$, $\omega_n^{m n} = 1$. -/
@[simp, grind =]
theorem omega_pow_mul_self {n : ℕ} (hn : 0 < n) (m : ℕ) : omega n ^ (m * n) = 1 := by
  rw [mul_comm, pow_mul, omega_pow_self hn, one_pow]

/-- For $n > 0$ and any $m \in \mathbb{N}$, $\omega_n^{n m} = 1$. -/
@[simp, grind =]
theorem omega_pow_self_mul {n : ℕ} (hn : 0 < n) (m : ℕ) : omega n ^ (n * m) = 1 := by
  rw [pow_mul, omega_pow_self hn, one_pow]

/-- Periodicity of powers of $\omega_n$ modulo multiples of $n > 0$. -/
theorem omega_pow_add_mul_self {n : ℕ} (hn : 0 < n) (a m : ℕ) :
    omega n ^ (a + m * n) = omega n ^ a := by
  rw [pow_add, omega_pow_mul_self hn, mul_one]

/-- When $p > 0$ and $p \mid n$, the $(n/p)$-th root of unity satisfies $\omega_{n/p} = \omega_n^p$.
-/
theorem omega_div_eq_pow {n p : ℕ} (hp : 0 < p) (hdvd : p ∣ n) :
    omega (n / p) = omega n ^ p := by
  rcases hdvd with ⟨q, rfl⟩
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [Nat.mul_div_cancel_left q hp, omega_def, omega_pow_eq_exp, Nat.cast_mul]
  congr 1
  have h : -2 * (↑Real.pi : ℂ) * Complex.I * ↑p = ↑p * (-2 * ↑Real.pi * Complex.I) := by ring
  rw [h, mul_div_mul_left _ _ hp_ne]

/-- When $n > 0$ and $p \mid n$, the $p$-th root of unity satisfies $\omega_p = \omega_n^{n/p}$. -/
theorem omega_quot_eq_pow {n p : ℕ} (hn : 0 < n) (hdvd : p ∣ n) :
    omega p = omega n ^ (n / p) := by
  rcases hdvd with ⟨q, rfl⟩
  have hp : 0 < p := Nat.pos_of_ne_zero fun hp0 ↦ by simp [hp0] at hn
  have hq : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by simp [hq0] at hn
  rw [Nat.mul_div_cancel_left q hp]
  have hdvd_q : q ∣ p * q := dvd_mul_left q p
  have hdiv : p * q / q = p := Nat.mul_div_cancel p hq
  rw [← omega_div_eq_pow hq hdvd_q, hdiv]

/-- The half-step phase factor $\omega_{2n}^{k/2} = e^{-\pi i k / (2n)}$ appearing in Makhoul's
extraction of the DCT-II from a length-$2n$ DFT. -/
noncomputable def halfOmega2n (n k : ℕ) : ℂ :=
  Complex.exp (-↑Real.pi * Complex.I * ↑k / (2 * ↑n))

/-- Unfolding identity for `halfOmega2n`. -/
theorem halfOmega2n_def (n k : ℕ) :
    halfOmega2n n k = Complex.exp (-↑Real.pi * Complex.I * ↑k / (2 * ↑n)) := rfl

/-- At frequency $k = 0$, the half-phase factor equals $1$. -/
@[simp, grind =]
theorem halfOmega2n_zero (n : ℕ) : halfOmega2n n 0 = 1 := by simp [halfOmega2n]

/-- Identification of $\omega_{2n}^{k/2}$ with $\omega_{4n}^k$. -/
theorem halfOmega2n_eq_omega_four_mul_pow (n k : ℕ) :
    halfOmega2n n k = omega (4 * n) ^ k := by
  rw [halfOmega2n_def, omega_pow_eq_exp]; congr 1; push_cast
  have h : -2 * (↑Real.pi : ℂ) * Complex.I * ↑k / (4 * ↑n) =
      (2 * (-↑Real.pi * Complex.I * ↑k)) / (2 * (2 * ↑n)) := by ring
  rw [h, mul_div_mul_left _ _ two_ne_zero]

/-- Squaring $\omega_{2n}^{k/2}$ recovers $\omega_{2n}^k$. -/
@[simp, grind =]
theorem halfOmega2n_sq (n k : ℕ) : halfOmega2n n k ^ 2 = omega (2 * n) ^ k := by
  rw [halfOmega2n_def, omega_pow_eq_exp, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- Euler cosine identity pairing the $j$-th and $(2n - 1 - j)$-th DFT modes with the half-phase
factor $\frac{1}{2}\omega_{2n}^{k/2}$ for $j < n$. -/
theorem halfOmega2n_mul_omega_pair_eq_cos {n j : ℕ} (hj : j < n) (k : ℕ) :
    (1 / 2 : ℂ) * halfOmega2n n k *
        (omega (2 * n) ^ (j * k) + omega (2 * n) ^ ((2 * n - 1 - j) * k)) =
      Complex.cos (((2 * (j : ℂ) + 1) * (k : ℂ) * ↑Real.pi) / (2 * (n : ℂ))) := by
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hj
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have h2n_ne : (2 * (n : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hn_ne
  set θ : ℂ := ((2 * (j : ℂ) + 1) * (k : ℂ) * ↑Real.pi) / (2 * (n : ℂ))
  have hterm1 : halfOmega2n n k * omega (2 * n) ^ (j * k) = Complex.exp ((-θ) * Complex.I) := by
    rw [halfOmega2n_def, omega_pow_eq_exp, ← Complex.exp_add]; congr 1
    simp only [θ, Nat.cast_mul, Nat.cast_ofNat]; field_simp; ring
  have hsub_cast : ((2 * n - 1 - j : ℕ) : ℂ) = 2 * (n : ℂ) - 1 - (j : ℂ) := by
    have h1 : 1 ≤ 2 * n := by omega
    have h2 : j ≤ 2 * n - 1 := by omega
    rw [Nat.cast_sub h2, Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hterm2 : halfOmega2n n k * omega (2 * n) ^ ((2 * n - 1 - j) * k) =
      Complex.exp (θ * Complex.I) := by
    rw [halfOmega2n_def, omega_pow_eq_exp, ← Complex.exp_add]
    have hexp :
        -↑Real.pi * Complex.I * ↑k / (2 * ↑n) +
          -2 * ↑Real.pi * Complex.I * ↑((2 * n - 1 - j) * k) / ↑(2 * n) =
        θ * Complex.I + ((-(k : ℤ) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      rw [Nat.cast_mul (2 * n - 1 - j) k, hsub_cast, Nat.cast_mul 2 n, Nat.cast_ofNat]
      simp only [θ, Int.cast_neg, Int.cast_natCast]; field_simp; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  calc (1 / 2 : ℂ) * halfOmega2n n k *
        (omega (2 * n) ^ (j * k) + omega (2 * n) ^ ((2 * n - 1 - j) * k))
      = (halfOmega2n n k * omega (2 * n) ^ (j * k) +
          halfOmega2n n k * omega (2 * n) ^ ((2 * n - 1 - j) * k)) / 2 := by ring
    _ = (Complex.exp ((-θ) * Complex.I) + Complex.exp (θ * Complex.I)) / 2 := by
        rw [hterm1, hterm2]
    _ = Complex.cos θ := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring

/-- Square divisibility $p^2 \mid n$ implies divisibility $p \mid n$. -/
theorem dvd_of_sq_dvd {p n : ℕ} (h : p ^ 2 ∣ n) : p ∣ n := by
  rw [sq] at h; exact dvd_of_mul_right_dvd h

/-- If $p^2 \mid 2n$, then $p \mid n$. -/
theorem dvd_of_sq_dvd_two_mul {p n : ℕ} (h : p ^ 2 ∣ 2 * n) : p ∣ n := by
  by_cases heven : 2 ∣ p
  · rcases heven with ⟨q, rfl⟩
    have hdvd_scaled : 2 * ((2 * q) * q) ∣ 2 * n := by
      have hsq : 2 * ((2 * q) * q) = (2 * q) ^ 2 := by ring
      rwa [hsq]
    exact dvd_of_mul_right_dvd (Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2) hdvd_scaled)
  · have hmod : p % 2 = 1 := by omega
    have hcop : Nat.Coprime p 2 := by
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hmod]; decide
    have hp_dvd : p ∣ 2 * n := dvd_trans (dvd_of_sq_dvd (dvd_refl (p ^ 2))) h
    exact hcop.dvd_of_dvd_mul_left hp_dvd

/-! ### Rank-1 and rank-$d$ Discrete Fourier Transforms and tensor product diagrams -/

/-- The rank-1 Discrete Fourier Transform $F_n : \mathbb{C}^n \to \mathbb{C}^n$, sending $x$ to
$y_k = \sum_{j=0}^{n-1} x_j \omega_n^{j k}$. -/
noncomputable def dft1D (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun x k := ∑ j : Fin n, x j * omega n ^ (j.val * k.val)
  map_add' x y := by ext k; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by ext k; simp [mul_assoc, Finset.mul_sum]

/-- Unfolding identity for `dft1D`. -/
theorem dft1D_def (n : ℕ) (x : Fin n → ℂ) :
    dft1D n x = fun k ↦ ∑ j : Fin n, x j * omega n ^ (j.val * k.val) := rfl

/-- Coordinate formula for `dft1D`. -/
@[simp, grind =]
theorem dft1D_apply (n : ℕ) (x : Fin n → ℂ) (k : Fin n) :
    dft1D n x k = ∑ j : Fin n, x j * omega n ^ (j.val * k.val) := rfl

/-- Evaluating `dft1D n` at frequency $k = 0$ yields the sum of the input entries. -/
theorem dft1D_apply_zero_freq {n : ℕ} (hn : 0 < n) (x : Fin n → ℂ) :
    dft1D n x ⟨0, hn⟩ = ∑ j : Fin n, x j := by simp

/-- For every nonzero $n$, `dft1D n` agrees with Mathlib's discrete Fourier transform `ZMod.dft`
under the canonical ring equivalence `ZMod.finEquiv n : Fin n ≃+* ZMod n`. -/
theorem dft1D_eq_zmod_dft (n : ℕ) [NeZero n] (x : Fin n → ℂ) (k : Fin n) :
    dft1D n x k =
      ZMod.dft (fun j : ZMod n ↦ x ((ZMod.finEquiv n).symm j)) (ZMod.finEquiv n k) := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    rw [dft1D_apply, ZMod.dft_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcast :
        -((ZMod.finEquiv (m + 1) j) * (ZMod.finEquiv (m + 1) k)) =
          ((-(↑(j.val * k.val) : ℤ) : ℤ) : ZMod (m + 1)) := by
      have h1 : ZMod.finEquiv (m + 1) j = (j.val : ZMod (m + 1)) :=
        (ZMod.natCast_zmod_val (ZMod.finEquiv (m + 1) j)).symm
      have h2 : ZMod.finEquiv (m + 1) k = (k.val : ZMod (m + 1)) :=
        (ZMod.natCast_zmod_val (ZMod.finEquiv (m + 1) k)).symm
      rw [h1, h2]
      push_cast
      rfl
    have hchar :
        ZMod.stdAddChar (N := m + 1) (-((ZMod.finEquiv (m + 1) j) * (ZMod.finEquiv (m + 1) k))) =
          omega (m + 1) ^ (j.val * k.val) := by
      rw [hcast, ZMod.stdAddChar_coe, omega_pow_eq_exp]
      congr 1; push_cast; ring
    change x j * omega (m + 1) ^ (j.val * k.val) =
      ZMod.stdAddChar (N := m + 1) (-((ZMod.finEquiv (m + 1) j) * (ZMod.finEquiv (m + 1) k))) •
        x ((ZMod.finEquiv (m + 1)).symm (ZMod.finEquiv (m + 1) j))
    rw [RingEquiv.symm_apply_apply, hchar, smul_eq_mul, mul_comm]

/-- The rank-$d$ Discrete Fourier Transform on $n_1 \times \cdots \times n_d$ complex arrays,
sending $X$ to $Y_k = \sum_{j} X_j \prod_{l=0}^{d-1} \omega_{n_l}^{j_l k_l}$. -/
noncomputable def dftRankD {d : ℕ} (n : Fin d → ℕ) :
    (((l : Fin d) → Fin (n l)) → ℂ) →ₗ[ℂ] (((l : Fin d) → Fin (n l)) → ℂ) where
  toFun X k := ∑ j : (l : Fin d) → Fin (n l),
    X j * ∏ l : Fin d, omega (n l) ^ ((j l).val * (k l).val)
  map_add' X Y := by ext k; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c X := by ext k; simp [mul_assoc, Finset.mul_sum]

/-- Unfolding identity for `dftRankD`. -/
theorem dftRankD_def {d : ℕ} (n : Fin d → ℕ) (X : ((l : Fin d) → Fin (n l)) → ℂ) :
    dftRankD n X = fun k ↦ ∑ j : (l : Fin d) → Fin (n l),
      X j * ∏ l : Fin d, omega (n l) ^ ((j l).val * (k l).val) := rfl

/-- Coordinate formula for `dftRankD`. -/
@[simp, grind =]
theorem dftRankD_apply {d : ℕ} (n : Fin d → ℕ)
    (X : ((l : Fin d) → Fin (n l)) → ℂ) (k : (l : Fin d) → Fin (n l)) :
    dftRankD n X k = ∑ j : (l : Fin d) → Fin (n l),
      X j * ∏ l : Fin d, omega (n l) ^ ((j l).val * (k l).val) := rfl

/-- Universal property of the indexed tensor product: for every $R$-multilinear map
$f : \prod_l V_l \to W$, there exists a unique $R$-linear map
$\tilde{f} : (\bigotimes_l V_l) \to W$ such that $\tilde{f} \circ \otimes = f$. -/
theorem existsUnique_linear_comp_tprod_eq {R ι : Type*} [CommSemiring R]
    {V : ι → Type*} [∀ l, AddCommMonoid (V l)] [∀ l, Module R (V l)]
    {W : Type*} [AddCommMonoid W] [Module R W]
    (f : (∀ l, V l) →ₘₗ[R] W) :
    ∃! fTilde : (⨂[R] l, V l) →ₗ[R] W,
      fTilde.compMultilinearMap (PiTensorProduct.tprod R) = f := by
  refine ⟨PiTensorProduct.lift f, ?_, ?_⟩
  · ext v; exact PiTensorProduct.lift.tprod v
  · intro g hg; exact PiTensorProduct.lift.unique fun v ↦ DFunLike.congr_fun hg v

/-- Commutativity of the functorial tensor product diagram on pure tensors:
$(g_1 \otimes \cdots \otimes g_d)(v_1 \otimes \cdots \otimes v_d) = g_1(v_1) \otimes \cdots \otimes
g_d(v_d)$. -/
theorem piTensorMap_tprod_eq {R ι : Type*} [CommSemiring R]
    {V W : ι → Type*} [∀ l, AddCommMonoid (V l)] [∀ l, Module R (V l)]
    [∀ l, AddCommMonoid (W l)] [∀ l, Module R (W l)]
    (g : ∀ l, V l →ₗ[R] W l) (v : ∀ l, V l) :
    PiTensorProduct.map g (⨂ₜ[R] l, v l) = ⨂ₜ[R] l, g l (v l) :=
  PiTensorProduct.map_tprod g v

/-- Construction of the functorial tensor map $\bigotimes_l g_l$ by lifting the composite
multilinear map $\otimes \circ (g_1, \dots, g_d)$ via `PiTensorProduct.lift`. -/
theorem piTensorMap_eq_lift_compLinearMap {R ι : Type*} [CommSemiring R]
    {V W : ι → Type*} [∀ l, AddCommMonoid (V l)] [∀ l, Module R (V l)]
    [∀ l, AddCommMonoid (W l)] [∀ l, Module R (W l)]
    (g : ∀ l, V l →ₗ[R] W l) :
    PiTensorProduct.map g =
      PiTensorProduct.lift ((PiTensorProduct.tprod R).compLinearMap g) := by
  ext v; simp

/-- Transporting a factorwise tensor product of finite function-space linear maps across
`PiTensorProduct.piFunEquiv` evaluates on any array $X$ by multiplying the Kronecker-delta
responses across all axes. -/
private theorem piTensor_piFunEquiv_apply {d : ℕ} (n : Fin d → ℕ)
    (T : ∀ l : Fin d, (Fin (n l) → ℂ) →ₗ[ℂ] (Fin (n l) → ℂ))
    (X : ((l : Fin d) → Fin (n l)) → ℂ)
    (k : (l : Fin d) → Fin (n l)) :
    PiTensorProduct.piFunEquiv (R := ℂ) (fun l : Fin d ↦ Fin (n l))
        (PiTensorProduct.map T
          ((PiTensorProduct.piFunEquiv (R := ℂ) (fun l : Fin d ↦ Fin (n l))).symm X)) k =
      ∑ j : (l : Fin d) → Fin (n l),
        X j * ∏ l : Fin d, T l (Pi.single (j l) 1) (k l) := by
  rw [PiTensorProduct.piFunEquiv_symm_apply, map_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, PiTensorProduct.map_tprod, map_smul, Pi.smul_apply, smul_eq_mul,
    PiTensorProduct.piFunEquiv_tprod_apply]

/-- Pointwise equality identifying the tensor product $\bigotimes_{l=1}^d F_{n_l}$ under
`PiTensorProduct.piFunEquiv` with the rank-$d$ Discrete Fourier Transform `dftRankD n`. -/
theorem piTensor_dft1D_apply_eq_dftRankD {d : ℕ} (n : Fin d → ℕ)
    (X : ((l : Fin d) → Fin (n l)) → ℂ) :
    PiTensorProduct.piFunEquiv (R := ℂ) (fun l : Fin d ↦ Fin (n l))
        (PiTensorProduct.map (fun l ↦ dft1D (n l))
          ((PiTensorProduct.piFunEquiv (R := ℂ) (fun l : Fin d ↦ Fin (n l))).symm X)) =
      dftRankD n X := by
  ext k; rw [piTensor_piFunEquiv_apply, dftRankD_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [dft1D_apply, Fintype.sum_eq_single (j l)]
  · simp
  · intro m hm; simp [Pi.single_eq_of_ne hm]

/-- Linear-map identity showing that transporting $\bigotimes_{l=1}^d F_{n_l}$ along
`PiTensorProduct.piFunEquiv` yields the rank-$d$ Discrete Fourier Transform `dftRankD n`. -/
theorem piTensor_dft1D_eq_dftRankD {d : ℕ} (n : Fin d → ℕ) :
    (PiTensorProduct.piFunEquiv (R := ℂ) (fun l : Fin d ↦ Fin (n l))).toLinearMap ∘ₗ
        PiTensorProduct.map (fun l ↦ dft1D (n l)) ∘ₗ
        (PiTensorProduct.piFunEquiv (R := ℂ) (fun l : Fin d ↦ Fin (n l))).symm.toLinearMap =
      dftRankD n :=
  LinearMap.ext (piTensor_dft1D_apply_eq_dftRankD n)

/-! ### Strided subarrays and the sequential four-step FFT framework -/

/-- Strided subarray extraction $v(a:b:c)$ of length $m$ starting at offset $a$ with stride $b$
from an array $v$ of length $c$. -/
def stridedSubarray {α : Type*} {c : ℕ} (v : Fin c → α) (a b m : ℕ)
    (h : ∀ i < m, a + i * b < c) (i : Fin m) : α :=
  v ⟨a + i.val * b, h i.val i.isLt⟩

/-- Unfolding identity for `stridedSubarray`. -/
theorem stridedSubarray_def {α : Type*} {c : ℕ} (v : Fin c → α) (a b m : ℕ)
    (h : ∀ i < m, a + i * b < c) :
    stridedSubarray v a b m h = fun i ↦ v ⟨a + i.val * b, h i.val i.isLt⟩ := rfl

/-- Evaluation of `stridedSubarray` at index $i$. -/
@[simp, grind =]
theorem stridedSubarray_apply {α : Type*} {c : ℕ} (v : Fin c → α) (a b m : ℕ)
    (h : ∀ i < m, a + i * b < c) (i : Fin m) :
    stridedSubarray v a b m h i = v ⟨a + i.val * b, h i.val i.isLt⟩ := rfl

/-- Index bound $a + i < c$ for $i < b - a$ when $a \le b \le c$. -/
theorem contiguous_index_lt {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (i : Fin (b - a)) : a + i.val < c := by
  calc a + i.val
      < a + (b - a) := Nat.add_lt_add_left i.isLt a
    _ = b := Nat.add_sub_of_le hab
    _ ≤ c := hbc

/-- Contiguous subarray extraction $v(a:b)$ starting at $a$ and ending at $b$ (exclusive) from an
array $v$ of length $c$. -/
def contiguousSubarray {α : Type*} {c : ℕ} (v : Fin c → α) (a b : ℕ)
    (hab : a ≤ b) (hbc : b ≤ c) (i : Fin (b - a)) : α :=
  v ⟨a + i.val, contiguous_index_lt hab hbc i⟩

/-- Evaluation of `contiguousSubarray` at index $i$. -/
@[simp, grind =]
theorem contiguousSubarray_apply {α : Type*} {c : ℕ} (v : Fin c → α) (a b : ℕ)
    (hab : a ≤ b) (hbc : b ≤ c) (i : Fin (b - a)) :
    contiguousSubarray v a b hab hbc i = v ⟨a + i.val, contiguous_index_lt hab hbc i⟩ := rfl

/-- A contiguous subarray $v(a:b)$ agrees with the unit-stride subarray of length $b - a$ starting
at $a$. -/
theorem contiguousSubarray_eq_stridedSubarray {α : Type*} {c : ℕ} (v : Fin c → α) (a b : ℕ)
    (hab : a ≤ b) (hbc : b ≤ c) :
    contiguousSubarray v a b hab hbc =
      stridedSubarray v a 1 (b - a) (fun _ hi ↦ by omega) := by
  ext i; simp

/-- Index bound $s + k p < n$ for $s < p$ and $k < n / p$ when $p \mid n$. -/
theorem strided_index_lt {n p : ℕ} (hdvd : p ∣ n) (s : Fin p) (k : Fin (n / p)) :
    s.val + k.val * p < n := by
  calc s.val + k.val * p
      < p + k.val * p := Nat.add_lt_add_right s.isLt _
    _ = (k.val + 1) * p := by ring
    _ ≤ (n / p) * p := Nat.mul_le_mul_right p (Nat.succ_le_of_lt k.isLt)
    _ = n := Nat.div_mul_cancel hdvd

/-- Dual strided index bound $k + s (n / p) < n$ for $k < n / p$ and $s < p$ when $p \mid n$. -/
theorem dual_strided_index_lt {n p : ℕ} (hdvd : p ∣ n) (k : Fin (n / p)) (s : Fin p) :
    k.val + s.val * (n / p) < n := by
  calc k.val + s.val * (n / p)
      < n / p + s.val * (n / p) := Nat.add_lt_add_right k.isLt _
    _ = (s.val + 1) * (n / p) := by ring
    _ ≤ p * (n / p) := Nat.mul_le_mul_right (n / p) (Nat.succ_le_of_lt s.isLt)
    _ = n := Nat.mul_div_cancel' hdvd

/-- Cyclic strided slice $v(s:p:n)$ of length $n / p$ at residue class $s \in \mathrm{Fin}\,p$ when
$p \mid n$. -/
def stridedSlice {α : Type*} (n p : ℕ) (hdvd : p ∣ n) (s : Fin p) (v : Fin n → α) :
    Fin (n / p) → α :=
  stridedSubarray v s.val p (n / p) (fun k hk ↦ strided_index_lt hdvd s ⟨k, hk⟩)

/-- Evaluation of `stridedSlice` at local index $k$. -/
@[simp, grind =]
theorem stridedSlice_apply {α : Type*} (n p : ℕ) (hdvd : p ∣ n) (s : Fin p)
    (v : Fin n → α) (k : Fin (n / p)) :
    stridedSlice n p hdvd s v k = v ⟨s.val + k.val * p, strided_index_lt hdvd s k⟩ := rfl

/-- Bijection $\mathrm{Fin}\,p \times \mathrm{Fin}\,(n/p) \simeq \mathrm{Fin}\,n$ given by
$(s, k) \mapsto s + k p$ when $p > 0$ and $p \mid n$. -/
def stridedIndexEquiv (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n) :
    Fin p × Fin (n / p) ≃ Fin n where
  toFun sk := ⟨sk.1.val + sk.2.val * p, strided_index_lt hdvd sk.1 sk.2⟩
  invFun q :=
    (⟨q.val % p, Nat.mod_lt q.val hp⟩,
     ⟨q.val / p, Nat.div_lt_of_lt_mul (by rw [mul_comm, Nat.div_mul_cancel hdvd]; exact q.isLt)⟩)
  left_inv := fun ⟨s, k⟩ ↦ by
    ext
    · dsimp only; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.isLt]
    · dsimp only; rw [Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt s.isLt, zero_add]
  right_inv q := by ext; dsimp only; rw [mul_comm, Nat.mod_add_div]

/-- Linear equivalence decomposing `Fin n → R` into $p$ cyclic strided slices
`Fin p → Fin (n / p) → R` when $p > 0$ and $p \mid n$. -/
def stridedSliceLinearEquiv (R : Type*) [Semiring R] (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n) :
    (Fin n → R) ≃ₗ[R] (Fin p → Fin (n / p) → R) where
  toFun v s := stridedSlice n p hdvd s v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f q := f ((stridedIndexEquiv n p hp hdvd).symm q).1
    ((stridedIndexEquiv n p hp hdvd).symm q).2
  left_inv v := by
    ext q; simp only [stridedSlice_apply]; congr 1
    exact (stridedIndexEquiv n p hp hdvd).apply_symm_apply q
  right_inv f := by
    ext s k; simp only [stridedSlice_apply]
    have h := (stridedIndexEquiv n p hp hdvd).symm_apply_apply (s, k)
    have h1 : ((stridedIndexEquiv n p hp hdvd).symm
        ⟨s.val + k.val * p, strided_index_lt hdvd s k⟩).1 = s := congrArg Prod.fst h
    have h2 : ((stridedIndexEquiv n p hp hdvd).symm
        ⟨s.val + k.val * p, strided_index_lt hdvd s k⟩).2 = k := congrArg Prod.snd h
    rw [h1, h2]

/-- Evaluation of `stridedSliceLinearEquiv` at processor $s$ and local index $k$. -/
@[simp, grind =]
theorem stridedSliceLinearEquiv_apply (R : Type*) [Semiring R] (n p : ℕ) (hp : 0 < p)
    (hdvd : p ∣ n) (v : Fin n → R) (s : Fin p) (k : Fin (n / p)) :
    stridedSliceLinearEquiv R n p hp hdvd v s k =
      v ⟨s.val + k.val * p, strided_index_lt hdvd s k⟩ := rfl

/-- First stage of the sequential four-step FFT: apply $F_{n/p}$ to each strided subarray
$x(s:p:n)$ for $s \in \mathrm{Fin}\,p$. -/
noncomputable def fourStepStep1 (n p : ℕ) (hdvd : p ∣ n) (x : Fin n → ℂ) (s : Fin p) :
    Fin (n / p) → ℂ :=
  dft1D (n / p) (stridedSlice n p hdvd s x)

/-- Second stage of the sequential four-step FFT: multiply entry $(s, k)$ by the twiddle factor
$\omega_n^{k s}$. -/
noncomputable def fourStepStep2 (n p : ℕ) (hdvd : p ∣ n) (x : Fin n → ℂ)
    (s : Fin p) (k : Fin (n / p)) : ℂ :=
  omega n ^ (k.val * s.val) * fourStepStep1 n p hdvd x s k

/-- Third stage of the sequential four-step FFT: assemble the intermediate length-$n$ array $y$
satisfying $y(k : n/p : n)_s = x^{(s)}_k$. -/
noncomputable def fourStepStep3 (n p : ℕ) (hp : 0 < p) (hn : 0 < n) (hdvd : p ∣ n)
    (x : Fin n → ℂ) (q : Fin n) : ℂ :=
  have hquot : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hdvd) hp
  fourStepStep2 n p hdvd x
    ⟨q.val / (n / p),
      Nat.div_lt_of_lt_mul (by rw [mul_comm, Nat.mul_div_cancel' hdvd]; exact q.isLt)⟩
    ⟨q.val % (n / p), Nat.mod_lt q.val hquot⟩

/-- Strided read-back identity for the third stage: at index $k + s (n / p)$, `fourStepStep3`
recovers `fourStepStep2 n p hdvd x s k`. -/
@[simp, grind =]
theorem fourStepStep3_strided (n p : ℕ) (hp : 0 < p) (hn : 0 < n) (hdvd : p ∣ n)
    (x : Fin n → ℂ) (s : Fin p) (k : Fin (n / p)) :
    fourStepStep3 n p hp hn hdvd x ⟨k.val + s.val * (n / p), dual_strided_index_lt hdvd k s⟩ =
      fourStepStep2 n p hdvd x s k := by
  have hquot : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hdvd) hp
  simp only [fourStepStep3]
  have hdiv : (k.val + s.val * (n / p)) / (n / p) = s.val := by
    rw [Nat.add_mul_div_right _ _ hquot, Nat.div_eq_of_lt k.isLt, zero_add]
  have hmod : (k.val + s.val * (n / p)) % (n / p) = k.val := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
  congr 1 <;> ext <;> simp [hdiv, hmod]

/-- Sequential four-step FFT for an array $x$ of length $n > 0$ and radix $p > 0$ satisfying
$p^2 \mid n$, executing the strided length-$(n/p)$ DFTs, twiddle multiplications, stride-$(n/p)$
placement, and strided length-$p$ DFTs. -/
noncomputable def sequentialFourStepFFT (n p : ℕ) (hp : 0 < p) (hn : 0 < n)
    (hdvd : p ^ 2 ∣ n) (x : Fin n → ℂ) : Fin n → ℂ :=
  let hp_dvd : p ∣ n := dvd_of_sq_dvd hdvd
  let hquot : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hp_dvd) hp
  let yMid : Fin n → ℂ := fourStepStep3 n p hp hn hp_dvd x
  fun q ↦
    let k : Fin (n / p) := ⟨q.val % (n / p), Nat.mod_lt q.val hquot⟩
    let c : Fin p := ⟨q.val / (n / p),
      Nat.div_lt_of_lt_mul (by rw [mul_comm, Nat.mul_div_cancel' hp_dvd]; exact q.isLt)⟩
    dft1D p (fun s : Fin p ↦ yMid ⟨k.val + s.val * (n / p), dual_strided_index_lt hp_dvd k s⟩) c

/-- Unfolding identity for `sequentialFourStepFFT` along stride-$(n/p)$ indices $k + c (n/p)$. -/
theorem sequentialFourStepFFT_strided_apply (n p : ℕ) (hp : 0 < p) (hn : 0 < n)
    (hdvd : p ^ 2 ∣ n) (x : Fin n → ℂ) (k : Fin (n / p)) (c : Fin p) :
    sequentialFourStepFFT n p hp hn hdvd x
        ⟨k.val + c.val * (n / p), dual_strided_index_lt (dvd_of_sq_dvd hdvd) k c⟩ =
      dft1D p (fun s : Fin p ↦
        fourStepStep3 n p hp hn (dvd_of_sq_dvd hdvd) x
          ⟨k.val + s.val * (n / p), dual_strided_index_lt (dvd_of_sq_dvd hdvd) k s⟩) c := by
  have hp_dvd : p ∣ n := dvd_of_sq_dvd hdvd
  have hquot : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hp_dvd) hp
  dsimp only [sequentialFourStepFFT]
  have hdiv : (k.val + c.val * (n / p)) / (n / p) = c.val := by
    rw [Nat.add_mul_div_right _ _ hquot, Nat.div_eq_of_lt k.isLt, zero_add]
  have hmod : (k.val + c.val * (n / p)) % (n / p) = k.val := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
  have hf :
      (fun s : Fin p ↦
        fourStepStep3 n p hp hn hp_dvd x
          ⟨(k.val + c.val * (n / p)) % (n / p) + s.val * (n / p),
            dual_strided_index_lt hp_dvd ⟨_, Nat.mod_lt _ hquot⟩ s⟩) =
      (fun s : Fin p ↦
        fourStepStep3 n p hp hn hp_dvd x
          ⟨k.val + s.val * (n / p), dual_strided_index_lt hp_dvd k s⟩) := by
    ext s; congr 1; exact Fin.ext (by dsimp only; rw [hmod])
  rw [hf]
  exact congrArg (dft1D p _) (Fin.ext hdiv)

/-- Correctness of the sequential four-step FFT: for every $n > 0$, $p > 0$ with $p^2 \mid n$, and
$x : \mathrm{Fin}\,n \to \mathbb{C}$, `sequentialFourStepFFT` computes `dft1D n x`. -/
theorem sequentialFourStepFFT_eq_dft1D (n p : ℕ) (hp : 0 < p) (hn : 0 < n)
    (hdvd : p ^ 2 ∣ n) (x : Fin n → ℂ) :
    sequentialFourStepFFT n p hp hn hdvd x = dft1D n x := by
  have hp_dvd : p ∣ n := dvd_of_sq_dvd hdvd
  have hquot : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hp_dvd) hp
  ext q
  set k : Fin (n / p) := ⟨q.val % (n / p), Nat.mod_lt q.val hquot⟩
  set c : Fin p := ⟨q.val / (n / p),
    Nat.div_lt_of_lt_mul (by rw [mul_comm, Nat.mul_div_cancel' hp_dvd]; exact q.isLt)⟩
  have hq_eq : (⟨k.val + c.val * (n / p), dual_strided_index_lt hp_dvd k c⟩ : Fin n) = q := by
    ext; dsimp only [k, c]; rw [mul_comm, Nat.mod_add_div]
  rw [← hq_eq, sequentialFourStepFFT_strided_apply]
  simp only [fourStepStep3_strided, fourStepStep2, fourStepStep1, dft1D_apply, stridedSlice_apply]
  have hlhs :
      (∑ s : Fin p,
        omega n ^ (k.val * s.val) *
          (∑ j : Fin (n / p), x ⟨s.val + j.val * p, strided_index_lt hp_dvd s j⟩ *
            omega (n / p) ^ (j.val * k.val)) *
          omega p ^ (s.val * c.val)) =
      ∑ s : Fin p, ∑ j : Fin (n / p),
        x ⟨s.val + j.val * p, strided_index_lt hp_dvd s j⟩ *
          omega n ^ ((s.val + j.val * p) * (k.val + c.val * (n / p))) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : omega (n / p) ^ (j.val * k.val) = omega n ^ (p * (j.val * k.val)) := by
      rw [omega_div_eq_pow hp hp_dvd, ← pow_mul]
    have h2 : omega p ^ (s.val * c.val) = omega n ^ ((n / p) * (s.val * c.val)) := by
      rw [omega_quot_eq_pow hn hp_dvd, ← pow_mul]
    have hexp : (s.val + j.val * p) * (k.val + c.val * (n / p)) =
        (k.val * s.val + p * (j.val * k.val) + (n / p) * (s.val * c.val)) +
          (j.val * c.val) * n := by
      have hmul : p * (n / p) = n := Nat.mul_div_cancel' hp_dvd
      calc (s.val + j.val * p) * (k.val + c.val * (n / p))
          = (k.val * s.val + p * (j.val * k.val) + (n / p) * (s.val * c.val)) +
              (j.val * c.val) * (p * (n / p)) := by ring
        _ = (k.val * s.val + p * (j.val * k.val) + (n / p) * (s.val * c.val)) +
              (j.val * c.val) * n := by rw [hmul]
    rw [h1, h2, hexp, omega_pow_add_mul_self hn, pow_add, pow_add]; ring
  rw [hlhs, ← Fintype.sum_prod_type']
  exact Equiv.sum_comp (stridedIndexEquiv n p hp hp_dvd)
    (fun m : Fin n ↦ x m * omega n ^ (m.val * (k.val + c.val * (n / p))))

/-! ### Rank-1 and rank-$d$ Discrete Cosine Transform (DCT-II) and Makhoul's decomposition -/

/-- The rank-1 Discrete Cosine Transform (DCT-II) $C_n : \mathbb{C}^n \to \mathbb{C}^n$, sending $x$
to $y_k = \sum_{j=0}^{n-1} x_j \cos\frac{(2j + 1) k \pi}{2n}$. -/
noncomputable def dctII1D (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun x k := ∑ j : Fin n,
    x j * Complex.cos (((2 * (j.val : ℂ) + 1) * (k.val : ℂ) * ↑Real.pi) / (2 * (n : ℂ)))
  map_add' x y := by ext k; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by ext k; simp [mul_assoc, Finset.mul_sum]

/-- Unfolding identity for `dctII1D`. -/
theorem dctII1D_def (n : ℕ) (x : Fin n → ℂ) :
    dctII1D n x = fun k ↦ ∑ j : Fin n,
      x j * Complex.cos (((2 * (j.val : ℂ) + 1) * (k.val : ℂ) * ↑Real.pi) / (2 * (n : ℂ))) := rfl

/-- Coordinate formula for `dctII1D`. -/
@[simp, grind =]
theorem dctII1D_apply (n : ℕ) (x : Fin n → ℂ) (k : Fin n) :
    dctII1D n x k = ∑ j : Fin n,
      x j * Complex.cos (((2 * (j.val : ℂ) + 1) * (k.val : ℂ) * ↑Real.pi) / (2 * (n : ℂ))) := rfl

/-- Coordinate formula for `dctII1D` written with real cosines cast to `ℂ`. -/
theorem dctII1D_apply_real_cos (n : ℕ) (x : Fin n → ℂ) (k : Fin n) :
    dctII1D n x k = ∑ j : Fin n,
      x j * ↑(Real.cos (((2 * (j.val : ℝ) + 1) * (k.val : ℝ) * Real.pi) / (2 * (n : ℝ)))) := by
  rw [dctII1D_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.ofReal_cos]; push_cast; rfl

/-- Evaluating `dctII1D n` at frequency $k = 0$ yields the sum of the input entries. -/
theorem dctII1D_apply_zero_freq {n : ℕ} (hn : 0 < n) (x : Fin n → ℂ) :
    dctII1D n x ⟨0, hn⟩ = ∑ j : Fin n, x j := by simp

/-- The rank-$d$ Discrete Cosine Transform (DCT-II) on $n_1 \times \cdots \times n_d$ complex
arrays. -/
noncomputable def dctIIRankD {d : ℕ} (n : Fin d → ℕ) :
    (((l : Fin d) → Fin (n l)) → ℂ) →ₗ[ℂ] (((l : Fin d) → Fin (n l)) → ℂ) where
  toFun X k := ∑ j : (l : Fin d) → Fin (n l),
    X j * ∏ l : Fin d,
      Complex.cos (((2 * ((j l).val : ℂ) + 1) * ((k l).val : ℂ) * ↑Real.pi) / (2 * (n l : ℂ)))
  map_add' X Y := by ext k; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c X := by ext k; simp [mul_assoc, Finset.mul_sum]

/-- Unfolding identity for `dctIIRankD`. -/
theorem dctIIRankD_def {d : ℕ} (n : Fin d → ℕ) (X : ((l : Fin d) → Fin (n l)) → ℂ) :
    dctIIRankD n X = fun k ↦ ∑ j : (l : Fin d) → Fin (n l),
      X j * ∏ l : Fin d,
        Complex.cos (((2 * ((j l).val : ℂ) + 1) * ((k l).val : ℂ) * ↑Real.pi) / (2 * (n l : ℂ))) :=
  rfl

/-- Coordinate formula for `dctIIRankD`. -/
@[simp, grind =]
theorem dctIIRankD_apply {d : ℕ} (n : Fin d → ℕ)
    (X : ((l : Fin d) → Fin (n l)) → ℂ) (k : (l : Fin d) → Fin (n l)) :
    dctIIRankD n X k = ∑ j : (l : Fin d) → Fin (n l),
      X j * ∏ l : Fin d,
        Complex.cos (((2 * ((j l).val : ℂ) + 1) * ((k l).val : ℂ) * ↑Real.pi) / (2 * (n l : ℂ))) :=
  rfl

/-- Coordinate formula for `dctIIRankD` written with real cosines cast to `ℂ`. -/
theorem dctIIRankD_apply_real_cos {d : ℕ} (n : Fin d → ℕ)
    (X : ((l : Fin d) → Fin (n l)) → ℂ) (k : (l : Fin d) → Fin (n l)) :
    dctIIRankD n X k = ∑ j : (l : Fin d) → Fin (n l),
      X j * ∏ l : Fin d, ↑(Real.cos
        (((2 * ((j l).val : ℝ) + 1) * ((k l).val : ℝ) * Real.pi) / (2 * (n l : ℝ)))) := by
  rw [dctIIRankD_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [Complex.ofReal_cos]; push_cast; rfl

/-- Pointwise equality identifying the tensor product $\bigotimes_{l=1}^d C_{n_l}$ under
`PiTensorProduct.piFunEquiv` with the rank-$d$ DCT-II `dctIIRankD n`. -/
theorem piTensor_dctII1D_apply_eq_dctIIRankD {d : ℕ} (n : Fin d → ℕ)
    (X : ((l : Fin d) → Fin (n l)) → ℂ) :
    PiTensorProduct.piFunEquiv (R := ℂ) (fun l : Fin d ↦ Fin (n l))
        (PiTensorProduct.map (fun l ↦ dctII1D (n l))
          ((PiTensorProduct.piFunEquiv (R := ℂ) (fun l : Fin d ↦ Fin (n l))).symm X)) =
      dctIIRankD n X := by
  ext k; rw [piTensor_piFunEquiv_apply, dctIIRankD_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [dctII1D_apply, Fintype.sum_eq_single (j l)]
  · simp
  · intro m hm; simp [Pi.single_eq_of_ne hm]

/-- Linear-map identity showing that transporting $\bigotimes_{l=1}^d C_{n_l}$ along
`PiTensorProduct.piFunEquiv` yields the rank-$d$ DCT-II `dctIIRankD n`. -/
theorem piTensor_dctII1D_eq_dctIIRankD {d : ℕ} (n : Fin d → ℕ) :
    (PiTensorProduct.piFunEquiv (R := ℂ) (fun l : Fin d ↦ Fin (n l))).toLinearMap ∘ₗ
        PiTensorProduct.map (fun l ↦ dctII1D (n l)) ∘ₗ
        (PiTensorProduct.piFunEquiv (R := ℂ) (fun l : Fin d ↦ Fin (n l))).symm.toLinearMap =
      dctIIRankD n :=
  LinearMap.ext (piTensor_dctII1D_apply_eq_dctIIRankD n)

/-- The linear array-reversal map $r : \mathbb{C}^n \to \mathbb{C}^n$ sending $x$ to
$(r(x))_j = x_{n - 1 - j}$. -/
def reversalMap (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun x j := x ⟨n - 1 - j.val, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Unfolding identity for `reversalMap`. -/
theorem reversalMap_def (n : ℕ) (x : Fin n → ℂ) :
    reversalMap n x = fun j ↦ x ⟨n - 1 - j.val, by omega⟩ := rfl

/-- Coordinate formula for `reversalMap`. -/
@[simp, grind =]
theorem reversalMap_apply (n : ℕ) (x : Fin n → ℂ) (j : Fin n) :
    reversalMap n x j = x ⟨n - 1 - j.val, by omega⟩ := rfl

/-- `reversalMap n` is an involution. -/
@[simp]
theorem reversalMap_comp_reversalMap (n : ℕ) :
    (reversalMap n).comp (reversalMap n) = LinearMap.id := by
  apply LinearMap.ext; intro x; ext j
  simp only [LinearMap.comp_apply, reversalMap_apply, LinearMap.id_apply]
  exact congrArg x (Fin.ext (by dsimp only; omega))

/-- Linear isomorphism $\mathbb{C}^n \oplus \mathbb{C}^n \cong \mathbb{C}^{2n}$ placing the first
`Fin n` block in indices $0 \le j < n$ and the second `Fin n` block in indices $n \le j < 2n$. -/
def concatLinearEquiv (n : ℕ) : ((Fin n → ℂ) × (Fin n → ℂ)) ≃ₗ[ℂ] (Fin (2 * n) → ℂ) where
  toFun p j := if h : j.val < n then p.1 ⟨j.val, h⟩ else p.2 ⟨j.val - n, by omega⟩
  map_add' p q := by
    ext j; simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; split_ifs <;> rfl
  map_smul' c p := by
    ext j; simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    split_ifs <;> rfl
  invFun z := (fun k ↦ z ⟨k.val, by omega⟩, fun k ↦ z ⟨n + k.val, by omega⟩)
  left_inv p := by
    ext k
    · simp [k.isLt]
    · have hnot : ¬ n + k.val < n := by omega
      dsimp only; simp only [hnot, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by dsimp only; omega))
  right_inv z := by
    ext j; dsimp only; split_ifs with h
    · rfl
    · exact congrArg z (Fin.ext (by dsimp only; omega))

/-- Piecewise coordinate formula for `concatLinearEquiv`. -/
theorem concatLinearEquiv_apply (n : ℕ) (p : (Fin n → ℂ) × (Fin n → ℂ)) (j : Fin (2 * n)) :
    concatLinearEquiv n p j =
      if h : j.val < n then p.1 ⟨j.val, h⟩ else p.2 ⟨j.val - n, by omega⟩ := rfl

/-- Evaluation of `concatLinearEquiv` on an index $j$ in the lower half $j < n$. -/
theorem concatLinearEquiv_apply_lt (n : ℕ) (p : (Fin n → ℂ) × (Fin n → ℂ))
    (j : Fin (2 * n)) (hj : j.val < n) :
    concatLinearEquiv n p j = p.1 ⟨j.val, hj⟩ := by simp [concatLinearEquiv_apply, hj]

/-- Evaluation of `concatLinearEquiv` on an index $j$ in the upper half $n \le j < 2n$. -/
theorem concatLinearEquiv_apply_ge (n : ℕ) (p : (Fin n → ℂ) × (Fin n → ℂ))
    (j : Fin (2 * n)) (hj : n ≤ j.val) :
    concatLinearEquiv n p j = p.2 ⟨j.val - n, by omega⟩ := by
  have hnot : ¬ j.val < n := by omega
  simp [concatLinearEquiv_apply, hnot]

/-- Evaluation of `concatLinearEquiv` at $\langle k, \dots \rangle$ for $k \in \mathrm{Fin}\,n$. -/
@[simp, grind =]
theorem concatLinearEquiv_apply_cast (n : ℕ) (p : (Fin n → ℂ) × (Fin n → ℂ)) (k : Fin n) :
    concatLinearEquiv n p ⟨k.val, by omega⟩ = p.1 k :=
  concatLinearEquiv_apply_lt n p ⟨k.val, by omega⟩ k.isLt

/-- Evaluation of `concatLinearEquiv` at $\langle n + k, \dots \rangle$. -/
@[simp, grind =]
theorem concatLinearEquiv_apply_add (n : ℕ) (p : (Fin n → ℂ) × (Fin n → ℂ)) (k : Fin n) :
    concatLinearEquiv n p ⟨n + k.val, by omega⟩ = p.2 k := by
  rw [concatLinearEquiv_apply_ge n p ⟨n + k.val, by omega⟩ (Nat.le_add_right n k.val)]
  exact congrArg p.2 (Fin.ext (by dsimp only; omega))

/-- First component of `(concatLinearEquiv n).symm z`. -/
@[simp, grind =]
theorem concatLinearEquiv_symm_fst_apply (n : ℕ) (z : Fin (2 * n) → ℂ) (k : Fin n) :
    ((concatLinearEquiv n).symm z).1 k = z ⟨k.val, by omega⟩ := rfl

/-- Second component of `(concatLinearEquiv n).symm z`. -/
@[simp, grind =]
theorem concatLinearEquiv_symm_snd_apply (n : ℕ) (z : Fin (2 * n) → ℂ) (k : Fin n) :
    ((concatLinearEquiv n).symm z).2 k = z ⟨n + k.val, by omega⟩ := rfl

/-- Makhoul's mirror-extension map $\mathbb{C}^n \to \mathbb{C}^{2n}$ defined as
$\mathrm{concat} \circ (\mathrm{id} \oplus r) \circ \langle \mathrm{id}, \mathrm{id} \rangle$. -/
def makhoulExtend (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] (Fin (2 * n) → ℂ) :=
  (concatLinearEquiv n).toLinearMap ∘ₗ LinearMap.prodMap LinearMap.id (reversalMap n) ∘ₗ
    LinearMap.prod LinearMap.id LinearMap.id

/-- Unfolding identity for `makhoulExtend`. -/
theorem makhoulExtend_def (n : ℕ) :
    makhoulExtend n = ((concatLinearEquiv n).toLinearMap ∘ₗ
      LinearMap.prodMap LinearMap.id (reversalMap n) ∘ₗ
      LinearMap.prod LinearMap.id LinearMap.id) := rfl

/-- Piecewise coordinate formula for `makhoulExtend`: $w_j = x_j$ for $j < n$ and
$w_j = x_{2n - 1 - j}$ for $n \le j < 2n$. -/
theorem makhoulExtend_apply (n : ℕ) (x : Fin n → ℂ) (j : Fin (2 * n)) :
    makhoulExtend n x j =
      if h : j.val < n then x ⟨j.val, h⟩ else x ⟨2 * n - 1 - j.val, by omega⟩ := by
  simp only [makhoulExtend, LinearMap.comp_apply, LinearMap.prod_apply, LinearMap.id_apply,
    LinearMap.prodMap_apply, LinearEquiv.coe_coe, concatLinearEquiv_apply, reversalMap_apply]
  split_ifs with h
  · rfl
  · exact congrArg x (Fin.ext (by dsimp only; omega))

/-- Evaluation of `makhoulExtend` on the lower half $\langle k, \dots \rangle$. -/
@[simp, grind =]
theorem makhoulExtend_apply_cast (n : ℕ) (x : Fin n → ℂ) (k : Fin n) :
    makhoulExtend n x ⟨k.val, by omega⟩ = x k := by simp [makhoulExtend_apply, k.isLt]

/-- Evaluation of `makhoulExtend` on the upper half $\langle n + k, \dots \rangle$. -/
@[simp, grind =]
theorem makhoulExtend_apply_add (n : ℕ) (x : Fin n → ℂ) (k : Fin n) :
    makhoulExtend n x ⟨n + k.val, by omega⟩ = x ⟨n - 1 - k.val, by omega⟩ := by
  have hnot : ¬ n + k.val < n := by omega
  simp only [makhoulExtend_apply, hnot, ↓reduceDIte]
  exact congrArg x (Fin.ext (by dsimp only; omega))

/-- Diagonal half-phase scaling map $\mathbb{C}^n \to \mathbb{C}^n$ multiplying coordinate $k$ by
$\frac{1}{2}\omega_{2n}^{k/2}$. -/
noncomputable def makhoulPhaseScale (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun z k := (1 / 2 : ℂ) * halfOmega2n n k.val * z k
  map_add' y z := by ext k; simp only [Pi.add_apply]; ring
  map_smul' c z := by ext k; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring

/-- Unfolding identity for `makhoulPhaseScale`. -/
theorem makhoulPhaseScale_def (n : ℕ) (z : Fin n → ℂ) :
    makhoulPhaseScale n z = fun k ↦ (1 / 2 : ℂ) * halfOmega2n n k.val * z k := rfl

/-- Coordinate formula for `makhoulPhaseScale`. -/
@[simp, grind =]
theorem makhoulPhaseScale_apply (n : ℕ) (z : Fin n → ℂ) (k : Fin n) :
    makhoulPhaseScale n z k = (1 / 2 : ℂ) * halfOmega2n n k.val * z k := rfl

/-- Makhoul's post-DFT extraction map $\mathbb{C}^{2n} \to \mathbb{C}^n$ defined as
$(\cdot \frac{1}{2}\omega_{2n}^{k/2}) \circ \pi_1 \circ \mathrm{concat}^{-1}$. -/
noncomputable def makhoulExtract (n : ℕ) : (Fin (2 * n) → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
  makhoulPhaseScale n ∘ₗ LinearMap.fst ℂ (Fin n → ℂ) (Fin n → ℂ) ∘ₗ
    (concatLinearEquiv n).symm.toLinearMap

/-- Unfolding identity for `makhoulExtract`. -/
theorem makhoulExtract_def (n : ℕ) :
    makhoulExtract n = (makhoulPhaseScale n ∘ₗ LinearMap.fst ℂ (Fin n → ℂ) (Fin n → ℂ) ∘ₗ
      (concatLinearEquiv n).symm.toLinearMap) := rfl

/-- Coordinate formula for `makhoulExtract`: $y_k = \frac{1}{2}\omega_{2n}^{k/2} z_k$. -/
@[simp, grind =]
theorem makhoulExtract_apply (n : ℕ) (z : Fin (2 * n) → ℂ) (k : Fin n) :
    makhoulExtract n z k = (1 / 2 : ℂ) * halfOmega2n n k.val * z ⟨k.val, by omega⟩ := rfl

/-- Equivalence splitting `Fin (2 * n)` into lower indices `0 .. n - 1` and upper indices
`n .. 2 * n - 1`. -/
private def finTwoMulEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) where
  toFun
    | Sum.inl j => ⟨j.val, by omega⟩
    | Sum.inr j => ⟨n + j.val, by omega⟩
  invFun m := if h : m.val < n then Sum.inl ⟨m.val, h⟩ else Sum.inr ⟨m.val - n, by omega⟩
  left_inv
    | Sum.inl j => by simp [j.isLt]
    | Sum.inr j => by
      have hnot : ¬ n + j.val < n := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
  right_inv m := by
    dsimp only; split_ifs with h
    · rfl
    · exact Fin.ext (by dsimp only; omega)

/-- Order-reversing permutation $j \mapsto n - 1 - j$ on `Fin n`. -/
private def finRevEquiv (n : ℕ) : Fin n ≃ Fin n where
  toFun j := ⟨n - 1 - j.val, by omega⟩
  invFun j := ⟨n - 1 - j.val, by omega⟩
  left_inv j := Fin.ext (by dsimp only; omega)
  right_inv j := Fin.ext (by dsimp only; omega)

/-- Pointwise correctness of Makhoul's DCT-II algorithm: extending $x$ to length $2n$, applying
`dft1D (2 * n)`, and extracting via `makhoulExtract n` computes `dctII1D n x`. -/
theorem makhoul_dctII_apply_eq (n : ℕ) (x : Fin n → ℂ) :
    makhoulExtract n (dft1D (2 * n) (makhoulExtend n x)) = dctII1D n x := by
  ext k
  rw [makhoulExtract_apply, dft1D_apply, dctII1D_apply]
  have hsplit :
      (∑ m : Fin (2 * n), makhoulExtend n x m * omega (2 * n) ^ (m.val * k.val)) =
        (∑ j : Fin n, x j * omega (2 * n) ^ (j.val * k.val)) +
        (∑ j : Fin n, x j * omega (2 * n) ^ ((2 * n - 1 - j.val) * k.val)) := by
    rw [← Equiv.sum_comp (finTwoMulEquiv n), Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [finTwoMulEquiv]
    · simp only [finTwoMulEquiv, Equiv.coe_fn_mk, makhoulExtend_apply_add]
      rw [← Equiv.sum_comp (finRevEquiv n)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj_val : (finRevEquiv n j).val = n - 1 - j.val := rfl
      have hj1 : (⟨n - 1 - (finRevEquiv n j).val, by omega⟩ : Fin n) = j :=
        Fin.ext (by dsimp only; rw [hj_val]; omega)
      have hj2 : n + (finRevEquiv n j).val = 2 * n - 1 - j.val := by rw [hj_val]; omega
      rw [hj1, hj2]
  rw [hsplit, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc (1 / 2 : ℂ) * halfOmega2n n k.val *
        (x j * omega (2 * n) ^ (j.val * k.val) +
          x j * omega (2 * n) ^ ((2 * n - 1 - j.val) * k.val))
      = x j * ((1 / 2 : ℂ) * halfOmega2n n k.val *
          (omega (2 * n) ^ (j.val * k.val) + omega (2 * n) ^ ((2 * n - 1 - j.val) * k.val))) := by
        ring
    _ = x j * Complex.cos (((2 * (j.val : ℂ) + 1) * (k.val : ℂ) * ↑Real.pi) / (2 * (n : ℂ))) := by
        rw [halfOmega2n_mul_omega_pair_eq_cos j.isLt k.val]

/-- Operator-level correctness of Makhoul's linear DCT-II decomposition:
`makhoulExtract n ∘ₗ dft1D (2 * n) ∘ₗ makhoulExtend n = dctII1D n`. -/
theorem makhoul_dctII_eq (n : ℕ) :
    (makhoulExtract n).comp ((dft1D (2 * n)).comp (makhoulExtend n)) = dctII1D n :=
  LinearMap.ext (makhoul_dctII_apply_eq n)

end Papers.arxiv_2510_00979
