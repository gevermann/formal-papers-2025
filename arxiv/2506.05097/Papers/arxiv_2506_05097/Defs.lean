module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Patra, Bihalan Bhattacharya, "A
   study on Heisenberg-Weyl linear maps", arXiv:2506.05097 (v1),
   https://arxiv.org/abs/2506.05097. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Generalized Pauli, Weyl, and Displacement Operators

Foundational definitions and algebraic API for $k$-positivity, unitality, isospectrality,
generalized Pauli shift and phase operators, Weyl operators, and displacement operators on
$B(\mathbb{C}^d) = M_d(\mathbb{C})$.

## Main declarations

* `Papers.arxiv_2506_05097.IsKPositiveMap`: $k$-positivity of a linear map between matrix
  algebras via `Matrix.idTensorMap`.
* `Papers.arxiv_2506_05097.IsUnitalMap`: unitality ($\Phi(I) = I$) of a matrix linear map.
* `Papers.arxiv_2506_05097.IsIsospectral`: spectral equality $\sigma(A) = \sigma(B)$ of
  complex square matrices.
* `Papers.arxiv_2506_05097.omega`: primitive $d$-th root of unity $\exp(2\pi i / d)$.
* `Papers.arxiv_2506_05097.shiftOp`, `Papers.arxiv_2506_05097.phaseOp`: generalized Pauli
  shift $X$ and phase $Z$ matrices on $\mathbb{C}^d$.
* `Papers.arxiv_2506_05097.shiftUnitary`, `Papers.arxiv_2506_05097.phaseUnitary`: unitary
  group elements bundled for $X$ and $Z$.
* `Papers.arxiv_2506_05097.weylOp`: Weyl operators $W_{k,l} = X^l Z^k$.
* `Papers.arxiv_2506_05097.displacementOp`: displacement operators
  $D_{k,l} = \exp(-i\pi k l / d) Z^k X^l$.

## Source correspondence

* `HW_observables.tex` (`arXiv:2506.05097v1`), Section 1
  (lines 77–97), Section 2 (lines 98–128, Eq. `\label{Weyl}`), Section 3 (Definition 3.2,
  lines 324–326), and Section 4 (Eq. `\label{dagger}`).
-/

public section

namespace Papers.arxiv_2506_05097

open scoped Matrix ComplexOrder

/-! ### Map predicates from Section 1 -/

section MapPredicates

variable {m n : Type*}

/-- A $\mathbb{C}$-linear map $\Phi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$ is $k$-positive if
$I_k \otimes \Phi$ (`Matrix.idTensorMap (Fin k) Φ`) is a positive map. -/
def IsKPositiveMap (k : ℕ) (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  Matrix.IsPositiveMap (Matrix.idTensorMap (Fin k) Φ)

theorem isKPositiveMap_def (k : ℕ) (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsKPositiveMap k Φ = Matrix.IsPositiveMap (Matrix.idTensorMap (Fin k) Φ) := by rfl

@[simp]
theorem isKPositiveMap_iff {k : ℕ} {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} :
    IsKPositiveMap k Φ ↔ Matrix.IsPositiveMap (Matrix.idTensorMap (Fin k) Φ) := by rfl

/-- Complete positivity of a matrix linear map is equivalent to $k$-positivity for every
$k \in \mathbb{N}$. -/
theorem isCompletelyPositiveMap_iff_forall_isKPositiveMap
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} :
    Matrix.IsCompletelyPositiveMap Φ ↔ ∀ k : ℕ, IsKPositiveMap k Φ :=
  Matrix.isCompletelyPositiveMap_iff

/-- A linear map $\Phi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$ is unital if it maps the identity
matrix to the identity matrix ($\Phi(I) = I$). -/
def IsUnitalMap [DecidableEq m] [DecidableEq n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  Φ 1 = 1

theorem isUnitalMap_def [DecidableEq m] [DecidableEq n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsUnitalMap Φ = (Φ 1 = 1) := by rfl

@[simp]
theorem isUnitalMap_iff [DecidableEq m] [DecidableEq n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} :
    IsUnitalMap Φ ↔ Φ 1 = 1 := by rfl

/-- Two square complex matrices are isospectral if they have the same spectrum over $\mathbb{C}$
(Definition 3.2 of `arXiv:2506.05097v1`). -/
def IsIsospectral [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) : Prop :=
  spectrum ℂ A = spectrum ℂ B

theorem isIsospectral_def [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) :
    IsIsospectral A B = (spectrum ℂ A = spectrum ℂ B) := by rfl

@[simp]
theorem isIsospectral_iff [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ} :
    IsIsospectral A B ↔ spectrum ℂ A = spectrum ℂ B := by rfl

theorem IsIsospectral.refl [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    IsIsospectral A A := by rfl

theorem IsIsospectral.symm [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (h : IsIsospectral A B) : IsIsospectral B A := by
  exact Eq.symm h

theorem IsIsospectral.trans [Fintype n] [DecidableEq n] {A B C : Matrix n n ℂ}
    (h₁ : IsIsospectral A B) (h₂ : IsIsospectral B C) : IsIsospectral A C := by
  exact Eq.trans h₁ h₂

end MapPredicates

/-! ### Generalized Pauli shift and phase operators -/

/-- The standard root of unity $\omega_d = \exp(2\pi i / d)$. -/
noncomputable def omega (d : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / d)

theorem omega_def (d : ℕ) : omega d = Complex.exp (2 * Real.pi * Complex.I / d) := by rfl

theorem omega_ne_zero (d : ℕ) : omega d ≠ 0 :=
  Complex.exp_ne_zero _

theorem star_omega (d : ℕ) : star (omega d) = (omega d)⁻¹ := by
  rw [omega_def, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast]
  ring

theorem omega_pow_eq_exp (d : ℕ) (n : ℕ) :
    omega d ^ n = Complex.exp (2 * Real.pi * Complex.I * n / d) := by
  rw [omega_def, ← Complex.exp_nat_mul]
  congr 1
  ring

theorem omega_zpow_eq_exp (d : ℕ) (k : ℤ) :
    omega d ^ k = Complex.exp (2 * Real.pi * Complex.I * k / d) := by
  rw [omega_def, ← Complex.exp_int_mul]
  congr 1
  ring

@[simp]
theorem omega_pow_self (d : ℕ) [NeZero d] : omega d ^ d = 1 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [omega_pow_eq_exp, mul_div_cancel_right₀ _ hd, Complex.exp_two_pi_mul_I]

/-- Generalized Pauli shift operator $X$ on $\mathbb{C}^d$, acting on the standard basis by
$X |r\rangle = |r + 1 \pmod d\rangle$. -/
def shiftOp (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j ↦ if (i.val : ZMod d) = (j.val : ZMod d) + 1 then 1 else 0

theorem shiftOp_def (d : ℕ) :
    shiftOp d = Matrix.of fun i j ↦
      if (i.val : ZMod d) = (j.val : ZMod d) + 1 then 1 else 0 := by rfl

@[simp]
theorem shiftOp_apply (d : ℕ) (i j : Fin d) :
    shiftOp d i j = if (i.val : ZMod d) = (j.val : ZMod d) + 1 then 1 else 0 := by rfl

/-- Generalized Pauli phase operator $Z$ on $\mathbb{C}^d$, acting on the standard basis by
$Z |r\rangle = \omega_d^r |r\rangle$. -/
noncomputable def phaseOp (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun r : Fin d ↦ omega d ^ r.val

theorem phaseOp_def (d : ℕ) :
    phaseOp d = Matrix.diagonal fun r : Fin d ↦ omega d ^ r.val := by rfl

@[simp]
theorem phaseOp_apply (d : ℕ) (i j : Fin d) :
    phaseOp d i j = if i = j then omega d ^ i.val else 0 := by
  rw [phaseOp_def, Matrix.diagonal_apply]

private lemma zmod_natCast_inj_fin {d : ℕ} {i j : Fin d}
    (h : (i.val : ZMod d) = (j.val : ZMod d)) : i = j := by
  apply Fin.ext
  have hval := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at hval

private def shiftZModMatrix (d : ℕ) (a : ZMod d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j ↦ if (i.val : ZMod d) = (j.val : ZMod d) + a then 1 else 0

private lemma shiftZModMatrix_zero (d : ℕ) :
    shiftZModMatrix d 0 = 1 := by
  ext i j
  simp only [shiftZModMatrix, Matrix.of_apply, add_zero, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · have hz : (i.val : ZMod d) ≠ (j.val : ZMod d) := fun heq ↦ h (zmod_natCast_inj_fin heq)
    simp [h, hz]

private lemma shiftZModMatrix_mul (d : ℕ) [NeZero d] (a b : ZMod d) :
    shiftZModMatrix d a * shiftZModMatrix d b = shiftZModMatrix d (a + b) := by
  ext i j
  simp only [shiftZModMatrix, Matrix.mul_apply, Matrix.of_apply]
  let m₀ : Fin d := ⟨((j.val : ZMod d) + b).val, ZMod.val_lt _⟩
  have hm₀ : (m₀.val : ZMod d) = (j.val : ZMod d) + b := ZMod.natCast_zmod_val _
  rw [Finset.sum_eq_single m₀]
  · simp only [hm₀, ↓reduceIte, mul_one]
    congr 1
    exact propext ⟨fun h ↦ by rw [h]; ring, fun h ↦ by rw [h]; ring⟩
  · intro m _ hm
    have hne : (m.val : ZMod d) ≠ (j.val : ZMod d) + b := by
      intro heq
      exact hm (zmod_natCast_inj_fin (heq.trans hm₀.symm))
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ m₀) hmem

private lemma shiftZModMatrix_conjTranspose (d : ℕ) (a : ZMod d) :
    (shiftZModMatrix d a)ᴴ = shiftZModMatrix d (-a) := by
  ext i j
  simp only [shiftZModMatrix, Matrix.conjTranspose_apply, Matrix.of_apply]
  split_ifs with h₁ h₂ h₂
  · exact star_one ℂ
  · exfalso; apply h₂; rw [h₁, add_neg_cancel_right]
  · exfalso; apply h₁; rw [h₂, neg_add_cancel_right]
  · exact star_zero ℂ

/-- Action of $X$ on the $r$-th standard basis vector $|r\rangle$:
$X |r\rangle = |(r + 1) \bmod d\rangle$. -/
theorem shiftOp_mulVec_single (d : ℕ) [NeZero d] (r : Fin d) :
    shiftOp d *ᵥ Pi.single r 1 =
      Pi.single ⟨(r.val + 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ 1 := by
  ext i
  rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]
  simp only [Matrix.col_apply, shiftOp_apply]
  have hr' : ((((r.val + 1) % d : ℕ) : ZMod d)) = (r.val : ZMod d) + 1 := by
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
  by_cases h : i = ⟨(r.val + 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩
  · subst h
    rw [Pi.single_eq_same]
    split_ifs with hz
    · rfl
    · exact absurd hr' hz
  · rw [Pi.single_eq_of_ne h]
    split_ifs with hz
    · exact absurd (zmod_natCast_inj_fin (hz.trans hr'.symm)) h
    · rfl

/-- Action of $Z$ on the $r$-th standard basis vector $|r\rangle$:
$Z |r\rangle = \omega_d^r |r\rangle$. -/
theorem phaseOp_mulVec_single (d : ℕ) (r : Fin d) :
    phaseOp d *ᵥ Pi.single r 1 = (omega d ^ r.val) • Pi.single r 1 := by
  ext i
  rw [phaseOp_def, Matrix.mulVec_diagonal, Pi.smul_apply, Pi.single_apply]
  by_cases h : i = r
  · subst h; simp
  · simp [h]

theorem shiftOp_mem_unitaryGroup (d : ℕ) [NeZero d] :
    shiftOp d ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  have heq : shiftOp d = shiftZModMatrix d 1 := rfl
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, heq,
    shiftZModMatrix_conjTranspose, shiftZModMatrix_mul, add_neg_cancel, shiftZModMatrix_zero]

theorem phaseOp_mem_unitaryGroup (d : ℕ) :
    phaseOp d ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, phaseOp_def,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
  by_cases h : i = j
  · subst h
    simp [star_pow, star_omega, mul_inv_cancel₀ (pow_ne_zero _ (omega_ne_zero d))]
  · simp [h]

/-- The generalized Pauli shift operator $X$ bundled as a unitary matrix. -/
def shiftUnitary (d : ℕ) [NeZero d] : Matrix.unitaryGroup (Fin d) ℂ :=
  ⟨shiftOp d, shiftOp_mem_unitaryGroup d⟩

/-- The generalized Pauli phase operator $Z$ bundled as a unitary matrix. -/
noncomputable def phaseUnitary (d : ℕ) : Matrix.unitaryGroup (Fin d) ℂ :=
  ⟨phaseOp d, phaseOp_mem_unitaryGroup d⟩

@[simp]
theorem coe_shiftUnitary (d : ℕ) [NeZero d] :
    (shiftUnitary d : Matrix (Fin d) (Fin d) ℂ) = shiftOp d := by rfl

@[simp]
theorem coe_phaseUnitary (d : ℕ) :
    (phaseUnitary d : Matrix (Fin d) (Fin d) ℂ) = phaseOp d := by rfl

private lemma coe_unitaryGroup_inv {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    ((U⁻¹ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) =
      ((U : Matrix n n ℂ))ᴴ := by
  rfl

private lemma shiftOp_pow_eq_shiftZModMatrix (d : ℕ) [NeZero d] (n : ℕ) :
    shiftOp d ^ n = shiftZModMatrix d n := by
  induction n with
  | zero => simp [shiftZModMatrix_zero]
  | succ m ih =>
    rw [pow_succ, ih]
    change shiftZModMatrix d m * shiftZModMatrix d 1 = shiftZModMatrix d (m + 1 : ℕ)
    rw [shiftZModMatrix_mul, Nat.cast_add, Nat.cast_one]

theorem coe_shiftUnitary_zpow (d : ℕ) [NeZero d] (l : ℤ) :
    ((shiftUnitary d ^ l : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) =
      Matrix.of fun i j ↦ if (i.val : ZMod d) = (j.val : ZMod d) + (l : ZMod d) then 1 else 0 := by
  change ((shiftUnitary d ^ l : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) =
    shiftZModMatrix d (l : ZMod d)
  cases l with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, SubmonoidClass.coe_pow, coe_shiftUnitary,
      shiftOp_pow_eq_shiftZModMatrix, Int.cast_natCast]
  | negSucc n =>
    rw [zpow_negSucc, coe_unitaryGroup_inv, SubmonoidClass.coe_pow, coe_shiftUnitary,
      shiftOp_pow_eq_shiftZModMatrix, shiftZModMatrix_conjTranspose, Int.cast_negSucc]

theorem coe_phaseUnitary_zpow (d : ℕ) (k : ℤ) :
    ((phaseUnitary d ^ k : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) =
      Matrix.diagonal fun r : Fin d ↦ omega d ^ (k * (r.val : ℤ)) := by
  have hpow : ∀ n : ℕ, phaseOp d ^ n =
      Matrix.diagonal fun r : Fin d ↦ omega d ^ ((n : ℤ) * (r.val : ℤ)) := by
    intro n
    induction n with
    | zero => simp [Matrix.diagonal_one]
    | succ m ih =>
      rw [pow_succ, ih, phaseOp_def, Matrix.diagonal_mul_diagonal]
      congr 1; ext r
      rw [← zpow_natCast (omega d) r.val, ← zpow_add₀ (omega_ne_zero d)]
      congr 1; push_cast; ring
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, SubmonoidClass.coe_pow, coe_phaseUnitary, hpow]
  | negSucc n =>
    rw [zpow_negSucc, coe_unitaryGroup_inv, SubmonoidClass.coe_pow, coe_phaseUnitary, hpow,
      Matrix.diagonal_conjTranspose]
    congr 1; ext r
    rw [Pi.star_apply, Complex.star_def, map_zpow₀, ← Complex.star_def, star_omega, inv_zpow,
      ← zpow_neg]
    congr 1

@[simp]
theorem shiftUnitary_pow_self (d : ℕ) [NeZero d] :
    shiftUnitary d ^ d = 1 := by
  apply Subtype.ext
  have h := coe_shiftUnitary_zpow d (d : ℤ)
  rw [zpow_natCast] at h
  rw [h, OneMemClass.coe_one, Int.cast_natCast, ZMod.natCast_self]
  exact shiftZModMatrix_zero d

@[simp]
theorem phaseUnitary_pow_self (d : ℕ) [NeZero d] :
    phaseUnitary d ^ d = 1 := by
  apply Subtype.ext
  have h := coe_phaseUnitary_zpow d (d : ℤ)
  rw [zpow_natCast] at h
  rw [h, OneMemClass.coe_one, ← Matrix.diagonal_one]
  congr 1; ext r
  rw [zpow_mul, zpow_natCast (omega d) d, omega_pow_self, one_zpow]

@[simp]
theorem shiftOp_pow_self (d : ℕ) [NeZero d] : shiftOp d ^ d = 1 := by
  have h := congrArg Subtype.val (shiftUnitary_pow_self d)
  simpa only [SubmonoidClass.coe_pow, coe_shiftUnitary, OneMemClass.coe_one] using h

@[simp]
theorem phaseOp_pow_self (d : ℕ) [NeZero d] : phaseOp d ^ d = 1 := by
  have h := congrArg Subtype.val (phaseUnitary_pow_self d)
  simpa only [SubmonoidClass.coe_pow, coe_phaseUnitary, OneMemClass.coe_one] using h

/-- Fundamental Weyl commutation relation $Z^k X^l = \omega_d^{k l} X^l Z^k$ for integer
exponents. -/
theorem phaseUnitary_zpow_mul_shiftUnitary_zpow (d : ℕ) [NeZero d] (k l : ℤ) :
    ((phaseUnitary d ^ k : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) *
      ((shiftUnitary d ^ l : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * k * l / d) •
        (((shiftUnitary d ^ l : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) *
          ((phaseUnitary d ^ k : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)) := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [coe_phaseUnitary_zpow, coe_shiftUnitary_zpow]
  ext i j
  rw [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal]
  simp only [Matrix.of_apply, smul_eq_mul]
  by_cases h : (i.val : ZMod d) = (j.val : ZMod d) + (l : ZMod d)
  · simp only [h, ↓reduceIte, mul_one, one_mul]
    have hcast : (((j.val : ℤ) + l : ℤ) : ZMod d) = ((i.val : ℤ) : ZMod d) := by
      simpa [Int.cast_add, Int.cast_natCast] using h.symm
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hcast
    rcases hcast with ⟨q, hq⟩
    have hi_eq : (i.val : ℤ) = (j.val : ℤ) + l + (d : ℤ) * q := by linarith
    rw [omega_zpow_eq_exp, omega_zpow_eq_exp, ← Complex.exp_add]
    have hexp :
        2 * Real.pi * Complex.I * ((k * (i.val : ℤ) : ℤ) : ℂ) / d =
          (2 * Real.pi * Complex.I * k * l / d +
              2 * Real.pi * Complex.I * ((k * (j.val : ℤ) : ℤ) : ℂ) / d) +
            ((k * q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hcast_i : (i.val : ℂ) = (j.val : ℂ) + l + d * q := by
        exact_mod_cast hi_eq
      push_cast
      rw [hcast_i]
      field_simp [hd]
      ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · simp [h]

/-- Natural-exponent Weyl commutation relation $Z^k X^l = \omega_d^{k l} X^l Z^k$. -/
theorem phaseOp_pow_mul_shiftOp_pow (d : ℕ) [NeZero d] (k l : ℕ) :
    phaseOp d ^ k * shiftOp d ^ l =
      Complex.exp (2 * Real.pi * Complex.I * k * l / d) • (shiftOp d ^ l * phaseOp d ^ k) := by
  simpa [zpow_natCast, SubmonoidClass.coe_pow] using
    phaseUnitary_zpow_mul_shiftUnitary_zpow d k l

/-! ### Weyl operators and displacement operators (Section 2) -/

/-- Weyl operator $W_{k,l} = X^l Z^k$ acting on $\mathbb{C}^d$ for integer indices $k, l$. -/
noncomputable def weylOp (d : ℕ) [NeZero d] (k l : ℤ) : Matrix (Fin d) (Fin d) ℂ :=
  ((shiftUnitary d ^ l : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) *
    ((phaseUnitary d ^ k : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)

theorem weylOp_def (d : ℕ) [NeZero d] (k l : ℤ) :
    weylOp d k l =
      ((shiftUnitary d ^ l : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) *
        ((phaseUnitary d ^ k : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) := by rfl

@[simp]
theorem weylOp_zero_zero (d : ℕ) [NeZero d] : weylOp d 0 0 = 1 := by
  simp [weylOp_def]

theorem weylOp_natCast (d : ℕ) [NeZero d] (k l : ℕ) :
    weylOp d k l = shiftOp d ^ l * phaseOp d ^ k := by
  simp [weylOp_def, zpow_natCast, SubmonoidClass.coe_pow]

theorem weylOp_mem_unitaryGroup (d : ℕ) [NeZero d] (k l : ℤ) :
    weylOp d k l ∈ Matrix.unitaryGroup (Fin d) ℂ :=
  Submonoid.mul_mem _ (shiftUnitary d ^ l).2 (phaseUnitary d ^ k).2

/-- Product formula for Weyl operators:
$W_{k,l} W_{r,s} = \exp(2\pi i k s / d) W_{k+r, l+s}$ (Section 2, line 121). -/
theorem weylOp_mul (d : ℕ) [NeZero d] (k l r s : ℤ) :
    weylOp d k l * weylOp d r s =
      Complex.exp (2 * Real.pi * Complex.I * k * s / d) • weylOp d (k + r) (l + s) := by
  have hZX := phaseUnitary_zpow_mul_shiftUnitary_zpow d k s
  have hXadd :
      ((shiftUnitary d ^ l : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) *
        ((shiftUnitary d ^ s : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) =
        ((shiftUnitary d ^ (l + s) : Matrix.unitaryGroup (Fin d) ℂ) :
          Matrix (Fin d) (Fin d) ℂ) := by
    rw [zpow_add, Submonoid.coe_mul]
  have hZadd :
      ((phaseUnitary d ^ k : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) *
        ((phaseUnitary d ^ r : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) =
        ((phaseUnitary d ^ (k + r) : Matrix.unitaryGroup (Fin d) ℂ) :
          Matrix (Fin d) (Fin d) ℂ) := by
    rw [zpow_add, Submonoid.coe_mul]
  rw [weylOp_def, weylOp_def, weylOp_def]
  calc
    ((shiftUnitary d ^ l : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) *
        ((phaseUnitary d ^ k : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) *
        (((shiftUnitary d ^ s : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) *
          ((phaseUnitary d ^ r : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)) =
        ((shiftUnitary d ^ l : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) *
          (((phaseUnitary d ^ k : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) *
            ((shiftUnitary d ^ s : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)) *
          ((phaseUnitary d ^ r : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) := by
      simp only [mul_assoc]
    _ = Complex.exp (2 * Real.pi * Complex.I * k * s / d) •
          ((((shiftUnitary d ^ l : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) *
              ((shiftUnitary d ^ s : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)) *
            (((phaseUnitary d ^ k : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) *
              ((phaseUnitary d ^ r : Matrix.unitaryGroup (Fin d) ℂ) :
                Matrix (Fin d) (Fin d) ℂ))) := by
      rw [hZX, mul_smul_comm, smul_mul_assoc]
      simp only [mul_assoc]
    _ = _ := by rw [hXadd, hZadd]

/-- Adjoint formula for Weyl operators:
$W_{k,l}^\dagger = \exp(2\pi i k l / d) W_{-k,-l}$ (Section 2, line 121). -/
theorem conjTranspose_weylOp (d : ℕ) [NeZero d] (k l : ℤ) :
    (weylOp d k l)ᴴ = Complex.exp (2 * Real.pi * Complex.I * k * l / d) • weylOp d (-k) (-l) := by
  rw [weylOp_def, Matrix.conjTranspose_mul]
  have hX : (((shiftUnitary d ^ l : Matrix.unitaryGroup (Fin d) ℂ) :
      Matrix (Fin d) (Fin d) ℂ))ᴴ =
      ((shiftUnitary d ^ (-l) : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) := by
    rw [zpow_neg, coe_unitaryGroup_inv]
  have hZ : (((phaseUnitary d ^ k : Matrix.unitaryGroup (Fin d) ℂ) :
      Matrix (Fin d) (Fin d) ℂ))ᴴ =
      ((phaseUnitary d ^ (-k) : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) := by
    rw [zpow_neg, coe_unitaryGroup_inv]
  rw [hZ, hX, phaseUnitary_zpow_mul_shiftUnitary_zpow, weylOp_def]
  congr 2
  push_cast
  ring

/-- Displacement operator $D_{k,l} = \exp(-i\pi k l / d) Z^k X^l$ on $\mathbb{C}^d$
(Eq. `\label{Weyl}`). -/
noncomputable def displacementOp (d : ℕ) [NeZero d] (k l : ℤ) : Matrix (Fin d) (Fin d) ℂ :=
  Complex.exp (-Real.pi * Complex.I * k * l / d) •
    (((phaseUnitary d ^ k : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) *
      ((shiftUnitary d ^ l : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ))

theorem displacementOp_def (d : ℕ) [NeZero d] (k l : ℤ) :
    displacementOp d k l =
      Complex.exp (-Real.pi * Complex.I * k * l / d) •
        (((phaseUnitary d ^ k : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) *
          ((shiftUnitary d ^ l : Matrix.unitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ)) := by rfl

@[simp]
theorem displacementOp_zero_zero (d : ℕ) [NeZero d] : displacementOp d 0 0 = 1 := by
  simp [displacementOp_def]

theorem displacementOp_natCast (d : ℕ) [NeZero d] (k l : ℕ) :
    displacementOp d k l =
      Complex.exp (-Real.pi * Complex.I * k * l / d) • (phaseOp d ^ k * shiftOp d ^ l) := by
  simp [displacementOp_def, zpow_natCast, SubmonoidClass.coe_pow]

/-- Second equality of Eq. `\label{Weyl}`:
$D_{k,l} = \exp(i\pi k l / d) W_{k,l}$. -/
theorem displacementOp_eq_exp_weylOp (d : ℕ) [NeZero d] (k l : ℤ) :
    displacementOp d k l =
      Complex.exp (Real.pi * Complex.I * k * l / d) • weylOp d k l := by
  rw [displacementOp_def, phaseUnitary_zpow_mul_shiftUnitary_zpow, smul_smul,
    ← Complex.exp_add, weylOp_def]
  congr 2
  ring

/-- Symplectic cocycle multiplication law for displacement operators:
$D_{p,q} D_{r,s} = \exp(i\pi (p s - q r) / d) D_{p+r, q+s}$. -/
theorem displacementOp_mul (d : ℕ) [NeZero d] (p q r s : ℤ) :
    displacementOp d p q * displacementOp d r s =
      Complex.exp (Real.pi * Complex.I * (p * s - q * r) / d) •
        displacementOp d (p + r) (q + s) := by
  rw [displacementOp_eq_exp_weylOp d p q, displacementOp_eq_exp_weylOp d r s,
    displacementOp_eq_exp_weylOp d (p + r) (q + s), smul_mul_smul, weylOp_mul, smul_smul,
    smul_smul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Adjoint identity $D_{k,l}^\dagger = D_{-k,-l}$ (Eq. `\label{dagger}`, lines 589–597). -/
@[simp]
theorem conjTranspose_displacementOp (d : ℕ) [NeZero d] (k l : ℤ) :
    (displacementOp d k l)ᴴ = displacementOp d (-k) (-l) := by
  rw [displacementOp_eq_exp_weylOp, Matrix.conjTranspose_smul, conjTranspose_weylOp,
    displacementOp_eq_exp_weylOp, smul_smul, Complex.star_def, ← Complex.exp_conj,
    ← Complex.exp_add]
  congr 2
  simp [div_eq_mul_inv]
  ring

theorem displacementOp_mul_neg_self (d : ℕ) [NeZero d] (k l : ℤ) :
    displacementOp d k l * displacementOp d (-k) (-l) = 1 := by
  rw [displacementOp_mul]
  have h0 :
      Real.pi * Complex.I * ((k : ℂ) * ((-l : ℤ) : ℂ) - (l : ℂ) * ((-k : ℤ) : ℂ)) / d = 0 := by
    push_cast; ring
  rw [h0]
  simp

theorem displacementOp_neg_mul_self (d : ℕ) [NeZero d] (k l : ℤ) :
    displacementOp d (-k) (-l) * displacementOp d k l = 1 := by
  rw [displacementOp_mul]
  have h0 :
      Real.pi * Complex.I * (((-k : ℤ) : ℂ) * (l : ℂ) - ((-l : ℤ) : ℂ) * (k : ℂ)) / d = 0 := by
    push_cast; ring
  rw [h0]
  simp

theorem displacementOp_mem_unitaryGroup (d : ℕ) [NeZero d] (k l : ℤ) :
    displacementOp d k l ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_displacementOp,
    displacementOp_mul_neg_self]

/-- Power law $(D_{k,l})^n = D_{n k, n l}$ for all $n \in \mathbb{N}$. -/
theorem displacementOp_pow (d : ℕ) [NeZero d] (k l : ℤ) (n : ℕ) :
    displacementOp d k l ^ n = displacementOp d (n * k) (n * l) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, displacementOp_mul]
    have hzero :
        Real.pi * Complex.I * ((((m : ℤ) * k : ℤ) : ℂ) * l - (((m : ℤ) * l : ℤ) : ℂ) * k) / d =
          0 := by
      push_cast; ring
    rw [hzero, Complex.exp_zero, one_smul]
    congr 1 <;> push_cast <;> ring

private lemma trace_phaseUnitary_mul_shiftUnitary (d : ℕ) [NeZero d] (k l : ℤ) :
    (((phaseUnitary d ^ k : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) *
      ((shiftUnitary d ^ l : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)).trace =
      if (d : ℤ) ∣ k ∧ (d : ℤ) ∣ l then (d : ℂ) else 0 := by
  let Dmat : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal (fun r : Fin d ↦ omega d ^ (k * (r.val : ℤ)))
  let Smat : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.of (fun r s : Fin d ↦
      if (r.val : ZMod d) = (s.val : ZMod d) + (l : ZMod d) then 1 else 0)
  rw [coe_phaseUnitary_zpow, coe_shiftUnitary_zpow]
  change (Dmat * Smat).trace = _
  rw [Matrix.trace]
  by_cases hl : (d : ℤ) ∣ l
  · have hlz : (l : ZMod d) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd l d).mpr hl
    have hdiag : ∀ i : Fin d, (Dmat * Smat).diag i = (omega d ^ k) ^ i.val := by
      intro i
      simp only [Matrix.diag_apply, Dmat, Smat, Matrix.diagonal_mul, Matrix.of_apply, hlz,
        add_zero, ↓reduceIte, mul_one, ← zpow_natCast (omega d ^ k), ← zpow_mul]
    simp_rw [hdiag]
    by_cases hk : (d : ℤ) ∣ k
    · rcases hk with ⟨q, rfl⟩
      have h1 : omega d ^ ((d : ℤ) * q) = 1 := by
        rw [zpow_mul, zpow_natCast, omega_pow_self, one_zpow]
      simp [hl, h1]
    · have hkne : omega d ^ k ≠ 1 := by
        intro h1
        apply hk
        have hexp : Complex.exp (2 * Real.pi * Complex.I * k / d) = 1 := by
          rwa [← omega_zpow_eq_exp]
        rw [Complex.exp_eq_one_iff] at hexp
        rcases hexp with ⟨m, hm⟩
        refine ⟨m, ?_⟩
        have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
        have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hmul : (2 * Real.pi * Complex.I) * (k : ℂ) =
            (2 * Real.pi * Complex.I) * ((d : ℂ) * m) := by
          calc
            (2 * Real.pi * Complex.I) * (k : ℂ) =
                (2 * Real.pi * Complex.I * k / d) * d := by field_simp [hd0]
            _ = (m * (2 * Real.pi * Complex.I)) * d := by rw [hm]
            _ = (2 * Real.pi * Complex.I) * ((d : ℂ) * m) := by ring
        have hkm : (k : ℂ) = (((d : ℤ) * m : ℤ) : ℂ) := by
          simpa using mul_left_cancel₀ hpi hmul
        exact_mod_cast hkm
      have hsum : ∑ i : Fin d, (omega d ^ k) ^ i.val = ∑ r ∈ Finset.range d, (omega d ^ k) ^ r :=
        Fin.sum_univ_eq_sum_range (fun r ↦ (omega d ^ k) ^ r) d
      rw [hsum, geom_sum_eq hkne, ← zpow_natCast (omega d ^ k), ← zpow_mul, mul_comm k (d : ℤ),
        zpow_mul, zpow_natCast, omega_pow_self, one_zpow, sub_self, zero_div]
      simp [hk, hl]
  · have hlz : (l : ZMod d) ≠ 0 := fun hz ↦ hl ((ZMod.intCast_zmod_eq_zero_iff_dvd l d).mp hz)
    have hzero : ∀ i : Fin d, (Dmat * Smat).diag i = 0 := by
      intro i
      simp only [Matrix.diag_apply, Dmat, Smat, Matrix.diagonal_mul, Matrix.of_apply]
      have hne : (i.val : ZMod d) ≠ (i.val : ZMod d) + (l : ZMod d) := by
        intro heq
        exact hlz (by linear_combination heq.symm)
      simp [hne]
    simp_rw [hzero]
    simp [hl]

/-- Trace of a displacement operator: $\mathrm{Tr}(D_{k,l}) = 0$ unless $d \mid k$ and
$d \mid l$. -/
theorem trace_displacementOp_of_not_dvd (d : ℕ) [NeZero d] {k l : ℤ}
    (h : ¬ ((d : ℤ) ∣ k ∧ (d : ℤ) ∣ l)) :
    (displacementOp d k l).trace = 0 := by
  rw [displacementOp_def, Matrix.trace_smul, trace_phaseUnitary_mul_shiftUnitary]
  simp [h]

end Papers.arxiv_2506_05097
