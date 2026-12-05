module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Gan Yao, "Optimal Hypercontractivity and Log--Sobolev
inequalities on Cyclic Groups \mathbb{Z}_{m\cdot 2^k}", arXiv:2512.03489 (v1),
https://arxiv.org/abs/2512.03489. Original paper copyright (c) 2025 Gan Yao,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Fourier Formulation of Cyclic Log–Sobolev Inequalities and KKT Framework

Foundational harmonic-analysis and nonlinear-programming infrastructure for cyclic groups
$\mathbb{Z}/n\mathbb{Z}$ (`ZMod n`, `[NeZero n]`) in `namespace Papers.«arxiv-2512.03489»`,
formalizing Section 1 foundational definitions and Section 2 of Gan Yao, *Optimal
Hypercontractivity and Log--Sobolev inequalities on Cyclic Groups $\mathbb{Z}_{m\cdot 2^k}$*
(`arXiv:2512.03489v1`):

1. **Word length, characters, DFT matrix, and Fourier multipliers**:
   `wordLength`, `zmodChar`, `dftMatrix` ($F_n$ with $(F_n)_{j,k} = e^{2\pi i jk/n}$), unitarity
   of $n^{-1/2} F_n$, bridges to `ZMod.dft` and `ZMod.dft.symm`, and `fourierMultiplier`.
2. **Dirichlet matrix and cosine representation**:
   `dirichletMatrix` ($\Gamma = n^{-1} F_n\,\mathrm{diag}(\gamma)\,F_n^{-1}$), Hermitianity,
   reality under even weights `γ (-k) = γ k`, `dirichletMatrixReal`, symmetry, cosine entry
   formula, and Plancherel identity `dirichletQuad_eq_dft`.
3. **Vector entropy and explicit LSI equivalence**:
   `vecEntropy`, homogeneity, nonnegativity via Jensen's inequality against the uniform
   distribution on `ZMod n`, and the equivalence between the $L^2(\mathbb{Z}/n\mathbb{Z}, \mu_n)$
   LSI and the finite-variable Dirichlet-form inequality (`lsi_iff_vecEntropy_le`,
   `lsi_iff_vecEntropy_le_real`).
4. **KKT first-order optimality and $\mu$-absorbing reduction**:
   unique KKT multipliers under LICQ (`existsUnique_kkt_multipliers`,
   `existsUnique_kkt_multipliers_at`), `HasKKTAbsorbedSol`, nonnegativity on $\mathbb{S}^{n-1}_+$
   (`nonneg_on_posSphere_of_not_exists_hasKKTAbsorbedSol`), and
   `vecEntropy_le_two_mul_dotProduct_of_not_exists_hasKKTAbsorbedSol`.

## Main declarations

- `wordLength`, `wordLength_def`, `wordLength_apply`, `wordLength_zero`, `wordLength_neg`,
  `wordLength_nonneg`, `wordLength_one`, `wordLength_neg_one`
- `zmodChar`, `dftMatrix`, `dftMatrix_mul_conjTranspose`, `conjTranspose_mul_dftMatrix`,
  `unitary_inv_sqrt_smul_dftMatrix`, `dftMatrix_mulVec`, `conjTranspose_dftMatrix_mulVec`,
  `inv_smul_conjTranspose_dftMatrix_mulVec`
- `fourierMultiplier`, `fourierMultiplier_zmodChar`, `fourierMultiplier_sum_zmodChar`,
  `fourierMultiplier_real`
- `dirichletMatrix`, `dirichletMatrix_isHermitian`, `dirichletMatrix_real_of_even`,
  `dirichletMatrixReal`, `isSymm_dirichletMatrixReal`, `dirichletMatrixReal_apply`,
  `dotProduct_dirichletMatrixReal_eq`, `dirichletQuad_eq_dft`, `dirichletQuad_nonneg`
- `vecEntropy`, `vecEntropy_def`, `vecEntropy_homog`, `vecEntropy_nonneg`,
  `lsi_iff_vecEntropy_le`, `lsi_iff_vecEntropy_le_real`
- `existsUnique_kkt_multipliers_at`, `existsUnique_kkt_multipliers`, `HasKKTAbsorbedSol`,
  `hasKKTAbsorbedSol_def`, `hasKKTAbsorbedSol_iff`,
  `nonneg_on_posSphere_of_not_exists_hasKKTAbsorbedSol`,
  `vecEntropy_le_two_mul_dotProduct_of_not_exists_hasKKTAbsorbedSol`

## Source correspondence

- Section 1 (`arXiv:2512.03489v1`, lines 73–99): `wordLength`, `zmodChar`, `fourierMultiplier`.
- Section 2 (`\label{Sec: DFT and KKT analysis}`, lines 119–144): `dftMatrix`,
  `dftMatrix_mul_conjTranspose`, `conjTranspose_mul_dftMatrix`, `unitary_inv_sqrt_smul_dftMatrix`,
  `vecEntropy`, `vecEntropy_homog`.
- `\label{Lem: Explicit form of Log Sobolev ineq}`: `dirichletMatrix`,
  `dirichletMatrix_isHermitian`, `dirichletMatrix_real_of_even`, `dirichletMatrixReal`,
  `isSymm_dirichletMatrixReal`, `dirichletMatrixReal_apply`, `lsi_iff_vecEntropy_le`,
  `lsi_iff_vecEntropy_le_real`. (Formulated without unneeded `0 ≤ γ` or evenness
  assumptions where the matrix/equivalence identities hold unconditionally.)
- `\label{Prop: KKT conditions}`: `existsUnique_kkt_multipliers`,
  `existsUnique_kkt_multipliers_at`.
- `\label{Lem: KKT condition absorbing mu}` and `\eqref{Eqns: KKT condition absorbing mu}`:
  `HasKKTAbsorbedSol`, `nonneg_on_posSphere_of_not_exists_hasKKTAbsorbedSol`,
  `vecEntropy_le_two_mul_dotProduct_of_not_exists_hasKKTAbsorbedSol`.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate Gradient InnerProductSpace Matrix Topology ZMod

namespace Papers.arxiv_2512_03489

/-! ### 1. Word length, characters, DFT matrix, and Fourier multipliers -/

section WordLength

/-- The cyclic word-length function `ψ_n(k) = min (k.val, n - k.val)` on `ZMod n`. -/
def wordLength (n : ℕ) (k : ZMod n) : ℝ :=
  min (k.val : ℝ) ((n : ℝ) - k.val)

/-- Definitional unfolding of `wordLength`. -/
lemma wordLength_def (n : ℕ) (k : ZMod n) :
    wordLength n k = min (k.val : ℝ) ((n : ℝ) - k.val) := rfl

/-- Pointwise evaluation formula for `wordLength`. -/
@[grind =]
lemma wordLength_apply (n : ℕ) (k : ZMod n) :
    wordLength n k = min (k.val : ℝ) ((n : ℝ) - k.val) := rfl

/-- Word length of `0 : ZMod n` vanishes. -/
@[simp]
lemma wordLength_zero (n : ℕ) : wordLength n 0 = 0 := by
  simp [wordLength_apply]

/-- Word length is invariant under negation on `ZMod n` (`n ≠ 0`). -/
@[simp]
lemma wordLength_neg {n : ℕ} [NeZero n] (k : ZMod n) : wordLength n (-k) = wordLength n k := by
  by_cases hk : k = 0
  · subst hk; simp
  · have : NeZero k := ⟨hk⟩
    rw [wordLength_apply, wordLength_apply, ZMod.val_neg_of_ne_zero k,
      Nat.cast_sub (ZMod.val_lt k).le]
    have hsub : (n : ℝ) - ((n : ℝ) - (k.val : ℝ)) = (k.val : ℝ) := by ring
    rw [hsub, min_comm]

/-- Word length on `ZMod n` (`n ≠ 0`) is always nonnegative. -/
lemma wordLength_nonneg {n : ℕ} [NeZero n] (k : ZMod n) : 0 ≤ wordLength n k := by
  rw [wordLength_apply]
  refine le_min (Nat.cast_nonneg _) ?_
  have hle : (k.val : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (ZMod.val_lt k).le
  linarith

/-- For `2 ≤ n`, the word length of `1 : ZMod n` equals `1`. -/
lemma wordLength_one {n : ℕ} (hn : 2 ≤ n) : wordLength n 1 = 1 := by
  have : NeZero n := ⟨by omega⟩
  have h1 : (1 : ZMod n).val = 1 := ZMod.val_one'' (by omega)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [wordLength_apply, h1]; norm_num; linarith

/-- For `2 ≤ n`, the word length of `-1 : ZMod n` equals `1`. -/
lemma wordLength_neg_one {n : ℕ} (hn : 2 ≤ n) : wordLength n (-1) = 1 := by
  have : NeZero n := ⟨by omega⟩
  rw [wordLength_neg, wordLength_one hn]

end WordLength

section CharactersAndDFT

/-- The `k`-th additive character `x ↦ exp (2π i k x / n)` on `ZMod n`. -/
noncomputable def zmodChar (n : ℕ) [NeZero n] (k x : ZMod n) : ℂ :=
  ZMod.stdAddChar (k * x)

/-- Definitional unfolding of `zmodChar`. -/
lemma zmodChar_def (n : ℕ) [NeZero n] (k x : ZMod n) :
    zmodChar n k x = ZMod.stdAddChar (k * x) := rfl

/-- Pointwise evaluation formula for `zmodChar`. -/
@[simp, grind =]
lemma zmodChar_apply (n : ℕ) [NeZero n] (k x : ZMod n) :
    zmodChar n k x = ZMod.stdAddChar (k * x) := rfl

lemma zmodChar_comm (n : ℕ) [NeZero n] (k x : ZMod n) :
    zmodChar n k x = zmodChar n x k := by
  rw [zmodChar_apply, zmodChar_apply, mul_comm]

private lemma star_stdAddChar {n : ℕ} [NeZero n] (a : ZMod n) :
    star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj, Complex.star_def]

lemma star_zmodChar (n : ℕ) [NeZero n] (k x : ZMod n) :
    star (zmodChar n k x) = zmodChar n (-k) x := by
  rw [zmodChar_apply, zmodChar_apply, star_stdAddChar, neg_mul]

private lemma sum_stdAddChar_mul {n : ℕ} [NeZero n] (t : ZMod n) :
    ∑ i : ZMod n, ZMod.stdAddChar (t * i) = if t = 0 then (n : ℂ) else 0 := by
  split_ifs with ht
  · subst ht; simp [ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n ht)

/-- Character orthogonality for `zmodChar`:
`∑ x, star (zmodChar n k x) * zmodChar n l x = if k = l then n else 0`. -/
theorem sum_star_zmodChar_mul (n : ℕ) [NeZero n] (k l : ZMod n) :
    ∑ x : ZMod n, star (zmodChar n k x) * zmodChar n l x = if k = l then (n : ℂ) else 0 := by
  have hterm (x : ZMod n) :
      star (zmodChar n k x) * zmodChar n l x = ZMod.stdAddChar ((l - k) * x) := by
    rw [star_zmodChar, zmodChar_apply, zmodChar_apply, ← AddChar.map_add_eq_mul]
    congr 1; ring
  simp_rw [hterm, sum_stdAddChar_mul, sub_eq_zero, eq_comm]

/-- Dual character orthogonality for `zmodChar`:
`∑ k, zmodChar n k x * star (zmodChar n k y) = if x = y then n else 0`. -/
theorem sum_zmodChar_mul_star (n : ℕ) [NeZero n] (x y : ZMod n) :
    ∑ k : ZMod n, zmodChar n k x * star (zmodChar n k y) = if x = y then (n : ℂ) else 0 := by
  have hterm (k : ZMod n) :
      zmodChar n k x * star (zmodChar n k y) = star (zmodChar n y k) * zmodChar n x k := by
    rw [zmodChar_comm n k x, zmodChar_comm n k y, mul_comm]
  simp_rw [hterm, sum_star_zmodChar_mul, eq_comm]

/-- The unnormalized $n \times n$ discrete Fourier transform matrix `F_n` on `ZMod n`,
with entries `(F_n)_{j, k} = exp (2π i j k / n)`. -/
noncomputable def dftMatrix (n : ℕ) [NeZero n] : Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.of fun j k ↦ ZMod.stdAddChar (j * k)

/-- Definitional unfolding of `dftMatrix`. -/
lemma dftMatrix_def (n : ℕ) [NeZero n] :
    dftMatrix n = Matrix.of fun j k ↦ ZMod.stdAddChar (j * k) := rfl

/-- Entrywise evaluation of `dftMatrix`. -/
@[simp, grind =]
lemma dftMatrix_apply (n : ℕ) [NeZero n] (j k : ZMod n) :
    dftMatrix n j k = ZMod.stdAddChar (j * k) := rfl

lemma dftMatrix_transpose (n : ℕ) [NeZero n] : (dftMatrix n)ᵀ = dftMatrix n := by
  ext j k; simp [mul_comm]

lemma dftMatrix_conjTranspose_apply (n : ℕ) [NeZero n] (j k : ZMod n) :
    (dftMatrix n)ᴴ j k = ZMod.stdAddChar (-(j * k)) := by
  simp [Matrix.conjTranspose_apply, star_stdAddChar, mul_comm]

/-- Right-unitarity relation `F_n F_n^H = n I`. -/
theorem dftMatrix_mul_conjTranspose (n : ℕ) [NeZero n] :
    dftMatrix n * (dftMatrix n)ᴴ = (n : ℂ) • (1 : Matrix (ZMod n) (ZMod n) ℂ) := by
  ext j l
  simp only [Matrix.mul_apply, dftMatrix_apply, dftMatrix_conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  have hterm (k : ZMod n) :
      ZMod.stdAddChar (j * k) * ZMod.stdAddChar (-(k * l)) = ZMod.stdAddChar ((j - l) * k) := by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  simp_rw [hterm, sum_stdAddChar_mul, sub_eq_zero]
  split_ifs <;> simp

/-- Left-unitarity relation `F_n^H F_n = n I`. -/
theorem conjTranspose_mul_dftMatrix (n : ℕ) [NeZero n] :
    (dftMatrix n)ᴴ * dftMatrix n = (n : ℂ) • (1 : Matrix (ZMod n) (ZMod n) ℂ) := by
  ext j l
  simp only [Matrix.mul_apply, dftMatrix_conjTranspose_apply, dftMatrix_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  have hterm (k : ZMod n) :
      ZMod.stdAddChar (-(j * k)) * ZMod.stdAddChar (k * l) = ZMod.stdAddChar ((l - j) * k) := by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  simp_rw [hterm, sum_stdAddChar_mul, sub_eq_zero, eq_comm]
  split_ifs <;> ring

/-- The normalized DFT matrix `n^{-1/2} F_n` belongs to `Matrix.unitaryGroup (ZMod n) ℂ`. -/
theorem unitary_inv_sqrt_smul_dftMatrix (n : ℕ) [NeZero n] :
    ((Real.sqrt n : ℂ)⁻¹ • dftMatrix n) ∈ Matrix.unitaryGroup (ZMod n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hstar : star ((Real.sqrt n : ℂ)⁻¹) = (Real.sqrt n : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hsq : ((Real.sqrt n : ℂ)⁻¹) * ((Real.sqrt n : ℂ)⁻¹) = (n : ℂ)⁻¹ := by
    rw [← mul_inv]
    exact congrArg Inv.inv (by exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg n))
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, hstar, Matrix.smul_mul,
    Matrix.mul_smul, dftMatrix_mul_conjTranspose, smul_smul, smul_smul, hsq,
    inv_mul_cancel₀ (NeZero.ne (n : ℂ)), one_smul]

/-- `dftMatrix n *ᵥ x` equals `n • 𝓕⁻ x` (`ZMod.dft.symm`). -/
theorem dftMatrix_mulVec (n : ℕ) [NeZero n] (x : ZMod n → ℂ) :
    dftMatrix n *ᵥ x = (n : ℂ) • 𝓕⁻ x := by
  ext j
  simp only [Matrix.mulVec, dotProduct, dftMatrix_apply, Pi.smul_apply, smul_eq_mul,
    ZMod.invDFT_apply]
  rw [← mul_assoc, mul_inv_cancel₀ (NeZero.ne (n : ℂ)), one_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm j k]

/-- `(dftMatrix n)ᴴ *ᵥ x` equals `𝓕 x` (`ZMod.dft`). -/
theorem conjTranspose_dftMatrix_mulVec (n : ℕ) [NeZero n] (x : ZMod n → ℂ) :
    (dftMatrix n)ᴴ *ᵥ x = 𝓕 x := by
  ext k
  simp only [Matrix.mulVec, dotProduct, dftMatrix_conjTranspose_apply, ZMod.dft_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm k j]

/-- `((n : ℂ)⁻¹ • (dftMatrix n)ᴴ) *ᵥ x` equals `(n : ℂ)⁻¹ • 𝓕 x`. -/
theorem inv_smul_conjTranspose_dftMatrix_mulVec (n : ℕ) [NeZero n] (x : ZMod n → ℂ) :
    ((n : ℂ)⁻¹ • (dftMatrix n)ᴴ) *ᵥ x = (n : ℂ)⁻¹ • 𝓕 x := by
  rw [Matrix.smul_mulVec, conjTranspose_dftMatrix_mulVec]

end CharactersAndDFT

section FourierMultiplier

/-- The Fourier multiplier operator `A_γ` on `ZMod n → ℂ`, mapping `∑ k, a_k χ_k` to
`∑ k, γ(k) a_k χ_k`. -/
noncomputable def fourierMultiplier {n : ℕ} [NeZero n] (γ : ZMod n → ℝ) (f : ZMod n → ℂ) :
    ZMod n → ℂ :=
  dftMatrix n *ᵥ (Matrix.diagonal (Complex.ofReal ∘ γ) *ᵥ ((n : ℂ)⁻¹ • ((dftMatrix n)ᴴ *ᵥ f)))

/-- Definitional unfolding of `fourierMultiplier`. -/
lemma fourierMultiplier_def {n : ℕ} [NeZero n] (γ : ZMod n → ℝ) (f : ZMod n → ℂ) :
    fourierMultiplier γ f =
      dftMatrix n *ᵥ
        (Matrix.diagonal (Complex.ofReal ∘ γ) *ᵥ ((n : ℂ)⁻¹ • ((dftMatrix n)ᴴ *ᵥ f))) := rfl

lemma fourierMultiplier_add {n : ℕ} [NeZero n] (γ : ZMod n → ℝ) (f g : ZMod n → ℂ) :
    fourierMultiplier γ (f + g) = fourierMultiplier γ f + fourierMultiplier γ g := by
  simp only [fourierMultiplier_def, Matrix.mulVec_add, smul_add]

lemma fourierMultiplier_smul {n : ℕ} [NeZero n] (γ : ZMod n → ℝ) (c : ℂ) (f : ZMod n → ℂ) :
    fourierMultiplier γ (c • f) = c • fourierMultiplier γ f := by
  simp only [fourierMultiplier_def, Matrix.mulVec_smul, smul_comm c]

lemma fourierMultiplier_sum {n : ℕ} [NeZero n] {ι : Type*} (γ : ZMod n → ℝ) (s : Finset ι)
    (f : ι → ZMod n → ℂ) :
    fourierMultiplier γ (∑ i ∈ s, f i) = ∑ i ∈ s, fourierMultiplier γ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fourierMultiplier_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, fourierMultiplier_add, ih, Finset.sum_insert ha]

/-- Each character `zmodChar n k` is an eigenvector of `fourierMultiplier γ` with eigenvalue
`γ k`. -/
theorem fourierMultiplier_zmodChar {n : ℕ} [NeZero n] (γ : ZMod n → ℝ) (k : ZMod n) :
    fourierMultiplier γ (zmodChar n k) = (γ k : ℂ) • zmodChar n k := by
  have hfreq : (n : ℂ)⁻¹ • ((dftMatrix n)ᴴ *ᵥ zmodChar n k) = Pi.single k (1 : ℂ) := by
    ext l
    rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    have hsum : ∑ j : ZMod n, (dftMatrix n)ᴴ l j * zmodChar n k j =
        if l = k then (n : ℂ) else 0 := by
      have hterm (j : ZMod n) :
          (dftMatrix n)ᴴ l j * zmodChar n k j = star (zmodChar n l j) * zmodChar n k j := by
        rw [dftMatrix_conjTranspose_apply, star_zmodChar, zmodChar_apply]; congr 2; ring
      simp_rw [hterm, sum_star_zmodChar_mul]
    rw [hsum]
    split_ifs with h
    · subst h; simp [inv_mul_cancel₀ (NeZero.ne (n : ℂ))]
    · simp [Ne.symm h]
  rw [fourierMultiplier_def, hfreq]
  have hdiag : Matrix.diagonal (Complex.ofReal ∘ γ) *ᵥ Pi.single k (1 : ℂ) =
      Pi.single k ((γ k : ℂ)) := by
    ext l
    rw [Matrix.mulVec_diagonal, Function.comp_apply]
    rcases eq_or_ne l k with rfl | hlk
    · simp
    · simp [Pi.single_eq_of_ne hlk]
  rw [hdiag]
  ext x
  simp only [Matrix.mulVec, dotProduct, dftMatrix_apply, Pi.smul_apply, smul_eq_mul,
    zmodChar_apply]
  rw [Finset.sum_eq_single k]
  · simp [mul_comm]
  · intro l _ hl; simp [Pi.single_eq_of_ne hl]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Explicit Fourier-series action of `fourierMultiplier γ`:
`A_γ (∑ k, a_k χ_k) = ∑ k, (γ k * a_k) χ_k`. -/
theorem fourierMultiplier_sum_zmodChar {n : ℕ} [NeZero n] (γ : ZMod n → ℝ) (a : ZMod n → ℂ) :
    fourierMultiplier γ (∑ k : ZMod n, a k • zmodChar n k) =
      ∑ k : ZMod n, ((γ k : ℂ) * a k) • zmodChar n k := by
  rw [fourierMultiplier_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fourierMultiplier_smul, fourierMultiplier_zmodChar, smul_smul, mul_comm (a k)]

end FourierMultiplier

/-! ### 2. Dirichlet matrix, real symmetry, and cosine formula -/

section DirichletMatrix

/-- The Dirichlet-form matrix `Γ = n^{-1} F_n diag(γ) F_n^{-1}` on `ZMod n`. -/
noncomputable def dirichletMatrix {n : ℕ} [NeZero n] (γ : ZMod n → ℝ) :
    Matrix (ZMod n) (ZMod n) ℂ :=
  (n : ℂ)⁻¹ • (dftMatrix n * Matrix.diagonal (Complex.ofReal ∘ γ) * ((n : ℂ)⁻¹ • (dftMatrix n)ᴴ))

/-- Definitional unfolding of `dirichletMatrix`. -/
lemma dirichletMatrix_def {n : ℕ} [NeZero n] (γ : ZMod n → ℝ) :
    dirichletMatrix γ =
      (n : ℂ)⁻¹ •
        (dftMatrix n * Matrix.diagonal (Complex.ofReal ∘ γ) * ((n : ℂ)⁻¹ • (dftMatrix n)ᴴ)) := rfl

private lemma dirichletMatrix_eq_sq_smul {n : ℕ} [NeZero n] (γ : ZMod n → ℝ) :
    dirichletMatrix γ =
      (n : ℂ)⁻¹ ^ 2 • (dftMatrix n * Matrix.diagonal (Complex.ofReal ∘ γ) * (dftMatrix n)ᴴ) := by
  rw [dirichletMatrix_def, Matrix.mul_smul, smul_smul, sq]

/-- `fourierMultiplier γ f` equals `n • (dirichletMatrix γ *ᵥ f)`. -/
theorem fourierMultiplier_eq_n_smul_dirichletMatrix_mulVec {n : ℕ} [NeZero n] (γ : ZMod n → ℝ)
    (f : ZMod n → ℂ) : fourierMultiplier γ f = (n : ℂ) • (dirichletMatrix γ *ᵥ f) := by
  rw [dirichletMatrix_def, Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ (NeZero.ne (n : ℂ)),
    one_smul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
    fourierMultiplier_def]

/-- `dirichletMatrix γ` is Hermitian for every real weight `γ : ZMod n → ℝ`. -/
theorem dirichletMatrix_isHermitian {n : ℕ} [NeZero n] (γ : ZMod n → ℝ) :
    (dirichletMatrix γ).IsHermitian := by
  have hstar_inv : star ((n : ℂ)⁻¹ ^ 2) = (n : ℂ)⁻¹ ^ 2 := by
    rw [star_pow, star_inv₀, Complex.star_def, Complex.conj_natCast]
  have hdiag : (Matrix.diagonal (Complex.ofReal ∘ γ))ᴴ = Matrix.diagonal (Complex.ofReal ∘ γ) := by
    ext j k
    by_cases h : j = k
    · subst h; simp
    · simp [h, Ne.symm h]
  change (dirichletMatrix γ)ᴴ = dirichletMatrix γ
  rw [dirichletMatrix_eq_sq_smul, Matrix.conjTranspose_smul, hstar_inv, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hdiag, Matrix.mul_assoc]

/-- Explicit entry formula `Γ_{j, l} = n^{-2} ∑_k γ(k) exp (2π i k (j - l) / n)`. -/
theorem dirichletMatrix_apply {n : ℕ} [NeZero n] (γ : ZMod n → ℝ) (j l : ZMod n) :
    dirichletMatrix γ j l =
      (n : ℂ)⁻¹ ^ 2 * ∑ k : ZMod n, (γ k : ℂ) * ZMod.stdAddChar (k * (j - l)) := by
  rw [dirichletMatrix_eq_sq_smul, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  congr 1
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, dftMatrix_apply,
    dftMatrix_conjTranspose_apply, Function.comp_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hchar : ZMod.stdAddChar (j * k) * ZMod.stdAddChar (-(k * l)) =
      ZMod.stdAddChar (k * (j - l)) := by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  rw [← hchar]; ring

/-- If `γ` is even (`γ (-k) = γ k`), then every entry of `dirichletMatrix γ` has zero imaginary
part. -/
theorem dirichletMatrix_real_of_even {n : ℕ} [NeZero n] {γ : ZMod n → ℝ}
    (hγ : ∀ k, γ (-k) = γ k) (i j : ZMod n) : (dirichletMatrix γ i j).im = 0 := by
  rw [← Complex.conj_eq_iff_im, ← Complex.star_def, dirichletMatrix_apply]
  have hstar : star ((n : ℂ)⁻¹ ^ 2 * ∑ k : ZMod n, (γ k : ℂ) * ZMod.stdAddChar (k * (i - j))) =
      (n : ℂ)⁻¹ ^ 2 * ∑ k : ZMod n, (γ (-k) : ℂ) * ZMod.stdAddChar ((-k) * (i - j)) := by
    rw [star_mul', star_pow, star_inv₀, Complex.star_def, Complex.conj_natCast, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, hγ k, ← Complex.star_def, star_stdAddChar, neg_mul]
  rw [hstar]
  congr 1
  exact Fintype.sum_equiv (Equiv.neg (ZMod n)) _ _ fun _ ↦ rfl

/-- If `γ` is even (`γ (-k) = γ k`) and `f` is real-valued, then `fourierMultiplier γ f` is
real-valued. -/
theorem fourierMultiplier_real {n : ℕ} [NeZero n] {γ : ZMod n → ℝ} (hγ : ∀ k, γ (-k) = γ k)
    (f : ZMod n → ℝ) (x : ZMod n) : (fourierMultiplier γ (fun y ↦ (f y : ℂ)) x).im = 0 := by
  rw [fourierMultiplier_eq_n_smul_dirichletMatrix_mulVec, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.im_sum]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  have hre : dirichletMatrix γ x y = ((dirichletMatrix γ x y).re : ℂ) :=
    Complex.ext rfl (dirichletMatrix_real_of_even hγ x y)
  rw [hre, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.ofReal_im]

/-- The real Dirichlet matrix obtained by taking the real part of `dirichletMatrix γ`. -/
noncomputable def dirichletMatrixReal {n : ℕ} [NeZero n] (γ : ZMod n → ℝ) :
    Matrix (ZMod n) (ZMod n) ℝ :=
  (dirichletMatrix γ).map Complex.re

/-- Definitional unfolding of `dirichletMatrixReal`. -/
lemma dirichletMatrixReal_def {n : ℕ} [NeZero n] (γ : ZMod n → ℝ) :
    dirichletMatrixReal γ = (dirichletMatrix γ).map Complex.re := rfl

/-- Entrywise real-part evaluation of `dirichletMatrixReal`. -/
@[simp, grind =]
lemma dirichletMatrixReal_apply_re {n : ℕ} [NeZero n] (γ : ZMod n → ℝ) (i j : ZMod n) :
    dirichletMatrixReal γ i j = (dirichletMatrix γ i j).re := rfl

/-- `dirichletMatrixReal γ` is a symmetric real matrix. -/
theorem isSymm_dirichletMatrixReal {n : ℕ} [NeZero n] (γ : ZMod n → ℝ) :
    (dirichletMatrixReal γ).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, dirichletMatrixReal_apply_re, dirichletMatrixReal_apply_re]
  have hherm : (dirichletMatrix γ)ᴴ j i = dirichletMatrix γ j i :=
    congrFun (congrFun (dirichletMatrix_isHermitian γ) j) i
  rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.ext_iff] at hherm
  exact hherm.1.symm

/-- When `γ` is even, `dirichletMatrix γ` is the complexification of `dirichletMatrixReal γ`. -/
theorem dirichletMatrix_eq_map_of_even {n : ℕ} [NeZero n] {γ : ZMod n → ℝ}
    (hγ : ∀ k, γ (-k) = γ k) :
    dirichletMatrix γ = (dirichletMatrixReal γ).map Complex.ofReal := by
  ext i j; exact Complex.ext rfl (dirichletMatrix_real_of_even hγ i j)

private lemma stdAddChar_re_eq_cos {n : ℕ} [NeZero n] (a : ZMod n) :
    (ZMod.stdAddChar a).re = Real.cos (2 * Real.pi * (a.val : ℝ) / n) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  rw [show (a.val : ZMod n) = ((a.val : ℤ) : ZMod n) from (Int.cast_natCast a.val).symm,
    ZMod.stdAddChar_coe]
  have harg : (2 * ↑Real.pi * Complex.I * ↑(a.val : ℤ) / ↑n : ℂ) =
      (((2 * Real.pi * (a.val : ℝ) / n : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

/-- Explicit cosine formula for the entries of `dirichletMatrixReal γ`. -/
theorem dirichletMatrixReal_apply {n : ℕ} [NeZero n] (γ : ZMod n → ℝ) (j l : ZMod n) :
    dirichletMatrixReal γ j l =
      (n : ℝ)⁻¹ ^ 2 *
        ∑ k : ZMod n, γ k * Real.cos (2 * Real.pi * ((k * (j - l)).val : ℝ) / n) := by
  rw [dirichletMatrixReal_apply_re, dirichletMatrix_apply]
  have hcast : ((n : ℂ)⁻¹ ^ 2) = (((n : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.re_ofReal_mul, stdAddChar_re_eq_cos]

/-- Equivalence between the complex Hermitian Dirichlet form and the real quadratic form of
`dirichletMatrixReal γ` on real vectors `f : ZMod n → ℝ`. -/
theorem dotProduct_dirichletMatrixReal_eq {n : ℕ} [NeZero n] (γ : ZMod n → ℝ) (f : ZMod n → ℝ) :
    (star (Complex.ofReal ∘ f) ⬝ᵥ (dirichletMatrix γ *ᵥ (Complex.ofReal ∘ f))).re =
      f ⬝ᵥ (dirichletMatrixReal γ *ᵥ f) := by
  simp only [dotProduct, Matrix.mulVec, Function.comp_apply, Pi.star_apply, Complex.star_def,
    Complex.conj_ofReal, Complex.re_sum, Finset.mul_sum, dirichletMatrixReal_apply_re]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  calc ((f i : ℂ) * (dirichletMatrix γ i j * (f j : ℂ))).re
      = (((f i * f j : ℝ) : ℂ) * dirichletMatrix γ i j).re := by push_cast; ring_nf
    _ = f i * f j * (dirichletMatrix γ i j).re := Complex.re_ofReal_mul _ _
    _ = f i * ((dirichletMatrix γ i j).re * f j) := by ring

/-- Plancherel identity for the Dirichlet quadratic form:
`(star (ofReal ∘ a) ⬝ᵥ dirichletMatrix γ *ᵥ (ofReal ∘ a)).re = n⁻² ∑ k, γ k * ‖𝓕 (ofReal ∘ a) k‖^2`.
-/
theorem dirichletQuad_eq_dft {n : ℕ} [NeZero n] (γ : ZMod n → ℝ) (a : ZMod n → ℝ) :
    (star (Complex.ofReal ∘ a) ⬝ᵥ (dirichletMatrix γ *ᵥ (Complex.ofReal ∘ a))).re =
      (n : ℝ)⁻¹ ^ 2 * ∑ k : ZMod n, γ k * ‖𝓕 (Complex.ofReal ∘ a) k‖ ^ 2 := by
  let v : ZMod n → ℂ := Complex.ofReal ∘ a
  have hmat : dirichletMatrix γ *ᵥ v =
      (n : ℂ)⁻¹ ^ 2 • (dftMatrix n *ᵥ (Matrix.diagonal (Complex.ofReal ∘ γ) *ᵥ 𝓕 v)) := by
    rw [dirichletMatrix_eq_sq_smul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, conjTranspose_dftMatrix_mulVec]
  have hvecMul : star v ᵥ* dftMatrix n = star (𝓕 v) := by
    ext k
    simp only [Matrix.vecMul, dotProduct, dftMatrix_apply, Pi.star_apply, ZMod.dft_apply,
      smul_eq_mul, star_sum, star_mul', star_stdAddChar]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm j k, mul_comm, neg_neg]
  have hdot : star v ⬝ᵥ dirichletMatrix γ *ᵥ v =
      (n : ℂ)⁻¹ ^ 2 * ∑ k : ZMod n, (γ k : ℂ) * (star (𝓕 v k) * 𝓕 v k) := by
    rw [hmat, dotProduct_smul, smul_eq_mul, Matrix.dotProduct_mulVec, hvecMul, dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.mulVec_diagonal, Function.comp_apply, Pi.star_apply]
    ring
  have hre : (star v ⬝ᵥ dirichletMatrix γ *ᵥ v).re =
      (n : ℝ)⁻¹ ^ 2 * ∑ k : ZMod n, γ k * (star (𝓕 v k) * 𝓕 v k).re := by
    rw [hdot, show ((n : ℂ)⁻¹ ^ 2) = (((n : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ Complex.re_ofReal_mul _ _
  rw [hre]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Nonnegativity of the Dirichlet quadratic form for nonnegative weights `γ ≥ 0`. -/
theorem dirichletQuad_nonneg {n : ℕ} [NeZero n] {γ : ZMod n → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    (a : ZMod n → ℝ) :
    0 ≤ (star (Complex.ofReal ∘ a) ⬝ᵥ (dirichletMatrix γ *ᵥ (Complex.ofReal ∘ a))).re := by
  rw [dirichletQuad_eq_dft]
  exact mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hγ k) (sq_nonneg _))

end DirichletMatrix

/-! ### 3. Vector entropy and explicit Log–Sobolev equivalence -/

section EntropyAndLSI

/-- The entropy functional
`H_n[λ] = n⁻¹ ∑_k λ_k^2 log(λ_k^2) - (‖λ‖_2^2 / n) log(‖λ‖_2^2 / n)` on `ZMod n → ℝ`. -/
noncomputable def vecEntropy (n : ℕ) [NeZero n] (lam : ZMod n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k : ZMod n, lam k ^ 2 * Real.log (lam k ^ 2) -
    ((∑ k : ZMod n, lam k ^ 2) / n) * Real.log ((∑ k : ZMod n, lam k ^ 2) / n)

/-- Definitional unfolding of `vecEntropy`. -/
lemma vecEntropy_def (n : ℕ) [NeZero n] (lam : ZMod n → ℝ) :
    vecEntropy n lam =
      (n : ℝ)⁻¹ * ∑ k : ZMod n, lam k ^ 2 * Real.log (lam k ^ 2) -
        ((∑ k : ZMod n, lam k ^ 2) / n) * Real.log ((∑ k : ZMod n, lam k ^ 2) / n) := rfl

@[simp]
lemma vecEntropy_zero (n : ℕ) [NeZero n] : vecEntropy n 0 = 0 := by
  simp [vecEntropy_def]

/-- Degree-2 homogeneity of `vecEntropy`: `H_n[α • λ] = α^2 H_n[λ]`. -/
theorem vecEntropy_homog (n : ℕ) [NeZero n] (α : ℝ) (lam : ZMod n → ℝ) :
    vecEntropy n (α • lam) = α ^ 2 * vecEntropy n lam := by
  by_cases hα : α = 0
  · subst hα; simp
  have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
  have hsum : ∑ k : ZMod n, (α * lam k) ^ 2 = α ^ 2 * ∑ k : ZMod n, lam k ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hterm (k : ZMod n) : (α * lam k) ^ 2 * Real.log ((α * lam k) ^ 2) =
      α ^ 2 * (lam k ^ 2 * Real.log (lam k ^ 2)) + α ^ 2 * lam k ^ 2 * Real.log (α ^ 2) := by
    by_cases hk : lam k = 0
    · simp [hk]
    · rw [mul_pow, Real.log_mul hα2 (pow_ne_zero 2 hk)]; ring
  have hsum_log : (n : ℝ)⁻¹ * ∑ k : ZMod n, (α * lam k) ^ 2 * Real.log ((α * lam k) ^ 2) =
      α ^ 2 * ((n : ℝ)⁻¹ * ∑ k : ZMod n, lam k ^ 2 * Real.log (lam k ^ 2)) +
        α ^ 2 * ((∑ k : ZMod n, lam k ^ 2) / n) * Real.log (α ^ 2) := by
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [show ∑ x : ZMod n, α ^ 2 * lam x ^ 2 = α ^ 2 * ∑ x : ZMod n, lam x ^ 2 from
      (Finset.mul_sum _ _ _).symm]
    ring
  have hS : ((∑ k : ZMod n, (α * lam k) ^ 2) / n) * Real.log ((∑ k : ZMod n, (α * lam k) ^ 2) / n) =
      α ^ 2 * (((∑ k : ZMod n, lam k ^ 2) / n) * Real.log ((∑ k : ZMod n, lam k ^ 2) / n)) +
        α ^ 2 * ((∑ k : ZMod n, lam k ^ 2) / n) * Real.log (α ^ 2) := by
    rw [hsum]
    by_cases h0 : (∑ k : ZMod n, lam k ^ 2) / n = 0
    · simp [mul_div_assoc, h0]
    · rw [mul_div_assoc, Real.log_mul hα2 h0]; ring
  rw [vecEntropy_def, vecEntropy_def]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hsum_log, hS]; ring

/-- Nonnegativity of `vecEntropy` for every vector `lam : ZMod n → ℝ`. -/
theorem vecEntropy_nonneg (n : ℕ) [NeZero n] (lam : ZMod n → ℝ) : 0 ≤ vecEntropy n lam := by
  let w : ZMod n → ℝ := fun _ ↦ (n : ℝ)⁻¹
  have hjensen := Real.convexOn_mul_log.map_sum_le
    (t := (Finset.univ : Finset (ZMod n))) (w := w) (p := fun k ↦ lam k ^ 2)
    (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n))
    (by simp [w, ZMod.card, mul_inv_cancel₀ (NeZero.ne (n : ℝ))])
    (fun k _ ↦ sq_nonneg (lam k))
  simp only [smul_eq_mul] at hjensen
  have hlhs : ∑ k : ZMod n, w k * lam k ^ 2 = (∑ k : ZMod n, lam k ^ 2) / n := by
    simp only [w, ← Finset.mul_sum]; ring
  have hrhs : ∑ k : ZMod n, w k * (lam k ^ 2 * Real.log (lam k ^ 2)) =
      (n : ℝ)⁻¹ * ∑ k : ZMod n, lam k ^ 2 * Real.log (lam k ^ 2) := by
    simp only [w, ← Finset.mul_sum]
  rw [hlhs, hrhs] at hjensen
  simpa [vecEntropy_def, sub_nonneg] using hjensen

lemma vecEntropy_eq_of_sum_sq_eq_one {n : ℕ} [NeZero n] {lam : ZMod n → ℝ}
    (hnorm : ∑ k : ZMod n, lam k ^ 2 = 1) :
    vecEntropy n lam =
      (n : ℝ)⁻¹ * ∑ k : ZMod n, lam k ^ 2 * Real.log (lam k ^ 2) + (n : ℝ)⁻¹ * Real.log n := by
  rw [vecEntropy_def, hnorm, one_div, Real.log_inv]; ring

private lemma l2Inner_fourierMultiplier_eq_dirichlet {n : ℕ} [NeZero n] (γ : ZMod n → ℝ)
    (f : ZMod n → ℝ) :
    (∑ x : ZMod n, (n : ℝ)⁻¹ * star (f x : ℂ) *
        fourierMultiplier γ (fun y ↦ (f y : ℂ)) x).re =
      (star (fun k ↦ (f k : ℂ)) ⬝ᵥ (dirichletMatrix γ *ᵥ (fun k ↦ (f k : ℂ)))).re := by
  have hsum :
      ∑ x : ZMod n, (n : ℝ)⁻¹ * star (f x : ℂ) * fourierMultiplier γ (fun y ↦ (f y : ℂ)) x =
        star (fun k ↦ (f k : ℂ)) ⬝ᵥ (dirichletMatrix γ *ᵥ (fun k ↦ (f k : ℂ))) := by
    rw [fourierMultiplier_eq_n_smul_dirichletMatrix_mulVec, dotProduct]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, Pi.star_apply]
    calc (n : ℝ)⁻¹ * star (f x : ℂ) * ((n : ℂ) * (dirichletMatrix γ *ᵥ fun y ↦ (f y : ℂ)) x)
        = (((n : ℂ)⁻¹ * (n : ℂ)) * star (f x : ℂ)) *
            (dirichletMatrix γ *ᵥ fun y ↦ (f y : ℂ)) x := by push_cast; ring
      _ = star (f x : ℂ) * (dirichletMatrix γ *ᵥ fun y ↦ (f y : ℂ)) x := by
          rw [inv_mul_cancel₀ (NeZero.ne (n : ℂ)), one_mul]
  rw [hsum]

/-- Explicit matrix equivalence for the cyclic Log–Sobolev inequality on `ZMod n`: the normalized
$L^2(\mathbb{Z}/n\mathbb{Z}, \mu_n)$ LSI for `fourierMultiplier γ` is equivalent to
`H_n[λ] ≤ 2 ⟨λ, Γ λ⟩` for all nonnegative vectors `λ`. -/
theorem lsi_iff_vecEntropy_le {n : ℕ} [NeZero n] (γ : ZMod n → ℝ) :
    (∀ f : ZMod n → ℝ, (∀ x, 0 ≤ f x) →
      (n : ℝ)⁻¹ * ∑ x, f x ^ 2 * Real.log (f x ^ 2) -
        ((n : ℝ)⁻¹ * ∑ x, f x ^ 2) * Real.log ((n : ℝ)⁻¹ * ∑ x, f x ^ 2) ≤
      2 * (∑ x : ZMod n, (n : ℝ)⁻¹ * star ((f x : ℂ)) *
        fourierMultiplier γ (fun y ↦ (f y : ℂ)) x).re) ↔
    (∀ lam : ZMod n → ℝ, (∀ k, 0 ≤ lam k) →
      vecEntropy n lam ≤
        2 * (star (fun k ↦ (lam k : ℂ)) ⬝ᵥ (dirichletMatrix γ *ᵥ (fun k ↦ (lam k : ℂ)))).re) := by
  refine forall₂_congr fun f _ ↦ ?_
  have hL : (n : ℝ)⁻¹ * ∑ x, f x ^ 2 * Real.log (f x ^ 2) -
      ((n : ℝ)⁻¹ * ∑ x, f x ^ 2) * Real.log ((n : ℝ)⁻¹ * ∑ x, f x ^ 2) = vecEntropy n f := by
    simp only [vecEntropy_def, inv_mul_eq_div]
  rw [hL, l2Inner_fourierMultiplier_eq_dirichlet]

/-- Real quadratic-form equivalence for the cyclic Log–Sobolev inequality using
`ProbabilityTheory.l2Inner` against the uniform measure and `dirichletMatrixReal`. -/
theorem lsi_iff_vecEntropy_le_real {n : ℕ} [NeZero n] (γ : ZMod n → ℝ) :
    (∀ f : ZMod n → ℝ, (∀ x, 0 ≤ f x) →
      (n : ℝ)⁻¹ * ∑ x, f x ^ 2 * Real.log (f x ^ 2) -
        ((n : ℝ)⁻¹ * ∑ x, f x ^ 2) * Real.log ((n : ℝ)⁻¹ * ∑ x, f x ^ 2) ≤
      2 * ProbabilityTheory.l2Inner (fun _ : ZMod n ↦ (n : ℝ)⁻¹) f
        (fun x ↦ (fourierMultiplier γ (fun y ↦ (f y : ℂ)) x).re)) ↔
    (∀ lam : ZMod n → ℝ, (∀ k, 0 ≤ lam k) →
      vecEntropy n lam ≤ 2 * (lam ⬝ᵥ (dirichletMatrixReal γ *ᵥ lam))) := by
  have hlhs (f : ZMod n → ℝ) :
      ProbabilityTheory.l2Inner (fun _ : ZMod n ↦ (n : ℝ)⁻¹) f
          (fun x ↦ (fourierMultiplier γ (fun y ↦ (f y : ℂ)) x).re) =
        (∑ x : ZMod n, (n : ℝ)⁻¹ * star ((f x : ℂ)) *
          fourierMultiplier γ (fun y ↦ (f y : ℂ)) x).re := by
    rw [ProbabilityTheory.l2Inner_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    calc (n : ℝ)⁻¹ * (f x * (fourierMultiplier γ (fun y ↦ (f y : ℂ)) x).re)
        = (((n : ℝ)⁻¹ * f x : ℝ) : ℂ).re *
            (fourierMultiplier γ (fun y ↦ (f y : ℂ)) x).re := by rw [Complex.ofReal_re]; ring
      _ = ((((n : ℝ)⁻¹ * f x : ℝ) : ℂ) * fourierMultiplier γ (fun y ↦ (f y : ℂ)) x).re :=
          (Complex.re_ofReal_mul _ _).symm
      _ = ((n : ℝ)⁻¹ * star (f x : ℂ) * fourierMultiplier γ (fun y ↦ (f y : ℂ)) x).re := by
          simp [Complex.conj_ofReal]
  simp_rw [hlhs]
  rw [lsi_iff_vecEntropy_le]
  refine forall₂_congr fun lam _ ↦ ?_
  rw [show (fun k ↦ (lam k : ℂ)) = Complex.ofReal ∘ lam from rfl,
    dotProduct_dirichletMatrixReal_eq]

end EntropyAndLSI

/-! ### 4. KKT necessary conditions and $\mu$-absorbing reduction -/

section KKTFramework

/-- Karush–Kuhn–Tucker first-order necessary conditions under LICQ (pointwise `ContDiffAt`
regularity): a feasible local minimizer `xStar` satisfying LICQ admits unique multipliers
`(μ, ν)` satisfying Lagrangian stationarity, feasibility, complementary slackness, and `0 ≤ ν`. -/
theorem existsUnique_kkt_multipliers_at
    {X E I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [Fintype E] [Fintype I]
    {g : X → ℝ} {cEq : E → X → ℝ} {cIneq : I → X → ℝ} {xStar : X}
    (hg : ContDiffAt ℝ 1 g xStar) (hcEq : ∀ i, ContDiffAt ℝ 1 (cEq i) xStar)
    (hcIneq : ∀ j, ContDiffAt ℝ 1 (cIneq j) xStar)
    (hfeas : (∀ i, cEq i xStar = 0) ∧ (∀ j, 0 ≤ cIneq j xStar))
    (hmin : IsLocalMinOn g {x | (∀ i, cEq i x = 0) ∧ (∀ j, 0 ≤ cIneq j x)} xStar)
    (hlicq : LinearIndependent ℝ (Sum.elim (fun i : E ↦ ∇ (cEq i) xStar)
      (fun j : {j : I // cIneq j xStar = 0} ↦ ∇ (cIneq j.1) xStar))) :
    ∃! p : (E → ℝ) × (I → ℝ),
      ∇ (fun x ↦ g x - (∑ i, p.1 i * cEq i x) - (∑ j, p.2 j * cIneq j x)) xStar = 0 ∧
      (∀ i, cEq i xStar = 0) ∧ (∀ j, 0 ≤ cIneq j xStar) ∧
      (∀ j, p.2 j * cIneq j xStar = 0) ∧ (∀ j, 0 ≤ p.2 j) := by
  let P : Optimization.NonlinearProgram X E I := ⟨g, cEq, cIneq⟩
  have hPfeas : P.IsFeasible xStar := (P.isFeasible_iff xStar).2 hfeas
  have hPmin : IsLocalMinOn P.obj P.feasibleSet xStar := by
    simpa [P, P.feasibleSet_def, P.isFeasible_def] using hmin
  have hPlicq : P.HasLICQ xStar := (P.hasLICQ_iff_gradient xStar).2 hlicq
  have hgdiff : DifferentiableAt ℝ P.obj xStar := hg.differentiableAt one_ne_zero
  have hcEqdiff : ∀ i, DifferentiableAt ℝ (P.eqCon i) xStar :=
    fun i ↦ (hcEq i).differentiableAt one_ne_zero
  have hcIneqdiff : ∀ j, DifferentiableAt ℝ (P.ineqCon j) xStar :=
    fun j ↦ (hcIneq j).differentiableAt one_ne_zero
  obtain ⟨p0, hp0, huniq⟩ := P.existsUnique_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
    hPfeas hPmin hgdiff hcEq hcIneq hPlicq
  have hkkt_iff (p : (E → ℝ) × (I → ℝ)) :
      P.IsKKTPoint xStar p.1 p.2 ↔
        (∇ (fun x ↦ g x - (∑ i, p.1 i * cEq i x) - (∑ j, p.2 j * cIneq j x)) xStar = 0 ∧
          (∀ i, cEq i xStar = 0) ∧ (∀ j, 0 ≤ cIneq j xStar) ∧
          (∀ j, p.2 j * cIneq j xStar = 0) ∧ (∀ j, 0 ≤ p.2 j)) := by
    rw [P.isKKTPoint_iff_gradient_lagrangian p.1 p.2 hgdiff hcEqdiff hcIneqdiff,
      P.isFeasible_iff]
    simp only [P.lagrangian_apply]
    tauto
  refine ⟨p0, (hkkt_iff p0).1 hp0, fun p hp ↦ huniq p ((hkkt_iff p).2 hp)⟩

/-- Karush–Kuhn–Tucker first-order necessary conditions under LICQ (`C^1` objective and
constraints). -/
theorem existsUnique_kkt_multipliers
    {X E I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [Fintype E] [Fintype I]
    {g : X → ℝ} {cEq : E → X → ℝ} {cIneq : I → X → ℝ} {xStar : X}
    (hg : ContDiff ℝ 1 g) (hcEq : ∀ i, ContDiff ℝ 1 (cEq i))
    (hcIneq : ∀ j, ContDiff ℝ 1 (cIneq j))
    (hfeas : (∀ i, cEq i xStar = 0) ∧ (∀ j, 0 ≤ cIneq j xStar))
    (hmin : IsLocalMinOn g {x | (∀ i, cEq i x = 0) ∧ (∀ j, 0 ≤ cIneq j x)} xStar)
    (hlicq : LinearIndependent ℝ (Sum.elim (fun i : E ↦ ∇ (cEq i) xStar)
      (fun j : {j : I // cIneq j xStar = 0} ↦ ∇ (cIneq j.1) xStar))) :
    ∃! p : (E → ℝ) × (I → ℝ),
      ∇ (fun x ↦ g x - (∑ i, p.1 i * cEq i x) - (∑ j, p.2 j * cIneq j x)) xStar = 0 ∧
      (∀ i, cEq i xStar = 0) ∧ (∀ j, 0 ≤ cIneq j xStar) ∧
      (∀ j, p.2 j * cIneq j xStar = 0) ∧ (∀ j, 0 ≤ p.2 j) :=
  existsUnique_kkt_multipliers_at hg.contDiffAt (fun i ↦ (hcEq i).contDiffAt)
    (fun j ↦ (hcIneq j).contDiffAt) hfeas hmin hlicq

/-- The $\mu$-absorbed KKT optimality system on `ZMod n → ℝ` for a matrix `Q`:
`4 (Q *ᵥ lam) j - (4 / n) lam j log(lam j) - nu j = 0`, `0 < ‖lam‖_2^2 < n`, `0 ≤ lam`,
`lam * nu = 0`, `0 ≤ nu`. -/
def HasKKTAbsorbedSol {n : ℕ} [NeZero n] (Q : Matrix (ZMod n) (ZMod n) ℝ)
    (lam nu : ZMod n → ℝ) : Prop :=
  (∀ j, 4 * (Q *ᵥ lam) j - (4 / (n : ℝ)) * (lam j * Real.log (lam j)) - nu j = 0) ∧
    0 < (∑ k : ZMod n, lam k ^ 2) ∧ (∑ k : ZMod n, lam k ^ 2) < (n : ℝ) ∧
    (∀ j, 0 ≤ lam j) ∧ (∀ j, lam j * nu j = 0) ∧ (∀ j, 0 ≤ nu j)

/-- Definitional unfolding of `HasKKTAbsorbedSol`. -/
lemma hasKKTAbsorbedSol_def {n : ℕ} [NeZero n] (Q : Matrix (ZMod n) (ZMod n) ℝ)
    (lam nu : ZMod n → ℝ) :
    HasKKTAbsorbedSol Q lam nu =
      ((∀ j, 4 * (Q *ᵥ lam) j - (4 / (n : ℝ)) * (lam j * Real.log (lam j)) - nu j = 0) ∧
        0 < (∑ k : ZMod n, lam k ^ 2) ∧ (∑ k : ZMod n, lam k ^ 2) < (n : ℝ) ∧
        (∀ j, 0 ≤ lam j) ∧ (∀ j, lam j * nu j = 0) ∧ (∀ j, 0 ≤ nu j)) := rfl

/-- Equivalent expanded characterization of `HasKKTAbsorbedSol`. -/
@[simp, grind =]
lemma hasKKTAbsorbedSol_iff {n : ℕ} [NeZero n] (Q : Matrix (ZMod n) (ZMod n) ℝ)
    (lam nu : ZMod n → ℝ) :
    HasKKTAbsorbedSol Q lam nu ↔
      (∀ j, 4 * (Q *ᵥ lam) j - (4 / (n : ℝ)) * (lam j * Real.log (lam j)) - nu j = 0) ∧
        0 < (∑ k : ZMod n, lam k ^ 2) ∧ (∑ k : ZMod n, lam k ^ 2) < (n : ℝ) ∧
        (∀ j, 0 ≤ lam j) ∧ (∀ j, lam j * nu j = 0) ∧ (∀ j, 0 ≤ nu j) := Iff.rfl

private lemma hasDerivAt_sq_mul_log_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ 2 * Real.log (t ^ 2)) (4 * x * Real.log x + 2 * x) x := by
  by_cases hx : x = 0
  · subst hx
    simp only [mul_zero, zero_mul, add_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have heq : (fun t : ℝ ↦ t⁻¹ • (t ^ 2 * Real.log (t ^ 2) - 0 ^ 2 * Real.log (0 ^ 2))) =ᶠ[𝓝[≠] 0]
        fun t : ℝ ↦ 2 * (t * Real.log t) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := ht
      simp only [smul_eq_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        sub_zero]
      rw [sq, Real.log_mul ht0 ht0]; field_simp [ht0]; ring
    have heq' : (fun t : ℝ ↦ t⁻¹ • ((0 + t) ^ 2 * Real.log ((0 + t) ^ 2) -
        0 ^ 2 * Real.log (0 ^ 2))) =ᶠ[𝓝[≠] 0] fun t : ℝ ↦ 2 * (t * Real.log t) := by
      simpa only [zero_add] using heq
    refine Filter.Tendsto.congr' heq'.symm ?_
    have hcont : Continuous (fun t : ℝ ↦ 2 * (t * Real.log t)) :=
      continuous_const.mul Real.continuous_mul_log
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  · have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have hmul := hpow.mul (hpow.log (pow_ne_zero 2 hx))
    have hderiv_eq : 2 * x * Real.log (x ^ 2) + x ^ 2 * (2 * x / x ^ 2) =
        4 * x * Real.log x + 2 * x := by
      rw [sq, Real.log_mul hx hx]; field_simp [hx]; ring
    rwa [hderiv_eq] at hmul

private lemma contDiff_sq_mul_log_sq :
    ContDiff ℝ 1 (fun t : ℝ ↦ t ^ 2 * Real.log (t ^ 2)) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_sq_mul_log_sq x).differentiableAt, ?_⟩
  have hderiv : deriv (fun t : ℝ ↦ t ^ 2 * Real.log (t ^ 2)) =
      fun x ↦ 4 * x * Real.log x + 2 * x := funext fun x ↦ (hasDerivAt_sq_mul_log_sq x).deriv
  rw [hderiv]
  have hcont : Continuous (fun x : ℝ ↦ 4 * (x * Real.log x) + 2 * x) :=
    (continuous_const.mul Real.continuous_mul_log).add (continuous_const.mul continuous_id)
  convert hcont using 1; ext x; ring

private lemma hasGradientAt_of_dotProduct {n : ℕ} [NeZero n] {f : EuclideanSpace ℝ (ZMod n) → ℝ}
    {L : EuclideanSpace ℝ (ZMod n) →L[ℝ] ℝ} {x g' : EuclideanSpace ℝ (ZMod n)}
    (hf : HasFDerivAt f L x) (hL : ∀ v, ∑ j : ZMod n, g' j * v j = L v) :
    HasGradientAt f g' x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hf using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct]
  rw [← hL v]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]

private lemma hasFDerivAt_obj_of_isSymm {n : ℕ} [NeZero n]
    {Q : Matrix (ZMod n) (ZMod n) ℝ}
    {x : EuclideanSpace ℝ (ZMod n)} (hsum : ∑ k : ZMod n, x k ^ 2 = 1) :
    ∃ L : EuclideanSpace ℝ (ZMod n) →L[ℝ] ℝ,
      HasFDerivAt
        (fun y : EuclideanSpace ℝ (ZMod n) ↦ 2 * (y.ofLp ⬝ᵥ (Q *ᵥ y.ofLp)) - vecEntropy n y.ofLp)
        L x ∧
      (∀ v : EuclideanSpace ℝ (ZMod n),
        L v = (∑ i : ZMod n, ∑ j : ZMod n, 2 * Q i j * (x i * v j + x j * v i)) -
          ((n : ℝ)⁻¹ * ∑ k : ZMod n, (4 * x k * Real.log (x k) + 2 * x k) * v k -
            (Real.log ((n : ℝ)⁻¹) + 1) * ((n : ℝ)⁻¹ * ∑ k : ZMod n, (2 * x k) * v k))) := by
  let proj : ZMod n → (EuclideanSpace ℝ (ZMod n) →L[ℝ] ℝ) := fun k ↦ EuclideanSpace.proj k
  have hcoord (k : ZMod n) : HasFDerivAt (fun y : EuclideanSpace ℝ (ZMod n) ↦ y k) (proj k) x :=
    (proj k).hasFDerivAt
  let Lquad : EuclideanSpace ℝ (ZMod n) →L[ℝ] ℝ :=
    ∑ i : ZMod n, ∑ j : ZMod n, (2 * Q i j) • (x i • proj j + x j • proj i)
  have hquad : HasFDerivAt (fun y : EuclideanSpace ℝ (ZMod n) ↦ 2 * (y.ofLp ⬝ᵥ (Q *ᵥ y.ofLp)))
      Lquad x := by
    have hfun : (fun y : EuclideanSpace ℝ (ZMod n) ↦ 2 * (y.ofLp ⬝ᵥ (Q *ᵥ y.ofLp))) =
        fun y ↦ ∑ i : ZMod n, ∑ j : ZMod n, (2 * Q i j) * (y i * y j) := by
      ext y; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfun]
    refine HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ ?_
    simpa [smul_add, add_comm] using ((hcoord i).mul (hcoord j)).const_mul (2 * Q i j)
  let Le1 : EuclideanSpace ℝ (ZMod n) →L[ℝ] ℝ :=
    (n : ℝ)⁻¹ • ∑ k : ZMod n, (4 * x k * Real.log (x k) + 2 * x k) • proj k
  have he1 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (ZMod n) ↦ (n : ℝ)⁻¹ * ∑ k : ZMod n, y k ^ 2 * Real.log (y k ^ 2))
      Le1 x := by
    have hk (k : ZMod n) :
        HasFDerivAt (fun y : EuclideanSpace ℝ (ZMod n) ↦ y k ^ 2 * Real.log (y k ^ 2))
          ((4 * x k * Real.log (x k) + 2 * x k) • proj k) x := by
      simpa only [Function.comp_def] using
        (hasDerivAt_sq_mul_log_sq (x k)).comp_hasFDerivAt x (hcoord k)
    exact (HasFDerivAt.fun_sum fun k _ ↦ hk k).const_mul (n : ℝ)⁻¹
  have hS : HasFDerivAt (fun y : EuclideanSpace ℝ (ZMod n) ↦ (∑ k : ZMod n, y k ^ 2) / n)
      ((n : ℝ)⁻¹ • ∑ k : ZMod n, (2 * x k) • proj k) x := by
    have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (ZMod n) ↦ ∑ k : ZMod n, y k ^ 2)
        (∑ k : ZMod n, (2 * x k) • proj k) x :=
      HasFDerivAt.fun_sum fun k _ ↦ by simpa using (hcoord k).pow 2
    simpa [div_eq_inv_mul] using hsq.const_mul (n : ℝ)⁻¹
  have hmulLog : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (Real.log ((n : ℝ)⁻¹) + 1)
      ((∑ k : ZMod n, x k ^ 2) / n) := by
    rw [show (∑ k : ZMod n, x k ^ 2) / n = (n : ℝ)⁻¹ by rw [hsum, one_div]]
    exact Real.hasDerivAt_mul_log (inv_ne_zero (NeZero.ne (n : ℝ)))
  let Le2 : EuclideanSpace ℝ (ZMod n) →L[ℝ] ℝ :=
    (Real.log ((n : ℝ)⁻¹) + 1) • ((n : ℝ)⁻¹ • ∑ k : ZMod n, (2 * x k) • proj k)
  have he2 : HasFDerivAt (fun y : EuclideanSpace ℝ (ZMod n) ↦
      ((∑ k : ZMod n, y k ^ 2) / n) * Real.log ((∑ k : ZMod n, y k ^ 2) / n)) Le2 x := by
    simpa only [Function.comp_def] using hmulLog.comp_hasFDerivAt x hS
  refine ⟨Lquad - (Le1 - Le2), ?_, fun v ↦ ?_⟩
  · simpa only [Pi.sub_def, vecEntropy_def] using hquad.sub (he1.sub he2)
  · simp only [Lquad, Le1, Le2, FunLike.coe_sub, FunLike.coe_sum, FunLike.coe_smul,
      FunLike.coe_add, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact congrArg₂ (· - ·) rfl (congrArg₂ (· - ·) rfl rfl)

private lemma contDiffAt_obj {n : ℕ} [NeZero n] (Q : Matrix (ZMod n) (ZMod n) ℝ)
    {x : EuclideanSpace ℝ (ZMod n)} (hsum : ∑ k : ZMod n, x k ^ 2 = 1) :
    ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (ZMod n) ↦
      2 * (y.ofLp ⬝ᵥ (Q *ᵥ y.ofLp)) - vecEntropy n y.ofLp) x := by
  have hcoord (k : ZMod n) : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (ZMod n) ↦ y k) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt
  have hquad : ContDiffAt ℝ 1
      (fun y : EuclideanSpace ℝ (ZMod n) ↦ 2 * (y.ofLp ⬝ᵥ (Q *ᵥ y.ofLp))) x := by
    have hfun : (fun y : EuclideanSpace ℝ (ZMod n) ↦ 2 * (y.ofLp ⬝ᵥ (Q *ᵥ y.ofLp))) =
        fun y ↦ ∑ i : ZMod n, ∑ j : ZMod n, (2 * Q i j) * (y i * y j) := by
      ext y; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfun]
    exact ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦
      contDiffAt_const.mul ((hcoord i).mul (hcoord j))
  have he1 : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (ZMod n) ↦
      (n : ℝ)⁻¹ * ∑ k : ZMod n, y k ^ 2 * Real.log (y k ^ 2)) x :=
    contDiffAt_const.mul
      (ContDiffAt.sum fun k _ ↦ contDiff_sq_mul_log_sq.contDiffAt.comp x (hcoord k))
  have hS : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (ZMod n) ↦ (∑ k : ZMod n, y k ^ 2) / n) x :=
    (ContDiffAt.sum fun k _ ↦ (hcoord k).pow 2).div_const (n : ℝ)
  have hS_ne : (∑ k : ZMod n, x k ^ 2) / n ≠ 0 := by
    rw [hsum, one_div]; exact inv_ne_zero (NeZero.ne (n : ℝ))
  have he2 : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (ZMod n) ↦
      ((∑ k : ZMod n, y k ^ 2) / n) * Real.log ((∑ k : ZMod n, y k ^ 2) / n)) x :=
    hS.mul (hS.log hS_ne)
  simpa only [vecEntropy_def] using hquad.sub (he1.sub he2)

private lemma continuous_obj {n : ℕ} [NeZero n] (Q : Matrix (ZMod n) (ZMod n) ℝ) :
    Continuous (fun y : EuclideanSpace ℝ (ZMod n) ↦
      2 * (y.ofLp ⬝ᵥ (Q *ᵥ y.ofLp)) - vecEntropy n y.ofLp) := by
  have hcoord (k : ZMod n) : Continuous (fun y : EuclideanSpace ℝ (ZMod n) ↦ y k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  have hquad : Continuous (fun y : EuclideanSpace ℝ (ZMod n) ↦ 2 * (y.ofLp ⬝ᵥ (Q *ᵥ y.ofLp))) := by
    have hfun : (fun y : EuclideanSpace ℝ (ZMod n) ↦ 2 * (y.ofLp ⬝ᵥ (Q *ᵥ y.ofLp))) =
        fun y ↦ ∑ i : ZMod n, ∑ j : ZMod n, (2 * Q i j) * (y i * y j) := by
      ext y; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfun]; fun_prop
  have he1 : Continuous (fun y : EuclideanSpace ℝ (ZMod n) ↦
      (n : ℝ)⁻¹ * ∑ k : ZMod n, y k ^ 2 * Real.log (y k ^ 2)) :=
    continuous_const.mul (continuous_finsetSum _ fun k _ ↦
      Real.continuous_mul_log.comp ((hcoord k).pow 2))
  have hS : Continuous (fun y : EuclideanSpace ℝ (ZMod n) ↦ (∑ k : ZMod n, y k ^ 2) / n) :=
    (continuous_finsetSum _ fun k _ ↦ (hcoord k).pow 2).div_const (n : ℝ)
  have he2 : Continuous (fun y : EuclideanSpace ℝ (ZMod n) ↦
      ((∑ k : ZMod n, y k ^ 2) / n) * Real.log ((∑ k : ZMod n, y k ^ 2) / n)) :=
    Real.continuous_mul_log.comp hS
  have hsplit : (fun y : EuclideanSpace ℝ (ZMod n) ↦
      2 * (y.ofLp ⬝ᵥ (Q *ᵥ y.ofLp)) - vecEntropy n y.ofLp) =
      (fun y ↦ 2 * (y.ofLp ⬝ᵥ (Q *ᵥ y.ofLp))) -
        ((fun y ↦ (n : ℝ)⁻¹ * ∑ k : ZMod n, y k ^ 2 * Real.log (y k ^ 2)) -
          fun y ↦ ((∑ k : ZMod n, y k ^ 2) / n) * Real.log ((∑ k : ZMod n, y k ^ 2) / n)) := by
    ext y; simp [vecEntropy_def]
  rw [hsplit]
  exact hquad.sub (he1.sub he2)

private lemma licq_posSphere {n : ℕ} [NeZero n] {x : EuclideanSpace ℝ (ZMod n)}
    (hsum : ∑ k : ZMod n, x k ^ 2 = 1) :
    LinearIndependent ℝ (Sum.elim (fun _ : Unit ↦ ∇ (fun y : EuclideanSpace ℝ (ZMod n) ↦
        (∑ k : ZMod n, y k ^ 2) - 1) x)
      (fun j : {j : ZMod n // x j = 0} ↦ ∇ (fun y : EuclideanSpace ℝ (ZMod n) ↦ y j.1) x)) := by
  have heqGrad : ∇ (fun y : EuclideanSpace ℝ (ZMod n) ↦ (∑ k : ZMod n, y k ^ 2) - 1) x =
      (2 : ℝ) • x := by
    let L0 : EuclideanSpace ℝ (ZMod n) →L[ℝ] ℝ :=
      ∑ k : ZMod n, (2 * x k) • EuclideanSpace.proj (𝕜 := ℝ) k
    have hd0 : HasFDerivAt
        (fun y : EuclideanSpace ℝ (ZMod n) ↦ (∑ k : ZMod n, y k ^ 2) - 1) L0 x := by
      refine (HasFDerivAt.fun_sum fun k _ ↦ ?_).sub_const (1 : ℝ)
      simpa using (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.pow 2
    refine HasGradientAt.gradient (hasGradientAt_of_dotProduct hd0 fun v ↦ ?_)
    simp only [L0, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      PiLp.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by
      have hpk : (EuclideanSpace.proj (𝕜 := ℝ) k) v = v k := rfl
      rw [hpk]
  have hineqGrad (j : ZMod n) :
      ∇ (fun y : EuclideanSpace ℝ (ZMod n) ↦ y j) x =
        WithLp.toLp 2 (Pi.single j (1 : ℝ)) := by
    refine HasGradientAt.gradient
      (hasGradientAt_of_dotProduct (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt fun v ↦ ?_)
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcoords (k : ZMod n) :
      c (Sum.inl ()) * (2 * x k) +
        ∑ j : {j : ZMod n // x j = 0}, c (Sum.inr j) * (if j.1 = k then 1 else 0) = 0 := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (ZMod n) ↦ v k) hc
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr,
      heqGrad, hineqGrad, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
      WithLp.ofLp_sum, Finset.sum_apply] at h0
    have hsum_eq : ∑ j : {j : ZMod n // x j = 0}, c (Sum.inr j) * (if j.1 = k then 1 else 0) =
        ∑ j : {j : ZMod n // x j = 0}, c (Sum.inr j) * (Pi.single j.1 (1 : ℝ) : ZMod n → ℝ) k := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Pi.single_apply, eq_comm]
    rw [hsum_eq]; linarith
  obtain ⟨k₀, hk₀⟩ : ∃ k : ZMod n, x k ≠ 0 := by
    by_contra hall; push Not at hall
    have hzero : ∑ k : ZMod n, x k ^ 2 = 0 := Finset.sum_eq_zero fun k _ ↦ by simp [hall k]
    linarith
  have hc0 : c (Sum.inl ()) = 0 := by
    have hk := hcoords k₀
    have hsum0 : ∑ j : {j : ZMod n // x j = 0},
        c (Sum.inr j) * (if j.1 = k₀ then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [show j.1 ≠ k₀ from fun h ↦ hk₀ (h ▸ j.2)]
    rw [hsum0, add_zero] at hk
    exact (mul_eq_zero.mp hk).resolve_right (mul_ne_zero two_ne_zero hk₀)
  rintro (_ | j)
  · exact hc0
  · have hj := hcoords j.1
    rw [hc0, zero_mul, zero_add] at hj
    have hsingle : ∑ i : {i : ZMod n // x i = 0},
        c (Sum.inr i) * (if i.1 = j.1 then (1 : ℝ) else 0) = c (Sum.inr j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [show i.1 ≠ j.1 from fun h ↦ hij (Subtype.ext h)]
      · intro hjmem; exact absurd (Finset.mem_univ j) hjmem
    rwa [hsingle] at hj

private lemma neg_obj_of_kkt_point {n : ℕ} [NeZero n] {Q : Matrix (ZMod n) (ZMod n) ℝ}
    {xStar : EuclideanSpace ℝ (ZMod n)} (hsum : ∑ k : ZMod n, xStar k ^ 2 = 1)
    {μ : ℝ} {nuStar : ZMod n → ℝ}
    (hstat : ∀ j : ZMod n,
      4 * (Q *ᵥ xStar.ofLp) j - (4 / (n : ℝ)) * (xStar j * Real.log (xStar j)) -
        (2 / (n : ℝ)) * Real.log n * xStar j - μ * (2 * xStar j) - nuStar j = 0)
    (hslack : ∀ j : ZMod n, nuStar j * xStar j = 0) :
    μ = 2 * (xStar.ofLp ⬝ᵥ (Q *ᵥ xStar.ofLp)) - vecEntropy n xStar.ofLp := by
  have hmul_sum : ∑ j : ZMod n,
      (4 * (Q *ᵥ xStar.ofLp) j - (4 / (n : ℝ)) * (xStar j * Real.log (xStar j)) -
        (2 / (n : ℝ)) * Real.log n * xStar j - μ * (2 * xStar j) - nuStar j) * xStar j = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hstat j, zero_mul]
  have hterm_log (j : ZMod n) : xStar j * Real.log (xStar j) * xStar j =
      (1 / 2 : ℝ) * (xStar j ^ 2 * Real.log (xStar j ^ 2)) := by
    by_cases hj : xStar j = 0
    · simp [hj]
    · rw [sq, Real.log_mul hj hj]; ring
  have hq : ∑ j : ZMod n, 4 * (Q *ᵥ xStar.ofLp) j * xStar j =
      4 * (xStar.ofLp ⬝ᵥ (Q *ᵥ xStar.ofLp)) := by
    rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hl : ∑ j : ZMod n, (4 / (n : ℝ)) * (xStar j * Real.log (xStar j)) * xStar j =
      2 * (n : ℝ)⁻¹ * ∑ j : ZMod n, xStar j ^ 2 * Real.log (xStar j ^ 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [mul_assoc, hterm_log]; ring
  have hln : ∑ j : ZMod n, (2 / (n : ℝ)) * Real.log n * xStar j * xStar j =
      2 * (n : ℝ)⁻¹ * Real.log n := by
    calc ∑ j : ZMod n, (2 / (n : ℝ)) * Real.log n * xStar j * xStar j
        = (2 * (n : ℝ)⁻¹ * Real.log n) * ∑ j : ZMod n, xStar j ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 2 * (n : ℝ)⁻¹ * Real.log n := by rw [hsum, mul_one]
  have hμ : ∑ j : ZMod n, μ * (2 * xStar j) * xStar j = 2 * μ := by
    calc ∑ j : ZMod n, μ * (2 * xStar j) * xStar j
        = (2 * μ) * ∑ j : ZMod n, xStar j ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 2 * μ := by rw [hsum, mul_one]
  have hnu : ∑ j : ZMod n, nuStar j * xStar j = 0 := Finset.sum_eq_zero fun j _ ↦ hslack j
  simp only [sub_mul, Finset.sum_sub_distrib, hq, hl, hln, hμ, hnu, sub_zero] at hmul_sum
  have hH := vecEntropy_eq_of_sum_sq_eq_one hsum
  linarith

/-- If the $\mu$-absorbed KKT system `HasKKTAbsorbedSol Q` has no solution for a symmetric matrix
`Q`, then `2 ⟨λ, Q λ⟩ - H_n[λ] ≥ 0` on the positive unit sphere `S^{n-1}_+`. -/
theorem nonneg_on_posSphere_of_not_exists_hasKKTAbsorbedSol {n : ℕ} [NeZero n]
    {Q : Matrix (ZMod n) (ZMod n) ℝ} (hQ : Q.IsSymm)
    (hno : ¬ ∃ lam nu, HasKKTAbsorbedSol Q lam nu) :
    ∀ lam : ZMod n → ℝ, (∀ j, 0 ≤ lam j) → ∑ k : ZMod n, lam k ^ 2 = 1 →
      0 ≤ 2 * (lam ⬝ᵥ (Q *ᵥ lam)) - vecEntropy n lam := by
  classical
  intro lam₀ hlam₀ hnorm₀
  by_contra! hlt
  let g : EuclideanSpace ℝ (ZMod n) → ℝ := fun y ↦
    2 * (y.ofLp ⬝ᵥ (Q *ᵥ y.ofLp)) - vecEntropy n y.ofLp
  let S : Set (EuclideanSpace ℝ (ZMod n)) :=
    {y | (∀ _ : Unit, (∑ k : ZMod n, y k ^ 2) - 1 = 0) ∧ (∀ j : ZMod n, 0 ≤ y j)}
  have hS_compact : IsCompact S := by
    have hsub : S ⊆ Metric.sphere (0 : EuclideanSpace ℝ (ZMod n)) 1 := fun y hy ↦ by
      rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
      simp [Real.norm_eq_abs, sq_abs, sub_eq_zero.mp (hy.1 ())]
    have h1 : IsClosed {y : EuclideanSpace ℝ (ZMod n) | (∑ k : ZMod n, y k ^ 2) - 1 = 0} :=
      isClosed_eq ((continuous_finsetSum _ fun k _ ↦
        (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.pow 2).sub continuous_const) continuous_const
    have h2 : IsClosed {y : EuclideanSpace ℝ (ZMod n) | ∀ j : ZMod n, 0 ≤ y j} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun j ↦
        isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
    have hS_eq : S = {y : EuclideanSpace ℝ (ZMod n) | (∑ k : ZMod n, y k ^ 2) - 1 = 0} ∩
        {y : EuclideanSpace ℝ (ZMod n) | ∀ j : ZMod n, 0 ≤ y j} := by ext y; simp [S]
    exact (isCompact_sphere (0 : EuclideanSpace ℝ (ZMod n)) 1).of_isClosed_subset
      (hS_eq ▸ h1.inter h2) hsub
  have hy₀ : WithLp.toLp 2 lam₀ ∈ S := ⟨fun _ ↦ sub_eq_zero.mpr hnorm₀, hlam₀⟩
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
    hS_compact.exists_isMinOn ⟨WithLp.toLp 2 lam₀, hy₀⟩ (continuous_obj Q).continuousOn
  have hg_lt : g xStar < 0 := (hxStar_min hy₀).trans_lt hlt
  have hxStar_sum : ∑ k : ZMod n, xStar k ^ 2 = 1 := sub_eq_zero.mp (hxStar_mem.1 ())
  have hcEq : ∀ _ : Unit, ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (ZMod n) ↦
      (∑ k : ZMod n, y k ^ 2) - 1) := fun _ ↦
    (ContDiff.sum fun k _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.pow 2).sub contDiff_const
  have hcIneq : ∀ j : ZMod n, ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (ZMod n) ↦ y j) :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  obtain ⟨⟨μStar, nuStar⟩, ⟨hgrad, _, hxStar_nn, hslack, hnu_nn⟩, _⟩ :=
    existsUnique_kkt_multipliers_at (contDiffAt_obj Q hxStar_sum) (fun i ↦ (hcEq i).contDiffAt)
      (fun j ↦ (hcIneq j).contDiffAt) hxStar_mem hxStar_min.isLocalMinOn
      (licq_posSphere hxStar_sum)
  obtain ⟨Lobj, hLobj_fd, hLobj_eval⟩ := hasFDerivAt_obj_of_isSymm (Q := Q) hxStar_sum
  have hEq_fd : HasFDerivAt
      (fun y : EuclideanSpace ℝ (ZMod n) ↦ ∑ _ : Unit, μStar () * ((∑ k : ZMod n, y k ^ 2) - 1))
      (μStar () • ∑ k : ZMod n, (2 * xStar k) • EuclideanSpace.proj (𝕜 := ℝ) k) xStar := by
    simpa only [Fintype.sum_unique] using
      ((HasFDerivAt.fun_sum fun k _ ↦ by
        simpa using (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.pow 2).sub_const 1).const_mul
        (μStar ())
  have hIneq_fd : HasFDerivAt
      (fun y : EuclideanSpace ℝ (ZMod n) ↦ ∑ j : ZMod n, nuStar j * y j)
      (∑ j : ZMod n, nuStar j • EuclideanSpace.proj (𝕜 := ℝ) j) xStar :=
    HasFDerivAt.fun_sum fun j _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.const_mul _
  have hlag_grad : HasGradientAt
      (fun y : EuclideanSpace ℝ (ZMod n) ↦
        g y - (∑ _ : Unit, μStar () * ((∑ k : ZMod n, y k ^ 2) - 1)) -
          (∑ j : ZMod n, nuStar j * y j))
      (WithLp.toLp 2 fun j : ZMod n ↦
        4 * (Q *ᵥ xStar.ofLp) j - (4 / (n : ℝ)) * (xStar j * Real.log (xStar j)) -
          (2 / (n : ℝ)) * Real.log n * xStar j - μStar () * (2 * xStar j) - nuStar j) xStar := by
    refine hasGradientAt_of_dotProduct ((hLobj_fd.sub hEq_fd).sub hIneq_fd) fun v ↦ ?_
    have hquad_v :
        ∑ i : ZMod n, ∑ j : ZMod n, 2 * Q i j * (xStar i * v j + xStar j * v i) =
          ∑ j : ZMod n, 4 * (Q *ᵥ xStar.ofLp) j * v j := by
      have h1 : ∑ i : ZMod n, ∑ j : ZMod n, 2 * Q i j * (xStar i * v j) =
          ∑ j : ZMod n, 2 * (Q *ᵥ xStar.ofLp) j * v j := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsym : Q i j = Q j i := by simpa using congrFun (congrFun hQ j) i
        rw [hsym]; ring
      have h2 : ∑ i : ZMod n, ∑ j : ZMod n, 2 * Q i j * (xStar j * v i) =
          ∑ i : ZMod n, 2 * (Q *ᵥ xStar.ofLp) i * v i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [mul_add, Finset.sum_add_distrib, h1, h2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [FunLike.coe_sub, FunLike.coe_sum, FunLike.coe_smul, Pi.sub_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, hLobj_eval, hquad_v, Real.log_inv]
    change _ = _ - _ - _
    have hproj_v (k : ZMod n) : (EuclideanSpace.proj (𝕜 := ℝ) k) v = v k := rfl
    simp_rw [hproj_v, Finset.mul_sum]
    simp only [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hstat (j : ZMod n) :
      4 * (Q *ᵥ xStar.ofLp) j - (4 / (n : ℝ)) * (xStar j * Real.log (xStar j)) -
        (2 / (n : ℝ)) * Real.log n * xStar j - μStar () * (2 * xStar j) - nuStar j = 0 :=
    congrArg (fun v : EuclideanSpace ℝ (ZMod n) ↦ v j) (hlag_grad.gradient.symm.trans hgrad)
  have hμ_neg : μStar () < 0 :=
    (neg_obj_of_kkt_point hxStar_sum hstat fun j ↦ hslack j).symm ▸ hg_lt
  let c : ℝ := Real.exp ((n * μStar () + Real.log n) / 2)
  have hc_pos : 0 < c := Real.exp_pos _
  have hc_sq_lt : c ^ 2 < (n : ℝ) := by
    have hmul : c ^ 2 = Real.exp (n * μStar () + Real.log n) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    rw [hmul, Real.exp_add, Real.exp_log hn_pos]
    have hexp_lt : Real.exp (n * μStar ()) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hn_pos hμ_neg)
    nlinarith
  have hlogc : (4 / (n : ℝ)) * Real.log c = 2 * μStar () + (2 / (n : ℝ)) * Real.log n := by
    simp only [c, Real.log_exp]; field_simp [NeZero.ne (n : ℝ)]; ring
  have hsumc : ∑ k : ZMod n, (c • xStar.ofLp) k ^ 2 = c ^ 2 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hxStar_sum, mul_one]
  refine hno ⟨c • xStar.ofLp, c • nuStar, fun j ↦ ?_, hsumc ▸ sq_pos_of_pos hc_pos,
    hsumc ▸ hc_sq_lt, fun j ↦ mul_nonneg hc_pos.le (hxStar_nn j), fun j ↦ ?_,
    fun j ↦ mul_nonneg hc_pos.le (hnu_nn j)⟩
  · have hlogj : (c * xStar j) * Real.log (c * xStar j) =
        c * (xStar j * Real.log (xStar j)) + (c * xStar j) * Real.log c := by
      by_cases hj : xStar j = 0
      · simp [hj]
      · rw [Real.log_mul hc_pos.ne' hj]; ring
    have hmulVec : (Q *ᵥ (c • xStar.ofLp)) j = c * (Q *ᵥ xStar.ofLp) j := by
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    simp only [Pi.smul_apply, smul_eq_mul, hmulVec, hlogj]
    have h1 := congrArg (c * ·) (hstat j)
    rw [mul_zero] at h1
    have hc_term : (4 / (n : ℝ)) * (c * xStar j * Real.log c) =
        c * ((2 / (n : ℝ)) * Real.log n * xStar j + μStar () * (2 * xStar j)) := by
      calc (4 / (n : ℝ)) * (c * xStar j * Real.log c)
          = c * xStar j * ((4 / (n : ℝ)) * Real.log c) := by ring
        _ = c * xStar j * (2 * μStar () + (2 / (n : ℝ)) * Real.log n) := by rw [hlogc]
        _ = c * ((2 / (n : ℝ)) * Real.log n * xStar j + μStar () * (2 * xStar j)) := by ring
    linarith [h1, hc_term]
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [show c * xStar j * (c * nuStar j) = c ^ 2 * (nuStar j * xStar j) by ring, hslack j,
      mul_zero]

/-- Global homogeneous LSI consequence of `nonneg_on_posSphere_of_not_exists_hasKKTAbsorbedSol`:
for all `lam : ZMod n → ℝ` with `0 ≤ lam`, `vecEntropy n lam ≤ 2 * (lam ⬝ᵥ (Q *ᵥ lam))`. -/
theorem vecEntropy_le_two_mul_dotProduct_of_not_exists_hasKKTAbsorbedSol {n : ℕ} [NeZero n]
    {Q : Matrix (ZMod n) (ZMod n) ℝ} (hQ : Q.IsSymm)
    (hno : ¬ ∃ lam nu, HasKKTAbsorbedSol Q lam nu) :
    ∀ lam : ZMod n → ℝ, (∀ j, 0 ≤ lam j) → vecEntropy n lam ≤ 2 * (lam ⬝ᵥ (Q *ᵥ lam)) := by
  intro lam hlam
  by_cases h0 : ∑ k : ZMod n, lam k ^ 2 = 0
  · have hlam0 : lam = 0 := funext fun k ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0 k
        (Finset.mem_univ k))
    subst hlam0; simp
  · have hsum_pos : 0 < ∑ k : ZMod n, lam k ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm h0)
    let r : ℝ := Real.sqrt (∑ k : ZMod n, lam k ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hsum_pos
    let u : ZMod n → ℝ := r⁻¹ • lam
    have hu_nn : ∀ j, 0 ≤ u j := fun j ↦ mul_nonneg (inv_nonneg.mpr hr_pos.le) (hlam j)
    have hu_norm : ∑ k : ZMod n, u k ^ 2 = 1 := by
      have hr2 : r ^ 2 = ∑ k : ZMod n, lam k ^ 2 := Real.sq_sqrt hsum_pos.le
      simp only [u, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ← hr2]
      rw [inv_pow]
      exact inv_mul_cancel₀ (pow_ne_zero 2 hr_pos.ne')
    have hsphere := nonneg_on_posSphere_of_not_exists_hasKKTAbsorbedSol hQ hno u hu_nn hu_norm
    have hlam_eq : lam = r • u := by ext j; simp [u, hr_pos.ne']
    rw [hlam_eq, vecEntropy_homog, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul]
    nlinarith [sq_nonneg r]

end KKTFramework

end Papers.arxiv_2512_03489
