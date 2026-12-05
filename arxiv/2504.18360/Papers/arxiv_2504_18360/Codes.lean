module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Arnault, Philippe Gaborit, Nicolas
   Saussay, "On the Generalization of Kitaev Codes as Generalized Bicycle Codes",
   arXiv:2504.18360 (v1), https://arxiv.org/abs/2504.18360. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CSSPermEquiv
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Circulant Matrices, Generalized Bicycle Codes, and Proposition 2.1

This module formalizes binary circulant matrices $\mathrm{Circ}(A, n)$ associated to polynomials
$A \in \mathbb{F}_2[x]$, Generalized Bicycle (GB) codes $GB(A, B, n)$ as instances of the
canonical shared `InformationTheory.CSSCode`, their general dimension formula
$k = 2 \deg(\gcd(A, B, x^n - 1))$, $X$–$Z$ sector duality $d_X = d_Z$, and Proposition 2.1 via
canonical qubit-permutation equivalences `InformationTheory.CSSCode.PermEquiv`, from François
Arnault, Philippe Gaborit, and Nicolas Saussay, *On the Generalization of Kitaev Codes as
Generalized Bicycle Codes* (`arXiv:2504.18360v1`, Section II.A).

## Main declarations

* `Papers.«arxiv-2504.18360».circulantVec` and `Papers.«arxiv-2504.18360».circulantMatrix`: the
  $n \times n$ binary circulant matrix $\mathrm{Circ}(A, n)$ over $\mathbb{F}_2$ associated to
  $A \in \mathbb{F}_2[x]$ (`circulantMatrix_eq_aeval`, `circulantMatrix_mul_comm`,
  `circulantMatrix_modByMonic`, `circulantMatrix_mul_X_pow_modByMonic`).
* `Papers.«arxiv-2504.18360».gbHX`, `Papers.«arxiv-2504.18360».gbHZ`, and
  `Papers.«arxiv-2504.18360».gbCode`: the Generalized Bicycle code
  $GB(A, B, n) : \mathrm{InformationTheory.CSSCode}\; (\mathrm{ZMod}\;2)\; (\mathrm{ZMod}\;n)\;
  (\mathrm{ZMod}\;n)\; (\mathrm{ZMod}\;n \oplus \mathrm{ZMod}\;n)$.
* `Papers.«arxiv-2504.18360».gbCode_permEquiv_swap`,
  `Papers.«arxiv-2504.18360».gbCode_permEquiv_swapXZ`,
  `Papers.«arxiv-2504.18360».gbCode_xMinDistance_eq_zMinDistance`, and
  `Papers.«arxiv-2504.18360».gbCode_logicalDim`: swap equivalence $GB(A, B, n) \sim GB(B, A, n)$,
  $X$–$Z$ duality $d_X = d_Z$, and the exact dimension formula
  $k(GB(A, B, n)) = 2 \deg(\gcd(A, B, x^n - 1))$ (`main.tex` line 212).
* `Papers.«arxiv-2504.18360».gbCode_permEquiv_comp_pow_mod`,
  `Papers.«arxiv-2504.18360».gbCode_minDistance_one_add_X_pow_eq`,
  `Papers.«arxiv-2504.18360».gbCode_permEquiv_mul_X_pow_mod`: **Proposition 2.1**
  (`\label{prop:equivalent_GB_codes}`, `main.tex` lines 225–277).
* `Papers.«arxiv-2504.18360».stdGBCode`, `Papers.«arxiv-2504.18360».stdGBCode_logicalDim`:
  the canonical $(2, 2)$-GB code $GB(1 + x, 1 + x^\alpha, n)$ of length $2n$ and dimension $k = 2$.
* `Papers.«arxiv-2504.18360».cssEMinDist`: extended-`ℕ∞` CSS minimum distance (taking value `⊤`
  when `logicalDim = 0`, matching `main.tex` line 609).

## Source correspondence

* Section II.A.1 (`main.tex` lines 185–188) ↔ canonical `InformationTheory.CSSCode` and
  `cssEMinDist`.
* Section II.A.2 (`main.tex` lines 190–202) ↔ `circulantVec`, `circulantMatrix`,
  `circulantMatrix_apply_of_natDegree_lt`, `circulantMatrix_eq_aeval`, `circulantMatrix_mul_comm`.
* Section II.A.3 (`main.tex` lines 205–277, `\label{prop:equivalent_GB_codes}`) ↔ `gbHX`, `gbHZ`,
  `gbCode`, `gbCode_permEquiv_swap`, `gbCode_permEquiv_swapXZ`,
  `gbCode_xMinDistance_eq_zMinDistance`, `gbCode_logicalDim`, `gbCode_permEquiv_comp_pow_mod`,
  `gbCode_minDistance_one_add_X_pow_eq`, `gbCode_minDistance_one_add_X_pow_eq_inv`,
  `gbCode_permEquiv_mul_X_pow_mod`, `gbCode_minDistance_mul_X_pow_mod`, `stdGBCode`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_18360

open Matrix Polynomial InformationTheory

/-! ### Section 1: Extended `ℕ∞` Distance Helper (`main.tex` line 609) -/

/-- Extended-natural-number minimum distance in `ℕ∞` of an `InformationTheory.CSSCode`, taking
value `⊤` when `Q.nontrivialLogicalSet = ∅` (`Q.logicalDim = 0`, matching `main.tex` line 609). -/
def cssEMinDist {F mX mZ ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] [Fintype mX] [Fintype mZ] (Q : CSSCode F mX mZ ι) : ℕ∞ :=
  sInf ((fun v : ι → F ↦ (hammingNorm v : ℕ∞)) '' Q.nontrivialLogicalSet)

theorem cssEMinDist_def {F mX mZ ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] [Fintype mX] [Fintype mZ] (Q : CSSCode F mX mZ ι) :
    cssEMinDist Q = sInf ((fun v : ι → F ↦ (hammingNorm v : ℕ∞)) '' Q.nontrivialLogicalSet) := by
  rfl

/-- When `Q.logicalDim = 0` (no logical qubits), the extended minimum distance is `⊤` (`+∞`)
(`main.tex` line 609). -/
theorem cssEMinDist_eq_top_of_logicalDim_eq_zero {F mX mZ ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] [Fintype mX] [Fintype mZ] (Q : CSSCode F mX mZ ι) (hdim : Q.logicalDim = 0) :
    cssEMinDist Q = ⊤ := by
  rw [cssEMinDist_def, Q.nontrivialLogicalSet_eq_empty_of_logicalDim_eq_zero hdim]
  simp

/-- When `0 < Q.logicalDim`, `cssEMinDist Q` equals `(Q.minDistance : ℕ∞)`. -/
theorem cssEMinDist_eq_coe_minDistance {F mX mZ ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] [Fintype mX] [Fintype mZ] (Q : CSSCode F mX mZ ι) (hdim : 0 < Q.logicalDim) :
    cssEMinDist Q = (Q.minDistance : ℕ∞) := by
  rw [cssEMinDist_def]
  refine le_antisymm ?_ (le_sInf ?_)
  · obtain ⟨v, hv, hvw⟩ := Q.exists_hammingNorm_eq_minDistance hdim
    exact hvw ▸ sInf_le ⟨v, hv, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact WithTop.coe_le_coe.mpr (Q.minDistance_le hv)

/-! ### Section 2: Circulant Matrices (`main.tex` Section II.A.2) -/

/-- The first-column vector of the `n × n` circulant matrix associated to a polynomial
`A ∈ 𝔽₂[x]`, folding coefficients modulo `n`: `v_k = ∑_{i ≡ k (mod n)} a_i`. -/
def circulantVec (n : ℕ) (A : (ZMod 2)[X]) (k : ZMod n) : ZMod 2 :=
  ∑ i ∈ A.support.filter (fun i : ℕ ↦ (i : ZMod n) = k), A.coeff i

/-- The `n × n` circulant matrix `Circ(A, n)` over `𝔽₂` associated to `A ∈ 𝔽₂[x]`
(`main.tex` Section II.A.2, lines 192–200). -/
def circulantMatrix (n : ℕ) (A : (ZMod 2)[X]) : Matrix (ZMod n) (ZMod n) (ZMod 2) :=
  Matrix.circulant (circulantVec n A)

theorem circulantMatrix_def (n : ℕ) (A : (ZMod 2)[X]) :
    circulantMatrix n A = Matrix.circulant (circulantVec n A) := by
  rfl

@[simp]
theorem circulantMatrix_apply (n : ℕ) (A : (ZMod 2)[X]) (i j : ZMod n) :
    circulantMatrix n A i j = circulantVec n A (i - j) := by
  rfl

theorem circulantVec_eq_sum (n : ℕ) (A : (ZMod 2)[X]) (k : ZMod n) :
    circulantVec n A k = A.sum (fun i a ↦ if (i : ZMod n) = k then a else 0) := by
  rw [circulantVec, Polynomial.sum_def, Finset.sum_filter]

/-- When all coefficients of `A` of degree `≥ n` vanish, `circulantVec n A k = A.coeff k.val`. -/
theorem circulantVec_of_coeff_eq_zero (n : ℕ) [NeZero n] (A : (ZMod 2)[X])
    (hA : ∀ i ≥ n, A.coeff i = 0) (k : ZMod n) : circulantVec n A k = A.coeff k.val := by
  rw [circulantVec]
  refine Finset.sum_eq_single k.val (fun i hi hik ↦ ?_) (fun hk ↦ by
    simpa [ZMod.natCast_zmod_val] using hk)
  rw [Finset.mem_filter, Polynomial.mem_support_iff] at hi
  have hilt : i < n := by
    by_contra hge
    exact hi.1 (hA i (not_lt.mp hge))
  exact False.elim (hik (by rw [← hi.2, ZMod.val_natCast_of_lt hilt]))

/-- When all coefficients of `A` of degree `≥ n` vanish, the `(i, j)`-entry of `Circ(A, n)` is
`a_{(i - j) mod n}` (`main.tex` lines 193–200). -/
theorem circulantMatrix_apply_of_coeff_eq_zero (n : ℕ) [NeZero n] (A : (ZMod 2)[X])
    (hA : ∀ i ≥ n, A.coeff i = 0) (i j : ZMod n) :
    circulantMatrix n A i j = A.coeff (i - j).val :=
  circulantVec_of_coeff_eq_zero n A hA (i - j)

theorem circulantVec_of_natDegree_lt (n : ℕ) [NeZero n] (A : (ZMod 2)[X])
    (hA : A.natDegree < n) (k : ZMod n) : circulantVec n A k = A.coeff k.val :=
  circulantVec_of_coeff_eq_zero n A
    (fun _ hi ↦ Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hA hi)) k

theorem circulantMatrix_apply_of_natDegree_lt (n : ℕ) [NeZero n] (A : (ZMod 2)[X])
    (hA : A.natDegree < n) (i j : ZMod n) :
    circulantMatrix n A i j = A.coeff (i - j).val :=
  circulantVec_of_natDegree_lt n A hA (i - j)

@[simp]
theorem circulantVec_zero (n : ℕ) : circulantVec n 0 = 0 := by
  ext k; simp [circulantVec_eq_sum]

@[simp]
theorem circulantVec_add (n : ℕ) (A B : (ZMod 2)[X]) :
    circulantVec n (A + B) = circulantVec n A + circulantVec n B := by
  ext k; simp only [circulantVec_eq_sum, Pi.add_apply]
  exact Polynomial.sum_add_index A B _ (by simp) (by intros; split_ifs <;> simp)

theorem circulantVec_monomial (n : ℕ) (m : ℕ) (c : ZMod 2) :
    circulantVec n (Polynomial.monomial m c) = c • Pi.single (m : ZMod n) (1 : ZMod 2) := by
  ext k; simp [circulantVec_eq_sum, Pi.single_apply, eq_comm]

theorem circulantVec_smul (n : ℕ) (c : ZMod 2) (A : (ZMod 2)[X]) :
    circulantVec n (c • A) = c • circulantVec n A := by
  induction A using Polynomial.induction_on' with
  | add P Q hP hQ => rw [smul_add, circulantVec_add, circulantVec_add, smul_add, hP, hQ]
  | monomial m a =>
    rw [Polynomial.smul_monomial, circulantVec_monomial, circulantVec_monomial, smul_eq_mul,
      mul_smul]

@[simp]
theorem circulantVec_one (n : ℕ) :
    circulantVec n 1 = Pi.single (0 : ZMod n) (1 : ZMod 2) := by
  rw [← Polynomial.monomial_zero_one, circulantVec_monomial, one_smul, Nat.cast_zero]

@[simp]
theorem circulantVec_X_pow (n : ℕ) (m : ℕ) :
    circulantVec n (X ^ m) = Pi.single (m : ZMod n) (1 : ZMod 2) := by
  have h : (X ^ m : (ZMod 2)[X]) = Polynomial.monomial m 1 := by
    simp [← Polynomial.C_mul_X_pow_eq_monomial]
  rw [h, circulantVec_monomial, one_smul]

@[simp]
theorem circulantMatrix_zero (n : ℕ) : circulantMatrix n 0 = 0 := by
  simp [circulantMatrix]

@[simp]
theorem circulantMatrix_one (n : ℕ) : circulantMatrix n 1 = 1 := by
  simp [circulantMatrix]

@[simp]
theorem circulantMatrix_add (n : ℕ) (A B : (ZMod 2)[X]) :
    circulantMatrix n (A + B) = circulantMatrix n A + circulantMatrix n B := by
  rw [circulantMatrix, circulantVec_add, Matrix.circulant_add, ← circulantMatrix, ← circulantMatrix]

private theorem circulant_single_mulVec (n : ℕ) [NeZero n] (a : ZMod n) (v : ZMod n → ZMod 2)
    (i : ZMod n) : (Matrix.circulant (Pi.single a (1 : ZMod 2)) *ᵥ v) i = v (i - a) := by
  simp only [mulVec, dotProduct, circulant_apply, Pi.single_apply]
  rw [Finset.sum_eq_single (i - a)]
  · simp
  · intro j _ hj
    have hne : i - j ≠ a := fun h ↦ hj (by rw [← h, sub_sub_cancel])
    simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private theorem transpose_circulant_single (n : ℕ) (a : ZMod n) :
    (Matrix.circulant (Pi.single a (1 : ZMod 2))).transpose =
      Matrix.circulant (Pi.single (-a) (1 : ZMod 2)) := by
  ext i j
  simp only [transpose_apply, circulant_apply, Pi.single_apply, ← neg_sub i j, neg_eq_iff_eq_neg]

private theorem circulant_single_mul (n : ℕ) [NeZero n] (a b : ZMod n) :
    Matrix.circulant (Pi.single a (1 : ZMod 2)) * Matrix.circulant (Pi.single b (1 : ZMod 2)) =
      Matrix.circulant (Pi.single (a + b) (1 : ZMod 2)) := by
  rw [Matrix.circulant_mul, Matrix.circulant_inj]
  ext i; rw [circulant_single_mulVec]; simp only [Pi.single_apply, sub_eq_iff_eq_add']

theorem circulantMatrix_X_pow (n : ℕ) [NeZero n] (m : ℕ) :
    circulantMatrix n (X ^ m) = (circulantMatrix n X) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hX : circulantVec n X = Pi.single (1 : ZMod n) (1 : ZMod 2) := by
      simpa using circulantVec_X_pow n 1
    rw [pow_succ (circulantMatrix n X) m, ← ih, circulantMatrix, circulantMatrix, circulantMatrix,
      circulantVec_X_pow, circulantVec_X_pow, hX, circulant_single_mul, Nat.cast_add, Nat.cast_one]

/-- `circulantMatrix n A` equals `aeval (circulantMatrix n X) A`, i.e., any circulant matrix is a
polynomial in the cyclic shift matrix `Circ(x, n)` (`main.tex` line 201). -/
theorem circulantMatrix_eq_aeval (n : ℕ) [NeZero n] (A : (ZMod 2)[X]) :
    circulantMatrix n A = Polynomial.aeval (circulantMatrix n X) A := by
  induction A using Polynomial.induction_on' with
  | add P Q hP hQ => rw [circulantMatrix_add, map_add, hP, hQ]
  | monomial m c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      ← circulantMatrix_X_pow, circulantMatrix, circulantMatrix, circulantVec_monomial,
      circulantVec_X_pow, Matrix.circulant_smul]

@[simp]
theorem circulantMatrix_mul (n : ℕ) [NeZero n] (A B : (ZMod 2)[X]) :
    circulantMatrix n (A * B) = circulantMatrix n A * circulantMatrix n B := by
  rw [circulantMatrix_eq_aeval n (A * B), circulantMatrix_eq_aeval n A,
    circulantMatrix_eq_aeval n B, map_mul]

/-- Left multiplication by `circulantMatrix n A` intertwines `circulantVec n` with polynomial
multiplication. -/
theorem circulantMatrix_mulVec_circulantVec (n : ℕ) [NeZero n] (A P : (ZMod 2)[X]) :
    circulantMatrix n A *ᵥ circulantVec n P = circulantVec n (A * P) := by
  rw [← Matrix.circulant_inj (α := ZMod 2), circulantMatrix_def, ← Matrix.circulant_mul,
    ← circulantMatrix_def, ← circulantMatrix_def, ← circulantMatrix_def]
  exact (circulantMatrix_mul n A P).symm

/-- The product of two circulant matrices is commutative (`main.tex` line 201). -/
theorem circulantMatrix_mul_comm (n : ℕ) [NeZero n] (A B : (ZMod 2)[X]) :
    circulantMatrix n A * circulantMatrix n B = circulantMatrix n B * circulantMatrix n A :=
  Matrix.circulant_mul_comm _ _

theorem circulantMatrix_X_pow_mulVec (n : ℕ) [NeZero n] (m : ℕ) (v : ZMod n → ZMod 2)
    (i : ZMod n) : (circulantMatrix n (X ^ m) *ᵥ v) i = v (i - (m : ZMod n)) := by
  rw [circulantMatrix, circulantVec_X_pow, circulant_single_mulVec]

theorem circulantMatrix_X_pow_transpose_mulVec (n : ℕ) [NeZero n] (m : ℕ) (v : ZMod n → ZMod 2)
    (i : ZMod n) : ((circulantMatrix n (X ^ m)).transpose *ᵥ v) i = v (i + (m : ZMod n)) := by
  rw [circulantMatrix, circulantVec_X_pow, transpose_circulant_single, circulant_single_mulVec,
    sub_neg_eq_add]

@[simp]
theorem circulantMatrix_X_pow_card (n : ℕ) : circulantMatrix n (X ^ n) = 1 := by
  rw [circulantMatrix, circulantVec_X_pow, CharP.cast_eq_zero (ZMod n) n,
    Matrix.circulant_single_one]

@[simp]
theorem circulantVec_X_pow_sub_one (n : ℕ) : circulantVec n (X ^ n - 1) = 0 := by
  have hsub : (X ^ n - 1 : (ZMod 2)[X]) = X ^ n + 1 := by ext k; simp [sub_eq_add_neg]
  rw [hsub, circulantVec_add, circulantVec_X_pow, CharP.cast_eq_zero (ZMod n) n, circulantVec_one]
  ext k; exact CharTwo.add_self_eq_zero _

@[simp]
theorem circulantMatrix_X_pow_sub_one (n : ℕ) :
    circulantMatrix n (X ^ n - 1) = 0 := by
  rw [circulantMatrix, circulantVec_X_pow_sub_one, Matrix.circulant_zero]

/-- Invariance of `Circ(A, n)` under reduction modulo `x^n - 1`. -/
@[simp]
theorem circulantMatrix_modByMonic (n : ℕ) [NeZero n] (A : (ZMod 2)[X]) :
    circulantMatrix n (A %ₘ (X ^ n - 1)) = circulantMatrix n A := by
  have h := congrArg (circulantMatrix n) (Polynomial.modByMonic_add_div A (X ^ n - 1))
  rw [circulantMatrix_add, circulantMatrix_mul, circulantMatrix_X_pow_sub_one, zero_mul,
    add_zero] at h
  exact h

@[simp]
theorem circulantVec_modByMonic (n : ℕ) [NeZero n] (A : (ZMod 2)[X]) :
    circulantVec n (A %ₘ (X ^ n - 1)) = circulantVec n A := by
  rw [← Matrix.circulant_inj (α := ZMod 2)]; exact circulantMatrix_modByMonic n A

/-- `Circ(A x^i mod (x^n - 1), n) = Circ(x, n)^i * Circ(A, n)` (`main.tex` line 276). -/
theorem circulantMatrix_mul_X_pow_modByMonic (n : ℕ) [NeZero n] (A : (ZMod 2)[X]) (i : ℕ) :
    circulantMatrix n ((A * X ^ i) %ₘ (X ^ n - 1)) =
      (circulantMatrix n X) ^ i * circulantMatrix n A := by
  rw [circulantMatrix_modByMonic, mul_comm A, circulantMatrix_mul, circulantMatrix_X_pow]

theorem circulantVec_one_add_X_pow (n : ℕ) (u : ℕ) (k : ZMod n) :
    circulantVec n (1 + X ^ u) k =
      (if (0 : ZMod n) = k then 1 else 0) + (if (u : ZMod n) = k then 1 else 0) := by
  simp [circulantVec_add, Pi.single_apply, eq_comm]

theorem circulantMatrix_one_add_X_pow_mulVec (n : ℕ) [NeZero n] (u : ℕ) (v : ZMod n → ZMod 2)
    (i : ZMod n) : (circulantMatrix n (1 + X ^ u) *ᵥ v) i = v i + v (i - (u : ZMod n)) := by
  rw [circulantMatrix_add, add_mulVec, Pi.add_apply, circulantMatrix_one, one_mulVec,
    circulantMatrix_X_pow_mulVec]

theorem circulantMatrix_one_add_X_pow_transpose_mulVec (n : ℕ) [NeZero n] (u : ℕ)
    (v : ZMod n → ZMod 2) (i : ZMod n) :
    ((circulantMatrix n (1 + X ^ u)).transpose *ᵥ v) i = v i + v (i + (u : ZMod n)) := by
  rw [circulantMatrix_add, transpose_add, add_mulVec, Pi.add_apply, circulantMatrix_one,
    transpose_one, one_mulVec, circulantMatrix_X_pow_transpose_mulVec]

/-! ### Section 3: Generalized Bicycle Codes on Canonical `InformationTheory.CSSCode` -/

/-- The `X`-parity-check matrix `H_X = [Circ(A, n), Circ(B, n)]` of the Generalized Bicycle code
`GB(A, B, n)` (`main.tex` line 212). -/
def gbHX (n : ℕ) (A B : (ZMod 2)[X]) : Matrix (ZMod n) (ZMod n ⊕ ZMod n) (ZMod 2) :=
  Matrix.of fun r c ↦ Sum.elim (circulantMatrix n A r) (circulantMatrix n B r) c

/-- The `Z`-parity-check matrix `H_Z = [Circ(B, n)ᵀ, Circ(A, n)ᵀ]` of the Generalized Bicycle code
`GB(A, B, n)` (`main.tex` line 212). -/
def gbHZ (n : ℕ) (A B : (ZMod 2)[X]) : Matrix (ZMod n) (ZMod n ⊕ ZMod n) (ZMod 2) :=
  Matrix.of fun r c ↦ Sum.elim ((circulantMatrix n B).transpose r)
    ((circulantMatrix n A).transpose r) c

@[simp]
theorem gbHX_inl (n : ℕ) (A B : (ZMod 2)[X]) (r i : ZMod n) :
    gbHX n A B r (Sum.inl i) = circulantMatrix n A r i := by
  rfl

@[simp]
theorem gbHX_inr (n : ℕ) (A B : (ZMod 2)[X]) (r i : ZMod n) :
    gbHX n A B r (Sum.inr i) = circulantMatrix n B r i := by
  rfl

@[simp]
theorem gbHZ_inl (n : ℕ) (A B : (ZMod 2)[X]) (r i : ZMod n) :
    gbHZ n A B r (Sum.inl i) = (circulantMatrix n B).transpose r i := by
  rfl

@[simp]
theorem gbHZ_inr (n : ℕ) (A B : (ZMod 2)[X]) (r i : ZMod n) :
    gbHZ n A B r (Sum.inr i) = (circulantMatrix n A).transpose r i := by
  rfl

theorem gbHX_mulVec (n : ℕ) [NeZero n] (A B : (ZMod 2)[X]) (v : ZMod n ⊕ ZMod n → ZMod 2) :
    gbHX n A B *ᵥ v =
      circulantMatrix n A *ᵥ (v ∘ Sum.inl) + circulantMatrix n B *ᵥ (v ∘ Sum.inr) := by
  ext i; simp [mulVec, dotProduct]

theorem gbHZ_mulVec (n : ℕ) [NeZero n] (A B : (ZMod 2)[X]) (v : ZMod n ⊕ ZMod n → ZMod 2) :
    gbHZ n A B *ᵥ v =
      (circulantMatrix n B).transpose *ᵥ (v ∘ Sum.inl) +
        (circulantMatrix n A).transpose *ᵥ (v ∘ Sum.inr) := by
  ext i; simp [mulVec, dotProduct]

theorem gbHX_vecMul (n : ℕ) [NeZero n] (A B : (ZMod 2)[X]) (u : ZMod n → ZMod 2) :
    u ᵥ* gbHX n A B =
      Sum.elim ((circulantMatrix n A).transpose *ᵥ u) ((circulantMatrix n B).transpose *ᵥ u) := by
  ext (i | i) <;> simp [vecMul, mulVec, dotProduct, mul_comm]

theorem gbHZ_vecMul (n : ℕ) [NeZero n] (A B : (ZMod 2)[X]) (u : ZMod n → ZMod 2) :
    u ᵥ* gbHZ n A B =
      Sum.elim (circulantMatrix n B *ᵥ u) (circulantMatrix n A *ᵥ u) := by
  ext (i | i) <;> simp [vecMul, mulVec, dotProduct, mul_comm]

/-- Orthogonality `H_X * H_Zᵀ = A B + B A = 0` over `𝔽₂` for Generalized Bicycle codes. -/
theorem gbHX_mul_gbHZ_transpose (n : ℕ) [NeZero n] (A B : (ZMod 2)[X]) :
    gbHX n A B * (gbHZ n A B).transpose = 0 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [transpose_apply, gbHX_inl, gbHX_inr, gbHZ_inl, gbHZ_inr]
  change (circulantMatrix n A * circulantMatrix n B) i j +
    (circulantMatrix n B * circulantMatrix n A) i j = 0
  rw [circulantMatrix_mul_comm n A B, CharTwo.add_self_eq_zero]

/-- The Generalized Bicycle code `GB(A, B, n)` as an `InformationTheory.CSSCode`
(`main.tex` Section II.A.3, line 212). -/
def gbCode (n : ℕ) [NeZero n] (A B : (ZMod 2)[X]) :
    CSSCode (ZMod 2) (ZMod n) (ZMod n) (ZMod n ⊕ ZMod n) :=
  ⟨gbHX n A B, gbHZ n A B, gbHX_mul_gbHZ_transpose n A B⟩

@[simp]
theorem gbCode_hX (n : ℕ) [NeZero n] (A B : (ZMod 2)[X]) :
    (gbCode n A B).hX = gbHX n A B := by
  rfl

@[simp]
theorem gbCode_hZ (n : ℕ) [NeZero n] (A B : (ZMod 2)[X]) :
    (gbCode n A B).hZ = gbHZ n A B := by
  rfl

private theorem gbCode_card_qubits (n : ℕ) [NeZero n] :
    Fintype.card (ZMod n ⊕ ZMod n) = 2 * n := by
  simp [two_mul]

theorem gbCode_congr {n : ℕ} [NeZero n] {A₁ B₁ A₂ B₂ : (ZMod 2)[X]}
    (hA : circulantMatrix n A₁ = circulantMatrix n A₂)
    (hB : circulantMatrix n B₁ = circulantMatrix n B₂) :
    gbCode n A₁ B₁ = gbCode n A₂ B₂ := by
  apply CSSCode.ext
  · ext r (i | i)
    · exact congrFun (congrFun hA r) i
    · exact congrFun (congrFun hB r) i
  · ext r (i | i)
    · exact congrFun (congrFun (congrArg Matrix.transpose hB) r) i
    · exact congrFun (congrFun (congrArg Matrix.transpose hA) r) i

/-- Reducing `A` and `B` modulo `x^n - 1` leaves the GB code `GB(A, B, n)` unchanged. -/
@[simp]
theorem gbCode_modByMonic (n : ℕ) [NeZero n] (A B : (ZMod 2)[X]) :
    gbCode n (A %ₘ (X ^ n - 1)) (B %ₘ (X ^ n - 1)) = gbCode n A B :=
  gbCode_congr (circulantMatrix_modByMonic n A) (circulantMatrix_modByMonic n B)

/-- Equivalence of `GB(A, B, n)` and `GB(B, A, n)` via swapping the two `n`-qubit blocks
(`main.tex` line 212). -/
def gbCode_permEquiv_swap (n : ℕ) [NeZero n] (A B : (ZMod 2)[X]) :
    CSSCode.PermEquiv (gbCode n A B) (gbCode n B A) where
  eX := Equiv.refl (ZMod n)
  eZ := Equiv.refl (ZMod n)
  eQ := Equiv.sumComm (ZMod n) (ZMod n)
  hX_eq := by ext r (i | i) <;> rfl
  hZ_eq := by ext r (i | i) <;> rfl

/-- `X`–`Z` duality permutation equivalence between `GB(A, B, n)` and `(GB(A, B, n)).swapXZ`
induced by block swap and coordinate negation `(inl i, inr j) ↦ (inr (-i), inl (-j))`
(`main.tex` line 212). -/
def gbCode_permEquiv_swapXZ (n : ℕ) [NeZero n] (A B : (ZMod 2)[X]) :
    CSSCode.PermEquiv (gbCode n A B) (gbCode n A B).swapXZ where
  eX := Equiv.neg (ZMod n)
  eZ := Equiv.neg (ZMod n)
  eQ := (Equiv.sumComm (ZMod n) (ZMod n)).trans (Equiv.sumCongr (Equiv.neg _) (Equiv.neg _))
  hX_eq := by
    ext r (i | i) <;> simp [submatrix_apply, sub_eq_add_neg, add_comm]
  hZ_eq := by
    ext r (i | i) <;> simp [submatrix_apply, sub_eq_add_neg, add_comm]

/-- In any Generalized Bicycle code `GB(A, B, n)`, `d_X = d_Z` (`main.tex` line 212). -/
theorem gbCode_xMinDistance_eq_zMinDistance (n : ℕ) [NeZero n] (A B : (ZMod 2)[X]) :
    (gbCode n A B).xMinDistance = (gbCode n A B).zMinDistance := by
  have h := (gbCode_permEquiv_swapXZ n A B).xMinDistance_eq
  rwa [CSSCode.xMinDistance_swapXZ] at h

@[simp]
theorem gbCode_minDistance_eq_zMinDistance (n : ℕ) [NeZero n] (A B : (ZMod 2)[X]) :
    (gbCode n A B).minDistance = (gbCode n A B).zMinDistance := by
  rw [CSSCode.minDistance_eq_min, gbCode_xMinDistance_eq_zMinDistance, min_self]

theorem gbCode_rankZ_eq_rankX (n : ℕ) [NeZero n] (A B : (ZMod 2)[X]) :
    (gbCode n A B).hZ.rank = (gbCode n A B).hX.rank := by
  let e := gbCode_permEquiv_swapXZ n A B
  have hmap : (gbCode n A B).xStabilizer =
      (gbCode n A B).zStabilizer.map
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.eQ).toLinearMap := by
    simpa [CSSCode.swapXZ_xStabilizer] using e.xStabilizer_eq_map
  have hfin : Module.finrank (ZMod 2) (gbCode n A B).xStabilizer =
      Module.finrank (ZMod 2) (gbCode n A B).zStabilizer := by
    rw [hmap]
    exact LinearEquiv.finrank_map_eq _ _
  rw [CSSCode.xStabilizer_def, CSSCode.zStabilizer_def, Matrix.finrank_generatedBy,
    Matrix.finrank_generatedBy] at hfin
  exact hfin.symm

/-! ### Section 4: General GB Code Dimension Formula `k = 2 deg(gcd(A, B, x^n - 1))` -/

private def polyToVec (n : ℕ) : (ZMod 2)[X] →ₗ[ZMod 2] (ZMod n → ZMod 2) where
  toFun := circulantVec n
  map_add' := circulantVec_add n
  map_smul' := circulantVec_smul n

private theorem polyToVec_surjective (n : ℕ) [NeZero n] :
    Function.Surjective (polyToVec n) := by
  intro v
  refine ⟨∑ k : ZMod n, Polynomial.monomial k.val (v k), ?_⟩
  rw [map_sum]
  ext j
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp [polyToVec, circulantVec_monomial]
  · intro k _ hkj
    simp [polyToVec, circulantVec_monomial, hkj]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private theorem natDegree_X_pow_sub_one (n : ℕ) :
    (X ^ n - 1 : (ZMod 2)[X]).natDegree = n := by
  have h1 : (1 : (ZMod 2)[X]) = Polynomial.C (1 : ZMod 2) := (map_one Polynomial.C).symm
  rw [h1]
  exact Polynomial.natDegree_X_pow_sub_C (R := ZMod 2) 1

private theorem polyToVec_eq_zero_iff_dvd (n : ℕ) [NeZero n] (P : (ZMod 2)[X]) :
    polyToVec n P = 0 ↔ (X ^ n - 1 : (ZMod 2)[X]) ∣ P := by
  have hmon : (X ^ n - 1 : (ZMod 2)[X]).Monic := Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n)
  have hdeg : (X ^ n - 1 : (ZMod 2)[X]).degree = n := by
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, natDegree_X_pow_sub_one]
  constructor
  · intro hP
    have hrem_zero : circulantVec n (P %ₘ (X ^ n - 1)) = 0 := by
      rw [circulantVec_modByMonic]; exact hP
    have hcoeff : ∀ i ≥ n, (P %ₘ (X ^ n - 1)).coeff i = 0 := by
      intro i hi
      have hlt : (P %ₘ (X ^ n - 1)).degree < (n : WithBot ℕ) := by
        rw [← hdeg]; exact Polynomial.degree_modByMonic_lt P hmon
      exact Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hlt (WithBot.coe_le_coe.mpr hi))
    have hrem : P %ₘ (X ^ n - 1) = 0 := by
      ext m
      by_cases hm : m < n
      · have hval := congrFun hrem_zero (m : ZMod n)
        rw [circulantVec_of_coeff_eq_zero n _ hcoeff, ZMod.val_natCast_of_lt hm] at hval
        exact hval
      · exact hcoeff m (not_lt.mp hm)
    refine ⟨P /ₘ (X ^ n - 1), ?_⟩
    have hdiv := Polynomial.modByMonic_add_div P (X ^ n - 1)
    rw [hrem, zero_add] at hdiv
    exact hdiv.symm
  · rintro ⟨Q, rfl⟩
    change circulantVec n ((X ^ n - 1) * Q) = 0
    rw [← circulantMatrix_mulVec_circulantVec, circulantMatrix_X_pow_sub_one, zero_mulVec]

private theorem range_gbHX_eq_image_gcd (n : ℕ) [NeZero n] (A B : (ZMod 2)[X]) :
    let g := EuclideanDomain.gcd A (EuclideanDomain.gcd B (X ^ n - 1))
    LinearMap.range (gbHX n A B).mulVecLin =
      LinearMap.range ((polyToVec n).comp (LinearMap.mulLeft (ZMod 2) g)) := by
  intro g
  set M : (ZMod 2)[X] := X ^ n - 1
  have hdivA : g ∣ A := EuclideanDomain.gcd_dvd_left A _
  have hdivB : g ∣ B :=
    dvd_trans (EuclideanDomain.gcd_dvd_right A _) (EuclideanDomain.gcd_dvd_left B M)
  have hbez1 : g = A * EuclideanDomain.gcdA A (EuclideanDomain.gcd B M) +
      EuclideanDomain.gcd B M * EuclideanDomain.gcdB A (EuclideanDomain.gcd B M) :=
    EuclideanDomain.gcd_eq_gcd_ab A (EuclideanDomain.gcd B M)
  have hbez2 : EuclideanDomain.gcd B M =
      B * EuclideanDomain.gcdA B M + M * EuclideanDomain.gcdB B M :=
    EuclideanDomain.gcd_eq_gcd_ab B M
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    obtain ⟨P, hP⟩ := polyToVec_surjective n (w ∘ Sum.inl)
    obtain ⟨Q, hQ⟩ := polyToVec_surjective n (w ∘ Sum.inr)
    obtain ⟨A', hA'⟩ := hdivA
    obtain ⟨B', hB'⟩ := hdivB
    refine ⟨A' * P + B' * Q, ?_⟩
    change polyToVec n (g * (A' * P + B' * Q)) = gbHX n A B *ᵥ w
    rw [gbHX_mulVec, ← hP, ← hQ]
    change circulantVec n (g * (A' * P + B' * Q)) =
      circulantMatrix n A *ᵥ circulantVec n P + circulantMatrix n B *ᵥ circulantVec n Q
    rw [circulantMatrix_mulVec_circulantVec, circulantMatrix_mulVec_circulantVec,
      ← circulantVec_add, hA', hB']
    congr 1; ring
  · rintro _ ⟨R, rfl⟩
    set uA := EuclideanDomain.gcdA A (EuclideanDomain.gcd B M)
    set uBM := EuclideanDomain.gcdB A (EuclideanDomain.gcd B M)
    set uB := EuclideanDomain.gcdA B M
    set uM := EuclideanDomain.gcdB B M
    refine ⟨Sum.elim (circulantVec n (uA * R)) (circulantVec n (uB * uBM * R)), ?_⟩
    rw [mulVecLin_apply, gbHX_mulVec]
    change circulantMatrix n A *ᵥ circulantVec n (uA * R) +
        circulantMatrix n B *ᵥ circulantVec n (uB * uBM * R) = circulantVec n (g * R)
    rw [circulantMatrix_mulVec_circulantVec, circulantMatrix_mulVec_circulantVec]
    have hg_eq : g = A * uA + B * (uB * uBM) + M * (uM * uBM) := by
      have h1 : g = A * uA + EuclideanDomain.gcd B M * uBM := hbez1
      have h2 : EuclideanDomain.gcd B M = B * uB + M * uM := hbez2
      rw [h1, h2]; ring
    have hdiff : g * R = (A * (uA * R) + B * (uB * uBM * R)) + M * (uM * uBM * R) := by
      rw [hg_eq]; ring
    have hM0 : circulantVec n (M * (uM * uBM * R)) = 0 :=
      (polyToVec_eq_zero_iff_dvd n _).mpr (dvd_mul_right M _)
    rw [hdiff, circulantVec_add, circulantVec_add, hM0, add_zero]

/-- Exact `𝔽₂`-rank of `H_X` of any Generalized Bicycle code `GB(A, B, n)`:
`rank(H_X) = n - deg(gcd(A, B, x^n - 1))` (`main.tex` line 212). -/
theorem gbCode_rankX (n : ℕ) [NeZero n] (A B : (ZMod 2)[X]) :
    (gbCode n A B).hX.rank =
      n - (EuclideanDomain.gcd A (EuclideanDomain.gcd B (X ^ n - 1))).natDegree := by
  set M : (ZMod 2)[X] := X ^ n - 1
  set g := EuclideanDomain.gcd A (EuclideanDomain.gcd B M)
  have hM_ne : M ≠ 0 := (Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n)).ne_zero
  have hM_deg : M.natDegree = n := natDegree_X_pow_sub_one n
  have hg_dvd : g ∣ M :=
    dvd_trans (EuclideanDomain.gcd_dvd_right A _) (EuclideanDomain.gcd_dvd_right B M)
  obtain ⟨h, hM_eq⟩ := hg_dvd
  have hg_ne : g ≠ 0 := fun hg0 ↦ hM_ne (by simp [hM_eq, hg0])
  have hh_ne : h ≠ 0 := fun hh0 ↦ hM_ne (by simp [hM_eq, hh0])
  have hdeg_sum : g.natDegree + h.natDegree = n := by
    rw [← Polynomial.natDegree_mul hg_ne hh_ne, ← hM_eq, hM_deg]
  have hmon_h : h.Monic := by
    have hlc : h.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hh_ne
    have hlc1 : h.leadingCoeff = 1 := by
      generalize h.leadingCoeff = c at hlc ⊢
      revert c hlc; decide
    exact hlc1
  let f : (ZMod 2)[X] →ₗ[ZMod 2] (ZMod n → ZMod 2) :=
    (polyToVec n).comp (LinearMap.mulLeft (ZMod 2) g)
  let V : Submodule (ZMod 2) (ZMod 2)[X] := Polynomial.degreeLT (ZMod 2) h.natDegree
  have hrestrict_range : LinearMap.range (f.domRestrict V) = LinearMap.range f := by
    apply le_antisymm
    · rintro _ ⟨⟨P, _⟩, rfl⟩; exact ⟨P, rfl⟩
    · rintro _ ⟨P, rfl⟩
      refine ⟨⟨P %ₘ h, ?_⟩, ?_⟩
      · rw [Polynomial.mem_degreeLT, ← Polynomial.degree_eq_natDegree hh_ne]
        exact Polynomial.degree_modByMonic_lt P hmon_h
      · change polyToVec n (g * (P %ₘ h)) = polyToVec n (g * P)
        have hsub : polyToVec n (g * (P %ₘ h) - g * P) = 0 := by
          rw [polyToVec_eq_zero_iff_dvd]
          change M ∣ g * (P %ₘ h) - g * P
          rw [hM_eq]
          have hdiv := Polynomial.modByMonic_add_div P h
          refine ⟨-(P /ₘ h), ?_⟩
          have hmul : g * (P %ₘ h) + g * (h * (P /ₘ h)) = g * P := by
            rw [← mul_add, hdiv]
          calc
            g * (P %ₘ h) - g * P = g * (P %ₘ h) - (g * (P %ₘ h) + g * (h * (P /ₘ h))) := by
              rw [hmul]
            _ = g * h * -(P /ₘ h) := by ring
        rw [map_sub, sub_eq_zero] at hsub
        exact hsub
  have hrestrict_inj : Function.Injective (f.domRestrict V) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨P, hP⟩ hP0
    apply Subtype.ext
    change P = 0
    have hdvd : M ∣ g * P := (polyToVec_eq_zero_iff_dvd n (g * P)).mp hP0
    rw [hM_eq] at hdvd
    have hhP : h ∣ P := (mul_dvd_mul_iff_left hg_ne).mp hdvd
    by_contra hPne
    have hle : h.natDegree ≤ P.natDegree := Polynomial.natDegree_le_of_dvd hhP hPne
    rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hPne] at hP
    have hlt : P.natDegree < h.natDegree := Nat.cast_lt.mp hP
    omega
  have hrank : (gbCode n A B).hX.rank = Module.finrank (ZMod 2) V := by
    rw [gbCode_hX, Matrix.rank, range_gbHX_eq_image_gcd, ← hrestrict_range]
    exact LinearEquiv.finrank_eq (LinearEquiv.ofInjective _ hrestrict_inj).symm
  have hfinV : Module.finrank (ZMod 2) V = h.natDegree := by
    rw [LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv (ZMod 2) h.natDegree),
      Module.finrank_fin_fun]
  rw [hrank, hfinV]
  omega

/-- Exact `𝔽₂`-rank of `H_Z` of any Generalized Bicycle code `GB(A, B, n)`. -/
theorem gbCode_rankZ (n : ℕ) [NeZero n] (A B : (ZMod 2)[X]) :
    (gbCode n A B).hZ.rank =
      n - (EuclideanDomain.gcd A (EuclideanDomain.gcd B (X ^ n - 1))).natDegree := by
  rw [gbCode_rankZ_eq_rankX, gbCode_rankX]

/-- **General GB Code Dimension Formula** (`main.tex` Section II.A.3, line 212):
for every `n ≥ 1` and `A, B ∈ 𝔽₂[x]`, the number of logical qubits of `GB(A, B, n)` is
`k = 2 * deg(gcd(A, B, x^n - 1))`. -/
theorem gbCode_logicalDim (n : ℕ) [NeZero n] (A B : (ZMod 2)[X]) :
    (gbCode n A B).logicalDim =
      2 * (EuclideanDomain.gcd A (EuclideanDomain.gcd B (X ^ n - 1))).natDegree := by
  rw [CSSCode.logicalDim_eq_card_sub_rank, gbCode_card_qubits, gbCode_rankX, gbCode_rankZ]
  have hle : (EuclideanDomain.gcd A (EuclideanDomain.gcd B (X ^ n - 1))).natDegree ≤ n := by
    have hdvd : EuclideanDomain.gcd A (EuclideanDomain.gcd B (X ^ n - 1)) ∣ (X ^ n - 1) :=
      dvd_trans (EuclideanDomain.gcd_dvd_right A _) (EuclideanDomain.gcd_dvd_right B _)
    have hM_ne : (X ^ n - 1 : (ZMod 2)[X]) ≠ 0 :=
      (Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n)).ne_zero
    calc
      (EuclideanDomain.gcd A (EuclideanDomain.gcd B (X ^ n - 1))).natDegree ≤
          (X ^ n - 1 : (ZMod 2)[X]).natDegree := Polynomial.natDegree_le_of_dvd hdvd hM_ne
      _ = n := natDegree_X_pow_sub_one n
  omega

/-! ### Section 5: Proposition 2.1 (`\label{prop:equivalent_GB_codes}`) -/

private theorem circulantVec_comp_X_pow (n : ℕ) (A : (ZMod 2)[X])
    {k : ℕ} (hk : Nat.Coprime k n) (z : ZMod n) :
    circulantVec n (A.comp (X ^ k)) z =
      circulantVec n A (((ZMod.unitOfCoprime k hk)⁻¹ : (ZMod n)ˣ) * z) := by
  let uk : (ZMod n)ˣ := ZMod.unitOfCoprime k hk
  induction A using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [Polynomial.add_comp, circulantVec_add, Pi.add_apply, hP, hQ]
  | monomial m c =>
    have hcomp : (Polynomial.monomial m c).comp (X ^ k) = Polynomial.monomial (m * k) c := by
      rw [Polynomial.monomial_comp, ← pow_mul, mul_comm k m, Polynomial.C_mul_X_pow_eq_monomial]
    rw [hcomp, circulantVec_monomial, circulantVec_monomial]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
    have hiff : z = ((m * k : ℕ) : ZMod n) ↔
        ((uk⁻¹ : (ZMod n)ˣ) : ZMod n) * z = (m : ZMod n) := by
      rw [Nat.cast_mul, mul_comm (m : ZMod n) (k : ZMod n)]
      change z = (uk : ZMod n) * (m : ZMod n) ↔ ((uk⁻¹ : (ZMod n)ˣ) : ZMod n) * z = (m : ZMod n)
      constructor
      · intro h; rw [h, ← mul_assoc, Units.inv_mul, one_mul]
      · intro h; rw [← h, ← mul_assoc, Units.mul_inv, one_mul]
    exact if_congr hiff rfl rfl

/-- **Proposition 2.1, Point 1** (`main.tex` lines 230–231, `\label{prop:equivalent_GB_codes}`):
If `gcd(k, n) = 1`, then `GB(A, B, n)` and
`GB(A(x^k) mod (x^n - 1), B(x^k) mod (x^n - 1), n)` are permutation-equivalent CSS codes. -/
def gbCode_permEquiv_comp_pow_mod (n : ℕ) [NeZero n] (A B : (ZMod 2)[X]) {k : ℕ}
    (hk : Nat.Coprime k n) :
    CSSCode.PermEquiv (gbCode n A B)
      (gbCode n ((A.comp (X ^ k)) %ₘ (X ^ n - 1)) ((B.comp (X ^ k)) %ₘ (X ^ n - 1))) := by
  rw [gbCode_modByMonic]
  let uk : (ZMod n)ˣ := ZMod.unitOfCoprime k hk
  let e : ZMod n ≃ ZMod n :=
    { toFun := fun i ↦ (uk : ZMod n) * i
      invFun := fun i ↦ (↑uk⁻¹ : ZMod n) * i
      left_inv := fun i ↦ by simp [← mul_assoc]
      right_inv := fun i ↦ by simp [← mul_assoc] }
  refine
    { eX := e
      eZ := e
      eQ := Equiv.sumCongr e e
      hX_eq := ?_
      hZ_eq := ?_ }
  · ext r (i | i) <;>
      simp only [submatrix_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, gbCode_hX,
        gbHX_inl, gbHX_inr, circulantMatrix_apply, circulantVec_comp_X_pow n _ hk] <;>
      · congr 1
        change (↑uk⁻¹ : ZMod n) * ((uk : ZMod n) * r - (uk : ZMod n) * i) = r - i
        rw [← mul_sub, ← mul_assoc, Units.inv_mul, one_mul]
  · ext r (i | i) <;>
      simp only [submatrix_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, gbCode_hZ,
        gbHZ_inl, gbHZ_inr, transpose_apply, circulantMatrix_apply,
        circulantVec_comp_X_pow n _ hk] <;>
      · congr 1
        change (↑uk⁻¹ : ZMod n) * ((uk : ZMod n) * i - (uk : ZMod n) * r) = i - r
        rw [← mul_sub, ← mul_assoc, Units.inv_mul, one_mul]

/-- **Proposition 2.1, Point 1 (minimum distance reduction)** (`main.tex` lines 231–234):
When `gcd(r, n) = 1`, `d(GB(1 + x^r, 1 + x^s, n)) = d(GB(1 + x, 1 + x^α, n))` where
`α = s * t mod n` and `r * t ≡ 1 (mod n)`. -/
theorem gbCode_minDistance_one_add_X_pow_eq (n : ℕ) [NeZero n] {r : ℕ} (hr : Nat.Coprime r n)
    (s t : ℕ) (hrt : (r : ZMod n) * (t : ZMod n) = 1) :
    (gbCode n (1 + X ^ r) (1 + X ^ s)).minDistance =
      (gbCode n (1 + X) (1 + X ^ ((s * t) % n))).minDistance := by
  set α := (s * t) % n
  have heq : gbCode n (((1 + X).comp (X ^ r)) %ₘ (X ^ n - 1))
      (((1 + X ^ α).comp (X ^ r)) %ₘ (X ^ n - 1)) = gbCode n (1 + X ^ r) (1 + X ^ s) := by
    rw [gbCode_modByMonic]
    refine gbCode_congr (by simp) ?_
    have hcomp : (1 + X ^ α : (ZMod 2)[X]).comp (X ^ r) = 1 + X ^ (r * α) := by simp [← pow_mul]
    have hcast : ((r * α : ℕ) : ZMod n) = (s : ZMod n) := by
      calc ((r * α : ℕ) : ZMod n) = (r : ZMod n) * ((s * t : ℕ) : ZMod n) := by simp [α]
        _ = (s : ZMod n) * ((r : ZMod n) * (t : ZMod n)) := by push_cast; ring
        _ = (s : ZMod n) := by rw [hrt, mul_one]
    have hX : circulantMatrix n (X ^ (r * α)) = circulantMatrix n (X ^ s) := by
      rw [circulantMatrix, circulantMatrix, circulantVec_X_pow, circulantVec_X_pow, hcast]
    rw [hcomp, circulantMatrix_add, circulantMatrix_add, hX]
  rw [← heq]
  exact (gbCode_permEquiv_comp_pow_mod n (1 + X) (1 + X ^ α) hr).symm.minDistance_eq

/-- Explicit inverse form of Proposition 2.1, Point 1 with `α = (s * r⁻¹ mod n)`. -/
theorem gbCode_minDistance_one_add_X_pow_eq_inv (n : ℕ) [NeZero n] {r : ℕ} (hr : Nat.Coprime r n)
    (s : ℕ) :
    (gbCode n (1 + X ^ r) (1 + X ^ s)).minDistance =
      (gbCode n (1 + X) (1 + X ^ ((s : ZMod n) * (r : ZMod n)⁻¹).val)).minDistance := by
  have hrt : (r : ZMod n) * (((r : ZMod n)⁻¹).val : ZMod n) = 1 := by
    rw [ZMod.natCast_zmod_val]
    exact ZMod.coe_unitOfCoprime r hr ▸ Units.mul_inv (ZMod.unitOfCoprime r hr)
  rw [gbCode_minDistance_one_add_X_pow_eq n hr s ((r : ZMod n)⁻¹).val hrt]
  have hmod : (s * ((r : ZMod n)⁻¹).val) % n = ((s : ZMod n) * (r : ZMod n)⁻¹).val := by
    rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [hmod]

private theorem circulantVec_mul_X_pow (n : ℕ) [NeZero n] (A : (ZMod 2)[X]) (m : ℕ) (z : ZMod n) :
    circulantVec n (A * X ^ m) z = circulantVec n A (z - (m : ZMod n)) := by
  rw [mul_comm A (X ^ m), ← circulantMatrix_mulVec_circulantVec, circulantMatrix_X_pow_mulVec]

/-- **Proposition 2.1, Point 2** (`main.tex` lines 237, 246–277):
`GB(A x^i mod (x^n - 1), B x^j mod (x^n - 1), n)` and `GB(A, B, n)` are permutation-equivalent
CSS codes via a single qubit permutation shifting the left block by `i` and right block by `j`. -/
def gbCode_permEquiv_mul_X_pow_mod (n : ℕ) [NeZero n] (A B : (ZMod 2)[X]) (i j : ℕ) :
    CSSCode.PermEquiv
      (gbCode n ((A * X ^ i) %ₘ (X ^ n - 1)) ((B * X ^ j) %ₘ (X ^ n - 1)))
      (gbCode n A B) := by
  rw [gbCode_modByMonic]
  refine
    { eX := Equiv.refl (ZMod n)
      eZ := Equiv.addRight ((i + j : ℕ) : ZMod n)
      eQ := Equiv.sumCongr (Equiv.addRight (i : ZMod n)) (Equiv.addRight (j : ZMod n))
      hX_eq := ?_
      hZ_eq := ?_ }
  · ext r (k | k)
    · simp only [submatrix_apply, Equiv.refl_apply, Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.coe_addRight, gbCode_hX, gbHX_inl, circulantMatrix_apply, circulantVec_mul_X_pow]
      congr 1; ring
    · simp only [submatrix_apply, Equiv.refl_apply, Equiv.sumCongr_apply, Sum.map_inr,
        Equiv.coe_addRight, gbCode_hX, gbHX_inr, circulantMatrix_apply, circulantVec_mul_X_pow]
      congr 1; ring
  · ext r (k | k)
    · simp only [submatrix_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.coe_addRight,
        gbCode_hZ, gbHZ_inl, transpose_apply, circulantMatrix_apply, circulantVec_mul_X_pow]
      congr 1; push_cast; ring
    · simp only [submatrix_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.coe_addRight,
        gbCode_hZ, gbHZ_inr, transpose_apply, circulantMatrix_apply, circulantVec_mul_X_pow]
      congr 1; push_cast; ring

theorem gbCode_minDistance_mul_X_pow_mod (n : ℕ) [NeZero n] (A B : (ZMod 2)[X]) (i j : ℕ) :
    (gbCode n ((A * X ^ i) %ₘ (X ^ n - 1)) ((B * X ^ j) %ₘ (X ^ n - 1))).minDistance =
      (gbCode n A B).minDistance :=
  (gbCode_permEquiv_mul_X_pow_mod n A B i j).minDistance_eq

/-! ### Section 6: Canonical `(2, 2)`-GB Code `GB(1 + x, 1 + x^α, n)` -/

/-- The canonical `(2, 2)`-Generalized Bicycle code `GB(1 + x, 1 + x^α, n)` studied in
Section III (`main.tex` lines 232, 319, 348–350). -/
def stdGBCode (n : ℕ) [NeZero n] (α : ℕ) :
    CSSCode (ZMod 2) (ZMod n) (ZMod n) (ZMod n ⊕ ZMod n) :=
  gbCode n (1 + X) (1 + X ^ α)

theorem stdGBCode_def (n : ℕ) [NeZero n] (α : ℕ) :
    stdGBCode n α = gbCode n (1 + X) (1 + X ^ α) := by
  rfl

/-- In `(ZMod 2)[X]`, `1 + X` divides `1 + X ^ α` for every `α : ℕ`. -/
theorem one_add_X_dvd_one_add_X_pow (α : ℕ) :
    (1 + X : (ZMod 2)[X]) ∣ 1 + X ^ α := by
  induction α with
  | zero =>
    have h0 : (1 + X ^ 0 : (ZMod 2)[X]) = 0 := by
      rw [pow_zero]; exact CharTwo.add_self_eq_zero 1
    rw [h0]; exact dvd_zero _
  | succ α ih =>
    obtain ⟨Q, hQ⟩ := ih
    refine ⟨Q * X + 1, ?_⟩
    have hX : (X + X : (ZMod 2)[X]) = 0 := CharTwo.add_self_eq_zero X
    calc
      (1 + X ^ (α + 1) : (ZMod 2)[X]) = 1 + X ^ (α + 1) + (X + X) := by rw [hX, add_zero]
      _ = (1 + X ^ α) * X + (1 + X) := by ring
      _ = (1 + X) * (Q * X + 1) := by rw [hQ]; ring

private theorem natDegree_gcd_one_add_X (n α : ℕ) :
    (EuclideanDomain.gcd (1 + X : (ZMod 2)[X])
      (EuclideanDomain.gcd (1 + X ^ α) (X ^ n - 1))).natDegree = 1 := by
  have h1 : (1 + X : (ZMod 2)[X]) ∣ 1 + X ^ α := one_add_X_dvd_one_add_X_pow α
  have h2 : (1 + X : (ZMod 2)[X]) ∣ X ^ n - 1 := by
    have heq : (X ^ n - 1 : (ZMod 2)[X]) = 1 + X ^ n := by ext k; simp [sub_eq_add_neg, add_comm]
    rw [heq]
    exact one_add_X_dvd_one_add_X_pow n
  have hdvd1 : (1 + X : (ZMod 2)[X]) ∣
      EuclideanDomain.gcd (1 + X) (EuclideanDomain.gcd (1 + X ^ α) (X ^ n - 1)) :=
    EuclideanDomain.dvd_gcd dvd_rfl (EuclideanDomain.dvd_gcd h1 h2)
  have hdvd2 : EuclideanDomain.gcd (1 + X : (ZMod 2)[X])
      (EuclideanDomain.gcd (1 + X ^ α) (X ^ n - 1)) ∣ (1 + X) :=
    EuclideanDomain.gcd_dvd_left _ _
  have hne : (1 + X : (ZMod 2)[X]) ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 1) h0
    simp [Polynomial.coeff_one] at hc
  have hdeg : (1 + X : (ZMod 2)[X]).natDegree = 1 := by
    rw [add_comm]
    exact Polynomial.natDegree_X_add_C 1
  have hne_g : EuclideanDomain.gcd (1 + X : (ZMod 2)[X])
      (EuclideanDomain.gcd (1 + X ^ α) (X ^ n - 1)) ≠ 0 :=
    fun hg0 ↦ hne (zero_dvd_iff.mp (hg0 ▸ hdvd2))
  exact le_antisymm
    ((Polynomial.natDegree_le_of_dvd hdvd2 hne).trans_eq hdeg)
    (hdeg ▸ Polynomial.natDegree_le_of_dvd hdvd1 hne_g)

/-- The `X`-parity-check matrix of `stdGBCode n α` has `𝔽₂`-rank `n - 1`. -/
@[simp]
theorem stdGBCode_rankX (n : ℕ) [NeZero n] (α : ℕ) :
    (stdGBCode n α).hX.rank = n - 1 := by
  rw [stdGBCode_def, gbCode_rankX, natDegree_gcd_one_add_X]

/-- The `Z`-parity-check matrix of `stdGBCode n α` has `𝔽₂`-rank `n - 1`. -/
@[simp]
theorem stdGBCode_rankZ (n : ℕ) [NeZero n] (α : ℕ) :
    (stdGBCode n α).hZ.rank = n - 1 := by
  rw [stdGBCode_def, gbCode_rankZ, natDegree_gcd_one_add_X]

/-- Every canonical `(2, 2)`-Generalized Bicycle code `GB(1 + x, 1 + x^α, n)` encodes `k = 2`
logical qubits (`main.tex` lines 106, 149, 212, 667). -/
@[simp]
theorem stdGBCode_logicalDim (n : ℕ) [NeZero n] (α : ℕ) :
    (stdGBCode n α).logicalDim = 2 := by
  rw [stdGBCode_def, gbCode_logicalDim, natDegree_gcd_one_add_X]

/-- The all-ones word on the left block `(1, ..., 1, 0, ..., 0)` is a non-trivial `Z`-logical
codeword (in `ker H_X \ rs(H_Z)`) of `GB(1 + x, 1 + x^α, n)`. -/
theorem sumElim_one_zero_mem_stdGBCode_nontrivialZLogical (n : ℕ) [NeZero n] (α : ℕ) :
    Sum.elim (fun _ : ZMod n ↦ (1 : ZMod 2)) (fun _ : ZMod n ↦ (0 : ZMod 2)) ∈
      (stdGBCode n α).nontrivialZLogicalSet := by
  rw [CSSCode.mem_nontrivialZLogicalSet_iff, CSSCode.mem_xCode_iff, CSSCode.mem_zStabilizer_iff]
  refine ⟨?_, ?_⟩
  · rw [stdGBCode_def, gbCode_hX, gbHX_mulVec]
    ext i
    have h1 := circulantMatrix_one_add_X_pow_mulVec n 1 (fun _ : ZMod n ↦ (1 : ZMod 2)) i
    have h2 := circulantMatrix_one_add_X_pow_mulVec n α (fun _ : ZMod n ↦ (0 : ZMod 2)) i
    rw [pow_one] at h1
    change (circulantMatrix n (1 + X) *ᵥ fun _ ↦ (1 : ZMod 2)) i +
      (circulantMatrix n (1 + X ^ α) *ᵥ fun _ ↦ (0 : ZMod 2)) i = 0
    rw [h1, h2]; decide
  · rintro ⟨u, hu⟩
    rw [stdGBCode_def, gbCode_hZ, gbHZ_vecMul] at hu
    have hA : circulantMatrix n (1 + X) *ᵥ u = 0 := funext fun i ↦ congrFun hu (Sum.inr i)
    have hstep : ∀ x : ZMod n, u x = u (x - 1) := fun x ↦ by
      have hx := congrFun hA x
      rw [← pow_one X, circulantMatrix_one_add_X_pow_mulVec, Nat.cast_one, Pi.zero_apply,
        CharTwo.add_eq_zero] at hx
      exact hx
    have hnat : ∀ m : ℕ, u (m : ZMod n) = u 0 := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.cast_add, Nat.cast_one, hstep ((m : ZMod n) + 1), add_sub_cancel_right, ih]
    have hconst : ∀ i : ZMod n, u i = u 0 := fun i ↦ by
      rw [← ZMod.natCast_zmod_val i, hnat i.val]
    have hB := congrFun hu (Sum.inl 0)
    change (circulantMatrix n (1 + X ^ α) *ᵥ u) 0 = 1 at hB
    rw [circulantMatrix_one_add_X_pow_mulVec, hconst 0, hconst (0 - (α : ZMod n)),
      CharTwo.add_self_eq_zero] at hB
    exact zero_ne_one hB

/-- `Sum.elim 1 0` lies in `ker H_Z = (stdGBCode n α).zCode`. -/
theorem sumElim_one_zero_mem_stdGBCode_zCode (n : ℕ) [NeZero n] (α : ℕ) :
    Sum.elim (fun _ : ZMod n ↦ (1 : ZMod 2)) (fun _ : ZMod n ↦ (0 : ZMod 2)) ∈
      (stdGBCode n α).zCode := by
  rw [CSSCode.mem_zCode_iff, stdGBCode_def, gbCode_hZ, gbHZ_mulVec]
  ext i
  have h1 := circulantMatrix_one_add_X_pow_transpose_mulVec n α (fun _ : ZMod n ↦ (1 : ZMod 2)) i
  have h2 := circulantMatrix_one_add_X_pow_transpose_mulVec n 1 (fun _ : ZMod n ↦ (0 : ZMod 2)) i
  rw [pow_one] at h2
  change ((circulantMatrix n (1 + X ^ α)).transpose *ᵥ fun _ ↦ (1 : ZMod 2)) i +
    ((circulantMatrix n (1 + X)).transpose *ᵥ fun _ ↦ (0 : ZMod 2)) i = 0
  rw [h1, h2]; decide

/-- `Sum.elim 0 1` lies in `ker H_Z = (stdGBCode n α).zCode`. -/
theorem sumElim_zero_one_mem_stdGBCode_zCode (n : ℕ) [NeZero n] (α : ℕ) :
    Sum.elim (fun _ : ZMod n ↦ (0 : ZMod 2)) (fun _ : ZMod n ↦ (1 : ZMod 2)) ∈
      (stdGBCode n α).zCode := by
  rw [CSSCode.mem_zCode_iff, stdGBCode_def, gbCode_hZ, gbHZ_mulVec]
  ext i
  have h1 := circulantMatrix_one_add_X_pow_transpose_mulVec n α (fun _ : ZMod n ↦ (0 : ZMod 2)) i
  have h2 := circulantMatrix_one_add_X_pow_transpose_mulVec n 1 (fun _ : ZMod n ↦ (1 : ZMod 2)) i
  rw [pow_one] at h2
  change ((circulantMatrix n (1 + X ^ α)).transpose *ᵥ fun _ ↦ (0 : ZMod 2)) i +
    ((circulantMatrix n (1 + X)).transpose *ᵥ fun _ ↦ (1 : ZMod 2)) i = 0
  rw [h1, h2]; decide

end Papers.arxiv_2504_18360

end
