module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Homogeneous Linear
   Calculus of Order 1 and a $\lambda$-Taylor Formula", arXiv:2506.22976 (v1),
   https://arxiv.org/abs/2506.22976. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.QBinomial
public import Papers.arxiv_2506_22976.Calculus

/-!
# Finite, Integer, and Complex $\lambda$-Binomials $(x - a)_\lambda^\alpha$

Formalization in Lean under standard Lean axioms of Sections 5 and 6 of Ronald Orozco López,
*"Homogeneous Linear Calculus of Order 1 and a $\lambda$-Taylor Formula"* (`arXiv:2506.22976v1`):

1. **Finite $\lambda$-binomial $(x - a)_\lambda^n$ ($n \in \mathbb{N}$)**:
   `lambdaSubPow` defined via `(a / x; \lambda^{-1})_n`, its finite-product representation
   $\prod_{k=0}^{n-1} (1 - a / (\lambda^k x))$, boundary and shift recurrences, vanishing
   criterion, iterated $\lambda$-derivative $\mathbf{D}_\lambda^k (x - a)_\lambda^n$, iterated
   $\lambda$-integral $\widehat{\mathrm{I}}_\lambda^k (x - a)_\lambda^n$, and the additive
   exponent law $(x - a)_\lambda^{n + m} = (x - a)_\lambda^m (\lambda^m x - a)_\lambda^n$.
2. **Integer $\lambda$-binomial $(x - a)_\lambda^n$ ($n \in \mathbb{Z}$)**:
   `lambdaSubZPow` extending $(x - a)_\lambda^n$ to negative integers via
   $(x - a)_\lambda^{-n} = ((\lambda^{-n} x - a)_\lambda^n)^{-1}$, integer negation and addition
   laws, iterated $\lambda$-derivative $\mathbf{D}_\lambda^k (x - a)_\lambda^n$, iterated
   $\lambda$-integral $\widehat{\mathrm{I}}_\lambda^k (x - a)_\lambda^n$, and the reciprocal
   iterated $\lambda$-derivative $\mathbf{D}_\lambda^k ((x - a)_\lambda^n)^{-1}$.
3. **Complex $\lambda$-binomial $(x - a)_\lambda^\alpha$ ($\alpha \in \mathbb{C}$)**:
   `lambdaSubInf` for $(x - a)_\lambda^\infty = (a / x; \lambda^{-1})_\infty$ and
   `lambdaSubCPow` for
   $(x - a)_\lambda^\alpha = (x - a)_\lambda^\infty / (\lambda^\alpha x - a)_\lambda^\infty$,
   natural-number specialization, bridge to `QCalculus.complexQPochhammer`, complex exponent
   addition $(x - a)_\lambda^\alpha (\lambda^\alpha x - a)_\lambda^\beta =
   (x - a)_\lambda^{\alpha + \beta}$, and iterated $\lambda$-derivatives
   $\mathbf{D}_\lambda^k (x - a)_\lambda^\alpha$ and
   $\mathbf{D}_\lambda^k ((x - a)_\lambda^\alpha)^{-1}$.
4. **Non-vacuity witnesses**:
   concrete rational and complex witnesses verifying finite, negative-integer, and complex
   $\lambda$-binomial identities.

## Main declarations

* `Papers.arxiv_2506_22976.lambdaSubPow`,
  `Papers.arxiv_2506_22976.lambdaSubPow_def`,
  `Papers.arxiv_2506_22976.lambdaSubPow_eq_prod`,
  `Papers.arxiv_2506_22976.lambdaSubPow_zero`,
  `Papers.arxiv_2506_22976.lambdaSubPow_one`,
  `Papers.arxiv_2506_22976.lambdaSubPow_succ`,
  `Papers.arxiv_2506_22976.lambdaSubPow_succ_left`,
  `Papers.arxiv_2506_22976.lambdaSubPow_eq_zero_iff`,
  `Papers.arxiv_2506_22976.lambdaSubPow_ne_zero_iff`.
* `Papers.arxiv_2506_22976.iterate_lambdaDeriv_lambdaSubPow`,
  `Papers.arxiv_2506_22976.iterate_lambdaIntegral_lambdaSubPow_zero`,
  `Papers.arxiv_2506_22976.iterate_lambdaIntegral_lambdaSubPow`,
  `Papers.arxiv_2506_22976.lambdaSubPow_add`.
* `Papers.arxiv_2506_22976.lambdaSubZPow`,
  `Papers.arxiv_2506_22976.lambdaSubZPow_def`,
  `Papers.arxiv_2506_22976.lambdaSubZPow_natCast`,
  `Papers.arxiv_2506_22976.lambdaSubZPow_zero`,
  `Papers.arxiv_2506_22976.lambdaSubZPow_neg`,
  `Papers.arxiv_2506_22976.lambdaSubZPow_neg_int`,
  `Papers.arxiv_2506_22976.lambdaSubZPow_add`,
  `Papers.arxiv_2506_22976.iterate_lambdaDeriv_lambdaSubZPow`,
  `Papers.arxiv_2506_22976.iterate_lambdaIntegral_lambdaSubZPow`,
  `Papers.arxiv_2506_22976.iterate_lambdaDeriv_inv_lambdaSubPow`.
* `Papers.arxiv_2506_22976.lambdaSubInf`,
  `Papers.arxiv_2506_22976.lambdaSubInf_def`,
  `Papers.arxiv_2506_22976.lambdaSubCPow`,
  `Papers.arxiv_2506_22976.lambdaSubCPow_def`,
  `Papers.arxiv_2506_22976.lambdaSubCPow_zero`,
  `Papers.arxiv_2506_22976.lambdaSubCPow_natCast`,
  `Papers.arxiv_2506_22976.lambdaSubCPow_eq_complexQPochhammer`,
  `Papers.arxiv_2506_22976.lambdaSubCPow_add`,
  `Papers.arxiv_2506_22976.iterate_lambdaDeriv_lambdaSubCPow`,
  `Papers.arxiv_2506_22976.iterate_lambdaDeriv_inv_lambdaSubCPow`.
* `Papers.arxiv_2506_22976.lambdaBinomial_witness_rat`,
  `Papers.arxiv_2506_22976.lambdaBinomial_witness_complex`.

## Source correspondence

* `main.tex`:
  - Section 5:
    - Definition of $(x - a)_\lambda^n$: `lambdaSubPow`, `lambdaSubPow_def`,
      `lambdaSubPow_eq_prod`, `lambdaSubPow_zero`, `lambdaSubPow_one`, `lambdaSubPow_succ`,
      `lambdaSubPow_succ_left`, `lambdaSubPow_eq_zero_iff`, `lambdaSubPow_ne_zero_iff`.
    - Proposition 11 (lines 401–414): `iterate_lambdaDeriv_lambdaSubPow`.
    - Proposition 12 (lines 417–439): `iterate_lambdaIntegral_lambdaSubPow_zero`,
      `iterate_lambdaIntegral_lambdaSubPow`.
    - Proposition 13 (lines 441–446): `lambdaSubPow_add`.
    - Definition of $(x - a)_\lambda^{-n}$ (lines 448–453): `lambdaSubZPow`,
      `lambdaSubZPow_def`, `lambdaSubZPow_natCast`, `lambdaSubZPow_zero`, `lambdaSubZPow_neg`,
      `lambdaSubZPow_neg_int`, `lambdaSubZPow_add`.
    - Proposition 14 (lines 455–469): `iterate_lambdaDeriv_lambdaSubZPow`.
    - Proposition 15 (`\label{prop_intk_binom}`, lines 471–493):
      `iterate_lambdaIntegral_lambdaSubZPow`.
    - Proposition 16 (lines 495–509): `iterate_lambdaDeriv_inv_lambdaSubPow`.
  - Section 6:
    - Definition of $(x - a)_\lambda^\alpha$ (lines 513–518): `lambdaSubInf`,
      `lambdaSubInf_def`, `lambdaSubCPow`, `lambdaSubCPow_def`, `lambdaSubCPow_zero`,
      `lambdaSubCPow_natCast`, `lambdaSubCPow_eq_complexQPochhammer`.
    - Proposition 17 (lines 520–531): `lambdaSubCPow_add`.
    - Proposition 18 (lines 533–547): `iterate_lambdaDeriv_lambdaSubCPow`.
    - Proposition 19 (lines 549–563): `iterate_lambdaDeriv_inv_lambdaSubCPow`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_22976

/-! ### Section 5: Finite and Integer $\lambda$-Binomial $(x - a)_\lambda^n$ -/

section FiniteLambdaBinomial

/-- The finite $\lambda$-binomial $(x - a)_\lambda^n = (a / x; \lambda^{-1})_n$ over a field
`K`. -/
def lambdaSubPow {K : Type*} [Field K] (x a lam : K) (n : ℕ) : K :=
  TauCeti.qPochhammer (a / x) lam⁻¹ n

/-- Defining $q$-Pochhammer representation of `lambdaSubPow`. -/
theorem lambdaSubPow_def {K : Type*} [Field K] (x a lam : K) (n : ℕ) :
    lambdaSubPow x a lam n = TauCeti.qPochhammer (a / x) lam⁻¹ n :=
  rfl

/-- Finite-product expansion
$(x - a)_\lambda^n = \prod_{k = 0}^{n - 1} \left(1 - \frac{a}{\lambda^k x}\right)$ over any
field `K`. -/
theorem lambdaSubPow_eq_prod {K : Type*} [Field K] (x a lam : K) (n : ℕ) :
    lambdaSubPow x a lam n = ∏ k ∈ Finset.range n, (1 - a / (lam ^ k * x)) := by
  rw [lambdaSubPow_def, TauCeti.qPochhammer_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_inv, mul_comm x⁻¹]

/-- At exponent $0$, $(x - a)_\lambda^0 = 1$. -/
@[simp, grind =]
theorem lambdaSubPow_zero {K : Type*} [Field K] (x a lam : K) :
    lambdaSubPow x a lam 0 = 1 :=
  TauCeti.qPochhammer_zero (a / x) lam⁻¹

/-- At exponent $1$, $(x - a)_\lambda^1 = 1 - a / x$. -/
@[simp, grind =]
theorem lambdaSubPow_one {K : Type*} [Field K] (x a lam : K) :
    lambdaSubPow x a lam 1 = 1 - a / x :=
  TauCeti.qPochhammer_one (a / x) lam⁻¹

/-- Rightward recurrence
$(x - a)_\lambda^{n + 1} = (x - a)_\lambda^n \left(1 - \frac{a}{\lambda^n x}\right)$. -/
theorem lambdaSubPow_succ {K : Type*} [Field K] (x a lam : K) (n : ℕ) :
    lambdaSubPow x a lam (n + 1) = lambdaSubPow x a lam n * (1 - a / (lam ^ n * x)) := by
  rw [lambdaSubPow_def, TauCeti.qPochhammer_succ, ← lambdaSubPow_def]
  congr 2
  rw [inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_inv, mul_comm x⁻¹]

/-- Leftward shift recurrence
$(x - a)_\lambda^{n + 1} = (1 - a / x) (\lambda x - a)_\lambda^n$ for $\lambda \ne 0$. -/
theorem lambdaSubPow_succ_left {K : Type*} [Field K] (x a : K)
    {lam : K} (hlam : lam ≠ 0) (n : ℕ) :
    lambdaSubPow x a lam (n + 1) = (1 - a / x) * lambdaSubPow (lam * x) a lam n := by
  have harg : (a / x) * lam⁻¹ = a / (lam * x) := by
    by_cases hx : x = 0
    · subst hx
      simp
    · field_simp [hx, hlam]
  rw [lambdaSubPow_def, TauCeti.qPochhammer_succ_left, harg, ← lambdaSubPow_def]

/-- Vanishing criterion for `lambdaSubPow`: $(x - a)_\lambda^n = 0$ if and only if
$a / (\lambda^k x) = 1$ for some $k < n$. -/
theorem lambdaSubPow_eq_zero_iff {K : Type*} [Field K] (x a lam : K) (n : ℕ) :
    lambdaSubPow x a lam n = 0 ↔ ∃ k < n, a / (lam ^ k * x) = 1 := by
  rw [lambdaSubPow_def, TauCeti.qPochhammer_eq_zero_iff]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  rw [inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_inv, mul_comm x⁻¹]

/-- Nonvanishing criterion for `lambdaSubPow`: $(x - a)_\lambda^n \ne 0$ if and only if
$a / (\lambda^k x) \ne 1$ for all $k < n$. -/
theorem lambdaSubPow_ne_zero_iff {K : Type*} [Field K] (x a lam : K) (n : ℕ) :
    lambdaSubPow x a lam n ≠ 0 ↔ ∀ k < n, a / (lam ^ k * x) ≠ 1 := by
  simp [lambdaSubPow_eq_zero_iff]

private theorem div_mul_inv_pow {K : Type*} [Field K] (a : K) {x lam : K}
    (hx : x ≠ 0) (hlam : lam ≠ 0) (m : ℕ) :
    (a / x) * (lam⁻¹) ^ m = a / (lam ^ m * x) := by
  refine eq_div_of_mul_eq (mul_ne_zero (pow_ne_zero m hlam) hx) ?_
  rw [inv_pow, mul_comm (lam ^ m) x, ← mul_assoc, mul_right_comm (a / x),
    div_mul_cancel₀ _ hx, inv_mul_cancel_right₀ (pow_ne_zero m hlam)]

private theorem lambdaSubPow_add_aux {K : Type*} [Field K] (x a : K) {lam : K}
    (hlam : lam ≠ 0) (m n : ℕ) :
    lambdaSubPow x a lam (n + m) =
      lambdaSubPow x a lam m * lambdaSubPow (lam ^ m * x) a lam n := by
  have harg : (a / x) * (lam⁻¹) ^ m = a / (lam ^ m * x) := by
    by_cases hx : x = 0
    · subst hx
      simp
    · exact div_mul_inv_pow a hx hlam m
  rw [lambdaSubPow_def, add_comm n m, TauCeti.qPochhammer_add, harg,
    ← lambdaSubPow_def, ← lambdaSubPow_def]

/-- Iterated $\lambda$-derivative of $(t - a)_\lambda^n$:
$\mathbf{D}_\lambda^k (x - a)_\lambda^n =
  \frac{1}{\lambda^{\binom{k}{2}} x^k} \frac{(x - a)_\lambda^{n + k}}{(x - a)_\lambda^k}$
for $n, k \in \mathbb{N}$, $\lambda \ne 0$, $x \ne 0$, and $(x - a)_\lambda^k \ne 0$. -/
theorem iterate_lambdaDeriv_lambdaSubPow {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (n k : ℕ) {lam x : 𝕜} (hlam : lam ≠ 0) (hx : x ≠ 0) (a : 𝕜)
    (hk : lambdaSubPow x a lam k ≠ 0) :
    (lambdaDeriv lam)^[k] (fun t ↦ lambdaSubPow t a lam n) x =
      (lam ^ (k.choose 2) * x ^ k)⁻¹ *
        (lambdaSubPow x a lam (n + k) / lambdaSubPow x a lam k) := by
  rw [iterate_lambdaDeriv hlam (fun t ↦ lambdaSubPow t a lam n) k hx,
    lambdaSubPow_add_aux x a hlam k n, mul_div_cancel_left₀ _ hk, div_eq_inv_mul]

/-- Iterated $\lambda$-integral of $(t - a)_\lambda^0 = 1$:
$\widehat{\mathrm{I}}_\lambda^k (x - a)_\lambda^0 = \frac{x^k}{\lambda^{\binom{k + 1}{2}}}$. -/
theorem iterate_lambdaIntegral_lambdaSubPow_zero {K : Type*} [Field K]
    (x a lam : K) (k : ℕ) :
    (lambdaIntegral lam)^[k] (fun t ↦ lambdaSubPow t a lam 0) x =
      x ^ k / lam ^ ((k + 1).choose 2) := by
  rw [iterate_lambdaIntegral]
  simp

/-- Iterated $\lambda$-integral of $(t - a)_\lambda^n$ for $k \le n$ and $\lambda \ne 0$:
$\widehat{\mathrm{I}}_\lambda^k (x - a)_\lambda^n =
  \frac{x^k}{\lambda^{\binom{k + 1}{2}}} (\lambda^{-k} x - a)_\lambda^k
    (x - a)_\lambda^{n - k}$. -/
theorem iterate_lambdaIntegral_lambdaSubPow {K : Type*} [Field K]
    (x a : K) {lam : K} (hlam : lam ≠ 0) {n k : ℕ} (hkn : k ≤ n) :
    (lambdaIntegral lam)^[k] (fun t ↦ lambdaSubPow t a lam n) x =
      (x ^ k / lam ^ ((k + 1).choose 2)) *
        lambdaSubPow (lam⁻¹ ^ k * x) a lam k * lambdaSubPow x a lam (n - k) := by
  rw [iterate_lambdaIntegral]
  have hdiv : x / lam ^ k = lam⁻¹ ^ k * x := by
    rw [div_eq_mul_inv, inv_pow, mul_comm]
  have hmul : lam ^ k * (lam⁻¹ ^ k * x) = x := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hlam, one_pow, one_mul]
  have hsub : lambdaSubPow (lam⁻¹ ^ k * x) a lam n =
      lambdaSubPow (lam⁻¹ ^ k * x) a lam k * lambdaSubPow x a lam (n - k) := by
    nth_rw 1 [← Nat.sub_add_cancel hkn]
    rw [lambdaSubPow_add_aux (lam⁻¹ ^ k * x) a hlam k (n - k), hmul]
  rw [hdiv, hsub, mul_assoc]

/-- Additive exponent law for finite $\lambda$-binomials:
$(x - a)_\lambda^{n + m} = (x - a)_\lambda^m (\lambda^m x - a)_\lambda^n$
for $m, n \in \mathbb{N}$ and $\lambda \ne 0$. -/
theorem lambdaSubPow_add {K : Type*} [Field K] (x a : K) {lam : K}
    (hlam : lam ≠ 0) (m n : ℕ) :
    lambdaSubPow x a lam (n + m) =
      lambdaSubPow x a lam m * lambdaSubPow (lam ^ m * x) a lam n :=
  lambdaSubPow_add_aux x a hlam m n

end FiniteLambdaBinomial

section IntegerLambdaBinomial

/-- Extension of the $\lambda$-binomial $(x - a)_\lambda^n$ to all integers $n \in \mathbb{Z}$,
defined for negative integers by
$(x - a)_\lambda^{-n} = ((\lambda^{-n} x - a)_\lambda^n)^{-1}$. -/
def lambdaSubZPow {K : Type*} [Field K] (x a lam : K) : ℤ → K
  | Int.ofNat n => lambdaSubPow x a lam n
  | Int.negSucc n => (lambdaSubPow (lam⁻¹ ^ (n + 1) * x) a lam (n + 1))⁻¹

/-- Defining piecewise formula for `lambdaSubZPow`. -/
theorem lambdaSubZPow_def {K : Type*} [Field K] (x a lam : K) (n : ℤ) :
    lambdaSubZPow x a lam n =
      match n with
      | Int.ofNat m => lambdaSubPow x a lam m
      | Int.negSucc m => (lambdaSubPow (lam⁻¹ ^ (m + 1) * x) a lam (m + 1))⁻¹ :=
  rfl

/-- Agreement of `lambdaSubZPow` with `lambdaSubPow` on natural numbers. -/
@[simp, grind =]
theorem lambdaSubZPow_natCast {K : Type*} [Field K] (x a lam : K) (n : ℕ) :
    lambdaSubZPow x a lam (n : ℤ) = lambdaSubPow x a lam n :=
  rfl

/-- At exponent $0$, $(x - a)_\lambda^0 = 1$. -/
@[simp, grind =]
theorem lambdaSubZPow_zero {K : Type*} [Field K] (x a lam : K) :
    lambdaSubZPow x a lam 0 = 1 :=
  lambdaSubPow_zero x a lam

/-- Negative natural-number exponent formula
$(x - a)_\lambda^{-n} = ((\lambda^{-n} x - a)_\lambda^n)^{-1}$ for $n \in \mathbb{N}$. -/
theorem lambdaSubZPow_neg {K : Type*} [Field K] (x a lam : K) (n : ℕ) :
    lambdaSubZPow x a lam (-n) = (lambdaSubPow (lam⁻¹ ^ n * x) a lam n)⁻¹ := by
  cases n with
  | zero => simp
  | succ n => rfl

/-- Integer negation formula
$(x - a)_\lambda^{-n} = ((\lambda^{-n} x - a)_\lambda^n)^{-1}$ for all $n \in \mathbb{Z}$ when
$\lambda \ne 0$ and $(\lambda^{-n} x - a)_\lambda^n \ne 0$. -/
theorem lambdaSubZPow_neg_int {K : Type*} [Field K] (x a : K) {lam : K}
    (hlam : lam ≠ 0) (n : ℤ)
    (hden : lambdaSubZPow (lam ^ (-n) * x) a lam n ≠ 0) :
    lambdaSubZPow x a lam (-n) = (lambdaSubZPow (lam ^ (-n) * x) a lam n)⁻¹ := by
  rw [← one_div]
  refine eq_div_of_mul_eq hden ?_
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, lambdaSubZPow_neg, lambdaSubZPow_natCast,
      zpow_neg, zpow_natCast, inv_pow, inv_mul_cancel₀]
    simpa [zpow_neg, zpow_natCast, inv_pow] using hden
  | negSucc m =>
    have hinv : lam⁻¹ ^ (m + 1) * (lam ^ (-Int.negSucc m) * x) = x := by
      rw [Int.negSucc_eq, neg_neg, ← Int.natCast_succ, zpow_natCast,
        ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hlam, one_pow, one_mul]
    rw [Int.negSucc_eq, neg_neg, ← Int.natCast_succ, lambdaSubZPow_natCast]
    change lambdaSubPow x a lam (m + 1) *
      (lambdaSubPow (lam⁻¹ ^ (m + 1) * (lam ^ (-Int.negSucc m) * x)) a lam (m + 1))⁻¹ = 1
    rw [hinv, mul_inv_cancel₀]
    intro hzero
    apply hden
    change (lambdaSubPow (lam⁻¹ ^ (m + 1) * (lam ^ (-Int.negSucc m) * x)) a lam (m + 1))⁻¹ = 0
    rw [hinv, hzero, inv_zero]

private theorem zpow_mul_zpow_mul {K : Type*} [Field K] {lam x : K}
    (hlam : lam ≠ 0) (hx : x ≠ 0) (r s : ℤ) :
    lam ^ r * (lam ^ s * x) = lam ^ (r + s) * x := by
  by_cases hx0 : x = 0
  · exact absurd hx0 hx
  · rw [← mul_assoc, ← zpow_add₀ hlam]

private theorem lambdaSubZPow_neg_nat {K : Type*} [Field K] (x a : K) {lam : K}
    (hlam : lam ≠ 0) (hx : x ≠ 0) (p : ℕ) :
    lambdaSubZPow x a lam (-(p : ℤ)) = (lambdaSubPow (lam ^ (-(p : ℤ)) * x) a lam p)⁻¹ := by
  by_cases hx0 : x = 0
  · exact absurd hx0 hx
  · by_cases hlam0 : lam = 0
    · exact absurd hlam0 hlam
    · rw [lambdaSubZPow_neg, zpow_neg, zpow_natCast, inv_pow]

/-- Integer additive exponent law
$(x - a)_\lambda^{m + n} = (x - a)_\lambda^m (\lambda^m x - a)_\lambda^n$
for $m, n \in \mathbb{Z}$, $x \ne 0$, $\lambda \ne 0$, and nonvanishing negative-exponent
denominators. -/
theorem lambdaSubZPow_add {K : Type*} [Field K] (x a : K) {lam : K}
    (hx : x ≠ 0) (hlam : lam ≠ 0) (m n : ℤ)
    (hm : m < 0 → lambdaSubPow (lam ^ m * x) a lam m.natAbs ≠ 0)
    (hn : n < 0 → lambdaSubPow (lam ^ (m + n) * x) a lam n.natAbs ≠ 0) :
    lambdaSubZPow x a lam (m + n) =
      lambdaSubZPow x a lam m * lambdaSubZPow (lam ^ m * x) a lam n := by
  have hmx : lam ^ m * x ≠ 0 := mul_ne_zero (zpow_ne_zero m hlam) hx
  obtain ⟨p, rfl | rfl⟩ := Int.eq_nat_or_neg m <;>
    obtain ⟨q, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [← Int.natCast_add, lambdaSubZPow_natCast, lambdaSubZPow_natCast,
      lambdaSubZPow_natCast, zpow_natCast, add_comm p q, lambdaSubPow_add x a hlam p q]
  · rcases le_or_gt q p with hqp | hpq
    · have hmn : (p : ℤ) + -(q : ℤ) = ((p - q : ℕ) : ℤ) := by omega
      have harg : lam ^ (-(q : ℤ)) * (lam ^ (p : ℤ) * x) = lam ^ (p - q) * x := by
        rw [zpow_mul_zpow_mul hlam hx, add_comm (-(q : ℤ)), hmn, zpow_natCast]
      have hfac : lambdaSubPow x a lam p =
          lambdaSubPow x a lam (p - q) * lambdaSubPow (lam ^ (p - q) * x) a lam q := by
        have h := lambdaSubPow_add x a hlam (p - q) q
        rwa [add_comm q (p - q), Nat.sub_add_cancel hqp] at h
      rw [hmn, lambdaSubZPow_natCast, lambdaSubZPow_natCast,
        lambdaSubZPow_neg_nat _ a hlam hmx q, harg, hfac]
      rcases eq_or_ne q 0 with rfl | hq0
      · simp
      · have hqn : -(q : ℤ) < 0 := by omega
        have hden : lambdaSubPow (lam ^ (p - q) * x) a lam q ≠ 0 := by
          have h := hn hqn
          rwa [hmn, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast] at h
        rw [mul_assoc, mul_inv_cancel₀ hden, mul_one]
    · have hq0 : -(q : ℤ) < 0 := by omega
      have hmn : (p : ℤ) + -(q : ℤ) = -((q - p : ℕ) : ℤ) := by omega
      have hden : lambdaSubPow (lam ^ ((p : ℤ) + -(q : ℤ)) * x) a lam q ≠ 0 := by
        simpa [Int.natAbs_neg] using hn hq0
      have harg1 : lam ^ (-(q : ℤ)) * (lam ^ (p : ℤ) * x) =
          lam ^ ((p : ℤ) + -(q : ℤ)) * x := by
        rw [zpow_mul_zpow_mul hlam hx, add_comm]
      have harg2 : lam ^ (q - p) * (lam ^ ((p : ℤ) + -(q : ℤ)) * x) = x := by
        rw [← zpow_natCast, zpow_mul_zpow_mul hlam hx]
        have hz : ((q - p : ℕ) : ℤ) + ((p : ℤ) + -(q : ℤ)) = 0 := by omega
        rw [hz, zpow_zero, one_mul]
      have hq_eq : q = p + (q - p) := by omega
      have hfac : lambdaSubPow (lam ^ ((p : ℤ) + -(q : ℤ)) * x) a lam q =
          lambdaSubPow (lam ^ ((p : ℤ) + -(q : ℤ)) * x) a lam (q - p) *
            lambdaSubPow x a lam p := by
        have h := lambdaSubPow_add (lam ^ ((p : ℤ) + -(q : ℤ)) * x) a hlam (q - p) p
        rwa [← hq_eq, harg2] at h
      rw [hmn, lambdaSubZPow_neg_nat x a hlam hx (q - p), lambdaSubZPow_natCast,
        lambdaSubZPow_neg_nat _ a hlam hmx q, harg1, hfac, ← hmn]
      rw [mul_inv, mul_comm _ (lambdaSubPow x a lam p)⁻¹, ← mul_assoc,
        mul_inv_cancel₀ (right_ne_zero_of_mul (hfac ▸ hden)), one_mul]
  · rcases le_or_gt p q with hpq | hqp
    · have hmn : -(p : ℤ) + (q : ℤ) = ((q - p : ℕ) : ℤ) := by omega
      have harg : lam ^ p * (lam ^ (-(p : ℤ)) * x) = x := by
        rw [← zpow_natCast, zpow_mul_zpow_mul hlam hx, add_neg_cancel, zpow_zero, one_mul]
      have hfac : lambdaSubPow (lam ^ (-(p : ℤ)) * x) a lam q =
          lambdaSubPow (lam ^ (-(p : ℤ)) * x) a lam p *
            lambdaSubPow x a lam (q - p) := by
        have h := lambdaSubPow_add (lam ^ (-(p : ℤ)) * x) a hlam p (q - p)
        rwa [Nat.sub_add_cancel hpq, harg] at h
      rw [hmn, lambdaSubZPow_natCast, lambdaSubZPow_neg_nat x a hlam hx p,
        lambdaSubZPow_natCast, hfac]
      rcases eq_or_ne p 0 with rfl | hp0
      · simp
      · have hp_lt : -(p : ℤ) < 0 := by omega
        have hden : lambdaSubPow (lam ^ (-(p : ℤ)) * x) a lam p ≠ 0 := by
          simpa [Int.natAbs_neg] using hm hp_lt
        rw [← mul_assoc, inv_mul_cancel₀ hden, one_mul]
    · have hp_lt : -(p : ℤ) < 0 := by omega
      have hmn : -(p : ℤ) + (q : ℤ) = -((p - q : ℕ) : ℤ) := by omega
      have hden : lambdaSubPow (lam ^ (-(p : ℤ)) * x) a lam p ≠ 0 := by
        simpa [Int.natAbs_neg] using hm hp_lt
      have harg : lam ^ q * (lam ^ (-(p : ℤ)) * x) =
          lam ^ (-(p : ℤ) + (q : ℤ)) * x := by
        rw [← zpow_natCast, zpow_mul_zpow_mul hlam hx, add_comm]
      have hp_eq : p = (p - q) + q := by omega
      have hfac : lambdaSubPow (lam ^ (-(p : ℤ)) * x) a lam p =
          lambdaSubPow (lam ^ (-(p : ℤ)) * x) a lam q *
            lambdaSubPow (lam ^ (-(p : ℤ) + (q : ℤ)) * x) a lam (p - q) := by
        have h := lambdaSubPow_add (lam ^ (-(p : ℤ)) * x) a hlam q (p - q)
        rwa [← hp_eq, harg] at h
      rw [hmn, lambdaSubZPow_neg_nat x a hlam hx (p - q),
        lambdaSubZPow_neg_nat x a hlam hx p, lambdaSubZPow_natCast, hfac, ← hmn]
      have h1 : lambdaSubPow (lam ^ (-(p : ℤ)) * x) a lam q ≠ 0 :=
        left_ne_zero_of_mul (hfac ▸ hden)
      rw [mul_inv,
        mul_comm _ (lambdaSubPow (lam ^ (-(p : ℤ) + (q : ℤ)) * x) a lam (p - q))⁻¹,
        mul_assoc, inv_mul_cancel₀ h1, mul_one]
  · have hmn : -(p : ℤ) + -(q : ℤ) = -((p + q : ℕ) : ℤ) := by omega
    have hfac : lambdaSubPow (lam ^ (-(p : ℤ) + -(q : ℤ)) * x) a lam (p + q) =
        lambdaSubPow (lam ^ (-(q : ℤ)) * (lam ^ (-(p : ℤ)) * x)) a lam q *
          lambdaSubPow (lam ^ (-(p : ℤ)) * x) a lam p := by
      rw [lambdaSubPow_add _ a hlam q p, zpow_mul_zpow_mul hlam hx, add_comm (-(p : ℤ)),
        ← zpow_natCast, zpow_mul_zpow_mul hlam hx,
        show (q : ℤ) + (-(q : ℤ) + -(p : ℤ)) = -(p : ℤ) by omega]
    rw [hmn, lambdaSubZPow_neg_nat x a hlam hx (p + q),
      lambdaSubZPow_neg_nat x a hlam hx p, lambdaSubZPow_neg_nat _ a hlam hmx q,
      ← hmn, hfac, mul_inv, mul_comm]

/-- Iterated $\lambda$-derivative of $(t - a)_\lambda^n$ for any integer $n \in \mathbb{Z}$:
$\mathbf{D}_\lambda^k (x - a)_\lambda^n =
  \frac{(x - a)_\lambda^{n + k}}{\lambda^{\binom{k}{2}} x^k (x - a)_\lambda^k}$
for $k \in \mathbb{N}$, $\lambda \ne 0$, $x \ne 0$, $(x - a)_\lambda^k \ne 0$, and
$(\lambda^n x - a)_\lambda^{|n|} \ne 0$ when $n < 0$. -/
theorem iterate_lambdaDeriv_lambdaSubZPow {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (n : ℤ) (k : ℕ) {lam x : 𝕜} (hlam : lam ≠ 0) (hx : x ≠ 0) (a : 𝕜)
    (hk : lambdaSubPow x a lam k ≠ 0)
    (hn : n < 0 → lambdaSubPow (lam ^ n * x) a lam n.natAbs ≠ 0) :
    (lambdaDeriv lam)^[k] (fun t ↦ lambdaSubZPow t a lam n) x =
      lambdaSubZPow x a lam (n + k) /
        (lam ^ (k.choose 2) * x ^ k * lambdaSubPow x a lam k) := by
  have hn_shift : n < 0 → lambdaSubPow (lam ^ ((k : ℤ) + n) * x) a lam n.natAbs ≠ 0 := by
    intro hn0
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · omega
    · have hden_m : lambdaSubPow (lam ^ (-(m : ℤ)) * x) a lam m ≠ 0 := by
        simpa [Int.natAbs_neg] using hn hn0
      have harg : lam ^ m * (lam ^ (-(m : ℤ)) * x) = x := by
        rw [← zpow_natCast, zpow_mul_zpow_mul hlam hx, add_neg_cancel, zpow_zero, one_mul]
      have hprod : lambdaSubPow (lam ^ (-(m : ℤ)) * x) a lam (m + k) =
          lambdaSubPow (lam ^ (-(m : ℤ)) * x) a lam m * lambdaSubPow x a lam k := by
        rw [add_comm m k, lambdaSubPow_add _ a hlam m k, harg]
      have hprod_ne : lambdaSubPow (lam ^ (-(m : ℤ)) * x) a lam (m + k) ≠ 0 :=
        hprod ▸ mul_ne_zero hden_m hk
      have harg2 : lam ^ k * (lam ^ (-(m : ℤ)) * x) =
          lam ^ ((k : ℤ) + -(m : ℤ)) * x := by
        rw [← zpow_natCast, zpow_mul_zpow_mul hlam hx]
      have hprod2 : lambdaSubPow (lam ^ (-(m : ℤ)) * x) a lam (m + k) =
          lambdaSubPow (lam ^ (-(m : ℤ)) * x) a lam k *
            lambdaSubPow (lam ^ ((k : ℤ) + -(m : ℤ)) * x) a lam m := by
        rw [lambdaSubPow_add _ a hlam k m, harg2]
      have hres : lambdaSubPow (lam ^ ((k : ℤ) + -(m : ℤ)) * x) a lam m ≠ 0 :=
        right_ne_zero_of_mul (hprod2 ▸ hprod_ne)
      simpa [Int.natAbs_neg] using hres
  have hadd := lambdaSubZPow_add x a hx hlam (k : ℤ) n (by omega) hn_shift
  rw [add_comm (k : ℤ) n, lambdaSubZPow_natCast, zpow_natCast] at hadd
  rw [iterate_lambdaDeriv hlam (fun t ↦ lambdaSubZPow t a lam n) k hx, hadd]
  have hlamk : lam ^ (k.choose 2) ≠ 0 := pow_ne_zero _ hlam
  have hxk : x ^ k ≠ 0 := pow_ne_zero _ hx
  field_simp [hlamk, hxk, hk]

/-- Iterated $\lambda$-integral of $(t - a)_\lambda^n$ for any integer $n \in \mathbb{Z}$ and
$k \in \mathbb{N}$:
$\widehat{\mathrm{I}}_\lambda^k (x - a)_\lambda^n =
  \frac{x^k (\lambda^{-k} x - a)_\lambda^k (x - a)_\lambda^{n - k}}{\lambda^{\binom{k + 1}{2}}}$
for $\lambda \ne 0$, $x \ne 0$, and nonvanishing negative-exponent denominators. -/
theorem iterate_lambdaIntegral_lambdaSubZPow {K : Type*} [Field K]
    (n : ℤ) (k : ℕ) {lam x : K} (hlam : lam ≠ 0) (hx : x ≠ 0) (a : K)
    (hn : n < 0 → lambdaSubPow (lam ^ (n - k) * x) a lam n.natAbs ≠ 0)
    (hnk : n - k < 0 → lambdaSubPow (lam ^ (n - k) * x) a lam (n - k).natAbs ≠ 0) :
    (lambdaIntegral lam)^[k] (fun t ↦ lambdaSubZPow t a lam n) x =
      x ^ k * lambdaSubPow (lam⁻¹ ^ k * x) a lam k * lambdaSubZPow x a lam (n - k) /
        lam ^ ((k + 1).choose 2) := by
  have hy : lam⁻¹ ^ k * x ≠ 0 := mul_ne_zero (pow_ne_zero k (inv_ne_zero hlam)) hx
  have hdiv : x / lam ^ k = lam⁻¹ ^ k * x := by
    rw [div_eq_mul_inv, inv_pow, mul_comm]
  have hinv_k : lam⁻¹ ^ k = lam ^ (-(k : ℤ)) := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  have hmul : lam ^ (k : ℤ) * (lam⁻¹ ^ k * x) = x := by
    rw [zpow_natCast, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hlam, one_pow, one_mul]
  have hn' : n < 0 → lambdaSubPow (lam ^ n * (lam⁻¹ ^ k * x)) a lam n.natAbs ≠ 0 := by
    intro hn0
    have harg : lam ^ n * (lam⁻¹ ^ k * x) = lam ^ (n - k) * x := by
      rw [hinv_k, zpow_mul_zpow_mul hlam hx, ← sub_eq_add_neg]
    rw [harg]
    exact hn hn0
  have hnk' : n - k < 0 →
      lambdaSubPow (lam ^ ((k : ℤ) + (n - k)) * (lam⁻¹ ^ k * x)) a lam (n - k).natAbs ≠ 0 := by
    intro hnk0
    have harg : lam ^ ((k : ℤ) + (n - k)) * (lam⁻¹ ^ k * x) = lam ^ (n - k) * x := by
      rw [add_sub_cancel, hinv_k, zpow_mul_zpow_mul hlam hx, ← sub_eq_add_neg]
    rw [harg]
    exact hnk hnk0
  have hadd := lambdaSubZPow_add (lam⁻¹ ^ k * x) a hy hlam (k : ℤ) (n - k)
    (fun h ↦ by
      have hk0 : ¬ ((k : ℤ) < 0) := by omega
      exact absurd h hk0)
    hnk'
  have hk_add : (k : ℤ) + (n - k) = n := add_sub_cancel (k : ℤ) n
  rw [hk_add, lambdaSubZPow_natCast, hmul] at hadd
  have hlam_den : lam ^ ((k + 1).choose 2) ≠ 0 := pow_ne_zero _ hlam
  cases n with
  | ofNat m =>
    rw [iterate_lambdaIntegral, hdiv, hadd]
    field_simp [hlam_den]
  | negSucc m =>
    by_cases hzero :
        lambdaSubPow (lam ^ (Int.negSucc m) * (lam⁻¹ ^ k * x)) a lam
          (Int.negSucc m).natAbs = 0
    · exact absurd hzero (hn' (Int.negSucc_lt_zero m))
    · rw [iterate_lambdaIntegral, hdiv, hadd]
      field_simp [hlam_den]

/-- Iterated $\lambda$-derivative of $((t - a)_\lambda^n)^{-1}$ for $n, k \in \mathbb{N}$:
$\mathbf{D}_\lambda^k \frac{1}{(x - a)_\lambda^n} =
  \frac{(x - a)_\lambda^k}{\lambda^{\binom{k}{2}} x^k (x - a)_\lambda^{n + k}}$
for $\lambda \ne 0$, $x \ne 0$, and $(x - a)_\lambda^{n + k} \ne 0$. -/
theorem iterate_lambdaDeriv_inv_lambdaSubPow {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (n k : ℕ) {lam x : 𝕜} (hlam : lam ≠ 0) (hx : x ≠ 0) (a : 𝕜)
    (hnk : lambdaSubPow x a lam (n + k) ≠ 0) :
    (lambdaDeriv lam)^[k] (fun t ↦ (lambdaSubPow t a lam n)⁻¹) x =
      lambdaSubPow x a lam k /
        (lam ^ (k.choose 2) * x ^ k * lambdaSubPow x a lam (n + k)) := by
  have hadd := lambdaSubPow_add x a hlam k n
  have hk_ne : lambdaSubPow x a lam k ≠ 0 := left_ne_zero_of_mul (hadd ▸ hnk)
  have hnk_ne : lambdaSubPow (lam ^ k * x) a lam n ≠ 0 := right_ne_zero_of_mul (hadd ▸ hnk)
  rw [iterate_lambdaDeriv hlam (fun t ↦ (lambdaSubPow t a lam n)⁻¹) k hx, hadd]
  have hlamk : lam ^ (k.choose 2) ≠ 0 := pow_ne_zero _ hlam
  have hxk : x ^ k ≠ 0 := pow_ne_zero _ hx
  field_simp [hlamk, hxk, hk_ne, hnk_ne]

end IntegerLambdaBinomial

/-! ### Section 6: General $\lambda$-Binomial $(x - a)_\lambda^\alpha$ ($\alpha \in \mathbb{C}$) -/

section ComplexLambdaBinomial

/-- The infinite $\lambda$-binomial product $(x - a)_\lambda^\infty = (a / x; \lambda^{-1})_\infty$
on $\mathbb{C}$. -/
noncomputable def lambdaSubInf (x a lam : ℂ) : ℂ :=
  TauCeti.qPochhammerInf (a / x) lam⁻¹

/-- Defining infinite $q$-Pochhammer formula for `lambdaSubInf`. -/
theorem lambdaSubInf_def (x a lam : ℂ) :
    lambdaSubInf x a lam = TauCeti.qPochhammerInf (a / x) lam⁻¹ :=
  rfl

/-- The complex-order $\lambda$-binomial
$(x - a)_\lambda^\alpha = (x - a)_\lambda^\infty / (\lambda^\alpha x - a)_\lambda^\infty$ on
$\mathbb{C}$. -/
noncomputable def lambdaSubCPow (x a lam α : ℂ) : ℂ :=
  lambdaSubInf x a lam / lambdaSubInf (lam ^ α * x) a lam

/-- Defining quotient formula for `lambdaSubCPow`. -/
theorem lambdaSubCPow_def (x a lam α : ℂ) :
    lambdaSubCPow x a lam α = lambdaSubInf x a lam / lambdaSubInf (lam ^ α * x) a lam :=
  rfl

/-- At complex exponent $0$, $(x - a)_\lambda^0 = 1$ whenever $(x - a)_\lambda^\infty \ne 0$. -/
theorem lambdaSubCPow_zero {x a lam : ℂ} (hx : lambdaSubInf x a lam ≠ 0) :
    lambdaSubCPow x a lam 0 = 1 := by
  rw [lambdaSubCPow_def, Complex.cpow_zero, one_mul, div_self hx]

private theorem lambdaSubInf_eq_lambdaSubPow_mul {lam : ℂ} (hlam : 1 < ‖lam‖)
    (x a : ℂ) (k : ℕ) :
    lambdaSubInf x a lam = lambdaSubPow x a lam k * lambdaSubInf (lam ^ k * x) a lam := by
  have hlam0 : lam ≠ 0 := by
    intro h
    rw [h, norm_zero] at hlam
    norm_num at hlam
  have hinv : ‖lam⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hlam
  have harg : (a / x) * (lam⁻¹) ^ k = a / (lam ^ k * x) := by
    by_cases hx : x = 0
    · subst hx
      simp
    · exact div_mul_inv_pow a hx hlam0 k
  rw [lambdaSubInf_def, TauCeti.qPochhammerInf_eq_qPochhammer_mul hinv (a / x) k, harg,
    ← lambdaSubPow_def, ← lambdaSubInf_def]

/-- Natural-number specialization: for $1 < \lVert \lambda \rVert$, $x \ne 0$, and
$(\lambda^n x - a)_\lambda^\infty \ne 0$,
$(x - a)_\lambda^n = \prod_{k = 0}^{n - 1} (1 - a / (\lambda^k x))$. -/
theorem lambdaSubCPow_natCast {x lam : ℂ} (hlam : 1 < ‖lam‖) (hx : x ≠ 0) (a : ℂ)
    (n : ℕ) (hn : lambdaSubInf (lam ^ n * x) a lam ≠ 0) :
    lambdaSubCPow x a lam n = lambdaSubPow x a lam n := by
  have hlam0 : lam ≠ 0 := by
    intro h
    rw [h, norm_zero] at hlam
    norm_num at hlam
  have hinv : ‖lam⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hlam
  rw [lambdaSubCPow_def, Complex.cpow_natCast, lambdaSubInf_def,
    TauCeti.qPochhammerInf_eq_qPochhammer_mul hinv (a / x) n, div_mul_inv_pow a hx hlam0 n,
    ← lambdaSubPow_def, ← lambdaSubInf_def, mul_div_cancel_right₀ _ hn]

/-- Bridge between `lambdaSubCPow` and `QCalculus.complexQPochhammer`: for $\lambda \ne 0$ and
$(\lambda^{-1})^\alpha = (\lambda^\alpha)^{-1}$,
$(x - a)_\lambda^\alpha = (a / x; \lambda^{-1})_\alpha$. -/
theorem lambdaSubCPow_eq_complexQPochhammer (x a : ℂ) {lam : ℂ} (hlam : lam ≠ 0) (α : ℂ)
    (hbranch : (lam⁻¹) ^ α = (lam ^ α)⁻¹) :
    lambdaSubCPow x a lam α = QCalculus.complexQPochhammer (a / x) lam⁻¹ α := by
  have hlam_cpow : lam ^ α ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hlam)
  have harg : (a / x) * (lam⁻¹) ^ α = a / (lam ^ α * x) := by
    rw [hbranch]
    by_cases hx : x = 0
    · subst hx
      simp
    · field_simp [hx, hlam_cpow]
  rw [lambdaSubCPow_def, QCalculus.complexQPochhammer_def, lambdaSubInf_def, lambdaSubInf_def,
    harg]

/-- Complex-order additive exponent law:
$(x - a)_\lambda^\alpha (\lambda^\alpha x - a)_\lambda^\beta = (x - a)_\lambda^{\alpha + \beta}$
for $\lambda \ne 0$, $\alpha, \beta \in \mathbb{C}$, and
$(\lambda^\alpha x - a)_\lambda^\infty \ne 0$. -/
theorem lambdaSubCPow_add (x a : ℂ) {lam : ℂ} (hlam : lam ≠ 0) (α β : ℂ)
    (hα : lambdaSubInf (lam ^ α * x) a lam ≠ 0) :
    lambdaSubCPow x a lam α * lambdaSubCPow (lam ^ α * x) a lam β =
      lambdaSubCPow x a lam (α + β) := by
  rw [lambdaSubCPow_def, lambdaSubCPow_def, lambdaSubCPow_def,
    Complex.cpow_add α β hlam, mul_comm (lam ^ α) (lam ^ β),
    mul_assoc (lam ^ β) (lam ^ α) x, div_mul_div_cancel₀ hα]

/-- Iterated $\lambda$-derivative of $(t - a)_\lambda^\alpha$ for $\alpha \in \mathbb{C}$:
$\mathbf{D}_\lambda^k (x - a)_\lambda^\alpha =
  \frac{(x - a)_\lambda^{\alpha + k}}{\lambda^{\binom{k}{2}} x^k (x - a)_\lambda^k}$
for $k \in \mathbb{N}$, $1 < \lVert \lambda \rVert$, $x \ne 0$, $(x - a)_\lambda^k \ne 0$, and
$(\lambda^{\alpha + k} x - a)_\lambda^\infty \ne 0$. -/
theorem iterate_lambdaDeriv_lambdaSubCPow (α : ℂ) (k : ℕ) {lam x : ℂ}
    (hlam : 1 < ‖lam‖) (hx : x ≠ 0) (a : ℂ)
    (hk : lambdaSubPow x a lam k ≠ 0)
    (hαk : lambdaSubInf (lam ^ (α + k) * x) a lam ≠ 0) :
    (lambdaDeriv lam)^[k] (fun t ↦ lambdaSubCPow t a lam α) x =
      lambdaSubCPow x a lam (α + k) /
        (lam ^ (k.choose 2) * x ^ k * lambdaSubPow x a lam k) := by
  have hlam0 : lam ≠ 0 := by
    intro h
    rw [h, norm_zero] at hlam
    norm_num at hlam
  have hpow_eq : lam ^ α * (lam ^ k * x) = lam ^ (α + k) * x := by
    rw [← Complex.cpow_natCast lam k, ← mul_assoc, ← Complex.cpow_add α (k : ℂ) hlam0]
  have hlamk : lam ^ (k.choose 2) ≠ 0 := pow_ne_zero _ hlam0
  have hxk : x ^ k ≠ 0 := pow_ne_zero _ hx
  have hden1 : lambdaSubInf (lam ^ (α + k) * x) a lam * (lam ^ (k.choose 2) * x ^ k) ≠ 0 :=
    mul_ne_zero hαk (mul_ne_zero hlamk hxk)
  have hden2 : lambdaSubInf (lam ^ (α + k) * x) a lam *
      (lam ^ (k.choose 2) * x ^ k * lambdaSubPow x a lam k) ≠ 0 :=
    mul_ne_zero hαk (mul_ne_zero (mul_ne_zero hlamk hxk) hk)
  rw [iterate_lambdaDeriv hlam0 (fun t ↦ lambdaSubCPow t a lam α) k hx,
    lambdaSubCPow_def, lambdaSubCPow_def, hpow_eq,
    lambdaSubInf_eq_lambdaSubPow_mul hlam x a k, div_div, div_div, div_eq_div_iff hden1 hden2]
  ring

/-- Iterated $\lambda$-derivative of $((t - a)_\lambda^\alpha)^{-1}$ for $\alpha \in \mathbb{C}$:
$\mathbf{D}_\lambda^k \left\{\frac{1}{(x - a)_\lambda^\alpha}\right\} =
  \frac{(x - a)_\lambda^k}{\lambda^{\binom{k}{2}} x^k (x - a)_\lambda^{\alpha + k}}$
for $k \in \mathbb{N}$, $1 < \lVert \lambda \rVert$, $x \ne 0$, $(x - a)_\lambda^\infty \ne 0$,
and $(\lambda^k x - a)_\lambda^\infty \ne 0$. -/
theorem iterate_lambdaDeriv_inv_lambdaSubCPow (α : ℂ) (k : ℕ) {lam x : ℂ}
    (hlam : 1 < ‖lam‖) (hx : x ≠ 0) (a : ℂ)
    (hx_inf : lambdaSubInf x a lam ≠ 0)
    (hxk_inf : lambdaSubInf (lam ^ k * x) a lam ≠ 0) :
    (lambdaDeriv lam)^[k] (fun t ↦ (lambdaSubCPow t a lam α)⁻¹) x =
      lambdaSubPow x a lam k /
        (lam ^ (k.choose 2) * x ^ k * lambdaSubCPow x a lam (α + k)) := by
  have hlam0 : lam ≠ 0 := by
    intro h
    rw [h, norm_zero] at hlam
    norm_num at hlam
  have hpow_eq : lam ^ α * (lam ^ k * x) = lam ^ (α + k) * x := by
    rw [← Complex.cpow_natCast lam k, ← mul_assoc, ← Complex.cpow_add α (k : ℂ) hlam0]
  have hsub_eq : lambdaSubPow x a lam k =
      lambdaSubInf x a lam / lambdaSubInf (lam ^ k * x) a lam :=
    eq_div_of_mul_eq hxk_inf (lambdaSubInf_eq_lambdaSubPow_mul hlam x a k).symm
  have hsub : lambdaSubPow x a lam k ≠ 0 := by
    rw [hsub_eq]
    exact div_ne_zero hx_inf hxk_inf
  rw [iterate_lambdaDeriv hlam0 (fun t ↦ (lambdaSubCPow t a lam α)⁻¹) k hx,
    lambdaSubCPow_def, lambdaSubCPow_def, hpow_eq,
    lambdaSubInf_eq_lambdaSubPow_mul hlam x a k, inv_div, div_div,
    mul_div_assoc', div_div_eq_mul_div,
    show lam ^ (k.choose 2) * x ^ k *
        (lambdaSubPow x a lam k * lambdaSubInf (lam ^ k * x) a lam) =
      lambdaSubPow x a lam k *
        (lambdaSubInf (lam ^ k * x) a lam * (lam ^ (k.choose 2) * x ^ k)) by ring,
    mul_div_mul_left _ _ hsub]

end ComplexLambdaBinomial

/-! ### Non-Vacuity and Concrete Benchmark Witnesses -/

section Witnesses

/-- Concrete rational witness verifying finite and negative-integer $\lambda$-binomial
evaluations, `iterate_lambdaDeriv_lambdaSubPow`, `iterate_lambdaIntegral_lambdaSubPow`,
`iterate_lambdaDeriv_lambdaSubZPow`, and `iterate_lambdaIntegral_lambdaSubZPow` at $\lambda = 2$,
$a = 1$. -/
theorem lambdaBinomial_witness_rat :
    lambdaSubPow (3 : ℚ) 1 2 2 = 5 / 9 ∧
      (lambdaDeriv (2 : ℚ))^[1] (fun t ↦ lambdaSubPow t 1 2 1) 3 = 5 / 18 ∧
      (lambdaIntegral (2 : ℚ))^[1] (fun t ↦ lambdaSubPow t 1 2 2) 3 = 1 / 3 ∧
      lambdaSubZPow (1 : ℚ) 1 2 (-2) = 1 / 3 ∧
      (lambdaDeriv (2 : ℚ))^[1] (fun t ↦ lambdaSubZPow t 1 2 (-2)) 8 = 4 / 21 ∧
      (lambdaIntegral (2 : ℚ))^[1] (fun t ↦ lambdaSubZPow t 1 2 (-1)) 8 = 8 := by
  have h31 : lambdaSubPow (3 : ℚ) 1 2 1 = 2 / 3 := by norm_num
  have h32 : lambdaSubPow (3 : ℚ) 1 2 2 = 5 / 9 := by
    rw [lambdaSubPow_succ, h31]
    norm_num
  have h81 : lambdaSubPow (8 : ℚ) 1 2 1 = 7 / 8 := by norm_num
  have h41 : lambdaSubPow (4 : ℚ) 1 2 1 = 3 / 4 := by norm_num
  have h21 : lambdaSubPow (2 : ℚ) 1 2 1 = 1 / 2 := by norm_num
  have h22 : lambdaSubPow (2 : ℚ) 1 2 2 = 3 / 8 := by
    rw [lambdaSubPow_succ, h21]
    norm_num
  have h1_4_2 : lambdaSubPow (1 / 4 : ℚ) 1 2 2 = 3 := by
    rw [lambdaSubPow_succ, lambdaSubPow_one]
    norm_num
  have hpow_8_2 : (2 : ℚ) ^ (-2 : ℤ) * 8 = 2 := by norm_num
  have hpow_8_1 : (2 : ℚ) ^ (-1 - (1 : ℕ) : ℤ) * 8 = 2 := by norm_num
  refine ⟨h32, ?_, ?_, ?_, ?_, ?_⟩
  · rw [iterate_lambdaDeriv_lambdaSubPow 1 1 (by norm_num) (by norm_num) 1
      (by rw [h31]; norm_num), h32, h31]
    norm_num
  · rw [iterate_lambdaIntegral_lambdaSubPow (3 : ℚ) 1 (by norm_num) (by omega)]
    norm_num [lambdaSubPow_one]
  · rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, lambdaSubZPow_neg]
    norm_num [h1_4_2]
  · have hn2 : (-2 : ℤ) < 0 →
        lambdaSubPow ((2 : ℚ) ^ (-2 : ℤ) * 8) 1 2 (-2 : ℤ).natAbs ≠ 0 := by
      intro _
      rw [hpow_8_2]
      norm_num [h22]
    rw [iterate_lambdaDeriv_lambdaSubZPow (-2) 1 (by norm_num) (by norm_num) 1
      (by rw [h81]; norm_num) hn2]
    have hm1 : lambdaSubZPow (8 : ℚ) 1 2 ((-2 : ℤ) + (1 : ℕ)) = 4 / 3 := by
      rw [show ((-2 : ℤ) + (1 : ℕ)) = -((1 : ℕ) : ℤ) from rfl, lambdaSubZPow_neg]
      norm_num [lambdaSubPow_one]
    rw [hm1, h81]
    norm_num
  · have hn1 : (-1 : ℤ) < 0 →
        lambdaSubPow ((2 : ℚ) ^ (-1 - (1 : ℕ) : ℤ) * 8) 1 2 (-1 : ℤ).natAbs ≠ 0 := by
      intro _
      rw [hpow_8_1]
      norm_num [h21]
    have hnk : (-1 - (1 : ℕ) : ℤ) < 0 →
        lambdaSubPow ((2 : ℚ) ^ (-1 - (1 : ℕ) : ℤ) * 8) 1 2 (-1 - (1 : ℕ) : ℤ).natAbs ≠ 0 := by
      intro _
      rw [hpow_8_1]
      norm_num [h22]
    rw [iterate_lambdaIntegral_lambdaSubZPow (-1) 1 (by norm_num) (by norm_num) 1 hn1 hnk]
    have hm2 : lambdaSubZPow (8 : ℚ) 1 2 (-1 - (1 : ℕ)) = 8 / 3 := by
      rw [show (-1 - (1 : ℕ) : ℤ) = -((2 : ℕ) : ℤ) from rfl, lambdaSubZPow_neg]
      norm_num [h22]
    rw [hm2]
    norm_num [lambdaSubPow_one]

/-- Concrete complex witness verifying nonvanishing, natural-number specialization, additive
exponent law, and iterated $\lambda$-derivatives for `lambdaSubCPow` at $\lambda = 2$, $x = 4$,
$a = 1$, $\alpha = 1/2$, $\beta = 1/3$. -/
theorem lambdaBinomial_witness_complex :
    lambdaSubCPow (4 : ℂ) 1 2 (1 / 2) ≠ 0 ∧
      lambdaSubCPow (4 : ℂ) 1 2 ((2 : ℕ) : ℂ) = 21 / 32 ∧
      lambdaSubCPow (4 : ℂ) 1 2 (1 / 2) *
          lambdaSubCPow ((2 : ℂ) ^ (1 / 2 : ℂ) * 4) 1 2 (1 / 3) =
        lambdaSubCPow (4 : ℂ) 1 2 (1 / 2 + 1 / 3) ∧
      (lambdaDeriv (2 : ℂ))^[1] (fun t ↦ lambdaSubCPow t 1 2 (1 / 2)) 4 =
        lambdaSubCPow (4 : ℂ) 1 2 (1 / 2 + 1) / 3 ∧
      (lambdaDeriv (2 : ℂ))^[1] (fun t ↦ (lambdaSubCPow t 1 2 (1 / 2))⁻¹) 4 =
        (3 / 16) / lambdaSubCPow (4 : ℂ) 1 2 (1 / 2 + 1) := by
  have hlam : (1 : ℝ) < ‖(2 : ℂ)‖ := by norm_num
  have hinv : ‖(2 : ℂ)⁻¹‖ < 1 := by norm_num
  have h4_ne : lambdaSubInf (4 : ℂ) 1 2 ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hinv (by norm_num)
  have h8_ne : lambdaSubInf ((2 : ℂ) ^ 1 * 4) 1 2 ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hinv (by norm_num)
  have h16_ne : lambdaSubInf ((2 : ℂ) ^ 2 * 4) 1 2 ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hinv (by norm_num)
  have h_cpow_ne : ∀ r : ℝ, 0 ≤ r →
      lambdaSubInf ((2 : ℂ) ^ (r : ℂ) * 4) 1 2 ≠ 0 := by
    intro r hr
    refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hinv ?_
    have h2eq : (2 : ℂ) = ((2 : ℝ) : ℂ) := rfl
    have hnorm : ‖(2 : ℂ) ^ (r : ℂ) * 4‖ = (2 : ℝ) ^ r * 4 := by
      rw [h2eq, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
      norm_num
    have hge : (1 : ℝ) ≤ (2 : ℝ) ^ r := Real.one_le_rpow (by norm_num) hr
    rw [norm_div, norm_one, hnorm]
    exact div_lt_one (by positivity) |>.mpr (by linarith)
  have ha_ne : lambdaSubInf ((2 : ℂ) ^ (1 / 2 : ℂ) * 4) 1 2 ≠ 0 := by
    simpa using h_cpow_ne (1 / 2) (by norm_num)
  have ha1_ne : lambdaSubInf ((2 : ℂ) ^ (1 / 2 + (1 : ℕ) : ℂ) * 4) 1 2 ≠ 0 := by
    simpa using h_cpow_ne (1 / 2 + 1) (by norm_num)
  have hp41 : lambdaSubPow (4 : ℂ) 1 2 1 = 3 / 4 := by norm_num
  refine ⟨div_ne_zero h4_ne ha_ne, ?_, ?_, ?_, ?_⟩
  · rw [lambdaSubCPow_natCast hlam (by norm_num) 1 2 h16_ne,
      lambdaSubPow_succ, lambdaSubPow_one]
    norm_num
  · exact lambdaSubCPow_add 4 1 (by norm_num) (1 / 2) (1 / 3) ha_ne
  · rw [iterate_lambdaDeriv_lambdaSubCPow (1 / 2) 1 hlam (by norm_num) 1
      (by rw [hp41]; norm_num) ha1_ne, hp41]
    norm_num
  · rw [iterate_lambdaDeriv_inv_lambdaSubCPow (1 / 2) 1 hlam (by norm_num) 1 h4_ne h8_ne, hp41]
    norm_num
    ring

end Witnesses

end Papers.arxiv_2506_22976
