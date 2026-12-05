module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Partha Paul, Keshav Sinha, "Multiparty
   Authorization for Secure Data Storage in Cloud Environments using Improved Attribute-Based
   Encryption", arXiv:2512.23216, https://arxiv.org/abs/2512.23216. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.SecretSharing.Shamir
public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_2512_23216.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Parabolic Shamir Secret Sharing and 3-Point Lagrange Interpolation (Sections 3.3 & 3.4.3)

Formalization of Algorithm 2, Eqs. (9)–(15), Table 1, and Eqs. (25)–(29) of `arXiv:2512.23216`,
connecting the paper's degree-2 parabolic sharing polynomial `G(X) = a₀ + a₁ X + a₂ X²` over
`ZMod p` directly to `Cslib.Crypto.Protocols.SecretSharing.Shamir` (with `threshold = 2`, i.e.,
`T_s = 3`) and Mathlib's `Lagrange.basis` / `Lagrange.interpolate`.

## Main results

* **Parabolic polynomial bridge (Eqs. 10, 13)**: `parabolicPoly_eq_sharingPolynomial`,
  `parabolicScheme_share_eval`, `parabolicScheme_reconstruct_eq_secret`.
* **Explicit 3-point Lagrange interpolation (Eqs. 26–29)**: `lagrangeBasisThree_eq_mathlib`,
  `lagrangeInterpolateThree_eq_mathlib`, `lagrangeInterpolateThree_parabolicPoly`,
  `lagrangeInterpolateThree_eval_zero`.
* **Counterexample to Eq. (12)/(25) lower-bound typo (`0 < m ≤ k`)**:
  `lagrangeBasis_omitted_zero_counterexample`.
* **Worked Table 1 and Section 3.4.3 verification (Eqs. 14–15)**: `table1_values_rat`,
  `section343_reconstruction_rat`, `table1_shamir_zmod_6007`.
-/

public section

namespace Papers.arxiv_2512_23216

open Cslib.Crypto.Protocols.SecretSharing
open scoped Polynomial

/-! ### Section 3.3.1: Bridge to `Cslib.Crypto.Protocols.SecretSharing.Shamir` -/

private theorem tailPolynomial_two_eq {F : Type*} [Field F] (coeffs : Fin 2 → F) :
    Shamir.Polynomial.tailPolynomial 2 coeffs =
      Polynomial.C (coeffs 0) + Polynomial.C (coeffs 1) * Polynomial.X := by
  ext n
  have hdeg : (Shamir.Polynomial.tailPolynomial 2 coeffs).degree < (2 : WithBot ℕ) :=
    Shamir.Polynomial.tailPolynomial_degree_lt 2 coeffs
  match n with
  | 0 =>
    simpa [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X] using
      Shamir.Polynomial.tailPolynomial_coeff 2 coeffs 0
  | 1 =>
    simpa [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X] using
      Shamir.Polynomial.tailPolynomial_coeff 2 coeffs 1
  | k + 2 =>
    have hcoeff_zero : (Shamir.Polynomial.tailPolynomial 2 coeffs).coeff (k + 2) = 0 := by
      apply Polynomial.coeff_eq_zero_of_degree_lt
      exact lt_of_lt_of_le hdeg (by exact_mod_cast (by omega : 2 ≤ k + 2))
    simp [hcoeff_zero]

/-- The degree-2 parabola `a₀ + a₁ X + a₂ X²` (Eqs. 10, 13) coincides with `Cslib`'s
`Shamir.Polynomial.sharingPolynomial` for `threshold = 2` and tail vector `![a₁, a₂]`. -/
theorem parabolicPoly_eq_sharingPolynomial {F : Type*} [Field F] (a₀ a₁ a₂ : F) :
    parabolicPoly a₀ a₁ a₂ =
      Shamir.Polynomial.sharingPolynomial a₀
        (Shamir.Polynomial.tailPolynomial 2 ![a₁, a₂]) := by
  rw [parabolicPoly_eq, Shamir.Polynomial.sharingPolynomial, tailPolynomial_two_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Each user `i`'s share in `parabolicScheme` equals `G(i + 1)` for the parabola
`G(X) = a₀ + coeffs 0 · X + coeffs 1 · X²` over `ZMod p` (Algorithm 2, Eq. 10). -/
theorem parabolicScheme_share_eval {p : ℕ} [Fact p.Prime] (numUsers : ℕ)
    (hmin : 3 ≤ numUsers) (hlt : numUsers < p)
    (coeffs : Fin 2 → ZMod p)
    (secret : ZMod p) (i : Fin numUsers) :
    (parabolicScheme (p := p) numUsers hmin hlt).share coeffs secret i =
      (parabolicPoly secret (coeffs 0) (coeffs 1)).eval ((i.val + 1 : ℕ) : ZMod p) := by
  rw [parabolicScheme_share_eq]
  change (Shamir.Polynomial.sharingPolynomial secret
      (Shamir.Polynomial.tailPolynomial 2 coeffs)).eval
        ((parabolicShamirParams (p := p) numUsers hmin hlt).point i) = _
  rw [parabolicShamirParams_point]
  have hcoeffs : coeffs = ![coeffs 0, coeffs 1] := by
    ext j
    fin_cases j <;> rfl
  rw [parabolicPoly_eq_sharingPolynomial, ← hcoeffs]

/-- **Authorized 3-point reconstruction (Algorithm 2, Sections 3.3 & 3.4.3)**: any coalition `s`
of at least `3` distinct users reconstructs the secret key `a₀` from their parabolic shares. -/
theorem parabolicScheme_reconstruct_eq_secret {p : ℕ} [Fact p.Prime] (numUsers : ℕ)
    (hmin : 3 ≤ numUsers) (hlt : numUsers < p)
    (coeffs : Fin 2 → ZMod p)
    (secret : ZMod p) {s : Finset (Fin numUsers)} (hs : 3 ≤ s.card) :
    (parabolicScheme (p := p) numUsers hmin hlt).reconstruct s
        ((parabolicScheme (p := p) numUsers hmin hlt).view s coeffs secret) =
      secret :=
  (parabolicScheme (p := p) numUsers hmin hlt).reconstruct_view_eq_secret coeffs secret
    ((parabolicScheme_authorized_iff numUsers hmin hlt s).mpr hs)

/-! ### Section 3.4.3: Explicit 3-Point Lagrange Interpolation (Eqs. 26–29) -/

/-- The explicit 3-point Lagrange basis polynomials (Eqs. 26–28) agree identically with Mathlib's
`Lagrange.basis Finset.univ ![x₀, x₁, x₂]`. -/
theorem lagrangeBasisThree_eq_mathlib {F : Type*} [Field F] (x₀ x₁ x₂ : F) (j : Fin 3) :
    lagrangeBasisThree x₀ x₁ x₂ j =
      Lagrange.basis Finset.univ ![x₀, x₁, x₂] j := by
  have he0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have he1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have he2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  rw [Lagrange.basis]
  match j with
  | ⟨0, _⟩ =>
    change lagrangeBasisThree x₀ x₁ x₂ 0 =
      ∏ k ∈ (Finset.univ : Finset (Fin 3)).erase 0,
        Lagrange.basisDivisor (![x₀, x₁, x₂] 0) (![x₀, x₁, x₂] k)
    rw [lagrangeBasisThree_zero, he0, Finset.prod_pair (by decide)]
    simp only [Lagrange.basisDivisor, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Polynomial.C_mul]
    ring
  | ⟨1, _⟩ =>
    change lagrangeBasisThree x₀ x₁ x₂ 1 =
      ∏ k ∈ (Finset.univ : Finset (Fin 3)).erase 1,
        Lagrange.basisDivisor (![x₀, x₁, x₂] 1) (![x₀, x₁, x₂] k)
    rw [lagrangeBasisThree_one, he1, Finset.prod_pair (by decide)]
    simp only [Lagrange.basisDivisor, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Polynomial.C_mul]
    ring
  | ⟨2, _⟩ =>
    change lagrangeBasisThree x₀ x₁ x₂ 2 =
      ∏ k ∈ (Finset.univ : Finset (Fin 3)).erase 2,
        Lagrange.basisDivisor (![x₀, x₁, x₂] 2) (![x₀, x₁, x₂] k)
    rw [lagrangeBasisThree_two, he2, Finset.prod_pair (by decide)]
    simp only [Lagrange.basisDivisor, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Polynomial.C_mul]
    ring

/-- The explicit 3-point Lagrange interpolant (Eq. 29) agrees identically with Mathlib's
`Lagrange.interpolate Finset.univ ![x₀, x₁, x₂] ![y₀, y₁, y₂]`. -/
theorem lagrangeInterpolateThree_eq_mathlib {F : Type*} [Field F] (x₀ x₁ x₂ y₀ y₁ y₂ : F) :
    lagrangeInterpolateThree x₀ x₁ x₂ y₀ y₁ y₂ =
      Lagrange.interpolate Finset.univ ![x₀, x₁, x₂] ![y₀, y₁, y₂] := by
  rw [lagrangeInterpolateThree_eq, Lagrange.interpolate_apply, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, lagrangeBasisThree_eq_mathlib]

/-- **3-Point Parabolic Reconstruction (Section 3.4.3, Eqs. 26–29)**: given any three pairwise
distinct points `x₀, x₁, x₂ : F` and evaluations of `G(X) = a₀ + a₁ X + a₂ X²`, 3-point Lagrange
interpolation reconstructs the entire polynomial `G` exactly. -/
theorem lagrangeInterpolateThree_parabolicPoly {F : Type*} [Field F]
    {x₀ x₁ x₂ : F} (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂) (a₀ a₁ a₂ : F) :
    lagrangeInterpolateThree x₀ x₁ x₂
        ((parabolicPoly a₀ a₁ a₂).eval x₀)
        ((parabolicPoly a₀ a₁ a₂).eval x₁)
        ((parabolicPoly a₀ a₁ a₂).eval x₂) =
      parabolicPoly a₀ a₁ a₂ := by
  rw [lagrangeInterpolateThree_eq_mathlib]
  have hinj : Set.InjOn (![x₀, x₁, x₂] : Fin 3 → F) (Finset.univ : Finset (Fin 3)) := by
    intro i _ j _ hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact absurd hij h01
      | exact absurd hij h02
      | exact absurd hij h12
      | exact absurd hij.symm h01
      | exact absurd hij.symm h02
      | exact absurd hij.symm h12
  have hvals :
      (![(parabolicPoly a₀ a₁ a₂).eval x₀, (parabolicPoly a₀ a₁ a₂).eval x₁,
          (parabolicPoly a₀ a₁ a₂).eval x₂] : Fin 3 → F) =
        fun i : Fin 3 => (parabolicPoly a₀ a₁ a₂).eval (![x₀, x₁, x₂] i) := by
    ext i
    fin_cases i <;> rfl
  have hdeg : (parabolicPoly a₀ a₁ a₂).degree < (Finset.univ : Finset (Fin 3)).card := by
    rw [parabolicPoly_eq_sharingPolynomial, Finset.card_univ, Fintype.card_fin]
    exact Shamir.Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ a₀ 2 ![a₁, a₂]
  rw [hvals]
  exact (Lagrange.eq_interpolate hinj hdeg).symm

/-- **Secret-Key Recovery at `x = 0` (Section 3.4.3, Eq. 29)**: evaluating the 3-point Lagrange
interpolant at `0` recovers `a₀ = G(0)`. -/
theorem lagrangeInterpolateThree_eval_zero {F : Type*} [Field F]
    {x₀ x₁ x₂ : F} (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂) (a₀ a₁ a₂ : F) :
    (lagrangeInterpolateThree x₀ x₁ x₂
        ((parabolicPoly a₀ a₁ a₂).eval x₀)
        ((parabolicPoly a₀ a₁ a₂).eval x₁)
        ((parabolicPoly a₀ a₁ a₂).eval x₂)).eval 0 = a₀ := by
  rw [lagrangeInterpolateThree_parabolicPoly h01 h02 h12 a₀ a₁ a₂, parabolicPoly_eval]
  ring

/-- **Counterexample to the literal `0 < m ≤ k` lower bound in Eqs. (12) and (25)**
(`paper.md:188,315`): omitting the `m = 0` factor `(x - x₀)/(x_j - x₀)` from `l₁` and `l₂` on
Section 3.4.3's points `(2, 1942), (4, 3402), (5, 4414)` gives `l₁^bad(2) = (2 - 5)/(4 - 5) = 3 ≠ 0`
and evaluates the constant term to `12054 ≠ 1234`, whereas Eqs. (26)–(28) include `m = 0` and
recover `1234`. -/
theorem lagrangeBasis_omitted_zero_counterexample :
    let x₀ : ℚ := 2; let x₁ : ℚ := 4; let x₂ : ℚ := 5
    let y₀ : ℚ := 1942; let y₁ : ℚ := 3402; let y₂ : ℚ := 4414
    let l₀_bad (x : ℚ) := ((x - x₁) / (x₀ - x₁)) * ((x - x₂) / (x₀ - x₂))
    let l₁_bad (x : ℚ) := (x - x₂) / (x₁ - x₂)
    let l₂_bad (x : ℚ) := (x - x₁) / (x₂ - x₁)
    l₁_bad x₀ ≠ 0 ∧ y₀ * l₀_bad 0 + y₁ * l₁_bad 0 + y₂ * l₂_bad 0 ≠ 1234 := by
  norm_num

/-! ### Section 3.3.2 (Table 1) & Section 3.4.3: Worked Parabolic Example -/

/-- Verification of all six participant points in Table 1 (`paper.md:217-232`) for the worked
parabola `F(X) = 94 X² + 166 X + 1234` (Eqs. 14–15). -/
theorem table1_values_rat :
    (table1Poly (F := ℚ)).eval 1 = 1494 ∧
    (table1Poly (F := ℚ)).eval 2 = 1942 ∧
    (table1Poly (F := ℚ)).eval 3 = 2578 ∧
    (table1Poly (F := ℚ)).eval 4 = 3402 ∧
    (table1Poly (F := ℚ)).eval 5 = 4414 ∧
    (table1Poly (F := ℚ)).eval 6 = 5614 := by
  simp only [table1Poly_eval]
  norm_num

/-- Verification of Section 3.4.3 (`paper.md:312-332`): Lagrange interpolation from the
Organization Server point `(2, 1942)`, Owner point `(4, 3402)`, and Receiver point `(5, 4414)`
recovers `F(X) = 94 X² + 166 X + 1234` and the secret key `a₀ = 1234`. -/
theorem section343_reconstruction_rat :
    lagrangeInterpolateThree (2 : ℚ) 4 5 1942 3402 4414 = table1Poly ∧
      (lagrangeInterpolateThree (2 : ℚ) 4 5 1942 3402 4414).eval 0 = 1234 := by
  have h1942 : (table1Poly (F := ℚ)).eval 2 = 1942 := table1_values_rat.2.1
  have h3402 : (table1Poly (F := ℚ)).eval 4 = 3402 := table1_values_rat.2.2.2.1
  have h4414 : (table1Poly (F := ℚ)).eval 5 = 4414 := table1_values_rat.2.2.2.2.1
  rw [← h1942, ← h3402, ← h4414, table1Poly_eq]
  exact ⟨lagrangeInterpolateThree_parabolicPoly (by norm_num) (by norm_num) (by norm_num)
      1234 166 94,
    lagrangeInterpolateThree_eval_zero (by norm_num) (by norm_num) (by norm_num)
      1234 166 94⟩

/-- Primality fact for `6007`, a prime strictly larger than all Table 1 evaluations. -/
theorem prime_6007 : Nat.Prime 6007 := by
  norm_num

/-- Verification of the Table 1 & Section 3.4.3 worked example inside the finite-field
`Cslib` Shamir scheme `parabolicScheme` over `ZMod 6007` (`6007` prime, `6 < 6007`): all six
shares match Table 1 modulo `6007`, and the coalition `{D₁, D₃, D₄}` (points `2, 4, 5`)
reconstructs the secret `1234 : ZMod 6007`. -/
theorem table1_shamir_zmod_6007 :
    have : Fact (Nat.Prime 6007) := ⟨prime_6007⟩
    let sch := parabolicScheme (p := 6007) 6 (by decide) (by decide)
    let coeffs : Fin 2 → ZMod 6007 := ![(166 : ZMod 6007), (94 : ZMod 6007)]
    let authSet : Finset (Fin 6) := {1, 3, 4}
    sch.share coeffs 1234 0 = 1494 ∧
    sch.share coeffs 1234 1 = 1942 ∧
    sch.share coeffs 1234 2 = 2578 ∧
    sch.share coeffs 1234 3 = 3402 ∧
    sch.share coeffs 1234 4 = 4414 ∧
    sch.share coeffs 1234 5 = 5614 ∧
    sch.reconstruct authSet (sch.view authSet coeffs 1234) = 1234 := by
  have : Fact (Nat.Prime 6007) := ⟨prime_6007⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [parabolicScheme_share_eval]; simp [parabolicPoly_eval]; norm_num
  · rw [parabolicScheme_share_eval]; simp [parabolicPoly_eval]; norm_num
  · rw [parabolicScheme_share_eval]; simp [parabolicPoly_eval]; norm_num
  · rw [parabolicScheme_share_eval]; simp [parabolicPoly_eval]; norm_num
  · rw [parabolicScheme_share_eval]; simp [parabolicPoly_eval]; norm_num
  · rw [parabolicScheme_share_eval]; simp [parabolicPoly_eval]; norm_num
  · exact parabolicScheme_reconstruct_eq_secret (p := 6007) 6 (by decide) (by decide)
      ![(166 : ZMod 6007), (94 : ZMod 6007)] 1234 (s := {1, 3, 4}) (by decide)

end Papers.arxiv_2512_23216
