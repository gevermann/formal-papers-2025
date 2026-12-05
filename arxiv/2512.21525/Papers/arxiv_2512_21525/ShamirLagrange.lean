module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keshav Sinha, Sumitra, Richa Kumari,
   Akashdeep Bhardwaj, Shawon Rahman, "Enhancing Distributed Authorization With Lagrange
   Interpolation And Attribute-Based Encryption", arXiv:2512.21525,
   https://arxiv.org/abs/2512.21525, DOI: https://doi.org/10.5121/ijcnc.2025.17608. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.SecretSharing.Shamir
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Shamir
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shamir Secret Sharing and Parabolic Lagrange Interpolation

This module formalizes Sections 3.3, 3.3.1, 3.3.2, and 3.4 (Algorithm 1, Eqs. 8–20, and Table 1)
of *Enhancing Distributed Authorization With Lagrange Interpolation And Attribute-Based Encryption*
(`arXiv:2512.21525`, `paper.md`):

- **Shamir `(k, n)` threshold secret sharing over `ZMod p`** (Section 3.3.1, Algorithm 1,
  `paper.md:144-183`) built directly on `Cslib.Crypto.Protocols.SecretSharing.Shamir` and
  `CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Shamir`, with evaluation points
  `X = 1, 2, ..., n ∈ (ZMod p)ˣ` (excluding `0` so `G(0) = a₀` remains secret).
- **Degree-`(k + 1)` non-uniqueness note** (`shamir_degree_k_plus_one_nonunique`): demonstrates why
  Eq. 8's printed term `x^{k+1}` (`paper.md:149`) must be `x^{k-1}` for `k` shares to determine
  the secret uniquely.
- **General 3-point quadratic Lagrange interpolation**
  (Eqs. 9, 12, 16–20, `paper.md:155,189,228-256`) bridged directly to
  `Mathlib.LinearAlgebra.Lagrange.basis` and `Lagrange.interpolate`, proving exact reconstruction
  of every parabolic polynomial `a₀ + a₁ X + a₂ X²` from any 3 distinct points.
- **Table 1 and Section 3.4 worked example** (`F(X) = 94 X² + 166 X + 1234`, `paper.md:195-263`):
  verifies all 6 share rows in Table 1, computes the exact Lagrange basis polynomials at
  `(2, 4, 5)`, verifies reconstruction of `F(X)` and secret `1234`, and exhibits the sign error
  in the printed `l₀(x) = (-x² - 9x - 20) / 6` at `paper.md:241,255`.
-/

public section

namespace Papers.arxiv_2512_21525

open Cslib.Crypto.Protocols.SecretSharing
open scoped Polynomial

/-! ## 1. Shamir `(k, n)` Threshold Scheme over `ZMod p` (Section 3.3.1, Algorithm 1) -/

/-- Evaluation point `i ↦ (i.1 + 1 : ZMod p)` for participant `i : Fin n`, matching Algorithm 1
where shares are evaluated at `X = 1, 2, ..., n` rather than `0` (`paper.md:167,170`). -/
def shamirPoint (p n : ℕ) (i : Fin n) : ZMod p :=
  ((i.1 + 1 : ℕ) : ZMod p)

/-- Explicit cast formula for `shamirPoint`. -/
theorem shamirPoint_eq (p n : ℕ) (i : Fin n) : shamirPoint p n i = ((i.1 + 1 : ℕ) : ZMod p) := by
  rfl

/-- Canonical `Cslib` Shamir parameters over `ZMod p` (`p` prime, `1 ≤ k ≤ n < p`) with threshold
parameter `k - 1` (so coalitions of size `≥ k` are authorized) and distinct nonzero points
`1, 2, ..., n ∈ ZMod p` (Section 3.3.1, Algorithm 1). -/
@[expose]
def shamirParams (p k n : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkn : k ≤ n) (hnp : n < p) :
    Shamir.Params (ZMod p) (Fin n) where
  threshold := k - 1
  threshold_lt_card := by
    rw [Fintype.card_fin]
    omega
  point := shamirPoint p n
  point_injective := by
    intro i j hij
    have hi : i.1 + 1 < p := by omega
    have hj : j.1 + 1 < p := by omega
    have hval := congrArg ZMod.val hij
    simp only [shamirPoint, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval
    exact Fin.ext (by omega)
  point_nonzero := by
    intro i h0
    have hi : i.1 + 1 < p := by omega
    have hval := congrArg ZMod.val h0
    simp only [shamirPoint, ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hi] at hval
    omega

/-- The `threshold` field of `shamirParams p k n` is `k - 1`. -/
@[simp]
theorem shamirParams_threshold (p k n : ℕ) [Fact p.Prime]
    (hk : 1 ≤ k) (hkn : k ≤ n) (hnp : n < p) :
    (shamirParams p k n hk hkn hnp).threshold = k - 1 := by
  rfl

/-- The evaluation point of participant `i : Fin n` in `shamirParams p k n` is `(i.1 + 1 : ZMod p)`.
-/
@[simp]
theorem shamirParams_point (p k n : ℕ) [Fact p.Prime]
    (hk : 1 ≤ k) (hkn : k ≤ n) (hnp : n < p) (i : Fin n) :
    (shamirParams p k n hk hkn hnp).point i = ((i.1 + 1 : ℕ) : ZMod p) := by
  rfl

/-- A coalition `s : Finset (Fin n)` is authorized in `shamirParams p k n` iff `k ≤ s.card`. -/
theorem shamirParams_authorized_iff (p k n : ℕ) [Fact p.Prime]
    (hk : 1 ≤ k) (hkn : k ≤ n) (hnp : n < p) (s : Finset (Fin n)) :
    Shamir.authorized (shamirParams p k n hk hkn hnp) s ↔ k ≤ s.card := by
  change (k - 1) + 1 ≤ s.card ↔ k ≤ s.card
  omega

/-- Canonical finite-field Shamir `SecretSharing.Scheme` over `ZMod p` for `(k, n)` threshold
sharing (`Cslib.Crypto.Protocols.SecretSharing.Shamir.scheme`). -/
noncomputable def shamirScheme (p k n : ℕ) [Fact p.Prime]
    (hk : 1 ≤ k) (hkn : k ≤ n) (hnp : n < p) :
    Scheme (ZMod p) (Shamir.Randomness (shamirParams p k n hk hkn hnp))
      (Fin n) (ZMod p) :=
  Shamir.scheme (shamirParams p k n hk hkn hnp)

/-- Canonical `CslibFrontier` `AccessScheme` for uniform `(k, n)` Shamir sharing over `ZMod p`. -/
noncomputable def shamirAccessScheme (p k n : ℕ) [Fact p.Prime]
    (hk : 1 ≤ k) (hkn : k ≤ n) (hnp : n < p) :
    AccessScheme (ZMod p) (Shamir.Randomness (shamirParams p k n hk hkn hnp))
      (Fin n) (fun _ => ZMod p) :=
  shamirUniformAccessScheme (shamirParams p k n hk hkn hnp)

/-- `shamirAccessScheme` coincides with `shamirUniformAccessScheme` on `shamirParams`. -/
theorem shamirAccessScheme_eq_uniform (p k n : ℕ) [Fact p.Prime]
    (hk : 1 ≤ k) (hkn : k ≤ n) (hnp : n < p) :
    shamirAccessScheme p k n hk hkn hnp =
      shamirUniformAccessScheme (shamirParams p k n hk hkn hnp) := by
  rfl

/-- Any coalition of at least `k` participants deterministically reconstructs the secret key `a₀`
via Lagrange interpolation (Section 3.3.1, `paper.md:146-183`). -/
theorem shamir_reconstruct_of_card_ge (p k n : ℕ) [Fact p.Prime]
    (hk : 1 ≤ k) (hkn : k ≤ n) (hnp : n < p)
    (coeffs : Shamir.Randomness (shamirParams p k n hk hkn hnp))
    (secret : ZMod p) {s : Finset (Fin n)} (hs : k ≤ s.card) :
    Shamir.reconstruct (shamirParams p k n hk hkn hnp) s
      (fun i : s => Shamir.share (shamirParams p k n hk hkn hnp) coeffs secret i.1) = secret := by
  have hauth : (shamirScheme p k n hk hkn hnp).authorized s :=
    (shamirParams_authorized_iff p k n hk hkn hnp s).mpr hs
  exact Shamir.reconstruct_view_eq_secret (shamirParams p k n hk hkn hnp)
    (Shamir.uniformTailSampler _) coeffs secret hauth

/-- **Eq. 8 degree discrepancy (`paper.md:149`)**: if sharing polynomials are permitted to have
degree `≤ k + 1` (or even `≤ k`) rather than `≤ k - 1`, then for any `k` nonzero evaluation points
`x : Fin k → F` and any two distinct secrets `a₀ ≠ a₀'`, there exist polynomials `P₁, P₂` of
degree `≤ k` (hence `≤ k + 1`) that agree on all `k` shares while hiding different secrets
`P₁(0) = a₀ ≠ a₀' = P₂(0)`. -/
theorem shamir_degree_k_plus_one_nonunique {F : Type*} [Field F] {k : ℕ}
    (x : Fin k → F) (hx : ∀ i : Fin k, x i ≠ 0) (a₀ a₀' : F) :
    ∃ P₁ P₂ : F[X], P₁.natDegree ≤ k + 1 ∧ P₂.natDegree ≤ k + 1 ∧
      P₁.eval 0 = a₀ ∧ P₂.eval 0 = a₀' ∧ ∀ i : Fin k, P₁.eval (x i) = P₂.eval (x i) := by
  let q : F[X] := ∏ i : Fin k, (Polynomial.X - Polynomial.C (x i))
  have hq0 : q.eval 0 ≠ 0 := by
    simp only [q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      zero_sub]
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact neg_ne_zero.mpr (hx i)
  have hq_deg : q.natDegree ≤ k := by
    calc
      q.natDegree ≤ ∑ i : Fin k, (Polynomial.X - Polynomial.C (x i)).natDegree :=
        Polynomial.natDegree_prod_le Finset.univ
          (fun i : Fin k => Polynomial.X - Polynomial.C (x i))
      _ = ∑ _i : Fin k, 1 := Finset.sum_congr rfl fun i _ => Polynomial.natDegree_X_sub_C (x i)
      _ = k := by simp
  let c : F := (a₀' - a₀) / q.eval 0
  refine ⟨Polynomial.C a₀, Polynomial.C a₀ + Polynomial.C c * q, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · refine (Polynomial.natDegree_add_le _ _).trans ?_
    rw [Polynomial.natDegree_C, max_le_iff]
    refine ⟨Nat.zero_le _, ?_⟩
    exact (Polynomial.natDegree_C_mul_le c q).trans (hq_deg.trans (Nat.le_succ k))
  · simp
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, c]
    rw [div_mul_cancel₀ _ hq0]
    ring
  · intro i
    have hqi : q.eval (x i) = 0 := by
      simp only [q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (x i))
    simp [hqi]

/-! ## 2. Parabolic Polynomial and General 3-Point Lagrange Interpolation (Eqs. 9, 12, 16–20) -/

/-- Parabolic (degree-2) key-sharing polynomial `F(X) = a₀ + a₁ X + a₂ X²`
(Section 3.3.1 Eq. 9 and Section 3.3.2 Eq. 12, `paper.md:155,189`). -/
noncomputable def parabolicPoly {F : Type*} [CommRing F] (a₀ a₁ a₂ : F) : F[X] :=
  Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₂ * Polynomial.X ^ 2

/-- Evaluation of `parabolicPoly a₀ a₁ a₂` at `x`. -/
@[simp]
theorem parabolicPoly_eval {F : Type*} [CommRing F] (a₀ a₁ a₂ x : F) :
    (parabolicPoly a₀ a₁ a₂).eval x = a₀ + a₁ * x + a₂ * x ^ 2 := by
  simp [parabolicPoly]

/-- Evaluating `parabolicPoly a₀ a₁ a₂` at `0` recovers the secret key `a₀`. -/
theorem parabolicPoly_eval_zero {F : Type*} [CommRing F] (a₀ a₁ a₂ : F) :
    (parabolicPoly a₀ a₁ a₂).eval 0 = a₀ := by
  simp [parabolicPoly]

/-- `parabolicPoly a₀ a₁ a₂` coincides with `Cslib`'s `Shamir.Polynomial.sharingPolynomial` for
threshold parameter `2` (`k = 3`) and tail coefficients `![a₁, a₂]`. -/
theorem parabolicPoly_eq_sharingPolynomial {F : Type*} [Field F] (a₀ a₁ a₂ : F) :
    parabolicPoly a₀ a₁ a₂ =
      Shamir.Polynomial.sharingPolynomial a₀
        (Shamir.Polynomial.tailPolynomial 2 ![a₁, a₂]) := by
  ext d
  have hdeg : (Shamir.Polynomial.tailPolynomial 2 ![a₁, a₂]).degree < 2 :=
    Shamir.Polynomial.tailPolynomial_degree_lt 2 ![a₁, a₂]
  have h0 : (Shamir.Polynomial.tailPolynomial 2 ![a₁, a₂]).coeff 0 = a₁ := by
    simpa using Shamir.Polynomial.tailPolynomial_coeff 2 ![a₁, a₂] ⟨0, by decide⟩
  have h1 : (Shamir.Polynomial.tailPolynomial 2 ![a₁, a₂]).coeff 1 = a₂ := by
    simpa using Shamir.Polynomial.tailPolynomial_coeff 2 ![a₁, a₂] ⟨1, by decide⟩
  match d with
  | 0 =>
    simp [parabolicPoly, Shamir.Polynomial.sharingPolynomial]
  | 1 =>
    simp [parabolicPoly, Shamir.Polynomial.sharingPolynomial, h0]
  | 2 =>
    simp [parabolicPoly, Shamir.Polynomial.sharingPolynomial, h1]
  | d + 3 =>
    have hcoeff_zero : (Shamir.Polynomial.tailPolynomial 2 ![a₁, a₂]).coeff (d + 2) = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hdeg (by exact_mod_cast Nat.le_add_left 2 d))
    simp [parabolicPoly, Shamir.Polynomial.sharingPolynomial, hcoeff_zero]

/-- For `(3, n)` Shamir parameters (`k = 3`, `threshold = 2`), the share of participant `i` under
tail coefficients `![a₁, a₂]` equals `(parabolicPoly a₀ a₁ a₂).eval (shamirPoint p n i)`. -/
theorem shamir_share_parabolic_eq (p n : ℕ) [Fact p.Prime] (hn3 : 3 ≤ n) (hnp : n < p)
    (a₀ a₁ a₂ : ZMod p) (i : Fin n) :
    Shamir.share (shamirParams p 3 n (by omega) hn3 hnp) ![a₁, a₂] a₀ i =
      (parabolicPoly a₀ a₁ a₂).eval (shamirPoint p n i) := by
  change (Shamir.Polynomial.sharingPolynomial a₀
    (Shamir.Polynomial.tailPolynomial 2 ![a₁, a₂])).eval (shamirPoint p n i) = _
  rw [← parabolicPoly_eq_sharingPolynomial]

/-- First quadratic Lagrange basis polynomial `l₀(x) = ((x - x₁)/(x₀ - x₁)) * ((x - x₂)/(x₀ - x₂))`
(Section 3.4, Eq. 17, `paper.md:234`). -/
noncomputable def quadLagrangeBasis0 {F : Type*} [Field F] (x₀ x₁ x₂ : F) : F[X] :=
  Polynomial.C ((x₀ - x₁)⁻¹ * (x₀ - x₂)⁻¹) *
    ((Polynomial.X - Polynomial.C x₁) * (Polynomial.X - Polynomial.C x₂))

/-- Second quadratic Lagrange basis polynomial `l₁(x) = ((x - x₀)/(x₁ - x₀)) * ((x - x₂)/(x₁ - x₂))`
(Section 3.4, Eq. 18, `paper.md:235`). -/
noncomputable def quadLagrangeBasis1 {F : Type*} [Field F] (x₀ x₁ x₂ : F) : F[X] :=
  Polynomial.C ((x₁ - x₀)⁻¹ * (x₁ - x₂)⁻¹) *
    ((Polynomial.X - Polynomial.C x₀) * (Polynomial.X - Polynomial.C x₂))

/-- Third quadratic Lagrange basis polynomial `l₂(x) = ((x - x₀)/(x₂ - x₀)) * ((x - x₁)/(x₂ - x₁))`
(Section 3.4, Eq. 19, `paper.md:236`). -/
noncomputable def quadLagrangeBasis2 {F : Type*} [Field F] (x₀ x₁ x₂ : F) : F[X] :=
  Polynomial.C ((x₂ - x₀)⁻¹ * (x₂ - x₁)⁻¹) *
    ((Polynomial.X - Polynomial.C x₀) * (Polynomial.X - Polynomial.C x₁))

/-- 3-point Lagrange interpolation polynomial `y₀ l₀(x) + y₁ l₁(x) + y₂ l₂(x)`
(Section 3.4, Eq. 20, `paper.md:254`). -/
noncomputable def quadLagrangeInterpolate {F : Type*} [Field F]
    (x₀ x₁ x₂ y₀ y₁ y₂ : F) : F[X] :=
  Polynomial.C y₀ * quadLagrangeBasis0 x₀ x₁ x₂ +
    Polynomial.C y₁ * quadLagrangeBasis1 x₀ x₁ x₂ +
    Polynomial.C y₂ * quadLagrangeBasis2 x₀ x₁ x₂

/-- Bridge to `Mathlib.LinearAlgebra.Lagrange.basis`: for three nodes `x₀, x₁, x₂`, the explicit
basis polynomials `quadLagrangeBasis0`, `quadLagrangeBasis1`, `quadLagrangeBasis2` (Eqs. 17–19)
coincide with `Lagrange.basis Finset.univ ![x₀, x₁, x₂]` at indices `0, 1, 2`. -/
theorem quadLagrangeBasis_eq_mathlib_basis {F : Type*} [Field F] (x₀ x₁ x₂ : F) :
    quadLagrangeBasis0 x₀ x₁ x₂ = Lagrange.basis Finset.univ ![x₀, x₁, x₂] 0 ∧
      quadLagrangeBasis1 x₀ x₁ x₂ = Lagrange.basis Finset.univ ![x₀, x₁, x₂] 1 ∧
      quadLagrangeBasis2 x₀ x₁ x₂ = Lagrange.basis Finset.univ ![x₀, x₁, x₂] 2 := by
  have h0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have h1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
  have h2 : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
  refine ⟨?_, ?_, ?_⟩
  · simp only [quadLagrangeBasis0, Lagrange.basis, Lagrange.basisDivisor, h0]
    rw [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, map_mul]
    ring
  · simp only [quadLagrangeBasis1, Lagrange.basis, Lagrange.basisDivisor, h1]
    rw [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, map_mul]
    ring
  · simp only [quadLagrangeBasis2, Lagrange.basis, Lagrange.basisDivisor, h2]
    rw [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, map_mul]
    ring

/-- `quadLagrangeInterpolate` coincides with `Mathlib.LinearAlgebra.Lagrange.interpolate` on
`Fin 3`. -/
theorem quadLagrangeInterpolate_eq_mathlib {F : Type*} [Field F]
    (x₀ x₁ x₂ y₀ y₁ y₂ : F) :
    quadLagrangeInterpolate x₀ x₁ x₂ y₀ y₁ y₂ =
      Lagrange.interpolate Finset.univ ![x₀, x₁, x₂] ![y₀, y₁, y₂] := by
  obtain ⟨hb0, hb1, hb2⟩ := quadLagrangeBasis_eq_mathlib_basis x₀ x₁ x₂
  simp only [quadLagrangeInterpolate, hb0, hb1, hb2, Lagrange.interpolate_apply, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]

/-- **General Parabolic Key Reconstruction (Section 3.4, Eq. 20)**:
for any field `F`, any quadratic polynomial `P(X) = a₀ + a₁ X + a₂ X²`, and any three pairwise
distinct points `x₀, x₁, x₂ : F`, 3-point Lagrange interpolation recovers `P` identically and
evaluating at `0` yields the secret key `a₀`. -/
theorem parabolicPoly_reconstruct_eq {F : Type*} [Field F] (a₀ a₁ a₂ : F)
    {x₀ x₁ x₂ : F} (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂) :
    quadLagrangeInterpolate x₀ x₁ x₂
        ((parabolicPoly a₀ a₁ a₂).eval x₀)
        ((parabolicPoly a₀ a₁ a₂).eval x₁)
        ((parabolicPoly a₀ a₁ a₂).eval x₂) = parabolicPoly a₀ a₁ a₂ ∧
      (quadLagrangeInterpolate x₀ x₁ x₂
        ((parabolicPoly a₀ a₁ a₂).eval x₀)
        ((parabolicPoly a₀ a₁ a₂).eval x₁)
        ((parabolicPoly a₀ a₁ a₂).eval x₂)).eval 0 = a₀ := by
  have hvs : Set.InjOn ![x₀, x₁, x₂] (Finset.univ : Finset (Fin 3)) := by
    intro i _ j _ hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hdeg : (parabolicPoly a₀ a₁ a₂).degree < (Finset.univ : Finset (Fin 3)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hnat : (parabolicPoly a₀ a₁ a₂).natDegree ≤ 2 := by
      unfold parabolicPoly
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      rw [max_le_iff]
      refine ⟨(Polynomial.natDegree_add_le _ _).trans ?_, ?_⟩
      · rw [Polynomial.natDegree_C, max_le_iff]
        exact ⟨Nat.zero_le 2,
          (Polynomial.natDegree_C_mul_le a₁ Polynomial.X).trans (by simp)⟩
      · exact (Polynomial.natDegree_C_mul_le a₂ (Polynomial.X ^ 2)).trans (by simp)
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hnat)
  have hinterp : parabolicPoly a₀ a₁ a₂ =
      Lagrange.interpolate Finset.univ ![x₀, x₁, x₂]
        (fun i => (parabolicPoly a₀ a₁ a₂).eval (![x₀, x₁, x₂] i)) :=
    Lagrange.eq_interpolate hvs hdeg
  have hfun : (fun i : Fin 3 => (parabolicPoly a₀ a₁ a₂).eval (![x₀, x₁, x₂] i)) =
      ![(parabolicPoly a₀ a₁ a₂).eval x₀, (parabolicPoly a₀ a₁ a₂).eval x₁,
        (parabolicPoly a₀ a₁ a₂).eval x₂] := by
    ext i
    fin_cases i <;> rfl
  have hmain : quadLagrangeInterpolate x₀ x₁ x₂
      ((parabolicPoly a₀ a₁ a₂).eval x₀)
      ((parabolicPoly a₀ a₁ a₂).eval x₁)
      ((parabolicPoly a₀ a₁ a₂).eval x₂) = parabolicPoly a₀ a₁ a₂ := by
    rw [quadLagrangeInterpolate_eq_mathlib, ← hfun, ← hinterp]
  exact ⟨hmain, by rw [hmain, parabolicPoly_eval_zero]⟩

/-! ## 3. Worked Example, Table 1, and Printed Sign-Error Witness (Sections 3.3.2 & 3.4) -/

/-- The paper's worked parabolic polynomial `F(X) = 94 X² + 166 X + 1234` over `ℚ`
(Section 3.3.2, Eq. 13, `paper.md:195`). -/
noncomputable def exampleParabolicPoly : ℚ[X] :=
  parabolicPoly 1234 166 94

/-- `exampleParabolicPoly` equals `parabolicPoly 1234 166 94`. -/
theorem exampleParabolicPoly_eq : exampleParabolicPoly = parabolicPoly (1234 : ℚ) 166 94 := by
  rfl

/-- **Table 1 verification (`paper.md:209-220`)**: evaluating `F(X) = 94 X² + 166 X + 1234` at
`X = 1, 2, 3, 4, 5, 6` produces the exact 6 participant points
`(1, 1494), (2, 1942), (3, 2578), (4, 3402), (5, 4414), (6, 5614)`. -/
theorem table1_evaluations :
    exampleParabolicPoly.eval 1 = 1494 ∧
      exampleParabolicPoly.eval 2 = 1942 ∧
      exampleParabolicPoly.eval 3 = 2578 ∧
      exampleParabolicPoly.eval 4 = 3402 ∧
      exampleParabolicPoly.eval 5 = 4414 ∧
      exampleParabolicPoly.eval 6 = 5614 := by
  simp only [exampleParabolicPoly, parabolicPoly_eval]
  norm_num

/-- **Exact Lagrange basis polynomials at `(2, 4, 5)` (Section 3.4, `paper.md:239-250`)**:
- `l₀(x) = (x² - 9x + 20) / 6` (correcting the printed sign error in `paper.md:241`),
- `l₁(x) = -x²/2 + 7x/2 - 5` (matching `paper.md:245`),
- `l₂(x) = x²/3 - 2x + 8/3` (matching `paper.md:249`). -/
theorem example_lagrange_basis_eq :
    quadLagrangeBasis0 (2 : ℚ) 4 5 =
        Polynomial.C (1 / 6 : ℚ) * (Polynomial.X ^ 2 - Polynomial.C 9 * Polynomial.X +
          Polynomial.C 20) ∧
      quadLagrangeBasis1 (2 : ℚ) 4 5 =
        Polynomial.C (-1 / 2 : ℚ) * Polynomial.X ^ 2 + Polynomial.C (7 / 2 : ℚ) * Polynomial.X -
          Polynomial.C 5 ∧
      quadLagrangeBasis2 (2 : ℚ) 4 5 =
        Polynomial.C (1 / 3 : ℚ) * Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X +
          Polynomial.C (8 / 3 : ℚ) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Polynomial.funext
    intro x
    simp only [quadLagrangeBasis0, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    ring
  · apply Polynomial.funext
    intro x
    simp only [quadLagrangeBasis1, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    ring
  · apply Polynomial.funext
    intro x
    simp only [quadLagrangeBasis2, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    ring

/-- **Section 3.4 Key Reconstruction Verification (`paper.md:251-263`)**:
interpolating the three shares `(2, 1942)` (Organization Server), `(4, 3402)` (Owner), and
`(5, 4414)` (Receiver) via `quadLagrangeInterpolate` recovers `F(X) = 94 X² + 166 X + 1234` and
the secret key `F(0) = 1234`. -/
theorem example_reconstruction_eq :
    quadLagrangeInterpolate (2 : ℚ) 4 5 1942 3402 4414 = exampleParabolicPoly ∧
      (quadLagrangeInterpolate (2 : ℚ) 4 5 1942 3402 4414).eval 0 = 1234 := by
  have ht := table1_evaluations
  have hrec := parabolicPoly_reconstruct_eq (F := ℚ) 1234 166 94
    (x₀ := 2) (x₁ := 4) (x₂ := 5) (by norm_num) (by norm_num) (by norm_num)
  change quadLagrangeInterpolate (2 : ℚ) 4 5 1942 3402 4414 = parabolicPoly 1234 166 94 ∧ _
  rw [← ht.2.1, ← ht.2.2.2.1, ← ht.2.2.2.2.1]
  exact hrec

/-- The literal printed expression `(-x² - 9x - 20) / 6` for `l₀(x)` in Section 3.4
(`paper.md:241,255`). -/
noncomputable def printedExampleL0 : ℚ[X] :=
  Polynomial.C (1 / 6 : ℚ) * (-(Polynomial.X ^ 2) - Polynomial.C 9 * Polynomial.X - Polynomial.C 20)

/-- **Formalization-note witness for the printed sign error in `l₀(x)` (`paper.md:241,255`)**:
the printed polynomial `(-x² - 9x - 20) / 6` evaluates to `-7 ≠ 1` at `x₀ = 2`, differs from the
true Lagrange basis polynomial `quadLagrangeBasis0 2 4 5`, and when substituted into `paper.md:255`
gives constant term `-35138 / 3 ≠ 1234`. -/
theorem printed_l0_sign_error :
    printedExampleL0.eval 2 = -7 ∧
      printedExampleL0 ≠ quadLagrangeBasis0 (2 : ℚ) 4 5 ∧
      (Polynomial.C (1942 : ℚ) * printedExampleL0 +
        Polynomial.C 3402 * quadLagrangeBasis1 (2 : ℚ) 4 5 +
        Polynomial.C 4414 * quadLagrangeBasis2 (2 : ℚ) 4 5).eval 0 = -35138 / 3 := by
  have hev : printedExampleL0.eval 2 = -7 := by
    simp only [printedExampleL0, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_neg,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    norm_num
  have htrue : (quadLagrangeBasis0 (2 : ℚ) 4 5).eval 2 = 1 := by
    simp only [quadLagrangeBasis0, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    norm_num
  have hne : printedExampleL0 ≠ quadLagrangeBasis0 (2 : ℚ) 4 5 := by
    intro h
    have := congrArg (Polynomial.eval 2) h
    rw [hev, htrue] at this
    norm_num at this
  have hconst : (Polynomial.C (1942 : ℚ) * printedExampleL0 +
      Polynomial.C 3402 * quadLagrangeBasis1 (2 : ℚ) 4 5 +
      Polynomial.C 4414 * quadLagrangeBasis2 (2 : ℚ) 4 5).eval 0 = -35138 / 3 := by
    simp only [printedExampleL0, quadLagrangeBasis1, quadLagrangeBasis2,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_neg,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    norm_num
  exact ⟨hev, hne, hconst⟩

end Papers.arxiv_2512_21525
