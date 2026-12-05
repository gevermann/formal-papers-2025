module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadja Willenborg,
   "Block components of generalized quaternion group codes",
   arXiv:2501.01502 (v1), https://arxiv.org/abs/2501.01502. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

import Mathlib.FieldTheory.Separable

/-!
# Foundational Polynomial and Cyclic Idempotent Definitions (`arXiv:2501.01502v1`)

This module formalizes the foundational polynomial, reciprocal, and cyclic-quotient idempotent
definitions from Section 1 of Nadja Willenborg, *"Block components of generalized quaternion group
codes"* (`arXiv:2501.01502v1`):

1. **Parity counts `delta` and `mu`**: $\delta(n) \in \{1, 2\}$ and $\mu(n) \in \{1, 0\}$
   counting the linear self-reciprocal factors $X \mp 1$ of $X^n - 1$ and $X^n + 1$.
2. **Reciprocal polynomials and self-reciprocity**: `Papers.arxiv_2501_01502.reciprocal`
   ($g^*(x) = g(0)^{-1} x^{\deg g} g(x^{-1})$) and `Papers.arxiv_2501_01502.IsSelfReciprocal`
   ($g^* = g$), including involutivity, multiplicativity, root inversion, even degree of
   non-linear self-reciprocal irreducibles, and quadratic index
   $[F(\alpha) : F(\alpha + \alpha^{-1})] = 2$.
3. **Cyclic quotient algebra and generating idempotents**:
   `Papers.arxiv_2501_01502.CyclicQuotAlgebra` ($\mathbb{F}_q[x]/(x^m - 1)$) and
   `Papers.arxiv_2501_01502.genIdem`
   ($e_g(x) = \frac{x g'(x)}{m} \cdot \frac{x^m - 1}{g(x)} \bmod (x^m - 1)$), proving idempotence,
   ideal generation, multiplicativity-to-sum additivity, orthogonality, partition of unity, root
   evaluation, and reciprocal conjugation.

## Main declarations

- `Papers.arxiv_2501_01502.delta`, `Papers.arxiv_2501_01502.mu`.
- `Papers.arxiv_2501_01502.reciprocal`, `Papers.arxiv_2501_01502.IsSelfReciprocal`,
  `Papers.arxiv_2501_01502.even_natDegree_of_isSelfReciprocal`,
  `Papers.arxiv_2501_01502.finrank_adjoin_add_inv`.
- `Papers.arxiv_2501_01502.CyclicQuotAlgebra`, `Papers.arxiv_2501_01502.genIdem`,
  `Papers.arxiv_2501_01502.genIdem_isIdempotentElem`,
  `Papers.arxiv_2501_01502.ideal_span_genIdem`,
  `Papers.arxiv_2501_01502.genIdem_mul`, `Papers.arxiv_2501_01502.sum_genIdem_eq_one`,
  `Papers.arxiv_2501_01502.cyclicRevHom_genIdem`.

## Source correspondence

- `CBCrypto_the_really_current_filenew.tex`:
  - Section 1: `Papers.arxiv_2501_01502.genIdem`,
    `Papers.arxiv_2501_01502.genIdem_isIdempotentElem`,
    `Papers.arxiv_2501_01502.ideal_span_genIdem`.
  - Section 1: `Papers.arxiv_2501_01502.genIdem_mul`.
  - Section 1 (reciprocal polynomials, $\delta(n)$, $\mu(n)$):
    `Papers.arxiv_2501_01502.reciprocal`, `Papers.arxiv_2501_01502.IsSelfReciprocal`,
    `Papers.arxiv_2501_01502.delta`, `Papers.arxiv_2501_01502.mu`.

## Formalization Notes

- In Eq. `\eqref{eq:genidem}`, the paper writes
  $e_g(x) = -\frac{[(g(x)^*)']^*}{2n} \cdot \frac{x^{2n}-1}{g(x)}$ using the monic reciprocal
  $[\cdot]^*$; this is non-idempotent for $g(x) = x - 1$ over $\mathbb{F}_3$ ($n = 1$) and
  undefined when $(g^*)'(0) = 0$ or $(g^*)'$ is non-monic (e.g., $g(x) = x^2 + 1$ over
  $\mathbb{F}_5$, $n = 2$). `Papers.arxiv_2501_01502.genIdem` uses the standard derivative
  formula $e_g(x) = \frac{x g'(x)}{2n} \cdot \frac{x^{2n}-1}{g(x)} \bmod (x^{2n}-1)$.
-/

@[expose] public section

open scoped Polynomial IntermediateField

namespace Papers.arxiv_2501_01502

/-! ### 1. Parity Functions $\delta(n)$ and $\mu(n)$ -/

/-- Number of linear self-reciprocal factors of $X^n - 1$ over an odd-characteristic field:
`1` if $n$ is odd and `2` if $n$ is even. -/
def delta (n : ℕ) : ℕ :=
  if Odd n then 1 else 2

/-- Number of linear self-reciprocal factors of $X^n + 1$ over an odd-characteristic field:
`1` if $n$ is odd and `0` if $n$ is even. -/
def mu (n : ℕ) : ℕ :=
  if Odd n then 1 else 0

/-- Defining equation for `delta`. -/
theorem delta_def (n : ℕ) : delta n = if Odd n then 1 else 2 := rfl

/-- Defining equation for `mu`. -/
theorem mu_def (n : ℕ) : mu n = if Odd n then 1 else 0 := rfl

@[simp]
theorem delta_of_odd {n : ℕ} (hn : Odd n) : delta n = 1 :=
  ite_eq_left hn

@[simp]
theorem delta_of_even {n : ℕ} (hn : Even n) : delta n = 2 :=
  ite_eq_right (Nat.not_odd_iff_even.mpr hn)

@[simp]
theorem mu_of_odd {n : ℕ} (hn : Odd n) : mu n = 1 :=
  ite_eq_left hn

@[simp]
theorem mu_of_even {n : ℕ} (hn : Even n) : mu n = 0 :=
  ite_eq_right (Nat.not_odd_iff_even.mpr hn)

@[simp]
theorem delta_pos (n : ℕ) : 0 < delta n := by
  rw [delta_def]; split_ifs <;> omega

@[simp]
theorem delta_le_two (n : ℕ) : delta n ≤ 2 := by
  rw [delta_def]; split_ifs <;> omega

@[simp]
theorem mu_le_one (n : ℕ) : mu n ≤ 1 := by
  rw [mu_def]; split_ifs <;> omega

@[simp]
theorem delta_add_mu (n : ℕ) : delta n + mu n = 2 := by
  rw [delta_def, mu_def]; split_ifs <;> omega

/-! ### 2. Reciprocal Polynomials and Self-Reciprocity -/

section Reciprocal

variable {F : Type*} [Field F]

/-- The monic reciprocal polynomial $g^*(X) = g(0)^{-1} X^{\deg g} g(X^{-1})$ of $g \in F[X]$. -/
noncomputable def reciprocal (g : F[X]) : F[X] :=
  Polynomial.C (g.coeff 0)⁻¹ * g.reverse

/-- Defining equation for `reciprocal`. -/
theorem reciprocal_def (g : F[X]) :
    reciprocal g = Polynomial.C (g.coeff 0)⁻¹ * g.reverse := rfl

/-- A polynomial $g \in F[X]$ is self-reciprocal if $g^* = g$. -/
def IsSelfReciprocal (g : F[X]) : Prop :=
  reciprocal g = g

/-- Unfolding lemma for `IsSelfReciprocal`. -/
theorem isSelfReciprocal_iff (g : F[X]) : IsSelfReciprocal g ↔ reciprocal g = g := Iff.rfl

@[simp]
theorem reciprocal_zero : reciprocal (0 : F[X]) = 0 := by
  simp [reciprocal_def]

@[simp]
theorem reciprocal_one : reciprocal (1 : F[X]) = 1 := by
  rw [reciprocal_def, AddMonoidAlgebra.coeff_one_zero, inv_one, map_one, one_mul,
    ← Polynomial.C_1, Polynomial.reverse_C, Polynomial.C_1]

private lemma natTrailingDegree_eq_zero_of_coeff_zero_ne_zero {g : F[X]} (hg : g.coeff 0 ≠ 0) :
    g.natTrailingDegree = 0 :=
  Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hg)

@[simp]
theorem natDegree_reciprocal {g : F[X]} (hg : g.coeff 0 ≠ 0) :
    (reciprocal g).natDegree = g.natDegree := by
  rw [reciprocal_def, Polynomial.natDegree_C_mul (inv_ne_zero hg), Polynomial.reverse_natDegree,
    natTrailingDegree_eq_zero_of_coeff_zero_ne_zero hg, tsub_zero]

@[simp]
theorem coeff_zero_reciprocal {g : F[X]} (hg : g.Monic) :
    (reciprocal g).coeff 0 = (g.coeff 0)⁻¹ := by
  rw [reciprocal_def, Polynomial.coeff_C_mul, Polynomial.coeff_zero_reverse, hg.leadingCoeff,
    mul_one]

/-- The reciprocal of any polynomial with nonzero constant term is monic. -/
theorem monic_reciprocal {g : F[X]} (hg0 : g.coeff 0 ≠ 0) :
    (reciprocal g).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_reciprocal hg0, reciprocal_def,
    Polynomial.coeff_C_mul, Polynomial.coeff_reverse, Polynomial.revAt_le le_rfl, tsub_self,
    inv_mul_cancel₀ hg0]

/-- Applying `reciprocal` twice rescales a polynomial with nonzero constant term by the inverse
of its leading coefficient. -/
theorem reciprocal_reciprocal_eq_C_mul {g : F[X]} (hg0 : g.coeff 0 ≠ 0) :
    reciprocal (reciprocal g) = Polynomial.C g.leadingCoeff⁻¹ * g := by
  have hgne : g ≠ 0 := fun h ↦ by simp [h] at hg0
  have hlc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hgne
  have hrev_deg : g.reverse.natDegree = g.natDegree := by
    rw [Polynomial.reverse_natDegree, natTrailingDegree_eq_zero_of_coeff_zero_ne_zero hg0,
      tsub_zero]
  have hrev : g.reverse.reverse = g := by
    conv_lhs => rw [Polynomial.reverse, hrev_deg, Polynomial.reverse]
    exact Polynomial.reflect_reflect
  rw [reciprocal_def, reciprocal_def, Polynomial.coeff_C_mul, Polynomial.coeff_zero_reverse,
    Polynomial.reverse_mul_of_domain, Polynomial.reverse_C, hrev, ← mul_assoc, ← Polynomial.C_mul]
  congr 1; congr 1
  rw [mul_inv, inv_inv, mul_right_comm, mul_inv_cancel₀ hg0, one_mul]

@[simp]
theorem reciprocal_reciprocal {g : F[X]} (hg : g.Monic) (hg0 : g.coeff 0 ≠ 0) :
    reciprocal (reciprocal g) = g := by
  rw [reciprocal_reciprocal_eq_C_mul hg0, hg.leadingCoeff, inv_one, map_one, one_mul]

/-- The monic reciprocal operation is multiplicative on $F[X]$. -/
theorem reciprocal_mul (f g : F[X]) :
    reciprocal (f * g) = reciprocal f * reciprocal g := by
  rw [reciprocal_def, Polynomial.mul_coeff_zero, mul_inv, Polynomial.C_mul,
    Polynomial.reverse_mul_of_domain, reciprocal_def, reciprocal_def]
  ring

/-- Any divisor of a polynomial with nonzero constant term also has nonzero constant term. -/
theorem coeff_zero_ne_zero_of_dvd {f g : F[X]} (hdvd : f ∣ g) (hg0 : g.coeff 0 ≠ 0) :
    f.coeff 0 ≠ 0 := by
  obtain ⟨h, rfl⟩ := hdvd
  rw [Polynomial.mul_coeff_zero] at hg0
  exact left_ne_zero_of_mul hg0

/-- Constant term of $X^m - 1$ for $m > 0$. -/
theorem coeff_zero_X_pow_sub_one {m : ℕ} (hm : 0 < m) :
    ((Polynomial.X : F[X]) ^ m - 1).coeff 0 = -1 := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_eq_right hm.ne'.symm,
    AddMonoidAlgebra.coeff_one_zero, zero_sub]

/-- Constant term of $X^m + 1$ for $m > 0$. -/
theorem coeff_zero_X_pow_add_one {m : ℕ} (hm : 0 < m) :
    ((Polynomial.X : F[X]) ^ m + 1).coeff 0 = 1 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right hm.ne'.symm,
    AddMonoidAlgebra.coeff_one_zero, zero_add]

@[simp]
theorem reciprocal_X_pow_sub_one {m : ℕ} (hm : 0 < m) :
    reciprocal ((Polynomial.X : F[X]) ^ m - 1) = Polynomial.X ^ m - 1 := by
  have hrev_x : ((Polynomial.X : F[X]) ^ m).reverse = 1 := by
    rw [← one_mul ((Polynomial.X : F[X]) ^ m), Polynomial.reverse_mul_X_pow,
      ← Polynomial.C_1, Polynomial.reverse_C, Polynomial.C_1]
  have hrev : ((Polynomial.X : F[X]) ^ m - 1).reverse = -(Polynomial.X ^ m - 1) := by
    have h1 : (Polynomial.X : F[X]) ^ m - 1 = Polynomial.X ^ m + Polynomial.C (-1 : F) := by
      simp [sub_eq_add_neg]
    rw [h1, Polynomial.reverse_add_C, hrev_x, Polynomial.natDegree_X_pow, map_neg, map_one]
    ring
  rw [reciprocal_def, coeff_zero_X_pow_sub_one hm, inv_neg, inv_one, map_neg, map_one, hrev]
  ring

@[simp]
theorem reciprocal_X_pow_add_one {m : ℕ} (hm : 0 < m) :
    reciprocal ((Polynomial.X : F[X]) ^ m + 1) = Polynomial.X ^ m + 1 := by
  have hrev_x : ((Polynomial.X : F[X]) ^ m).reverse = 1 := by
    rw [← one_mul ((Polynomial.X : F[X]) ^ m), Polynomial.reverse_mul_X_pow,
      ← Polynomial.C_1, Polynomial.reverse_C, Polynomial.C_1]
  have hrev : ((Polynomial.X : F[X]) ^ m + 1).reverse = Polynomial.X ^ m + 1 := by
    have h1 : (Polynomial.X : F[X]) ^ m + 1 = Polynomial.X ^ m + Polynomial.C (1 : F) := by simp
    rw [h1, Polynomial.reverse_add_C, hrev_x, Polynomial.natDegree_X_pow, map_one, one_mul,
      add_comm]
  rw [reciprocal_def, coeff_zero_X_pow_add_one hm, inv_one, map_one, one_mul, hrev]

/-- Monic reciprocal of $X - a$ for $a \neq 0$. -/
theorem reciprocal_X_sub_C {a : F} (ha : a ≠ 0) :
    reciprocal (Polynomial.X - Polynomial.C a) = Polynomial.X - Polynomial.C a⁻¹ := by
  have hdeg : (Polynomial.X - Polynomial.C a).natDegree = 1 := Polynomial.natDegree_X_sub_C a
  ext k
  rcases k with _ | _ | k
  · simp [reciprocal_def, Polynomial.coeff_reverse, hdeg, Polynomial.revAt]
  · simp [reciprocal_def, Polynomial.coeff_reverse, hdeg, Polynomial.revAt, inv_mul_cancel₀ ha]
  · simp [reciprocal_def, Polynomial.coeff_reverse, hdeg, Polynomial.revAt,
      Polynomial.coeff_eq_zero_of_natDegree_lt]

@[simp]
theorem reciprocal_X_sub_one : reciprocal ((Polynomial.X : F[X]) - 1) = Polynomial.X - 1 := by
  simpa using reciprocal_X_sub_C (F := F) one_ne_zero

@[simp]
theorem reciprocal_X_add_one : reciprocal ((Polynomial.X : F[X]) + 1) = Polynomial.X + 1 := by
  have h := reciprocal_X_sub_C (F := F) (neg_ne_zero.mpr one_ne_zero)
  simpa [sub_eq_add_neg] using h

theorem reciprocal_dvd_reciprocal_iff {f g : F[X]} (hf0 : f.coeff 0 ≠ 0) (hg0 : g.coeff 0 ≠ 0) :
    reciprocal f ∣ reciprocal g ↔ f ∣ g := by
  have hfne : f ≠ 0 := fun h ↦ by simp [h] at hf0
  have hgne : g ≠ 0 := fun h ↦ by simp [h] at hg0
  have hrf0 : (reciprocal f).coeff 0 ≠ 0 := by
    rw [reciprocal_def, Polynomial.coeff_C_mul, Polynomial.coeff_zero_reverse]
    exact mul_ne_zero (inv_ne_zero hf0) (Polynomial.leadingCoeff_ne_zero.mpr hfne)
  have hrg0 : (reciprocal g).coeff 0 ≠ 0 := by
    rw [reciprocal_def, Polynomial.coeff_C_mul, Polynomial.coeff_zero_reverse]
    exact mul_ne_zero (inv_ne_zero hg0) (Polynomial.leadingCoeff_ne_zero.mpr hgne)
  constructor
  · rintro ⟨q, hq⟩
    have h1 := congrArg reciprocal hq
    rw [reciprocal_mul, reciprocal_reciprocal_eq_C_mul hf0,
      reciprocal_reciprocal_eq_C_mul hg0] at h1
    refine ⟨Polynomial.C (f.leadingCoeff⁻¹ * g.leadingCoeff) * reciprocal q, ?_⟩
    calc g = Polynomial.C g.leadingCoeff * (Polynomial.C g.leadingCoeff⁻¹ * g) := by
          rw [← mul_assoc, ← Polynomial.C_mul,
            mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hgne), Polynomial.C_1, one_mul]
      _ = Polynomial.C g.leadingCoeff * (Polynomial.C f.leadingCoeff⁻¹ * f * reciprocal q) := by
          rw [h1]
      _ = f * (Polynomial.C (f.leadingCoeff⁻¹ * g.leadingCoeff) * reciprocal q) := by
          rw [Polynomial.C_mul]; ring
  · rintro ⟨q, rfl⟩
    exact ⟨reciprocal q, reciprocal_mul f q⟩

/-- The monic reciprocal of an irreducible polynomial with nonzero constant term is irreducible. -/
theorem irreducible_reciprocal {g : F[X]} (hg : Irreducible g) (hg0 : g.coeff 0 ≠ 0) :
    Irreducible (reciprocal g) := by
  have hrg0 : (reciprocal g).coeff 0 ≠ 0 := by
    rw [reciprocal_def, Polynomial.coeff_C_mul, Polynomial.coeff_zero_reverse]
    exact mul_ne_zero (inv_ne_zero hg0) (Polynomial.leadingCoeff_ne_zero.mpr hg.ne_zero)
  refine ⟨fun hu ↦ hg.not_isUnit ?_, fun a b hab ↦ ?_⟩
  · have h1 : reciprocal g ∣ reciprocal (1 : F[X]) := by
      rw [reciprocal_one]; exact isUnit_iff_dvd_one.mp hu
    rw [reciprocal_dvd_reciprocal_iff (f := g) (g := 1) hg0 (by simp)] at h1
    exact isUnit_iff_dvd_one.mpr h1
  · have ha0 : a.coeff 0 ≠ 0 := coeff_zero_ne_zero_of_dvd ⟨b, hab⟩ hrg0
    have hb0 : b.coeff 0 ≠ 0 := coeff_zero_ne_zero_of_dvd ⟨a, mul_comm a b ▸ hab⟩ hrg0
    have h1 := congrArg reciprocal hab
    rw [reciprocal_reciprocal_eq_C_mul hg0, reciprocal_mul] at h1
    have h2 : g = (Polynomial.C g.leadingCoeff * reciprocal a) * reciprocal b := by
      calc g = Polynomial.C g.leadingCoeff * (Polynomial.C g.leadingCoeff⁻¹ * g) := by
            rw [← mul_assoc, ← Polynomial.C_mul,
              mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg.ne_zero),
              Polynomial.C_1, one_mul]
        _ = Polynomial.C g.leadingCoeff * (reciprocal a * reciprocal b) := by rw [h1]
        _ = (Polynomial.C g.leadingCoeff * reciprocal a) * reciprocal b := by rw [mul_assoc]
    rcases hg.isUnit_or_isUnit h2 with hua | hub
    · left
      have hd : reciprocal a ∣ reciprocal (1 : F[X]) := by
        obtain ⟨u, hu⟩ := hua
        refine ⟨↑u⁻¹ * Polynomial.C g.leadingCoeff, ?_⟩
        rw [reciprocal_one]
        symm
        calc reciprocal a * (↑u⁻¹ * Polynomial.C g.leadingCoeff)
            = (Polynomial.C g.leadingCoeff * reciprocal a) * ↑u⁻¹ := by ring
          _ = ↑u * ↑u⁻¹ := by rw [hu]
          _ = 1 := u.mul_inv
      rw [reciprocal_dvd_reciprocal_iff (f := a) (g := 1) ha0 (by simp)] at hd
      exact isUnit_iff_dvd_one.mpr hd
    · right
      have hd : reciprocal b ∣ reciprocal (1 : F[X]) := by
        rw [reciprocal_one]; exact isUnit_iff_dvd_one.mp hub
      rw [reciprocal_dvd_reciprocal_iff (f := b) (g := 1) hb0 (by simp)] at hd
      exact isUnit_iff_dvd_one.mpr hd

theorem irreducible_reciprocal_iff {g : F[X]} (hg0 : g.coeff 0 ≠ 0) :
    Irreducible (reciprocal g) ↔ Irreducible g := by
  refine ⟨fun h ↦ ?_, fun h ↦ irreducible_reciprocal h hg0⟩
  have hrg0 : (reciprocal g).coeff 0 ≠ 0 := by
    rw [reciprocal_def, Polynomial.coeff_C_mul, Polynomial.coeff_zero_reverse]
    exact mul_ne_zero (inv_ne_zero hg0) (Polynomial.leadingCoeff_ne_zero.mpr
      (fun h0 ↦ by simp [h0] at hg0))
  have h1 := irreducible_reciprocal h hrg0
  rw [reciprocal_reciprocal_eq_C_mul hg0] at h1
  have hassoc : Associated (Polynomial.C g.leadingCoeff⁻¹ * g) g :=
    associated_unit_mul_left _ _ <|
      Polynomial.isUnit_C.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr
        (fun h0 ↦ by simp [h0] at hg0))).isUnit
  exact hassoc.irreducible_iff.mp h1

private lemma eval₂_reverse_mul_pow_aux {R S : Type*} [CommRing R] [Field S] (f : R →+* S)
    (x : S) (hx : x ≠ 0) (p : R[X]) :
    p.reverse.eval₂ f x⁻¹ * x ^ p.natDegree = p.eval₂ f x := by
  let inst := invertibleOfNonzero hx
  have h := @Polynomial.eval₂_reverse_mul_pow R _ S _ f x inst p
  rwa [@invOf_eq_inv S _ x inst] at h

theorem aeval_reciprocal_eq_zero_iff {E : Type*} [Field E] [Algebra F E]
    {g : F[X]} (hg0 : g.coeff 0 ≠ 0) {α : E} (hα : α ≠ 0) :
    Polynomial.aeval α (reciprocal g) = 0 ↔ Polynomial.aeval α⁻¹ g = 0 := by
  rw [reciprocal_def, map_mul, Polynomial.aeval_C, mul_eq_zero,
    map_eq_zero_iff (algebraMap F E) (algebraMap F E).injective, or_iff_right (inv_ne_zero hg0)]
  simp only [Polynomial.aeval_def]
  rw [← mul_eq_zero_iff_right (pow_ne_zero g.natDegree (inv_ne_zero hα)),
    ← eval₂_reverse_mul_pow_aux (algebraMap F E) α⁻¹ (inv_ne_zero hα) g, inv_inv]

/-- Any monic irreducible polynomial distinct from $X$ has nonzero constant term. -/
theorem coeff_zero_ne_zero_of_irreducible_of_ne_X {g : F[X]} (hg : Irreducible g)
    (hmon : g.Monic) (hne : g ≠ Polynomial.X) : g.coeff 0 ≠ 0 := by
  intro h0
  have hdvd : Polynomial.X ∣ g := Polynomial.X_dvd_iff.mpr h0
  rcases hg.dvd_iff.mp hdvd with hu | hassoc
  · exact Polynomial.not_isUnit_X hu
  · exact hne (Polynomial.eq_of_monic_of_associated hmon Polynomial.monic_X hassoc)

private lemma reflect_sum_aux (N : ℕ) (s : Finset ℕ) (f : ℕ → F[X]) :
    Polynomial.reflect N (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.reflect N (f i) := by
  ext k; simp [Polynomial.coeff_reflect]

private lemma finset_sum_comp_aux (s : Finset ℕ) (f : ℕ → F[X]) (q : F[X]) :
    (∑ i ∈ s, f i).comp q = ∑ i ∈ s, (f i).comp q := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Polynomial.add_comp, ih]

/-- Substituting $X^\ell$ ($\ell > 0$) commutes with taking the monic reciprocal. -/
theorem reciprocal_comp_X_pow {h : F[X]} {ℓ : ℕ} (hℓ : 0 < ℓ) :
    reciprocal (h.comp (Polynomial.X ^ ℓ)) = (reciprocal h).comp (Polynomial.X ^ ℓ) := by
  have hcomp0 : (h.comp (Polynomial.X ^ ℓ)).coeff 0 = h.coeff 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_pow,
      Polynomial.eval_X, zero_pow hℓ.ne', ← Polynomial.coeff_zero_eq_eval_zero]
  have hdeg : (h.comp (Polynomial.X ^ ℓ)).natDegree = h.natDegree * ℓ := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
  have has : h =
      ∑ i ∈ Finset.range (h.natDegree + 1), Polynomial.C (h.coeff i) * Polynomial.X ^ i := by
    simpa [Polynomial.C_mul_X_pow_eq_monomial] using h.as_sum_range
  have hrefl : (h.comp (Polynomial.X ^ ℓ)).reverse = h.reverse.comp (Polynomial.X ^ ℓ) := by
    have h1 : (h.comp (Polynomial.X ^ ℓ)).reverse =
        Polynomial.reflect (h.natDegree * ℓ)
          ((∑ i ∈ Finset.range (h.natDegree + 1), Polynomial.C (h.coeff i) * Polynomial.X ^ i).comp
            (Polynomial.X ^ ℓ)) := by
      rw [Polynomial.reverse, hdeg]; congr 1; exact congrArg (·.comp (Polynomial.X ^ ℓ)) has
    have h2 : h.reverse.comp (Polynomial.X ^ ℓ) =
        (Polynomial.reflect h.natDegree
          (∑ i ∈ Finset.range (h.natDegree + 1), Polynomial.C (h.coeff i) * Polynomial.X ^ i)).comp
            (Polynomial.X ^ ℓ) := by
      rw [Polynomial.reverse]; congr 2
    rw [h1, h2, finset_sum_comp_aux, reflect_sum_aux, reflect_sum_aux, finset_sum_comp_aux]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ h.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul,
      Polynomial.reflect_C_mul_X_pow, Polynomial.reflect_C_mul_X_pow, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul,
      Polynomial.revAt_le hi_le, mul_comm h.natDegree ℓ,
      Polynomial.revAt_le (Nat.mul_le_mul_left ℓ hi_le), Nat.mul_sub_left_distrib]
  rw [reciprocal_def, hcomp0, hrefl, reciprocal_def, Polynomial.mul_comp, Polynomial.C_comp]

private lemma irreducible_X_add_one_aux : Irreducible ((Polynomial.X : F[X]) + 1) := by
  simpa [sub_neg_eq_add] using Polynomial.irreducible_X_sub_C (-1 : F)

/-- Every self-reciprocal monic irreducible polynomial over an odd-characteristic field other
than $X - 1$ and $X + 1$ has even degree. -/
theorem even_natDegree_of_isSelfReciprocal (h2 : (2 : F) ≠ 0) {g : F[X]}
    (hmon : g.Monic) (hirr : Irreducible g) (hself : IsSelfReciprocal g)
    (hne1 : g ≠ Polynomial.X - 1) (hne2 : g ≠ Polynomial.X + 1) :
    Even g.natDegree := by
  have hgneX : g ≠ Polynomial.X := by
    intro hX
    have hself' := hself
    rw [isSelfReciprocal_iff, hX] at hself'
    have h1 := congrArg (fun p : F[X] => p.coeff 1) hself'
    simp [reciprocal_def] at h1
  have hg0 : g.coeff 0 ≠ 0 := coeff_zero_ne_zero_of_irreducible_of_ne_X hirr hmon hgneX
  have h0eq : (reciprocal g).coeff 0 = g.coeff 0 := by rw [hself]
  rw [coeff_zero_reciprocal hmon] at h0eq
  have hsq : g.coeff 0 ^ 2 = 1 := by
    rw [sq]
    conv_lhs => arg 1; rw [← h0eq]
    exact inv_mul_cancel₀ hg0
  rcases sq_eq_one_iff.mp hsq with ha | ha
  · by_contra hodd
    have hodd' : Odd g.natDegree := Nat.not_even_iff_odd.mp hodd
    have hev : g.eval (-1) = 0 := by
      have h1 : (reciprocal g).eval (-1) = g.eval (-1) := by rw [hself]
      have hrev : g.reverse.eval (-1) = -g.eval (-1) := by
        have h := eval₂_reverse_mul_pow_aux (RingHom.id F) (-1 : F)
          (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)) g
        simp only [inv_neg, inv_one, Polynomial.eval₂_id] at h
        rw [hodd'.neg_one_pow] at h
        linear_combination -h
      rw [reciprocal_def, ha, inv_one, map_one, one_mul, hrev] at h1
      have h2e : 2 * g.eval (-1) = 0 := by linear_combination -h1
      exact (mul_eq_zero.mp h2e).resolve_left h2
    have hdvd : Polynomial.X + 1 ∣ g := by
      simpa [sub_eq_add_neg] using Polynomial.dvd_iff_isRoot.mpr hev
    rcases hirr.dvd_iff.mp hdvd with hu | hassoc
    · exact irreducible_X_add_one_aux.not_isUnit hu
    · exact hne2 (Polynomial.eq_of_monic_of_associated hmon
        (Polynomial.monic_X_add_C 1) hassoc)
  · exfalso
    have hev : g.eval 1 = 0 := by
      have h1 : (reciprocal g).eval 1 = g.eval 1 := by rw [hself]
      have hrev : g.reverse.eval 1 = g.eval 1 := by
        have h := eval₂_reverse_mul_pow_aux (RingHom.id F) (1 : F)
          (one_ne_zero : (1 : F) ≠ 0) g
        simpa [Polynomial.eval₂_id] using h
      rw [reciprocal_def, ha, inv_neg, inv_one, map_neg, map_one, Polynomial.eval_mul,
        Polynomial.eval_neg, Polynomial.eval_one, hrev] at h1
      have h2e : 2 * g.eval 1 = 0 := by linear_combination -h1
      exact (mul_eq_zero.mp h2e).resolve_left h2
    have hdvd : Polynomial.X - 1 ∣ g := Polynomial.dvd_iff_isRoot.mpr hev
    rcases hirr.dvd_iff.mp hdvd with hu | hassoc
    · exact (Polynomial.irreducible_X_sub_C (1 : F)).not_isUnit hu
    · exact hne1 (Polynomial.eq_of_monic_of_associated hmon
        (Polynomial.monic_X_sub_C 1) hassoc)

/-- For a root $\alpha$ of a self-reciprocal monic irreducible polynomial
$f \notin \{X - 1, X + 1\}$, the extension $F(\alpha) / F(\alpha + \alpha^{-1})$ has degree $2$,
so $f.\mathrm{natDegree} = 2 \cdot [F(\alpha + \alpha^{-1}) : F]$. -/
theorem finrank_adjoin_add_inv {E : Type*} [Field E] [Algebra F E]
    {g : F[X]} (hmon : g.Monic) (hirr : Irreducible g) (hself : IsSelfReciprocal g)
    (hne1 : g ≠ Polynomial.X - 1) (hne2 : g ≠ Polynomial.X + 1)
    {α : E} (hα : Polynomial.aeval α g = 0) :
    Module.finrank F F⟮α + α⁻¹⟯ * 2 = Module.finrank F F⟮α⟯ ∧
      g.natDegree = 2 * Module.finrank F F⟮α + α⁻¹⟯ := by
  have hgneX : g ≠ Polynomial.X := by
    intro hX
    have hself' := hself
    rw [isSelfReciprocal_iff, hX] at hself'
    have h1 := congrArg (fun p : F[X] => p.coeff 1) hself'
    simp [reciprocal_def] at h1
  have hg0 : g.coeff 0 ≠ 0 := coeff_zero_ne_zero_of_irreducible_of_ne_X hirr hmon hgneX
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0] at hα
    exact hg0 (by simpa [Polynomial.aeval_def] using hα)
  have hα_sq : α ^ 2 ≠ 1 := by
    intro hsq
    have hfac : (α - 1) * (α + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have hα1 : α = 1 := sub_eq_zero.mp h1
      have hev : g.eval 1 = 0 := by
        rw [hα1] at hα
        simpa [Polynomial.aeval_def] using hα
      have hdvd : Polynomial.X - 1 ∣ g := Polynomial.dvd_iff_isRoot.mpr hev
      rcases hirr.dvd_iff.mp hdvd with hu | hassoc
      · exact (Polynomial.irreducible_X_sub_C (1 : F)).not_isUnit hu
      · exact hne1 (Polynomial.eq_of_monic_of_associated hmon
          (Polynomial.monic_X_sub_C 1) hassoc)
    · have hαm1 : α = -1 := eq_neg_of_add_eq_zero_left h2
      have hev : g.eval (-1) = 0 := by
        rw [hαm1] at hα
        apply (algebraMap F E).injective
        rw [map_zero, Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id,
          map_neg, map_one, ← Polynomial.aeval_def]
        exact hα
      have hdvd : Polynomial.X + 1 ∣ g := by
        simpa [sub_eq_add_neg] using Polynomial.dvd_iff_isRoot.mpr hev
      rcases hirr.dvd_iff.mp hdvd with hu | hassoc
      · exact irreducible_X_add_one_aux.not_isUnit hu
      · exact hne2 (Polynomial.eq_of_monic_of_associated hmon
          (Polynomial.monic_X_add_C 1) hassoc)
  have hmin : minpoly F α = g := (minpoly.eq_of_irreducible_of_monic hirr hα hmon).symm
  have hintF : IsIntegral F α := ⟨g, hmon, hα⟩
  have hfinK : Module.finrank F F⟮α⟯ = g.natDegree := by
    rw [IntermediateField.adjoin.finrank hintF, hmin]
  let L : IntermediateField F E := F⟮α + α⁻¹⟯
  have hL_le : L ≤ F⟮α⟯ := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact F⟮α⟯.add_mem (IntermediateField.mem_adjoin_simple_self F α)
      (F⟮α⟯.inv_mem (IntermediateField.mem_adjoin_simple_self F α))
  have hα_notMem_L : α ∉ L := by
    intro hαL
    have hinv_root : Polynomial.aeval α⁻¹ g = 0 := by
      rw [← aeval_reciprocal_eq_zero_iff hg0 hα0, hself, hα]
    let αK : F⟮α⟯ := IntermediateField.AdjoinSimple.gen F α
    let αinvK : F⟮α⟯ := αK⁻¹
    have hαinvK_root : Polynomial.aeval αinvK g = 0 := by
      apply (F⟮α⟯.val).injective
      change F⟮α⟯.val (Polynomial.aeval αinvK g) = 0
      rw [← Polynomial.aeval_algHom_apply]
      exact hinv_root
    let pb := IntermediateField.adjoin.powerBasis hintF
    have hpb_gen : pb.gen = αK := IntermediateField.adjoin.powerBasis_gen hintF
    have hmin_pb : minpoly F pb.gen = g := by
      have h1 : F⟮α⟯.val pb.gen = α := by rw [hpb_gen]; rfl
      rw [← h1, minpoly.algHom_eq F⟮α⟯.val F⟮α⟯.val.injective] at hmin
      exact hmin
    let σ : F⟮α⟯ →ₐ[F] F⟮α⟯ := pb.lift αinvK (by rwa [hmin_pb])
    have hσ_gen : σ αK = αinvK := by
      rw [← hpb_gen]
      exact pb.lift_gen _ _
    have hmem_sum : α + α⁻¹ ∈ F⟮α⟯ :=
      hL_le (IntermediateField.mem_adjoin_simple_self F (α + α⁻¹))
    have hσ_sum : σ ⟨α + α⁻¹, hmem_sum⟩ = ⟨α + α⁻¹, hmem_sum⟩ := by
      have heq : (⟨α + α⁻¹, hmem_sum⟩ : F⟮α⟯) = αK + αinvK := by ext; rfl
      rw [heq, map_add, hσ_gen]
      have hσ_inv : σ αinvK = αK := by
        change σ αK⁻¹ = αK
        rw [map_inv₀, hσ_gen]
        exact inv_inv αK
      rw [hσ_inv, add_comm]
    let fixField : IntermediateField F E :=
      { carrier := {x : E | ∃ hx : x ∈ F⟮α⟯, σ ⟨x, hx⟩ = ⟨x, hx⟩}
        mul_mem' := fun {a b} ⟨ha, hsa⟩ ⟨hb, hsb⟩ ↦
          ⟨F⟮α⟯.mul_mem ha hb, by
            have : (⟨a * b, F⟮α⟯.mul_mem ha hb⟩ : F⟮α⟯) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
            rw [this, map_mul, hsa, hsb]⟩
        one_mem' := ⟨F⟮α⟯.one_mem, map_one σ⟩
        add_mem' := fun {a b} ⟨ha, hsa⟩ ⟨hb, hsb⟩ ↦
          ⟨F⟮α⟯.add_mem ha hb, by
            have : (⟨a + b, F⟮α⟯.add_mem ha hb⟩ : F⟮α⟯) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
            rw [this, map_add, hsa, hsb]⟩
        zero_mem' := ⟨F⟮α⟯.zero_mem, map_zero σ⟩
        algebraMap_mem' := fun c ↦ ⟨F⟮α⟯.algebraMap_mem c, AlgHom.commutes σ c⟩
        inv_mem' := fun {a} ⟨ha, hsa⟩ ↦
          ⟨F⟮α⟯.inv_mem ha, by
            have : (⟨a⁻¹, F⟮α⟯.inv_mem ha⟩ : F⟮α⟯) = ⟨a, ha⟩⁻¹ := rfl
            rw [this, map_inv₀, hsa]⟩ }
    have hL_le_fix : L ≤ fixField :=
      IntermediateField.adjoin_simple_le_iff.mpr ⟨hmem_sum, hσ_sum⟩
    obtain ⟨_, hfix⟩ := hL_le_fix hαL
    have hfix' : σ αK = αK := hfix
    rw [hσ_gen] at hfix'
    have hval : α⁻¹ = α := congrArg Subtype.val hfix'
    exact hα_sq (by rw [sq]; (conv_lhs => arg 1; rw [← hval]); exact inv_mul_cancel₀ hα0)
  let s : F⟮α⟯ := ⟨α + α⁻¹, hL_le (IntermediateField.mem_adjoin_simple_self F (α + α⁻¹))⟩
  let αK : F⟮α⟯ := IntermediateField.AdjoinSimple.gen F α
  have hα_quad : αK ^ 2 = s * αK - 1 := by
    ext
    change α ^ 2 = (α + α⁻¹) * α - 1
    field_simp
    ring
  have hpow_span : ∀ m : ℕ, ∃ u v : L,
      αK ^ m = ⟨u.1, hL_le u.2⟩ + ⟨v.1, hL_le v.2⟩ * αK := by
    intro m
    induction m with
    | zero =>
      refine ⟨1, 0, ?_⟩
      ext; simp
    | succ m ih =>
      obtain ⟨u, v, hm⟩ := ih
      let sL : L := ⟨α + α⁻¹, IntermediateField.mem_adjoin_simple_self F (α + α⁻¹)⟩
      refine ⟨-v, u + v * sL, ?_⟩
      calc αK ^ (m + 1) = αK ^ m * αK := pow_succ αK m
        _ = (⟨u.1, hL_le u.2⟩ + ⟨v.1, hL_le v.2⟩ * αK) * αK := by rw [hm]
        _ = ⟨u.1, hL_le u.2⟩ * αK + ⟨v.1, hL_le v.2⟩ * αK ^ 2 := by ring
        _ = ⟨u.1, hL_le u.2⟩ * αK + ⟨v.1, hL_le v.2⟩ * (s * αK - 1) := by rw [hα_quad]
        _ = ⟨(-v).1, hL_le (-v).2⟩ + ⟨(u + v * sL).1, hL_le (u + v * sL).2⟩ * αK := by
            ext; change u.1 * α + v.1 * ((α + α⁻¹) * α - 1) = -v.1 + (u.1 + v.1 * (α + α⁻¹)) * α
            ring
  have hsmul : ∀ (c : F) (u : L),
      (⟨(c • u).1, hL_le (c • u).2⟩ : F⟮α⟯) = algebraMap F F⟮α⟯ c * ⟨u.1, hL_le u.2⟩ :=
    fun c u ↦ by ext; change c • u.1 = algebraMap F E c * u.1; exact Algebra.smul_def c u.1
  let ψ : L × L →ₗ[F] F⟮α⟯ :=
    { toFun := fun p ↦ ⟨p.1.1, hL_le p.1.2⟩ + ⟨p.2.1, hL_le p.2.2⟩ * αK
      map_add' := fun p q ↦ by
        ext; change (p.1.1 + q.1.1) + (p.2.1 + q.2.1) * α =
          (p.1.1 + p.2.1 * α) + (q.1.1 + q.2.1 * α); ring
      map_smul' := fun c p ↦ by
        change (⟨(c • p).1.1, hL_le (c • p).1.2⟩ + ⟨(c • p).2.1, hL_le (c • p).2.2⟩ * αK) =
          c • (⟨p.1.1, hL_le p.1.2⟩ + ⟨p.2.1, hL_le p.2.2⟩ * αK)
        rw [Prod.smul_fst, Prod.smul_snd, hsmul, hsmul, Algebra.smul_def]
        ring }
  have hψ_inj : Function.Injective ψ := by
    intro p q hpq
    have hval : (p.1.1 - q.1.1) + (p.2.1 - q.2.1) * α = 0 := by
      have hv := congrArg Subtype.val hpq
      change p.1.1 + p.2.1 * α = q.1.1 + q.2.1 * α at hv
      linear_combination hv
    by_cases hv : p.2.1 - q.2.1 = 0
    · have hu : p.1.1 - q.1.1 = 0 := by rw [hv, zero_mul, add_zero] at hval; exact hval
      ext
      · exact sub_eq_zero.mp hu
      · exact sub_eq_zero.mp hv
    · exfalso
      have hα_eq : α = -(p.1.1 - q.1.1) / (p.2.1 - q.2.1) := by
        rw [eq_div_iff hv]
        linear_combination hval
      exact hα_notMem_L (hα_eq ▸ L.div_mem (L.neg_mem (L.sub_mem p.1.2 q.1.2))
        (L.sub_mem p.2.2 q.2.2))
  have hψ_surj : Function.Surjective ψ := by
    intro y
    let pb := IntermediateField.adjoin.powerBasis hintF
    obtain ⟨q, _, hqy⟩ := pb.exists_eq_aeval y
    have hpb_gen : pb.gen = αK := IntermediateField.adjoin.powerBasis_gen hintF
    rw [hpb_gen] at hqy
    suffices ∀ p : F[X], ∃ uv : L × L, ψ uv = Polynomial.aeval αK p by
      obtain ⟨uv, huv⟩ := this q
      exact ⟨uv, huv.trans hqy.symm⟩
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      obtain ⟨uv₁, h₁⟩ := ih₁
      obtain ⟨uv₂, h₂⟩ := ih₂
      exact ⟨uv₁ + uv₂, by rw [map_add, h₁, h₂, map_add]⟩
    | monomial n c =>
      obtain ⟨u, v, hn⟩ := hpow_span n
      refine ⟨(c • u, c • v), ?_⟩
      rw [Polynomial.aeval_monomial, hn]
      change (⟨(c • u).1, hL_le (c • u).2⟩ + ⟨(c • v).1, hL_le (c • v).2⟩ * αK) =
        algebraMap F F⟮α⟯ c * (⟨u.1, hL_le u.2⟩ + ⟨v.1, hL_le v.2⟩ * αK)
      rw [hsmul, hsmul]
      ring
  have hfinK_mod : Module.Finite F F⟮α⟯ := IntermediateField.adjoin.finiteDimensional hintF
  have hfinL_mod : Module.Finite F L :=
    Module.Finite.of_injective (IntermediateField.inclusion hL_le).toLinearMap
      (IntermediateField.inclusion hL_le).injective
  have hfin_eq : Module.finrank F (L × L) = Module.finrank F F⟮α⟯ :=
    (LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).finrank_eq
  rw [Module.finrank_prod, ← two_mul, mul_comm] at hfin_eq
  exact ⟨hfin_eq, by rw [← hfinK, ← hfin_eq, mul_comm]⟩

end Reciprocal

/-! ### 3. Cyclic Quotient Algebra and Generating Idempotents -/

section CyclicIdem

/-- The cyclic group algebra $F[X]/(X^m - 1)$. -/
abbrev CyclicQuotAlgebra (F : Type*) [Field F] (m : ℕ) : Type _ :=
  F[X] ⧸ Ideal.span ({(Polynomial.X : F[X]) ^ m - 1} : Set F[X])

/-- Canonical quotient projection $F[X] \to F[X]/(X^m - 1)$. -/
noncomputable def cyclicMk (F : Type*) [Field F] (m : ℕ) : F[X] →ₐ[F] CyclicQuotAlgebra F m :=
  Ideal.Quotient.mkₐ F (Ideal.span ({(Polynomial.X : F[X]) ^ m - 1} : Set F[X]))

/-- Defining equation for `cyclicMk`. -/
theorem cyclicMk_def (F : Type*) [Field F] (m : ℕ) (p : F[X]) :
    cyclicMk F m p =
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : F[X]) ^ m - 1} : Set F[X])) p := rfl

section CyclicIdemAux

variable {F : Type*} [Field F]

@[simp]
theorem cyclicMk_X_pow (m : ℕ) :
    cyclicMk F m (Polynomial.X ^ m) = 1 := by
  rw [cyclicMk_def, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
  exact Ideal.mem_span_singleton.mpr dvd_rfl

end CyclicIdemAux

/-- Generating idempotent $e_g(x) = \frac{x g'(x)}{m} \cdot \frac{x^m - 1}{g(x)} \bmod (x^m - 1)$
associated to a divisor $g \mid X^m - 1$. -/
noncomputable def genIdem (F : Type*) [Field F] (m : ℕ) (g : F[X]) : CyclicQuotAlgebra F m :=
  cyclicMk F m (Polynomial.C (m : F)⁻¹ * (Polynomial.X * g.derivative) *
    ((Polynomial.X ^ m - 1) / g))

/-- Defining equation for `genIdem`. -/
theorem genIdem_def (F : Type*) [Field F] (m : ℕ) (g : F[X]) :
    genIdem F m g = cyclicMk F m (Polynomial.C (m : F)⁻¹ * (Polynomial.X * g.derivative) *
      ((Polynomial.X ^ m - 1) / g)) := rfl

variable {F : Type*} [Field F]

@[simp]
theorem genIdem_one (m : ℕ) : genIdem F m 1 = 0 := by
  simp [genIdem_def]

/-- For $m > 0$, the polynomial $X^m - 1$ over $F$ is nonzero. -/
theorem X_pow_sub_one_ne_zero {m : ℕ} (hm : 0 < m) :
    ((Polynomial.X : F[X]) ^ m - 1) ≠ 0 := by
  intro h
  have hc := congrArg (fun p : F[X] => p.coeff 0) h
  rw [coeff_zero_X_pow_sub_one hm, Polynomial.coeff_zero] at hc
  exact neg_ne_zero.mpr one_ne_zero hc

/-- The generating idempotent associated to $X^m - 1$ itself is $1 \in F[X]/(X^m - 1)$. -/
theorem genIdem_X_pow_sub_one {m : ℕ} (hm : 0 < m) (hmF : (m : F) ≠ 0) :
    genIdem F m (Polynomial.X ^ m - 1) = 1 := by
  have hne := X_pow_sub_one_ne_zero (F := F) hm
  have hdiv : ((Polynomial.X : F[X]) ^ m - 1) / (Polynomial.X ^ m - 1) = 1 :=
    EuclideanDomain.div_self hne
  have hder : ((Polynomial.X : F[X]) ^ m - 1).derivative =
      Polynomial.C (m : F) * Polynomial.X ^ (m - 1) := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one, sub_zero]
  have hpow : Polynomial.X * Polynomial.X ^ (m - 1) = (Polynomial.X : F[X]) ^ m := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hm]
  rw [genIdem_def, hdiv, mul_one, hder]
  have hpoly : Polynomial.C (m : F)⁻¹ * (Polynomial.X * (Polynomial.C (m : F) *
      Polynomial.X ^ (m - 1))) = Polynomial.X ^ m := by
    calc Polynomial.C (m : F)⁻¹ * (Polynomial.X * (Polynomial.C (m : F) * Polynomial.X ^ (m - 1)))
        = (Polynomial.C (m : F)⁻¹ * Polynomial.C (m : F)) *
            (Polynomial.X * Polynomial.X ^ (m - 1)) := by ring
      _ = Polynomial.X ^ m := by
          rw [← Polynomial.C_mul, inv_mul_cancel₀ hmF, Polynomial.C_1, one_mul, hpow]
  rw [hpoly, cyclicMk_X_pow]

/-- Multiplicative-to-sum additivity of generating idempotents: for $g_1 g_2 \mid X^m - 1$,
$e_{g_1 g_2}(x) = e_{g_1}(x) + e_{g_2}(x)$. -/
theorem genIdem_mul {m : ℕ} (hm : 0 < m) {g₁ g₂ : F[X]}
    (hdvd : g₁ * g₂ ∣ Polynomial.X ^ m - 1) :
    genIdem F m (g₁ * g₂) = genIdem F m g₁ + genIdem F m g₂ := by
  obtain ⟨h, hh⟩ := hdvd
  have hne : (Polynomial.X : F[X]) ^ m - 1 ≠ 0 := X_pow_sub_one_ne_zero hm
  have hg₁ : g₁ ≠ 0 := fun h0 ↦ hne (by rw [hh, h0, zero_mul, zero_mul])
  have hg₂ : g₂ ≠ 0 := fun h0 ↦ hne (by rw [hh, h0, mul_zero, zero_mul])
  have hg₁₂ : g₁ * g₂ ≠ 0 := mul_ne_zero hg₁ hg₂
  have hdiv₁₂ : ((Polynomial.X : F[X]) ^ m - 1) / (g₁ * g₂) = h := by
    rw [hh, mul_div_cancel_left₀ h hg₁₂]
  have hdiv₁ : ((Polynomial.X : F[X]) ^ m - 1) / g₁ = g₂ * h := by
    rw [hh, mul_assoc, mul_div_cancel_left₀ (g₂ * h) hg₁]
  have hdiv₂ : ((Polynomial.X : F[X]) ^ m - 1) / g₂ = g₁ * h := by
    have hh' : (Polynomial.X : F[X]) ^ m - 1 = g₂ * (g₁ * h) := by rw [hh]; ring
    rw [hh', mul_div_cancel_left₀ (g₁ * h) hg₂]
  rw [genIdem_def, genIdem_def, genIdem_def, ← map_add, hdiv₁₂, hdiv₁, hdiv₂,
    Polynomial.derivative_mul]
  congr 1
  ring

/-- For any divisor $g \mid X^m - 1$ with $(m : F) \neq 0$, the generating idempotents of $g$ and
$(X^m - 1)/g$ sum to $1$. -/
theorem genIdem_add_quot {m : ℕ} (hm : 0 < m) (hmF : (m : F) ≠ 0) {g : F[X]}
    (hg : g ∣ Polynomial.X ^ m - 1) :
    genIdem F m g + genIdem F m ((Polynomial.X ^ m - 1) / g) = 1 := by
  have hne : (Polynomial.X : F[X]) ^ m - 1 ≠ 0 := X_pow_sub_one_ne_zero hm
  have hg0 : g ≠ 0 := fun h0 ↦ hne (by obtain ⟨q, hq⟩ := hg; rw [hq, h0, zero_mul])
  have hmul : g * ((Polynomial.X ^ m - 1) / g) = Polynomial.X ^ m - 1 :=
    EuclideanDomain.mul_div_cancel' hg0 hg
  have hdvd : g * ((Polynomial.X ^ m - 1) / g) ∣ Polynomial.X ^ m - 1 := ⟨1, by rw [mul_one, hmul]⟩
  rw [← genIdem_mul hm hdvd, hmul, genIdem_X_pow_sub_one hm hmF]

/-- For any divisor $g \mid X^m - 1$, the generating idempotents of $g$ and $(X^m - 1)/g$ are
orthogonal in $F[X]/(X^m - 1)$. -/
theorem genIdem_mul_quot_eq_zero {m : ℕ} (hm : 0 < m) {g : F[X]}
    (hg : g ∣ Polynomial.X ^ m - 1) :
    genIdem F m g * genIdem F m ((Polynomial.X ^ m - 1) / g) = 0 := by
  have hne : (Polynomial.X : F[X]) ^ m - 1 ≠ 0 := X_pow_sub_one_ne_zero hm
  have hg0 : g ≠ 0 := fun h0 ↦ hne (by obtain ⟨q, hq⟩ := hg; rw [hq, h0, zero_mul])
  set f := (Polynomial.X ^ m - 1) / g
  have hmul : g * f = Polynomial.X ^ m - 1 := EuclideanDomain.mul_div_cancel' hg0 hg
  have hf0 : f ≠ 0 := fun h0 ↦ hne (by rw [← hmul, h0, mul_zero])
  have hdiv_f : ((Polynomial.X : F[X]) ^ m - 1) / f = g := by
    rw [← hmul, mul_comm g f, mul_div_cancel_left₀ g hf0]
  rw [genIdem_def, genIdem_def, hdiv_f, ← map_mul]
  have hdvd : (Polynomial.X : F[X]) ^ m - 1 ∣
      (Polynomial.C (m : F)⁻¹ * (Polynomial.X * g.derivative) * f) *
        (Polynomial.C (m : F)⁻¹ * (Polynomial.X * f.derivative) * g) := by
    refine ⟨Polynomial.C (m : F)⁻¹ * (Polynomial.X * g.derivative) *
      (Polynomial.C (m : F)⁻¹ * (Polynomial.X * f.derivative)), ?_⟩
    calc (Polynomial.C (m : F)⁻¹ * (Polynomial.X * g.derivative) * f) *
            (Polynomial.C (m : F)⁻¹ * (Polynomial.X * f.derivative) * g)
        = (g * f) * (Polynomial.C (m : F)⁻¹ * (Polynomial.X * g.derivative) *
            (Polynomial.C (m : F)⁻¹ * (Polynomial.X * f.derivative))) := by ring
      _ = (Polynomial.X ^ m - 1) * _ := by rw [hmul]
  rw [cyclicMk_def, ← map_zero (Ideal.Quotient.mk _), Ideal.Quotient.eq, sub_zero]
  exact Ideal.mem_span_singleton.mpr hdvd

/-- For any divisor $g \mid X^m - 1$ with $(m : F) \neq 0$, `genIdem F m g` is idempotent. -/
theorem genIdem_isIdempotentElem {m : ℕ} (hm : 0 < m) (hmF : (m : F) ≠ 0) {g : F[X]}
    (hg : g ∣ Polynomial.X ^ m - 1) :
    IsIdempotentElem (genIdem F m g) := by
  rw [IsIdempotentElem]
  have hsum := genIdem_add_quot hm hmF hg
  have hmul := genIdem_mul_quot_eq_zero hm hg
  calc genIdem F m g * genIdem F m g
      = genIdem F m g * (genIdem F m g + genIdem F m ((Polynomial.X ^ m - 1) / g)) := by
          rw [mul_add, hmul, add_zero]
    _ = genIdem F m g := by rw [hsum, mul_one]

/-- For $g \mid X^m - 1$, `genIdem F m g` generates the principal ideal $((X^m - 1)/g)$ in
$F[X]/(X^m - 1)$. -/
theorem ideal_span_genIdem {m : ℕ} (hm : 0 < m) (hmF : (m : F) ≠ 0) {g : F[X]}
    (hg : g ∣ Polynomial.X ^ m - 1) :
    Ideal.span ({genIdem F m g} : Set (CyclicQuotAlgebra F m)) =
      Ideal.span ({cyclicMk F m ((Polynomial.X ^ m - 1) / g)} : Set (CyclicQuotAlgebra F m)) := by
  have hne : (Polynomial.X : F[X]) ^ m - 1 ≠ 0 := X_pow_sub_one_ne_zero hm
  have hg0 : g ≠ 0 := fun h0 ↦ hne (by obtain ⟨q, hq⟩ := hg; rw [hq, h0, zero_mul])
  set f := (Polynomial.X ^ m - 1) / g
  have hmul : g * f = Polynomial.X ^ m - 1 := EuclideanDomain.mul_div_cancel' hg0 hg
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    refine ⟨cyclicMk F m (Polynomial.C (m : F)⁻¹ * (Polynomial.X * g.derivative)), ?_⟩
    rw [genIdem_def, ← map_mul, mul_comm]
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    refine ⟨cyclicMk F m f, ?_⟩
    have hsum := genIdem_add_quot hm hmF hg
    have hf0 : f ≠ 0 := fun h0 ↦ hne (by rw [← hmul, h0, mul_zero])
    have hdiv_f : ((Polynomial.X : F[X]) ^ m - 1) / f = g := by
      rw [← hmul, mul_comm g f, mul_div_cancel_left₀ g hf0]
    have hzero : cyclicMk F m f * genIdem F m f = 0 := by
      rw [genIdem_def, hdiv_f, ← map_mul]
      have hdvd : (Polynomial.X : F[X]) ^ m - 1 ∣
          f * (Polynomial.C (m : F)⁻¹ * (Polynomial.X * f.derivative) * g) := by
        refine ⟨Polynomial.C (m : F)⁻¹ * (Polynomial.X * f.derivative), ?_⟩
        calc f * (Polynomial.C (m : F)⁻¹ * (Polynomial.X * f.derivative) * g)
            = (g * f) * (Polynomial.C (m : F)⁻¹ * (Polynomial.X * f.derivative)) := by ring
          _ = (Polynomial.X ^ m - 1) * _ := by rw [hmul]
      rw [cyclicMk_def, ← map_zero (Ideal.Quotient.mk _), Ideal.Quotient.eq, sub_zero]
      exact Ideal.mem_span_singleton.mpr hdvd
    calc cyclicMk F m f = cyclicMk F m f * 1 := (mul_one _).symm
      _ = cyclicMk F m f * (genIdem F m g + genIdem F m f) := by rw [hsum]
      _ = cyclicMk F m f * genIdem F m g := by rw [mul_add, hzero, add_zero]
      _ = genIdem F m g * cyclicMk F m f := mul_comm _ _

/-- Generating idempotents of divisors $g_1, g_2$ with $g_1 g_2 \mid X^m - 1$ are orthogonal in
odd characteristic. -/
theorem genIdem_mul_eq_zero_of_mul_dvd {m : ℕ} (hm : 0 < m) (hmF : (m : F) ≠ 0)
    (h2 : (2 : F) ≠ 0) {g₁ g₂ : F[X]} (hdvd : g₁ * g₂ ∣ Polynomial.X ^ m - 1) :
    genIdem F m g₁ * genIdem F m g₂ = 0 := by
  have hg₁ : g₁ ∣ Polynomial.X ^ m - 1 := dvd_trans (dvd_mul_right g₁ g₂) hdvd
  have hg₂ : g₂ ∣ Polynomial.X ^ m - 1 := dvd_trans (dvd_mul_left g₂ g₁) hdvd
  have h1 := genIdem_isIdempotentElem hm hmF hg₁
  have h2i := genIdem_isIdempotentElem hm hmF hg₂
  have h12 := genIdem_isIdempotentElem hm hmF hdvd
  rw [IsIdempotentElem, genIdem_mul hm hdvd] at h12
  have hcomm : genIdem F m g₂ * genIdem F m g₁ = genIdem F m g₁ * genIdem F m g₂ := mul_comm _ _
  have hsum : (genIdem F m g₁ + genIdem F m g₂) * (genIdem F m g₁ + genIdem F m g₂) =
      genIdem F m g₁ + genIdem F m g₂ + 2 * (genIdem F m g₁ * genIdem F m g₂) := by
    calc (genIdem F m g₁ + genIdem F m g₂) * (genIdem F m g₁ + genIdem F m g₂)
        = genIdem F m g₁ * genIdem F m g₁ + genIdem F m g₂ * genIdem F m g₂ +
            genIdem F m g₁ * genIdem F m g₂ + genIdem F m g₂ * genIdem F m g₁ := by ring
      _ = genIdem F m g₁ + genIdem F m g₂ + 2 * (genIdem F m g₁ * genIdem F m g₂) := by
          rw [h1.eq, h2i.eq, hcomm]; ring
  rw [hsum] at h12
  have h2mul :
      (algebraMap F (CyclicQuotAlgebra F m) 2) * (genIdem F m g₁ * genIdem F m g₂) = 0 := by
    simp only [map_ofNat]
    linear_combination h12
  have hinv := congrArg (algebraMap F (CyclicQuotAlgebra F m) 2⁻¹ * ·) h2mul
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ h2, map_one, one_mul, mul_zero] at hinv
  exact hinv

/-- Finite-product additivity of generating idempotents in $F[X]/(X^m - 1)$. -/
theorem sum_genIdem_eq_genIdem_prod {ι : Type*} (s : Finset ι) {m : ℕ} (hm : 0 < m)
    (p : ι → F[X]) (hdvd : (∏ i ∈ s, p i) ∣ Polynomial.X ^ m - 1) :
    ∑ i ∈ s, genIdem F m (p i) = genIdem F m (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd ⊢
    rw [Finset.sum_insert ha, genIdem_mul hm hdvd,
      ih (dvd_trans (dvd_mul_left _ _) hdvd)]

/-- Partition of unity in $F[X]/(X^m - 1)$ across any factorization of $X^m - 1$. -/
theorem sum_genIdem_eq_one {ι : Type*} (s : Finset ι) {m : ℕ} (hm : 0 < m) (hmF : (m : F) ≠ 0)
    (p : ι → F[X]) (hprod : ∏ i ∈ s, p i = Polynomial.X ^ m - 1) :
    ∑ i ∈ s, genIdem F m (p i) = 1 := by
  rw [sum_genIdem_eq_genIdem_prod s hm p (hprod ▸ dvd_rfl), hprod, genIdem_X_pow_sub_one hm hmF]

/-- Evaluation homomorphism $F[X]/(X^m - 1) \to_a[F] E$ at an $m$-th root of unity
$\alpha \in E$. -/
noncomputable def evalCyclicQuot {E : Type*} [Field E] [Algebra F E] {m : ℕ}
    (α : E) (hα : α ^ m = 1) : CyclicQuotAlgebra F m →ₐ[F] E :=
  Ideal.Quotient.liftₐ (Ideal.span ({(Polynomial.X : F[X]) ^ m - 1} : Set F[X]))
    (Polynomial.aeval α) fun p hp ↦ by
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      simp [map_mul, map_sub, map_pow, hα]

@[simp]
theorem evalCyclicQuot_cyclicMk {E : Type*} [Field E] [Algebra F E] {m : ℕ}
    (α : E) (hα : α ^ m = 1) (p : F[X]) :
    evalCyclicQuot α hα (cyclicMk F m p) = Polynomial.aeval α p := rfl

/-- Evaluating `genIdem F m g` at a root $\alpha$ of $g$ yields $1$. -/
theorem evalCyclicQuot_genIdem_of_aeval_eq_zero {E : Type*} [Field E] [Algebra F E]
    {m : ℕ} (hm : 0 < m) (hmF : (m : F) ≠ 0) {g : F[X]} (hg : g ∣ Polynomial.X ^ m - 1)
    {α : E} (hαm : α ^ m = 1) (hαg : Polynomial.aeval α g = 0) :
    evalCyclicQuot α hαm (genIdem F m g) = 1 := by
  have hne : (Polynomial.X : F[X]) ^ m - 1 ≠ 0 := X_pow_sub_one_ne_zero hm
  have hg0 : g ≠ 0 := fun h0 ↦ hne (by obtain ⟨q, hq⟩ := hg; rw [hq, h0, zero_mul])
  set f := (Polynomial.X ^ m - 1) / g
  have hmul : g * f = Polynomial.X ^ m - 1 := EuclideanDomain.mul_div_cancel' hg0 hg
  have hf0 : f ≠ 0 := fun h0 ↦ hne (by rw [← hmul, h0, mul_zero])
  have hdiv_f : ((Polynomial.X : F[X]) ^ m - 1) / f = g := by
    rw [← hmul, mul_comm g f, mul_div_cancel_left₀ g hf0]
  have hf_zero : evalCyclicQuot α hαm (genIdem F m f) = 0 := by
    rw [genIdem_def, hdiv_f, evalCyclicQuot_cyclicMk]
    simp [map_mul, hαg]
  have hsum := congrArg (evalCyclicQuot α hαm) (genIdem_add_quot hm hmF hg)
  rw [map_add, map_one, hf_zero, add_zero] at hsum
  exact hsum

/-- Evaluating `genIdem F m g` at an $m$-th root of unity $\alpha$ that is not a root of $g$
yields $0$. -/
theorem evalCyclicQuot_genIdem_of_aeval_ne_zero {E : Type*} [Field E] [Algebra F E]
    {m : ℕ} (hm : 0 < m) {g : F[X]} (hg : g ∣ Polynomial.X ^ m - 1)
    {α : E} (hαm : α ^ m = 1) (hαg : Polynomial.aeval α g ≠ 0) :
    evalCyclicQuot α hαm (genIdem F m g) = 0 := by
  have hne : (Polynomial.X : F[X]) ^ m - 1 ≠ 0 := X_pow_sub_one_ne_zero hm
  have hg0 : g ≠ 0 := fun h0 ↦ hne (by obtain ⟨q, hq⟩ := hg; rw [hq, h0, zero_mul])
  have hmul : g * ((Polynomial.X ^ m - 1) / g) = Polynomial.X ^ m - 1 :=
    EuclideanDomain.mul_div_cancel' hg0 hg
  have hev : Polynomial.aeval α g * Polynomial.aeval α ((Polynomial.X ^ m - 1) / g) = 0 := by
    rw [← map_mul, hmul]
    simp [map_sub, map_pow, hαm]
  have hquot_zero : Polynomial.aeval α ((Polynomial.X ^ m - 1) / g) = 0 :=
    (mul_eq_zero.mp hev).resolve_left hαg
  rw [genIdem_def, evalCyclicQuot_cyclicMk]
  simp [map_mul, hquot_zero]

/-- In any commutative ring, an ideal has at most one idempotent generator. -/
theorem eq_of_isIdempotentElem_of_ideal_span_eq {R : Type*} [CommRing R] {e₁ e₂ : R}
    (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂)
    (hspan : Ideal.span ({e₁} : Set R) = Ideal.span ({e₂} : Set R)) : e₁ = e₂ := by
  have h12 : e₁ ∈ Ideal.span ({e₂} : Set R) := hspan ▸ Ideal.subset_span rfl
  have h21 : e₂ ∈ Ideal.span ({e₁} : Set R) := hspan.symm ▸ Ideal.subset_span rfl
  rw [Ideal.mem_span_singleton] at h12 h21
  obtain ⟨r, hr⟩ := h12
  obtain ⟨s, hs⟩ := h21
  calc e₁ = e₂ * r := hr
    _ = (e₂ * e₂) * r := by rw [he₂.eq]
    _ = e₂ * (e₂ * r) := by ring
    _ = (e₁ * s) * e₁ := by rw [← hs, ← hr]
    _ = (e₁ * e₁) * s := by ring
    _ = e₁ * s := by rw [he₁.eq]
    _ = e₂ := hs.symm

private lemma aeval_poly_eq_comp (p q : F[X]) : Polynomial.aeval q p = p.comp q := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => rw [map_add, ih₁, ih₂, Polynomial.add_comp]
  | monomial n c =>
    simp [Polynomial.aeval_monomial, Polynomial.monomial_comp]

end CyclicIdem

/-- The inversion automorphism $\bar{X} \mapsto \bar{X}^{m-1}$ of $F[X]/(X^m - 1)$. -/
noncomputable def cyclicRevHom (F : Type*) [Field F] (m : ℕ) :
    CyclicQuotAlgebra F m →ₐ[F] CyclicQuotAlgebra F m :=
  Ideal.Quotient.liftₐ (Ideal.span ({(Polynomial.X : F[X]) ^ m - 1} : Set F[X]))
    ((cyclicMk F m).comp (Polynomial.aeval (Polynomial.X ^ (m - 1)))) fun p hp ↦ by
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · have hpow : (cyclicMk F m Polynomial.X ^ (m - 1)) ^ m = 1 := by
          rw [← pow_mul, mul_comm (m - 1) m, pow_mul, ← map_pow, cyclicMk_X_pow, one_pow]
        simp only [AlgHom.comp_apply, map_mul, map_sub, map_pow, Polynomial.aeval_X,
          map_one, hpow, sub_self, zero_mul]

section CyclicRev

variable {F : Type*} [Field F]

@[simp]
theorem cyclicRevHom_cyclicMk (m : ℕ) (p : F[X]) :
    cyclicRevHom F m (cyclicMk F m p) = cyclicMk F m (p.comp (Polynomial.X ^ (m - 1))) := by
  change (cyclicMk F m) (Polynomial.aeval (Polynomial.X ^ (m - 1)) p) = _
  rw [aeval_poly_eq_comp]

/-- The inversion automorphism `cyclicRevHom F m` is an involution for $m > 0$. -/
theorem cyclicRevHom_invol {m : ℕ} (hm : 0 < m) (z : CyclicQuotAlgebra F m) :
    cyclicRevHom F m (cyclicRevHom F m z) = z := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  change cyclicRevHom F m (cyclicRevHom F m (cyclicMk F m p)) = cyclicMk F m p
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, map_add, map_add, ih₁, ih₂]
  | monomial k c =>
    have hx : cyclicMk F m (Polynomial.X ^ ((m - 1) * (m - 1))) = cyclicMk F m Polynomial.X := by
      rcases eq_or_ne m 1 with rfl | hm1
      · have h1 : cyclicMk F 1 Polynomial.X = 1 := by
          simpa using cyclicMk_X_pow (F := F) 1
        simp [h1]
      · have hm2 : 2 ≤ m := by omega
        have heq : (m - 1) * (m - 1) = (m - 2) * m + 1 := by
          zify [show 1 ≤ m by omega, hm2]
          ring
        have hpow : cyclicMk F m (Polynomial.X ^ ((m - 2) * m)) = 1 := by
          rw [mul_comm (m - 2) m, pow_mul, map_pow, cyclicMk_X_pow, one_pow]
        rw [heq, pow_add, pow_one, map_mul, hpow, one_mul]
    rw [cyclicRevHom_cyclicMk, cyclicRevHom_cyclicMk]
    have hcomp : ((Polynomial.monomial k c : F[X]).comp (Polynomial.X ^ (m - 1))).comp
        (Polynomial.X ^ (m - 1)) = Polynomial.C c * (Polynomial.X ^ ((m - 1) * (m - 1))) ^ k := by
      simp only [Polynomial.monomial_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp]
      rw [← pow_mul, ← pow_mul, ← mul_assoc, pow_mul]
    rw [hcomp, map_mul, map_pow, hx, ← map_pow, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]

private lemma cyclicMk_comp_X_pow_sub_one_eq_mul_reverse {m : ℕ} (hm : 0 < m) (f : F[X]) :
    cyclicMk F m (f.comp (Polynomial.X ^ (m - 1))) =
      cyclicMk F m (Polynomial.X ^ ((m - 1) * f.natDegree) * f.reverse) := by
  have has : f =
      ∑ i ∈ Finset.range (f.natDegree + 1), Polynomial.C (f.coeff i) * Polynomial.X ^ i := by
    simpa [Polynomial.C_mul_X_pow_eq_monomial] using f.as_sum_range
  have h1 : f.comp (Polynomial.X ^ (m - 1)) =
      (∑ i ∈ Finset.range (f.natDegree + 1), Polynomial.C (f.coeff i) * Polynomial.X ^ i).comp
        (Polynomial.X ^ (m - 1)) :=
    congrArg (·.comp (Polynomial.X ^ (m - 1))) has
  have h2 : f.reverse =
      Polynomial.reflect f.natDegree
        (∑ i ∈ Finset.range (f.natDegree + 1), Polynomial.C (f.coeff i) * Polynomial.X ^ i) :=
    congrArg (Polynomial.reflect f.natDegree) has
  rw [h1, h2, finset_sum_comp_aux, reflect_sum_aux, Finset.mul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul,
    Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le hi_le,
    mul_left_comm (Polynomial.X ^ _), ← pow_add, map_mul, map_mul]
  congr 1
  have hexp : (m - 1) * f.natDegree + (f.natDegree - i) = m * (f.natDegree - i) + (m - 1) * i := by
    zify [hm, hi_le]
    ring
  rw [hexp, pow_add, map_mul]
  conv_rhs => arg 1; rw [pow_mul, map_pow, cyclicMk_X_pow, one_pow]
  rw [one_mul]

/-- Conjugation by $\bar{X} \mapsto \bar{X}^{m-1}$ sends $e_g(x)$ to $e_{g^*}(x)$. -/
theorem cyclicRevHom_genIdem {m : ℕ} (hm : 0 < m) (hmF : (m : F) ≠ 0) {g : F[X]}
    (hg : g ∣ Polynomial.X ^ m - 1) :
    cyclicRevHom F m (genIdem F m g) = genIdem F m (reciprocal g) := by
  have hne : (Polynomial.X : F[X]) ^ m - 1 ≠ 0 := X_pow_sub_one_ne_zero hm
  have hg_ne : g ≠ 0 := fun h0 ↦ hne (by obtain ⟨q, hq⟩ := hg; rw [hq, h0, zero_mul])
  have hX0 : ((Polynomial.X : F[X]) ^ m - 1).coeff 0 ≠ 0 := by
    rw [coeff_zero_X_pow_sub_one hm]; exact neg_ne_zero.mpr one_ne_zero
  have hg0 : g.coeff 0 ≠ 0 := coeff_zero_ne_zero_of_dvd hg hX0
  have hrg_dvd : reciprocal g ∣ Polynomial.X ^ m - 1 := by
    rw [← reciprocal_X_pow_sub_one hm, reciprocal_dvd_reciprocal_iff hg0 hX0]
    exact hg
  have he1 : IsIdempotentElem (cyclicRevHom F m (genIdem F m g)) :=
    (genIdem_isIdempotentElem hm hmF hg).map (cyclicRevHom F m)
  have he2 : IsIdempotentElem (genIdem F m (reciprocal g)) :=
    genIdem_isIdempotentElem hm hmF hrg_dvd
  apply eq_of_isIdempotentElem_of_ideal_span_eq he1 he2
  rw [ideal_span_genIdem hm hmF hrg_dvd]
  set f := (Polynomial.X ^ m - 1) / g
  have hfg_mul : g * f = Polynomial.X ^ m - 1 := EuclideanDomain.mul_div_cancel' hg_ne hg
  have hf_dvd : f ∣ Polynomial.X ^ m - 1 := ⟨g, by rw [mul_comm, hfg_mul]⟩
  have hf0 : f.coeff 0 ≠ 0 := coeff_zero_ne_zero_of_dvd hf_dvd hX0
  have hfg : f * g = Polynomial.X ^ m - 1 := by rw [mul_comm, hfg_mul]
  have hrf_rg : reciprocal f * reciprocal g = Polynomial.X ^ m - 1 := by
    rw [← reciprocal_mul, hfg, reciprocal_X_pow_sub_one hm]
  have hrg_ne : reciprocal g ≠ 0 := fun h0 ↦ hne (by rw [← hrf_rg, h0, mul_zero])
  have hquot : ((Polynomial.X : F[X]) ^ m - 1) / reciprocal g = reciprocal f := by
    rw [← hrf_rg, mul_div_cancel_right₀ (reciprocal f) hrg_ne]
  rw [hquot]
  have hspan_f := congrArg (Ideal.map (cyclicRevHom F m).toRingHom)
    (ideal_span_genIdem hm hmF hg)
  rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton] at hspan_f
  change Ideal.span {cyclicRevHom F m (genIdem F m g)} =
    Ideal.span {cyclicRevHom F m (cyclicMk F m ((Polynomial.X ^ m - 1) / g))} at hspan_f
  rw [hspan_f, cyclicRevHom_cyclicMk, cyclicMk_comp_X_pow_sub_one_eq_mul_reverse hm f]
  have hrel : cyclicMk F m (Polynomial.X ^ ((m - 1) * f.natDegree) * f.reverse) =
      cyclicMk F m (Polynomial.C (f.coeff 0) * Polynomial.X ^ ((m - 1) * f.natDegree)) *
        cyclicMk F m (reciprocal f) := by
    rw [← map_mul]
    congr 1
    rw [reciprocal_def]
    calc Polynomial.X ^ ((m - 1) * f.natDegree) * f.reverse
        = (Polynomial.C (f.coeff 0) * Polynomial.C (f.coeff 0)⁻¹) *
            (Polynomial.X ^ ((m - 1) * f.natDegree) * f.reverse) := by
          rw [← Polynomial.C_mul, mul_inv_cancel₀ hf0, Polynomial.C_1, one_mul]
      _ = Polynomial.C (f.coeff 0) * Polynomial.X ^ ((m - 1) * f.natDegree) *
            (Polynomial.C (f.coeff 0)⁻¹ * f.reverse) := by ring
  rw [hrel]
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact ⟨cyclicMk F m (Polynomial.C (f.coeff 0) * Polynomial.X ^ ((m - 1) * f.natDegree)),
      mul_comm _ _⟩
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    refine ⟨cyclicMk F m (Polynomial.C (f.coeff 0)⁻¹ * Polynomial.X ^ f.natDegree), ?_⟩
    have hunit : cyclicMk F m ((Polynomial.C (f.coeff 0) * Polynomial.X ^ ((m - 1) * f.natDegree)) *
        (Polynomial.C (f.coeff 0)⁻¹ * Polynomial.X ^ f.natDegree)) = 1 := by
      have hpoly : (Polynomial.C (f.coeff 0) * Polynomial.X ^ ((m - 1) * f.natDegree)) *
          (Polynomial.C (f.coeff 0)⁻¹ * Polynomial.X ^ f.natDegree) =
          Polynomial.X ^ (m * f.natDegree) := by
        calc (Polynomial.C (f.coeff 0) * Polynomial.X ^ ((m - 1) * f.natDegree)) *
                (Polynomial.C (f.coeff 0)⁻¹ * Polynomial.X ^ f.natDegree)
            = (Polynomial.C (f.coeff 0) * Polynomial.C (f.coeff 0)⁻¹) *
                (Polynomial.X ^ ((m - 1) * f.natDegree) * Polynomial.X ^ f.natDegree) := by ring
          _ = Polynomial.X ^ ((m - 1) * f.natDegree + f.natDegree) := by
              rw [← Polynomial.C_mul, mul_inv_cancel₀ hf0, Polynomial.C_1, one_mul, ← pow_add]
          _ = Polynomial.X ^ (m * f.natDegree) := by
              congr 1; zify [hm]; ring
      rw [hpoly, pow_mul, map_pow, cyclicMk_X_pow, one_pow]
    rw [mul_comm (cyclicMk F m (Polynomial.C (f.coeff 0) * _)), mul_assoc, ← map_mul, hunit,
      mul_one]

end CyclicRev

end Papers.arxiv_2501_01502
