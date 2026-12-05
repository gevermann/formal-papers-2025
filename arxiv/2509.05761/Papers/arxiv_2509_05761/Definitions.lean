module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Spivey-type
   recurrence relation for fully degenerate Bell polynomials", arXiv:2509.05761v1,
   https://arxiv.org/abs/2509.05761v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.FullyDegenerateBell
public import PaperLib.Combinatorics.Enumerative.TwoVarFubini

/-!
# Definitions and Defining Specializations

1-to-1 recalls of the canonical polynomial carriers and defining boundary/classical specializations
from Section 1 of Taekyun Kim and Dae San Kim,
*Spivey-type recurrence relation for fully degenerate Bell polynomials* (`arXiv:2509.05761v1`).

## Main declarations

- `Papers.arxiv_2509_05761.bellPoly`: classical Bell polynomials $\phi_n(x)$ (Eq. (8)), recalled
  from `Combinatorics.touchardBellPoly`.
- `Papers.arxiv_2509_05761.fullyDegenerateBellPoly`,
  `Papers.arxiv_2509_05761.fullyDegenerateBellNum`,
  `Papers.arxiv_2509_05761.fullyDegenerateBellPolynomial`:
  fully degenerate Bell polynomials $\mathrm{Bel}_{n,\lambda}(x)$ (Eq. (9)) and numbers
  $\mathrm{Bel}_{n,\lambda} = \mathrm{Bel}_{n,\lambda}(1)$ (Eq. (10)).
- `Papers.arxiv_2509_05761.twoVarDegFubiniPoly`,
  `Papers.arxiv_2509_05761.twoVarFubiniPoly`:
  two-variable higher-order degenerate Fubini polynomials $F_{n,\lambda}^{(\alpha)}(x, y)$
  (Eq. (11)) and classical counterparts $F_n^{(\alpha)}(x, y)$, with $x = 0$ (Eq. (12)), $y = 0$,
  and $(\alpha, y) = (1, 0)$ (Eqs. (13)--(14)) specializations.
-/

@[expose] public section

namespace Papers.arxiv_2509_05761

open Finset Polynomial

section BellPolynomials

variable {A : Type*} [CommRing A]

/-- Classical Bell polynomial $\phi_n(x) = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k} x^k$
(Eq. (8)), recalled from `Combinatorics.touchardBellPoly`. -/
abbrev bellPoly {R : Type*} [Semiring R] (x : R) (n : ℕ) : R :=
  Combinatorics.touchardBellPoly n x

/-- Unfolding identity for classical Bell polynomials (Eq. (8)). -/
theorem bellPoly_def (x : A) (n : ℕ) :
    Combinatorics.touchardBellPoly n x =
      ∑ k ∈ Finset.range (n + 1), (n.stirlingSecond k : A) * x ^ k :=
  Combinatorics.touchardBellPoly_def n x

/-- Evaluating $\phi_n(x)$ at $x = 1$ yields the $n$-th Bell number $\phi_n = B_n$. -/
theorem bellPoly_one_right (n : ℕ) :
    Combinatorics.touchardBellPoly n (1 : A) = (Nat.bell n : A) := by
  rw [← Combinatorics.fullyDegenerateBellPoly_zero_left (1 : A) n]
  exact Combinatorics.fullyDegenerateBellNum_zero_left n

/-- Classical Bell polynomials equal the $\lambda = 0$ specialization of `degenerateBellPoly`. -/
theorem bellPoly_eq_degenerateBellPoly_zero (x : A) (n : ℕ) :
    Combinatorics.touchardBellPoly n x = degenerateBellPoly (0 : A) x n := by
  simp [Combinatorics.touchardBellPoly_def]

/-- Degenerate falling-factorial expansion into ordinary falling Pochhammer polynomials (Eq. (6)):
$(x)_{n,\lambda} = \sum_{k=0}^{n} {n \brace k}_\lambda (x)_k$. -/
theorem degenerateDescFactorial_eq_sum_degStirlingSecond (lam x : A) (n : ℕ) :
    degenerateDescFactorial lam x n =
      ∑ k ∈ Finset.range (n + 1),
        degenerateStirlingSecond lam n k * (descPochhammer A k).eval x :=
  degenerateDescFactorial_eq_sum_degenerateStirlingSecond lam x n

/-- Fully degenerate Bell polynomial
$\mathrm{Bel}_{n,\lambda}(x) = \sum_{k=0}^{n} {n \brace k}_\lambda (1)_{k,\lambda} x^k$ (Eq. (9)),
recalled from `Combinatorics.fullyDegenerateBellPoly`. -/
abbrev fullyDegenerateBellPoly (lam x : A) (n : ℕ) : A :=
  Combinatorics.fullyDegenerateBellPoly lam x n

/-- Unfolding identity for `Combinatorics.fullyDegenerateBellPoly` (Eq. (9)). -/
theorem fullyDegenerateBellPoly_def (lam x : A) (n : ℕ) :
    Combinatorics.fullyDegenerateBellPoly lam x n =
      ∑ k ∈ Finset.range (n + 1),
        degenerateStirlingSecond lam n k * degenerateDescFactorial lam 1 k * x ^ k :=
  Combinatorics.fullyDegenerateBellPoly_def lam x n

/-- Fully degenerate Bell number $\mathrm{Bel}_{n,\lambda} = \mathrm{Bel}_{n,\lambda}(1)$,
recalled from `Combinatorics.fullyDegenerateBellNum`. -/
abbrev fullyDegenerateBellNum (lam : A) (n : ℕ) : A :=
  Combinatorics.fullyDegenerateBellNum lam n

/-- Unfolding identity for `Combinatorics.fullyDegenerateBellNum`. -/
theorem fullyDegenerateBellNum_def (lam : A) (n : ℕ) :
    Combinatorics.fullyDegenerateBellNum lam n =
      Combinatorics.fullyDegenerateBellPoly lam 1 n :=
  Combinatorics.fullyDegenerateBellNum_def lam n

variable (A) in
/-- Polynomial version $\mathrm{Bel}_{n,\lambda}(X) \in A[X]$, recalled from
`Polynomial.fullyDegenerateBell`. -/
noncomputable abbrev fullyDegenerateBellPolynomial (lam : A) (n : ℕ) : A[X] :=
  Polynomial.fullyDegenerateBell A lam n

/-- Evaluating `Polynomial.fullyDegenerateBell A lam n` at `x` yields
`Combinatorics.fullyDegenerateBellPoly lam x n`. -/
theorem eval_fullyDegenerateBellPolynomial (lam x : A) (n : ℕ) :
    (Polynomial.fullyDegenerateBell A lam n).eval x =
      Combinatorics.fullyDegenerateBellPoly lam x n :=
  Polynomial.eval_fullyDegenerateBell lam x n

/-- Classical specialization at $\lambda = 0$: $\mathrm{Bel}_{n,0}(x) = \phi_n(x)$. -/
theorem fullyDegenerateBellPoly_zero_left (x : A) (n : ℕ) :
    Combinatorics.fullyDegenerateBellPoly (0 : A) x n = Combinatorics.touchardBellPoly n x :=
  Combinatorics.fullyDegenerateBellPoly_zero_left x n

/-- Classical Bell number specialization at $\lambda = 0$: $\mathrm{Bel}_{n,0} = \phi_n$. -/
theorem fullyDegenerateBellNum_zero_left (n : ℕ) :
    Combinatorics.fullyDegenerateBellNum (0 : A) n = (Nat.bell n : A) :=
  Combinatorics.fullyDegenerateBellNum_zero_left n

end BellPolynomials

section TwoVarFubini

variable {A : Type*} [CommRing A]

/-- Two-variable higher-order degenerate Fubini polynomial $F_{n,\lambda}^{(\alpha)}(x, y)$
(Eq. (11)), recalled from `Combinatorics.twoVarDegFubiniPoly`. -/
noncomputable abbrev twoVarDegFubiniPoly (lam alpha x y : A) (n : ℕ) : A :=
  Combinatorics.twoVarDegFubiniPoly lam alpha x y n

/-- Unfolding identity for `Combinatorics.twoVarDegFubiniPoly`. -/
theorem twoVarDegFubiniPoly_def (lam alpha x y : A) (n : ℕ) :
    Combinatorics.twoVarDegFubiniPoly lam alpha x y n =
      ∑ m ∈ Finset.range (n + 1), (n.choose m : A) *
        (∑ k ∈ Finset.range (m + 1),
          (ascPochhammer A k).eval alpha * degenerateStirlingSecond lam m k * x ^ k) *
        degenerateDescFactorial lam y (n - m) :=
  Combinatorics.twoVarDegFubiniPoly_def lam alpha x y n

/-- Two-variable higher-order classical Fubini polynomial $F_n^{(\alpha)}(x, y)$ (Eq. (11)),
recalled from `Combinatorics.twoVarFubiniPoly`. -/
noncomputable abbrev twoVarFubiniPoly (alpha x y : A) (n : ℕ) : A :=
  Combinatorics.twoVarFubiniPoly alpha x y n

/-- Unfolding identity for `Combinatorics.twoVarFubiniPoly`. -/
theorem twoVarFubiniPoly_def (alpha x y : A) (n : ℕ) :
    Combinatorics.twoVarFubiniPoly alpha x y n =
      ∑ m ∈ Finset.range (n + 1), (n.choose m : A) *
        (∑ k ∈ Finset.range (m + 1),
          (ascPochhammer A k).eval alpha * (m.stirlingSecond k : A) * x ^ k) *
        y ^ (n - m) :=
  Combinatorics.twoVarFubiniPoly_def alpha x y n

/-- Specialization at $\lambda = 0$: $F_{n,0}^{(\alpha)}(x, y) = F_n^{(\alpha)}(x, y)$. -/
theorem twoVarDegFubiniPoly_zero_left (alpha x y : A) (n : ℕ) :
    Combinatorics.twoVarDegFubiniPoly (0 : A) alpha x y n =
      Combinatorics.twoVarFubiniPoly alpha x y n :=
  Combinatorics.twoVarDegFubiniPoly_zero_left alpha x y n

/-- Specialization at $x = 0$: $F_{n,\lambda}^{(\alpha)}(0, y) = (y)_{n,\lambda}$ (Eq. (12)). -/
theorem twoVarDegFubiniPoly_zero_fst (lam alpha y : A) (n : ℕ) :
    Combinatorics.twoVarDegFubiniPoly lam alpha 0 y n = degenerateDescFactorial lam y n :=
  Combinatorics.twoVarDegFubiniPoly_zero_fst lam alpha y n

/-- Classical specialization at $x = 0$: $F_n^{(\alpha)}(0, y) = y^n$. -/
theorem twoVarFubiniPoly_zero_fst (alpha y : A) (n : ℕ) :
    Combinatorics.twoVarFubiniPoly alpha 0 y n = y ^ n :=
  Combinatorics.twoVarFubiniPoly_zero_fst alpha y n

/-- Specialization at $y = 0$:
$F_{n,\lambda}^{(\alpha)}(x, 0) =
\sum_{k=0}^{n} \langle \alpha \rangle_k {n \brace k}_\lambda x^k$. -/
theorem twoVarDegFubiniPoly_zero_snd (lam alpha x : A) (n : ℕ) :
    Combinatorics.twoVarDegFubiniPoly lam alpha x 0 n =
      ∑ k ∈ Finset.range (n + 1),
        (ascPochhammer A k).eval alpha * degenerateStirlingSecond lam n k * x ^ k :=
  Combinatorics.twoVarDegFubiniPoly_zero_snd lam alpha x n

/-- Classical specialization at $y = 0$:
$F_n^{(\alpha)}(x, 0) =
\sum_{k=0}^{n} \langle \alpha \rangle_k \genfrac{\{}{\}}{0pt}{}{n}{k} x^k$. -/
theorem twoVarFubiniPoly_zero_snd (alpha x : A) (n : ℕ) :
    Combinatorics.twoVarFubiniPoly alpha x 0 n =
      ∑ k ∈ Finset.range (n + 1),
        (ascPochhammer A k).eval alpha * (n.stirlingSecond k : A) * x ^ k :=
  Combinatorics.twoVarFubiniPoly_zero_snd alpha x n

/-- At $\alpha = 1, y = 0$, $F_{n,\lambda}^{(1)}(x, 0) = F_{n,\lambda}(x)$ (Eq. (14)). -/
theorem twoVarDegFubiniPoly_one_zero_snd (lam x : A) (n : ℕ) :
    Combinatorics.twoVarDegFubiniPoly lam 1 x 0 n = degenerateFubiniPoly lam x n :=
  Combinatorics.twoVarDegFubiniPoly_one_zero_snd lam x n

/-- At $\alpha = 1, y = 0$, $F_n^{(1)}(x, 0) = F_n(x)$ (Eq. (13)). -/
theorem twoVarFubiniPoly_one_zero_snd (x : A) (n : ℕ) :
    Combinatorics.twoVarFubiniPoly 1 x 0 n = fubiniPoly x n :=
  Combinatorics.twoVarFubiniPoly_one_zero_snd x n

/-- Natural-number order specialization $F_{n,\lambda}^{(r)}(x, 0)$. -/
theorem twoVarDegFubiniPoly_natCast_zero_snd (r : ℕ) (lam x : A) (n : ℕ) :
    Combinatorics.twoVarDegFubiniPoly lam (r : A) x 0 n =
      degenerateFubiniPolyOrder r lam x n :=
  Combinatorics.twoVarDegFubiniPoly_natCast_zero_snd r lam x n

end TwoVarFubini

end Papers.arxiv_2509_05761
