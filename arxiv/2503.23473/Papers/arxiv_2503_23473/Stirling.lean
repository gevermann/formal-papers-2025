module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Heterogeneous
   Stirling numbers and heterogeneous Bell polynomials", arXiv:2503.23473 (v1),
   https://arxiv.org/abs/2503.23473v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateBell
public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.Combinatorics.Enumerative.Stirling
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Heterogeneous Stirling Numbers of the First and Second Kinds

Algebraic and limiting properties of the degenerate rising factorial
$\langle x \rangle_{n, \lambda}$, the heterogeneous Stirling numbers of the second kind
$H_\lambda(n, k)$, the heterogeneous Stirling numbers of the first kind $G_\lambda(n, k)$, and the
unsigned degenerate Stirling numbers of the first kind ${n \brack k}_\lambda$ over arbitrary
commutative rings and commutative $\mathbb{Q}$-algebras.

## Main declarations

- `degenerateAscFactorial`, `degenerateAscPochhammer`: degenerate rising factorials
  $\langle x \rangle_{n, \lambda} = \prod_{k=0}^{n-1} (x + k\lambda)$, bridge to
  `degenerateDescFactorial (-lam)`, and Chu--Vandermonde addition law.
- `heterogeneousStirlingSecond`, `degenerateAscPochhammer_eq_sum_heterogeneousStirlingSecond`,
  `degenerateAscFactorial_eq_sum_heterogeneousStirlingSecond`,
  `heterogeneousStirlingSecond_zero_left`, `heterogeneousStirlingSecond_one_left`,
  `tendsto_heterogeneousStirlingSecond_zero`, `tendsto_heterogeneousStirlingSecond_one`:
  heterogeneous Stirling numbers of the second kind $H_\lambda(n, k)$, defining falling-factorial
  basis expansion, and limits $\lambda \to 0$ (Stirling numbers of the second kind) and
  $\lambda \to 1$ (Lah numbers).
- `factorial_mul_heterogeneousStirlingSecond_eq_sum`,
  `heterogeneousStirlingSecond_eq_inv_factorial_mul_sum`,
  `heterogeneousStirlingSecond_succ_succ`, `heterogeneousStirlingSecond_succ_of_pos`,
  `heterogeneousStirlingSecond_eq_sum_stirlingSecond_mul_stirlingFirst`: alternating-difference
  formula, triangular recurrence, and Stirling--Stirling sum representation.
- `heterogeneousStirlingFirst`, `descPochhammer_eq_sum_heterogeneousStirlingFirst`,
  `descPochhammer_eval_eq_sum_heterogeneousStirlingFirst`,
  `sum_heterogeneousStirlingSecond_mul_first`, `sum_heterogeneousStirlingFirst_mul_second`,
  `heterogeneousStirlingFirst_succ_succ`, `heterogeneousStirlingFirst_succ_of_pos`,
  `tendsto_heterogeneousStirlingFirst_zero`, `tendsto_heterogeneousStirlingFirst_one`:
  heterogeneous Stirling numbers of the first kind $G_\lambda(n, k)$, defining rising-factorial
  expansion, bidirectional matrix inversion with $H_\lambda$, triangular recurrence, and limits.
- `unsignedDegenerateStirlingFirst`,
  `lahNumber_eq_sum_degenerateStirlingSecond_mul_unsignedDegenerateStirlingFirst`,
  `lahNumber_eq_sum_heterogeneousStirlingSecond_mul_unsignedDegenerateStirlingFirst`:
  unsigned degenerate Stirling numbers of the first kind and convolution identities expressing
  Lah numbers and binomial products via degenerate and heterogeneous Stirling numbers.

## Source correspondence

Source file: `main.tex` (`arXiv:2503.23473v1`, Sections 1 and 2):

- Eq. `\eqref{9}`: `unsignedDegenerateStirlingFirst`,
  `ascPochhammer_eq_sum_unsignedDegenerateStirlingFirst`.
- Eq. `\eqref{13}`, `\eqref{14}`: `heterogeneousStirlingSecond`,
  `degenerateAscFactorial_eq_sum_heterogeneousStirlingSecond`,
  `heterogeneousStirlingSecond_zero_left`, `heterogeneousStirlingSecond_one_left`,
  `tendsto_heterogeneousStirlingSecond_zero`, `tendsto_heterogeneousStirlingSecond_one`.
- Eq. `\eqref{18}`, Theorem 2.2, Remark 2.3:
  `factorial_mul_heterogeneousStirlingSecond_eq_sum`,
  `heterogeneousStirlingSecond_eq_inv_factorial_mul_sum`,
  `factorial_mul_lahNumber_eq_alternating_sum`,
  `factorial_mul_stirlingSecond_eq_alternating_sum_ring`.
- Eq. `\eqref{19}`, `\eqref{20}`: `heterogeneousStirlingFirst`,
  `descPochhammer_eval_eq_sum_heterogeneousStirlingFirst`,
  `heterogeneousStirlingFirst_zero_left`, `heterogeneousStirlingFirst_one_left`,
  `tendsto_heterogeneousStirlingFirst_zero`, `tendsto_heterogeneousStirlingFirst_one`.
- Theorem 2.5, Remark 2.6: `heterogeneousStirlingSecond_succ_succ`,
  `heterogeneousStirlingSecond_succ_of_pos`.
- Theorem 2.7, Remark 2.8: `heterogeneousStirlingFirst_succ_succ`,
  `heterogeneousStirlingFirst_succ_of_pos`.
- Theorem 2.10, Remark 2.11, Eq. `\eqref{28}`:
  `heterogeneousStirlingSecond_eq_sum_stirlingSecond_mul_stirlingFirst`.
- Theorem 2.12: `lahNumber_eq_sum_degenerateStirlingSecond_mul_unsignedDegenerateStirlingFirst`,
  `choose_mul_choose_eq_inv_factorial_mul_sum_degenerateStirling`.
- Theorem 2.13, Remark 2.14:
  `lahNumber_eq_sum_heterogeneousStirlingSecond_mul_unsignedDegenerateStirlingFirst`,
  `choose_mul_choose_eq_inv_factorial_mul_sum_heterogeneousStirling`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_23473

open Finset Polynomial
open scoped Topology

/-! ### Degenerate rising factorials and Pochhammer polynomials -/

section DegenerateAscFactorial

variable {A : Type*} [CommRing A]

/-- The degenerate rising factorial
$\langle x \rangle_{n, \lambda} = \prod_{k=0}^{n-1} (x + k\lambda)$ in a commutative ring $A$. -/
def degenerateAscFactorial (lam x : A) (n : ℕ) : A :=
  ∏ k ∈ Finset.range n, (x + (k : A) * lam)

/-- Unfolding identity for `degenerateAscFactorial`. -/
theorem degenerateAscFactorial_def (lam x : A) (n : ℕ) :
    degenerateAscFactorial lam x n = ∏ k ∈ Finset.range n, (x + (k : A) * lam) := rfl

/-- Bridge expressing the degenerate rising factorial as a degenerate falling factorial at
$-\lambda$: $\langle x \rangle_{n, \lambda} = (x)_{n, -\lambda}$. -/
theorem degenerateAscFactorial_eq_degenerateDescFactorial_neg (lam x : A) (n : ℕ) :
    degenerateAscFactorial lam x n = degenerateDescFactorial (-lam) x n := by
  simp only [degenerateAscFactorial_def, degenerateDescFactorial_def]
  exact Finset.prod_congr rfl fun _ _ ↦ by ring

/-- Negation identity $(-x)_{n, \lambda} = (-1)^n \langle x \rangle_{n, \lambda}$. -/
theorem degenerateDescFactorial_neg_arg (lam x : A) (n : ℕ) :
    degenerateDescFactorial lam (-x) n = (-1 : A) ^ n * degenerateAscFactorial lam x n := by
  rw [degenerateDescFactorial_def, degenerateAscFactorial_def]
  have hprod : (-1 : A) ^ n = ∏ _k ∈ Finset.range n, (-1 : A) := by simp
  rw [hprod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ by ring

/-- Base evaluation $\langle x \rangle_{0, \lambda} = 1$. -/
@[simp, grind =] theorem degenerateAscFactorial_zero (lam x : A) :
    degenerateAscFactorial lam x 0 = 1 := by simp [degenerateAscFactorial_def]

/-- Successor recurrence
$\langle x \rangle_{n + 1, \lambda} = \langle x \rangle_{n, \lambda} (x + n\lambda)$. -/
theorem degenerateAscFactorial_succ (lam x : A) (n : ℕ) :
    degenerateAscFactorial lam x (n + 1) =
      degenerateAscFactorial lam x n * (x + (n : A) * lam) := by
  simp [degenerateAscFactorial_def, Finset.prod_range_succ]

/-- Degree-1 evaluation $\langle x \rangle_{1, \lambda} = x$. -/
@[simp, grind =] theorem degenerateAscFactorial_one (lam x : A) :
    degenerateAscFactorial lam x 1 = x := by simp [degenerateAscFactorial_succ]

/-- Degree-2 evaluation $\langle x \rangle_{2, \lambda} = x(x + \lambda)$. -/
theorem degenerateAscFactorial_two (lam x : A) :
    degenerateAscFactorial lam x 2 = x * (x + lam) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, degenerateAscFactorial_succ]; simp

/-- Vanishing at $x = 0$ for positive degree: $\langle 0 \rangle_{n + 1, \lambda} = 0$. -/
@[simp, grind =] theorem degenerateAscFactorial_zero_arg_succ (lam : A) (n : ℕ) :
    degenerateAscFactorial lam 0 (n + 1) = 0 := by
  rw [degenerateAscFactorial_def, Finset.prod_range_succ']; simp

/-- Specialization at $\lambda = 0$: $\langle x \rangle_{n, 0} = x^n$. -/
@[simp, grind =] theorem degenerateAscFactorial_zero_left (x : A) (n : ℕ) :
    degenerateAscFactorial (0 : A) x n = x ^ n := by simp [degenerateAscFactorial_def]

/-- Specialization at $\lambda = 1$: $\langle x \rangle_{n, 1} = x^{\overline{n}}$. -/
@[simp, grind =] theorem degenerateAscFactorial_one_left (x : A) (n : ℕ) :
    degenerateAscFactorial (1 : A) x n = (ascPochhammer A n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenerateAscFactorial_succ, ih, ascPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast, mul_one]

/-- Ring homomorphisms preserve degenerate rising factorials. -/
theorem map_degenerateAscFactorial {B : Type*} [CommRing B] (f : A →+* B)
    (lam x : A) (n : ℕ) :
    f (degenerateAscFactorial lam x n) = degenerateAscFactorial (f lam) (f x) n := by
  simp [degenerateAscFactorial_def, map_prod]

/-- Chu--Vandermonde addition law
$\langle x + y \rangle_{n, \lambda} =
\sum_{k=0}^{n} \binom{n}{k} \langle x \rangle_{k, \lambda} \langle y \rangle_{n - k, \lambda}$
over any commutative ring $A$. -/
theorem degenerateAscFactorial_add (lam x y : A) (n : ℕ) :
    degenerateAscFactorial lam (x + y) n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : A) * degenerateAscFactorial lam x k *
          degenerateAscFactorial lam y (n - k) := by
  simp only [degenerateAscFactorial_eq_degenerateDescFactorial_neg]
  exact degenerateDescFactorial_add (-lam) x y n

end DegenerateAscFactorial

section DegenerateAscPochhammer

variable (A : Type*) [CommRing A]

/-- The degenerate rising Pochhammer polynomial
$\langle X \rangle_{n, \lambda} = \prod_{k=0}^{n-1} (X + k\lambda) \in A[X]$. -/
noncomputable def degenerateAscPochhammer (lam : A) (n : ℕ) : A[X] :=
  ∏ k ∈ Finset.range n, (X + C ((k : A) * lam))

/-- Unfolding identity for `degenerateAscPochhammer`. -/
theorem degenerateAscPochhammer_def (lam : A) (n : ℕ) :
    degenerateAscPochhammer A lam n = ∏ k ∈ Finset.range n, (X + C ((k : A) * lam)) := rfl

variable {A}

/-- Base value $\langle X \rangle_{0, \lambda} = 1$. -/
@[simp, grind =] theorem degenerateAscPochhammer_zero (lam : A) :
    degenerateAscPochhammer A lam 0 = 1 := by simp [degenerateAscPochhammer_def]

/-- Successor recurrence
$\langle X \rangle_{n + 1, \lambda} = \langle X \rangle_{n, \lambda} (X + n\lambda)$ in $A[X]$. -/
theorem degenerateAscPochhammer_succ (lam : A) (n : ℕ) :
    degenerateAscPochhammer A lam (n + 1) =
      degenerateAscPochhammer A lam n * (X + C ((n : A) * lam)) := by
  simp [degenerateAscPochhammer_def, Finset.prod_range_succ]

/-- Pointwise evaluation of `degenerateAscPochhammer` recovers `degenerateAscFactorial`. -/
@[simp, grind =] theorem eval_degenerateAscPochhammer (lam x : A) (n : ℕ) :
    (degenerateAscPochhammer A lam n).eval x = degenerateAscFactorial lam x n := by
  simp [degenerateAscPochhammer_def, degenerateAscFactorial_def, Polynomial.eval_prod]

/-- Bridge expressing `degenerateAscPochhammer` as `degenerateDescPochhammer` at $-\lambda$. -/
theorem degenerateAscPochhammer_eq_degenerateDescPochhammer_neg (lam : A) (n : ℕ) :
    degenerateAscPochhammer A lam n = degenerateDescPochhammer A (-lam) n := by
  simp only [degenerateAscPochhammer_def, degenerateDescPochhammer_def]
  refine Finset.prod_congr rfl fun _ _ ↦ ?_
  simp [sub_eq_add_neg]

end DegenerateAscPochhammer

/-! ### Heterogeneous Stirling numbers of the second kind -/

section HeterogeneousStirlingSecond

variable {A : Type*} [CommRing A]

/-- The heterogeneous Stirling number of the second kind $H_\lambda(n, k)$ over a commutative
ring $A$, characterized by $\langle x \rangle_{n, \lambda} = \sum_{k=0}^n H_\lambda(n, k) (x)_k$
and satisfying $H_\lambda(n, k) = S_{2, -\lambda}(n, k)$. -/
def heterogeneousStirlingSecond (lam : A) (n k : ℕ) : A :=
  degenerateStirlingSecond (-lam) n k

/-- Unfolding identity for `heterogeneousStirlingSecond`. -/
theorem heterogeneousStirlingSecond_def (lam : A) (n k : ℕ) :
    heterogeneousStirlingSecond lam n k = degenerateStirlingSecond (-lam) n k := rfl

/-- Heterogeneous Stirling numbers of the second kind vanish above the diagonal ($n < k$). -/
theorem heterogeneousStirlingSecond_eq_zero_of_lt (lam : A) {n k : ℕ} (h : n < k) :
    heterogeneousStirlingSecond lam n k = 0 :=
  degenerateStirlingSecond_eq_zero_of_lt (-lam) h

/-- Boundary value $H_\lambda(0, k + 1) = 0$. -/
@[simp, grind =] theorem heterogeneousStirlingSecond_zero_succ (lam : A) (k : ℕ) :
    heterogeneousStirlingSecond lam 0 (k + 1) = 0 :=
  degenerateStirlingSecond_zero_succ (-lam) k

/-- Boundary value $H_\lambda(n + 1, 0) = 0$. -/
@[simp, grind =] theorem heterogeneousStirlingSecond_succ_zero (lam : A) (n : ℕ) :
    heterogeneousStirlingSecond lam (n + 1) 0 = 0 :=
  degenerateStirlingSecond_succ_zero (-lam) n

/-- Main-diagonal value $H_\lambda(n, n) = 1$. -/
@[simp, grind =] theorem heterogeneousStirlingSecond_self (lam : A) (n : ℕ) :
    heterogeneousStirlingSecond lam n n = 1 :=
  degenerateStirlingSecond_self (-lam) n

/-- Base value $H_\lambda(0, 0) = 1$. -/
@[simp 1100, grind =] theorem heterogeneousStirlingSecond_zero_zero (lam : A) :
    heterogeneousStirlingSecond lam 0 0 = 1 :=
  degenerateStirlingSecond_zero_zero (-lam)

/-- Ring homomorphisms preserve heterogeneous Stirling numbers of the second kind. -/
theorem map_heterogeneousStirlingSecond {B : Type*} [CommRing B] (f : A →+* B)
    (lam : A) (n k : ℕ) :
    f (heterogeneousStirlingSecond lam n k) = heterogeneousStirlingSecond (f lam) n k := by
  simp [heterogeneousStirlingSecond_def, RingHom.map_degenerateStirlingSecond]

/-- Defining polynomial basis expansion
$\langle X \rangle_{n, \lambda} = \sum_{k=0}^{n} H_\lambda(n, k)\, X^{\underline{k}}$
in $A[X]$ over any commutative ring $A$. -/
theorem degenerateAscPochhammer_eq_sum_heterogeneousStirlingSecond (lam : A) (n : ℕ) :
    degenerateAscPochhammer A lam n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (heterogeneousStirlingSecond lam n k) * descPochhammer A k := by
  rw [degenerateAscPochhammer_eq_degenerateDescPochhammer_neg]
  exact degenerateDescPochhammer_eq_sum_degenerateStirlingSecond (-lam) n

/-- Defining evaluation expansion
$\langle x \rangle_{n, \lambda} = \sum_{k=0}^{n} H_\lambda(n, k)\, (x)_k$
over any commutative ring $A$. -/
theorem degenerateAscFactorial_eq_sum_heterogeneousStirlingSecond (lam x : A) (n : ℕ) :
    degenerateAscFactorial lam x n =
      ∑ k ∈ Finset.range (n + 1),
        heterogeneousStirlingSecond lam n k * (descPochhammer A k).eval x := by
  rw [degenerateAscFactorial_eq_degenerateDescFactorial_neg]
  exact degenerateDescFactorial_eq_sum_degenerateStirlingSecond (-lam) x n

/-- Explicit Stirling--Stirling sum formula
$H_\lambda(n, k) = \sum_{l=k}^{n} \genfrac{\{}{\}}{0pt}{}{l}{k} \genfrac{[}{]}{0pt}{}{n}{l}
\lambda^{n - l}$ for $k \le n$ over any commutative ring $A$. -/
theorem heterogeneousStirlingSecond_eq_sum_stirlingSecond_mul_stirlingFirst (lam : A)
    {n k : ℕ} (hkn : k ≤ n) :
    heterogeneousStirlingSecond lam n k =
      ∑ l ∈ Finset.Icc k n,
        (l.stirlingSecond k : A) * (n.stirlingFirst l : A) * lam ^ (n - l) := by
  rw [heterogeneousStirlingSecond_def, degenerateStirlingSecond_def,
    ← Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le hkn)]
  have hlow : ∑ m ∈ Finset.range k,
      degenerateStirlingFirst (-lam) n m * (m.stirlingSecond k : A) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      simp [Nat.stirlingSecond_eq_zero_of_lt (Finset.mem_range.mp hm)]
  have hIco : Finset.Ico k (n + 1) = Finset.Icc k n := by
    ext l; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hlow, zero_add, hIco]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [degenerateStirlingFirst_def, Nat.signedStirlingFirst_def]
  push_cast
  have hpow : (-1 : A) ^ (n - l) * (-lam) ^ (n - l) = lam ^ (n - l) := by
    rw [← mul_pow]; congr 1; ring
  calc
    (-1 : A) ^ (n - l) * (n.stirlingFirst l : A) * (-lam) ^ (n - l) * (l.stirlingSecond k : A)
        = (l.stirlingSecond k : A) * (n.stirlingFirst l : A) *
            ((-1 : A) ^ (n - l) * (-lam) ^ (n - l)) := by ring
    _ = (l.stirlingSecond k : A) * (n.stirlingFirst l : A) * lam ^ (n - l) := by rw [hpow]

/-- Specialization at $\lambda = 0$: $H_0(n, k) = \genfrac{\{}{\}}{0pt}{}{n}{k}$. -/
@[simp, grind =] theorem heterogeneousStirlingSecond_zero_left (n k : ℕ) :
    heterogeneousStirlingSecond (0 : A) n k = (n.stirlingSecond k : A) := by
  simp [heterogeneousStirlingSecond_def]

/-- Specialization at $\lambda = 1$: $H_1(n, k) = L(n, k)$. -/
@[simp, grind =] theorem heterogeneousStirlingSecond_one_left (n k : ℕ) :
    heterogeneousStirlingSecond (1 : A) n k = (Nat.lahNumber n k : A) := by
  by_cases hkn : k ≤ n
  · rw [heterogeneousStirlingSecond_eq_sum_stirlingSecond_mul_stirlingFirst (1 : A) hkn,
      Nat.lahNumber_eq_sum_stirlingFirst_mul_stirlingSecond, Nat.cast_sum,
      ← Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le hkn)]
    have hlow : ∑ l ∈ Finset.range k,
        ((n.stirlingFirst l * l.stirlingSecond k : ℕ) : A) = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by
        simp [Nat.stirlingSecond_eq_zero_of_lt (Finset.mem_range.mp hl)]
    have hIco : Finset.Ico k (n + 1) = Finset.Icc k n := by
      ext l; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hlow, zero_add, hIco]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [mul_comm]
  · have hlt : n < k := Nat.lt_of_not_le hkn
    rw [heterogeneousStirlingSecond_eq_zero_of_lt (1 : A) hlt,
      Nat.lahNumber_eq_zero_of_lt hlt, Nat.cast_zero]

/-- Limiting behavior $\lim_{\lambda \to 0} H_\lambda(n, k) = \genfrac{\{}{\}}{0pt}{}{n}{k}$
in any topological commutative ring $A$. -/
theorem tendsto_heterogeneousStirlingSecond_zero [TopologicalSpace A] [IsTopologicalRing A]
    (n k : ℕ) :
    Filter.Tendsto (fun lam : A ↦ heterogeneousStirlingSecond lam n k)
      (𝓝 0) (𝓝 (n.stirlingSecond k : A)) := by
  have hcont : Continuous (fun lam : A ↦ heterogeneousStirlingSecond lam n k) := by
    simp only [heterogeneousStirlingSecond_def, degenerateStirlingSecond_def,
      degenerateStirlingFirst_def]
    fun_prop
  simpa using hcont.tendsto 0

/-- Limiting behavior $\lim_{\lambda \to 1} H_\lambda(n, k) = L(n, k)$
in any topological commutative ring $A$. -/
theorem tendsto_heterogeneousStirlingSecond_one [TopologicalSpace A] [IsTopologicalRing A]
    (n k : ℕ) :
    Filter.Tendsto (fun lam : A ↦ heterogeneousStirlingSecond lam n k)
      (𝓝 1) (𝓝 (Nat.lahNumber n k : A)) := by
  have hcont : Continuous (fun lam : A ↦ heterogeneousStirlingSecond lam n k) := by
    simp only [heterogeneousStirlingSecond_def, degenerateStirlingSecond_def,
      degenerateStirlingFirst_def]
    fun_prop
  simpa using hcont.tendsto 1

/-- Factorial-cleared alternating-difference formula
$k!\, H_\lambda(n, k) = \sum_{j=0}^{k} \binom{k}{j} (-1)^{k - j} \langle j \rangle_{n, \lambda}$
over any commutative ring $A$ (vanishing automatically when $n < k$). -/
theorem factorial_mul_heterogeneousStirlingSecond_eq_sum (lam : A) (n k : ℕ) :
    (k.factorial : A) * heterogeneousStirlingSecond lam n k =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : A) * (-1 : A) ^ (k - j) * degenerateAscFactorial lam (j : A) n := by
  simp only [heterogeneousStirlingSecond_def,
    degenerateAscFactorial_eq_degenerateDescFactorial_neg]
  exact factorial_mul_degenerateStirlingSecond_eq_sum (-lam) n k

/-- Explicit alternating-difference formula
$H_\lambda(n, k) =
\frac{1}{k!} \sum_{j=0}^{k} \binom{k}{j} (-1)^{k - j} \langle j \rangle_{n, \lambda}$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem heterogeneousStirlingSecond_eq_inv_factorial_mul_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (n k : ℕ) :
    heterogeneousStirlingSecond lam n k =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : R) * (-1 : R) ^ (k - j) * degenerateAscFactorial lam (j : R) n := by
  simp only [heterogeneousStirlingSecond_def,
    degenerateAscFactorial_eq_degenerateDescFactorial_neg]
  exact degenerateStirlingSecond_eq_inv_factorial_mul_sum (-lam) n k

/-- Specialization of the alternating-difference formula at $\lambda = 1$ to Lah numbers:
$k!\, L(n, k) = \sum_{j=0}^{k} \binom{k}{j} (-1)^{k - j} j^{\overline{n}}$ over any ring $A$. -/
theorem factorial_mul_lahNumber_eq_alternating_sum (n k : ℕ) :
    (k.factorial : A) * (Nat.lahNumber n k : A) =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : A) * (-1 : A) ^ (k - j) * (ascPochhammer A n).eval (j : A) := by
  simpa using factorial_mul_heterogeneousStirlingSecond_eq_sum (1 : A) n k

/-- Specialization of the alternating-difference formula at $\lambda = 0$ to Stirling numbers
of the second kind over any commutative ring $A$. -/
theorem factorial_mul_stirlingSecond_eq_alternating_sum_ring (n k : ℕ) :
    (k.factorial : A) * (n.stirlingSecond k : A) =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : A) * (-1 : A) ^ (k - j) * (j : A) ^ n := by
  simpa using factorial_mul_heterogeneousStirlingSecond_eq_sum (0 : A) n k

/-- Triangular recurrence
$H_\lambda(n + 1, k + 1) = H_\lambda(n, k) + (k + 1 + n\lambda)\, H_\lambda(n, k + 1)$
over any commutative ring $A$. -/
theorem heterogeneousStirlingSecond_succ_succ (lam : A) (n k : ℕ) :
    heterogeneousStirlingSecond lam (n + 1) (k + 1) =
      heterogeneousStirlingSecond lam n k +
        ((k + 1 : A) + (n : A) * lam) * heterogeneousStirlingSecond lam n (k + 1) := by
  rw [heterogeneousStirlingSecond_def, degenerateStirlingSecond_succ_succ]
  simp only [heterogeneousStirlingSecond_def]
  ring

/-- Index-shifted triangular recurrence
$H_\lambda(n + 1, k) = H_\lambda(n, k - 1) + (k + n\lambda)\, H_\lambda(n, k)$
for all $n \in \mathbb{N}$ and $1 \le k$. -/
theorem heterogeneousStirlingSecond_succ_of_pos (lam : A) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    heterogeneousStirlingSecond lam (n + 1) k =
      heterogeneousStirlingSecond lam n (k - 1) +
        ((k : A) + (n : A) * lam) * heterogeneousStirlingSecond lam n k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa [Nat.add_sub_cancel] using heterogeneousStirlingSecond_succ_succ lam n k'

end HeterogeneousStirlingSecond

/-! ### Heterogeneous Stirling numbers of the first kind and matrix inversion -/

section HeterogeneousStirlingFirst

variable {A : Type*} [CommRing A]

/-- The heterogeneous Stirling number of the first kind $G_\lambda(n, k)$ over a commutative
ring $A$, characterized by $(x)_n = \sum_{k=0}^n G_\lambda(n, k) \langle x \rangle_{k, \lambda}$
and given explicitly by
$G_\lambda(n, k) = \sum_{l=0}^n s(n, l) \genfrac{\{}{\}}{0pt}{}{l}{k} (-\lambda)^{l - k}$. -/
def heterogeneousStirlingFirst (lam : A) (n k : ℕ) : A :=
  ∑ l ∈ Finset.range (n + 1),
    (Nat.signedStirlingFirst n l : A) * (l.stirlingSecond k : A) * (-lam) ^ (l - k)

/-- Unfolding identity for `heterogeneousStirlingFirst`. -/
theorem heterogeneousStirlingFirst_def (lam : A) (n k : ℕ) :
    heterogeneousStirlingFirst lam n k =
      ∑ l ∈ Finset.range (n + 1),
        (Nat.signedStirlingFirst n l : A) * (l.stirlingSecond k : A) * (-lam) ^ (l - k) := rfl

/-- Heterogeneous Stirling numbers of the first kind vanish above the diagonal ($n < k$). -/
theorem heterogeneousStirlingFirst_eq_zero_of_lt (lam : A) {n k : ℕ} (h : n < k) :
    heterogeneousStirlingFirst lam n k = 0 := by
  rw [heterogeneousStirlingFirst_def]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  have hlk : l < k := Nat.lt_of_lt_of_le (Finset.mem_range.mp hl) h
  simp [Nat.stirlingSecond_eq_zero_of_lt hlk]

/-- Boundary value $G_\lambda(0, k + 1) = 0$. -/
@[simp, grind =] theorem heterogeneousStirlingFirst_zero_succ (lam : A) (k : ℕ) :
    heterogeneousStirlingFirst lam 0 (k + 1) = 0 :=
  heterogeneousStirlingFirst_eq_zero_of_lt lam (Nat.zero_lt_succ k)

/-- Boundary value $G_\lambda(n + 1, 0) = 0$. -/
@[simp, grind =] theorem heterogeneousStirlingFirst_succ_zero (lam : A) (n : ℕ) :
    heterogeneousStirlingFirst lam (n + 1) 0 = 0 := by
  rw [heterogeneousStirlingFirst_def]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  cases l <;> simp

/-- Main-diagonal value $G_\lambda(n, n) = 1$. -/
@[simp, grind =] theorem heterogeneousStirlingFirst_self (lam : A) (n : ℕ) :
    heterogeneousStirlingFirst lam n n = 1 := by
  rw [heterogeneousStirlingFirst_def, Finset.sum_range_succ]
  have hlow : ∑ l ∈ Finset.range n,
      (Nat.signedStirlingFirst n l : A) * (l.stirlingSecond n : A) * (-lam) ^ (l - n) = 0 :=
    Finset.sum_eq_zero fun l hl ↦ by
      simp [Nat.stirlingSecond_eq_zero_of_lt (Finset.mem_range.mp hl)]
  simp [hlow, Nat.stirlingSecond_self]

/-- Base value $G_\lambda(0, 0) = 1$. -/
@[simp 1100, grind =] theorem heterogeneousStirlingFirst_zero_zero (lam : A) :
    heterogeneousStirlingFirst lam 0 0 = 1 :=
  heterogeneousStirlingFirst_self lam 0

/-- Ring homomorphisms preserve heterogeneous Stirling numbers of the first kind. -/
theorem map_heterogeneousStirlingFirst {B : Type*} [CommRing B] (f : A →+* B)
    (lam : A) (n k : ℕ) :
    f (heterogeneousStirlingFirst lam n k) = heterogeneousStirlingFirst (f lam) n k := by
  simp [heterogeneousStirlingFirst_def]

/-- First matrix-inversion orthogonality:
$\sum_{k=0}^{n} H_\lambda(n, k)\, G_\lambda(k, m) = \delta_{n, m}$ over any commutative ring $A$. -/
theorem sum_heterogeneousStirlingSecond_mul_first (lam : A) (n m : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        heterogeneousStirlingSecond lam n k * heterogeneousStirlingFirst lam k m =
      if n = m then 1 else 0 := by
  have hext : ∀ k ∈ Finset.range (n + 1),
      heterogeneousStirlingFirst lam k m =
        ∑ l ∈ Finset.range (n + 1),
          (Nat.signedStirlingFirst k l : A) * (l.stirlingSecond m : A) * (-lam) ^ (l - m) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [heterogeneousStirlingFirst_def]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkn)) fun l _ hlk ↦ ?_
    have hkl : k < l := by simp only [Finset.mem_range, not_lt] at hlk; omega
    simp [Nat.signedStirlingFirst_eq_zero_of_lt hkl]
  have hrew : ∑ k ∈ Finset.range (n + 1),
        heterogeneousStirlingSecond lam n k * heterogeneousStirlingFirst lam k m =
      ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
        heterogeneousStirlingSecond lam n k *
          ((Nat.signedStirlingFirst k l : A) * (l.stirlingSecond m : A) * (-lam) ^ (l - m)) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hext k hk, Finset.mul_sum]
  rw [hrew, Finset.sum_comm]
  have hinner : ∀ l ∈ Finset.range (n + 1),
      ∑ k ∈ Finset.range (n + 1),
          heterogeneousStirlingSecond lam n k *
            ((Nat.signedStirlingFirst k l : A) * (l.stirlingSecond m : A) * (-lam) ^ (l - m)) =
        (-lam) ^ (n - m) * ((Nat.signedStirlingFirst n l : A) * (l.stirlingSecond m : A)) := by
    intro l _
    have hmul : ∑ k ∈ Finset.range (n + 1),
          heterogeneousStirlingSecond lam n k *
            ((Nat.signedStirlingFirst k l : A) * (l.stirlingSecond m : A) * (-lam) ^ (l - m)) =
        (∑ k ∈ Finset.range (n + 1),
          degenerateStirlingSecond (-lam) n k * (Nat.signedStirlingFirst k l : A)) *
          ((l.stirlingSecond m : A) * (-lam) ^ (l - m)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [heterogeneousStirlingSecond_def]; ring
    rw [hmul, sum_degenerateStirlingSecond_mul_signedStirlingFirst (-lam) n l,
      degenerateStirlingFirst_def]
    by_cases hlm : m ≤ l ∧ l ≤ n
    · have hpow : (-lam) ^ (n - l) * (-lam) ^ (l - m) = (-lam) ^ (n - m) := by
        rw [← pow_add]; congr 1; omega
      calc
        (Nat.signedStirlingFirst n l : A) * (-lam) ^ (n - l) *
            ((l.stirlingSecond m : A) * (-lam) ^ (l - m))
            = ((-lam) ^ (n - l) * (-lam) ^ (l - m)) *
                ((Nat.signedStirlingFirst n l : A) * (l.stirlingSecond m : A)) := by ring
        _ = (-lam) ^ (n - m) * ((Nat.signedStirlingFirst n l : A) * (l.stirlingSecond m : A)) := by
            rw [hpow]
    · by_cases hln : l ≤ n
      · have hml : l < m := by omega
        simp [Nat.stirlingSecond_eq_zero_of_lt hml]
      · have hnl : n < l := Nat.lt_of_not_le hln
        simp [Nat.signedStirlingFirst_eq_zero_of_lt hnl]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have horth := congrArg (Int.cast (R := A))
    (Nat.sum_signedStirlingFirst_mul_stirlingSecond n m)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_one,
    Int.cast_zero] at horth
  rw [horth]
  split_ifs with hnm
  · subst hnm; simp
  · simp

/-- Second matrix-inversion orthogonality:
$\sum_{k=0}^{n} G_\lambda(n, k)\, H_\lambda(k, m) = \delta_{n, m}$ over any commutative ring $A$. -/
theorem sum_heterogeneousStirlingFirst_mul_second (lam : A) (n m : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        heterogeneousStirlingFirst lam n k * heterogeneousStirlingSecond lam k m =
      if n = m then 1 else 0 := by
  simp_rw [heterogeneousStirlingFirst_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hmid : ∀ l ∈ Finset.range (n + 1),
      ∑ k ∈ Finset.range (n + 1),
          (Nat.signedStirlingFirst n l : A) * (l.stirlingSecond k : A) * (-lam) ^ (l - k) *
            heterogeneousStirlingSecond lam k m =
        (Nat.signedStirlingFirst n l : A) * (l.stirlingSecond m : A) := fun l hl ↦ by
    have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hpull : ∑ k ∈ Finset.range (n + 1),
          (Nat.signedStirlingFirst n l : A) * (l.stirlingSecond k : A) * (-lam) ^ (l - k) *
            heterogeneousStirlingSecond lam k m =
        (Nat.signedStirlingFirst n l : A) *
          ∑ k ∈ Finset.range (l + 1),
            (l.stirlingSecond k : A) * (-lam) ^ (l - k) *
              heterogeneousStirlingSecond lam k m := by
      rw [Finset.mul_sum]
      simp_rw [mul_assoc]
      symm
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hln)) fun k _ hkl ↦ ?_
      have hlk : l < k := by simp only [Finset.mem_range, not_lt] at hkl; omega
      simp [Nat.stirlingSecond_eq_zero_of_lt hlk]
    rw [hpull]
    congr 1
    have hext2 : ∀ k ∈ Finset.range (l + 1),
        heterogeneousStirlingSecond lam k m =
          ∑ r ∈ Finset.range (l + 1),
            degenerateStirlingFirst (-lam) k r * (r.stirlingSecond m : A) := fun k hk ↦ by
      have hkl : k ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [heterogeneousStirlingSecond_def, degenerateStirlingSecond_def]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkl)) fun r _ hrk ↦ ?_
      have hkr : k < r := by simp only [Finset.mem_range, not_lt] at hrk; omega
      simp [degenerateStirlingFirst_eq_zero_of_lt (-lam) hkr]
    have hrew2 : ∑ k ∈ Finset.range (l + 1),
          (l.stirlingSecond k : A) * (-lam) ^ (l - k) * heterogeneousStirlingSecond lam k m =
        ∑ k ∈ Finset.range (l + 1), ∑ r ∈ Finset.range (l + 1),
          (l.stirlingSecond k : A) * (-lam) ^ (l - k) *
            (degenerateStirlingFirst (-lam) k r * (r.stirlingSecond m : A)) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hext2 k hk, Finset.mul_sum]
    rw [hrew2, Finset.sum_comm]
    have hinner2 : ∀ r ∈ Finset.range (l + 1),
        ∑ k ∈ Finset.range (l + 1),
            (l.stirlingSecond k : A) * (-lam) ^ (l - k) *
              (degenerateStirlingFirst (-lam) k r * (r.stirlingSecond m : A)) =
          if l = r then (-lam) ^ (l - r) * (r.stirlingSecond m : A) else 0 := fun r hr ↦ by
      have hrl : r ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hfac : ∑ k ∈ Finset.range (l + 1),
            (l.stirlingSecond k : A) * (-lam) ^ (l - k) *
              (degenerateStirlingFirst (-lam) k r * (r.stirlingSecond m : A)) =
          (∑ k ∈ Finset.range (l + 1),
            (l.stirlingSecond k : A) * (Nat.signedStirlingFirst k r : A)) *
            ((-lam) ^ (l - r) * (r.stirlingSecond m : A)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkl : k ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        by_cases hrk : r ≤ k
        · rw [degenerateStirlingFirst_def]
          have hpow : (-lam) ^ (l - k) * (-lam) ^ (k - r) = (-lam) ^ (l - r) := by
            rw [← pow_add]; congr 1; omega
          calc
            (l.stirlingSecond k : A) * (-lam) ^ (l - k) *
                ((Nat.signedStirlingFirst k r : A) * (-lam) ^ (k - r) * (r.stirlingSecond m : A))
                = (l.stirlingSecond k : A) * (Nat.signedStirlingFirst k r : A) *
                    ((-lam) ^ (l - k) * (-lam) ^ (k - r)) * (r.stirlingSecond m : A) := by ring
            _ = (l.stirlingSecond k : A) * (Nat.signedStirlingFirst k r : A) *
                  ((-lam) ^ (l - r) * (r.stirlingSecond m : A)) := by rw [hpow]; ring
        · have hkr : k < r := Nat.lt_of_not_le hrk
          simp [degenerateStirlingFirst_eq_zero_of_lt (-lam) hkr,
            Nat.signedStirlingFirst_eq_zero_of_lt hkr]
      have horth := congrArg (Int.cast (R := A))
        (Nat.sum_stirlingSecond_mul_signedStirlingFirst l r)
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_one,
        Int.cast_zero] at horth
      rw [hfac, horth]
      split_ifs with hlr
      · simp
      · simp
    rw [Finset.sum_congr rfl hinner2, Finset.sum_ite_eq]
    simp
  rw [Finset.sum_congr rfl hmid]
  have horth_outer := congrArg (Int.cast (R := A))
    (Nat.sum_signedStirlingFirst_mul_stirlingSecond n m)
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_one,
    Int.cast_zero] using horth_outer

/-- Defining polynomial basis expansion
$X^{\underline{n}} = \sum_{k=0}^{n} G_\lambda(n, k)\, \langle X \rangle_{k, \lambda}$
in $A[X]$ over any commutative ring $A$. -/
theorem descPochhammer_eq_sum_heterogeneousStirlingFirst (lam : A) (n : ℕ) :
    descPochhammer A n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (heterogeneousStirlingFirst lam n k) * degenerateAscPochhammer A lam k := by
  calc
    descPochhammer A n
        = ∑ m ∈ Finset.range (n + 1),
            (if n = m then (1 : A) else 0) • descPochhammer A m := by simp
    _ = ∑ m ∈ Finset.range (n + 1),
          (∑ k ∈ Finset.range (n + 1),
            heterogeneousStirlingFirst lam n k * heterogeneousStirlingSecond lam k m) •
            descPochhammer A m := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [sum_heterogeneousStirlingFirst_mul_second]
    _ = ∑ k ∈ Finset.range (n + 1),
          Polynomial.C (heterogeneousStirlingFirst lam n k) *
            ∑ m ∈ Finset.range (n + 1),
              Polynomial.C (heterogeneousStirlingSecond lam k m) * descPochhammer A m := by
        simp_rw [Finset.sum_smul, Polynomial.smul_eq_C_mul, map_mul, mul_assoc, Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ k ∈ Finset.range (n + 1),
          Polynomial.C (heterogeneousStirlingFirst lam n k) * degenerateAscPochhammer A lam k := by
        refine Finset.sum_congr rfl fun k hk ↦ congrArg (C _ * ·) ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [degenerateAscPochhammer_eq_sum_heterogeneousStirlingSecond]
        symm
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkn)) fun m _ hmk ↦ ?_
        have hlt : k < m := by simp only [Finset.mem_range, not_lt] at hmk; omega
        simp [heterogeneousStirlingSecond_eq_zero_of_lt lam hlt]

/-- Defining evaluation expansion
$(x)_n = \sum_{k=0}^{n} G_\lambda(n, k)\, \langle x \rangle_{k, \lambda}$
over any commutative ring $A$. -/
theorem descPochhammer_eval_eq_sum_heterogeneousStirlingFirst (lam x : A) (n : ℕ) :
    (descPochhammer A n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        heterogeneousStirlingFirst lam n k * degenerateAscFactorial lam x k := by
  have h := congrArg (Polynomial.eval x) (descPochhammer_eq_sum_heterogeneousStirlingFirst lam n)
  simpa [Polynomial.eval_finsetSum] using h

/-- Specialization at $\lambda = 0$: $G_0(n, k) = S_1(n, k)$. -/
@[simp, grind =] theorem heterogeneousStirlingFirst_zero_left (n k : ℕ) :
    heterogeneousStirlingFirst (0 : A) n k = (Nat.signedStirlingFirst n k : A) := by
  rw [heterogeneousStirlingFirst_def]
  have hterm : ∀ l ∈ Finset.range (n + 1),
      (Nat.signedStirlingFirst n l : A) * (l.stirlingSecond k : A) * (-(0 : A)) ^ (l - k) =
        if l = k then (Nat.signedStirlingFirst n k : A) else 0 := fun l _ ↦ by
    rcases lt_trichotomy l k with hlt | rfl | hgt
    · simp [Nat.stirlingSecond_eq_zero_of_lt hlt, hlt.ne]
    · simp [Nat.stirlingSecond_self]
    · simp [zero_pow (by omega : l - k ≠ 0), hgt.ne']
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hkn
  · rfl
  · simp only [Finset.mem_range, not_lt] at hkn
    simp [Nat.signedStirlingFirst_eq_zero_of_lt (by omega : n < k)]

/-- Specialization at $\lambda = 1$: $G_1(n, k) = (-1)^{n - k} L(n, k)$. -/
@[simp, grind =] theorem heterogeneousStirlingFirst_one_left (n k : ℕ) :
    heterogeneousStirlingFirst (1 : A) n k = (-1 : A) ^ (n - k) * (Nat.lahNumber n k : A) := by
  by_cases hkn : k ≤ n
  · rw [heterogeneousStirlingFirst_def, Nat.lahNumber_eq_sum_stirlingFirst_mul_stirlingSecond,
      Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    by_cases hkl : k ≤ l
    · rw [Nat.signedStirlingFirst_def]
      push_cast
      have hpow : (-1 : A) ^ (n - l) * (-1 : A) ^ (l - k) = (-1 : A) ^ (n - k) := by
        rw [← pow_add]; congr 1; omega
      calc
        (-1 : A) ^ (n - l) * (n.stirlingFirst l : A) * (l.stirlingSecond k : A) *
            (-(1 : A)) ^ (l - k)
            = ((-1 : A) ^ (n - l) * (-1 : A) ^ (l - k)) *
                ((n.stirlingFirst l : A) * (l.stirlingSecond k : A)) := by ring
        _ = (-1 : A) ^ (n - k) * ((n.stirlingFirst l : A) * (l.stirlingSecond k : A)) := by
            rw [hpow]
    · have hlt : l < k := Nat.lt_of_not_le hkl
      simp [Nat.stirlingSecond_eq_zero_of_lt hlt]
  · have hlt : n < k := Nat.lt_of_not_le hkn
    rw [heterogeneousStirlingFirst_eq_zero_of_lt (1 : A) hlt,
      Nat.lahNumber_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]

/-- Limiting behavior $\lim_{\lambda \to 0} G_\lambda(n, k) = S_1(n, k)$
in any topological commutative ring $A$. -/
theorem tendsto_heterogeneousStirlingFirst_zero [TopologicalSpace A] [IsTopologicalRing A]
    (n k : ℕ) :
    Filter.Tendsto (fun lam : A ↦ heterogeneousStirlingFirst lam n k)
      (𝓝 0) (𝓝 (Nat.signedStirlingFirst n k : A)) := by
  have hcont : Continuous (fun lam : A ↦ heterogeneousStirlingFirst lam n k) := by
    simp only [heterogeneousStirlingFirst_def]; fun_prop
  simpa using hcont.tendsto 0

/-- Limiting behavior $\lim_{\lambda \to 1} G_\lambda(n, k) = (-1)^{n - k} L(n, k)$
in any topological commutative ring $A$. -/
theorem tendsto_heterogeneousStirlingFirst_one [TopologicalSpace A] [IsTopologicalRing A]
    (n k : ℕ) :
    Filter.Tendsto (fun lam : A ↦ heterogeneousStirlingFirst lam n k)
      (𝓝 1) (𝓝 ((-1 : A) ^ (n - k) * (Nat.lahNumber n k : A))) := by
  have hcont : Continuous (fun lam : A ↦ heterogeneousStirlingFirst lam n k) := by
    simp only [heterogeneousStirlingFirst_def]; fun_prop
  simpa using hcont.tendsto 1

/-- Triangular recurrence
$G_\lambda(n + 1, k + 1) = G_\lambda(n, k) - (n + (k + 1)\lambda)\, G_\lambda(n, k + 1)$
over any commutative ring $A$. -/
theorem heterogeneousStirlingFirst_succ_succ (lam : A) (n k : ℕ) :
    heterogeneousStirlingFirst lam (n + 1) (k + 1) =
      heterogeneousStirlingFirst lam n k -
        ((n : A) + ((k + 1 : A)) * lam) * heterogeneousStirlingFirst lam n (k + 1) := by
  rw [heterogeneousStirlingFirst_def, Finset.sum_range_succ']
  simp only [Nat.signedStirlingFirst_succ_zero, Int.cast_zero, zero_mul, add_zero,
    Nat.signedStirlingFirst_succ_succ, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  have hsplit :
      ∑ l ∈ Finset.range (n + 1),
          ((Nat.signedStirlingFirst n l : A) -
            (n : A) * (Nat.signedStirlingFirst n (l + 1) : A)) *
            ((l + 1).stirlingSecond (k + 1) : A) * (-lam) ^ (l + 1 - (k + 1)) =
        (∑ l ∈ Finset.range (n + 1),
            (Nat.signedStirlingFirst n l : A) *
              ((l + 1).stirlingSecond (k + 1) : A) * (-lam) ^ (l - k)) -
          (n : A) * ∑ l ∈ Finset.range (n + 1),
            (Nat.signedStirlingFirst n (l + 1) : A) *
              ((l + 1).stirlingSecond (k + 1) : A) * (-lam) ^ (l + 1 - (k + 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [Nat.succ_sub_succ_eq_sub]; ring
  have hfirst :
      ∑ l ∈ Finset.range (n + 1),
          (Nat.signedStirlingFirst n l : A) *
            ((l + 1).stirlingSecond (k + 1) : A) * (-lam) ^ (l - k) =
        heterogeneousStirlingFirst lam n k -
          (k + 1 : A) * lam * heterogeneousStirlingFirst lam n (k + 1) := by
    simp only [Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    have hsep :
        ∑ l ∈ Finset.range (n + 1),
            (Nat.signedStirlingFirst n l : A) *
              (((k + 1 : A) * (l.stirlingSecond (k + 1) : A) + (l.stirlingSecond k : A))) *
              (-lam) ^ (l - k) =
          (∑ l ∈ Finset.range (n + 1),
              (Nat.signedStirlingFirst n l : A) *
                (l.stirlingSecond k : A) * (-lam) ^ (l - k)) +
            (k + 1 : A) * ∑ l ∈ Finset.range (n + 1),
              (Nat.signedStirlingFirst n l : A) *
                (l.stirlingSecond (k + 1) : A) * (-lam) ^ (l - k) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hpow_shift :
        ∑ l ∈ Finset.range (n + 1),
            (Nat.signedStirlingFirst n l : A) *
              (l.stirlingSecond (k + 1) : A) * (-lam) ^ (l - k) =
          (-lam) * heterogeneousStirlingFirst lam n (k + 1) := by
      rw [heterogeneousStirlingFirst_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hkl : k + 1 ≤ l
      · have hpow : (-lam) ^ (l - k) = (-lam) * (-lam) ^ (l - (k + 1)) := by
          rw [show l - k = (l - (k + 1)) + 1 by omega, pow_succ']
        rw [hpow]; ring
      · have hlt : l < k + 1 := Nat.lt_of_not_le hkl
        simp [Nat.stirlingSecond_eq_zero_of_lt hlt]
    rw [hsep, ← heterogeneousStirlingFirst_def, hpow_shift]; ring
  have hsecond :
      (n : A) * ∑ l ∈ Finset.range (n + 1),
          (Nat.signedStirlingFirst n (l + 1) : A) *
            ((l + 1).stirlingSecond (k + 1) : A) * (-lam) ^ (l + 1 - (k + 1)) =
        (n : A) * heterogeneousStirlingFirst lam n (k + 1) := by
    cases n with
    | zero => simp
    | succ n =>
      congr 1
      have htop : (Nat.signedStirlingFirst (n + 1) (n + 2) : A) *
          ((n + 2).stirlingSecond (k + 1) : A) * (-lam) ^ (n + 2 - (k + 1)) = 0 := by
        simp [Nat.signedStirlingFirst_eq_zero_of_lt (n + 1).lt_succ_self]
      have hbot : (Nat.signedStirlingFirst (n + 1) 0 : A) *
          ((0 : ℕ).stirlingSecond (k + 1) : A) * (-lam) ^ (0 - (k + 1)) = 0 := by simp
      rw [heterogeneousStirlingFirst_def, show n + 1 + 1 = n + 2 from rfl,
        Finset.sum_range_succ (fun l ↦ (Nat.signedStirlingFirst (n + 1) (l + 1) : A) *
          ((l + 1).stirlingSecond (k + 1) : A) * (-lam) ^ (l + 1 - (k + 1))) (n + 1),
        htop, add_zero, ← add_zero (∑ m ∈ Finset.range (n + 1), _), ← hbot,
        ← Finset.sum_range_succ' (fun m ↦ (Nat.signedStirlingFirst (n + 1) m : A) *
          (m.stirlingSecond (k + 1) : A) * (-lam) ^ (m - (k + 1))) (n + 1)]
  rw [hsplit, hfirst, hsecond]; ring

/-- Index-shifted triangular recurrence
$G_\lambda(n + 1, k) = G_\lambda(n, k - 1) - (n + k\lambda)\, G_\lambda(n, k)$
for all $n \in \mathbb{N}$ and $1 \le k$. -/
theorem heterogeneousStirlingFirst_succ_of_pos (lam : A) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    heterogeneousStirlingFirst lam (n + 1) k =
      heterogeneousStirlingFirst lam n (k - 1) -
        ((n : A) + (k : A) * lam) * heterogeneousStirlingFirst lam n k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa [Nat.add_sub_cancel] using heterogeneousStirlingFirst_succ_succ lam n k'

end HeterogeneousStirlingFirst

/-! ### Unsigned degenerate Stirling numbers and Lah--Stirling identities -/

section LahIdentities

variable {A : Type*} [CommRing A]

/-- The unsigned degenerate Stirling number of the first kind
${n \brack k}_\lambda = (-1)^{n - k} G_{-\lambda}(n, k) =
\sum_{l=0}^n \genfrac{[}{]}{0pt}{}{n}{l} \genfrac{\{}{\}}{0pt}{}{l}{k} (-\lambda)^{l - k}$
over a commutative ring $A$, giving the coefficients of $\langle x \rangle_n$ in the
degenerate rising factorial basis $\{\langle x \rangle_{k, \lambda}\}_{k \ge 0}$. -/
def unsignedDegenerateStirlingFirst (lam : A) (n k : ℕ) : A :=
  (-1 : A) ^ (n - k) * heterogeneousStirlingFirst (-lam) n k

/-- Unfolding identity for `unsignedDegenerateStirlingFirst`. -/
theorem unsignedDegenerateStirlingFirst_def (lam : A) (n k : ℕ) :
    unsignedDegenerateStirlingFirst lam n k =
      (-1 : A) ^ (n - k) * heterogeneousStirlingFirst (-lam) n k := rfl

/-- Specialization at $\lambda = 0$: ${n \brack k}_0 = \genfrac{[}{]}{0pt}{}{n}{k}$. -/
@[simp, grind =] theorem unsignedDegenerateStirlingFirst_zero_left (n k : ℕ) :
    unsignedDegenerateStirlingFirst (0 : A) n k = (n.stirlingFirst k : A) := by
  by_cases hkn : k ≤ n
  · rw [unsignedDegenerateStirlingFirst_def, neg_zero, heterogeneousStirlingFirst_zero_left,
      Nat.signedStirlingFirst_def]
    push_cast
    have hsq : (-1 : A) ^ (n - k) * (-1 : A) ^ (n - k) = 1 := by rw [← mul_pow]; simp
    calc
      (-1 : A) ^ (n - k) * ((-1 : A) ^ (n - k) * (n.stirlingFirst k : A))
          = ((-1 : A) ^ (n - k) * (-1 : A) ^ (n - k)) * (n.stirlingFirst k : A) := by ring
      _ = (n.stirlingFirst k : A) := by rw [hsq, one_mul]
  · have hlt : n < k := Nat.lt_of_not_le hkn
    rw [unsignedDegenerateStirlingFirst_def, neg_zero,
      heterogeneousStirlingFirst_eq_zero_of_lt (0 : A) hlt, mul_zero,
      Nat.stirlingFirst_eq_zero_of_lt hlt, Nat.cast_zero]

/-- Defining rising-factorial basis expansion
$\langle x \rangle_n = \sum_{k=0}^{n} \genfrac{[}{]}{0pt}{}{n}{k}_\lambda
\langle x \rangle_{k, \lambda}$
over any commutative ring $A$. -/
theorem ascPochhammer_eval_eq_sum_unsignedDegenerateStirlingFirst (lam x : A) (n : ℕ) :
    (ascPochhammer A n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        unsignedDegenerateStirlingFirst lam n k * degenerateAscFactorial lam x k := by
  have hneg : (ascPochhammer A n).eval x =
      (-1 : A) ^ n * (descPochhammer A n).eval (-x) := by
    rw [← degenerateAscFactorial_one_left, ← degenerateDescFactorial_one_left,
      degenerateDescFactorial_neg_arg, ← mul_assoc]
    have hsq : (-1 : A) ^ n * (-1 : A) ^ n = 1 := by rw [← mul_pow]; simp
    rw [hsq, one_mul]
  rw [hneg, descPochhammer_eval_eq_sum_heterogeneousStirlingFirst (-lam) (-x) n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hasc : degenerateAscFactorial (-lam) (-x) k =
      (-1 : A) ^ k * degenerateAscFactorial lam x k := by
    rw [degenerateAscFactorial_eq_degenerateDescFactorial_neg, neg_neg,
      degenerateDescFactorial_neg_arg]
  rw [hasc, unsignedDegenerateStirlingFirst_def]
  have hpow : (-1 : A) ^ n * (-1 : A) ^ k = (-1 : A) ^ (n - k) := by
    have h1 : (-1 : A) ^ n = (-1 : A) ^ (n - k) * (-1 : A) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    have hsq : (-1 : A) ^ k * (-1 : A) ^ k = 1 := by rw [← mul_pow]; simp
    calc
      (-1 : A) ^ n * (-1 : A) ^ k
          = (-1 : A) ^ (n - k) * ((-1 : A) ^ k * (-1 : A) ^ k) := by rw [h1]; ring
      _ = (-1 : A) ^ (n - k) := by rw [hsq, mul_one]
  calc
    (-1 : A) ^ n * (heterogeneousStirlingFirst (-lam) n k *
        ((-1 : A) ^ k * degenerateAscFactorial lam x k))
        = ((-1 : A) ^ n * (-1 : A) ^ k) * heterogeneousStirlingFirst (-lam) n k *
            degenerateAscFactorial lam x k := by ring
    _ = (-1 : A) ^ (n - k) * heterogeneousStirlingFirst (-lam) n k *
          degenerateAscFactorial lam x k := by rw [hpow]

/-- Orthogonality between `degenerateStirlingSecond` and `unsignedDegenerateStirlingFirst`:
$\sum_{l=0}^{n} \genfrac{\{}{\}}{0pt}{}{l}{k}_\lambda \genfrac{[}{]}{0pt}{}{n}{l}_{-\lambda} =
L(n, k)$ for all $k \le n$ over any commutative ring $A$. -/
theorem lahNumber_eq_sum_degenerateStirlingSecond_mul_unsignedDegenerateStirlingFirst (lam : A)
    {n k : ℕ} (hkn : k ≤ n) :
    (Nat.lahNumber n k : A) =
      ∑ l ∈ Finset.Icc k n,
        degenerateStirlingSecond lam l k * unsignedDegenerateStirlingFirst (-lam) n l := by
  have hIco : Finset.Ico k (n + 1) = Finset.Icc k n := by
    ext l; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hsum :
      ∑ l ∈ Finset.Icc k n,
          degenerateStirlingSecond lam l k * unsignedDegenerateStirlingFirst (-lam) n l =
        ∑ l ∈ Finset.range (n + 1),
          (-1 : A) ^ (n - l) *
            (heterogeneousStirlingFirst lam n l * heterogeneousStirlingSecond (-lam) l k) := by
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le hkn)]
    have hlow : ∑ l ∈ Finset.range k,
        (-1 : A) ^ (n - l) *
          (heterogeneousStirlingFirst lam n l * heterogeneousStirlingSecond (-lam) l k) = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by
        rw [heterogeneousStirlingSecond_eq_zero_of_lt (-lam) (Finset.mem_range.mp hl),
          mul_zero, mul_zero]
    rw [hlow, zero_add, hIco]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [unsignedDegenerateStirlingFirst_def, neg_neg, heterogeneousStirlingSecond_def, neg_neg]
    ring
  rw [hsum]
  simp_rw [heterogeneousStirlingFirst_def, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ r ∈ Finset.range (n + 1),
      ∑ l ∈ Finset.range (n + 1),
          (-1 : A) ^ (n - l) *
            ((Nat.signedStirlingFirst n r : A) * (r.stirlingSecond l : A) * (-lam) ^ (r - l) *
              heterogeneousStirlingSecond (-lam) l k) =
        (Nat.stirlingFirst n r : A) * (r.stirlingSecond k : A) := fun r hr ↦ by
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have horth_arg :
        ∑ l ∈ Finset.range (r + 1),
            (r.stirlingSecond l : A) * lam ^ (r - l) *
              heterogeneousStirlingSecond (-lam) l k =
          (r.stirlingSecond k : A) := by
      have hcut : ∀ l ∈ Finset.range (r + 1),
          heterogeneousStirlingSecond (-lam) l k =
            ∑ m ∈ Finset.range (r + 1),
              degenerateStirlingFirst lam l m * (m.stirlingSecond k : A) := fun l hl ↦ by
        have hlr : l ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        rw [heterogeneousStirlingSecond_def, neg_neg, degenerateStirlingSecond_def]
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hlr)) fun m _ hml ↦ ?_
        have hlm : l < m := by simp only [Finset.mem_range, not_lt] at hml; omega
        simp [degenerateStirlingFirst_eq_zero_of_lt lam hlm]
      have hrew : ∑ l ∈ Finset.range (r + 1),
            (r.stirlingSecond l : A) * lam ^ (r - l) *
              heterogeneousStirlingSecond (-lam) l k =
          ∑ l ∈ Finset.range (r + 1), ∑ m ∈ Finset.range (r + 1),
            (r.stirlingSecond l : A) * lam ^ (r - l) *
              (degenerateStirlingFirst lam l m * (m.stirlingSecond k : A)) :=
        Finset.sum_congr rfl fun l hl ↦ by rw [hcut l hl, Finset.mul_sum]
      rw [hrew, Finset.sum_comm]
      have hinner2 : ∀ m ∈ Finset.range (r + 1),
          ∑ l ∈ Finset.range (r + 1),
              (r.stirlingSecond l : A) * lam ^ (r - l) *
                (degenerateStirlingFirst lam l m * (m.stirlingSecond k : A)) =
            if r = m then lam ^ (r - m) * (m.stirlingSecond k : A) else 0 := fun m hm ↦ by
        have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hfac : ∑ l ∈ Finset.range (r + 1),
              (r.stirlingSecond l : A) * lam ^ (r - l) *
                (degenerateStirlingFirst lam l m * (m.stirlingSecond k : A)) =
            (∑ l ∈ Finset.range (r + 1),
              (r.stirlingSecond l : A) * (Nat.signedStirlingFirst l m : A)) *
              (lam ^ (r - m) * (m.stirlingSecond k : A)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hlr : l ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          by_cases hml : m ≤ l
          · rw [degenerateStirlingFirst_def]
            have hpow : lam ^ (r - l) * lam ^ (l - m) = lam ^ (r - m) := by
              rw [← pow_add]; congr 1; omega
            calc
              (r.stirlingSecond l : A) * lam ^ (r - l) *
                  ((Nat.signedStirlingFirst l m : A) * lam ^ (l - m) * (m.stirlingSecond k : A))
                  = (r.stirlingSecond l : A) * (Nat.signedStirlingFirst l m : A) *
                      (lam ^ (r - l) * lam ^ (l - m)) * (m.stirlingSecond k : A) := by ring
              _ = (r.stirlingSecond l : A) * (Nat.signedStirlingFirst l m : A) *
                    (lam ^ (r - m) * (m.stirlingSecond k : A)) := by rw [hpow]; ring
          · have hlm : l < m := Nat.lt_of_not_le hml
            simp [degenerateStirlingFirst_eq_zero_of_lt lam hlm,
              Nat.signedStirlingFirst_eq_zero_of_lt hlm]
        have horth := congrArg (Int.cast (R := A))
          (Nat.sum_stirlingSecond_mul_signedStirlingFirst r m)
        simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_one,
          Int.cast_zero] at horth
        rw [hfac, horth]
        split_ifs with hrm
        · simp
        · simp
      rw [Finset.sum_congr rfl hinner2, Finset.sum_ite_eq]
      simp
    have hpull_eq :
        ∑ l ∈ Finset.range (n + 1),
            (-1 : A) ^ (n - l) *
              ((Nat.signedStirlingFirst n r : A) * (r.stirlingSecond l : A) * (-lam) ^ (r - l) *
                heterogeneousStirlingSecond (-lam) l k) =
          (Nat.stirlingFirst n r : A) *
            ∑ l ∈ Finset.range (r + 1),
              (r.stirlingSecond l : A) * lam ^ (r - l) *
                heterogeneousStirlingSecond (-lam) l k := by
      rw [Finset.mul_sum]
      have hsub :
          ∑ l ∈ Finset.range (r + 1),
              (-1 : A) ^ (n - l) *
                ((Nat.signedStirlingFirst n r : A) * (r.stirlingSecond l : A) * (-lam) ^ (r - l) *
                  heterogeneousStirlingSecond (-lam) l k) =
            ∑ l ∈ Finset.range (n + 1),
              (-1 : A) ^ (n - l) *
                ((Nat.signedStirlingFirst n r : A) * (r.stirlingSecond l : A) * (-lam) ^ (r - l) *
                  heterogeneousStirlingSecond (-lam) l k) := by
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hrn)) fun l _ hlr ↦ ?_
        have hrl : r < l := by simp only [Finset.mem_range, not_lt] at hlr; omega
        simp [Nat.stirlingSecond_eq_zero_of_lt hrl]
      rw [← hsub]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlr : l ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [Nat.signedStirlingFirst_def]
      push_cast
      have hpow : (-1 : A) ^ (n - l) * ((-1 : A) ^ (n - r) * (-lam) ^ (r - l)) =
          lam ^ (r - l) := by
        have h1 : (-lam) ^ (r - l) = (-1 : A) ^ (r - l) * lam ^ (r - l) := by
          rw [← mul_pow]; ring
        have h2 : (-1 : A) ^ (n - l) = (-1 : A) ^ (n - r) * (-1 : A) ^ (r - l) := by
          rw [← pow_add]; congr 1; omega
        have hsq1 : (-1 : A) ^ (n - r) * (-1 : A) ^ (n - r) = 1 := by rw [← mul_pow]; simp
        have hsq2 : (-1 : A) ^ (r - l) * (-1 : A) ^ (r - l) = 1 := by rw [← mul_pow]; simp
        rw [h1, h2]
        calc
          ((-1 : A) ^ (n - r) * (-1 : A) ^ (r - l)) *
              ((-1 : A) ^ (n - r) * ((-1 : A) ^ (r - l) * lam ^ (r - l)))
              = ((-1 : A) ^ (n - r) * (-1 : A) ^ (n - r)) *
                  ((-1 : A) ^ (r - l) * (-1 : A) ^ (r - l)) * lam ^ (r - l) := by ring
          _ = lam ^ (r - l) := by rw [hsq1, hsq2, one_mul, one_mul]
      calc
        (-1 : A) ^ (n - l) *
              ((-1 : A) ^ (n - r) * (Nat.stirlingFirst n r : A) *
                (r.stirlingSecond l : A) * (-lam) ^ (r - l) *
                heterogeneousStirlingSecond (-lam) l k)
            = (Nat.stirlingFirst n r : A) * (r.stirlingSecond l : A) *
                ((-1 : A) ^ (n - l) * ((-1 : A) ^ (n - r) * (-lam) ^ (r - l))) *
                heterogeneousStirlingSecond (-lam) l k := by ring
        _ = (Nat.stirlingFirst n r : A) * (r.stirlingSecond l : A) *
              lam ^ (r - l) * heterogeneousStirlingSecond (-lam) l k := by rw [hpow]
        _ = (Nat.stirlingFirst n r : A) *
              ((r.stirlingSecond l : A) * lam ^ (r - l) *
                heterogeneousStirlingSecond (-lam) l k) := by ring
    rw [hpull_eq, horth_arg]
  rw [Finset.sum_congr rfl hinner, Nat.lahNumber_eq_sum_stirlingFirst_mul_stirlingSecond,
    Nat.cast_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by push_cast; ring

/-- Equivalent binomial-coefficient form of Theorem 2.12 for $1 \le k \le n$ over any
commutative $\mathbb{Q}$-algebra $R$:
$\binom{n}{k}\binom{n - 1}{k - 1} = \frac{1}{(n - k)!} \sum_{l=k}^{n}
\genfrac{\{}{\}}{0pt}{}{l}{k}_\lambda \genfrac{[}{]}{0pt}{}{n}{l}_{-\lambda}$. -/
theorem choose_mul_choose_eq_inv_factorial_mul_sum_degenerateStirling {R : Type*} [CommRing R]
    [Algebra ℚ R] (lam : R) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (n.choose k : R) * ((n - 1).choose (k - 1) : R) =
      algebraMap ℚ R (1 / ((n - k).factorial : ℚ)) *
        ∑ l ∈ Finset.Icc k n,
          degenerateStirlingSecond lam l k * unsignedDegenerateStirlingFirst (-lam) n l := by
  rw [← lahNumber_eq_sum_degenerateStirlingSecond_mul_unsignedDegenerateStirlingFirst lam hkn]
  have h1 : k.factorial * Nat.lahNumber n k = n.factorial * (n - 1).choose (k - 1) :=
    Nat.factorial_mul_lahNumber (le_trans hk hkn) hk
  have h2 : n.choose k * k.factorial * (n - k).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hkn
  have hq : ((n.choose k : ℚ) * ((n - 1).choose (k - 1) : ℚ)) =
      (1 / ((n - k).factorial : ℚ)) * (Nat.lahNumber n k : ℚ) := by
    have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnk0 : ((n - k).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have h1q : (k.factorial : ℚ) * (Nat.lahNumber n k : ℚ) =
        (n.factorial : ℚ) * ((n - 1).choose (k - 1) : ℚ) := by exact_mod_cast h1
    have h2q : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
        (n.factorial : ℚ) := by exact_mod_cast h2
    have h3 : (k.factorial : ℚ) * (((n - k).factorial : ℚ) *
        ((n.choose k : ℚ) * ((n - 1).choose (k - 1) : ℚ))) =
        (k.factorial : ℚ) * (Nat.lahNumber n k : ℚ) := by
      calc
        (k.factorial : ℚ) * (((n - k).factorial : ℚ) *
            ((n.choose k : ℚ) * ((n - 1).choose (k - 1) : ℚ)))
            = ((n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ)) *
                ((n - 1).choose (k - 1) : ℚ) := by ring
        _ = (n.factorial : ℚ) * ((n - 1).choose (k - 1) : ℚ) := by rw [h2q]
        _ = (k.factorial : ℚ) * (Nat.lahNumber n k : ℚ) := h1q.symm
    have h4 : ((n - k).factorial : ℚ) *
        ((n.choose k : ℚ) * ((n - 1).choose (k - 1) : ℚ)) = (Nat.lahNumber n k : ℚ) :=
      mul_left_cancel₀ hk0 h3
    field_simp [hnk0]
    linarith
  have hcast := congrArg (algebraMap ℚ R) hq
  simpa only [map_mul, map_natCast] using hcast

/-- Convolution identity expressing Lah numbers in terms of heterogeneous Stirling numbers
of the second kind and unsigned degenerate Stirling numbers of the first kind:
$L(n, k) = \sum_{l=k}^{n} H_\lambda(l, k)\, \genfrac{[}{]}{0pt}{}{n}{l}_\lambda$
for all $k \le n$ over any commutative ring $A$. -/
theorem lahNumber_eq_sum_heterogeneousStirlingSecond_mul_unsignedDegenerateStirlingFirst
    (lam : A) {n k : ℕ} (hkn : k ≤ n) :
    (Nat.lahNumber n k : A) =
      ∑ l ∈ Finset.Icc k n,
        heterogeneousStirlingSecond lam l k * unsignedDegenerateStirlingFirst lam n l := by
  have h := lahNumber_eq_sum_degenerateStirlingSecond_mul_unsignedDegenerateStirlingFirst
    (-lam) hkn
  simpa only [heterogeneousStirlingSecond_def, neg_neg] using h

/-- Equivalent binomial-coefficient form of Theorem 2.13 for $1 \le k \le n$ over any
commutative $\mathbb{Q}$-algebra $R$:
$\binom{n}{k}\binom{n - 1}{k - 1} = \frac{1}{(n - k)!} \sum_{l=k}^{n}
H_\lambda(l, k)\, \genfrac{[}{]}{0pt}{}{n}{l}_\lambda$. -/
theorem choose_mul_choose_eq_inv_factorial_mul_sum_heterogeneousStirling {R : Type*} [CommRing R]
    [Algebra ℚ R] (lam : R) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (n.choose k : R) * ((n - 1).choose (k - 1) : R) =
      algebraMap ℚ R (1 / ((n - k).factorial : ℚ)) *
        ∑ l ∈ Finset.Icc k n,
          heterogeneousStirlingSecond lam l k * unsignedDegenerateStirlingFirst lam n l := by
  have h := choose_mul_choose_eq_inv_factorial_mul_sum_degenerateStirling (-lam) hk hkn
  simpa only [heterogeneousStirlingSecond_def, neg_neg] using h

end LahIdentities

end Papers.arxiv_2503_23473
