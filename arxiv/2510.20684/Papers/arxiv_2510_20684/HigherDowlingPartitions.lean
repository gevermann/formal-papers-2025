module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Funani Sinethemba, Ndiweni Odilo, Nkonkobe
   Sithembele, "Higher Order r-Dowling polynomials", arXiv:2510.20684,
   https://arxiv.org/abs/2510.20684. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2510_20684.GeneralizedBell

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# $r$-Whitney Numbers, $r$-Dowling Polynomials, and Colored Partition Models

Algebraic definitions, formal exponential generating functions, and finite combinatorial colored
partition models for $r$-Whitney numbers of the second kind $W_{m, r}(n, k)$, $r$-Dowling
polynomials $D_{m, r}^x(n)$, and higher-order non-degenerate $(r, m, x, \lambda)$-partitions
counted by $D^{\lambda, x}_{m, r}(n)$ in *Higher Order $r$-Dowling polynomials*
(`arXiv:2510.20684`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_20684.rWhitney`, `Papers.arxiv_2510_20684.rDowling`,
  `Papers.arxiv_2510_20684.rDowlingEGF`, `Papers.arxiv_2510_20684.rDowlingEGF_eq_subst`,
  `Papers.arxiv_2510_20684.rDowlingEGF_eq_div`: algebraic definitions and formal exponential
  generating function $\exp\bigl(r X + x \frac{e^{m X} - 1}{m}\bigr)$ of $r$-Whitney numbers and
  $r$-Dowling polynomials.
- `Papers.arxiv_2510_20684.RWhitneyPartition`,
  `Papers.arxiv_2510_20684.card_rWhitneyPartition`: colored set-partition model of `Fin (r + n)`
  into `k + r` blocks counted by $W_{m, r}(n, k)$.
- `Papers.arxiv_2510_20684.RDowlingPartition`,
  `Papers.arxiv_2510_20684.card_rDowlingPartition`: block- and element-colored set-partition
  model of `Fin (r + n)` counted by $D_{m, r}^x(n)$.
- `Papers.arxiv_2510_20684.RDowlingMaxPartition`,
  `Papers.arxiv_2510_20684.card_rDowlingMaxPartition`,
  `Papers.arxiv_2510_20684.rDowlingMaxPartition_def_erratum_counterexample`: literal four-bullet
  partition model (coloring non-maximal elements without $\lambda$-sectioning) counting
  $D^{1, x}_{m, r}(n)$ and explicit counterexample at $(n, r, m, x, \lambda) = (1, 1, 1, 1, 2)$.
- `Papers.arxiv_2510_20684.HigherDowlingPartition`,
  `Papers.arxiv_2510_20684.card_higherDowlingPartition`: repaired $(r, m, x, \lambda)$-partition
  model including $\lambda$-section assignment on non-distinguished blocks, counted by
  $D^{\lambda, x}_{m, r}(n)$.

## Source correspondence

Source file: `Dowling.tex` (`arXiv:2510.20684`):
- Section 1 (`Dowling.tex:196-205`): `RWhitneyPartition`, `card_rWhitneyPartition`.
- Section 1 (`Dowling.tex:206-216`): `rWhitney`,
  `rDowling`, `rDowlingEGF`, `rDowlingEGF_eq_subst`, `rDowlingEGF_eq_div`.
- Section 1 (`Dowling.tex:229-238`): `RDowlingPartition`, `card_rDowlingPartition`.
- Section 3 (`Dowling.tex:377-386`): `RDowlingMaxPartition`,
  `card_rDowlingMaxPartition`, `rDowlingMaxPartition_def_erratum_counterexample`,
  `HigherDowlingPartition`, `card_higherDowlingPartition`.

## Formalization Notes

- `Dowling.tex:377-386` lists four bullets for
  $(r, m, x, \lambda)$-partitions without mentioning the parameter $\lambda$, whereas the proofs in
  Section 3 (`Dowling.tex:399, 413, 426, 454`) assign each non-distinguished block independently to
  one of $\lambda$ sections. Without $\lambda$-sectioning, at $(n, r, m, x, \lambda) =
  (1, 1, 1, 1, 2)$ the four-bullet count is $2 \ne 3 = D^{2, 1}_{1, 1}(1)$.
-/

public section

namespace Papers.arxiv_2510_20684

open Finset PowerSeries

/-! ### Algebraic $r$-Whitney numbers and $r$-Dowling polynomials (`Dowling.tex:206-216`) -/

section AlgebraicDefs

variable {A : Type*} [CommRing A]

/-- $r$-Whitney numbers of the second kind $W_{m, r}(n, k) = S(n, k; 0, m, r)$ over any commutative
ring $A$. -/
def rWhitney (m r : A) (n k : ℕ) : A :=
  genStirling 0 m r n k

/-- Unfolding identity for `rWhitney`. -/
theorem rWhitney_def (m r : A) (n k : ℕ) :
    rWhitney m r n k = genStirling 0 m r n k := by
  rfl

/-- Base value $W_{m, r}(0, 0) = 1$. -/
theorem rWhitney_zero_zero (m r : A) :
    rWhitney m r 0 0 = 1 := by
  simp [rWhitney_def]

@[simp, grind =] theorem rWhitney_zero_succ (m r : A) (k : ℕ) :
    rWhitney m r 0 (k + 1) = 0 := by
  simp [rWhitney_def]

/-- Zero-column recurrence $W_{m, r}(n + 1, 0) = r W_{m, r}(n, 0)$. -/
theorem rWhitney_succ_zero (m r : A) (n : ℕ) :
    rWhitney m r (n + 1) 0 = r * rWhitney m r n 0 := by
  simp [rWhitney_def]

@[simp, grind =] theorem rWhitney_zero_right (m r : A) (n : ℕ) :
    rWhitney m r n 0 = r ^ n := by
  simp [rWhitney_def, degenerateDescFactorial_zero_left]

@[simp, grind =] theorem rWhitney_succ_succ (m r : A) (n k : ℕ) :
    rWhitney m r (n + 1) (k + 1) =
      rWhitney m r n k + (((k + 1 : ℕ) : A) * m + r) * rWhitney m r n (k + 1) := by
  rw [rWhitney_def, rWhitney_def, rWhitney_def, genStirling_rWhitney_rec]

@[simp, grind =] theorem rWhitney_self (m r : A) (n : ℕ) :
    rWhitney m r n n = 1 := by
  simp [rWhitney_def]

/-- Upper-triangular vanishing $W_{m, r}(n, k) = 0$ for $n < k$. -/
theorem rWhitney_eq_zero_of_lt (m r : A) {n k : ℕ} (h : n < k) :
    rWhitney m r n k = 0 := by
  rw [rWhitney_def, genStirling_eq_zero_of_lt 0 m r h]

/-- Ring homomorphisms preserve `rWhitney`. -/
theorem RingHom.map_rWhitney {B : Type*} [CommRing B] (f : A →+* B) (m r : A) (n k : ℕ) :
    f (rWhitney m r n k) = rWhitney (f m) (f r) n k := by
  simpa [rWhitney_def] using RingHom.map_genStirling f 0 m r n k

/-- $r$-Dowling polynomials $D_{m, r}^x(n) = \sum_{k=0}^n W_{m, r}(n, k) x^k$ over any commutative
ring $A$. -/
def rDowling (m r x : A) (n : ℕ) : A :=
  ∑ k ∈ Finset.range (n + 1), rWhitney m r n k * x ^ k

/-- Unfolding identity for `rDowling`. -/
theorem rDowling_def (m r x : A) (n : ℕ) :
    rDowling m r x n = ∑ k ∈ Finset.range (n + 1), rWhitney m r n k * x ^ k := by
  rfl

/-- Equivalence $D_{m, r}^x(n) = B_n(x, 0, m, r)$ with non-degenerate generalized Bell
polynomials. -/
theorem rDowling_eq_genBell (m r x : A) (n : ℕ) :
    rDowling m r x n = genBell x 0 m r n := by
  simp [rDowling_def, genBell_def, rWhitney_def]

/-- Specialization identity $D_{m, r}^x(n) = D^{1, x}_{m, r}(n; 0)$ relating $r$-Dowling
polynomials to order-$1$ higher-order $r$-Dowling polynomials. -/
theorem rDowling_eq_higherDowling_one (m r x : A) (n : ℕ) :
    rDowling m r x n = higherDowling 1 x 0 m r n := by
  rw [rDowling_eq_genBell, higherDowling_eq_genBell, one_mul]

@[simp, grind =] theorem rDowling_zero (m r x : A) :
    rDowling m r x 0 = 1 := by
  rw [rDowling_eq_genBell, genBell_zero]

@[simp, grind =] theorem rDowling_one (m r x : A) :
    rDowling m r x 1 = r + x := by
  rw [rDowling_eq_genBell, genBell_one]

/-- Ring homomorphisms preserve `rDowling`. -/
theorem RingHom.map_rDowling {B : Type*} [CommRing B] (f : A →+* B) (m r x : A) (n : ℕ) :
    f (rDowling m r x n) = rDowling (f m) (f r) (f x) n := by
  simpa [rDowling_eq_genBell] using RingHom.map_genBell f x 0 m r n

end AlgebraicDefs

/-! ### Formal exponential generating function of $r$-Dowling polynomials (`Dowling.tex:209-213`) -/

section RDowlingEGF

private lemma eq_of_derivative_eq_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    {F G H : R⟦X⟧} (h0 : constantCoeff F = constantCoeff G)
    (hF : d⁄dX F = H * F) (hG : d⁄dX G = H * G) : F = G := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa using h0
    | succ k =>
      have hk_inv : algebraMap ℚ R ((k + 1 : ℚ)⁻¹) * ((k + 1 : ℕ) : R) = 1 := by
        rw [← map_natCast (algebraMap ℚ R) (k + 1), ← map_mul, Nat.cast_add, Nat.cast_one,
          inv_mul_cancel₀ (by positivity), map_one]
      have hstep : ∀ P : R⟦X⟧, d⁄dX P = H * P →
          coeff (k + 1) P =
            algebraMap ℚ R ((k + 1 : ℚ)⁻¹) *
              ∑ ij ∈ Finset.antidiagonal k, coeff ij.1 H * coeff ij.2 P := by
        intro P hP
        have hc := congrArg (coeff k) hP
        rw [coeff_derivative, coeff_mul] at hc
        calc coeff (k + 1) P
            = (algebraMap ℚ R ((k + 1 : ℚ)⁻¹) * ((k + 1 : ℕ) : R)) * coeff (k + 1) P := by
                rw [hk_inv, one_mul]
          _ = algebraMap ℚ R ((k + 1 : ℚ)⁻¹) * (coeff (k + 1) P * ((k : R) + 1)) := by
                push_cast; ring
          _ = algebraMap ℚ R ((k + 1 : ℚ)⁻¹) *
                ∑ ij ∈ Finset.antidiagonal k, coeff ij.1 H * coeff ij.2 P := by rw [hc]
      rw [hstep F hF, hstep G hG]
      congr 1
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      have hlt : ij.2 < k + 1 :=
        Nat.lt_succ_of_le (Nat.le.intro (by simpa [add_comm] using Finset.mem_antidiagonal.mp hij))
      rw [ih ij.2 hlt]

private lemma constantCoeff_exp_subst {R : Type*} [CommRing R] [Algebra ℚ R] {a : R⟦X⟧}
    (ha : constantCoeff a = 0) : constantCoeff ((exp R).subst a) = 1 := by
  have hsa : HasSubst a := HasSubst.of_constantCoeff_zero' ha
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' hsa, finsum_eq_single _ 0]
  · simp
  · intro d hd
    simp [coeff_zero_eq_constantCoeff, ha, zero_pow hd]

private lemma exp_subst_add {R : Type*} [CommRing R] [Algebra ℚ R] {f g : R⟦X⟧}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) :
    (exp R).subst (f + g) = (exp R).subst f * (exp R).subst g := by
  have hsf : HasSubst f := HasSubst.of_constantCoeff_zero' hf
  have hsg : HasSubst g := HasSubst.of_constantCoeff_zero' hg
  have hsfg : HasSubst (f + g) := hsf.add hsg
  have hfg0 : constantCoeff (f + g) = 0 := by simp [hf, hg]
  have h0 : constantCoeff ((exp R).subst (f + g)) =
      constantCoeff ((exp R).subst f * (exp R).subst g) := by
    rw [map_mul, constantCoeff_exp_subst hfg0, constantCoeff_exp_subst hf,
      constantCoeff_exp_subst hg, mul_one]
  have hd1 : d⁄dX ((exp R).subst (f + g)) =
      (d⁄dX f + d⁄dX g) * (exp R).subst (f + g) := by
    rw [derivative_subst hsfg, derivative_exp, map_add, mul_comm]
  have hd2 : d⁄dX ((exp R).subst f * (exp R).subst g) =
      (d⁄dX f + d⁄dX g) * ((exp R).subst f * (exp R).subst g) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_subst hsf,
      derivative_subst hsg, derivative_exp]
    ring
  exact eq_of_derivative_eq_mul h0 hd1 hd2

/-- Formal exponential generating function $\sum_{n=0}^\infty D_{m, r}^x(n) \frac{X^n}{n!}$ in
$R\llbracket X \rrbracket$ over a commutative $\mathbb{Q}$-algebra $R$. -/
def rDowlingEGF {R : Type*} [CommRing R] [Algebra ℚ R] (m r x : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • rDowling m r x n

/-- Unfolding identity for `rDowlingEGF`. -/
theorem rDowlingEGF_def {R : Type*} [CommRing R] [Algebra ℚ R] (m r x : R) :
    rDowlingEGF m r x = PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • rDowling m r x n := by
  rfl

@[simp, grind =] theorem coeff_rDowlingEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (m r x : R) (n : ℕ) :
    coeff n (rDowlingEGF m r x) = (n.factorial : ℚ)⁻¹ • rDowling m r x n := by
  simp [rDowlingEGF_def]

/-- Identification of `rDowlingEGF` with the non-degenerate `genBellEGF`. -/
theorem rDowlingEGF_eq_genBellEGF {R : Type*} [CommRing R] [Algebra ℚ R] (m r x : R) :
    rDowlingEGF m r x = genBellEGF x 0 m r := by
  ext n
  simp [rDowling_eq_genBell]

/-- Multiplicative formal exponential generating function identity for $r$-Dowling polynomials
over any commutative $\mathbb{Q}$-algebra $R$:
$\sum_{n=0}^\infty D_{m, r}^x(n) \frac{X^n}{n!} = e^{r X} \exp\bigl(x \frac{e^{m X} - 1}{m}\bigr)$.
-/
theorem rDowlingEGF_eq {R : Type*} [CommRing R] [Algebra ℚ R] (m r x : R) :
    rDowlingEGF m r x =
      rescale r (exp R) * (exp R).subst (C x * degExpSubOneDiv 0 m) := by
  rw [rDowlingEGF_eq_genBellEGF, genBellEGF_eq, degExp_zero_left]

/-- Single-exponential composition form of the $r$-Dowling generating function over any commutative
$\mathbb{Q}$-algebra $R$:
$\sum_{n=0}^\infty D_{m, r}^x(n) \frac{X^n}{n!} =
\exp\bigl(r X + x \frac{e^{m X} - 1}{m}\bigr)$. -/
theorem rDowlingEGF_eq_subst {R : Type*} [CommRing R] [Algebra ℚ R] (m r x : R) :
    rDowlingEGF m r x = (exp R).subst (C r * X + C x * degExpSubOneDiv 0 m) := by
  have hr0 : constantCoeff (C r * X : R⟦X⟧) = 0 := by simp
  have hx0 : constantCoeff (C x * degExpSubOneDiv 0 m) = 0 := by simp
  have hresc : rescale r (exp R) = (exp R).subst (C r * X) := by
    rw [rescale_eq_subst]
    congr 1
    ext k
    simp [Algebra.smul_def]
  rw [rDowlingEGF_eq, hresc, ← exp_subst_add hr0 hx0]

/-- Explicit division form of the $r$-Dowling generating function over a characteristic-zero field
when $m \ne 0$:
$\sum_{n=0}^\infty D_{m, r}^x(n) \frac{X^n}{n!} =
\exp\bigl(r X + \frac{x}{m} (e^{m X} - 1)\bigr)$. -/
theorem rDowlingEGF_eq_div {K : Type*} [Field K] [CharZero K] (m r x : K) (hm : m ≠ 0) :
    rDowlingEGF m r x = (exp K).subst (C r * X + C (x / m) * (rescale m (exp K) - 1)) := by
  rw [rDowlingEGF_eq_subst]
  have hdiv : C x * degExpSubOneDiv 0 m = C (x / m) * (rescale m (exp K) - 1) := by
    calc C x * degExpSubOneDiv 0 m
        = C (x / m) * (C m * degExpSubOneDiv 0 m) := by
            rw [← mul_assoc, ← map_mul, div_mul_cancel₀ x hm]
      _ = C (x / m) * (rescale m (exp K) - 1) := by
            rw [C_mul_degExpSubOneDiv, degExp_zero_left]
  rw [hdiv]

/-- Additive factorization in the parameter $x$ for `rDowlingEGF`:
$\sum_{n=0}^\infty D_{m, r}^{x + y}(n) \frac{X^n}{n!} =
\bigl(\sum_{n=0}^\infty D_{m, r}^x(n) \frac{X^n}{n!}\bigr)
\bigl(\sum_{n=0}^\infty D_{m, 0}^y(n) \frac{X^n}{n!}\bigr)$. -/
theorem rDowlingEGF_add_x {R : Type*} [CommRing R] [Algebra ℚ R] (m r x y : R) :
    rDowlingEGF m r (x + y) = rDowlingEGF m r x * rDowlingEGF m 0 y := by
  have hx0 : constantCoeff (C x * degExpSubOneDiv 0 m) = 0 := by simp
  have hy0 : constantCoeff (C y * degExpSubOneDiv 0 m) = 0 := by simp
  rw [rDowlingEGF_eq, rDowlingEGF_eq, rDowlingEGF_eq]
  have hsplit : C (x + y) * degExpSubOneDiv 0 m =
      C x * degExpSubOneDiv 0 m + C y * degExpSubOneDiv 0 m := by
    rw [map_add, add_mul]
  have h0 : rescale (0 : R) (exp R) = 1 := by
    ext k
    cases k <;> simp
  rw [hsplit, exp_subst_add hx0 hy0, h0, one_mul, mul_assoc]

end RDowlingEGF

/-! ### Colored partition models and bijective enumeration (`Dowling.tex:196-238, 377-386`) -/

section ColoredPartitions

/-- Combinatorial $r$-Whitney colored partition of `Fin (r + n)` into `k + r` blocks: the first
`r` elements `Fin.castAdd n i` lie in pairwise distinct uncolored blocks, and in every
non-distinguished block each element strictly greater than the block minimum receives one of `m`
colors independently. -/
structure RWhitneyPartition (n k m r : ℕ) where
  /-- Underlying set partition of `Fin (r + n)`. -/
  partition : Finpartition (Finset.univ : Finset (Fin (r + n)))
  /-- Total number of blocks is `k + r` (`r` distinguished and `k` non-distinguished). -/
  card_parts : #partition.parts = k + r
  /-- The first `r` elements `Fin.castAdd n i` lie in pairwise distinct blocks. -/
  distinguished_inj : Function.Injective fun i : Fin r ↦ partition.part (Fin.castAdd n i)
  /-- Independent `m`-coloring of all non-minimal elements in non-distinguished blocks. -/
  elemColor :
    {a : Fin (r + n) //
      (∀ i : Fin r, Fin.castAdd n i ∉ partition.part a) ∧
        (partition.part a).min' (partition.part_nonempty.mpr (Finset.mem_univ a)) < a} → Fin m

/-- Combinatorial $r$-Dowling colored partition of `Fin (r + n)`: the first `r` elements lie in
pairwise distinct uncolored blocks, non-minimal elements of non-distinguished blocks are colored in
`Fin m`, and each non-distinguished block is colored in `Fin x`. -/
structure RDowlingPartition (n m r x : ℕ) where
  /-- Underlying set partition of `Fin (r + n)`. -/
  partition : Finpartition (Finset.univ : Finset (Fin (r + n)))
  /-- The first `r` elements `Fin.castAdd n i` lie in pairwise distinct blocks. -/
  distinguished_inj : Function.Injective fun i : Fin r ↦ partition.part (Fin.castAdd n i)
  /-- Independent `m`-coloring of all non-minimal elements in non-distinguished blocks. -/
  elemColor :
    {a : Fin (r + n) //
      (∀ i : Fin r, Fin.castAdd n i ∉ partition.part a) ∧
        (partition.part a).min' (partition.part_nonempty.mpr (Finset.mem_univ a)) < a} → Fin m
  /-- Independent `x`-coloring of all non-distinguished blocks. -/
  blockColor :
    {B : Finset (Fin (r + n)) // B ∈ partition.parts ∧ ∀ i : Fin r, Fin.castAdd n i ∉ B} → Fin x

/-- Literal four-bullet standard-form colored partition of `Fin (r + n)` (omitting $\lambda$-section
assignment): the first `r` elements lie in distinct uncolored blocks, all non-maximal elements in
non-distinguished blocks are colored in `Fin m`, and non-distinguished blocks are colored in
`Fin x`. -/
structure RDowlingMaxPartition (n r m x : ℕ) where
  /-- Underlying set partition of `Fin (r + n)`. -/
  partition : Finpartition (Finset.univ : Finset (Fin (r + n)))
  /-- The first `r` elements `Fin.castAdd n i` lie in pairwise distinct blocks. -/
  distinguished_inj : Function.Injective fun i : Fin r ↦ partition.part (Fin.castAdd n i)
  /-- Independent `m`-coloring of all non-maximal elements in non-distinguished blocks. -/
  elemColor :
    {a : Fin (r + n) //
      (∀ i : Fin r, Fin.castAdd n i ∉ partition.part a) ∧
        a < (partition.part a).max' (partition.part_nonempty.mpr (Finset.mem_univ a))} → Fin m
  /-- Independent `x`-coloring of all non-distinguished blocks. -/
  blockColor :
    {B : Finset (Fin (r + n)) // B ∈ partition.parts ∧ ∀ i : Fin r, Fin.castAdd n i ∉ B} → Fin x

/-- Repaired $(r, m, x, \lambda)$-partition of `Fin (r + n)`: the first `r` elements lie in
pairwise distinct uncolored blocks, non-maximal elements of non-distinguished blocks are colored in
`Fin m`, and each non-distinguished block is colored in `Fin x` and assigned to one of `lam`
sections in `Fin lam`. -/
structure HigherDowlingPartition (n r m x lam : ℕ) where
  /-- Underlying set partition of `Fin (r + n)`. -/
  partition : Finpartition (Finset.univ : Finset (Fin (r + n)))
  /-- The first `r` elements `Fin.castAdd n i` lie in pairwise distinct blocks. -/
  distinguished_inj : Function.Injective fun i : Fin r ↦ partition.part (Fin.castAdd n i)
  /-- Independent `m`-coloring of all non-maximal elements in non-distinguished blocks. -/
  elemColor :
    {a : Fin (r + n) //
      (∀ i : Fin r, Fin.castAdd n i ∉ partition.part a) ∧
        a < (partition.part a).max' (partition.part_nonempty.mpr (Finset.mem_univ a))} → Fin m
  /-- Independent `x`-coloring of all non-distinguished blocks. -/
  blockColor :
    {B : Finset (Fin (r + n)) // B ∈ partition.parts ∧ ∀ i : Fin r, Fin.castAdd n i ∉ B} → Fin x
  /-- Assignment of each non-distinguished block to one of `lam` sections. -/
  blockSection :
    {B : Finset (Fin (r + n)) // B ∈ partition.parts ∧ ∀ i : Fin r, Fin.castAdd n i ∉ B} → Fin lam

private abbrev RDistBase (n r : ℕ) : Type :=
  {P : Finpartition (Finset.univ : Finset (Fin (r + n))) //
    Function.Injective fun i : Fin r ↦ P.part (Fin.castAdd n i)}

/-- Sigma-type decomposition of `RWhitneyPartition n k m r`. -/
def rWhitneyPartitionSigmaEquiv (n k m r : ℕ) :
    RWhitneyPartition n k m r ≃
      Σ P : {P : Finpartition (Finset.univ : Finset (Fin (r + n))) //
          #P.parts = k + r ∧ Function.Injective fun i : Fin r ↦ P.part (Fin.castAdd n i)},
        ({a : Fin (r + n) //
          (∀ i : Fin r, Fin.castAdd n i ∉ P.1.part a) ∧
            (P.1.part a).min' (P.1.part_nonempty.mpr (Finset.mem_univ a)) < a} → Fin m) where
  toFun w := ⟨⟨w.partition, ⟨w.card_parts, w.distinguished_inj⟩⟩, w.elemColor⟩
  invFun s := ⟨s.1.1, s.1.2.1, s.1.2.2, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite-type instance on `RWhitneyPartition n k m r`. -/
noncomputable instance instFintypeRWhitneyPartition (n k m r : ℕ) :
    Fintype (RWhitneyPartition n k m r) := by
  classical
  exact Fintype.ofEquiv _ (rWhitneyPartitionSigmaEquiv n k m r).symm

/-- Sigma-type decomposition of `RDowlingPartition n m r x`. -/
def rDowlingPartitionSigmaEquiv (n m r x : ℕ) :
    RDowlingPartition n m r x ≃
      Σ P : {P : Finpartition (Finset.univ : Finset (Fin (r + n))) //
          Function.Injective fun i : Fin r ↦ P.part (Fin.castAdd n i)},
        (({a : Fin (r + n) //
            (∀ i : Fin r, Fin.castAdd n i ∉ P.1.part a) ∧
              (P.1.part a).min' (P.1.part_nonempty.mpr (Finset.mem_univ a)) < a} → Fin m) ×
          ({B : Finset (Fin (r + n)) // B ∈ P.1.parts ∧ ∀ i : Fin r, Fin.castAdd n i ∉ B} →
            Fin x)) where
  toFun w := ⟨⟨w.partition, w.distinguished_inj⟩, ⟨w.elemColor, w.blockColor⟩⟩
  invFun s := ⟨s.1.1, s.1.2, s.2.1, s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite-type instance on `RDowlingPartition n m r x`. -/
noncomputable instance instFintypeRDowlingPartition (n m r x : ℕ) :
    Fintype (RDowlingPartition n m r x) := by
  classical
  exact Fintype.ofEquiv _ (rDowlingPartitionSigmaEquiv n m r x).symm

/-- Sigma-type decomposition of `RDowlingMaxPartition n r m x`. -/
def rDowlingMaxPartitionSigmaEquiv (n r m x : ℕ) :
    RDowlingMaxPartition n r m x ≃
      Σ P : {P : Finpartition (Finset.univ : Finset (Fin (r + n))) //
          Function.Injective fun i : Fin r ↦ P.part (Fin.castAdd n i)},
        (({a : Fin (r + n) //
            (∀ i : Fin r, Fin.castAdd n i ∉ P.1.part a) ∧
              a < (P.1.part a).max' (P.1.part_nonempty.mpr (Finset.mem_univ a))} → Fin m) ×
          ({B : Finset (Fin (r + n)) // B ∈ P.1.parts ∧ ∀ i : Fin r, Fin.castAdd n i ∉ B} →
            Fin x)) where
  toFun w := ⟨⟨w.partition, w.distinguished_inj⟩, ⟨w.elemColor, w.blockColor⟩⟩
  invFun s := ⟨s.1.1, s.1.2, s.2.1, s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite-type instance on `RDowlingMaxPartition n r m x`. -/
noncomputable instance instFintypeRDowlingMaxPartition (n r m x : ℕ) :
    Fintype (RDowlingMaxPartition n r m x) := by
  classical
  exact Fintype.ofEquiv _ (rDowlingMaxPartitionSigmaEquiv n r m x).symm

/-- Canonical equivalence combining block sectioning in `Fin lam` and block coloring in `Fin x`
into a single `Fin (lam * x)` label on each non-distinguished block. -/
def higherDowlingPartitionEquivMax (n r m x lam : ℕ) :
    HigherDowlingPartition n r m x lam ≃ RDowlingMaxPartition n r m (lam * x) where
  toFun w :=
    { partition := w.partition
      distinguished_inj := w.distinguished_inj
      elemColor := w.elemColor
      blockColor := fun B ↦ finProdFinEquiv (w.blockSection B, w.blockColor B) }
  invFun w :=
    { partition := w.partition
      distinguished_inj := w.distinguished_inj
      elemColor := w.elemColor
      blockColor := fun B ↦ (finProdFinEquiv.symm (w.blockColor B)).2
      blockSection := fun B ↦ (finProdFinEquiv.symm (w.blockColor B)).1 }
  left_inv w := by
    cases w
    dsimp only
    congr <;> funext B <;> simp [finProdFinEquiv.symm_apply_apply]
  right_inv w := by
    cases w
    dsimp only
    congr
    funext B
    exact (Prod.mk.eta (p := finProdFinEquiv.symm _)).symm ▸
      finProdFinEquiv.apply_symm_apply _

/-- Finite-type instance on `HigherDowlingPartition n r m x lam`. -/
noncomputable instance instFintypeHigherDowlingPartition (n r m x lam : ℕ) :
    Fintype (HigherDowlingPartition n r m x lam) :=
  Fintype.ofEquiv _ (higherDowlingPartitionEquivMax n r m x lam).symm

/-! #### Fiberwise equivalence between non-minimal and non-maximal element colorings -/

private def nonDistBlocks {n r : ℕ} (P : Finpartition (Finset.univ : Finset (Fin (r + n)))) :
    Finset (Finset (Fin (r + n))) :=
  P.parts.filter fun B ↦ ∀ i : Fin r, Fin.castAdd n i ∉ B

private def coloredWeight {n r : ℕ} (P : Finpartition (Finset.univ : Finset (Fin (r + n)))) : ℕ :=
  ∑ B ∈ nonDistBlocks P, (#B - 1)

private lemma card_distBlocks_eq {n r : ℕ} (P : RDistBase n r) :
    #(P.1.parts.filter fun B ↦ ¬ ∀ i : Fin r, Fin.castAdd n i ∉ B) = r := by
  have himg : (P.1.parts.filter fun B ↦ ¬ ∀ i : Fin r, Fin.castAdd n i ∉ B) =
      Finset.univ.map ⟨fun i : Fin r ↦ P.1.part (Fin.castAdd n i), P.2⟩ := by
    ext B
    simp only [Finset.mem_filter, not_forall, Finset.mem_map, Finset.mem_univ,
      Function.Embedding.coeFn_mk, true_and]
    constructor
    · rintro ⟨hB, i, hi⟩
      rw [Classical.not_not] at hi
      exact ⟨i, P.1.part_eq_of_mem hB hi⟩
    · rintro ⟨i, rfl⟩
      refine ⟨P.1.part_mem.mpr (Finset.mem_univ _), i, ?_⟩
      rw [Classical.not_not]
      exact P.1.mem_part_self.mpr (Finset.mem_univ _)
  rw [himg, Finset.card_map, Finset.card_fin]

private lemma card_parts_eq_nonDistBlocks_add {n r : ℕ} (P : RDistBase n r) :
    #P.1.parts = #(nonDistBlocks P.1) + r := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := P.1.parts) (p := fun B ↦ ∀ i : Fin r, Fin.castAdd n i ∉ B)
  rw [card_distBlocks_eq P] at hsplit
  exact hsplit.symm

private lemma card_nonDistBlocks_le {n r : ℕ} (P : RDistBase n r) :
    #(nonDistBlocks P.1) ≤ n := by
  have hle : #P.1.parts ≤ #(Finset.univ : Finset (Fin (r + n))) := P.1.card_parts_le_card
  rw [Finset.card_fin, card_parts_eq_nonDistBlocks_add P] at hle
  omega

private lemma card_nonChosen_subtype_eq {n r : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (r + n))))
    (pred : Fin (r + n) → Prop) [DecidablePred pred]
    (pick : ∀ B : Finset (Fin (r + n)), B.Nonempty → Fin (r + n))
    (hpick_mem : ∀ B hB, pick B hB ∈ B)
    (hpred_iff : ∀ B (hB : B ∈ P.parts), ∀ a ∈ B,
      pred a ↔ (∀ i : Fin r, Fin.castAdd n i ∉ B) ∧ a ≠ pick B (P.nonempty_of_mem_parts hB)) :
    Fintype.card {a : Fin (r + n) // pred a} = coloredWeight P := by
  rw [Fintype.card_subtype]
  have hdisj : (P.parts : Set (Finset (Fin (r + n)))).PairwiseDisjoint
      (fun B ↦ B.filter pred) :=
    fun B₁ hB₁ B₂ hB₂ hne ↦
      (P.supIndep.pairwiseDisjoint hB₁ hB₂ hne).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hbi : (Finset.univ.filter pred) = P.parts.biUnion (fun B ↦ B.filter pred) := by
    conv_lhs => rw [P.biUnion_parts.symm]
    ext a
    simp only [Finset.mem_filter, Finset.mem_biUnion, id_eq]
    exact ⟨fun ⟨⟨B, hB, ha⟩, hp⟩ ↦ ⟨B, hB, ha, hp⟩,
      fun ⟨B, hB, ha, hp⟩ ↦ ⟨⟨B, hB, ha⟩, hp⟩⟩
  rw [hbi, Finset.card_biUnion hdisj]
  have hterm : ∀ B ∈ P.parts,
      #(B.filter pred) = if (∀ i : Fin r, Fin.castAdd n i ∉ B) then #B - 1 else 0 := by
    intro B hB
    have hBne : B.Nonempty := P.nonempty_of_mem_parts hB
    split_ifs with hnd
    · have hfilt : B.filter pred = B.erase (pick B hBne) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨ha, hp⟩ ↦ ⟨((hpred_iff B hB a ha).mp hp).2, ha⟩,
          fun ⟨hne, ha⟩ ↦ ⟨ha, (hpred_iff B hB a ha).mpr ⟨hnd, hne⟩⟩⟩
      rw [hfilt, Finset.card_erase_of_mem (hpick_mem B hBne)]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun a ha hp ↦ hnd ((hpred_iff B hB a ha).mp hp).1
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  rfl

private lemma card_min_subtype_eq {n r : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (r + n)))) :
    Fintype.card {a : Fin (r + n) //
      (∀ i : Fin r, Fin.castAdd n i ∉ P.part a) ∧
        (P.part a).min' (P.part_nonempty.mpr (Finset.mem_univ a)) < a} =
      coloredWeight P := by
  classical
  refine card_nonChosen_subtype_eq P _ (fun B hB ↦ B.min' hB) (fun B hB ↦ Finset.min'_mem B hB)
    fun B hB a ha ↦ ?_
  have hpart : P.part a = B := P.part_eq_of_mem hB ha
  simp only [hpart]
  exact and_congr_right fun _ ↦
    ⟨fun hlt ↦ ne_of_gt hlt, fun hne ↦ lt_of_le_of_ne (Finset.min'_le B a ha) hne.symm⟩

private lemma card_max_subtype_eq {n r : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (r + n)))) :
    Fintype.card {a : Fin (r + n) //
      (∀ i : Fin r, Fin.castAdd n i ∉ P.part a) ∧
        a < (P.part a).max' (P.part_nonempty.mpr (Finset.mem_univ a))} =
      coloredWeight P := by
  classical
  refine card_nonChosen_subtype_eq P _ (fun B hB ↦ B.max' hB) (fun B hB ↦ Finset.max'_mem B hB)
    fun B hB a ha ↦ ?_
  have hpart : P.part a = B := P.part_eq_of_mem hB ha
  simp only [hpart]
  exact and_congr_right fun _ ↦
    ⟨fun hlt ↦ ne_of_lt hlt, fun hne ↦ lt_of_le_of_ne (Finset.le_max' B a ha) hne⟩

/-- Fiberwise equivalence between `RDowlingMaxPartition n r m x` (coloring all non-maximal
elements in each non-distinguished block) and `RDowlingPartition n m r x` (coloring all
non-minimal elements in each non-distinguished block). -/
noncomputable def rDowlingMaxPartitionEquiv (n r m x : ℕ) :
    RDowlingMaxPartition n r m x ≃ RDowlingPartition n m r x := by
  classical
  exact (rDowlingMaxPartitionSigmaEquiv n r m x).trans <|
    (Equiv.sigmaCongrRight fun P ↦
      Equiv.prodCongrLeft fun _ ↦
        Equiv.arrowCongr
          (Fintype.equivOfCardEq ((card_max_subtype_eq P.1).trans (card_min_subtype_eq P.1).symm))
          (Equiv.refl (Fin m))).trans
      (rDowlingPartitionSigmaEquiv n m r x).symm

/-! #### Inductive partition step on `RDistBase` -/

private def pushBlock {n r : ℕ} (B : Finset (Fin (r + n))) : Finset (Fin (r + (n + 1))) :=
  B.map Fin.castSuccEmb

private def pushBlockEmb (n r : ℕ) : Finset (Fin (r + n)) ↪ Finset (Fin (r + (n + 1))) where
  toFun := pushBlock
  inj' _ _ h := Finset.map_injective Fin.castSuccEmb h

@[simp] private lemma pushBlockEmb_apply {n r : ℕ} (B : Finset (Fin (r + n))) :
    pushBlockEmb n r B = pushBlock B :=
  rfl

private def pullBlock {n r : ℕ} (B : Finset (Fin (r + (n + 1)))) : Finset (Fin (r + n)) :=
  Finset.univ.filter fun a ↦ Fin.castSucc a ∈ B

private lemma castAdd_succ_eq {n r : ℕ} (i : Fin r) :
    Fin.castAdd (n + 1) i = Fin.castSucc (Fin.castAdd n i) :=
  Fin.ext rfl

private lemma castAdd_ne_last {n r : ℕ} (i : Fin r) :
    Fin.castAdd (n + 1) i ≠ Fin.last (r + n) := by
  rw [castAdd_succ_eq]
  exact Fin.castSucc_ne_last _

@[simp] private lemma mem_pushBlock {n r : ℕ} {B : Finset (Fin (r + n))} {a : Fin (r + n)} :
    Fin.castSucc a ∈ pushBlock B ↔ a ∈ B := by
  simp [pushBlock]

@[simp] private lemma card_pushBlock {n r : ℕ} (B : Finset (Fin (r + n))) :
    #(pushBlock B) = #B :=
  Finset.card_map _

@[simp] private lemma last_notMem_pushBlock {n r : ℕ} (B : Finset (Fin (r + n))) :
    Fin.last (r + n) ∉ pushBlock B := by
  simp [pushBlock, Fin.castSucc_ne_last]

@[simp] private lemma mem_pullBlock {n r : ℕ} {B : Finset (Fin (r + (n + 1)))} {a : Fin (r + n)} :
    a ∈ pullBlock B ↔ Fin.castSucc a ∈ B := by
  simp [pullBlock]

@[simp] private lemma pullBlock_pushBlock {n r : ℕ} (B : Finset (Fin (r + n))) :
    pullBlock (pushBlock B) = B := by
  ext a
  simp

@[simp] private lemma pullBlock_insert_last_pushBlock {n r : ℕ} (B : Finset (Fin (r + n))) :
    pullBlock (insert (Fin.last (r + n)) (pushBlock B)) = B := by
  ext a
  simp [Fin.castSucc_ne_last]

private lemma pushBlock_pullBlock_of_notMem {n r : ℕ} {B : Finset (Fin (r + (n + 1)))}
    (h : Fin.last (r + n) ∉ B) : pushBlock (pullBlock B) = B := by
  ext y
  induction y using Fin.lastCases with
  | last => simp [h]
  | cast a => simp

private lemma insert_last_pushBlock_pullBlock_of_mem {n r : ℕ} {B : Finset (Fin (r + (n + 1)))}
    (h : Fin.last (r + n) ∈ B) : insert (Fin.last (r + n)) (pushBlock (pullBlock B)) = B := by
  ext y
  induction y using Fin.lastCases with
  | last => simp [h]
  | cast a => simp [Fin.castSucc_ne_last]

private def insertSingletonPart {n r : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (r + n)))) :
    Finpartition (Finset.univ : Finset (Fin (r + (n + 1)))) :=
  Finpartition.ofExistsUnique
    (insert {Fin.last (r + n)} (P.parts.map (pushBlockEmb n r)))
    (fun _ _ _ _ ↦ Finset.mem_univ _)
    (by
      intro y _
      induction y using Fin.lastCases with
      | last =>
        refine ⟨{Fin.last (r + n)}, ⟨Finset.mem_insert_self _ _, Finset.mem_singleton_self _⟩, ?_⟩
        rintro t ⟨ht, hmem⟩
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · rfl
        · obtain ⟨B, _, rfl⟩ := Finset.mem_map.mp ht'
          exact absurd hmem (last_notMem_pushBlock B)
      | cast a =>
        refine ⟨pushBlock (P.part a), ⟨Finset.mem_insert_of_mem (Finset.mem_map.mpr
          ⟨P.part a, P.part_mem.mpr (Finset.mem_univ a), rfl⟩),
          mem_pushBlock.mpr (P.mem_part_self.mpr (Finset.mem_univ a))⟩, ?_⟩
        rintro t ⟨ht, hmem⟩
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact absurd (Finset.mem_singleton.mp hmem) (Fin.castSucc_ne_last a)
        · obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp ht'
          simp only [pushBlockEmb_apply] at hmem ⊢
          rw [P.part_eq_of_mem hB (mem_pushBlock.mp hmem)])
    (by
      intro h
      rcases Finset.mem_insert.mp h with heq | hmap
      · exact Finset.singleton_ne_empty _ heq.symm
      · obtain ⟨B, hB, heq⟩ := Finset.mem_map.mp hmap
        exact P.ne_empty hB (Finset.map_eq_empty.mp heq))

@[simp] private lemma parts_insertSingletonPart {n r : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (r + n)))) :
    (insertSingletonPart P).parts =
      insert {Fin.last (r + n)} (P.parts.map (pushBlockEmb n r)) :=
  rfl

private def insertSingletonBase {n r : ℕ} (P : RDistBase n r) : RDistBase (n + 1) r :=
  ⟨insertSingletonPart P.1, fun i j hij ↦ by
    dsimp only at hij
    have hpart : ∀ l : Fin r, (insertSingletonPart P.1).part (Fin.castAdd (n + 1) l) =
        pushBlock (P.1.part (Fin.castAdd n l)) := fun l ↦ by
      apply (insertSingletonPart P.1).part_eq_of_mem
      · rw [parts_insertSingletonPart]
        exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
          ⟨P.1.part (Fin.castAdd n l), P.1.part_mem.mpr (Finset.mem_univ _), rfl⟩)
      · rw [castAdd_succ_eq]
        exact mem_pushBlock.mpr (P.1.mem_part_self.mpr (Finset.mem_univ _))
    rw [hpart i, hpart j] at hij
    exact P.2 ((pushBlockEmb n r).injective hij)⟩

private def insertExistingPart {n r : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (r + n)))) (B₀ : P.parts) :
    Finpartition (Finset.univ : Finset (Fin (r + (n + 1)))) :=
  Finpartition.ofExistsUnique
    (insert (insert (Fin.last (r + n)) (pushBlock B₀.1))
      ((P.parts.erase B₀.1).map (pushBlockEmb n r)))
    (fun _ _ _ _ ↦ Finset.mem_univ _)
    (by
      intro y _
      induction y using Fin.lastCases with
      | last =>
        refine ⟨insert (Fin.last (r + n)) (pushBlock B₀.1),
          ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩, ?_⟩
        rintro t ⟨ht, hmem⟩
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · rfl
        · obtain ⟨B, _, rfl⟩ := Finset.mem_map.mp ht'
          exact absurd hmem (last_notMem_pushBlock B)
      | cast a =>
        by_cases ha0 : a ∈ B₀.1
        · refine ⟨insert (Fin.last (r + n)) (pushBlock B₀.1),
            ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (mem_pushBlock.mpr ha0)⟩, ?_⟩
          rintro t ⟨ht, hmem⟩
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · rfl
          · obtain ⟨B, hBer, rfl⟩ := Finset.mem_map.mp ht'
            simp only [pushBlockEmb_apply] at hmem
            exact absurd (P.eq_of_mem_parts (Finset.mem_of_mem_erase hBer) B₀.2
              (mem_pushBlock.mp hmem) ha0) (Finset.ne_of_mem_erase hBer)
        · have hne0 : P.part a ≠ B₀.1 := fun heq ↦
            ha0 (heq ▸ P.mem_part_self.mpr (Finset.mem_univ a))
          refine ⟨pushBlock (P.part a), ⟨Finset.mem_insert_of_mem (Finset.mem_map.mpr
            ⟨P.part a, Finset.mem_erase.mpr ⟨hne0, P.part_mem.mpr (Finset.mem_univ a)⟩, rfl⟩),
            mem_pushBlock.mpr (P.mem_part_self.mpr (Finset.mem_univ a))⟩, ?_⟩
          rintro t ⟨ht, hmem⟩
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · rcases Finset.mem_insert.mp hmem with hlast | hpush
            · exact absurd hlast (Fin.castSucc_ne_last a)
            · exact absurd (mem_pushBlock.mp hpush) ha0
          · obtain ⟨B, hBer, rfl⟩ := Finset.mem_map.mp ht'
            simp only [pushBlockEmb_apply] at hmem ⊢
            rw [P.part_eq_of_mem (Finset.mem_of_mem_erase hBer) (mem_pushBlock.mp hmem)])
    (by
      intro h
      rcases Finset.mem_insert.mp h with heq | hmap
      · exact Finset.insert_ne_empty _ _ heq.symm
      · obtain ⟨B, hBer, heq⟩ := Finset.mem_map.mp hmap
        exact P.ne_empty (Finset.mem_of_mem_erase hBer) (Finset.map_eq_empty.mp heq))

@[simp] private lemma parts_insertExistingPart {n r : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (r + n)))) (B₀ : P.parts) :
    (insertExistingPart P B₀).parts =
      insert (insert (Fin.last (r + n)) (pushBlock B₀.1))
        ((P.parts.erase B₀.1).map (pushBlockEmb n r)) :=
  rfl

private def insertExistingBase {n r : ℕ} (P : RDistBase n r) (B₀ : P.1.parts) :
    RDistBase (n + 1) r :=
  ⟨insertExistingPart P.1 B₀, fun i j hij ↦ by
    dsimp only at hij
    have hpart : ∀ l : Fin r,
        pullBlock ((insertExistingPart P.1 B₀).part (Fin.castAdd (n + 1) l)) =
          P.1.part (Fin.castAdd n l) := fun l ↦ by
      let Bl := P.1.part (Fin.castAdd n l)
      have hBl_mem : Bl ∈ P.1.parts := P.1.part_mem.mpr (Finset.mem_univ _)
      have hl_in : Fin.castAdd n l ∈ Bl := P.1.mem_part_self.mpr (Finset.mem_univ _)
      by_cases hB0 : Bl = B₀.1
      · have hQp : (insertExistingPart P.1 B₀).part (Fin.castAdd (n + 1) l) =
            insert (Fin.last (r + n)) (pushBlock B₀.1) := by
          apply (insertExistingPart P.1 B₀).part_eq_of_mem
          · rw [parts_insertExistingPart]
            exact Finset.mem_insert_self _ _
          · rw [castAdd_succ_eq, ← hB0]
            exact Finset.mem_insert_of_mem (mem_pushBlock.mpr hl_in)
        rw [hQp, pullBlock_insert_last_pushBlock]
        exact hB0.symm
      · have hQp : (insertExistingPart P.1 B₀).part (Fin.castAdd (n + 1) l) = pushBlock Bl := by
          apply (insertExistingPart P.1 B₀).part_eq_of_mem
          · rw [parts_insertExistingPart]
            exact Finset.mem_insert_of_mem
              (Finset.mem_map.mpr ⟨Bl, Finset.mem_erase.mpr ⟨hB0, hBl_mem⟩, rfl⟩)
          · rw [castAdd_succ_eq]
            exact mem_pushBlock.mpr hl_in
        rw [hQp, pullBlock_pushBlock]
    have hpull := congrArg pullBlock hij
    rw [hpart i, hpart j] at hpull
    exact P.2 hpull⟩

private def restrictPart {n r : ℕ}
    (Q : Finpartition (Finset.univ : Finset (Fin (r + (n + 1))))) :
    Finpartition (Finset.univ : Finset (Fin (r + n))) :=
  Finpartition.ofExistsUnique
    ((Q.parts.erase {Fin.last (r + n)}).image pullBlock)
    (fun _ _ _ _ ↦ Finset.mem_univ _)
    (by
      intro a _
      let Ba := Q.part (Fin.castSucc a)
      have hBa_mem : Ba ∈ Q.parts := Q.part_mem.mpr (Finset.mem_univ _)
      have ha_in : Fin.castSucc a ∈ Ba := Q.mem_part_self.mpr (Finset.mem_univ _)
      have hBa_ne : Ba ≠ {Fin.last (r + n)} := fun heq ↦
        Fin.castSucc_ne_last a (Finset.mem_singleton.mp (heq ▸ ha_in))
      refine ⟨pullBlock Ba, ⟨Finset.mem_image.mpr
        ⟨Ba, Finset.mem_erase.mpr ⟨hBa_ne, hBa_mem⟩, rfl⟩, mem_pullBlock.mpr ha_in⟩, ?_⟩
      rintro t ⟨ht, hat⟩
      obtain ⟨B, hBer, rfl⟩ := Finset.mem_image.mp ht
      exact congrArg pullBlock
        (Q.part_eq_of_mem (Finset.mem_of_mem_erase hBer) (mem_pullBlock.mp hat)).symm)
    (by
      intro h
      obtain ⟨B, hBer, heq⟩ := Finset.mem_image.mp h
      apply Finset.ne_of_mem_erase hBer
      ext y
      induction y using Fin.lastCases with
      | last =>
        refine ⟨fun _ ↦ Finset.mem_singleton_self _, fun _ ↦ ?_⟩
        obtain ⟨z, hz⟩ := Q.nonempty_of_mem_parts (Finset.mem_of_mem_erase hBer)
        induction z using Fin.lastCases with
        | last => exact hz
        | cast a => exact absurd (heq ▸ mem_pullBlock.mpr hz) (Finset.notMem_empty a)
      | cast a =>
        simp only [Finset.mem_singleton]
        exact ⟨fun ha ↦ absurd (heq ▸ mem_pullBlock.mpr ha) (Finset.notMem_empty a),
          fun hlast ↦ absurd hlast (Fin.castSucc_ne_last a)⟩)

@[simp] private lemma parts_restrictPart {n r : ℕ}
    (Q : Finpartition (Finset.univ : Finset (Fin (r + (n + 1))))) :
    (restrictPart Q).parts = (Q.parts.erase {Fin.last (r + n)}).image pullBlock :=
  rfl

private def restrictBase {n r : ℕ} (Q : RDistBase (n + 1) r) : RDistBase n r :=
  ⟨restrictPart Q.1, fun i j hij ↦ by
    dsimp only at hij
    have hpart : ∀ l : Fin r, (restrictPart Q.1).part (Fin.castAdd n l) =
        pullBlock (Q.1.part (Fin.castAdd (n + 1) l)) := fun l ↦ by
      let Bl := Q.1.part (Fin.castAdd (n + 1) l)
      have hBl_mem : Bl ∈ Q.1.parts := Q.1.part_mem.mpr (Finset.mem_univ _)
      have hl_in : Fin.castAdd (n + 1) l ∈ Bl := Q.1.mem_part_self.mpr (Finset.mem_univ _)
      have hBl_ne : Bl ≠ {Fin.last (r + n)} := fun heq ↦
        castAdd_ne_last l (Finset.mem_singleton.mp (heq ▸ hl_in))
      apply (restrictPart Q.1).part_eq_of_mem
      · rw [parts_restrictPart]
        exact Finset.mem_image.mpr ⟨Bl, Finset.mem_erase.mpr ⟨hBl_ne, hBl_mem⟩, rfl⟩
      · rw [mem_pullBlock, ← castAdd_succ_eq]
        exact hl_in
    rw [hpart i, hpart j] at hij
    have hi_in : Fin.castAdd n i ∈ pullBlock (Q.1.part (Fin.castAdd (n + 1) i)) := by
      rw [mem_pullBlock, ← castAdd_succ_eq]
      exact Q.1.mem_part_self.mpr (Finset.mem_univ _)
    have hij_in : Fin.castAdd (n + 1) i ∈ Q.1.part (Fin.castAdd (n + 1) j) := by
      rw [castAdd_succ_eq i, ← mem_pullBlock, ← hij]
      exact hi_in
    exact Q.2 (Q.1.eq_of_mem_parts (Q.1.part_mem.mpr (Finset.mem_univ _))
      (Q.1.part_mem.mpr (Finset.mem_univ _))
      (Q.1.mem_part_self.mpr (Finset.mem_univ _)) hij_in)⟩

private lemma rDistBase_ext {n r : ℕ} {P Q : RDistBase n r}
    (h : ∀ B, B ∈ P.1.parts ↔ B ∈ Q.1.parts) : P = Q :=
  Subtype.ext (Finpartition.ext (Finset.ext h))

private lemma sigma_parts_ext {n r : ℕ} {P₁ P₂ : RDistBase n r} {B₁ : P₁.1.parts}
    {B₂ : P₂.1.parts} (hP : P₁ = P₂) (hB : B₁.1 = B₂.1) :
    (⟨P₁, B₁⟩ : Σ P : RDistBase n r, P.1.parts) = ⟨P₂, B₂⟩ := by
  subst hP
  congr 1
  exact Subtype.ext hB

private noncomputable def rDistStepEquiv (n r : ℕ) :
    RDistBase (n + 1) r ≃ RDistBase n r ⊕ Σ P : RDistBase n r, P.1.parts where
  toFun Q :=
    if h : Q.1.part (Fin.last (r + n)) = {Fin.last (r + n)} then
      Sum.inl (restrictBase Q)
    else
      Sum.inr ⟨restrictBase Q, ⟨pullBlock (Q.1.part (Fin.last (r + n))), by
        rw [restrictBase, parts_restrictPart]
        exact Finset.mem_image.mpr ⟨Q.1.part (Fin.last (r + n)),
          Finset.mem_erase.mpr ⟨h, Q.1.part_mem.mpr (Finset.mem_univ _)⟩, rfl⟩⟩⟩
  invFun s :=
    match s with
    | Sum.inl P => insertSingletonBase P
    | Sum.inr ⟨P, B₀⟩ => insertExistingBase P B₀
  left_inv Q := by
    classical
    by_cases h : Q.1.part (Fin.last (r + n)) = {Fin.last (r + n)}
    · simp only [h, ↓reduceDIte]
      refine rDistBase_ext fun B ↦ ?_
      dsimp only [insertSingletonBase, restrictBase]
      simp only [parts_insertSingletonPart, parts_restrictPart, Finset.mem_insert,
        Finset.mem_map, pushBlockEmb_apply, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨_, ⟨B', ⟨hne, hB'⟩, rfl⟩, rfl⟩)
        · rw [← h]
          exact Q.1.part_mem.mpr (Finset.mem_univ _)
        · have hnot : Fin.last (r + n) ∉ B' := fun hm ↦
            hne ((Q.1.part_eq_of_mem hB' hm).symm.trans h)
          rwa [pushBlock_pullBlock_of_notMem hnot]
      · intro hB
        by_cases hBeq : B = {Fin.last (r + n)}
        · exact Or.inl hBeq
        · right
          have hnot : Fin.last (r + n) ∉ B := fun hm ↦
            hBeq ((Q.1.part_eq_of_mem hB hm).symm.trans h)
          exact ⟨pullBlock B, ⟨B, ⟨hBeq, hB⟩, rfl⟩, pushBlock_pullBlock_of_notMem hnot⟩
    · simp only [h, ↓reduceDIte]
      refine rDistBase_ext fun B ↦ ?_
      dsimp only [insertExistingBase]
      rw [parts_insertExistingPart]
      dsimp only [restrictBase]
      simp only [parts_restrictPart, Finset.mem_insert, Finset.mem_map, pushBlockEmb_apply,
        Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro (rfl | ⟨_, ⟨hne, B', ⟨_, hB'⟩, rfl⟩, rfl⟩)
        · rw [insert_last_pushBlock_pullBlock_of_mem (Q.1.mem_part_self.mpr (Finset.mem_univ _))]
          exact Q.1.part_mem.mpr (Finset.mem_univ _)
        · have hnot : Fin.last (r + n) ∉ B' := fun hm ↦
            hne (congrArg pullBlock (Q.1.part_eq_of_mem hB' hm).symm)
          rwa [pushBlock_pullBlock_of_notMem hnot]
      · intro hB
        by_cases hm : Fin.last (r + n) ∈ B
        · left
          rw [Q.1.part_eq_of_mem hB hm, insert_last_pushBlock_pullBlock_of_mem hm]
        · right
          have hB_ne : B ≠ {Fin.last (r + n)} := fun heq ↦
            hm (heq ▸ Finset.mem_singleton_self _)
          have hne_pull : pullBlock B ≠ pullBlock (Q.1.part (Fin.last (r + n))) := fun hp ↦ by
            obtain ⟨y, hy⟩ := Q.1.nonempty_of_mem_parts hB
            induction y using Fin.lastCases with
            | last => exact hm hy
            | cast a =>
              have hx_in : Fin.castSucc a ∈ Q.1.part (Fin.last (r + n)) :=
                mem_pullBlock.mp (hp ▸ mem_pullBlock.mpr hy)
              have hBeq := Q.1.eq_of_mem_parts hB (Q.1.part_mem.mpr (Finset.mem_univ _)) hy hx_in
              exact hm (hBeq ▸ Q.1.mem_part_self.mpr (Finset.mem_univ _))
          exact ⟨pullBlock B, ⟨hne_pull, B, ⟨hB_ne, hB⟩, rfl⟩, pushBlock_pullBlock_of_notMem hm⟩
  right_inv s := by
    classical
    rcases s with P | ⟨P, B₀⟩
    · have hlast : (insertSingletonBase P).1.part (Fin.last (r + n)) = {Fin.last (r + n)} :=
        (insertSingletonBase P).1.part_eq_of_mem
          (by rw [insertSingletonBase, parts_insertSingletonPart]
              exact Finset.mem_insert_self _ _)
          (Finset.mem_singleton_self _)
      simp only [hlast, ↓reduceDIte]
      congr 1
      refine rDistBase_ext fun B ↦ ?_
      dsimp only [restrictBase, insertSingletonBase]
      simp only [parts_restrictPart, parts_insertSingletonPart, Finset.mem_image,
        Finset.mem_erase, Finset.mem_insert, Finset.mem_map, pushBlockEmb_apply]
      constructor
      · rintro ⟨_, ⟨hne, rfl | ⟨B', hB', rfl⟩⟩, rfl⟩
        · exact absurd rfl hne
        · simpa using hB'
      · intro hB
        refine ⟨pushBlock B, ⟨?_, Or.inr ⟨B, hB, rfl⟩⟩, pullBlock_pushBlock B⟩
        intro heq
        exact last_notMem_pushBlock B (heq ▸ Finset.mem_singleton_self _)
    · obtain ⟨x₀, hx₀⟩ := P.1.nonempty_of_mem_parts B₀.2
      have hlast_part : (insertExistingBase P B₀).1.part (Fin.last (r + n)) =
          insert (Fin.last (r + n)) (pushBlock B₀.1) :=
        (insertExistingBase P B₀).1.part_eq_of_mem
          (by rw [insertExistingBase, parts_insertExistingPart]
              exact Finset.mem_insert_self _ _)
          (Finset.mem_insert_self _ _)
      have hlast_ne : (insertExistingBase P B₀).1.part (Fin.last (r + n)) ≠ {Fin.last (r + n)} := by
        rw [hlast_part]
        intro heq
        have hx_in : Fin.castSucc x₀ ∈ ({Fin.last (r + n)} : Finset (Fin (r + (n + 1)))) :=
          heq ▸ Finset.mem_insert_of_mem (mem_pushBlock.mpr hx₀)
        exact Fin.castSucc_ne_last x₀ (Finset.mem_singleton.mp hx_in)
      simp only [hlast_ne, ↓reduceDIte]
      congr 1
      refine sigma_parts_ext (rDistBase_ext fun B ↦ ?_) ?_
      · dsimp only [restrictBase, insertExistingBase]
        simp only [parts_restrictPart, parts_insertExistingPart, Finset.mem_image,
          Finset.mem_erase, Finset.mem_insert, Finset.mem_map, pushBlockEmb_apply]
        constructor
        · rintro ⟨_, ⟨_, rfl | ⟨B', ⟨_, hB'⟩, rfl⟩⟩, rfl⟩
          · simp [B₀.2]
          · simp [hB']
        · intro hB
          by_cases hB0 : B = B₀.1
          · subst hB0
            exact ⟨insert (Fin.last (r + n)) (pushBlock B₀.1),
              ⟨hlast_part ▸ hlast_ne, Or.inl rfl⟩, pullBlock_insert_last_pushBlock B₀.1⟩
          · exact ⟨pushBlock B,
              ⟨fun heq ↦ last_notMem_pushBlock B (heq ▸ Finset.mem_singleton_self _),
                Or.inr ⟨B, ⟨hB0, hB⟩, rfl⟩⟩, pullBlock_pushBlock B⟩
      · dsimp only
        rw [hlast_part, pullBlock_insert_last_pushBlock]

@[simp] private lemma rDistStepEquiv_symm_inl {n r : ℕ} (P : RDistBase n r) :
    (rDistStepEquiv n r).symm (Sum.inl P) = insertSingletonBase P :=
  rfl

@[simp] private lemma rDistStepEquiv_symm_inr {n r : ℕ} (x : Σ P : RDistBase n r, P.1.parts) :
    (rDistStepEquiv n r).symm (Sum.inr x) = insertExistingBase x.1 x.2 :=
  rfl

/-! #### Tracking non-distinguished block counts and weights across `rDistStepEquiv` -/

private lemma nonDist_pushBlock_iff {n r : ℕ} (B : Finset (Fin (r + n))) :
    (∀ i : Fin r, Fin.castAdd (n + 1) i ∉ pushBlock B) ↔ ∀ i : Fin r, Fin.castAdd n i ∉ B :=
  forall_congr' fun i ↦ by rw [castAdd_succ_eq, mem_pushBlock]

private lemma nonDist_insert_last_pushBlock_iff {n r : ℕ} (B : Finset (Fin (r + n))) :
    (∀ i : Fin r, Fin.castAdd (n + 1) i ∉ insert (Fin.last (r + n)) (pushBlock B)) ↔
      ∀ i : Fin r, Fin.castAdd n i ∉ B :=
  forall_congr' fun i ↦ by
    rw [Finset.mem_insert, not_or, castAdd_succ_eq, mem_pushBlock]
    exact and_iff_right (Fin.castSucc_ne_last _)

private lemma nonDistBlocks_insertSingletonBase {n r : ℕ} (P : RDistBase n r) :
    nonDistBlocks (insertSingletonBase P).1 =
      insert {Fin.last (r + n)} ((nonDistBlocks P.1).map (pushBlockEmb n r)) := by
  ext B
  simp only [nonDistBlocks, Finset.mem_filter, insertSingletonBase, parts_insertSingletonPart,
    Finset.mem_insert, Finset.mem_map, pushBlockEmb_apply]
  constructor
  · rintro ⟨rfl | ⟨B', hB', rfl⟩, hnd⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨B', ⟨hB', (nonDist_pushBlock_iff B').mp hnd⟩, rfl⟩
  · rintro (rfl | ⟨B', ⟨hB', hnd⟩, rfl⟩)
    · exact ⟨Or.inl rfl, fun i hi ↦ castAdd_ne_last i (Finset.mem_singleton.mp hi)⟩
    · exact ⟨Or.inr ⟨B', hB', rfl⟩, (nonDist_pushBlock_iff B').mpr hnd⟩

private lemma singleton_last_notMem_map_pushBlock {n r : ℕ}
    (s : Finset (Finset (Fin (r + n)))) :
    {Fin.last (r + n)} ∉ s.map (pushBlockEmb n r) := by
  simp only [Finset.mem_map, pushBlockEmb_apply]
  rintro ⟨B, _, heq⟩
  exact last_notMem_pushBlock B (heq ▸ Finset.mem_singleton_self _)

private lemma insert_last_notMem_map_pushBlock {n r : ℕ} (B₀ : Finset (Fin (r + n)))
    (s : Finset (Finset (Fin (r + n)))) :
    insert (Fin.last (r + n)) (pushBlock B₀) ∉ s.map (pushBlockEmb n r) := by
  simp only [Finset.mem_map, pushBlockEmb_apply]
  rintro ⟨B, _, heq⟩
  exact last_notMem_pushBlock B (heq ▸ Finset.mem_insert_self _ _)

private lemma card_nonDistBlocks_insertSingletonBase {n r : ℕ} (P : RDistBase n r) :
    #(nonDistBlocks (insertSingletonBase P).1) = #(nonDistBlocks P.1) + 1 := by
  rw [nonDistBlocks_insertSingletonBase,
    Finset.card_insert_of_notMem (singleton_last_notMem_map_pushBlock _), Finset.card_map]

private lemma coloredWeight_insertSingletonBase {n r : ℕ} (P : RDistBase n r) :
    coloredWeight (insertSingletonBase P).1 = coloredWeight P.1 := by
  rw [coloredWeight, nonDistBlocks_insertSingletonBase,
    Finset.sum_insert (singleton_last_notMem_map_pushBlock _),
    Finset.card_singleton, Nat.sub_self, zero_add, Finset.sum_map]
  exact Finset.sum_congr rfl fun B _ ↦ by simp

private lemma nonDistBlocks_insertExistingBase_pos {n r : ℕ} (P : RDistBase n r) (B₀ : P.1.parts)
    (hnd0 : ∀ i : Fin r, Fin.castAdd n i ∉ B₀.1) :
    nonDistBlocks (insertExistingBase P B₀).1 =
      insert (insert (Fin.last (r + n)) (pushBlock B₀.1))
        (((nonDistBlocks P.1).erase B₀.1).map (pushBlockEmb n r)) := by
  ext B
  simp only [nonDistBlocks, Finset.mem_filter, insertExistingBase, parts_insertExistingPart,
    Finset.mem_insert, Finset.mem_map, Finset.mem_erase, pushBlockEmb_apply]
  constructor
  · rintro ⟨rfl | ⟨B', ⟨hne, hB'⟩, rfl⟩, hnd⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨B', ⟨hne, hB', (nonDist_pushBlock_iff B').mp hnd⟩, rfl⟩
  · rintro (rfl | ⟨B', ⟨hne, hB', hnd⟩, rfl⟩)
    · exact ⟨Or.inl rfl, (nonDist_insert_last_pushBlock_iff B₀.1).mpr hnd0⟩
    · exact ⟨Or.inr ⟨B', ⟨hne, hB'⟩, rfl⟩, (nonDist_pushBlock_iff B').mpr hnd⟩

private lemma nonDistBlocks_insertExistingBase_neg {n r : ℕ} (P : RDistBase n r) (B₀ : P.1.parts)
    (hnd0 : ¬ ∀ i : Fin r, Fin.castAdd n i ∉ B₀.1) :
    nonDistBlocks (insertExistingBase P B₀).1 =
      (nonDistBlocks P.1).map (pushBlockEmb n r) := by
  ext B
  simp only [nonDistBlocks, Finset.mem_filter, insertExistingBase, parts_insertExistingPart,
    Finset.mem_insert, Finset.mem_map, Finset.mem_erase, pushBlockEmb_apply]
  constructor
  · rintro ⟨rfl | ⟨B', ⟨_, hB'⟩, rfl⟩, hnd⟩
    · exact absurd ((nonDist_insert_last_pushBlock_iff B₀.1).mp hnd) hnd0
    · exact ⟨B', ⟨hB', (nonDist_pushBlock_iff B').mp hnd⟩, rfl⟩
  · rintro ⟨B', ⟨hB', hnd⟩, rfl⟩
    have hne : B' ≠ B₀.1 := fun heq ↦ hnd0 (heq ▸ hnd)
    exact ⟨Or.inr ⟨B', ⟨hne, hB'⟩, rfl⟩, (nonDist_pushBlock_iff B').mpr hnd⟩

private lemma card_nonDistBlocks_insertExistingBase {n r : ℕ} (P : RDistBase n r)
    (B₀ : P.1.parts) :
    #(nonDistBlocks (insertExistingBase P B₀).1) = #(nonDistBlocks P.1) := by
  by_cases hnd0 : ∀ i : Fin r, Fin.castAdd n i ∉ B₀.1
  · have hmem0 : B₀.1 ∈ nonDistBlocks P.1 := Finset.mem_filter.mpr ⟨B₀.2, hnd0⟩
    rw [nonDistBlocks_insertExistingBase_pos P B₀ hnd0,
      Finset.card_insert_of_notMem (insert_last_notMem_map_pushBlock _ _), Finset.card_map,
      Finset.card_erase_add_one hmem0]
  · rw [nonDistBlocks_insertExistingBase_neg P B₀ hnd0, Finset.card_map]

private lemma coloredWeight_insertExistingBase {n r : ℕ} (P : RDistBase n r) (B₀ : P.1.parts) :
    coloredWeight (insertExistingBase P B₀).1 =
      if (∀ i : Fin r, Fin.castAdd n i ∉ B₀.1) then coloredWeight P.1 + 1
      else coloredWeight P.1 := by
  split_ifs with hnd0
  · have hmem0 : B₀.1 ∈ nonDistBlocks P.1 := Finset.mem_filter.mpr ⟨B₀.2, hnd0⟩
    have hB0_pos : 1 ≤ #B₀.1 := Finset.card_pos.mpr (P.1.nonempty_of_mem_parts B₀.2)
    have hcard_ins : #(insert (Fin.last (r + n)) (pushBlock B₀.1)) - 1 = (#B₀.1 - 1) + 1 := by
      rw [Finset.card_insert_of_notMem (last_notMem_pushBlock B₀.1), card_pushBlock]
      omega
    rw [coloredWeight, nonDistBlocks_insertExistingBase_pos P B₀ hnd0,
      Finset.sum_insert (insert_last_notMem_map_pushBlock _ _), hcard_ins, Finset.sum_map]
    have hmap_sum : ∑ x ∈ (nonDistBlocks P.1).erase B₀.1, (#(pushBlockEmb n r x) - 1) =
        ∑ x ∈ (nonDistBlocks P.1).erase B₀.1, (#x - 1) :=
      Finset.sum_congr rfl fun x _ ↦ by simp
    rw [hmap_sum]
    have hsplit := Finset.add_sum_erase (nonDistBlocks P.1) (fun x ↦ #x - 1) hmem0
    rw [coloredWeight, ← hsplit]
    omega
  · rw [coloredWeight, nonDistBlocks_insertExistingBase_neg P B₀ hnd0, Finset.sum_map]
    exact Finset.sum_congr rfl fun x _ ↦ by simp

/-! #### Base case `n = 0` and cardinality recurrences -/

private def rDistZeroBase (r : ℕ) : RDistBase 0 r :=
  ⟨⊥, fun i j hij ↦ by
    dsimp only at hij
    have hpart : ∀ l : Fin r,
        (⊥ : Finpartition (Finset.univ : Finset (Fin (r + 0)))).part (Fin.castAdd 0 l) =
          {Fin.castAdd 0 l} := fun l ↦
      Finpartition.part_eq_of_mem _
        (Finpartition.mem_bot_iff.mpr ⟨Fin.castAdd 0 l, Finset.mem_univ _, rfl⟩)
        (Finset.mem_singleton_self _)
    rw [hpart i, hpart j, Finset.singleton_inj] at hij
    exact Fin.castAdd_injective r 0 hij⟩

private lemma rDistBase_zero_eq (r : ℕ) (P : RDistBase 0 r) : P = rDistZeroBase r := by
  have hsing : ∀ a : Fin (r + 0), P.1.part a = {a} := fun a ↦ by
    ext b
    simp only [Finset.mem_singleton]
    constructor
    · intro hb
      have heq : P.1.part b = P.1.part a :=
        P.1.part_eq_of_mem (P.1.part_mem.mpr (Finset.mem_univ _)) hb
      simpa [Fin.castAdd_zero] using P.2 (by simpa [Fin.castAdd_zero] using heq)
    · rintro rfl
      exact P.1.mem_part_self.mpr (Finset.mem_univ _)
  refine rDistBase_ext fun B ↦ ?_
  rw [rDistZeroBase, Finpartition.mem_bot_iff]
  constructor
  · intro hB
    obtain ⟨a, ha⟩ := P.1.nonempty_of_mem_parts hB
    exact ⟨a, Finset.mem_univ a, (hsing a).symm.trans (P.1.part_eq_of_mem hB ha)⟩
  · rintro ⟨a, _, rfl⟩
    rw [← hsing a]
    exact P.1.part_mem.mpr (Finset.mem_univ a)

private lemma nonDistBlocks_zero (r : ℕ) : nonDistBlocks (rDistZeroBase r).1 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro B hB
  rw [nonDistBlocks, Finset.mem_filter] at hB
  obtain ⟨a, ha⟩ := (rDistZeroBase r).1.nonempty_of_mem_parts hB.1
  exact hB.2 a (by simpa [Fin.castAdd_zero] using ha)

private lemma whitneyCard_eq_sum (n k m r : ℕ) :
    Fintype.card (RWhitneyPartition n k m r) =
      ∑ P : RDistBase n r, if #(nonDistBlocks P.1) = k then m ^ coloredWeight P.1 else 0 := by
  classical
  let eSub : {P : Finpartition (Finset.univ : Finset (Fin (r + n))) //
      #P.parts = k + r ∧ Function.Injective fun i : Fin r ↦ P.part (Fin.castAdd n i)} ≃
      {P : RDistBase n r // #P.1.parts = k + r} :=
    { toFun := fun P ↦ ⟨⟨P.1, P.2.2⟩, P.2.1⟩
      invFun := fun P ↦ ⟨P.1.1, ⟨P.2, P.1.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr (rWhitneyPartitionSigmaEquiv n k m r), Fintype.card_sigma,
    ← Equiv.sum_comp eSub.symm]
  have hfun : ∀ P : {P : RDistBase n r // #P.1.parts = k + r},
      Fintype.card ({a : Fin (r + n) //
        (∀ i : Fin r, Fin.castAdd n i ∉ P.1.1.part a) ∧
          (P.1.1.part a).min' (P.1.1.part_nonempty.mpr (Finset.mem_univ a)) < a} → Fin m) =
        m ^ coloredWeight P.1.1 := fun P ↦ by
    rw [Fintype.card_fun, Fintype.card_fin, card_min_subtype_eq]
  simp_rw [eSub, Equiv.coe_fn_symm_mk, hfun]
  have hsub_sum : (∑ P : {P : RDistBase n r // #P.1.parts = k + r}, m ^ coloredWeight P.1.1) =
      ∑ P ∈ Finset.univ.filter (fun P : RDistBase n r ↦ #P.1.parts = k + r),
        m ^ coloredWeight P.1 := by
    refine Finset.sum_bij (fun P _ ↦ P.1)
      (fun P _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun P hP ↦ ⟨⟨P, (Finset.mem_filter.mp hP).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsub_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  have hiff : (#P.1.parts = k + r) ↔ (#(nonDistBlocks P.1) = k) := by
    rw [card_parts_eq_nonDistBlocks_add P]
    omega
  simp only [hiff]

private lemma whitneyCard_zero (k m r : ℕ) :
    Fintype.card (RWhitneyPartition 0 k m r) = if k = 0 then 1 else 0 := by
  rw [whitneyCard_eq_sum, Finset.sum_eq_single (rDistZeroBase r)]
  · rw [nonDistBlocks_zero, Finset.card_empty, coloredWeight, nonDistBlocks_zero,
      Finset.sum_empty, pow_zero]
    split_ifs with hk <;> omega
  · exact fun P _ hne ↦ absurd (rDistBase_zero_eq r P) hne
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma whitneyCard_sum_step (n k m r : ℕ) :
    Fintype.card (RWhitneyPartition (n + 1) k m r) =
      (∑ P : RDistBase n r,
        if #(nonDistBlocks (insertSingletonBase P).1) = k then
          m ^ coloredWeight (insertSingletonBase P).1 else 0) +
      (∑ P : RDistBase n r, ∑ B₀ : P.1.parts,
        if #(nonDistBlocks (insertExistingBase P B₀).1) = k then
          m ^ coloredWeight (insertExistingBase P B₀).1 else 0) := by
  classical
  let f : RDistBase (n + 1) r → ℕ := fun Q ↦
    if #(nonDistBlocks Q.1) = k then m ^ coloredWeight Q.1 else 0
  change Fintype.card (RWhitneyPartition (n + 1) k m r) =
    (∑ P : RDistBase n r, f (insertSingletonBase P)) +
      (∑ P : RDistBase n r, ∑ B₀ : P.1.parts, f (insertExistingBase P B₀))
  rw [whitneyCard_eq_sum (n + 1) k m r]
  change (∑ Q : RDistBase (n + 1) r, f Q) = _
  rw [← Equiv.sum_comp (rDistStepEquiv n r).symm, Fintype.sum_sum_type, Fintype.sum_sigma]
  rfl

private lemma whitneyCard_succ_zero (n m r : ℕ) :
    Fintype.card (RWhitneyPartition (n + 1) 0 m r) =
      r * Fintype.card (RWhitneyPartition n 0 m r) := by
  classical
  rw [whitneyCard_sum_step n 0 m r]
  have hinl : (∑ P : RDistBase n r,
      if #(nonDistBlocks (insertSingletonBase P).1) = 0 then
        m ^ coloredWeight (insertSingletonBase P).1 else 0) = 0 :=
    Finset.sum_eq_zero fun P _ ↦ by simp [card_nonDistBlocks_insertSingletonBase]
  rw [hinl, zero_add]
  have hinr : ∀ P : RDistBase n r,
      (∑ B₀ : P.1.parts,
        if #(nonDistBlocks (insertExistingBase P B₀).1) = 0 then
          m ^ coloredWeight (insertExistingBase P B₀).1 else 0) =
        r * (if #(nonDistBlocks P.1) = 0 then m ^ coloredWeight P.1 else 0) := fun P ↦ by
    simp only [card_nonDistBlocks_insertExistingBase, coloredWeight_insertExistingBase]
    by_cases hk : #(nonDistBlocks P.1) = 0
    · simp only [hk, ↓reduceIte]
      have hnd_empty : nonDistBlocks P.1 = ∅ := Finset.card_eq_zero.mp hk
      have hterm : ∀ B₀ : P.1.parts,
          m ^ (if ∀ i : Fin r, Fin.castAdd n i ∉ B₀.1 then coloredWeight P.1 + 1
            else coloredWeight P.1) = m ^ coloredWeight P.1 := fun B₀ ↦ by
        split_ifs with h
        · have hmem : B₀.1 ∈ nonDistBlocks P.1 := Finset.mem_filter.mpr ⟨B₀.2, h⟩
          rw [hnd_empty] at hmem
          exact absurd hmem (Finset.notMem_empty _)
        · rfl
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        card_parts_eq_nonDistBlocks_add P, hk, zero_add, smul_eq_mul]
    · simp [hk]
  simp_rw [hinr, ← Finset.mul_sum, ← whitneyCard_eq_sum]

private lemma whitneyCard_succ_succ (n k m r : ℕ) :
    Fintype.card (RWhitneyPartition (n + 1) (k + 1) m r) =
      Fintype.card (RWhitneyPartition n k m r) +
        ((k + 1) * m + r) * Fintype.card (RWhitneyPartition n (k + 1) m r) := by
  classical
  rw [whitneyCard_sum_step n (k + 1) m r]
  have hinl : (∑ P : RDistBase n r,
      if #(nonDistBlocks (insertSingletonBase P).1) = k + 1 then
        m ^ coloredWeight (insertSingletonBase P).1 else 0) =
      Fintype.card (RWhitneyPartition n k m r) := by
    rw [whitneyCard_eq_sum]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    simp only [card_nonDistBlocks_insertSingletonBase, coloredWeight_insertSingletonBase,
      Nat.add_right_cancel_iff]
  rw [hinl]
  congr 1
  have hinr : ∀ P : RDistBase n r,
      (∑ B₀ : P.1.parts,
        if #(nonDistBlocks (insertExistingBase P B₀).1) = k + 1 then
          m ^ coloredWeight (insertExistingBase P B₀).1 else 0) =
        ((k + 1) * m + r) *
          (if #(nonDistBlocks P.1) = k + 1 then m ^ coloredWeight P.1 else 0) := fun P ↦ by
    simp only [card_nonDistBlocks_insertExistingBase, coloredWeight_insertExistingBase]
    by_cases hk : #(nonDistBlocks P.1) = k + 1
    · simp only [hk, ↓reduceIte]
      rw [Finset.sum_coe_sort P.1.parts (fun B ↦
        m ^ if ∀ i : Fin r, Fin.castAdd n i ∉ B then coloredWeight P.1 + 1
        else coloredWeight P.1)]
      have hsplit := Finset.sum_filter_add_sum_filter_not P.1.parts
        (fun B ↦ ∀ i : Fin r, Fin.castAdd n i ∉ B)
        (fun B ↦ m ^ if ∀ i : Fin r, Fin.castAdd n i ∉ B then coloredWeight P.1 + 1
          else coloredWeight P.1)
      rw [← hsplit]
      have hs1 : (∑ x ∈ P.1.parts.filter (fun B ↦ ∀ i : Fin r, Fin.castAdd n i ∉ B),
          m ^ if ∀ i : Fin r, Fin.castAdd n i ∉ x then coloredWeight P.1 + 1
          else coloredWeight P.1) = (k + 1) * (m * m ^ coloredWeight P.1) := by
        have hc : ∀ x ∈ P.1.parts.filter (fun B ↦ ∀ i : Fin r, Fin.castAdd n i ∉ B),
            (m ^ if ∀ i : Fin r, Fin.castAdd n i ∉ x then coloredWeight P.1 + 1
              else coloredWeight P.1) = m * m ^ coloredWeight P.1 := fun x hx ↦ by
          have hnd := (Finset.mem_filter.mp hx).2
          split_ifs
          exact pow_succ' m (coloredWeight P.1)
        rw [Finset.sum_congr rfl hc, Finset.sum_const, show #(P.1.parts.filter _) = k + 1 from hk,
          smul_eq_mul]
      have hs2 : (∑ x ∈ P.1.parts.filter (fun B ↦ ¬ ∀ i : Fin r, Fin.castAdd n i ∉ B),
          m ^ if ∀ i : Fin r, Fin.castAdd n i ∉ x then coloredWeight P.1 + 1
          else coloredWeight P.1) = r * m ^ coloredWeight P.1 := by
        have hc : ∀ x ∈ P.1.parts.filter (fun B ↦ ¬ ∀ i : Fin r, Fin.castAdd n i ∉ B),
            (m ^ if ∀ i : Fin r, Fin.castAdd n i ∉ x then coloredWeight P.1 + 1
              else coloredWeight P.1) = m ^ coloredWeight P.1 := fun x hx ↦ by
          have hnd := (Finset.mem_filter.mp hx).2
          split_ifs
          rfl
        rw [Finset.sum_congr rfl hc, Finset.sum_const, card_distBlocks_eq P, smul_eq_mul]
      rw [hs1, hs2]
      ring
    · simp [hk]
  simp_rw [hinr, ← Finset.mul_sum, ← whitneyCard_eq_sum]

/-- Cardinality of `RWhitneyPartition n k m r` cast into any commutative ring $A$ equals the
$r$-Whitney number $W_{m, r}(n, k)$. -/
theorem card_rWhitneyPartition_cast {A : Type*} [CommRing A] (n k m r : ℕ) :
    (Fintype.card (RWhitneyPartition n k m r) : A) = rWhitney (m : A) (r : A) n k := by
  induction n generalizing k with
  | zero =>
    rw [whitneyCard_zero]
    cases k with
    | zero => simp
    | succ k => simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [whitneyCard_succ_zero, Nat.cast_mul, ih 0, rWhitney_succ_zero]
    | succ k =>
      rw [whitneyCard_succ_succ, Nat.cast_add, Nat.cast_mul, ih k, ih (k + 1), rWhitney_succ_succ]
      push_cast
      ring

/-- Integer cardinality identity for $r$-Whitney colored partitions:
`#(RWhitneyPartition n k m r) = W_{m, r}(n, k)`. -/
theorem card_rWhitneyPartition (n k m r : ℕ) :
    (Fintype.card (RWhitneyPartition n k m r) : ℤ) = rWhitney (m : ℤ) (r : ℤ) n k :=
  card_rWhitneyPartition_cast n k m r

/-- Cardinality of `RDowlingPartition n m r x` cast into any commutative ring $A$ equals the
$r$-Dowling polynomial $D_{m, r}^x(n)$. -/
theorem card_rDowlingPartition_cast {A : Type*} [CommRing A] (n m r x : ℕ) :
    (Fintype.card (RDowlingPartition n m r x) : A) = rDowling (m : A) (r : A) (x : A) n := by
  classical
  have hcard : Fintype.card (RDowlingPartition n m r x) =
      ∑ k ∈ Finset.range (n + 1), Fintype.card (RWhitneyPartition n k m r) * x ^ k := by
    rw [Fintype.card_congr (rDowlingPartitionSigmaEquiv n m r x), Fintype.card_sigma]
    have hprod : ∀ P : RDistBase n r,
        Fintype.card (({a : Fin (r + n) //
            (∀ i : Fin r, Fin.castAdd n i ∉ P.1.part a) ∧
              (P.1.part a).min' (P.1.part_nonempty.mpr (Finset.mem_univ a)) < a} → Fin m) ×
          ({B : Finset (Fin (r + n)) // B ∈ P.1.parts ∧ ∀ i : Fin r, Fin.castAdd n i ∉ B} →
            Fin x)) =
          m ^ coloredWeight P.1 * x ^ #(nonDistBlocks P.1) := fun P ↦ by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, card_min_subtype_eq]
      congr 2
      rw [Fintype.card_subtype]
      congr 1
      ext B
      simp [nonDistBlocks]
    simp_rw [hprod, whitneyCard_eq_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    have hmem : #(nonDistBlocks P.1) ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (card_nonDistBlocks_le P))
    rw [Finset.sum_eq_single #(nonDistBlocks P.1)]
    · simp
    · intro k _ hne
      simp [hne.symm]
    · intro h
      exact absurd hmem h
  rw [hcard, Nat.cast_sum, rDowling_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.cast_mul, Nat.cast_pow, card_rWhitneyPartition_cast]

/-- Integer cardinality identity for $r$-Dowling colored partitions:
`#(RDowlingPartition n m r x) = D_{m, r}^x(n)`. -/
theorem card_rDowlingPartition (n m r x : ℕ) :
    (Fintype.card (RDowlingPartition n m r x) : ℤ) = rDowling (m : ℤ) (r : ℤ) (x : ℤ) n :=
  card_rDowlingPartition_cast n m r x

/-- Cardinality of the literal four-bullet standard-form partition model `RDowlingMaxPartition`:
omitting $\lambda$-sectioning counts $D^{1, x}_{m, r}(n; 0) = D_{m, r}^x(n)$ independently of
$\lambda$. -/
theorem card_rDowlingMaxPartition (n r m x : ℕ) :
    (Fintype.card (RDowlingMaxPartition n r m x) : ℤ) =
      higherDowling 1 (x : ℤ) 0 (m : ℤ) (r : ℤ) n := by
  rw [Fintype.card_congr (rDowlingMaxPartitionEquiv n r m x), card_rDowlingPartition,
    rDowling_eq_higherDowling_one]

/-- Counterexample demonstrating that the literal four-bullet partition definition (without
$\lambda$-section assignment on non-distinguished blocks) does not equal $D^{\lambda, x}_{m, r}(n)$
under the standing hypotheses $n, r \ge 0$ and $\lambda, m, x \ge 1$: at
$(n, r, m, x, \lambda) = (1, 1, 1, 1, 2)$, the four-bullet count is $2$ while
$D^{2, 1}_{1, 1}(1) = 3$. -/
theorem rDowlingMaxPartition_def_erratum_counterexample :
    (Fintype.card (RDowlingMaxPartition 1 1 1 1) : ℤ) = 2 ∧
      higherDowling (2 : ℤ) 1 0 1 1 1 = 3 ∧
      (Fintype.card (RDowlingMaxPartition 1 1 1 1) : ℤ) ≠ higherDowling (2 : ℤ) 1 0 1 1 1 := by
  have hcard : (Fintype.card (RDowlingMaxPartition 1 1 1 1) : ℤ) = 2 := by
    rw [card_rDowlingMaxPartition, higherDowling_one]
    norm_num
  have hhd : higherDowling (2 : ℤ) 1 0 1 1 1 = 3 := by
    rw [higherDowling_one]
    norm_num
  exact ⟨hcard, hhd, by rw [hcard, hhd]; decide⟩

/-- Cardinality of the repaired $(r, m, x, \lambda)$-partition model `HigherDowlingPartition` cast
into any commutative ring $A$ equals $D^{\lambda, x}_{m, r}(n; 0)$. -/
theorem card_higherDowlingPartition_cast {A : Type*} [CommRing A] (n r m x lam : ℕ) :
    (Fintype.card (HigherDowlingPartition n r m x lam) : A) =
      higherDowling (lam : A) (x : A) 0 (m : A) (r : A) n := by
  rw [Fintype.card_congr (higherDowlingPartitionEquivMax n r m x lam),
    Fintype.card_congr (rDowlingMaxPartitionEquiv n r m (lam * x)),
    card_rDowlingPartition_cast, rDowling_eq_genBell, higherDowling_eq_genBell, Nat.cast_mul]

/-- Integer cardinality identity for repaired $(r, m, x, \lambda)$-partitions:
`#(HigherDowlingPartition n r m x lam) = D^{\lambda, x}_{m, r}(n; 0)`. -/
theorem card_higherDowlingPartition (n r m x lam : ℕ) :
    (Fintype.card (HigherDowlingPartition n r m x lam) : ℤ) =
      higherDowling (lam : ℤ) (x : ℤ) 0 (m : ℤ) (r : ℤ) n :=
  card_higherDowlingPartition_cast n r m x lam

end ColoredPartitions

end Papers.arxiv_2510_20684
