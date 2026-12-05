/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P\'eter P. Varj\'u, Max Wenqiang Xu, "A
   random polynomial with multiplicative coefficients is almost surely irreducible",
   arXiv:2511.04240 (v2), https://arxiv.org/abs/2511.04240 (DOI:
   https://doi.org/10.1093/imrn/rnag178). Original paper copyright (c) 2025-2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Probability.ProductMeasure

import Mathlib.Data.Nat.Squarefree
import TauCeti.Probability.Independence.InfinitePi

/-!
# Random Multiplicative Coefficient Models and Random Polynomials

This module formalizes the probability space, the two random multiplicative coefficient models,
the random polynomials $P_d(x)$ and $R(x) = P_{d+1}(x)/x$, and the prime-slice conditioning
estimates of P\'eter P. Varj\'u and Max Wenqiang Xu, *A random polynomial with multiplicative
coefficients is almost surely irreducible* (`arXiv:2511.04240`).

## Main declarations

* `Papers.arxiv_2511_04240.SampleSpace`, `Papers.arxiv_2511_04240.bernoulliHalf`,
  `multMeasure`, `primeSign`: the infinite product probability
  space $(\{\mathrm{true}, \mathrm{false}\}^{\mathbb{N}}, \mu)$ of independent fair coin flips
  and the Rademacher sign $\pm 1$ attached to each prime.
* `multCoeff` and `sqfreeMultCoeff`: the completely multiplicative
  Rademacher sequence ($X_n = \prod_{p \mid n} X_p^{v_p(n)}$) and the squarefree-supported
  Rademacher sequence ($X_n = \mu^2(n) \prod_{p \mid n} X_p$), together with
  `Papers.arxiv_2511_04240.IsRandomMultSeq` unifying both models.
* `randPoly` and `randShiftPoly`: the random polynomials
  $P_d(x) = \sum_{n=1}^d X_n x^n$ and $R(x) = P_{d+1}(x)/x = \sum_{n=0}^d X_{n+1} x^n$, with
  degree, coefficient, and nonvanishing properties.
* `Papers.arxiv_2511_04240.upperPrimeSlice`, `Papers.arxiv_2511_04240.upperPrimeJet`,
  `Papers.arxiv_2511_04240.lowerPrimeJet`: splitting $(R(a), R'(a)) = Y + Z$ along primes
  $p \in ((d+1)/2, d]$ and Fubini conditioning bounds on `multMeasure` (pointwise upper bound
  and total-variation / uniform closeness transfer).

## Source correspondence

Corresponds to `Fekete_Polynomial.tex`:
* Section 1 (lines 148–161): random multiplicative sequences $X_n$ in both models and $P_d(x)$.
* Section 4 (`sc:number-of-roots`, lines 811–815 and 907–941): $R(x) = P_{d+1}(x)/x$, the
  decomposition $(R(a), R'(a)) = Y + Z$ over primes $I \subseteq ((d+1)/2, d]$, and conditioning on
  the complement $Z$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Polynomial
open scoped ENNReal

namespace Papers.arxiv_2511_04240

/-! ### Sample Space and Rademacher Coin-Flip Measure -/

section ProbabilitySpace

/-- The sample space `ℕ → Bool` indexing independent fair coin flips for the primes. -/
abbrev SampleSpace : Type := ℕ → Bool

/-- Fair Bernoulli probability measure on `Bool` assigning mass `1 / 2` to `true` and `false`. -/
def bernoulliHalf : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false

instance instIsProbabilityMeasureBernoulliHalf : IsProbabilityMeasure bernoulliHalf where
  measure_univ := by
    simp only [bernoulliHalf, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1

@[simp]
theorem bernoulliHalf_singleton (b : Bool) : bernoulliHalf {b} = 1 / 2 := by
  cases b <;> simp [bernoulliHalf]

/-- The `toReal` value of `bernoulliHalf {b}` is `1 / 2`. -/
theorem bernoulliHalf_toReal_singleton (b : Bool) : (bernoulliHalf {b}).toReal = 1 / 2 := by
  simp

/-- The infinite product probability measure on `SampleSpace` with marginals `bernoulliHalf`. -/
def multMeasure : Measure SampleSpace :=
  Measure.infinitePi (fun _ : ℕ ↦ bernoulliHalf)

instance instIsProbabilityMeasureMultMeasure : IsProbabilityMeasure multMeasure := by
  dsimp [multMeasure]
  infer_instance

/-- The cylinder event fixing finitely many coordinates `s` has `multMeasure` equal to
`(1 / 2) ^ s.card`. -/
theorem multMeasure_cylinder_eq (s : Finset ℕ) (ε : ℕ → Bool) :
    multMeasure {ω : SampleSpace | ∀ i ∈ s, ω i = ε i} = (1 / 2 : ENNReal) ^ s.card := by
  have hset : {ω : SampleSpace | ∀ i ∈ s, ω i = ε i} =
      (s : Set ℕ).pi (fun i ↦ ({ε i} : Set Bool)) := by
    ext ω
    simp
  rw [hset, multMeasure, Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _)]
  simp

/-- Real-valued version of `multMeasure_cylinder_eq`. -/
theorem toReal_multMeasure_cylinder_eq (s : Finset ℕ) (ε : ℕ → Bool) :
    (multMeasure {ω : SampleSpace | ∀ i ∈ s, ω i = ε i}).toReal = (1 / 2 : ℝ) ^ s.card := by
  simp [multMeasure_cylinder_eq]

/-- Rademacher `±1` sign attached to coordinate `p : ℕ` of a sample `ω : SampleSpace`. -/
def primeSign (ω : SampleSpace) (p : ℕ) : ℤ :=
  if ω p then 1 else -1

@[simp]
theorem primeSign_true {ω : SampleSpace} {p : ℕ} (h : ω p = true) : primeSign ω p = 1 := by
  simp [primeSign, h]

@[simp]
theorem primeSign_false {ω : SampleSpace} {p : ℕ} (h : ω p = false) : primeSign ω p = -1 := by
  simp [primeSign, h]

@[simp]
theorem abs_primeSign (ω : SampleSpace) (p : ℕ) : |primeSign ω p| = 1 := by
  cases h : ω p <;> simp [primeSign, h]

@[simp]
theorem primeSign_ne_zero (ω : SampleSpace) (p : ℕ) : primeSign ω p ≠ 0 := by
  cases h : ω p <;> simp [primeSign, h]

@[simp]
theorem primeSign_sq (ω : SampleSpace) (p : ℕ) : primeSign ω p ^ 2 = 1 := by
  cases h : ω p <;> simp [primeSign, h]

/-- Each Rademacher sign `primeSign ω p` takes value `1` or `-1`. -/
theorem primeSign_eq_one_or_neg_one (ω : SampleSpace) (p : ℕ) :
    primeSign ω p = 1 ∨ primeSign ω p = -1 := by
  cases h : ω p <;> simp [primeSign, h]

private lemma measurable_primeSign (p : ℕ) : Measurable (fun ω : SampleSpace ↦ primeSign ω p) :=
  Measurable.ite (measurableSet_eq_fun (measurable_pi_apply p) measurable_const)
    measurable_const measurable_const

end ProbabilitySpace

/-! ### Random Multiplicative Coefficient Models -/

section MultiplicativeModels

/-- Completely multiplicative random sign sequence: `0` at `0`, `1` at `1`, and the product of
`primeSign ω p` over the prime factors of `n` counted with multiplicity. -/
def multCoeff (ω : SampleSpace) (n : ℕ) : ℤ :=
  if n = 0 then 0 else (n.primeFactorsList.map (fun p ↦ primeSign ω p)).prod

@[simp]
theorem multCoeff_zero (ω : SampleSpace) : multCoeff ω 0 = 0 := by
  simp [multCoeff]

@[simp]
theorem multCoeff_one (ω : SampleSpace) : multCoeff ω 1 = 1 := by
  simp [multCoeff]

@[simp]
theorem multCoeff_prime (ω : SampleSpace) {p : ℕ} (hp : Nat.Prime p) :
    multCoeff ω p = primeSign ω p := by
  simp [multCoeff, hp.ne_zero, Nat.primeFactorsList_prime hp]

/-- Complete multiplicativity of `multCoeff` on all natural numbers. -/
theorem multCoeff_mul (ω : SampleSpace) (a b : ℕ) :
    multCoeff ω (a * b) = multCoeff ω a * multCoeff ω b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  simp only [multCoeff, hab, ha, hb, ↓reduceIte]
  have hperm := (Nat.perm_primeFactorsList_mul ha hb).map (fun p ↦ primeSign ω p)
  rw [hperm.prod_eq, List.map_append, List.prod_append]

private lemma abs_list_prod_primeSign (ω : SampleSpace) :
    ∀ l : List ℕ, |(l.map (fun p ↦ primeSign ω p)).prod| = 1
  | [] => by simp
  | p :: l => by
    simp [abs_mul, abs_primeSign, abs_list_prod_primeSign ω l]

/-- Every positive integer has `|multCoeff ω n| = 1`. -/
theorem abs_multCoeff_of_pos (ω : SampleSpace) {n : ℕ} (hn : 1 ≤ n) :
    |multCoeff ω n| = 1 := by
  have hn0 : n ≠ 0 := by omega
  simp only [multCoeff, hn0, ↓reduceIte]
  exact abs_list_prod_primeSign ω n.primeFactorsList

@[simp]
theorem abs_multCoeff_le_one (ω : SampleSpace) (n : ℕ) : |multCoeff ω n| ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact le_of_eq (abs_multCoeff_of_pos ω (Nat.pos_of_ne_zero hn))

/-- Prime-power factorization formula for `multCoeff ω n` when `1 ≤ n`. -/
theorem multCoeff_eq_prod_primeFactors (ω : SampleSpace) {n : ℕ} (hn : 1 ≤ n) :
    multCoeff ω n = ∏ p ∈ n.primeFactors, primeSign ω p ^ n.factorization p := by
  have hn0 : n ≠ 0 := by omega
  simp only [multCoeff, hn0, ↓reduceIte]
  rw [Finset.prod_list_map_count]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [Nat.primeFactorsList_count_eq]

private lemma measurable_multCoeff (n : ℕ) :
    Measurable (fun ω : SampleSpace ↦ multCoeff ω n) := by
  by_cases hn : n = 0
  · subst hn
    simp [measurable_const]
  · simp only [multCoeff, hn, ↓reduceIte]
    induction n.primeFactorsList with
    | nil => simp [measurable_const]
    | cons p l ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (measurable_primeSign p).mul ih

/-- Squarefree-supported random multiplicative sequence: equals `multCoeff ω n` when `n` is
squarefree, and `0` otherwise. -/
def sqfreeMultCoeff (ω : SampleSpace) (n : ℕ) : ℤ := by
  classical
  exact if Squarefree n then multCoeff ω n else 0

@[simp]
theorem sqfreeMultCoeff_zero (ω : SampleSpace) : sqfreeMultCoeff ω 0 = 0 := by
  classical
  simp [sqfreeMultCoeff]

@[simp]
theorem sqfreeMultCoeff_one (ω : SampleSpace) : sqfreeMultCoeff ω 1 = 1 := by
  classical
  simp [sqfreeMultCoeff]

@[simp]
theorem sqfreeMultCoeff_prime (ω : SampleSpace) {p : ℕ} (hp : Nat.Prime p) :
    sqfreeMultCoeff ω p = primeSign ω p := by
  classical
  simp [sqfreeMultCoeff, hp.squarefree, hp]

/-- On squarefree integers, `sqfreeMultCoeff` agrees with `multCoeff`. -/
theorem sqfreeMultCoeff_of_squarefree {ω : SampleSpace} {n : ℕ} (hn : Squarefree n) :
    sqfreeMultCoeff ω n = multCoeff ω n := by
  classical
  simp [sqfreeMultCoeff, hn]

/-- On non-squarefree integers, `sqfreeMultCoeff` vanishes. -/
theorem sqfreeMultCoeff_of_not_squarefree {ω : SampleSpace} {n : ℕ} (hn : ¬ Squarefree n) :
    sqfreeMultCoeff ω n = 0 := by
  classical
  simp [sqfreeMultCoeff, hn]

@[simp]
theorem abs_sqfreeMultCoeff_le_one (ω : SampleSpace) (n : ℕ) :
    |sqfreeMultCoeff ω n| ≤ 1 := by
  classical
  dsimp only [sqfreeMultCoeff]
  split_ifs
  · exact abs_multCoeff_le_one ω n
  · simp

/-- Multiplicativity of `sqfreeMultCoeff` on coprime natural numbers. -/
theorem sqfreeMultCoeff_mul_of_coprime (ω : SampleSpace) {a b : ℕ} (hab : Nat.Coprime a b) :
    sqfreeMultCoeff ω (a * b) = sqfreeMultCoeff ω a * sqfreeMultCoeff ω b := by
  classical
  dsimp only [sqfreeMultCoeff]
  rw [Nat.squarefree_mul hab]
  split_ifs <;> simp_all [multCoeff_mul]

private lemma measurable_sqfreeMultCoeff (n : ℕ) :
    Measurable (fun ω : SampleSpace ↦ sqfreeMultCoeff ω n) := by
  classical
  by_cases hn : Squarefree n
  · simp only [sqfreeMultCoeff, hn, ↓reduceIte]
    exact measurable_multCoeff n
  · simp only [sqfreeMultCoeff, hn, ↓reduceIte]
    exact measurable_const

/-- Mask a sample `ω` by setting all coordinates in a finite set `I` to `false`. -/
def maskCoords (I : Finset ℕ) (ω : SampleSpace) : SampleSpace :=
  fun r ↦ if r ∈ I then false else ω r

@[simp]
theorem maskCoords_of_mem {I : Finset ℕ} {ω : SampleSpace} {r : ℕ} (hr : r ∈ I) :
    maskCoords I ω r = false := by
  simp [maskCoords, hr]

@[simp]
theorem maskCoords_of_notMem {I : Finset ℕ} {ω : SampleSpace} {r : ℕ} (hr : r ∉ I) :
    maskCoords I ω r = ω r := by
  simp [maskCoords, hr]

@[simp]
theorem maskCoords_maskCoords (I : Finset ℕ) (ω : SampleSpace) :
    maskCoords I (maskCoords I ω) = maskCoords I ω := by
  ext r
  by_cases hr : r ∈ I <;> simp [hr]

private lemma multCoeff_eq_maskCoords (ω : SampleSpace) (I : Finset ℕ)
    {n : ℕ} (hn : n ≠ 0) (hdvd : ∀ p ∈ I, ¬ p ∣ n) :
    multCoeff ω n = multCoeff (maskCoords I ω) n := by
  simp only [multCoeff, hn, ↓reduceIte]
  congr 1
  refine List.map_congr_left fun p hp ↦ ?_
  have hp_notMem : p ∉ I := fun hpI ↦ hdvd p hpI (Nat.dvd_of_mem_primeFactorsList hp)
  simp [primeSign, hp_notMem]

/-- Structural axioms shared by both Rademacher random multiplicative models (`multCoeff` and
`sqfreeMultCoeff`), allowing downstream root-count and irreducibility theorems to be proved once
for both models uniformly. -/
class IsRandomMultSeq (X : SampleSpace → ℕ → ℤ) : Prop where
  map_one : ∀ ω, X ω 1 = 1
  map_prime : ∀ ω {p : ℕ}, Nat.Prime p → X ω p = primeSign ω p
  abs_le_one : ∀ ω n, |X ω n| ≤ 1
  eq_of_not_dvd : ∀ ω (I : Finset ℕ), (∀ p ∈ I, Nat.Prime p) →
    ∀ n, n ≠ 0 → (∀ p ∈ I, ¬ p ∣ n) → X ω n = X (maskCoords I ω) n
  measurable : ∀ n, Measurable (fun ω ↦ X ω n)

instance instIsRandomMultSeqMultCoeff : IsRandomMultSeq multCoeff where
  map_one := multCoeff_one
  map_prime := fun ω _ hp ↦ multCoeff_prime ω hp
  abs_le_one := abs_multCoeff_le_one
  eq_of_not_dvd := fun ω I _ _ hn hdvd ↦ multCoeff_eq_maskCoords ω I hn hdvd
  measurable := measurable_multCoeff

instance instIsRandomMultSeqSqfreeMultCoeff : IsRandomMultSeq sqfreeMultCoeff where
  map_one := sqfreeMultCoeff_one
  map_prime := fun ω _ hp ↦ sqfreeMultCoeff_prime ω hp
  abs_le_one := abs_sqfreeMultCoeff_le_one
  eq_of_not_dvd := fun ω I _ n hn hdvd ↦ by
    classical
    dsimp only [sqfreeMultCoeff]
    split_ifs
    · exact multCoeff_eq_maskCoords ω I hn hdvd
    · rfl
  measurable := measurable_sqfreeMultCoeff

/-- If `ω₁` and `ω₂` agree outside a finite set `I` of primes, then for any `n ≠ 0` not
divisible by any prime in `I`, `X ω₁ n = X ω₂ n`. -/
theorem IsRandomMultSeq.eq_of_eq_on_compl {X : SampleSpace → ℕ → ℤ} [IsRandomMultSeq X]
    {I : Finset ℕ} (hI : ∀ p ∈ I, Nat.Prime p) {n : ℕ} (hn : n ≠ 0)
    (hdvd : ∀ p ∈ I, ¬ p ∣ n) {ω₁ ω₂ : SampleSpace} (hω : ∀ r, r ∉ I → ω₁ r = ω₂ r) :
    X ω₁ n = X ω₂ n := by
  have hmask : maskCoords I ω₁ = maskCoords I ω₂ := by
    ext r
    by_cases hr : r ∈ I
    · simp [hr]
    · simp [hr, hω r hr]
  rw [IsRandomMultSeq.eq_of_not_dvd (X := X) ω₁ I hI n hn hdvd, hmask,
    ← IsRandomMultSeq.eq_of_not_dvd (X := X) ω₂ I hI n hn hdvd]

end MultiplicativeModels

/-! ### Random Polynomials $P_d(x)$ and $R(x) = P_{d+1}(x)/x$ -/

section RandomPolynomials

/-- The degree-`≤ d` random polynomial $P_d(x) = \sum_{n=1}^d X_n x^n$ in $\mathbb{Z}[x]$. -/
def randPoly (X : SampleSpace → ℕ → ℤ) (d : ℕ) (ω : SampleSpace) : ℤ[X] :=
  ∑ n ∈ Finset.Icc 1 d, Polynomial.C (X ω n) * Polynomial.X ^ n

/-- The shifted random polynomial $R(x) = P_{d+1}(x)/x = \sum_{n=0}^d X_{n+1} x^n$ in
$\mathbb{Z}[x]$. -/
def randShiftPoly (X : SampleSpace → ℕ → ℤ) (d : ℕ) (ω : SampleSpace) : ℤ[X] :=
  ∑ n ∈ Finset.range (d + 1), Polynomial.C (X ω (n + 1)) * Polynomial.X ^ n

@[simp]
theorem randPoly_coeff (X : SampleSpace → ℕ → ℤ) (d : ℕ) (ω : SampleSpace) (k : ℕ) :
    (randPoly X d ω).coeff k = if 1 ≤ k ∧ k ≤ d then X ω k else 0 := by
  classical
  rw [randPoly, ← Polynomial.lcoeff_apply, map_sum]
  simp

@[simp]
theorem randShiftPoly_coeff (X : SampleSpace → ℕ → ℤ) (d : ℕ) (ω : SampleSpace) (k : ℕ) :
    (randShiftPoly X d ω).coeff k = if k ≤ d then X ω (k + 1) else 0 := by
  classical
  rw [randShiftPoly, ← Polynomial.lcoeff_apply, map_sum]
  simp

/-- The fundamental relation $P_{d+1}(x) = x \cdot R(x)$ in $\mathbb{Z}[x]$. -/
theorem randPoly_succ_eq_X_mul_randShiftPoly (X : SampleSpace → ℕ → ℤ) (d : ℕ)
    (ω : SampleSpace) :
    randPoly X (d + 1) ω = Polynomial.X * randShiftPoly X d ω := by
  ext k
  cases k with
  | zero => simp
  | succ k => simp [Polynomial.coeff_X_mul]

@[simp]
theorem randShiftPoly_eval_zero (X : SampleSpace → ℕ → ℤ) [IsRandomMultSeq X]
    (d : ℕ) (ω : SampleSpace) :
    (randShiftPoly X d ω).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, randShiftPoly_coeff]
  simp [IsRandomMultSeq.map_one (X := X)]

/-- The shifted random polynomial $R(x)$ is never zero in $\mathbb{Z}[x]$. -/
theorem randShiftPoly_ne_zero (X : SampleSpace → ℕ → ℤ) [IsRandomMultSeq X]
    (d : ℕ) (ω : SampleSpace) :
    randShiftPoly X d ω ≠ 0 := by
  intro h
  have hev := congrArg (Polynomial.eval 0) h
  simp at hev

/-- Since $R(0) = X_1 = 1$, $x$ never divides $R(x)$ in $\mathbb{Z}[x]$. -/
theorem not_X_dvd_randShiftPoly (X : SampleSpace → ℕ → ℤ) [IsRandomMultSeq X]
    (d : ℕ) (ω : SampleSpace) :
    ¬ Polynomial.X ∣ randShiftPoly X d ω := by
  rw [Polynomial.X_dvd_iff, randShiftPoly_coeff]
  simp [IsRandomMultSeq.map_one (X := X)]

/-- The degree of $R(x)$ is at most $d$. -/
theorem natDegree_randShiftPoly_le (X : SampleSpace → ℕ → ℤ) (d : ℕ) (ω : SampleSpace) :
    (randShiftPoly X d ω).natDegree ≤ d := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  simp [randShiftPoly_coeff, not_le.mpr hk]

/-- For `1 ≤ d`, `R(x)` has degree at least `1` because `X_2 = ±1 ≠ 0` (covering both `multCoeff`
and `sqfreeMultCoeff`). -/
theorem one_le_natDegree_randShiftPoly (X : SampleSpace → ℕ → ℤ) [IsRandomMultSeq X]
    {d : ℕ} (hd : 1 ≤ d) (ω : SampleSpace) :
    1 ≤ (randShiftPoly X d ω).natDegree := by
  refine Polynomial.le_natDegree_of_ne_zero ?_
  simp only [randShiftPoly_coeff, hd, ↓reduceIte,
    IsRandomMultSeq.map_prime (X := X) ω Nat.prime_two]
  exact primeSign_ne_zero ω 2

/-- In the completely multiplicative model, $R(x)$ has exact degree $d$ for every $d$. -/
theorem natDegree_randShiftPoly_multCoeff (d : ℕ) (ω : SampleSpace) :
    (randShiftPoly multCoeff d ω).natDegree = d := by
  refine le_antisymm (natDegree_randShiftPoly_le multCoeff d ω) ?_
  refine Polynomial.le_natDegree_of_ne_zero ?_
  simp only [randShiftPoly_coeff, le_rfl, ↓reduceIte]
  intro h0
  have habs := abs_multCoeff_of_pos ω (Nat.succ_pos d)
  rw [h0, abs_zero] at habs
  exact zero_ne_one habs

/-- Every coefficient of $R(x)$ has absolute value at most `1`. -/
theorem abs_randShiftPoly_coeff_le_one (X : SampleSpace → ℕ → ℤ) [IsRandomMultSeq X]
    (d : ℕ) (ω : SampleSpace) (k : ℕ) :
    |(randShiftPoly X d ω).coeff k| ≤ 1 := by
  rw [randShiftPoly_coeff]
  split_ifs
  · exact IsRandomMultSeq.abs_le_one ω (k + 1)
  · simp

/-- The degree of $P_d(x)$ is at most $d$. -/
theorem natDegree_randPoly_le (X : SampleSpace → ℕ → ℤ) (d : ℕ) (ω : SampleSpace) :
    (randPoly X d ω).natDegree ≤ d := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  simp [randPoly_coeff, not_le.mpr hk]

/-- Every coefficient of $P_d(x)$ has absolute value at most `1`. -/
theorem abs_randPoly_coeff_le_one (X : SampleSpace → ℕ → ℤ) [IsRandomMultSeq X]
    (d : ℕ) (ω : SampleSpace) (k : ℕ) :
    |(randPoly X d ω).coeff k| ≤ 1 := by
  rw [randPoly_coeff]
  split_ifs
  · exact IsRandomMultSeq.abs_le_one ω k
  · simp

end RandomPolynomials

/-! ### Prime-Slice Decomposition and Conditioning Bounds -/

section PrimeSliceAndConditioning

/-- The set of primes in `((d + 1) / 2, d]`, i.e., `[(d + 1) / 2 + 1, d]`. -/
def upperPrimeSlice (d : ℕ) : Finset ℕ :=
  (Finset.Icc ((d + 1) / 2 + 1) d).filter Nat.Prime

/-- Every element of `upperPrimeSlice d` is prime. -/
theorem prime_of_mem_upperPrimeSlice {d p : ℕ} (hp : p ∈ upperPrimeSlice d) : Nat.Prime p :=
  (Finset.mem_filter.mp hp).2

/-- `upperPrimeSlice d` is contained in `Finset.Icc 1 (d + 1)`. -/
theorem upperPrimeSlice_subset_Icc (d : ℕ) : upperPrimeSlice d ⊆ Finset.Icc 1 (d + 1) := by
  intro p hp
  rw [upperPrimeSlice, Finset.mem_filter, Finset.mem_Icc] at hp
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- Key divisibility property of `upperPrimeSlice d`: for `p ∈ upperPrimeSlice d` and
`n ∈ [1, d + 1]`, `p ∣ n` if and only if `n = p` (because `2 * p > d + 1 ≥ n`). -/
theorem dvd_iff_eq_of_mem_upperPrimeSlice {d p n : ℕ}
    (hp : p ∈ upperPrimeSlice d) (hn : n ∈ Finset.Icc 1 (d + 1)) :
    p ∣ n ↔ n = p := by
  constructor
  · rintro ⟨k, rfl⟩
    rw [upperPrimeSlice, Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.mem_Icc] at hn
    rcases hn with ⟨hn1, hnd⟩
    have hk0 : k ≠ 0 := fun hk ↦ by simp [hk] at hn1
    rcases eq_or_ne k 1 with rfl | hk1
    · simp
    · have hk2 : 2 ≤ k := by omega
      have h2p : 2 * p ≤ p * k := by
        rw [mul_comm p k]
        exact Nat.mul_le_mul_right p hk2
      omega
  · intro h
    subst h
    exact dvd_refl _

/-- Jet vector `(a^(i-1), (i-1) * a^(i-2))` in `R × R` for index `i ≥ 1`. -/
def jetTerm {R : Type*} [CommRing R] (a : R) (i : ℕ) : R × R :=
  (a ^ (i - 1), ((i - 1 : ℕ) : R) * a ^ (i - 2))

@[simp]
theorem fst_jetTerm {R : Type*} [CommRing R] (a : R) (i : ℕ) :
    (jetTerm a i).1 = a ^ (i - 1) :=
  rfl

@[simp]
theorem snd_jetTerm {R : Type*} [CommRing R] (a : R) (i : ℕ) :
    (jetTerm a i).2 = ((i - 1 : ℕ) : R) * a ^ (i - 2) :=
  rfl

@[simp]
theorem jetTerm_one {R : Type*} [CommRing R] (a : R) :
    jetTerm a 1 = (1, 0) := by
  simp [jetTerm]

@[simp]
theorem jetTerm_two {R : Type*} [CommRing R] (a : R) :
    jetTerm a 2 = (a, 1) := by
  simp [jetTerm]

/-- Explicit form of `jetTerm a p` for `2 ≤ p` (so `p - 1 = (p - 2) + 1`). -/
theorem jetTerm_of_two_le {R : Type*} [CommRing R] (a : R) {p : ℕ} (hp : 2 ≤ p) :
    jetTerm a p = (a * a ^ (p - 2), ((p - 1 : ℕ) : R) * a ^ (p - 2)) := by
  have hp1 : p - 1 = (p - 2) + 1 := by omega
  simp [jetTerm, hp1, pow_succ']

/-- Contribution $Y(\omega) = \sum_{p \in I} X_p (a^{p-1}, (p-1) a^{p-2})$ of the upper prime
slice `I = upperPrimeSlice d` to $(R(a), R'(a))$. -/
def upperPrimeJet {R : Type*} [CommRing R] (d : ℕ) (a : R) (ω : SampleSpace) : R × R :=
  ∑ p ∈ upperPrimeSlice d, primeSign ω p • jetTerm a p

/-- Function on finite coin assignments `upperPrimeSlice d → Bool` realizing `upperPrimeJet`. -/
def upperPrimeJetFun {R : Type*} [CommRing R] (d : ℕ) (a : R)
    (ε : upperPrimeSlice d → Bool) : R × R :=
  ∑ p : upperPrimeSlice d, (if ε p then (1 : ℤ) else -1) • jetTerm a p.1

/-- First coordinate of `upperPrimeJetFun d a ε`. -/
theorem fst_upperPrimeJetFun {R : Type*} [CommRing R] (d : ℕ) (a : R)
    (ε : upperPrimeSlice d → Bool) :
    (upperPrimeJetFun d a ε).1 =
      ∑ p : upperPrimeSlice d, (if ε p then (1 : ℤ) else -1) • a ^ (p.1 - 1) := by
  rw [upperPrimeJetFun, Prod.fst_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  cases ε p <;> simp

/-- Second coordinate of `upperPrimeJetFun d a ε`. -/
theorem snd_upperPrimeJetFun {R : Type*} [CommRing R] (d : ℕ) (a : R)
    (ε : upperPrimeSlice d → Bool) :
    (upperPrimeJetFun d a ε).2 =
      ∑ p : upperPrimeSlice d,
        (if ε p then (1 : ℤ) else -1) • (((p.1 - 1 : ℕ) : R) * a ^ (p.1 - 2)) := by
  rw [upperPrimeJetFun, Prod.snd_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  cases ε p <;> simp

/-- `upperPrimeJet d a ω` depends on `ω` solely through its restriction to `upperPrimeSlice d`. -/
theorem upperPrimeJet_eq_upperPrimeJetFun {R : Type*} [CommRing R] (d : ℕ) (a : R)
    (ω : SampleSpace) :
    upperPrimeJet d a ω = upperPrimeJetFun d a (fun p ↦ ω p.1) := by
  rw [upperPrimeJet, upperPrimeJetFun, ← Finset.sum_coe_sort (upperPrimeSlice d)]
  rfl

/-- Complementary sum $Z(\omega) = \sum_{i \in [1, d+1] \setminus I} X_i (a^{i-1}, (i-1) a^{i-2})$
to $(R(a), R'(a))$. -/
def lowerPrimeJet {R : Type*} [CommRing R] (X : SampleSpace → ℕ → ℤ) (d : ℕ) (a : R)
    (ω : SampleSpace) : R × R :=
  ∑ i ∈ Finset.Icc 1 (d + 1) \ upperPrimeSlice d, X ω i • jetTerm a i

/-- `lowerPrimeJet X d a ω` depends only on coordinates outside `upperPrimeSlice d`. -/
theorem lowerPrimeJet_mask {R : Type*} [CommRing R] (X : SampleSpace → ℕ → ℤ) [IsRandomMultSeq X]
    (d : ℕ) (a : R) (ω : SampleSpace) :
    lowerPrimeJet X d a ω = lowerPrimeJet X d a (maskCoords (upperPrimeSlice d) ω) := by
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_sdiff, Finset.mem_Icc] at hi
  rcases hi with ⟨⟨hi1, hid⟩, hi_notMem⟩
  have hn0 : i ≠ 0 := by omega
  have hdvd : ∀ p ∈ upperPrimeSlice d, ¬ p ∣ i := by
    intro p hp hpi
    have hieq := (dvd_iff_eq_of_mem_upperPrimeSlice hp (Finset.mem_Icc.mpr ⟨hi1, hid⟩)).mp hpi
    exact hi_notMem (hieq ▸ hp)
  rw [IsRandomMultSeq.eq_of_not_dvd (X := X) ω (upperPrimeSlice d)
    (fun p hp ↦ prime_of_mem_upperPrimeSlice hp) i hn0 hdvd]

private lemma eval_map_randShiftPoly {R : Type*} [CommRing R]
    (X : SampleSpace → ℕ → ℤ) (d : ℕ) (a : R) (ω : SampleSpace) :
    (Polynomial.map (Int.castRingHom R) (randShiftPoly X d ω)).eval a =
      ∑ i ∈ Finset.Icc 1 (d + 1), (X ω i : R) * a ^ (i - 1) := by
  rw [randShiftPoly, Polynomial.map_sum, Polynomial.eval_finsetSum]
  have hterm : ∀ n ∈ Finset.range (d + 1),
      (Polynomial.map (Int.castRingHom R) (Polynomial.C (X ω (n + 1)) * Polynomial.X ^ n)).eval a =
        (X ω (n + 1) : R) * a ^ n := by
    intro n _
    simp
  rw [Finset.sum_congr rfl hterm]
  refine Finset.sum_nbij' (fun n ↦ n + 1) (fun i ↦ i - 1) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_range] at hn
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_range]
    omega
  · intro n _
    simp
  · intro i hi
    rw [Finset.mem_Icc] at hi
    omega
  · intro n _
    simp

private lemma eval_derivative_map_randShiftPoly {R : Type*} [CommRing R]
    (X : SampleSpace → ℕ → ℤ) (d : ℕ) (a : R) (ω : SampleSpace) :
    (Polynomial.map (Int.castRingHom R) (randShiftPoly X d ω)).derivative.eval a =
      ∑ i ∈ Finset.Icc 1 (d + 1), (X ω i : R) * ((i - 1 : ℕ) : R) * a ^ (i - 2) := by
  rw [randShiftPoly, Polynomial.map_sum, Polynomial.derivative_sum, Polynomial.eval_finsetSum]
  have hterm : ∀ n ∈ Finset.range (d + 1),
      (Polynomial.map (Int.castRingHom R)
        (Polynomial.C (X ω (n + 1)) * Polynomial.X ^ n)).derivative.eval a =
        (X ω (n + 1) : R) * (n : R) * a ^ (n - 1) := by
    intro n _
    simp [Polynomial.derivative_X_pow, mul_assoc]
  rw [Finset.sum_congr rfl hterm]
  refine Finset.sum_nbij' (fun n ↦ n + 1) (fun i ↦ i - 1) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_range] at hn
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_range]
    omega
  · intro n _
    simp
  · intro i hi
    rw [Finset.mem_Icc] at hi
    omega
  · intro n _
    simp

/-- Jet decomposition $(R(a), R'(a)) = Y(\omega) + Z(\omega)$ over any commutative ring `R`. -/
theorem eval_and_derivative_randShiftPoly_eq {R : Type*} [CommRing R]
    (X : SampleSpace → ℕ → ℤ) [IsRandomMultSeq X] (d : ℕ) (a : R) (ω : SampleSpace) :
    ((Polynomial.map (Int.castRingHom R) (randShiftPoly X d ω)).eval a,
     (Polynomial.map (Int.castRingHom R) (randShiftPoly X d ω)).derivative.eval a) =
      upperPrimeJet d a ω + lowerPrimeJet X d a ω := by
  have hsum : (∑ i ∈ Finset.Icc 1 (d + 1), X ω i • jetTerm a i) =
      upperPrimeJet d a ω + lowerPrimeJet X d a ω := by
    rw [← Finset.sum_sdiff (upperPrimeSlice_subset_Icc d), add_comm]
    congr 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [IsRandomMultSeq.map_prime (X := X) ω (prime_of_mem_upperPrimeSlice hp)]
  rw [← hsum]
  ext
  · rw [eval_map_randShiftPoly]
    simp [Prod.fst_sum, zsmul_eq_mul]
  · rw [eval_derivative_map_randShiftPoly]
    simp [Prod.snd_sum, zsmul_eq_mul, mul_assoc]

/-- First-coordinate decomposition $R(a) = Y_1(\omega) + Z_1(\omega)$ over any commutative ring
`R`. -/
theorem eval_randShiftPoly_eq {R : Type*} [CommRing R]
    (X : SampleSpace → ℕ → ℤ) [IsRandomMultSeq X] (d : ℕ) (a : R) (ω : SampleSpace) :
    (Polynomial.map (Int.castRingHom R) (randShiftPoly X d ω)).eval a =
      (upperPrimeJet d a ω).1 + (lowerPrimeJet X d a ω).1 := by
  simpa using congrArg Prod.fst (eval_and_derivative_randShiftPoly_eq X d a ω)

/-- Singleton fibers of `lowerPrimeJet X d a` are measurable in `SampleSpace`. -/
theorem measurableSet_preimage_lowerPrimeJet_singleton {R : Type*} [CommRing R]
    (X : SampleSpace → ℕ → ℤ) [IsRandomMultSeq X] (d : ℕ) (a : R) (z : R × R) :
    MeasurableSet ((lowerPrimeJet X d a) ⁻¹' {z}) := by
  classical
  let J : Finset ℕ := Finset.Icc 1 (d + 1) \ upperPrimeSlice d
  let F : (J → ℤ) → R × R := fun v ↦ ∑ i : J, v i • jetTerm a i.1
  have hF : ∀ ω : SampleSpace, F (fun i : J ↦ X ω i.1) = lowerPrimeJet X d a ω :=
    fun ω ↦ Finset.sum_coe_sort J (fun i ↦ X ω i • jetTerm a i)
  have hcomp : lowerPrimeJet X d a = F ∘ (fun ω (i : J) ↦ X ω i.1) :=
    funext fun ω ↦ (hF ω).symm
  rw [hcomp, Set.preimage_comp]
  have hF_meas : MeasurableSet (F ⁻¹' {z}) := by
    have hUnion : F ⁻¹' {z} = ⋃ v ∈ F ⁻¹' {z}, ({v} : Set (J → ℤ)) := by
      ext v
      simp
    rw [hUnion]
    refine MeasurableSet.biUnion (Set.to_countable _) fun v _ ↦ ?_
    have hpi : ({v} : Set (J → ℤ)) = Set.univ.pi (fun i ↦ ({v i} : Set ℤ)) := by
      ext w
      simp [funext_iff]
    rw [hpi]
    exact MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (v i)
  exact hF_meas.preimage (Measurable.of_eval fun i ↦ IsRandomMultSeq.measurable i.1)

/-- Singleton fibers of `(lowerPrimeJet X d a ·).1` are measurable in `SampleSpace`. -/
theorem measurableSet_preimage_fst_lowerPrimeJet_singleton {R : Type*} [CommRing R]
    (X : SampleSpace → ℕ → ℤ) [IsRandomMultSeq X] (d : ℕ) (a : R) (z : R) :
    MeasurableSet ((fun ω ↦ (lowerPrimeJet X d a ω).1) ⁻¹' {z}) := by
  classical
  let J : Finset ℕ := Finset.Icc 1 (d + 1) \ upperPrimeSlice d
  let F : (J → ℤ) → R := fun v ↦ (∑ i : J, v i • jetTerm a i.1).1
  have hF : ∀ ω : SampleSpace, F (fun i : J ↦ X ω i.1) = (lowerPrimeJet X d a ω).1 :=
    fun ω ↦ congrArg Prod.fst (Finset.sum_coe_sort J (fun i ↦ X ω i • jetTerm a i))
  have hcomp : (fun ω ↦ (lowerPrimeJet X d a ω).1) = F ∘ (fun ω (i : J) ↦ X ω i.1) :=
    funext fun ω ↦ (hF ω).symm
  rw [hcomp, Set.preimage_comp]
  have hF_meas : MeasurableSet (F ⁻¹' {z}) := by
    have hUnion : F ⁻¹' {z} = ⋃ v ∈ F ⁻¹' {z}, ({v} : Set (J → ℤ)) := by
      ext v
      simp
    rw [hUnion]
    refine MeasurableSet.biUnion (Set.to_countable _) fun v _ ↦ ?_
    have hpi : ({v} : Set (J → ℤ)) = Set.univ.pi (fun i ↦ ({v i} : Set ℤ)) := by
      ext w
      simp [funext_iff]
    rw [hpi]
    exact MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (v i)
  exact hF_meas.preimage (Measurable.of_eval fun i ↦ IsRandomMultSeq.measurable i.1)

/-! #### Product Decomposition and Fubini Conditioning on `multMeasure` -/

private def restrictFinset (I : Finset ℕ) (ω : SampleSpace) : I → Bool :=
  fun p ↦ ω p.1

private def splitSample (I : Finset ℕ) (ω : SampleSpace) : (I → Bool) × SampleSpace :=
  (restrictFinset I ω, maskCoords I ω)

private lemma measurable_restrictFinset (I : Finset ℕ) : Measurable (restrictFinset I) :=
  Measurable.of_eval fun p ↦ measurable_pi_apply p.1

private lemma measurable_maskCoords (I : Finset ℕ) : Measurable (maskCoords I) := by
  refine Measurable.of_eval fun r ↦ ?_
  by_cases hr : r ∈ I
  · simp [maskCoords, hr, measurable_const]
  · simp [maskCoords, hr, measurable_pi_apply]

private lemma measurable_splitSample (I : Finset ℕ) : Measurable (splitSample I) :=
  (measurable_restrictFinset I).prodMk (measurable_maskCoords I)

private lemma indepFun_restrictFinset_maskCoords (I : Finset ℕ) :
    IndepFun (restrictFinset I) (maskCoords I) multMeasure := by
  have hdom := TauCeti.Probability.indepFun_domRestrict_infinitePi
    (fun _ : ℕ ↦ bernoulliHalf) (S := (I : Set ℕ)) (T := (I : Set ℕ)ᶜ) disjoint_compl_right
  let unmask : (↥(I : Set ℕ)ᶜ → Bool) → SampleSpace :=
    fun y r ↦ if hr : r ∈ I then false else y ⟨r, hr⟩
  have hunmask_meas : Measurable unmask := by
    refine Measurable.of_eval fun r ↦ ?_
    by_cases hr : r ∈ I
    · have hfun : (fun y : ↥(I : Set ℕ)ᶜ → Bool ↦ unmask y r) = fun _ ↦ false := by
        ext y
        dsimp only [unmask]
        split_ifs
        rfl
      rw [hfun]
      exact measurable_const
    · have hfun : (fun y : ↥(I : Set ℕ)ᶜ → Bool ↦ unmask y r) =
          fun y ↦ y ⟨r, hr⟩ := by
        ext y
        dsimp only [unmask]
        split_ifs
        rfl
      rw [hfun]
      exact measurable_pi_apply (⟨r, hr⟩ : ↥(I : Set ℕ)ᶜ)
  have hcomp : unmask ∘ (I : Set ℕ)ᶜ.domRestrict = maskCoords I := by
    ext ω r
    dsimp only [Function.comp_apply, unmask, maskCoords]
    split_ifs <;> rfl
  have hind := hdom.comp measurable_id hunmask_meas
  rwa [hcomp] at hind

private lemma multMeasure_map_splitSample (I : Finset ℕ) :
    multMeasure.map (splitSample I) =
      (Measure.pi (fun _ : I ↦ bernoulliHalf)).prod (multMeasure.map (maskCoords I)) := by
  have hind := indepFun_restrictFinset_maskCoords I
  have hmap : splitSample I = fun ω ↦ (restrictFinset I ω, maskCoords I ω) := rfl
  rw [hmap, hind.map_prod_eq_prod_map_map
    (measurable_restrictFinset I).aemeasurable (measurable_maskCoords I).aemeasurable]
  congr 1
  exact Measure.infinitePi_map_restrict (fun _ : ℕ ↦ bernoulliHalf)

private lemma measure_pi_bernoulliHalf_finset (I : Finset ℕ) (F : Finset (I → Bool)) :
    (Measure.pi (fun _ : I ↦ bernoulliHalf)) (F : Set (I → Bool)) =
      ENNReal.ofReal ((F.card : ℝ) / (2 : ℝ) ^ I.card) := by
  have hF : (F : Set (I → Bool)) = ⋃ ε ∈ F, ({ε} : Set (I → Bool)) := by
    ext ε
    simp
  rw [hF, measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
    (fun _ _ ↦ measurableSet_singleton _)]
  have hsing : ∀ ε : I → Bool,
      (Measure.pi (fun _ : I ↦ bernoulliHalf)) {ε} = (1 / 2 : ENNReal) ^ I.card := by
    intro ε
    rw [Measure.pi_singleton]
    simp
  simp_rw [hsing, Finset.sum_const, nsmul_eq_mul]
  have hpow : (1 / 2 : ENNReal) ^ I.card = ENNReal.ofReal ((1 / 2 : ℝ) ^ I.card) := by
    rw [ENNReal.ofReal_pow (by norm_num)]
    congr 1
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [hpow, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  simp [div_eq_mul_inv]

/-- **General conditioning upper bound (discrete fibers)**: if `f : (I → Bool) → α` has at most
fraction `B` of assignments mapping to any `z : α`, and `g : SampleSpace → α` depends only on
coordinates outside `I` with measurable singleton fibers, then
`(multMeasure {ω | f (fun p ↦ ω p.1) = g ω}).toReal ≤ B`. -/
theorem toReal_multMeasure_eq_le_of_fiber_card_le {α : Type*} [DecidableEq α]
    (I : Finset ℕ) (f : (I → Bool) → α) (g : SampleSpace → α)
    (hg_meas : ∀ z : α, MeasurableSet (g ⁻¹' {z}))
    (hg_compl : ∀ ω, g ω = g (maskCoords I ω))
    {B : ℝ}
    (hf_bound : ∀ z : α,
      ((Finset.univ.filter fun ε : I → Bool ↦ f ε = z).card : ℝ) / (2 : ℝ) ^ I.card ≤ B) :
    (multMeasure {ω : SampleSpace | f (fun p ↦ ω p.1) = g ω}).toReal ≤ B := by
  let Eprod : Set ((I → Bool) × SampleSpace) := {p | f p.1 = g p.2}
  have hEprod_eq : Eprod =
      ⋃ z ∈ (Finset.univ.image f), ({ε : I → Bool | f ε = z} ×ˢ (g ⁻¹' {z})) := by
    ext ⟨ε, ω'⟩
    simp only [Eprod, Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_univ, true_and,
      Set.mem_iUnion, Set.mem_prod, Set.mem_preimage, Set.mem_singleton_iff, exists_prop]
    constructor
    · intro h
      exact ⟨f ε, ⟨ε, rfl⟩, rfl, h.symm⟩
    · rintro ⟨z, _, rfl, h2⟩
      exact h2.symm
  have hEprod_meas : MeasurableSet Eprod := by
    rw [hEprod_eq]
    exact MeasurableSet.biUnion (Finset.countable_toSet _) fun z _ ↦
      (MeasurableSet.of_discrete).prod (hg_meas z)
  have hpre : {ω : SampleSpace | f (fun p ↦ ω p.1) = g ω} = splitSample I ⁻¹' Eprod := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, splitSample, Eprod]
    rw [hg_compl ω]
    rfl
  let ν : Measure SampleSpace := multMeasure.map (maskCoords I)
  have hν_prob : IsProbabilityMeasure ν := by
    dsimp [ν]
    infer_instance
  have hmeas_eq : multMeasure {ω : SampleSpace | f (fun p ↦ ω p.1) = g ω} =
      ∫⁻ ω', ENNReal.ofReal
        (((Finset.univ.filter fun ε : I → Bool ↦ f ε = g ω').card : ℝ) /
          (2 : ℝ) ^ I.card) ∂ν := by
    rw [hpre, ← Measure.map_apply (measurable_splitSample I) hEprod_meas,
      multMeasure_map_splitSample I, Measure.prod_apply_symm hEprod_meas]
    refine lintegral_congr fun ω' ↦ ?_
    have hslice : (fun ε : I → Bool ↦ (ε, ω')) ⁻¹' Eprod =
        ((Finset.univ.filter fun ε : I → Bool ↦ f ε = g ω') : Set (I → Bool)) := by
      ext ε
      simp [Eprod]
    rw [hslice, measure_pi_bernoulliHalf_finset]
  have hB_nonneg : 0 ≤ B := by
    have h0 := hf_bound (f (fun _ ↦ false))
    have hpos : (0 : ℝ) ≤
        ((Finset.univ.filter fun ε : I → Bool ↦ f ε = f (fun _ ↦ false)).card : ℝ) /
          (2 : ℝ) ^ I.card := by
      positivity
    exact hpos.trans h0
  have hle : multMeasure {ω : SampleSpace | f (fun p ↦ ω p.1) = g ω} ≤ ENNReal.ofReal B := by
    rw [hmeas_eq]
    calc
      ∫⁻ ω', ENNReal.ofReal
          (((Finset.univ.filter fun ε : I → Bool ↦ f ε = g ω').card : ℝ) /
            (2 : ℝ) ^ I.card) ∂ν
        ≤ ∫⁻ _ω', ENNReal.ofReal B ∂ν :=
          lintegral_mono fun ω' ↦ ENNReal.ofReal_le_ofReal (hf_bound (g ω'))
      _ = ENNReal.ofReal B := by simp
  calc
    (multMeasure {ω : SampleSpace | f (fun p ↦ ω p.1) = g ω}).toReal
      ≤ (ENNReal.ofReal B).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = B := ENNReal.toReal_ofReal hB_nonneg

/-- **General conditioning upper bound (measurable space version)**: convenience wrapper for
`toReal_multMeasure_eq_le_of_fiber_card_le` when `α` carries `[MeasurableSpace α]` and
`[MeasurableSingletonClass α]` and `g` is measurable. -/
theorem toReal_multMeasure_eq_le_of_measurable {α : Type*} [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (I : Finset ℕ) (f : (I → Bool) → α) (g : SampleSpace → α)
    (hg_meas : Measurable g) (hg_compl : ∀ ω, g ω = g (maskCoords I ω))
    {B : ℝ}
    (hf_bound : ∀ z : α,
      ((Finset.univ.filter fun ε : I → Bool ↦ f ε = z).card : ℝ) / (2 : ℝ) ^ I.card ≤ B) :
    (multMeasure {ω : SampleSpace | f (fun p ↦ ω p.1) = g ω}).toReal ≤ B :=
  toReal_multMeasure_eq_le_of_fiber_card_le I f g
    (fun z ↦ hg_meas (measurableSet_singleton z)) hg_compl hf_bound

/-- **General total-variation / uniform closeness transfer (discrete fibers)**: if `α` is a finite
additive commutative group, `f : (I → Bool) → α` is `η`-close to uniform on all fibers, and
`g : SampleSpace → α` depends only on coordinates outside `I` with measurable singleton fibers,
then `f (ω ↾ I) + g ω` is `η`-close to uniform on `α`. -/
theorem abs_toReal_multMeasure_add_eq_sub_lt_of_fiber_card {α : Type*}
    [Fintype α] [DecidableEq α] [AddCommGroup α]
    (I : Finset ℕ) (f : (I → Bool) → α) (g : SampleSpace → α)
    (hg_meas : ∀ z : α, MeasurableSet (g ⁻¹' {z}))
    (hg_compl : ∀ ω, g ω = g (maskCoords I ω))
    {η : ℝ}
    (hf_unif : ∀ z : α,
      |((Finset.univ.filter fun ε : I → Bool ↦ f ε = z).card : ℝ) / (2 : ℝ) ^ I.card -
        (1 / (Fintype.card α : ℝ))| < η)
    (x : α) :
    |(multMeasure {ω : SampleSpace | f (fun p ↦ ω p.1) + g ω = x}).toReal -
      (1 / (Fintype.card α : ℝ))| < η := by
  have hne : Nonempty α := ⟨f (fun _ ↦ false)⟩
  let Eprod : Set ((I → Bool) × SampleSpace) := {p | f p.1 + g p.2 = x}
  have hEprod_eq : Eprod =
      ⋃ z : α, ({ε : I → Bool | f ε = x - z} ×ˢ (g ⁻¹' {z})) := by
    ext ⟨ε, ω'⟩
    simp only [Eprod, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · intro h
      refine ⟨g ω', ?_, rfl⟩
      exact eq_sub_of_add_eq h
    · rintro ⟨z, h1, rfl⟩
      exact add_eq_of_eq_sub h1
  have hEprod_meas : MeasurableSet Eprod := by
    rw [hEprod_eq]
    exact MeasurableSet.iUnion fun z ↦ (MeasurableSet.of_discrete).prod (hg_meas z)
  have hpre : {ω : SampleSpace | f (fun p ↦ ω p.1) + g ω = x} = splitSample I ⁻¹' Eprod := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, splitSample, Eprod]
    rw [hg_compl ω]
    rfl
  let ν : Measure SampleSpace := multMeasure.map (maskCoords I)
  have hν_prob : IsProbabilityMeasure ν := by
    dsimp [ν]
    infer_instance
  let p : α → ℝ := fun z ↦
    ((Finset.univ.filter fun ε : I → Bool ↦ f ε = z).card : ℝ) / (2 : ℝ) ^ I.card
  let c : ℝ := 1 / (Fintype.card α : ℝ)
  have hmeas_eq : multMeasure {ω : SampleSpace | f (fun p ↦ ω p.1) + g ω = x} =
      ∫⁻ ω', ENNReal.ofReal (p (x - g ω')) ∂ν := by
    rw [hpre, ← Measure.map_apply (measurable_splitSample I) hEprod_meas,
      multMeasure_map_splitSample I, Measure.prod_apply_symm hEprod_meas]
    refine lintegral_congr fun ω' ↦ ?_
    have hslice : (fun ε : I → Bool ↦ (ε, ω')) ⁻¹' Eprod =
        ((Finset.univ.filter fun ε : I → Bool ↦ f ε = x - g ω') : Set (I → Bool)) := by
      ext ε
      simp [Eprod, eq_sub_iff_add_eq]
    rw [hslice, measure_pi_bernoulliHalf_finset]
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun z : α ↦ |p z - c|)
  obtain ⟨z₀, _, hz₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun z : α ↦ |p z - c|)
  have hM_lt : M < η := by
    dsimp only [M]
    rw [hz₀]
    exact hf_unif z₀
  have hM_nonneg : 0 ≤ M := by
    dsimp only [M]
    rw [hz₀]
    exact abs_nonneg _
  have hc_nonneg : 0 ≤ c := by positivity
  have hbound : ∀ z : α, c - M ≤ p z ∧ p z ≤ c + M := by
    intro z
    have hz : |p z - c| ≤ M := Finset.le_sup' (fun z : α ↦ |p z - c|) (Finset.mem_univ z)
    rw [abs_sub_le_iff] at hz
    exact ⟨by linarith, by linarith⟩
  have hupper : (multMeasure {ω : SampleSpace | f (fun p ↦ ω p.1) + g ω = x}).toReal ≤ c + M := by
    have hle : multMeasure {ω : SampleSpace | f (fun p ↦ ω p.1) + g ω = x} ≤
        ENNReal.ofReal (c + M) := by
      rw [hmeas_eq]
      calc
        ∫⁻ ω', ENNReal.ofReal (p (x - g ω')) ∂ν
          ≤ ∫⁻ _ω', ENNReal.ofReal (c + M) ∂ν :=
            lintegral_mono fun ω' ↦ ENNReal.ofReal_le_ofReal (hbound (x - g ω')).2
        _ = ENNReal.ofReal (c + M) := by simp
    calc
      (multMeasure {ω : SampleSpace | f (fun p ↦ ω p.1) + g ω = x}).toReal
        ≤ (ENNReal.ofReal (c + M)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      _ = c + M := ENNReal.toReal_ofReal (by linarith)
  have hlower : c - M ≤ (multMeasure {ω : SampleSpace | f (fun p ↦ ω p.1) + g ω = x}).toReal := by
    by_cases hcM : c - M ≤ 0
    · exact hcM.trans ENNReal.toReal_nonneg
    · push Not at hcM
      have hge : ENNReal.ofReal (c - M) ≤
          multMeasure {ω : SampleSpace | f (fun p ↦ ω p.1) + g ω = x} := by
        rw [hmeas_eq]
        calc
          ENNReal.ofReal (c - M)
            = ∫⁻ _ω', ENNReal.ofReal (c - M) ∂ν := by simp
          _ ≤ ∫⁻ ω', ENNReal.ofReal (p (x - g ω')) ∂ν :=
            lintegral_mono fun ω' ↦ ENNReal.ofReal_le_ofReal (hbound (x - g ω')).1
      calc
        c - M = (ENNReal.ofReal (c - M)).toReal := (ENNReal.toReal_ofReal hcM.le).symm
        _ ≤ (multMeasure {ω : SampleSpace | f (fun p ↦ ω p.1) + g ω = x}).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) hge
  have habs_le : |(multMeasure {ω : SampleSpace | f (fun p ↦ ω p.1) + g ω = x}).toReal - c| ≤ M :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  exact habs_le.trans_lt hM_lt

/-- **General total-variation / uniform closeness transfer (measurable space version)**:
convenience wrapper for `abs_toReal_multMeasure_add_eq_sub_lt_of_fiber_card` when `α` carries
`[MeasurableSpace α]` and `[MeasurableSingletonClass α]` and `g` is measurable. -/
theorem abs_toReal_multMeasure_add_eq_sub_lt_of_measurable {α : Type*}
    [Fintype α] [DecidableEq α] [AddCommGroup α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (I : Finset ℕ) (f : (I → Bool) → α) (g : SampleSpace → α)
    (hg_meas : Measurable g) (hg_compl : ∀ ω, g ω = g (maskCoords I ω))
    {η : ℝ}
    (hf_unif : ∀ z : α,
      |((Finset.univ.filter fun ε : I → Bool ↦ f ε = z).card : ℝ) / (2 : ℝ) ^ I.card -
        (1 / (Fintype.card α : ℝ))| < η)
    (x : α) :
    |(multMeasure {ω : SampleSpace | f (fun p ↦ ω p.1) + g ω = x}).toReal -
      (1 / (Fintype.card α : ℝ))| < η :=
  abs_toReal_multMeasure_add_eq_sub_lt_of_fiber_card I f g
    (fun z ↦ hg_meas (measurableSet_singleton z)) hg_compl hf_unif x

/-- **Joint jet equidistribution transfer for `randShiftPoly`**: if `upperPrimeJetFun d a` on
`upperPrimeSlice d → Bool` is `η`-close to uniform on `(ZMod q) × (ZMod q)`, then for every
`(x₁, x₂) : ZMod q × ZMod q`, the probability that `(R(a), R'(a)) = (x₁, x₂)` in `ZMod q` is
`η`-close to `1 / q^2`. -/
theorem abs_toReal_multMeasure_randShiftPoly_jet_sub_lt
    (X : SampleSpace → ℕ → ℤ) [IsRandomMultSeq X]
    (q : ℕ) [NeZero q] (d : ℕ) (a : ZMod q) {η : ℝ}
    (hY : ∀ z : ZMod q × ZMod q,
      |((Finset.univ.filter fun ε : upperPrimeSlice d → Bool ↦
          upperPrimeJetFun d a ε = z).card : ℝ) / (2 : ℝ) ^ (upperPrimeSlice d).card -
        (1 / ((q : ℝ) ^ 2))| < η)
    (x₁ x₂ : ZMod q) :
    |(multMeasure {ω : SampleSpace |
        (Polynomial.map (Int.castRingHom (ZMod q)) (randShiftPoly X d ω)).eval a = x₁ ∧
        (Polynomial.map (Int.castRingHom (ZMod q))
          (randShiftPoly X d ω)).derivative.eval a = x₂}).toReal -
      (1 / ((q : ℝ) ^ 2))| < η := by
  have hcard : (Fintype.card (ZMod q × ZMod q) : ℝ) = (q : ℝ) ^ 2 := by
    simp [sq]
  have hinv : (1 / (Fintype.card (ZMod q × ZMod q) : ℝ)) = 1 / ((q : ℝ) ^ 2) := by
    rw [hcard]
  have hset :
      {ω : SampleSpace |
        (Polynomial.map (Int.castRingHom (ZMod q)) (randShiftPoly X d ω)).eval a = x₁ ∧
        (Polynomial.map (Int.castRingHom (ZMod q))
          (randShiftPoly X d ω)).derivative.eval a = x₂} =
      {ω : SampleSpace |
        upperPrimeJetFun d a (fun p ↦ ω p.1) + lowerPrimeJet X d a ω = (x₁, x₂)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ← Prod.mk_inj]
    rw [eval_and_derivative_randShiftPoly_eq X d a ω, upperPrimeJet_eq_upperPrimeJetFun]
  rw [hset, ← hinv]
  exact abs_toReal_multMeasure_add_eq_sub_lt_of_fiber_card
    (upperPrimeSlice d) (upperPrimeJetFun d a) (lowerPrimeJet X d a)
    (measurableSet_preimage_lowerPrimeJet_singleton X d a)
    (lowerPrimeJet_mask X d a)
    (fun z ↦ hinv.symm ▸ hY z)
    (x₁, x₂)

/-- **Pointwise value upper bound for `randShiftPoly`**: if for every `z : ZMod q`, at most
fraction `B` of assignments `ε : upperPrimeSlice d → Bool` satisfy `(upperPrimeJetFun d a ε).1 = z`,
then for every `x : ZMod q`, the probability that `R(a) = x` in `ZMod q` is at most `B`. -/
theorem toReal_multMeasure_randShiftPoly_eval_le
    (X : SampleSpace → ℕ → ℤ) [IsRandomMultSeq X]
    (q : ℕ) (d : ℕ) (a : ZMod q) {B : ℝ}
    (hY : ∀ z : ZMod q,
      ((Finset.univ.filter fun ε : upperPrimeSlice d → Bool ↦
          (upperPrimeJetFun d a ε).1 = z).card : ℝ) /
        (2 : ℝ) ^ (upperPrimeSlice d).card ≤ B)
    (x : ZMod q) :
    (multMeasure {ω : SampleSpace |
        (Polynomial.map (Int.castRingHom (ZMod q))
          (randShiftPoly X d ω)).eval a = x}).toReal ≤ B := by
  have hset :
      {ω : SampleSpace |
        (Polynomial.map (Int.castRingHom (ZMod q))
          (randShiftPoly X d ω)).eval a = x} =
      {ω : SampleSpace |
        x - (upperPrimeJetFun d a (fun p ↦ ω p.1)).1 = (lowerPrimeJet X d a ω).1} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [eval_randShiftPoly_eq X d a ω, upperPrimeJet_eq_upperPrimeJetFun, eq_comm]
    exact (sub_eq_iff_eq_add' (a := x) (b := (upperPrimeJetFun d a fun p ↦ ω p.1).1)
      (c := (lowerPrimeJet X d a ω).1)).symm
  rw [hset]
  refine toReal_multMeasure_eq_le_of_fiber_card_le
    (upperPrimeSlice d)
    (fun ε ↦ x - (upperPrimeJetFun d a ε).1)
    (fun ω ↦ (lowerPrimeJet X d a ω).1)
    (measurableSet_preimage_fst_lowerPrimeJet_singleton X d a)
    (fun ω ↦ congrArg Prod.fst (lowerPrimeJet_mask X d a ω))
    (fun z ↦ ?_)
  have hfilt :
      (Finset.univ.filter fun ε : upperPrimeSlice d → Bool ↦
        x - (upperPrimeJetFun d a ε).1 = z) =
      (Finset.univ.filter fun ε : upperPrimeSlice d → Bool ↦
        (upperPrimeJetFun d a ε).1 = x - z) := by
    ext ε
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [sub_eq_iff_eq_add, add_comm, eq_comm]
    exact (eq_sub_iff_add_eq (a := (upperPrimeJetFun d a ε).1) (b := x) (c := z)).symm
  rw [hfilt]
  exact hY (x - z)

end PrimeSliceAndConditioning

/-! ### Benchmark Witnesses -/

section Witnesses

/-- The two models `multCoeff` and `sqfreeMultCoeff` both satisfy `IsRandomMultSeq` yet differ
at `n = 4 = 2^2`: for the all-`true` sample, `multCoeff` takes value `1` while `sqfreeMultCoeff`
vanishes. -/
theorem multCoeff_ne_sqfreeMultCoeff_at_four :
    multCoeff (fun _ ↦ true) 4 = 1 ∧ sqfreeMultCoeff (fun _ ↦ true) 4 = 0 := by
  have h4_eq : (4 : ℕ) = 2 * 2 := by norm_num
  have hmult : multCoeff (fun _ ↦ true) 4 = 1 := by
    rw [h4_eq, multCoeff_mul, multCoeff_prime _ Nat.prime_two]
    simp
  have hnot_sq : ¬ Squarefree (4 : ℕ) := by
    intro h
    have hu : IsUnit (2 : ℕ) := h 2 (by norm_num)
    exact (by decide : ¬ IsUnit (2 : ℕ)) hu
  exact ⟨hmult, sqfreeMultCoeff_of_not_squarefree hnot_sq⟩

/-- Concrete benchmark check at `d = 2`: `upperPrimeSlice 2 = {2}` and the single-coordinate
cylinder `{ω | ω 2 = true}` has `multMeasure` equal to `1 / 2`. -/
theorem upperPrimeSlice_two_and_measure_witness :
    upperPrimeSlice 2 = {2} ∧
      (multMeasure {ω : SampleSpace | ω 2 = true}).toReal = 1 / 2 := by
  refine ⟨by decide, ?_⟩
  simpa using toReal_multMeasure_cylinder_eq {2} (fun _ ↦ true)

end Witnesses

end Papers.arxiv_2511_04240

end
