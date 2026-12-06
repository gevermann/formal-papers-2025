module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vsevolod Lev, Máté Matolcsi, Péter Pál Pach,
   Dániel Varga, "On the density of Kravitz sets", arXiv:2510.16522,
   https://arxiv.org/abs/2510.16522. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16522.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Programming Proof of the 2/7 Density Bound

This module formalizes Section 2 and the Appendix (`LP_appendix.tex`) of
*On the density of Kravitz sets* (`arXiv:2510.16522`):

1. **Atomic densities and aggregate functionals**: Given any finite witness tuple
   `x : Fin m → ZMod n` and subset `A ⊆ ZMod n`, we define signed translates `signedSet A x b`,
   atomic counts `atomicCount`, atomic densities `atomicDensity`, and aggregate functionals
   `aggregateCount` and `aggregateDensity`, verifying constraints `(1)`–`(5)`
   (`sum_atomicDensity_eq_one`, `atomicDensity_nonneg`, `aggregateDensity_singleton_eq_density`,
   `atomicCount_eq_zero_of_notMem`, `aggregateCount_eq_of_translate`).
2. **Appendix LP witness and dual certificate**: Using the 8-element witness set
   `X = {0, 2, 3, 4, 7, 8, 9, 10}`, we enumerate all 53 nontrivial atomic sign vectors `validAtom`,
   record the 22 subset congruences `congrSpecs` and dual witness `dualWitness` from
   `LP_appendix.tex`, verify `y^T C - 7 e + 2 · 1 ≥ 0` on all 53 columns, and prove
   `7 * |A| ≤ 2 * n` (`appendix_card_le`, `appendix_density_le`) whenever `6 ∉ A + A - 2A` in
   `ZMod n` (`n ≥ 1`, in particular whenever `Nat.Coprime n 6`).
3. **Theorem 1 and composite-modulus generalization**: We deduce
   `kravitzSumset_eq_univ_of_coprime_six` (`A + A - 2A = ZMod n` whenever `Nat.Coprime n 6`
   and `|A| > (2/7) n`), `main_lp` (`A + A - 2A = ZMod p` for prime `p > 3` with
   `|A| > (2/7) p`), `maxAvoidCard_le_two_sevenths`, `asymptoticAvoidDensity_le_two_sevenths`
   (`m_{1,1,2} ≤ 2/7`), and `not_pontiverosConjecture_of_main`.

## Main declarations

- `Papers.arxiv_2510_16522.signedSet`
- `Papers.arxiv_2510_16522.atomicCount`
- `Papers.arxiv_2510_16522.atomicDensity`
- `Papers.arxiv_2510_16522.aggregateCount`
- `Papers.arxiv_2510_16522.aggregateDensity`
- `Papers.arxiv_2510_16522.sum_atomicDensity_eq_one`
- `Papers.arxiv_2510_16522.aggregateDensity_singleton_eq_density`
- `Papers.arxiv_2510_16522.aggregateDensity_eq_density_inter`
- `Papers.arxiv_2510_16522.atomicCount_eq_zero_of_notMem`
- `Papers.arxiv_2510_16522.aggregateCount_eq_of_translate`
- `Papers.arxiv_2510_16522.appendix_card_le`
- `Papers.arxiv_2510_16522.appendix_density_le`
- `Papers.arxiv_2510_16522.unit_mem_kravitzSumset_of_coprime_six`
- `Papers.arxiv_2510_16522.kravitzSumset_eq_univ_of_coprime_six`
- `Papers.arxiv_2510_16522.kravitzSumset_eq_univ_of_coprime_six_real`
- `Papers.arxiv_2510_16522.main_lp`
- `Papers.arxiv_2510_16522.asymptoticAvoidDensity_le_two_sevenths`
- `Papers.arxiv_2510_16522.not_pontiverosConjecture_of_main`

## Source correspondence

- `main.tex:233-266` (Section 2, Eqs. (1)–(6)):
  `signedSet`, `atomicCount`, `atomicDensity`, `aggregateCount`, `aggregateDensity`,
  `sum_atomicDensity_eq_one`, `atomicDensity_nonneg`, `aggregateDensity_singleton_eq_density`,
  `aggregateDensity_eq_density_inter`, `atomicCount_eq_zero_of_notMem`,
  `aggregateCount_eq_of_translate`
- `main.tex:276-280`, `main.tex:374-409`, `LP_appendix.tex`: `witnessTuple`, `validAtomMasks`,
  `validAtom`, `congrSpecs`, `congrRow`, `dualWitness`, `appendix_card_le`,
  `appendix_density_le`, `unit_mem_kravitzSumset_of_coprime_six`,
  `kravitzSumset_eq_univ_of_coprime_six`, `kravitzSumset_eq_univ_of_coprime_six_real`
- `main.tex:179-181`: `main_lp`, `main_lp_real`,
  `maxAvoidCard_le_two_sevenths`, `asymptoticAvoidDensity_le_two_sevenths`,
  `not_pontiverosConjecture_of_main`

## Formalization Notes

None.
-/

public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_2510_16522

/-! ### 1. Atomic Densities and Aggregate Functionals -/

section AtomicDensities

/-- Signed translate `(A - x)^b` in `ZMod n`, where `true` denotes `A - x` and `false` denotes
`ZMod n \ (A - x)`. -/
@[expose, nolint defsWithUnderscore]
def signedSet {n : ℕ} [NeZero n] (A : Finset (ZMod n)) (x : ZMod n) (b : Bool) :
    Finset (ZMod n) :=
  if b then (-x) +ᵥ A else Finset.univ \ ((-x) +ᵥ A)

/-- Definitional unfolding of `signedSet`. -/
theorem signedSet_def {n : ℕ} [NeZero n] (A : Finset (ZMod n)) (x : ZMod n) (b : Bool) :
    signedSet A x b = if b then (-x) +ᵥ A else Finset.univ \ ((-x) +ᵥ A) :=
  rfl

@[simp]
theorem signedSet_true {n : ℕ} [NeZero n] (A : Finset (ZMod n)) (x : ZMod n) :
    signedSet A x true = (-x) +ᵥ A :=
  rfl

@[simp]
theorem signedSet_false {n : ℕ} [NeZero n] (A : Finset (ZMod n)) (x : ZMod n) :
    signedSet A x false = Finset.univ \ ((-x) +ᵥ A) :=
  rfl

@[simp]
theorem mem_signedSet {n : ℕ} [NeZero n] {A : Finset (ZMod n)} {x y : ZMod n} {b : Bool} :
    y ∈ signedSet A x b ↔ decide (y + x ∈ A) = b := by
  have hvadd : y ∈ (-x) +ᵥ A ↔ y + x ∈ A := by
    simp only [Finset.mem_vadd_finset, vadd_eq_add]
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa [add_comm, add_left_comm, add_assoc] using ha
    · intro hy
      refine ⟨y + x, hy, ?_⟩
      ring
  cases b
  · simp [signedSet_false, hvadd]
  · simp [signedSet_true, hvadd]

/-- The signature vector `ε(y) ∈ {true, false}^m` induced by `y ∈ ZMod n` via
`y + x i ∈ A`. -/
@[expose, nolint defsWithUnderscore]
def signatureOf {n m : ℕ} (A : Finset (ZMod n)) (x : Fin m → ZMod n) (y : ZMod n) :
    Fin m → Bool :=
  fun i ↦ decide (y + x i ∈ A)

/-- Definitional unfolding of `signatureOf`. -/
theorem signatureOf_def {n m : ℕ} (A : Finset (ZMod n)) (x : Fin m → ZMod n) (y : ZMod n) :
    signatureOf A x y = fun i ↦ decide (y + x i ∈ A) :=
  rfl

@[simp]
theorem signatureOf_apply {n m : ℕ} (A : Finset (ZMod n)) (x : Fin m → ZMod n) (y : ZMod n)
    (i : Fin m) : signatureOf A x y i = decide (y + x i ∈ A) :=
  rfl

/-- Number of elements `y ∈ ZMod n` matching the atomic sign pattern `ε` on `x`. -/
@[expose, nolint defsWithUnderscore]
def atomicCount {n m : ℕ} [NeZero n] (A : Finset (ZMod n)) (x : Fin m → ZMod n)
    (ε : Fin m → Bool) : ℕ :=
  #(Finset.univ.filter fun y : ZMod n ↦ signatureOf A x y = ε)

/-- Definitional unfolding of `atomicCount`. -/
theorem atomicCount_def {n m : ℕ} [NeZero n] (A : Finset (ZMod n)) (x : Fin m → ZMod n)
    (ε : Fin m → Bool) :
    atomicCount A x ε = #(Finset.univ.filter fun y : ZMod n ↦ signatureOf A x y = ε) :=
  rfl

theorem atomicCount_eq_card_inter {n m : ℕ} [NeZero n] (A : Finset (ZMod n))
    (x : Fin m → ZMod n) (ε : Fin m → Bool) :
    atomicCount A x ε =
      #(Finset.univ.filter fun y : ZMod n ↦ ∀ i, y ∈ signedSet A (x i) (ε i)) := by
  rw [atomicCount_def]
  congr 1
  ext y
  simp [funext_iff, mem_signedSet, signatureOf_apply]

/-- Atomic density `a_X(ε) = |⋂_i (A - x_i)^{ε_i}| / n` in `ZMod n`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def atomicDensity {n m : ℕ} [NeZero n] (A : Finset (ZMod n))
    (x : Fin m → ZMod n) (ε : Fin m → Bool) : ℝ :=
  (atomicCount A x ε : ℝ) / n

/-- Definitional unfolding of `atomicDensity`. -/
theorem atomicDensity_def {n m : ℕ} [NeZero n] (A : Finset (ZMod n)) (x : Fin m → ZMod n)
    (ε : Fin m → Bool) :
    atomicDensity A x ε = (atomicCount A x ε : ℝ) / n :=
  rfl

theorem atomicDensity_nonneg {n m : ℕ} [NeZero n] (A : Finset (ZMod n)) (x : Fin m → ZMod n)
    (ε : Fin m → Bool) :
    0 ≤ atomicDensity A x ε := by
  rw [atomicDensity_def]
  positivity

/-- Aggregate atomic count `∑_{ε|_I = true} atomicCount A x ε`. -/
@[expose, nolint defsWithUnderscore]
def aggregateCount {n m : ℕ} [NeZero n] (A : Finset (ZMod n)) (x : Fin m → ZMod n)
    (I : Finset (Fin m)) : ℕ :=
  ∑ ε ∈ (Finset.univ.filter fun ε : Fin m → Bool ↦ ∀ i ∈ I, ε i = true), atomicCount A x ε

/-- Definitional unfolding of `aggregateCount`. -/
theorem aggregateCount_def {n m : ℕ} [NeZero n] (A : Finset (ZMod n)) (x : Fin m → ZMod n)
    (I : Finset (Fin m)) :
    aggregateCount A x I =
      ∑ ε ∈ (Finset.univ.filter fun ε : Fin m → Bool ↦ ∀ i ∈ I, ε i = true),
        atomicCount A x ε :=
  rfl

/-- Aggregate density functional `\overline{a}_X(I)` in `ZMod n`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def aggregateDensity {n m : ℕ} [NeZero n] (A : Finset (ZMod n))
    (x : Fin m → ZMod n) (I : Finset (Fin m)) : ℝ :=
  ∑ ε ∈ (Finset.univ.filter fun ε : Fin m → Bool ↦ ∀ i ∈ I, ε i = true), atomicDensity A x ε

/-- Definitional unfolding of `aggregateDensity`. -/
theorem aggregateDensity_def {n m : ℕ} [NeZero n] (A : Finset (ZMod n)) (x : Fin m → ZMod n)
    (I : Finset (Fin m)) :
    aggregateDensity A x I =
      ∑ ε ∈ (Finset.univ.filter fun ε : Fin m → Bool ↦ ∀ i ∈ I, ε i = true),
        atomicDensity A x ε :=
  rfl

theorem aggregateDensity_eq_aggregateCount_div {n m : ℕ} [NeZero n] (A : Finset (ZMod n))
    (x : Fin m → ZMod n) (I : Finset (Fin m)) :
    aggregateDensity A x I = (aggregateCount A x I : ℝ) / n := by
  rw [aggregateDensity_def, aggregateCount_def]
  push_cast
  rw [Finset.sum_div]
  rfl

/-- Total atomic count equals `n`: `∑ ε, atomicCount A x ε = n`. -/
theorem sum_atomicCount_eq_card {n m : ℕ} [NeZero n] (A : Finset (ZMod n))
    (x : Fin m → ZMod n) :
    ∑ ε : Fin m → Bool, atomicCount A x ε = n := by
  classical
  have hpart := Finset.card_eq_sum_card_fiberwise (f := signatureOf A x)
    (s := (Finset.univ : Finset (ZMod n))) (t := (Finset.univ : Finset (Fin m → Bool)))
    (fun y _ ↦ Finset.mem_univ _)
  calc
    ∑ ε : Fin m → Bool, atomicCount A x ε
        = ∑ ε : Fin m → Bool, #((Finset.univ : Finset (ZMod n)).filter
            fun y : ZMod n ↦ signatureOf A x y = ε) := by
          refine Finset.sum_congr rfl fun ε _ ↦ ?_
          rw [atomicCount_def]
    _ = #(Finset.univ : Finset (ZMod n)) := hpart.symm
    _ = n := by rw [Finset.card_univ, ZMod.card]

/-- Constraint `(e:C1)`: `∑ ε, a_X(ε) = 1`. -/
theorem sum_atomicDensity_eq_one {n m : ℕ} [NeZero n] (A : Finset (ZMod n))
    (x : Fin m → ZMod n) :
    ∑ ε : Fin m → Bool, atomicDensity A x ε = 1 := by
  simp_rw [atomicDensity_def, ← Finset.sum_div]
  have hsum : (∑ ε : Fin m → Bool, (atomicCount A x ε : ℝ)) = n := by
    exact_mod_cast sum_atomicCount_eq_card A x
  rw [hsum, div_self (Nat.cast_ne_zero.mpr (NeZero.ne n))]

/-- Aggregate count equals the cardinality of `⋂_{i ∈ I} (A - x_i)`. -/
theorem aggregateCount_eq_card_filter {n m : ℕ} [NeZero n] (A : Finset (ZMod n))
    (x : Fin m → ZMod n) (I : Finset (Fin m)) :
    aggregateCount A x I =
      #(Finset.univ.filter fun y : ZMod n ↦ ∀ i ∈ I, y + x i ∈ A) := by
  classical
  let S : Finset (ZMod n) := Finset.univ.filter fun y : ZMod n ↦ ∀ i ∈ I, y + x i ∈ A
  let T : Finset (Fin m → Bool) :=
    Finset.univ.filter fun ε : Fin m → Bool ↦ ∀ i ∈ I, ε i = true
  have hmap : ∀ y ∈ S, signatureOf A x y ∈ T := by
    intro y hy
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, signatureOf_apply] at hy ⊢
    intro i hi
    exact decide_eq_true (hy i hi)
  have hpart := Finset.card_eq_sum_card_fiberwise (f := signatureOf A x)
    (s := S) (t := T) hmap
  rw [hpart, aggregateCount_def]
  refine Finset.sum_congr rfl fun ε hε ↦ ?_
  rw [atomicCount_def]
  congr 1
  ext y
  simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hε ⊢
  constructor
  · intro hyε
    refine ⟨fun i hi ↦ ?_, hyε⟩
    have hdec : decide (y + x i ∈ A) = true := by
      rw [← signatureOf_apply A x y i, hyε]
      exact hε i hi
    exact of_decide_eq_true hdec
  · rintro ⟨_, hyε⟩
    exact hyε

/-- `aggregateCount A x {j} = |A|`. -/
theorem aggregateCount_singleton {n m : ℕ} [NeZero n] (A : Finset (ZMod n))
    (x : Fin m → ZMod n) (j : Fin m) :
    aggregateCount A x {j} = #A := by
  rw [aggregateCount_eq_card_filter]
  have heq : (Finset.univ.filter fun y : ZMod n ↦ ∀ i ∈ ({j} : Finset (Fin m)), y + x i ∈ A) =
      (-x j) +ᵥ A := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, forall_eq, true_and,
      Finset.mem_vadd_finset, vadd_eq_add]
    constructor
    · intro hy
      exact ⟨y + x j, hy, by ring⟩
    · rintro ⟨a, ha, rfl⟩
      simpa [add_comm, add_left_comm, add_assoc] using ha
  rw [heq, Finset.card_vadd_finset]

/-- Constraint `(e:C3)`: `\overline{a}_X({j}) = δ(A)`. -/
theorem aggregateDensity_singleton_eq_density {n m : ℕ} [NeZero n] (A : Finset (ZMod n))
    (x : Fin m → ZMod n) (j : Fin m) :
    aggregateDensity A x {j} = density A := by
  rw [aggregateDensity_eq_aggregateCount_div, aggregateCount_singleton, density_def]

/-- Aggregate density equals the density of `⋂_{i ∈ I} (A - x_i)` (`main.tex:241`). -/
theorem aggregateDensity_eq_density_inter {n m : ℕ} [NeZero n] (A : Finset (ZMod n))
    (x : Fin m → ZMod n) (I : Finset (Fin m)) :
    aggregateDensity A x I =
      density (Finset.univ.filter fun y : ZMod n ↦ ∀ i ∈ I, y ∈ (-x i) +ᵥ A) := by
  rw [aggregateDensity_eq_aggregateCount_div, aggregateCount_eq_card_filter, density_def]
  have hfilter : (Finset.univ.filter fun y : ZMod n ↦ ∀ i ∈ I, y + x i ∈ A) =
      Finset.univ.filter fun y : ZMod n ↦ ∀ i ∈ I, y ∈ (-x i) +ᵥ A := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine forall₂_congr fun i _ ↦ ?_
    simpa [signedSet_true] using (mem_signedSet (A := A) (x := x i) (y := y) (b := true)).symm
  rw [hfilter]

/-- Constraint `(e:C4)`: if `d ∉ A + A - 2A` and `x i + x j - 2 * x k = d` with
`ε i = ε j = ε k = true`, then `atomicCount A x ε = 0`. -/
theorem atomicCount_eq_zero_of_notMem {n m : ℕ} [NeZero n] {A : Finset (ZMod n)}
    {x : Fin m → ZMod n} {d : ZMod n} (hd : d ∉ kravitzSumset A)
    {ε : Fin m → Bool} {i j k : Fin m} (heq : x i + x j - 2 * x k = d)
    (hi : ε i = true) (hj : ε j = true) (hk : ε k = true) :
    atomicCount A x ε = 0 := by
  rw [atomicCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y _ hsig
  have hsi : y + x i ∈ A :=
    of_decide_eq_true (by simpa [signatureOf_apply, hi] using congrFun hsig i)
  have hsj : y + x j ∈ A :=
    of_decide_eq_true (by simpa [signatureOf_apply, hj] using congrFun hsig j)
  have hsk : y + x k ∈ A :=
    of_decide_eq_true (by simpa [signatureOf_apply, hk] using congrFun hsig k)
  apply hd
  rw [mem_kravitzSumset]
  refine ⟨y + x i, hsi, y + x j, hsj, y + x k, hsk, ?_⟩
  linear_combination heq

theorem atomicDensity_eq_zero_of_notMem {n m : ℕ} [NeZero n] {A : Finset (ZMod n)}
    {x : Fin m → ZMod n} {d : ZMod n} (hd : d ∉ kravitzSumset A)
    {ε : Fin m → Bool} {i j k : Fin m} (heq : x i + x j - 2 * x k = d)
    (hi : ε i = true) (hj : ε j = true) (hk : ε k = true) :
    atomicDensity A x ε = 0 := by
  rw [atomicDensity_def, atomicCount_eq_zero_of_notMem hd heq hi hj hk]
  simp

/-- Constraint `(e:C5)`: translation invariance of aggregate counts under
`I.image x = t +ᵥ J.image x`. -/
theorem aggregateCount_eq_of_translate {n m : ℕ} [NeZero n] (A : Finset (ZMod n))
    (x : Fin m → ZMod n) {I J : Finset (Fin m)} (t : ZMod n)
    (ht : I.image x = t +ᵥ J.image x) :
    aggregateCount A x I = aggregateCount A x J := by
  rw [aggregateCount_eq_card_filter, aggregateCount_eq_card_filter]
  let S₁ : Finset (ZMod n) := Finset.univ.filter fun y : ZMod n ↦ ∀ i ∈ I, y + x i ∈ A
  let S₂ : Finset (ZMod n) := Finset.univ.filter fun y : ZMod n ↦ ∀ j ∈ J, y + x j ∈ A
  change #S₁ = #S₂
  have hshift : S₂ = t +ᵥ S₁ := by
    ext z
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_vadd_finset,
      vadd_eq_add]
    constructor
    · intro hz
      refine ⟨z - t, fun i hi ↦ ?_, by ring⟩
      have hmem : x i ∈ I.image x := Finset.mem_image_of_mem x hi
      rw [ht, Finset.mem_vadd_finset] at hmem
      simp only [vadd_eq_add] at hmem
      rcases hmem with ⟨u, hu, hux⟩
      rw [Finset.mem_image] at hu
      rcases hu with ⟨j, hj, rfl⟩
      have hzx : (z - t) + x i = z + x j := by linear_combination -hux
      rw [hzx]
      exact hz j hj
    · rintro ⟨y, hy, rfl⟩ j hj
      have hmem : t + x j ∈ t +ᵥ J.image x :=
        Finset.vadd_mem_vadd_finset (Finset.mem_image_of_mem x hj)
      rw [← ht, Finset.mem_image] at hmem
      rcases hmem with ⟨i, hi, hxi⟩
      have hsum : (t + y) + x j = y + x i := by linear_combination -hxi
      rw [hsum]
      exact hy i hi
  rw [hshift, Finset.card_vadd_finset]

theorem aggregateDensity_eq_of_translate {n m : ℕ} [NeZero n] (A : Finset (ZMod n))
    (x : Fin m → ZMod n) {I J : Finset (Fin m)} (t : ZMod n)
    (ht : I.image x = t +ᵥ J.image x) :
    aggregateDensity A x I = aggregateDensity A x J := by
  rw [aggregateDensity_eq_aggregateCount_div, aggregateDensity_eq_aggregateCount_div,
    aggregateCount_eq_of_translate A x t ht]

end AtomicDensities

/-! ### 2. Appendix LP Witness Set `X = {0, 2, 3, 4, 7, 8, 9, 10}` and Dual Certificate -/

section AppendixLP

/-- The 8-element integer witness set `{0, 2, 3, 4, 7, 8, 9, 10}` from Section 2 and Appendix. -/
@[expose, nolint defsWithUnderscore] def witnessTuple (i : Fin 8) : ℤ :=
  match i.val with
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 7
  | 5 => 8
  | 6 => 9
  | _ => 10

/-- List of bitmasks for the 53 nontrivial atomic columns of matrix `T` in `LP_appendix.tex`. -/
@[expose, nolint defsWithUnderscore] def validAtomMaskList : List ℕ :=
  [0, 128, 64, 192, 32, 160, 96, 224, 16, 80, 48, 112, 8, 72, 40, 104, 4, 132, 36, 164, 20, 52,
   12, 2, 130, 66, 194, 18, 82, 10, 74, 6, 14, 1, 129, 65, 193, 33, 161, 97, 225, 17, 81, 49,
   113, 9, 73, 41, 105, 3, 67, 19, 83]

/-- Bitmasks for the 53 nontrivial atomic columns of matrix `T` in `LP_appendix.tex`. -/
@[expose, nolint defsWithUnderscore] def validAtomMasks (col : Fin 53) : ℕ :=
  validAtomMaskList.getD col.val 0

/-- The `col`-th nontrivial atomic sign vector `Fin 8 → Bool` from `LP_appendix.tex`. -/
@[expose, nolint defsWithUnderscore] def validAtom (col : Fin 53) (i : Fin 8) : Bool :=
  (validAtomMasks col).testBit i.val

/-- Predicate stating that `ε : Fin 8 → Bool` avoids all triples `(i, j, k)` with
`witnessTuple i + witnessTuple j - 2 * witnessTuple k = 6`. -/
@[expose, nolint defsWithUnderscore] def IsValidAtom6 (ε : Fin 8 → Bool) : Prop :=
  ∀ i j k : Fin 8, witnessTuple i + witnessTuple j - 2 * witnessTuple k = 6 →
    ¬(ε i = true ∧ ε j = true ∧ ε k = true)

/-- The 22 subset congruences `(LHS, RHS, t)` from `LP_appendix.tex`, where `LHS = RHS + t`. -/
@[expose, nolint defsWithUnderscore]
def congrSpecList : List (List (Fin 8) × List (Fin 8) × ℤ) :=
  [([7], [6], 1), ([7], [5], 2), ([7], [4], 3), ([7], [3], 6), ([7], [2], 7), ([7], [1], 8),
   ([7], [0], 10), ([6, 7], [5, 6], 1), ([6, 7], [4, 5], 2), ([6, 7], [2, 3], 6),
   ([6, 7], [1, 2], 7), ([5, 7], [4, 6], 1), ([5, 7], [1, 3], 6), ([5, 7], [0, 1], 8),
   ([5, 6, 7], [4, 5, 6], 1), ([5, 6, 7], [1, 2, 3], 6), ([3, 6], [2, 5], 1),
   ([3, 5], [2, 4], 1), ([3, 5, 6], [2, 4, 5], 1), ([2, 7], [1, 6], 1),
   ([2, 5, 7], [1, 4, 6], 1), ([1, 3, 6], [0, 1, 4], 2)]

/-- Indexed access to the 22 subset congruences `(LHS, RHS, t)` from `LP_appendix.tex`. -/
@[expose, nolint defsWithUnderscore]
def congrSpecs (r : Fin 22) : List (Fin 8) × List (Fin 8) × ℤ :=
  congrSpecList.getD r.val ([], [], 0)

/-- Row `r`, column `col` of the congruence matrix `C` in `LP_appendix.tex`. -/
@[expose, nolint defsWithUnderscore] def congrRow (r : Fin 22) (col : Fin 53) : ℤ :=
  let (L, R, _) := congrSpecs r
  (if ∀ i ∈ L, validAtom col i = true then 1 else 0) -
    (if ∀ j ∈ R, validAtom col j = true then 1 else 0)

/-- List of the 22 integer dual witness entries from `LP_appendix.tex`. -/
@[expose, nolint defsWithUnderscore] def dualWitnessList : List ℤ :=
  [2, 2, 2, 2, -2, -1, -7, -3, -2, 2, 5, -2, 1, 3, 2, -5, 2, 2, -3, -2, 2, -2]

/-- The integer dual witness vector `y` from `LP_appendix.tex`. -/
@[expose, nolint defsWithUnderscore] def dualWitness (r : Fin 22) : ℤ :=
  dualWitnessList.getD r.val 0

private def badTriples6 : List (Fin 8 × Fin 8 × Fin 8) :=
  [(0, 7, 1), (1, 3, 0), (1, 5, 1), (1, 7, 2), (2, 2, 0), (2, 4, 1), (2, 6, 2),
   (3, 5, 2), (3, 7, 3), (4, 4, 3), (7, 7, 4)]

private lemma badTriples6_valid :
    badTriples6.all (fun t ↦
      decide (witnessTuple t.1 + witnessTuple t.2.1 - 2 * witnessTuple t.2.2 = 6)) = true := by
  decide

private lemma badTriples6_mem_valid {t : Fin 8 × Fin 8 × Fin 8} (ht : t ∈ badTriples6) :
    witnessTuple t.1 + witnessTuple t.2.1 - 2 * witnessTuple t.2.2 = 6 := by
  have h := List.all_eq_true.mp badTriples6_valid t ht
  exact of_decide_eq_true h

private def checkKTriples (k : Fin 8) : Bool :=
  (List.finRange 8).all fun i ↦
    (List.finRange 8).all fun j ↦
      decide (witnessTuple i + witnessTuple j - 2 * witnessTuple k = 6) ==
        ((i, j, k) ∈ badTriples6 || (j, i, k) ∈ badTriples6)

private lemma checkKTriples_all :
    (List.finRange 8).all checkKTriples = true := by
  decide

private lemma triple_eq_six_iff (i j k : Fin 8) :
    witnessTuple i + witnessTuple j - 2 * witnessTuple k = 6 ↔
      (i, j, k) ∈ badTriples6 ∨ (j, i, k) ∈ badTriples6 := by
  have hk := List.all_eq_true.mp checkKTriples_all k (List.mem_finRange k)
  have hi := List.all_eq_true.mp hk i (List.mem_finRange i)
  have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
  have hbeq := eq_of_beq hj
  simpa using congrArg (· = true) hbeq

private lemma validAtom_bad_free :
    validAtomMaskList.all (fun m ↦
      badTriples6.all fun t ↦
        !(m.testBit t.1.val && m.testBit t.2.1.val && m.testBit t.2.2.val)) = true := by
  decide

private lemma getD_mem_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d ∈ l := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => simp [List.getD]
    | succ i =>
      simp only [List.getD_cons_succ]
      exact List.mem_cons_of_mem a (ih (Nat.succ_lt_succ_iff.mp hi))

private lemma validAtomMasks_mem (col : Fin 53) : validAtomMasks col ∈ validAtomMaskList :=
  getD_mem_of_lt validAtomMaskList 0 (by simp [validAtomMaskList])

private lemma validAtom_isValidAtom6 (col : Fin 53) : IsValidAtom6 (validAtom col) := by
  have hm := List.all_eq_true.mp validAtom_bad_free (validAtomMasks col) (validAtomMasks_mem col)
  have hbad : ∀ t ∈ badTriples6,
      ¬(validAtom col t.1 = true ∧ validAtom col t.2.1 = true ∧ validAtom col t.2.2 = true) := by
    intro t ht ⟨h1, h2, h3⟩
    have hchk := List.all_eq_true.mp hm t ht
    simp only [validAtom] at h1 h2 h3
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at hchk
    rcases hchk with (h | h) | h
    · exact absurd h1 (by simp [h])
    · exact absurd h2 (by simp [h])
    · exact absurd h3 (by simp [h])
  intro i j k hijk
  rcases (triple_eq_six_iff i j k).mp hijk with h | h
  · exact hbad (i, j, k) h
  · rintro ⟨hi, hj, hk⟩
    exact hbad (j, i, k) h ⟨hj, hi, hk⟩

private lemma validAtomMaskList_nodup : validAtomMaskList.Nodup := by
  decide

private lemma getD_injective_of_nodup {α : Type*} {l : List α} (hn : l.Nodup) (d : α)
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (heq : l.getD i d = l.getD j d) :
    i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a as ih =>
    rw [List.nodup_cons] at hn
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getD_cons_zero, List.getD_cons_succ] at heq
        have hmem := getD_mem_of_lt as d (Nat.succ_lt_succ_iff.mp hj)
        exact absurd (heq ▸ hmem) hn.1
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getD_cons_zero, List.getD_cons_succ] at heq
        have hmem := getD_mem_of_lt as d (Nat.succ_lt_succ_iff.mp hi)
        exact absurd (heq.symm ▸ hmem) hn.1
      | succ j =>
        simp only [List.getD_cons_succ] at heq
        congr 1
        exact ih hn.2 (Nat.succ_lt_succ_iff.mp hi) (Nat.succ_lt_succ_iff.mp hj) heq

private def maskFin : ∀ {k : ℕ}, (Fin k → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, ε => Nat.bit (ε 0) (maskFin fun i ↦ ε i.succ)

private lemma maskFin_lt {k : ℕ} (ε : Fin k → Bool) : maskFin ε < 2 ^ k := by
  induction k with
  | zero => simp [maskFin]
  | succ k ih =>
    rw [maskFin, Nat.bit_val, pow_succ']
    have hle := ih (fun i ↦ ε i.succ)
    cases ε 0 <;> simp <;> omega

private lemma testBit_maskFin {k : ℕ} (ε : Fin k → Bool) (i : Fin k) :
    (maskFin ε).testBit i.val = ε i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero => simp [maskFin]
    | succ j => simp [maskFin, Nat.testBit_bit_succ, ih]

private lemma maskFin_validAtom_aux :
    validAtomMaskList.all (fun m ↦
      maskFin (fun i : Fin 8 ↦ m.testBit i.val) == m) = true := by
  decide

private lemma maskFin_validAtom (col : Fin 53) :
    maskFin (validAtom col) = validAtomMasks col := by
  have h := List.all_eq_true.mp maskFin_validAtom_aux (validAtomMasks col)
    (validAtomMasks_mem col)
  change maskFin (fun i : Fin 8 ↦ (validAtomMasks col).testBit i.val) = validAtomMasks col
  exact eq_of_beq h

private lemma validAtom_injective : Function.Injective validAtom := by
  intro a b hab
  have hmasks : validAtomMasks a = validAtomMasks b := by
    rw [← maskFin_validAtom a, ← maskFin_validAtom b, hab]
  have hlen : validAtomMaskList.length = 53 := rfl
  exact Fin.ext (getD_injective_of_nodup validAtomMaskList_nodup 0
    (Nat.lt_of_lt_of_eq a.isLt hlen.symm) (Nat.lt_of_lt_of_eq b.isLt hlen.symm) hmasks)

private lemma congrSpecList_shift_valid :
    congrSpecList.all (fun s ↦
      s.1.length == s.2.1.length &&
        List.all (List.zip s.1 s.2.1) fun p ↦
          decide (witnessTuple p.1 = witnessTuple p.2 + s.2.2)) = true := by
  decide

private lemma congrSpecs_shift_valid (r : Fin 22) :
    let (L, R, t) := congrSpecs r
    L.length = R.length ∧
      List.Forall₂ (fun i j ↦ witnessTuple i = witnessTuple j + t) L R := by
  have hr := List.all_eq_true.mp congrSpecList_shift_valid (congrSpecs r)
    (getD_mem_of_lt congrSpecList ([], [], 0) (by simp [congrSpecList]))
  rcases hspec : congrSpecs r with ⟨L, R, t⟩
  rw [hspec] at hr
  dsimp only at hr ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at hr
  rcases hr with ⟨hlen, hzip⟩
  refine ⟨hlen, ?_⟩
  rw [List.forall₂_iff_zip]
  exact ⟨hlen, fun {a b} hab ↦ of_decide_eq_true (List.all_eq_true.mp hzip (a, b) hab)⟩

private def congrRowOfMask (spec : List (Fin 8) × List (Fin 8) × ℤ) (m : ℕ) : ℤ :=
  (if spec.1.all (fun i ↦ m.testBit i.val) then 1 else 0) -
    (if spec.2.1.all (fun j ↦ m.testBit j.val) then 1 else 0)

private def listDotCongr : List ℤ → List (List (Fin 8) × List (Fin 8) × ℤ) → ℕ → ℤ
  | y :: ys, s :: ss, m => y * congrRowOfMask s m + listDotCongr ys ss m
  | _, _, _ => 0

private lemma dualWitness_slack_all :
    validAtomMaskList.all (fun m ↦
      decide (0 ≤ listDotCongr dualWitnessList congrSpecList m -
        7 * (if m.testBit 0 then 1 else 0) + 2)) = true := by
  decide

private lemma listDotCongr_eq_sum :
    ∀ (k : ℕ) (ys : List ℤ) (ss : List (List (Fin 8) × List (Fin 8) × ℤ))
      (_hy : ys.length = k) (_hs : ss.length = k) (col : Fin 53),
      listDotCongr ys ss (validAtomMasks col) =
        ∑ r : Fin k, ys.getD r.val 0 *
          congrRowOfMask (ss.getD r.val ([], [], 0)) (validAtomMasks col) := by
  intro k
  induction k with
  | zero =>
    intro ys ss hy hs col
    cases ys <;> cases ss <;> simp at hy hs ⊢; rfl
  | succ k ih =>
    intro ys ss hy hs col
    cases ys with
    | nil => simp at hy
    | cons y ys =>
      cases ss with
      | nil => simp at hs
      | cons s ss =>
        rw [listDotCongr, Fin.sum_univ_succ]
        simp only [List.getD_cons_zero, Fin.val_zero, Fin.val_succ, List.getD_cons_succ]
        congr 1
        exact ih ys ss (Nat.succ.inj hy) (Nat.succ.inj hs) col

private lemma dualWitness_slack_nonneg (col : Fin 53) :
    0 ≤ (∑ r : Fin 22, dualWitness r * congrRow r col) -
      7 * (if validAtom col 0 = true then 1 else 0) + 2 := by
  have hall := List.all_eq_true.mp dualWitness_slack_all (validAtomMasks col)
    (validAtomMasks_mem col)
  have hineq := of_decide_eq_true hall
  have hdot := listDotCongr_eq_sum 22 dualWitnessList congrSpecList rfl rfl col
  have hrow : ∀ r : Fin 22,
      congrRow r col = congrRowOfMask (congrSpecs r) (validAtomMasks col) := by
    intro r
    rcases hspec : congrSpecs r with ⟨L, R, t⟩
    simp [congrRow, congrRowOfMask, hspec, validAtom, List.all_eq_true]
  have hbit0 : (validAtomMasks col).testBit 0 = validAtom col 0 := rfl
  rw [hdot] at hineq
  have heq : (∑ r : Fin 22, dualWitnessList.getD r.val 0 *
      congrRowOfMask (congrSpecList.getD r.val ([], [], 0)) (validAtomMasks col)) =
      ∑ r : Fin 22, dualWitness r * congrRow r col := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change dualWitness r * congrRowOfMask (congrSpecs r) (validAtomMasks col) =
      dualWitness r * congrRow r col
    rw [hrow r]
  rw [heq, hbit0] at hineq
  exact hineq

private def maskPattern (m : ℕ) : Fin 8 → Bool :=
  fun i ↦ m.testBit i.val

private def hasBadTriple (ε : Fin 8 → Bool) : Bool :=
  badTriples6.any fun t ↦ ε t.1 && ε t.2.1 && ε t.2.2

private lemma validMask_low :
    (List.range 128).all (fun m ↦
      hasBadTriple (maskPattern m) || validAtomMaskList.contains m) = true := by
  decide

private lemma validMask_high :
    (List.range 128).all (fun m ↦
      hasBadTriple (maskPattern (m + 128)) || validAtomMaskList.contains (m + 128)) = true := by
  decide

private lemma getD_mem_idxOf {α : Type*} (l : List α) (d x : α)
    (hx : x ∈ l) : ∃ i < l.length, l.getD i d = x := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨i, hi, heq⟩ := ih hx
      exact ⟨i + 1, Nat.succ_lt_succ hi, by simpa [List.getD_cons_succ] using heq⟩

private lemma exists_validAtom_of_isValidAtom6 {ε : Fin 8 → Bool} (h : IsValidAtom6 ε) :
    ∃ col : Fin 53, validAtom col = ε := by
  have hpat : maskPattern (maskFin ε) = ε := funext (testBit_maskFin ε)
  have hlt : maskFin ε < 256 := by simpa using maskFin_lt ε
  have hno : hasBadTriple ε = false := by
    rw [hasBadTriple, Bool.eq_false_iff]
    intro hany
    rw [List.any_eq_true] at hany
    rcases hany with ⟨t, ht, htriple⟩
    simp only [Bool.and_eq_true] at htriple
    exact h t.1 t.2.1 t.2.2 (badTriples6_mem_valid ht) ⟨htriple.1.1, htriple.1.2, htriple.2⟩
  have hvalid : hasBadTriple (maskPattern (maskFin ε)) = false := by rwa [hpat]
  have hmemList : maskFin ε ∈ validAtomMaskList := by
    by_cases hm : maskFin ε < 128
    · have hlow := List.all_eq_true.mp validMask_low (maskFin ε) (List.mem_range.mpr hm)
      simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hlow
      rw [hvalid] at hlow
      exact hlow.resolve_left (by decide)
    · have hm' : maskFin ε - 128 < 128 := by omega
      have hsub : maskFin ε - 128 + 128 = maskFin ε := by omega
      have hhigh := List.all_eq_true.mp validMask_high (maskFin ε - 128) (List.mem_range.mpr hm')
      rw [hsub] at hhigh
      simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hhigh
      rw [hvalid] at hhigh
      exact hhigh.resolve_left (by decide)
  obtain ⟨idx, hidx, hget⟩ := getD_mem_idxOf validAtomMaskList 0 (maskFin ε) hmemList
  have hlen : validAtomMaskList.length = 53 := rfl
  refine ⟨⟨idx, Nat.lt_of_lt_of_eq hidx hlen⟩, ?_⟩
  ext i
  change (validAtomMaskList.getD idx 0).testBit i.val = ε i
  rw [hget, testBit_maskFin]

private lemma lp_dual_identity (dual : Fin 22 → ℤ) (C : Fin 22 → Fin 53 → ℤ)
    (e c : Fin 53 → ℤ) :
    (∑ col : Fin 53, ((∑ r : Fin 22, dual r * C r col) - 7 * e col + 2) * c col) =
      (∑ r : Fin 22, dual r * ∑ col : Fin 53, C r col * c col) -
        7 * (∑ col : Fin 53, e col * c col) + 2 * (∑ col : Fin 53, c col) := by
  have hterm : ∀ col : Fin 53,
      ((∑ r : Fin 22, dual r * C r col) - 7 * e col + 2) * c col =
        (∑ r : Fin 22, dual r * (C r col * c col)) - 7 * (e col * c col) + 2 * c col := by
    intro col
    rw [add_mul, sub_mul, Finset.sum_mul, mul_assoc 7]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ mul_assoc _ _ _
  calc
    (∑ col : Fin 53, ((∑ r : Fin 22, dual r * C r col) - 7 * e col + 2) * c col)
        = ∑ col : Fin 53,
            ((∑ r : Fin 22, dual r * (C r col * c col)) - 7 * (e col * c col) + 2 * c col) :=
          Finset.sum_congr rfl fun col _ ↦ hterm col
    _ = (∑ col : Fin 53, ∑ r : Fin 22, dual r * (C r col * c col)) -
          (∑ col : Fin 53, 7 * (e col * c col)) + (∑ col : Fin 53, 2 * c col) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = (∑ r : Fin 22, dual r * ∑ col : Fin 53, C r col * c col) -
          7 * (∑ col : Fin 53, e col * c col) + 2 * (∑ col : Fin 53, c col) := by
          rw [Finset.sum_comm]
          simp_rw [Finset.mul_sum]

/-- **Appendix Theorem (`LP_appendix.tex`, `main.tex:280, 374`)**: for any `n ≥ 1` (`[NeZero n]`)
and any `A ⊆ ZMod n` such that `6 ∉ A + A - 2A`, we have `7 * |A| ≤ 2 * n`. -/
theorem appendix_card_le {n : ℕ} [NeZero n] {A : Finset (ZMod n)}
    (h6 : (6 : ZMod n) ∉ kravitzSumset A) :
    7 * #A ≤ 2 * n := by
  let x : Fin 8 → ZMod n := fun i ↦ (witnessTuple i : ZMod n)
  let c : Fin 53 → ℤ := fun col ↦ (atomicCount A x (validAtom col) : ℤ)
  have hc_nonneg : ∀ col : Fin 53, 0 ≤ c col := fun col ↦ Int.natCast_nonneg _
  have hzero_bad : ∀ ε : Fin 8 → Bool, ¬ IsValidAtom6 ε → atomicCount A x ε = 0 := by
    intro ε hbad
    rw [IsValidAtom6] at hbad
    push Not at hbad
    rcases hbad with ⟨i, j, k, hijk, hi, hj, hk⟩
    refine atomicCount_eq_zero_of_notMem h6 ?_ hi hj hk
    have hcast : ((witnessTuple i + witnessTuple j - 2 * witnessTuple k : ℤ) : ZMod n) =
        (6 : ZMod n) := by
      rw [hijk]
      norm_num
    simpa [x] using hcast
  classical
  have hsum_c : ∑ col : Fin 53, c col = (n : ℤ) := by
    have hnat : ∑ col : Fin 53, atomicCount A x (validAtom col) = n := by
      calc
        ∑ col : Fin 53, atomicCount A x (validAtom col)
            = ∑ ε ∈ (Finset.univ.filter fun ε : Fin 8 → Bool ↦ IsValidAtom6 ε),
                atomicCount A x ε := by
              refine Finset.sum_nbij' (fun col ↦ validAtom col)
                (fun ε ↦ if h : IsValidAtom6 ε then (exists_validAtom_of_isValidAtom6 h).choose
                  else 0)
                ?_ ?_ ?_ ?_ ?_
              · intro col _
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact validAtom_isValidAtom6 col
              · intro _ _
                exact Finset.mem_univ _
              · intro col _
                have hok := validAtom_isValidAtom6 col
                rw [dite_eq_left hok]
                exact validAtom_injective (exists_validAtom_of_isValidAtom6 hok).choose_spec
              · intro ε hε
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hε
                rw [dite_eq_left hε]
                exact (exists_validAtom_of_isValidAtom6 hε).choose_spec
              · intro _ _
                rfl
        _ = ∑ ε : Fin 8 → Bool, atomicCount A x ε := by
              refine Finset.sum_filter_of_ne fun ε _ hne ↦ ?_
              by_contra hbad
              exact hne (hzero_bad ε hbad)
        _ = n := sum_atomicCount_eq_card A x
    calc
      ∑ col : Fin 53, c col = ((∑ col : Fin 53, atomicCount A x (validAtom col) : ℕ) : ℤ) := by
        simp only [c, Nat.cast_sum]
      _ = (n : ℤ) := by rw [hnat]
  have hfilter_sum : ∀ (I : Finset (Fin 8)),
      (∑ col : Fin 53, (if ∀ i ∈ I, validAtom col i = true then 1 else 0) * c col) =
        (aggregateCount A x I : ℤ) := by
    intro I
    calc
      (∑ col : Fin 53, (if ∀ i ∈ I, validAtom col i = true then 1 else 0) * c col)
          = ∑ col ∈ (Finset.univ.filter fun col : Fin 53 ↦ ∀ i ∈ I, validAtom col i = true),
              (atomicCount A x (validAtom col) : ℤ) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun col _ ↦ ?_
            split_ifs <;> simp [c]
      _ = ∑ ε ∈ (Finset.univ.filter fun ε : Fin 8 → Bool ↦
              (∀ i ∈ I, ε i = true) ∧ IsValidAtom6 ε),
            (atomicCount A x ε : ℤ) := by
            refine Finset.sum_nbij' (fun col ↦ validAtom col)
              (fun ε ↦ if h : IsValidAtom6 ε then (exists_validAtom_of_isValidAtom6 h).choose
                else 0)
              ?_ ?_ ?_ ?_ ?_
            · intro col hcol
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcol ⊢
              exact ⟨hcol, validAtom_isValidAtom6 col⟩
            · intro ε hε
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hε
              rw [dite_eq_left hε.2]
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              intro i hi
              rw [(exists_validAtom_of_isValidAtom6 hε.2).choose_spec]
              exact hε.1 i hi
            · intro col _
              have hok := validAtom_isValidAtom6 col
              rw [dite_eq_left hok]
              exact validAtom_injective (exists_validAtom_of_isValidAtom6 hok).choose_spec
            · intro ε hε
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hε
              rw [dite_eq_left hε.2]
              exact (exists_validAtom_of_isValidAtom6 hε.2).choose_spec
            · intro col _
              rfl
      _ = ∑ ε ∈ (Finset.univ.filter fun ε : Fin 8 → Bool ↦ ∀ i ∈ I, ε i = true),
            (atomicCount A x ε : ℤ) := by
            rw [← Finset.filter_filter]
            refine Finset.sum_filter_of_ne fun ε _ hne ↦ ?_
            by_contra hbad
            simp [hzero_bad ε hbad] at hne
      _ = (aggregateCount A x I : ℤ) := by
            rw [aggregateCount_def, Nat.cast_sum]
  have hobj_sum : (∑ col : Fin 53,
      (if validAtom col 0 = true then (1 : ℤ) else 0) * c col) = (#A : ℤ) := by
    have h0 := hfilter_sum ({0} : Finset (Fin 8))
    simp only [Finset.mem_singleton, forall_eq, aggregateCount_singleton] at h0
    exact h0
  have hcongr_zero : ∀ r : Fin 22, ∑ col : Fin 53, congrRow r col * c col = 0 := by
    intro r
    rcases hspec : congrSpecs r with ⟨L, R, t⟩
    have hfor : List.Forall₂ (fun i j ↦ witnessTuple i = witnessTuple j + t) L R := by
      have hshift := congrSpecs_shift_valid r
      rw [hspec] at hshift
      exact hshift.2
    have hrow : ∀ col : Fin 53, congrRow r col * c col =
        (if ∀ i ∈ L.toFinset, validAtom col i = true then 1 else 0) * c col -
          (if ∀ j ∈ R.toFinset, validAtom col j = true then 1 else 0) * c col := by
      intro col
      simp only [congrRow, hspec, List.mem_toFinset]
      ring
    simp_rw [hrow, Finset.sum_sub_distrib, hfilter_sum]
    have himg : L.toFinset.image x = (t : ZMod n) +ᵥ R.toFinset.image x := by
      ext z
      simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_vadd_finset, vadd_eq_add]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hexR : ∃ j ∈ R, witnessTuple i = witnessTuple j + t := by
          clear hrow hspec
          induction hfor with
          | nil => simp at hi
          | @cons a b l₁ l₂ hab _ ih =>
            simp only [List.mem_cons] at hi
            rcases hi with rfl | hi'
            · exact ⟨b, List.mem_cons_self, hab⟩
            · obtain ⟨j, hj, hEq⟩ := ih hi'
              exact ⟨j, List.mem_cons_of_mem b hj, hEq⟩
        rcases hexR with ⟨j, hj, hwt⟩
        refine ⟨x j, ⟨j, hj, rfl⟩, ?_⟩
        have hcast := congrArg ((↑) : ℤ → ZMod n) hwt
        push_cast at hcast
        simpa [x, add_comm] using hcast.symm
      · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
        have hexL : ∃ i ∈ L, witnessTuple i = witnessTuple j + t := by
          clear hrow hspec
          induction hfor with
          | nil => simp at hj
          | @cons a b l₁ l₂ hab _ ih =>
            simp only [List.mem_cons] at hj
            rcases hj with rfl | hj'
            · exact ⟨a, List.mem_cons_self, hab⟩
            · obtain ⟨i, hi, hEq⟩ := ih hj'
              exact ⟨i, List.mem_cons_of_mem a hi, hEq⟩
        rcases hexL with ⟨i, hi, hwt⟩
        refine ⟨i, hi, ?_⟩
        have hcast := congrArg ((↑) : ℤ → ZMod n) hwt
        push_cast at hcast
        simpa [x, add_comm] using hcast
    rw [aggregateCount_eq_of_translate A x (t : ZMod n) himg, sub_self]
  have hdual_nonneg : 0 ≤ ∑ col : Fin 53,
      ((∑ r : Fin 22, dualWitness r * congrRow r col) -
        7 * (if validAtom col 0 = true then 1 else 0) + 2) * c col :=
    Finset.sum_nonneg fun col _ ↦ mul_nonneg (dualWitness_slack_nonneg col) (hc_nonneg col)
  have hcomb : (∑ col : Fin 53,
      ((∑ r : Fin 22, dualWitness r * congrRow r col) -
        7 * (if validAtom col 0 = true then 1 else 0) + 2) * c col) =
      2 * (n : ℤ) - 7 * (#A : ℤ) := by
    rw [lp_dual_identity dualWitness congrRow
      (fun col ↦ if validAtom col 0 = true then (1 : ℤ) else 0) c]
    simp_rw [hcongr_zero, mul_zero, Finset.sum_const_zero, hobj_sum, hsum_c]
    ring
  have hineq : 7 * (#A : ℤ) ≤ 2 * (n : ℤ) := by linarith
  exact_mod_cast hineq

/-- **Density form of the Appendix theorem**: for `n ≥ 1` (in particular whenever `Nat.Coprime n 6`)
and `A ⊆ ZMod n` with `6 ∉ A + A - 2A`, `δ(A) ≤ 2 / 7`. -/
theorem appendix_density_le {n : ℕ} [NeZero n] {A : Finset (ZMod n)}
    (h6 : (6 : ZMod n) ∉ kravitzSumset A) :
    density A ≤ 2 / 7 := by
  rw [density_def, div_le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos n)) (by norm_num)]
  have h : (7 * #A : ℝ) ≤ 2 * n := by exact_mod_cast appendix_card_le h6
  linarith

/-- **Coprime-to-6 unit-coverage bound (`main.tex:280`)**: whenever `Nat.Coprime n 6` and
`A ⊆ ZMod n` satisfies `2 * n < 7 * |A|`, every unit `c : (ZMod n)ˣ` lies in `A + A - 2A`. -/
theorem unit_mem_kravitzSumset_of_coprime_six {n : ℕ} [NeZero n] (hcop : Nat.Coprime n 6)
    {A : Finset (ZMod n)} (hA : 2 * n < 7 * #A) (c : (ZMod n)ˣ) :
    (c : ZMod n) ∈ kravitzSumset A := by
  let d6 : (ZMod n)ˣ := ZMod.unitOfCoprime 6 hcop.symm
  have hd6 : (d6 : ZMod n) = (6 : ZMod n) := ZMod.coe_unitOfCoprime 6 hcop.symm
  refine unit_mem_kravitzSumset_of_dilate d6 (fun u ↦ ?_) c
  let s : (ZMod n)ˣ := u⁻¹ * d6
  have hcard : #((s : ZMod n) • A) = #A := by
    rw [Finset.smul_finset_def]
    refine Finset.card_image_of_injective A fun x y hxy ↦ ?_
    have h1 : (s⁻¹ : (ZMod n)ˣ) • ((s : ZMod n) • x) =
        (s⁻¹ : (ZMod n)ˣ) • ((s : ZMod n) • y) :=
      congrArg ((s⁻¹ : (ZMod n)ˣ) • ·) hxy
    simpa [smul_eq_mul, ← mul_assoc] using h1
  have hs_coe : (s : ZMod n) = ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * (d6 : ZMod n) := rfl
  rw [← hs_coe]
  by_contra hnot
  have h6 : (6 : ZMod n) ∉ kravitzSumset ((s : ZMod n) • A) := by rwa [← hd6]
  have hle := appendix_card_le h6
  omega

/-- **Composite-modulus version of Theorem 1 (`main.tex:280`)**: whenever `Nat.Coprime n 6` and
`A ⊆ ZMod n` satisfies `2 * n < 7 * |A|`, `A + A - 2A = ZMod n`. -/
theorem kravitzSumset_eq_univ_of_coprime_six {n : ℕ} [NeZero n] (hcop : Nat.Coprime n 6)
    {A : Finset (ZMod n)} (hA : 2 * n < 7 * #A) :
    kravitzSumset A = Finset.univ := by
  ext c
  simp only [Finset.mem_univ, iff_true]
  rcases eq_or_ne c 0 with rfl | hc0
  · refine zero_mem_kravitzSumset ?_
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    subst h0
    simp at hA
  · let d := Nat.gcd c.val n
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right c.val (NeZero.pos n)
    have hdvd_c : d ∣ c.val := Nat.gcd_dvd_left c.val n
    have hdvd_n : d ∣ n := Nat.gcd_dvd_right c.val n
    have hc_pos : 0 < c.val := Nat.pos_of_ne_zero fun h ↦
      hc0 (by rw [← ZMod.natCast_zmod_val c, h, Nat.cast_zero])
    have hd_lt : d < n := (Nat.le_of_dvd hc_pos hdvd_c).trans_lt (ZMod.val_lt c)
    let m := n / d
    have hdm : d * m = n := Nat.mul_div_cancel' hdvd_n
    have hm_pos : 0 < m := Nat.div_pos hd_lt.le hd_pos
    have _hm_ne : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
    have hm_dvd : m ∣ n := Nat.div_dvd_of_dvd hdvd_n
    have hm_cop : Nat.Coprime m 6 := hcop.coprime_dvd_left hm_dvd
    have hpart : A = (Finset.range d).biUnion (fun r ↦ A.filter fun a ↦ a.val % d = r) := by
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨fun ha ↦ ⟨a.val % d, Nat.mod_lt _ hd_pos, ha, rfl⟩, fun ⟨_, _, ha, _⟩ ↦ ha⟩
    have hcard_sum : #A = ∑ r ∈ Finset.range d, #(A.filter fun a ↦ a.val % d = r) := by
      conv_lhs => rw [hpart]
      refine Finset.card_biUnion fun r₁ _ r₂ _ hne ↦ Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦ ?_
      simp only [Finset.mem_filter] at ha₁ ha₂
      exact hne (ha₁.2.symm.trans ha₂.2)
    have hex : ∃ r ∈ Finset.range d, 2 * m < 7 * #(A.filter fun a ↦ a.val % d = r) := by
      by_contra! hle
      have hsum_le :
          ∑ r ∈ Finset.range d, 7 * #(A.filter fun a ↦ a.val % d = r) ≤
            ∑ _ ∈ Finset.range d, 2 * m :=
        Finset.sum_le_sum hle
      rw [← Finset.mul_sum, ← hcard_sum] at hsum_le
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum_le
      nlinarith [hdm]
    rcases hex with ⟨r, hr, hAr_card⟩
    let Ar : Finset (ZMod n) := A.filter fun a ↦ a.val % d = r
    let x₀ : ZMod n := (r : ZMod n)
    let f : ZMod m → ZMod n := fun z ↦ (d : ZMod n) * (z.val : ZMod n) + x₀
    let B : Finset (ZMod m) := Finset.univ.filter fun z ↦ f z ∈ Ar
    have hf_inj : Function.Injective f := by
      intro z₁ z₂ hz
      have hz' : (d : ZMod n) * (z₁.val : ZMod n) = (d : ZMod n) * (z₂.val : ZMod n) :=
        add_right_cancel hz
      clear hz
      wlog hle : z₁.val ≤ z₂.val generalizing z₁ z₂
      · exact (this hz'.symm (le_of_not_ge hle)).symm
      have hsub : ((d * (z₂.val - z₁.val) : ℕ) : ZMod n) = 0 := by
        rw [Nat.cast_mul, Nat.cast_sub hle, mul_sub, hz', sub_self]
      rw [ZMod.natCast_eq_zero_iff] at hsub
      have hm_dvd_sub : m ∣ z₂.val - z₁.val := by
        rw [← hdm] at hsub
        exact (Nat.mul_dvd_mul_iff_left hd_pos).mp hsub
      have hlt : z₂.val - z₁.val < m := lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt z₂)
      have heq0 : z₂.val - z₁.val = 0 := Nat.eq_zero_of_dvd_of_lt hm_dvd_sub hlt
      exact ZMod.val_injective m (by omega)
    have hB_img : B.image f = Ar := by
      ext a
      simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro ha
        have ha_mod : a.val % d = r := (Finset.mem_filter.mp ha).2
        have hk_lt : a.val / d < m :=
          Nat.div_lt_of_lt_mul (hdm.symm ▸ ZMod.val_lt a)
        let z : ZMod m := ((a.val / d : ℕ) : ZMod m)
        have hz_val : z.val = a.val / d := ZMod.val_natCast_of_lt hk_lt
        have hfz : f z = a := by
          dsimp [f, x₀]
          rw [hz_val, ← Nat.cast_mul, ← Nat.cast_add, ← ha_mod, Nat.div_add_mod,
            ZMod.natCast_zmod_val]
        exact ⟨z, hfz.symm ▸ ha, hfz⟩
    have hB_card : 2 * m < 7 * #B := by
      change 2 * m < 7 * #Ar at hAr_card
      rwa [← hB_img, Finset.card_image_of_injective B hf_inj] at hAr_card
    let c₁ := c.val / d
    have hc₁_cop : Nat.Coprime c₁ m := Nat.coprime_div_gcd_div_gcd hd_pos
    let u : (ZMod m)ˣ := ZMod.unitOfCoprime c₁ hc₁_cop
    have hu_mem : (u : ZMod m) ∈ kravitzSumset B :=
      unit_mem_kravitzSumset_of_coprime_six hm_cop hB_card u
    rw [ZMod.coe_unitOfCoprime, mem_kravitzSumset] at hu_mem
    rcases hu_mem with ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, hb_eq⟩
    have hm_zero : (((b₁.val : ℤ) + b₂.val - 2 * b₃.val - c₁ : ℤ) : ZMod m) = 0 := by
      push_cast
      simp only [ZMod.natCast_zmod_val]
      linear_combination hb_eq
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hm_zero
    have hn_zero :
        (((d : ℤ) * ((b₁.val : ℤ) + b₂.val - 2 * b₃.val - c₁) : ℤ) : ZMod n) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← hdm, Nat.cast_mul]
      exact mul_dvd_mul_left (d : ℤ) hm_zero
    have hdc₁ : d * c₁ = c.val := Nat.mul_div_cancel' hdvd_c
    have hc_cast : ((d : ℤ) * (c₁ : ℤ) : ZMod n) = c := by
      norm_cast
      rw [hdc₁, ZMod.natCast_zmod_val]
    have hmem_A : ∀ b ∈ B, f b ∈ A := fun b hb ↦
      (Finset.mem_filter.mp (Finset.mem_filter.mp hb).2).1
    rw [mem_kravitzSumset]
    refine ⟨f b₁, hmem_A b₁ hb₁, f b₂, hmem_A b₂ hb₂, f b₃, hmem_A b₃ hb₃, ?_⟩
    dsimp [f]
    push_cast at hn_zero hc_cast ⊢
    linear_combination hn_zero + hc_cast

/-- Real-density version of `kravitzSumset_eq_univ_of_coprime_six` (`main.tex:280`). -/
theorem kravitzSumset_eq_univ_of_coprime_six_real {n : ℕ} [NeZero n] (hcop : Nat.Coprime n 6)
    {A : Finset (ZMod n)} (hA : (2 : ℝ) / 7 * n < (#A : ℝ)) :
    kravitzSumset A = Finset.univ := by
  apply kravitzSumset_eq_univ_of_coprime_six hcop
  have h7 : (2 : ℝ) * n < 7 * (#A : ℝ) := by linarith
  exact_mod_cast h7

/-- **Theorem 1** (`main.tex:179`, LP proof): if `p > 3` is a prime and `A ⊆ ZMod p` has size
`|A| > (2/7) p` (i.e., `2 * p < 7 * |A|`), then `A + A - 2A = ZMod p`. -/
theorem main_lp {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 < p) {A : Finset (ZMod p)}
    (hA : 2 * p < 7 * #A) :
    kravitzSumset A = Finset.univ := by
  have : Fact p.Prime := ⟨hp⟩
  have hAne : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    subst h0
    simp at hA
  have h6ne : (6 : ZMod p) ≠ 0 := by
    intro h60
    have hdvd : p ∣ 6 := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa using h60
    have := hp.dvd_mul.mp (show p ∣ 2 * 3 from by simpa using hdvd)
    rcases this with h2 | h3
    · have := Nat.le_of_dvd (by norm_num) h2; omega
    · have := Nat.le_of_dvd (by norm_num) h3; omega
  refine kravitzSumset_eq_univ_of_forall_card_mem hp hAne h6ne ?_
  intro B hB
  by_contra h6
  have hle := appendix_card_le h6
  omega

/-- Real-density version of Theorem 1. -/
theorem main_lp_real {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 < p) {A : Finset (ZMod p)}
    (hA : (2 : ℝ) / 7 * p < (#A : ℝ)) :
    kravitzSumset A = Finset.univ := by
  apply main_lp hp hp3
  have h7 : (2 : ℝ) * p < 7 * (#A : ℝ) := by linarith
  exact_mod_cast h7

/-- Upper bound `M_{1,1,2}(p) ≤ 2 * p / 7` for every prime `p > 3`. -/
theorem maxAvoidCard_le_two_sevenths {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 < p) :
    maxAvoidCard 1 1 2 p ≤ (2 * p) / 7 := by
  refine maxAvoidCard_le fun A hA ↦ ?_
  have hkr : kravitzSumset A ≠ Finset.univ := by simpa [kravitzSumset_def] using hA
  by_contra! hgt
  have h27 : 2 * p < 7 * #A := by omega
  exact hkr (main_lp hp hp3 h27)

/-- Asymptotic upper bound `m_{1,1,2} ≤ 2 / 7`. -/
theorem asymptoticAvoidDensity_le_two_sevenths :
    asymptoticAvoidDensity 1 1 2 ≤ 2 / 7 := by
  refine asymptoticAvoidDensity_le ?_
  rw [primeFilter_def, Filter.eventually_inf_principal]
  filter_upwards [Filter.eventually_ge_atTop 5] with p hp5 hpPrime
  have : NeZero p := ⟨by omega⟩
  rw [maxAvoidCardInt_eq]
  have hp3 : 3 < p := by omega
  have hcard : maxAvoidCard 1 1 2 p ≤ (2 * p) / 7 := maxAvoidCard_le_two_sevenths hpPrime hp3
  have h7 : 7 * maxAvoidCard 1 1 2 p ≤ 2 * p := by omega
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpPrime.pos
  rw [div_le_div_iff₀ hp_pos (by norm_num)]
  have hreal : (7 * maxAvoidCard 1 1 2 p : ℝ) ≤ 2 * p := by exact_mod_cast h7
  linarith

/-- **Refutation of Pontiveros's conjecture via Theorem 1**: taking `k = 3`, `λ = (1, 1, -2)`,
and `ε = 1/21` directly contradicts `PontiverosConjecture`. -/
theorem not_pontiverosConjecture_of_main : ¬ PontiverosConjecture := by
  intro hconj
  have hlam : ∀ i : Fin 3, (![1, 1, -2] : Fin 3 → ℤ) i ≠ 0 := by
    intro i; fin_cases i <;> decide
  obtain ⟨δ, hδ, P, hP⟩ := hconj 3 (by norm_num) ![1, 1, -2] hlam (1 / 21) (by norm_num)
  obtain ⟨p, hple, hp⟩ := Nat.exists_infinite_primes (max P 5)
  have hpP : P ≤ p := (le_max_left P 5).trans hple
  have hp5 : 5 ≤ p := (le_max_right P 5).trans hple
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨A, hA1, hA2⟩ := hP p hp hpP
  have hfrac : (1 / ((3 : ℕ) : ℝ) - 1 / 21) * p = (2 : ℝ) / 7 * p := by norm_num
  rw [hfrac] at hA1
  have huniv := main_lp_real hp (by omega) hA1
  rw [linearCombSumset_three_kravitz, huniv, Finset.card_univ, ZMod.card] at hA2
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  nlinarith

end AppendixLP

end Papers.arxiv_2510_16522
