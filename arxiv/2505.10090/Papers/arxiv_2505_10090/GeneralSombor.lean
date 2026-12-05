module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Badie, R. Nikandish, and M. Pirniia,
   "Sombor index of clean graphs", arXiv:2505.10090 (sombor_index_clean_graph.tex),
   https://arxiv.org/abs/2505.10090. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2505_10090.PrimePowerArithmetic
public import Papers.arxiv_2505_10090.ProductSombor

/-!
# General Sombor Index Formula for Clean Graphs of `ZMod n` and `ZMod 30` Evaluation

Lean 4 formalization (under standard Lean axioms) of the Chinese remainder graph isomorphism,
connectedness, exact vertex degree formula, and general closed-form Sombor index formula for the
reduced clean graph $Cl_2(\mathbb{Z}_n)$ of $\mathbb{Z}_n$ (`ZMod n`), together with an algebraic
comparison with the formula printed in `sombor_index_clean_graph.tex` and explicit radical
evaluations at $n = 10$ and $n = 30$.

## Main declarations

- **CRT graph isomorphism, prime-factor support, connectedness, and vertex degrees**:
  `Papers.arxiv_2505_10090.cleanGraph₂IsoPrimePowPi`,
  `Papers.arxiv_2505_10090.idempotentPrimeSupport`,
  `Papers.arxiv_2505_10090.idempotentPrimeSupport_nonempty`,
  `Papers.arxiv_2505_10090.mem_idempotentPrimeSupport_iff`,
  `Papers.arxiv_2505_10090.connected_cleanGraph₂_zmod`,
  `Papers.arxiv_2505_10090.connected_cleanGraph₂_zmod_prod_prime_pow`,
  `Papers.arxiv_2505_10090.degree_cleanGraph₂_zmod`.
- **General closed-form Sombor index of `cleanGraph₂ (ZMod n)`**:
  `Papers.arxiv_2505_10090.cleanGraph₂SomborClosedForm`,
  `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod`,
  `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_eq_selfInverseCount`,
  `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_prod_prime_pow`,
  `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_two_pow_mul_prod_odd_prime_pow`.
- **Comparison and reconciliation at `k = 2` (in `Papers.arxiv_2505_10090`)**:
  `paperTheoremFormula`, `cleanGraph₂SomborClosedForm_two_eq_paperTheoremFormula_add`,
  `somborIndex_cleanGraph₂_zmod_eq_paperTheoremFormula_add_of_card_eq_two`,
  `somborIndex_cleanGraph₂_zmod_eq_paperTheoremFormula_of_totient_eq`.
- **Explicit evaluations and counterexamples at `ZMod 10` (`k = 2`) and `ZMod 30` (`k = 3`)**:
  `Papers.arxiv_2505_10090.connected_cleanGraph₂_zmod_ten`,
  `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_ten`,
  `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_ten_ne_paperTheoremFormula`,
  `Papers.arxiv_2505_10090.connected_cleanGraph₂_zmod_thirty`,
  `Papers.arxiv_2505_10090.exists_degree_cleanGraph₂_zmod_thirty_eq_twentySeven`,
  `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_thirty`,
  `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_thirty_ne_paperTheoremFormula`,
  `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_thirty_ne_example_display`,
  `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_zmod_thirty_factorizations`.

## Source correspondence

Corresponds to `sombor_index_clean_graph.tex`:
- Section 2, Theorem `\label{akhar}` (lines 375–581): connectedness, vertex degrees, and general
  Sombor index of $Cl_2(\mathbb{Z}_n)$ (`connected_cleanGraph₂_zmod`, `degree_cleanGraph₂_zmod`,
  `cleanGraph₂SomborClosedForm`, `somborIndex_cleanGraph₂_zmod`,
  `somborIndex_cleanGraph₂_zmod_prod_prime_pow`,
  `somborIndex_cleanGraph₂_zmod_two_pow_mul_prod_odd_prime_pow`) and algebraic comparison with the
  printed six-term formula (`paperTheoremFormula`,
  `somborIndex_cleanGraph₂_zmod_eq_paperTheoremFormula_add_of_card_eq_two`,
  `somborIndex_cleanGraph₂_zmod_eq_paperTheoremFormula_of_totient_eq`).
- Section 2, final example ($n = 30$, lines 583–598): degree witness
  `exists_degree_cleanGraph₂_zmod_thirty_eq_twentySeven`, exact radical evaluation
  `somborIndex_cleanGraph₂_zmod_thirty`, and comparison theorems
  `somborIndex_cleanGraph₂_zmod_thirty_ne_paperTheoremFormula` and
  `somborIndex_cleanGraph₂_zmod_thirty_ne_example_display`.

## Formalization Notes

See `README.md#formalization-notes` (Section 2) for the discrepancies in Theorem
`\label{akhar}` and the $n = 30$ example: omitted internal edges within non-identity blocks
$V_2, \dots, V_{2^k - 1}$ (`somborIndex_cleanGraph₂_zmod_ten_ne_paperTheoremFormula`),
support-dependent orthogonality counts for $k \ge 3$
(`exists_degree_cleanGraph₂_zmod_thirty_eq_twentySeven`), and the $n = 30$ evaluation
(`somborIndex_cleanGraph₂_zmod_thirty_ne_paperTheoremFormula`,
`somborIndex_cleanGraph₂_zmod_thirty_ne_example_display`).
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2505_10090

open scoped Papers.arxiv_2505_10090

/-! ### 1. CRT Graph Isomorphism, Prime-Factor Support, Connectedness, and Vertex Degrees -/

section ZModCRTGraph

/-- Chinese remainder graph isomorphism between `cleanGraph₂ (ZMod n)` and the reduced clean
graph of the prime-power product `∀ p : n.primeFactors, ZMod (p.1 ^ n.factorization p.1)` for
`n ≠ 0`. -/
def cleanGraph₂IsoPrimePowPi (n : ℕ) [NeZero n] :
    cleanGraph₂ (ZMod n) ≃g
      cleanGraph₂ (∀ p : n.primeFactors, ZMod (p.1 ^ n.factorization p.1)) :=
  cleanGraph₂Iso (primePowPiRingEquiv n)

/-- Definitional characterization of `cleanGraph₂IsoPrimePowPi`. -/
theorem cleanGraph₂IsoPrimePowPi_def (n : ℕ) [NeZero n] :
    cleanGraph₂IsoPrimePowPi n = cleanGraph₂Iso (primePowPiRingEquiv n) :=
  rfl

@[simp]
theorem cleanGraph₂IsoPrimePowPi_apply (n : ℕ) [NeZero n]
    (x : nonzeroIdempotents (ZMod n) × (ZMod n)ˣ) :
    cleanGraph₂IsoPrimePowPi n x =
      (ringEquivNonzeroIdempotentsEquiv (primePowPiRingEquiv n) x.1,
        Units.mapEquiv (primePowPiRingEquiv n).toMulEquiv x.2) :=
  rfl

@[simp]
theorem cleanGraph₂IsoPrimePowPi_symm_apply (n : ℕ) [NeZero n]
    (y : nonzeroIdempotents (∀ p : n.primeFactors, ZMod (p.1 ^ n.factorization p.1)) ×
      (∀ p : n.primeFactors, ZMod (p.1 ^ n.factorization p.1))ˣ) :
    (cleanGraph₂IsoPrimePowPi n).symm y =
      ((ringEquivNonzeroIdempotentsEquiv (primePowPiRingEquiv n)).symm y.1,
        (Units.mapEquiv (primePowPiRingEquiv n).toMulEquiv).symm y.2) :=
  rfl

/-- The finite set of prime factors `p` of `n` at which a nonzero idempotent `e` of `ZMod n`
projects to `1` in `ZMod (p.1 ^ n.factorization p.1)`. -/
noncomputable def idempotentPrimeSupport (n : ℕ) [NeZero n]
    (e : nonzeroIdempotents (ZMod n)) : Finset n.primeFactors :=
  (piNonzeroIdempotentsEquivNonemptyFinset
    (ringEquivNonzeroIdempotentsEquiv (primePowPiRingEquiv n) e)).1

/-- Definitional characterization of `idempotentPrimeSupport`. -/
theorem idempotentPrimeSupport_def (n : ℕ) [NeZero n]
    (e : nonzeroIdempotents (ZMod n)) :
    idempotentPrimeSupport n e =
      (piNonzeroIdempotentsEquivNonemptyFinset
        (ringEquivNonzeroIdempotentsEquiv (primePowPiRingEquiv n) e)).1 :=
  rfl

/-- The prime-factor support of every nonzero idempotent in `ZMod n` is nonempty. -/
theorem idempotentPrimeSupport_nonempty (n : ℕ) [NeZero n]
    (e : nonzeroIdempotents (ZMod n)) :
    (idempotentPrimeSupport n e).Nonempty :=
  (piNonzeroIdempotentsEquivNonemptyFinset
    (ringEquivNonzeroIdempotentsEquiv (primePowPiRingEquiv n) e)).2

/-- A prime factor `p : n.primeFactors` belongs to `idempotentPrimeSupport n e` if and only if
`e` maps to `1` in `ZMod (p.1 ^ n.factorization p.1)`. -/
@[simp, grind =]
theorem mem_idempotentPrimeSupport_iff {n : ℕ} [NeZero n]
    (e : nonzeroIdempotents (ZMod n)) (p : n.primeFactors) :
    p ∈ idempotentPrimeSupport n e ↔
      ZMod.castHom (Nat.ordProj_dvd n p.1) (ZMod (p.1 ^ n.factorization p.1)) (e : ZMod n) = 1 := by
  rw [idempotentPrimeSupport_def, mem_piNonzeroIdempotentsEquivNonemptyFinset_iff,
    ringEquivNonzeroIdempotentsEquiv_apply_coe, primePowPiRingEquiv_apply]

end ZModCRTGraph

section ZModStructure

private lemma card_units_primePowPi_eq_totient (n : ℕ) [NeZero n] :
    Fintype.card (∀ p : n.primeFactors, ZMod (p.1 ^ n.factorization p.1))ˣ = Nat.totient n := by
  rw [← Fintype.card_congr (Units.mapEquiv (primePowPiRingEquiv n).toMulEquiv).toEquiv,
    ZMod.card_units_eq_totient]

private lemma card_selfInverseSet_primePowPi_eq (n : ℕ) [NeZero n] :
    Fintype.card (selfInverseSet (∀ p : n.primeFactors, ZMod (p.1 ^ n.factorization p.1))) =
      Fintype.card (selfInverseSet (ZMod n)) :=
  (Fintype.card_congr (ringEquivSelfInverseSetEquiv (primePowPiRingEquiv n))).symm

private lemma card_selfInverseSet_zmod_eq_selfInverseCount (n : ℕ) [NeZero n] :
    Fintype.card (selfInverseSet (ZMod n)) = selfInverseCount n := by
  have heq : selfInverseSet (ZMod n) ≃ {x : ZMod n // x * x = 1} :=
    Equiv.subtypeEquivRight fun _ ↦ mem_selfInverseSet_iff
  rw [Fintype.card_congr heq, card_mul_self_eq_one]

/-- For every `n ≠ 0` with at least two distinct prime factors, `cleanGraph₂ (ZMod n)` is
connected. -/
theorem connected_cleanGraph₂_zmod {n : ℕ} [NeZero n] (hk : 2 ≤ n.primeFactors.card) :
    (cleanGraph₂ (ZMod n)).Connected :=
  (cleanGraph₂IsoPrimePowPi n).connected_iff.mpr
    (connected_cleanGraph₂_pi (by rwa [Fintype.card_coe]))

/-- For every `n = ∏ i : Fin k, p i ^ α i` with `2 ≤ k`, distinct primes `p i`, and positive
exponents `α i`, `cleanGraph₂ (ZMod n)` is connected. -/
theorem connected_cleanGraph₂_zmod_prod_prime_pow {n k : ℕ} [NeZero n] (hk : 2 ≤ k)
    {p α : Fin k → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hα : ∀ i, 0 < α i) (hn : n = ∏ i : Fin k, p i ^ α i) :
    (cleanGraph₂ (ZMod n)).Connected := by
  refine connected_cleanGraph₂_zmod ?_
  rwa [hn, primeFactors_prod_prime_pow_card hp hinj hα]

/-- Exact vertex degree formula for `cleanGraph₂ (ZMod n)` (`n ≠ 0`) in terms of the number of
distinct prime factors of `n`, `Nat.totient n`, and the prime-support cardinality of the
idempotent coordinate. -/
theorem degree_cleanGraph₂_zmod (n : ℕ) [NeZero n]
    (v : nonzeroIdempotents (ZMod n) × (ZMod n)ˣ) :
    (cleanGraph₂ (ZMod n)).degree v =
      if (v.2 : ZMod n) ∈ selfInverseSet (ZMod n) then
        cleanDegreeSelfInv n.primeFactors.card (Nat.totient n)
          (idempotentPrimeSupport n v.1).card
      else
        cleanDegreeNonSelfInv n.primeFactors.card (Nat.totient n)
          (idempotentPrimeSupport n v.1).card := by
  rw [← (cleanGraph₂IsoPrimePowPi n).degree_eq v, degree_cleanGraph₂_pi, Fintype.card_coe,
    card_units_primePowPi_eq_totient]
  have hsupp :
      (piNonzeroIdempotentsEquivNonemptyFinset (cleanGraph₂IsoPrimePowPi n v).1).1 =
        idempotentPrimeSupport n v.1 := by
    rw [cleanGraph₂IsoPrimePowPi_apply, idempotentPrimeSupport_def]
  have hsi :
      (((cleanGraph₂IsoPrimePowPi n v).2 :
          (∀ p : n.primeFactors, ZMod (p.1 ^ n.factorization p.1))ˣ) :
          ∀ p : n.primeFactors, ZMod (p.1 ^ n.factorization p.1)) ∈
        selfInverseSet (∀ p : n.primeFactors, ZMod (p.1 ^ n.factorization p.1)) ↔
      (v.2 : ZMod n) ∈ selfInverseSet (ZMod n) := by
    rw [cleanGraph₂IsoPrimePowPi_apply, mem_selfInverseSet_iff, mem_selfInverseSet_iff]
    change primePowPiRingEquiv n (v.2 : ZMod n) *
        primePowPiRingEquiv n (v.2 : ZMod n) = 1 ↔ _
    rw [← map_mul, ← map_one (primePowPiRingEquiv n)]
    exact (primePowPiRingEquiv n).injective.eq_iff
  rw [hsupp, if_congr hsi rfl rfl]

end ZModStructure

/-! ### 2. General Closed-Form Sombor Index Formula for `cleanGraph₂ (ZMod n)` -/

section GeneralSomborFormula

/-- Closed-form expression for the Sombor index of `cleanGraph₂` over a finite product of `k`
local commutative rings whose unit group has order `φ` and `r` self-inverse elements. -/
noncomputable def cleanGraph₂SomborClosedForm (k φ r : ℕ) : ℝ :=
  (∑ t ∈ Finset.Icc 1 k,
    (k.choose t : ℝ) * (((φ : ℝ) - (r : ℝ)) / 2) * Real.sqrt 2 *
      (cleanDegreeNonSelfInv k φ t : ℝ)) +
  (1 / 2 : ℝ) * (∑ s ∈ Finset.Icc 1 k, ∑ t ∈ Finset.Icc 1 k,
    (k.choose s * (k - s).choose t : ℝ) *
      ((r : ℝ) ^ 2 *
        SimpleGraph.somborWeight (cleanDegreeSelfInv k φ s) (cleanDegreeSelfInv k φ t) +
       2 * (r : ℝ) * ((φ : ℝ) - (r : ℝ)) *
         SimpleGraph.somborWeight (cleanDegreeSelfInv k φ s) (cleanDegreeNonSelfInv k φ t) +
       ((φ : ℝ) - (r : ℝ)) ^ 2 *
         SimpleGraph.somborWeight (cleanDegreeNonSelfInv k φ s) (cleanDegreeNonSelfInv k φ t))) +
  (1 / 2 : ℝ) * (∑ s ∈ Finset.Icc 1 k, ∑ t ∈ Finset.Icc 1 k,
    ((k.choose s * k.choose t - k.choose s * (k - s).choose t -
      (if s = t then k.choose s else 0) : ℕ) : ℝ) *
      ((r : ℝ) * SimpleGraph.somborWeight (cleanDegreeSelfInv k φ s) (cleanDegreeSelfInv k φ t) +
       ((φ : ℝ) - (r : ℝ)) *
         SimpleGraph.somborWeight (cleanDegreeNonSelfInv k φ s) (cleanDegreeNonSelfInv k φ t)))

/-- Definitional expansion of `cleanGraph₂SomborClosedForm`. -/
theorem cleanGraph₂SomborClosedForm_def (k φ r : ℕ) :
    cleanGraph₂SomborClosedForm k φ r =
      (∑ t ∈ Finset.Icc 1 k,
        (k.choose t : ℝ) * (((φ : ℝ) - (r : ℝ)) / 2) * Real.sqrt 2 *
          (cleanDegreeNonSelfInv k φ t : ℝ)) +
      (1 / 2 : ℝ) * (∑ s ∈ Finset.Icc 1 k, ∑ t ∈ Finset.Icc 1 k,
        (k.choose s * (k - s).choose t : ℝ) *
          ((r : ℝ) ^ 2 *
            SimpleGraph.somborWeight (cleanDegreeSelfInv k φ s) (cleanDegreeSelfInv k φ t) +
           2 * (r : ℝ) * ((φ : ℝ) - (r : ℝ)) *
             SimpleGraph.somborWeight (cleanDegreeSelfInv k φ s) (cleanDegreeNonSelfInv k φ t) +
           ((φ : ℝ) - (r : ℝ)) ^ 2 *
             SimpleGraph.somborWeight
               (cleanDegreeNonSelfInv k φ s) (cleanDegreeNonSelfInv k φ t))) +
      (1 / 2 : ℝ) * (∑ s ∈ Finset.Icc 1 k, ∑ t ∈ Finset.Icc 1 k,
        ((k.choose s * k.choose t - k.choose s * (k - s).choose t -
          (if s = t then k.choose s else 0) : ℕ) : ℝ) *
          ((r : ℝ) *
            SimpleGraph.somborWeight (cleanDegreeSelfInv k φ s) (cleanDegreeSelfInv k φ t) +
           ((φ : ℝ) - (r : ℝ)) *
             SimpleGraph.somborWeight
               (cleanDegreeNonSelfInv k φ s) (cleanDegreeNonSelfInv k φ t))) :=
  rfl

/-- Master closed-form Sombor index formula for `cleanGraph₂ (ZMod n)` for any nonzero modulus
`n`. -/
theorem somborIndex_cleanGraph₂_zmod (n : ℕ) [NeZero n] :
    (cleanGraph₂ (ZMod n)).somborIndex =
      cleanGraph₂SomborClosedForm n.primeFactors.card (Nat.totient n)
        (Fintype.card (selfInverseSet (ZMod n))) := by
  rw [somborIndex_cleanGraph₂_eq (primePowPiRingEquiv n), somborIndex_cleanGraph₂_pi,
    Fintype.card_coe, card_units_primePowPi_eq_totient, card_selfInverseSet_primePowPi_eq,
    cleanGraph₂SomborClosedForm_def]

/-- Closed-form Sombor index formula for `cleanGraph₂ (ZMod n)` (`n ≠ 0`) with the self-inverse
count expressed via `selfInverseCount n`. -/
theorem somborIndex_cleanGraph₂_zmod_eq_selfInverseCount (n : ℕ) [NeZero n] :
    (cleanGraph₂ (ZMod n)).somborIndex =
      cleanGraph₂SomborClosedForm n.primeFactors.card (Nat.totient n) (selfInverseCount n) := by
  rw [somborIndex_cleanGraph₂_zmod, card_selfInverseSet_zmod_eq_selfInverseCount]

/-- Closed-form Sombor index of `cleanGraph₂ (ZMod n)` for a modulus
`n = ∏ i : Fin k, p i ^ α i` factored into positive powers of `k` distinct primes. -/
theorem somborIndex_cleanGraph₂_zmod_prod_prime_pow {n k : ℕ} [NeZero n]
    {p α : Fin k → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hα : ∀ i, 0 < α i) (hn : n = ∏ i : Fin k, p i ^ α i) :
    (cleanGraph₂ (ZMod n)).somborIndex =
      cleanGraph₂SomborClosedForm k (Nat.totient n)
        (Fintype.card (selfInverseSet (ZMod n))) := by
  have hk_card : n.primeFactors.card = k := by
    rw [hn, primeFactors_prod_prime_pow_card hp hinj hα]
  rw [somborIndex_cleanGraph₂_zmod, hk_card]

private lemma primeFactors_two_pow_mul_prod_odd_prime_pow_card {m s : ℕ} {p α : Fin s → ℕ}
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, p i ≠ 2) (hinj : Function.Injective p)
    (hα : ∀ i, 0 < α i) :
    (2 ^ m * ∏ i : Fin s, p i ^ α i).primeFactors.card = if m = 0 then s else s + 1 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [primeFactors_prod_prime_pow_card hp hinj hα]
  · simp only [hm, ↓reduceIte]
    have hcop : Nat.Coprime (2 ^ m) (∏ i : Fin s, p i ^ α i) := by
      refine Nat.Coprime.pow_left m (Nat.coprime_prod_right_iff.mpr fun i _ ↦ ?_)
      exact Nat.Coprime.pow_right (α i)
        ((Nat.coprime_primes Nat.prime_two (hp i)).mpr (hp2 i).symm)
    rw [Nat.Coprime.primeFactors_mul hcop,
      Finset.card_union_of_disjoint hcop.disjoint_primeFactors,
      Nat.primeFactors_prime_pow hm Nat.prime_two, Finset.card_singleton,
      primeFactors_prod_prime_pow_card hp hinj hα, add_comm]

/-- Closed-form Sombor index of `cleanGraph₂ (ZMod n)` for a modulus
`n = 2 ^ m * ∏ i : Fin s, p i ^ α i` factored into a power of `2` and positive powers of `s`
distinct odd primes, with explicit evaluation of the self-inverse count `r`. -/
theorem somborIndex_cleanGraph₂_zmod_two_pow_mul_prod_odd_prime_pow {n m s : ℕ} [NeZero n]
    {p α : Fin s → ℕ} (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, p i ≠ 2)
    (hinj : Function.Injective p) (hα : ∀ i, 0 < α i)
    (hn : n = 2 ^ m * ∏ i : Fin s, p i ^ α i) :
    (cleanGraph₂ (ZMod n)).somborIndex =
      cleanGraph₂SomborClosedForm (if m = 0 then s else s + 1) (Nat.totient n)
        (if m = 0 ∨ m = 1 then 2 ^ s else if m = 2 then 2 ^ (s + 1) else 2 ^ (s + 2)) := by
  have hk_card : n.primeFactors.card = if m = 0 then s else s + 1 := by
    rw [hn, primeFactors_two_pow_mul_prod_odd_prime_pow_card hp hp2 hinj hα]
  have hr : selfInverseCount n =
      if m = 0 ∨ m = 1 then 2 ^ s else if m = 2 then 2 ^ (s + 1) else 2 ^ (s + 2) := by
    rw [hn, selfInverseCount_two_pow_mul_prod_odd_prime_pow hp hp2 hinj hα]
  rw [somborIndex_cleanGraph₂_zmod_eq_selfInverseCount, hk_card, hr]

end GeneralSomborFormula

/-! ### 3. Comparison with Six-Term Expression and Reconciliation at `k = 2` -/

section PaperFormulaComparison

/-- Six-term algebraic expression in parameters `k`, `φ`, and `r` compared against
`cleanGraph₂SomborClosedForm k φ r`. -/
noncomputable def paperTheoremFormula (k φ r : ℕ) : ℝ :=
  (Real.sqrt 2 / 2) * ((φ : ℝ) - (r : ℝ)) * ((2 : ℝ) ^ k - 1) +
  ((2 : ℝ) ^ k - 2) *
    ((r : ℝ) * Real.sqrt (((2 : ℝ) ^ k - 2) ^ 2 + ((2 : ℝ) ^ k - 3 + (φ : ℝ)) ^ 2) +
     ((φ : ℝ) - (r : ℝ)) *
       Real.sqrt (((2 : ℝ) ^ k - 1) ^ 2 + ((2 : ℝ) ^ k - 2 + (φ : ℝ)) ^ 2)) +
  Real.sqrt 2 * (r : ℝ) ^ 2 * ((2 : ℝ) ^ (k - 1) - 1) * ((2 : ℝ) ^ k - 3 + (φ : ℝ)) +
  2 * (r : ℝ) * ((φ : ℝ) - (r : ℝ)) * ((2 : ℝ) ^ (k - 1) - 1) *
    Real.sqrt (((2 : ℝ) ^ k - 3 + (φ : ℝ)) ^ 2 + ((2 : ℝ) ^ k - 2 + (φ : ℝ)) ^ 2) +
  Real.sqrt 2 * ((φ : ℝ) - (r : ℝ)) ^ 2 * ((2 : ℝ) ^ (k - 1) - 1) *
    ((2 : ℝ) ^ k - 2 + (φ : ℝ)) +
  ((2 : ℝ) ^ (2 * k - 1) - 6 * (2 : ℝ) ^ (k - 1) + 4) *
    (Real.sqrt 2 * (r : ℝ) * ((2 : ℝ) ^ k - 3 + (φ : ℝ)) +
     Real.sqrt 2 * ((φ : ℝ) - (r : ℝ)) * ((2 : ℝ) ^ k - 2 + (φ : ℝ)))

/-- Definitional expansion of `paperTheoremFormula`. -/
theorem paperTheoremFormula_def (k φ r : ℕ) :
    paperTheoremFormula k φ r =
      (Real.sqrt 2 / 2) * ((φ : ℝ) - (r : ℝ)) * ((2 : ℝ) ^ k - 1) +
      ((2 : ℝ) ^ k - 2) *
        ((r : ℝ) * Real.sqrt (((2 : ℝ) ^ k - 2) ^ 2 + ((2 : ℝ) ^ k - 3 + (φ : ℝ)) ^ 2) +
         ((φ : ℝ) - (r : ℝ)) *
           Real.sqrt (((2 : ℝ) ^ k - 1) ^ 2 + ((2 : ℝ) ^ k - 2 + (φ : ℝ)) ^ 2)) +
      Real.sqrt 2 * (r : ℝ) ^ 2 * ((2 : ℝ) ^ (k - 1) - 1) * ((2 : ℝ) ^ k - 3 + (φ : ℝ)) +
      2 * (r : ℝ) * ((φ : ℝ) - (r : ℝ)) * ((2 : ℝ) ^ (k - 1) - 1) *
        Real.sqrt (((2 : ℝ) ^ k - 3 + (φ : ℝ)) ^ 2 + ((2 : ℝ) ^ k - 2 + (φ : ℝ)) ^ 2) +
      Real.sqrt 2 * ((φ : ℝ) - (r : ℝ)) ^ 2 * ((2 : ℝ) ^ (k - 1) - 1) *
        ((2 : ℝ) ^ k - 2 + (φ : ℝ)) +
      ((2 : ℝ) ^ (2 * k - 1) - 6 * (2 : ℝ) ^ (k - 1) + 4) *
        (Real.sqrt 2 * (r : ℝ) * ((2 : ℝ) ^ k - 3 + (φ : ℝ)) +
         Real.sqrt 2 * ((φ : ℝ) - (r : ℝ)) * ((2 : ℝ) ^ k - 2 + (φ : ℝ))) :=
  rfl

/-- At `k = 2` and `1 ≤ φ`, `cleanGraph₂SomborClosedForm 2 φ r` exceeds
`paperTheoremFormula 2 φ r` by `Real.sqrt 2 * (φ - r) * (2 + φ)`. -/
theorem cleanGraph₂SomborClosedForm_two_eq_paperTheoremFormula_add {φ : ℕ} (hφ : 1 ≤ φ) (r : ℕ) :
    cleanGraph₂SomborClosedForm 2 φ r =
      paperTheoremFormula 2 φ r + Real.sqrt 2 * ((φ : ℝ) - (r : ℝ)) * (2 + (φ : ℝ)) := by
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hd_si1 : cleanDegreeSelfInv 2 φ 1 = φ + 1 := by rw [cleanDegreeSelfInv_def]; omega
  have hd_ns1 : cleanDegreeNonSelfInv 2 φ 1 = φ + 2 := by rw [cleanDegreeNonSelfInv_def]; omega
  have hd_si2 : cleanDegreeSelfInv 2 φ 2 = 2 := by rw [cleanDegreeSelfInv_def]; omega
  have hd_ns2 : cleanDegreeNonSelfInv 2 φ 2 = 3 := by rw [cleanDegreeNonSelfInv_def]; omega
  rw [cleanGraph₂SomborClosedForm_def, paperTheoremFormula_def, hIcc]
  simp only [Finset.mem_singleton, Nat.reduceEqDiff, not_false_eq_true, Finset.sum_insert,
    Finset.sum_singleton]
  rw [hd_si1, hd_ns1, hd_si2, hd_ns2]
  norm_num [Nat.choose]
  rw [SimpleGraph.somborWeight_self (by positivity : (0 : ℝ) ≤ (φ : ℝ) + 1),
    SimpleGraph.somborWeight_self (by positivity : (0 : ℝ) ≤ (φ : ℝ) + 2),
    SimpleGraph.somborWeight_comm (2 : ℝ) ((φ : ℝ) + 1),
    SimpleGraph.somborWeight_comm (3 : ℝ) ((φ : ℝ) + 2),
    SimpleGraph.somborWeight_def ((φ : ℝ) + 1) (2 : ℝ),
    SimpleGraph.somborWeight_def ((φ : ℝ) + 2) (3 : ℝ),
    SimpleGraph.somborWeight_def ((φ : ℝ) + 1) ((φ : ℝ) + 2)]
  have hsq1 : ((φ : ℝ) + 1) ^ 2 + (2 : ℝ) ^ 2 = 4 + (1 + (φ : ℝ)) ^ 2 := by ring
  have hsq2 : ((φ : ℝ) + 2) ^ 2 + (3 : ℝ) ^ 2 = 9 + (2 + (φ : ℝ)) ^ 2 := by ring
  have hsq3 : ((φ : ℝ) + 1) ^ 2 + ((φ : ℝ) + 2) ^ 2 =
      (1 + (φ : ℝ)) ^ 2 + (2 + (φ : ℝ)) ^ 2 := by ring
  rw [hsq1, hsq2, hsq3]
  ring

/-- When `n` has exactly two distinct prime factors, the Sombor index of `cleanGraph₂ (ZMod n)`
equals `paperTheoremFormula 2 (Nat.totient n) r` plus the internal-block term
`Real.sqrt 2 * (Nat.totient n - r) * (2 + Nat.totient n)`. -/
theorem somborIndex_cleanGraph₂_zmod_eq_paperTheoremFormula_add_of_card_eq_two {n : ℕ} [NeZero n]
    (hk : n.primeFactors.card = 2) :
    (cleanGraph₂ (ZMod n)).somborIndex =
      paperTheoremFormula 2 (Nat.totient n) (Fintype.card (selfInverseSet (ZMod n))) +
        Real.sqrt 2 * ((Nat.totient n : ℝ) - (Fintype.card (selfInverseSet (ZMod n)) : ℝ)) *
          (2 + (Nat.totient n : ℝ)) := by
  rw [somborIndex_cleanGraph₂_zmod, hk]
  exact cleanGraph₂SomborClosedForm_two_eq_paperTheoremFormula_add
    (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))) _

/-- When `n` has two distinct prime factors and every unit of `ZMod n` is self-inverse
(`Nat.totient n = Fintype.card (selfInverseSet (ZMod n))`), the Sombor index of
`cleanGraph₂ (ZMod n)` agrees with `paperTheoremFormula 2 (Nat.totient n) r`. -/
theorem somborIndex_cleanGraph₂_zmod_eq_paperTheoremFormula_of_totient_eq {n : ℕ} [NeZero n]
    (hk : n.primeFactors.card = 2)
    (htot : Nat.totient n = Fintype.card (selfInverseSet (ZMod n))) :
    (cleanGraph₂ (ZMod n)).somborIndex =
      paperTheoremFormula 2 (Nat.totient n) (Fintype.card (selfInverseSet (ZMod n))) := by
  rw [somborIndex_cleanGraph₂_zmod_eq_paperTheoremFormula_add_of_card_eq_two hk, htot]
  ring

end PaperFormulaComparison

/-! ### 4. Counterexamples and Explicit Radical Evaluations at `ZMod 10` and `ZMod 30` -/

section ConcreteEvaluations

private lemma somborWeight_eq_mul_sqrt (a b c m : ℝ) (hc : 0 ≤ c) (h : a ^ 2 + b ^ 2 = c ^ 2 * m) :
    SimpleGraph.somborWeight a b = c * Real.sqrt m := by
  rw [SimpleGraph.somborWeight_def, h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma primeFactors_ten_card : (10 : ℕ).primeFactors.card = 2 := by
  have hp : ∀ i : Fin 2, (![2, 5] i).Prime := fun i ↦ by fin_cases i <;> decide
  have hinj : Function.Injective (![2, 5] : Fin 2 → ℕ) := by decide
  have hα : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have h10 : (10 : ℕ) = ∏ i : Fin 2, (![2, 5] i) ^ (![1, 1] i) := by decide
  rw [h10, primeFactors_prod_prime_pow_card hp hinj hα]

private lemma totient_ten : Nat.totient 10 = 4 := by decide

private lemma selfInverseCount_ten : selfInverseCount 10 = 2 := by
  have hp : ∀ i : Fin 1, (![5] i).Prime := fun i ↦ by fin_cases i; decide
  have hp2 : ∀ i : Fin 1, (![5] i) ≠ 2 := fun i ↦ by fin_cases i; decide
  have hinj : Function.Injective (![5] : Fin 1 → ℕ) := by decide
  have hα : ∀ i : Fin 1, 0 < (![1] : Fin 1 → ℕ) i := fun i ↦ by fin_cases i; decide
  have h10 : (10 : ℕ) = 2 ^ 1 * ∏ i : Fin 1, (![5] i) ^ (![1] i) := by decide
  rw [h10, selfInverseCount_two_pow_mul_prod_odd_prime_pow hp hp2 hinj hα]
  decide

/-- The reduced clean graph `cleanGraph₂ (ZMod 10)` is connected. -/
theorem connected_cleanGraph₂_zmod_ten : (cleanGraph₂ (ZMod 10)).Connected :=
  connected_cleanGraph₂_zmod (by rw [primeFactors_ten_card])

/-- Exact radical evaluation of the Sombor index of `cleanGraph₂ (ZMod 10)`. -/
theorem somborIndex_cleanGraph₂_zmod_ten :
    (cleanGraph₂ (ZMod 10)).somborIndex =
      59 * Real.sqrt 2 + 12 * Real.sqrt 5 + 4 * Real.sqrt 29 + 8 * Real.sqrt 61 := by
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [somborIndex_cleanGraph₂_zmod_eq_selfInverseCount, primeFactors_ten_card, totient_ten,
    selfInverseCount_ten, cleanGraph₂SomborClosedForm_def, hIcc]
  simp only [Finset.mem_singleton, Nat.reduceEqDiff, not_false_eq_true, Finset.sum_insert,
    Finset.sum_singleton]
  norm_num [Nat.choose, cleanDegreeSelfInv_def, cleanDegreeNonSelfInv_def]
  rw [somborWeight_eq_mul_sqrt 5 6 1 61 (by norm_num) (by norm_num),
    somborWeight_eq_mul_sqrt 5 2 1 29 (by norm_num) (by norm_num),
    somborWeight_eq_mul_sqrt 2 5 1 29 (by norm_num) (by norm_num),
    somborWeight_eq_mul_sqrt 6 3 3 5 (by norm_num) (by norm_num),
    somborWeight_eq_mul_sqrt 3 6 3 5 (by norm_num) (by norm_num)]
  ring

/-- At `n = 10` (`k = 2`, `φ(10) = 4`, `r = 2`), the Sombor index of `cleanGraph₂ (ZMod 10)`
differs from `paperTheoremFormula 2 (Nat.totient 10) r`. -/
theorem somborIndex_cleanGraph₂_zmod_ten_ne_paperTheoremFormula :
    (cleanGraph₂ (ZMod 10)).somborIndex ≠
      paperTheoremFormula 2 (Nat.totient 10) (Fintype.card (selfInverseSet (ZMod 10))) := by
  rw [somborIndex_cleanGraph₂_zmod_eq_paperTheoremFormula_add_of_card_eq_two primeFactors_ten_card,
    totient_ten, card_selfInverseSet_zmod_eq_selfInverseCount, selfInverseCount_ten]
  intro h
  have hpos : (0 : ℝ) < Real.sqrt 2 * ((4 : ℕ) - (2 : ℕ)) * (2 + (4 : ℕ)) := by positivity
  linarith

private lemma primeFactors_thirty_card : (30 : ℕ).primeFactors.card = 3 := by
  have hp : ∀ i : Fin 3, (![2, 3, 5] i).Prime := fun i ↦ by fin_cases i <;> decide
  have hinj : Function.Injective (![2, 3, 5] : Fin 3 → ℕ) := by decide
  have hα : ∀ i : Fin 3, 0 < (![1, 1, 1] : Fin 3 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have h30 : (30 : ℕ) = ∏ i : Fin 3, (![2, 3, 5] i) ^ (![1, 1, 1] i) := by decide
  rw [h30, primeFactors_prod_prime_pow_card hp hinj hα]

private lemma totient_thirty : Nat.totient 30 = 8 := by decide

private lemma selfInverseCount_thirty : selfInverseCount 30 = 4 := by
  have hp : ∀ i : Fin 2, (![3, 5] i).Prime := fun i ↦ by fin_cases i <;> decide
  have hp2 : ∀ i : Fin 2, (![3, 5] i) ≠ 2 := fun i ↦ by fin_cases i <;> decide
  have hinj : Function.Injective (![3, 5] : Fin 2 → ℕ) := by decide
  have hα : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have h30 : (30 : ℕ) = 2 ^ 1 * ∏ i : Fin 2, (![3, 5] i) ^ (![1, 1] i) := by decide
  rw [h30, selfInverseCount_two_pow_mul_prod_odd_prime_pow hp hp2 hinj hα]
  decide

/-- The reduced clean graph `cleanGraph₂ (ZMod 30)` is connected. -/
theorem connected_cleanGraph₂_zmod_thirty : (cleanGraph₂ (ZMod 30)).Connected :=
  connected_cleanGraph₂_zmod (by rw [primeFactors_thirty_card]; decide)

private lemma primeFactors_thirty_eq : (30 : ℕ).primeFactors = {2, 3, 5} := by
  ext q
  simp only [Nat.mem_primeFactors, ne_eq, show (30 : ℕ) ≠ 0 by decide, not_false_eq_true,
    and_true, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hdvd⟩
    rw [show (30 : ℕ) = 2 * (3 * 5) by decide] at hdvd
    rcases hq.dvd_mul.mp hdvd with h2 | h15
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
    · rcases hq.dvd_mul.mp h15 with h3 | h5
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h3))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h5))
  · rintro (rfl | rfl | rfl) <;> decide

private lemma factorization_thirty_of_prime {p : ℕ} (hp : p.Prime) (hd1 : p ∣ 30)
    (hd2 : ¬ p ^ 2 ∣ 30) : (30 : ℕ).factorization p = 1 := by
  have h1 : 1 ≤ (30 : ℕ).factorization p :=
    (hp.pow_dvd_iff_le_factorization (by decide)).mp (by simpa using hd1)
  have h2 : ¬ 2 ≤ (30 : ℕ).factorization p :=
    mt (hp.pow_dvd_iff_le_factorization (by decide)).mpr hd2
  omega

/-- In `cleanGraph₂ (ZMod 30)`, there exists a vertex (specifically `(6, 1)`) of degree `27`, which
lies outside `{2 ^ 3 - 2, 2 ^ 3 - 1, 2 ^ 3 - 3 + φ(30), 2 ^ 3 - 2 + φ(30)}`. -/
theorem exists_degree_cleanGraph₂_zmod_thirty_eq_twentySeven :
    ∃ v : nonzeroIdempotents (ZMod 30) × (ZMod 30)ˣ,
      (cleanGraph₂ (ZMod 30)).degree v = 27 ∧
        (cleanGraph₂ (ZMod 30)).degree v ∉
          ({2 ^ 3 - 2, 2 ^ 3 - 1, 2 ^ 3 - 3 + Nat.totient 30,
            2 ^ 3 - 2 + Nat.totient 30} : Set ℕ) := by
  let e6 : nonzeroIdempotents (ZMod 30) :=
    ⟨6, by rw [mem_nonzeroIdempotents_iff, IsIdempotentElem]; decide⟩
  have hp5 : 5 ∈ (30 : ℕ).primeFactors := by rw [primeFactors_thirty_eq]; decide
  have hsupp : idempotentPrimeSupport 30 e6 = {⟨5, hp5⟩} := by
    ext ⟨q, hq⟩
    rw [mem_idempotentPrimeSupport_iff, Finset.mem_singleton, Subtype.mk.injEq]
    change ZMod.castHom (Nat.ordProj_dvd 30 q) (ZMod (q ^ (30 : ℕ).factorization q))
      (6 : ZMod 30) = 1 ↔ q = 5
    rw [map_ofNat]
    have hq_mem : q = 2 ∨ q = 3 ∨ q = 5 := by
      have hq' := hq
      rw [primeFactors_thirty_eq] at hq'
      simpa using hq'
    rcases hq_mem with rfl | rfl | rfl
    · rw [factorization_thirty_of_prime Nat.prime_two (by decide) (by decide)]; decide
    · rw [factorization_thirty_of_prime (by decide) (by decide) (by decide)]; decide
    · rw [factorization_thirty_of_prime (by decide) (by decide) (by decide)]; decide
  have hsi : ((1 : (ZMod 30)ˣ) : ZMod 30) ∈ selfInverseSet (ZMod 30) := by
    rw [mem_selfInverseSet_iff]; decide
  have hdeg : (cleanGraph₂ (ZMod 30)).degree (e6, 1) = 27 := by
    rw [degree_cleanGraph₂_zmod, primeFactors_thirty_card, totient_thirty]
    simp only [hsi, ↓reduceIte, hsupp, Finset.card_singleton, cleanDegreeSelfInv_def]
    decide
  refine ⟨(e6, 1), hdeg, ?_⟩
  rw [hdeg, totient_thirty]
  simp

/-- Exact radical evaluation of the Sombor index of `cleanGraph₂ (ZMod 30)`. -/
theorem somborIndex_cleanGraph₂_zmod_thirty :
    (cleanGraph₂ (ZMod 30)).somborIndex =
      3230 * Real.sqrt 2 + 1092 * Real.sqrt 5 + 84 * Real.sqrt 17 + 240 * Real.sqrt 37 +
        36 * Real.sqrt 85 + 12 * Real.sqrt 205 + 72 * Real.sqrt 898 + 48 * Real.sqrt 953 +
        96 * Real.sqrt 1513 := by
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [somborIndex_cleanGraph₂_zmod_eq_selfInverseCount, primeFactors_thirty_card, totient_thirty,
    selfInverseCount_thirty, cleanGraph₂SomborClosedForm_def, hIcc]
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, not_false_eq_true,
    or_self, Finset.sum_insert, Finset.sum_singleton]
  norm_num [Nat.choose, cleanDegreeSelfInv_def, cleanDegreeNonSelfInv_def]
  rw [somborWeight_eq_mul_sqrt 27 28 1 1513 (by norm_num) (by norm_num),
    somborWeight_eq_mul_sqrt 27 13 1 898 (by norm_num) (by norm_num),
    somborWeight_eq_mul_sqrt 13 27 1 898 (by norm_num) (by norm_num),
    somborWeight_eq_mul_sqrt 27 14 5 37 (by norm_num) (by norm_num),
    somborWeight_eq_mul_sqrt 28 14 14 5 (by norm_num) (by norm_num),
    somborWeight_eq_mul_sqrt 14 28 14 5 (by norm_num) (by norm_num),
    somborWeight_eq_mul_sqrt 13 28 1 953 (by norm_num) (by norm_num),
    somborWeight_eq_mul_sqrt 27 6 3 85 (by norm_num) (by norm_num),
    somborWeight_eq_mul_sqrt 6 27 3 85 (by norm_num) (by norm_num),
    somborWeight_eq_mul_sqrt 28 7 7 17 (by norm_num) (by norm_num),
    somborWeight_eq_mul_sqrt 7 28 7 17 (by norm_num) (by norm_num),
    somborWeight_eq_mul_sqrt 13 6 1 205 (by norm_num) (by norm_num),
    somborWeight_eq_mul_sqrt 6 13 1 205 (by norm_num) (by norm_num),
    somborWeight_eq_mul_sqrt 14 7 7 5 (by norm_num) (by norm_num),
    somborWeight_eq_mul_sqrt 7 14 7 5 (by norm_num) (by norm_num)]
  ring

private lemma somborIndex_cleanGraph₂_zmod_thirty_ge :
    (6706 : ℝ) ≤ (cleanGraph₂ (ZMod 30)).somborIndex := by
  rw [somborIndex_cleanGraph₂_zmod_thirty]
  have hs2 : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs5 : (2 : ℝ) ≤ Real.sqrt 5 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hrest : (0 : ℝ) ≤ 84 * Real.sqrt 17 + 240 * Real.sqrt 37 + 36 * Real.sqrt 85 +
      12 * Real.sqrt 205 + 72 * Real.sqrt 898 + 48 * Real.sqrt 953 + 96 * Real.sqrt 1513 := by
    positivity
  linarith

/-- At `n = 30`, the Sombor index of `cleanGraph₂ (ZMod 30)` differs from
`paperTheoremFormula 3 (Nat.totient 30) (Fintype.card (selfInverseSet (ZMod 30)))`. -/
theorem somborIndex_cleanGraph₂_zmod_thirty_ne_paperTheoremFormula :
    (cleanGraph₂ (ZMod 30)).somborIndex ≠
      paperTheoremFormula 3 (Nat.totient 30) (Fintype.card (selfInverseSet (ZMod 30))) := by
  have hge := somborIndex_cleanGraph₂_zmod_thirty_ge
  rw [totient_thirty, card_selfInverseSet_zmod_eq_selfInverseCount, selfInverseCount_thirty,
    paperTheoremFormula_def]
  norm_num
  have hs2 : Real.sqrt 2 ≤ (3 / 2 : ℝ) := by rw [Real.sqrt_le_iff]; norm_num
  have hs205 : Real.sqrt 205 ≤ 15 := by rw [Real.sqrt_le_iff]; norm_num
  have hs245 : Real.sqrt 245 ≤ 16 := by rw [Real.sqrt_le_iff]; norm_num
  have hs365 : Real.sqrt 365 ≤ 20 := by rw [Real.sqrt_le_iff]; norm_num
  intro h
  linarith

/-- The Sombor index of `cleanGraph₂ (ZMod 30)` differs from the displayed radical sum
`2606 * √2 + 28 * √5 + 24 * √205 + 96 * √365`. -/
theorem somborIndex_cleanGraph₂_zmod_thirty_ne_example_display :
    (cleanGraph₂ (ZMod 30)).somborIndex ≠
      2606 * Real.sqrt 2 + 28 * Real.sqrt 5 + 24 * Real.sqrt 205 + 96 * Real.sqrt 365 := by
  have hge := somborIndex_cleanGraph₂_zmod_thirty_ge
  have hs2 : Real.sqrt 2 ≤ (3 / 2 : ℝ) := by rw [Real.sqrt_le_iff]; norm_num
  have hs5 : Real.sqrt 5 ≤ 3 := by rw [Real.sqrt_le_iff]; norm_num
  have hs205 : Real.sqrt 205 ≤ 15 := by rw [Real.sqrt_le_iff]; norm_num
  have hs365 : Real.sqrt 365 ≤ 20 := by rw [Real.sqrt_le_iff]; norm_num
  intro h
  linarith

/-- Joint specialization of `somborIndex_cleanGraph₂_zmod_prod_prime_pow` (with `![2, 3, 5]`) and
`somborIndex_cleanGraph₂_zmod_two_pow_mul_prod_odd_prime_pow` (with `m = 1` and `![3, 5]`) at
`n = 30`, confirming that all factorization hypotheses hold simultaneously on a three-prime modulus
and yield `cleanGraph₂SomborClosedForm 3 8 4`. -/
theorem somborIndex_cleanGraph₂_zmod_thirty_factorizations :
    (2 ≤ 3 ∧
      (∀ i : Fin 3, (![2, 3, 5] i).Prime) ∧
      Function.Injective (![2, 3, 5] : Fin 3 → ℕ) ∧
      (∀ i : Fin 3, 0 < (![1, 1, 1] : Fin 3 → ℕ) i) ∧
      (30 : ℕ) = ∏ i : Fin 3, (![2, 3, 5] i) ^ (![1, 1, 1] i)) ∧
    ((∀ i : Fin 2, (![3, 5] i).Prime) ∧
      (∀ i : Fin 2, (![3, 5] i) ≠ 2) ∧
      Function.Injective (![3, 5] : Fin 2 → ℕ) ∧
      (∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℕ) i) ∧
      (30 : ℕ) = 2 ^ 1 * ∏ i : Fin 2, (![3, 5] i) ^ (![1, 1] i)) ∧
    (cleanGraph₂ (ZMod 30)).somborIndex = cleanGraph₂SomborClosedForm 3 8 4 := by
  have hp3 : ∀ i : Fin 3, (![2, 3, 5] i).Prime := fun i ↦ by fin_cases i <;> decide
  have hinj3 : Function.Injective (![2, 3, 5] : Fin 3 → ℕ) := by decide
  have hα3 : ∀ i : Fin 3, 0 < (![1, 1, 1] : Fin 3 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have h30_prod : (30 : ℕ) = ∏ i : Fin 3, (![2, 3, 5] i) ^ (![1, 1, 1] i) := by decide
  have hp2 : ∀ i : Fin 2, (![3, 5] i).Prime := fun i ↦ by fin_cases i <;> decide
  have hp2_ne : ∀ i : Fin 2, (![3, 5] i) ≠ 2 := fun i ↦ by fin_cases i <;> decide
  have hinj2 : Function.Injective (![3, 5] : Fin 2 → ℕ) := by decide
  have hα2 : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have h30_odd : (30 : ℕ) = 2 ^ 1 * ∏ i : Fin 2, (![3, 5] i) ^ (![1, 1] i) := by decide
  have h_eq2 :=
    somborIndex_cleanGraph₂_zmod_two_pow_mul_prod_odd_prime_pow hp2 hp2_ne hinj2 hα2 h30_odd
  rw [totient_thirty] at h_eq2
  norm_num at h_eq2
  exact ⟨⟨by decide, hp3, hinj3, hα3, h30_prod⟩, ⟨hp2, hp2_ne, hinj2, hα2, h30_odd⟩, h_eq2⟩

end ConcreteEvaluations

end Papers.arxiv_2505_10090
