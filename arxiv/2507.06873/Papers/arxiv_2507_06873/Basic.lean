module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan L. Merzel, Ján Mináč, Tung T.
   Nguyen, Nguyễn Duy Tân, "On divisibility relation graphs", arXiv:2507.06873,
   https://arxiv.org/abs/2507.06873v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2507_06873.Defs
public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Finset.Sort
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Set.Card

/-!
# Divisibility Relation Graphs: Equivalent Interpretations and Structural Isomorphisms

Structural characterizations and canonical isomorphisms for divisibility relation graphs $D_n$
(`divisibilityGraph n`) under standard Lean axioms, built on `Papers.arxiv_2507_06873.Defs`,
`Order.comparabilityGraph`, and `PaperLib.FieldTheory.Finite.SubfieldLattice`:
1. `canonicalPrimeFactors`, `factorizationType`, and
   `canonicalPrimeFactors_and_factorizationType_unique`.
2. Poset and graph isomorphisms with chain products and `exponentBox`, invariance under $F(n)$,
   and `(divisibilityGraph n).IsComparabilityGraph`.
3. Isomorphisms with `IntermediateField K L`, `Subfield (GaloisField p n)`, and `Subfield L`
   (`Nat.card L = p ^ n`), plus vertex degrees of $D_{36} \cong L(\mathbb{F}_{2^{36}})$.
4. Modulo-$2$ binomial adjacency matrix of $D_n$ for squarefree $n$ via Lucas's theorem.
-/

public section

namespace Papers.arxiv_2507_06873

open Finset BigOperators
open scoped Papers.arxiv_2507_06873

/-! ### 1. Canonical prime factorization and factorization type $F(n)$ -/

section FactorizationType

/-- Ordering on prime factors of `n`: first by exponent `n.factorization`, then by prime value. -/
@[expose] def primeFactorRel (n : ℕ) (p q : ℕ) : Prop :=
  n.factorization p < n.factorization q ∨ (n.factorization p = n.factorization q ∧ p ≤ q)

/-- Decidability of `primeFactorRel n`. -/
scoped instance instDecidableRelPrimeFactorRel (n : ℕ) : DecidableRel (primeFactorRel n) :=
  fun p q ↦ inferInstanceAs
    (Decidable (n.factorization p < n.factorization q ∨
      (n.factorization p = n.factorization q ∧ p ≤ q)))

scoped instance instIsTransPrimeFactorRel (n : ℕ) : IsTrans ℕ (primeFactorRel n) where
  trans _ _ _ hab hbc := by dsimp [primeFactorRel] at hab hbc ⊢; omega

scoped instance instAntisymmPrimeFactorRel (n : ℕ) : Std.Antisymm (primeFactorRel n) where
  antisymm _ _ hab hba := by dsimp [primeFactorRel] at hab hba; omega

scoped instance instTotalPrimeFactorRel (n : ℕ) : Std.Total (primeFactorRel n) where
  total _ _ := by dsimp [primeFactorRel]; omega

/-- The distinct prime factors of `n`, ordered by nondecreasing exponent and then prime value. -/
@[expose] def canonicalPrimeFactors (n : ℕ) : List ℕ :=
  n.primeFactors.sort (primeFactorRel n)

/-- Explicit definition of `canonicalPrimeFactors`. -/
theorem canonicalPrimeFactors_def (n : ℕ) :
    canonicalPrimeFactors n = n.primeFactors.sort (primeFactorRel n) := rfl

@[simp] theorem nodup_canonicalPrimeFactors (n : ℕ) : (canonicalPrimeFactors n).Nodup :=
  Finset.sort_nodup _ _

@[simp, grind =] theorem mem_canonicalPrimeFactors {n p : ℕ} :
    p ∈ canonicalPrimeFactors n ↔ p ∈ n.primeFactors :=
  Finset.mem_sort _

@[simp] theorem toFinset_canonicalPrimeFactors (n : ℕ) :
    (canonicalPrimeFactors n).toFinset = n.primeFactors :=
  Finset.sort_toFinset _ _

@[simp, grind =] theorem length_canonicalPrimeFactors (n : ℕ) :
    (canonicalPrimeFactors n).length = ArithmeticFunction.cardDistinctFactors n := by
  rw [canonicalPrimeFactors, Finset.length_sort,
    ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]

/-- Equivalently, `(canonicalPrimeFactors n).length = n.primeFactors.card`. -/
theorem length_canonicalPrimeFactors_eq_card_primeFactors (n : ℕ) :
    (canonicalPrimeFactors n).length = n.primeFactors.card :=
  Finset.length_sort _

private theorem pairwise_primeFactorRel_canonicalPrimeFactors (n : ℕ) :
    (canonicalPrimeFactors n).Pairwise (primeFactorRel n) :=
  Finset.pairwise_sort _ _

/-- Exponents along `canonicalPrimeFactors n` are nondecreasing with index. -/
theorem factorization_get_canonicalPrimeFactors_mono {n : ℕ} :
    Monotone (fun i : Fin (canonicalPrimeFactors n).length ↦
      n.factorization ((canonicalPrimeFactors n).get i)) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hrel := List.pairwise_iff_get.mp
      (pairwise_primeFactorRel_canonicalPrimeFactors n) i j hlt
    simp only [List.get_eq_getElem, primeFactorRel] at hrel ⊢; omega

/-- Equal-exponent entries in `canonicalPrimeFactors n` strictly increase in prime value. -/
theorem canonicalPrimeFactors_get_lt_of_factorization_eq {n : ℕ}
    {i j : Fin (canonicalPrimeFactors n).length} (hij : i < j)
    (heq : n.factorization ((canonicalPrimeFactors n).get i) =
      n.factorization ((canonicalPrimeFactors n).get j)) :
    (canonicalPrimeFactors n).get i < (canonicalPrimeFactors n).get j := by
  have hrel := List.pairwise_iff_get.mp
    (pairwise_primeFactorRel_canonicalPrimeFactors n) i j hij
  have hne : (canonicalPrimeFactors n).get i ≠ (canonicalPrimeFactors n).get j :=
    (List.nodup_iff_injective_get.mp (nodup_canonicalPrimeFactors n)).ne hij.ne
  simp only [List.get_eq_getElem, primeFactorRel] at hrel heq hne ⊢; omega

/-- Every entry of `canonicalPrimeFactors n` is prime. -/
theorem prime_of_mem_canonicalPrimeFactors {n p : ℕ} (hp : p ∈ canonicalPrimeFactors n) :
    p.Prime :=
  Nat.prime_of_mem_primeFactors (mem_canonicalPrimeFactors.mp hp)

/-- Canonical prime-power product reconstruction for `0 < n`. -/
theorem prod_canonicalPrimeFactors_pow_factorization {n : ℕ} (hn : 0 < n) :
    ((canonicalPrimeFactors n).map (fun p ↦ p ^ n.factorization p)).prod = n := by
  rw [← List.prod_toFinset _ (nodup_canonicalPrimeFactors n), toFinset_canonicalPrimeFactors]
  exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm

/-- The factorization type $F(n) = (a_1, \ldots, a_d)$ of `n`. -/
@[expose] def factorizationType (n : ℕ) : List ℕ :=
  (canonicalPrimeFactors n).map n.factorization

/-- Explicit definition of `factorizationType`. -/
theorem factorizationType_def (n : ℕ) :
    factorizationType n = (canonicalPrimeFactors n).map n.factorization := rfl

@[simp, grind =] theorem length_factorizationType (n : ℕ) :
    (factorizationType n).length = ArithmeticFunction.cardDistinctFactors n := by
  rw [factorizationType, List.length_map, length_canonicalPrimeFactors]

/-- The factorization type `factorizationType n` is sorted in nondecreasing order. -/
theorem sortedLE_factorizationType (n : ℕ) : (factorizationType n).SortedLE := by
  rw [List.sortedLE_iff_pairwise, factorizationType, List.pairwise_map]
  refine (pairwise_primeFactorRel_canonicalPrimeFactors n).imp fun h ↦ ?_
  dsimp [primeFactorRel] at h; omega

/-- Pairwise `(· ≤ ·)` form of sortedness for `factorizationType n`. -/
theorem pairwise_le_factorizationType (n : ℕ) : (factorizationType n).Pairwise (· ≤ ·) :=
  (sortedLE_factorizationType n).pairwise

/-- Every exponent in `factorizationType n` is at least `1`. -/
theorem one_le_of_mem_factorizationType {n a : ℕ} (ha : a ∈ factorizationType n) : 1 ≤ a := by
  rw [factorizationType, List.mem_map] at ha; rcases ha with ⟨p, hp, rfl⟩
  rw [mem_canonicalPrimeFactors, Nat.mem_primeFactors] at hp
  exact hp.1.factorization_pos_of_dvd hp.2.2 hp.2.1

/-- The sum of `factorizationType n` equals $\Omega(n)$ (`ArithmeticFunction.cardFactors n`). -/
theorem sum_factorizationType_eq_cardFactors (n : ℕ) :
    (factorizationType n).sum = ArithmeticFunction.cardFactors n := by
  rw [factorizationType, ← List.sum_toFinset _ (nodup_canonicalPrimeFactors n),
    toFinset_canonicalPrimeFactors, ArithmeticFunction.cardFactors_eq_sum_factorization,
    Finsupp.sum, Nat.support_factorization]

private theorem factorization_prod_prime_pow_apply {d : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (b : Fin d → ℕ) (i : Fin d) :
    (∏ j, p j ^ b j).factorization (p i) = b i := by
  rw [Nat.factorization_prod fun j _ ↦ pow_ne_zero _ (hp j).ne_zero,
    Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · simp [(hp i).factorization_self]
  · intro j _ hji
    simp [Nat.factorization_eq_zero_of_not_dvd
      (fun h ↦ hji (hinj ((hp j).dvd_iff_eq (hp i).ne_one |>.mp h)))]
  · simp

private theorem factorization_prod_prime_pow_eq_zero_of_forall_ne {d : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (b : Fin d → ℕ) {q : ℕ} (hq : ∀ i, q ≠ p i) :
    (∏ j, p j ^ b j).factorization q = 0 := by
  by_cases hqp : q.Prime
  · rw [Nat.factorization_prod fun j _ ↦ pow_ne_zero _ (hp j).ne_zero, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [Nat.factorization_eq_zero_of_not_dvd
      (fun h ↦ hq j (((hp j).dvd_iff_eq hqp.ne_one).mp h).symm)]
  · exact Nat.factorization_eq_zero_of_not_prime _ hqp

/-- Uniqueness of `canonicalPrimeFactors n` and `factorizationType n` from any canonically
ordered prime-power decomposition $n = \prod_{i=0}^{d-1} p_i^{a_i}$ with $a_i \ge 1$. -/
theorem canonicalPrimeFactors_and_factorizationType_unique {d : ℕ} {p a : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (ha1 : ∀ i, 1 ≤ a i)
    (hamono : Monotone a) (htie : ∀ i j, i < j → a i = a j → p i < p j)
    {n : ℕ} (hn : n = ∏ i, p i ^ a i) :
    List.ofFn p = canonicalPrimeFactors n ∧ List.ofFn a = factorizationType n := by
  have hn0 : n ≠ 0 := hn ▸ Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hp i).ne_zero
  have hfac : ∀ i, n.factorization (p i) = a i :=
    fun i ↦ hn ▸ factorization_prod_prime_pow_apply hp hinj a i
  have htf : (List.ofFn p).toFinset = n.primeFactors := by
    ext q; rw [List.mem_toFinset, List.mem_ofFn, Nat.mem_primeFactors]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩; refine ⟨hp i, ?_, hn0⟩
      rw [hn]; exact dvd_trans (dvd_pow_self (p i) (Nat.ne_of_gt (ha1 i)))
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    · rintro ⟨hqp, hqdvd, _⟩; by_contra hnot; push Not at hnot
      have h0 : n.factorization q = 0 :=
        hn ▸ factorization_prod_prime_pow_eq_zero_of_forall_ne hp a (fun i ↦ (hnot i).symm)
      have hpos := hqp.factorization_pos_of_dvd hn0 hqdvd; omega
  have hpair : (List.ofFn p).Pairwise (primeFactorRel n) := by
    rw [List.pairwise_ofFn]; intro i j hij; dsimp [primeFactorRel]; rw [hfac i, hfac j]
    rcases lt_or_eq_of_le (hamono hij.le) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, (htie i j hij heq).le⟩
  have hp_eq : List.ofFn p = canonicalPrimeFactors n := by
    rw [canonicalPrimeFactors, ← htf]
    exact ((List.toFinset_sort (primeFactorRel n) (List.nodup_ofFn.mpr hinj)).mpr hpair).symm
  refine ⟨hp_eq, ?_⟩
  rw [factorizationType, ← hp_eq, List.map_ofFn]
  exact congrArg List.ofFn (funext fun i ↦ (hfac i).symm)

@[simp] theorem canonicalPrimeFactors_zero : canonicalPrimeFactors 0 = [] := by
  simp [canonicalPrimeFactors]
@[simp] theorem canonicalPrimeFactors_one : canonicalPrimeFactors 1 = [] := by
  simp [canonicalPrimeFactors]
@[simp] theorem factorizationType_zero : factorizationType 0 = [] := by simp [factorizationType]
@[simp] theorem factorizationType_one : factorizationType 1 = [] := by simp [factorizationType]

@[simp] theorem canonicalPrimeFactors_prime {p : ℕ} (hp : p.Prime) :
    canonicalPrimeFactors p = [p] := by
  rw [canonicalPrimeFactors, hp.primeFactors, Finset.sort_singleton]

@[simp] theorem factorizationType_prime {p : ℕ} (hp : p.Prime) :
    factorizationType p = [1] := by
  simp [factorizationType, canonicalPrimeFactors_prime hp, hp.factorization_self]

/-- For a prime `p` and `1 ≤ r`, `canonicalPrimeFactors (p ^ r) = [p]`. -/
theorem canonicalPrimeFactors_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    canonicalPrimeFactors (p ^ r) = [p] := by
  rw [canonicalPrimeFactors, Nat.primeFactors_prime_pow (by omega) hp, Finset.sort_singleton]

@[simp] theorem factorizationType_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    factorizationType (p ^ r) = [r] := by
  simp [factorizationType, canonicalPrimeFactors_prime_pow hp hr, hp.factorization_self]

@[simp] theorem factorizationType_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    factorizationType (p * q) = [1, 1] := by
  have hmul_pf : (p * q).primeFactors = {p, q} := by
    rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]; ext x; simp
  have hfp : (p * q).factorization p = 1 := by
    rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply, hp.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (fun h ↦ hpq ((hq.dvd_iff_eq hp.ne_one).mp h).symm)]
  have hfq : (p * q).factorization q = 1 := by
    rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply, hq.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (fun h ↦ hpq ((hp.dvd_iff_eq hq.ne_one).mp h))]
  rcases lt_trichotomy p q with hlt | rfl | hgt
  · have hsort : canonicalPrimeFactors (p * q) = [p, q] := by
      rw [canonicalPrimeFactors, hmul_pf]
      have htf : ([p, q] : List ℕ).toFinset = {p, q} := by ext x; simp
      rw [← htf, (List.toFinset_sort _ (by simp [hpq])).mpr]; simp [primeFactorRel, hfp, hfq,
        hlt.le]
    simp [factorizationType, hsort, hfp, hfq]
  · exact absurd rfl hpq
  · have hsort : canonicalPrimeFactors (p * q) = [q, p] := by
      rw [canonicalPrimeFactors, hmul_pf]
      have htf : ([q, p] : List ℕ).toFinset = {p, q} := by ext x; simp [or_comm]
      rw [← htf, (List.toFinset_sort _ (by simp [hpq.symm])).mpr]; simp [primeFactorRel, hfp, hfq,
        hgt.le]
    simp [factorizationType, hsort, hfp, hfq]

@[simp] theorem factorizationType_sq_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠
  q) :
    factorizationType (p ^ 2 * q) = [1, 2] := by
  have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
  have hmul_pf : (p ^ 2 * q).primeFactors = {q, p} := by
    rw [Nat.primeFactors_mul hp2 hq.ne_zero, Nat.primeFactors_prime_pow (by decide) hp,
      hq.primeFactors]; ext x; simp [or_comm]
  have hfp : (p ^ 2 * q).factorization p = 2 := by
    rw [Nat.factorization_mul hp2 hq.ne_zero, Finsupp.add_apply, Nat.factorization_pow,
      Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one,
      Nat.factorization_eq_zero_of_not_dvd (fun h ↦ hpq ((hq.dvd_iff_eq hp.ne_one).mp h).symm)]
  have hfq : (p ^ 2 * q).factorization q = 1 := by
    rw [Nat.factorization_mul hp2 hq.ne_zero, Finsupp.add_apply, Nat.factorization_pow,
      Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd (fun h ↦ hpq ((hp.dvd_iff_eq hq.ne_one).mp h)),
      mul_zero, zero_add, hq.factorization_self]
  have hsort : canonicalPrimeFactors (p ^ 2 * q) = [q, p] := by
    rw [canonicalPrimeFactors, hmul_pf]
    have htf : ([q, p] : List ℕ).toFinset = {q, p} := by ext x; simp
    rw [← htf, (List.toFinset_sort _ (by simp [hpq.symm])).mpr]; simp [primeFactorRel, hfp, hfq]
  simp [factorizationType, hsort, hfp, hfq]

end FactorizationType

/-! ### 2. Coordinatewise box poset, chain-product equivalence, and isomorphism invariance -/

section BoxAndChainProd

/-- Canonical order isomorphism between `exponentBox a` and `(i : Fin d) → Fin (a i + 1)`. -/
@[expose] def exponentBoxOrderIsoChainProd {d : ℕ} (a : Fin d → ℕ) :
    exponentBox a ≃o ((i : Fin d) → Fin (a i + 1)) where
  toEquiv :=
    { toFun := fun α i ↦ ⟨(α.1 i).toNat, by have h := α.2 i; omega⟩
      invFun := fun β ↦ ⟨fun i ↦ ((β i : ℕ) : ℤ), fun i ↦
        ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (Nat.le_of_lt_succ (β i).isLt)⟩⟩
      left_inv := fun α ↦ by ext i; exact Int.toNat_of_nonneg (α.2 i).1
      right_inv := fun β ↦ by ext i; simp }
  map_rel_iff' := by
    intro α β; simp only [Equiv.coe_fn_mk, Pi.le_def, Fin.le_def]
    change (∀ i, (α.1 i).toNat ≤ (β.1 i).toNat) ↔ ∀ i, α.1 i ≤ β.1 i
    refine forall_congr' fun i ↦ ?_; have hα := (α.2 i).1; have hβ := (β.2 i).1; omega

@[simp, grind =] theorem coe_exponentBoxOrderIsoChainProd_apply {d : ℕ} (a : Fin d → ℕ)
    (α : exponentBox a) (i : Fin d) :
    ((exponentBoxOrderIsoChainProd a α i : Fin (a i + 1)) : ℕ) = (α.1 i).toNat := rfl

@[simp, grind =] theorem coe_exponentBoxOrderIsoChainProd_symm_apply {d : ℕ} (a : Fin d → ℕ)
    (β : (i : Fin d) → Fin (a i + 1)) (i : Fin d) :
    (((exponentBoxOrderIsoChainProd a).symm β : exponentBox a).1 i) = ((β i : ℕ) : ℤ) := rfl

/-- Scoped finite type instance on `exponentBox a` induced by `exponentBoxOrderIsoChainProd a`. -/
scoped instance instFintypeExponentBox {d : ℕ} (a : Fin d → ℕ) : Fintype (exponentBox a) :=
  Fintype.ofEquiv ((i : Fin d) → Fin (a i + 1)) (exponentBoxOrderIsoChainProd a).symm.toEquiv

private theorem factorization_dvd_prod_prime_pow_le {d : ℕ} {p a : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {n m : ℕ} (hn : n = ∏ i, p i ^ a i)
    (hmn : m ∣ n) :
    (∀ i, m.factorization (p i) ≤ a i) ∧ (∀ q, (∀ i, q ≠ p i) → m.factorization q = 0) := by
  have hn0 : n ≠ 0 := hn ▸ Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hp j).ne_zero
  have hm0 := ne_zero_of_dvd_ne_zero hn0 hmn
  have hle := (Nat.factorization_le_iff_dvd hm0 hn0).mpr hmn
  refine ⟨fun i ↦ ?_, fun q hq ↦ ?_⟩
  · have h1 := hle (p i)
    have h2 : n.factorization (p i) = a i := hn ▸ factorization_prod_prime_pow_apply hp hinj a i
    omega
  · have h1 := hle q
    have h2 : n.factorization q = 0 :=
      hn ▸ factorization_prod_prime_pow_eq_zero_of_forall_ne hp a hq
    omega

/-- Order isomorphism `DivisorPoset n ≃o ((i : Fin d) → Fin (a i + 1))` for $n = \prod_i p_i^{a_i}$
with distinct primes $p_i$. -/
def divisorPosetOrderIsoChainProd {d : ℕ} {p a : Fin d → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) {n : ℕ} (hn : n = ∏ i, p i ^ a i) :
    DivisorPoset n ≃o ((i : Fin d) → Fin (a i + 1)) where
  toEquiv :=
    { toFun := fun m i ↦ ⟨(m.val : ℕ).factorization (p i), Nat.lt_succ_of_le
        ((factorization_dvd_prod_prime_pow_le hp hinj hn (Nat.dvd_of_mem_divisors m.val.2)).1 i)⟩
      invFun := fun α ↦ ⟨⟨∏ i, p i ^ (α i : ℕ), by
        rw [Nat.mem_divisors, hn]
        exact ⟨Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦
          Nat.pow_dvd_pow (p i) (Nat.le_of_lt_succ (α i).isLt),
          Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hp j).ne_zero⟩⟩⟩
      left_inv := fun m ↦ by
        ext; dsimp only
        have hn0 : n ≠ 0 := hn ▸ Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hp j).ne_zero
        have hm_dvd : (m.val : ℕ) ∣ n := Nat.dvd_of_mem_divisors m.val.2
        have hprod0 : (∏ i, p i ^ (m.val : ℕ).factorization (p i)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hp j).ne_zero
        refine Nat.eq_of_factorization_eq hprod0 (ne_zero_of_dvd_ne_zero hn0 hm_dvd) fun q ↦ ?_
        by_cases hq : ∃ i, q = p i
        · rcases hq with ⟨i, rfl⟩; exact factorization_prod_prime_pow_apply hp hinj _ i
        · push Not at hq; rw [factorization_prod_prime_pow_eq_zero_of_forall_ne hp _ hq,
            (factorization_dvd_prod_prime_pow_le hp hinj hn hm_dvd).2 q hq]
      right_inv := fun α ↦ by
        ext i; exact factorization_prod_prime_pow_apply hp hinj (fun j ↦ (α j : ℕ)) i }
  map_rel_iff' := by
    intro x y; simp only [Equiv.coe_fn_mk, Pi.le_def, Fin.le_def, DivisorPoset.le_iff]
    have hn0 : n ≠ 0 := hn ▸ Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hp j).ne_zero
    have hx_dvd : (x.val : ℕ) ∣ n := Nat.dvd_of_mem_divisors x.val.2
    have hy_dvd : (y.val : ℕ) ∣ n := Nat.dvd_of_mem_divisors y.val.2
    rw [← Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hn0 hx_dvd)
      (ne_zero_of_dvd_ne_zero hn0 hy_dvd), Finsupp.le_def]
    refine ⟨fun h q ↦ ?_, fun h i ↦ h (p i)⟩
    by_cases hq : ∃ i, q = p i
    · rcases hq with ⟨i, rfl⟩; exact h i
    · push Not at hq; rw [(factorization_dvd_prod_prime_pow_le hp hinj hn hx_dvd).2 q hq]
      exact Nat.zero_le _

@[simp, grind =] theorem coe_divisorPosetOrderIsoChainProd_apply {d : ℕ} {p a : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {n : ℕ} (hn : n = ∏ i, p i ^ a i)
    (m : DivisorPoset n) (i : Fin d) :
    ((divisorPosetOrderIsoChainProd hp hinj hn m i : Fin (a i + 1)) : ℕ) =
      (m.val : ℕ).factorization (p i) := by
  dsimp only [divisorPosetOrderIsoChainProd]; convert rfl

@[simp, grind =] theorem coe_divisorPosetOrderIsoChainProd_symm_apply {d : ℕ} {p a : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {n : ℕ} (hn : n = ∏ i, p i ^ a i)
    (α : (i : Fin d) → Fin (a i + 1)) :
    (((divisorPosetOrderIsoChainProd hp hinj hn).symm α).val : ℕ) = ∏ i, p i ^ (α i : ℕ) := by
  let y := (divisorPosetOrderIsoChainProd hp hinj hn).symm α
  have hn0 : n ≠ 0 := hn ▸ Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hp j).ne_zero
  have hy_dvd : (y.val : ℕ) ∣ n := Nat.dvd_of_mem_divisors y.val.2
  have hprod0 : (∏ i, p i ^ (α i : ℕ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hp j).ne_zero
  refine Nat.eq_of_factorization_eq (ne_zero_of_dvd_ne_zero hn0 hy_dvd) hprod0 fun q ↦ ?_
  by_cases hq : ∃ i, q = p i
  · rcases hq with ⟨i, rfl⟩
    have happ := congr_fun ((divisorPosetOrderIsoChainProd hp hinj hn).apply_symm_apply α) i
    have hfac : (y.val : ℕ).factorization (p i) = (α i : ℕ) := by
      have hval := congr_arg Fin.val happ
      rwa [coe_divisorPosetOrderIsoChainProd_apply hp hinj hn y i] at hval
    rw [hfac, factorization_prod_prime_pow_apply hp hinj (fun j ↦ (α j : ℕ)) i]
  · push Not at hq
    rw [(factorization_dvd_prod_prime_pow_le hp hinj hn hy_dvd).2 q hq,
      factorization_prod_prime_pow_eq_zero_of_forall_ne hp (fun j ↦ (α j : ℕ)) hq]

/-- Order isomorphism `DivisorPoset n ≃o exponentBox a` for $n = \prod_i p_i^{a_i}$. -/
def divisorPosetOrderIsoExponentBox {d : ℕ} {p a : Fin d → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) {n : ℕ} (hn : n = ∏ i, p i ^ a i) :
    DivisorPoset n ≃o exponentBox a :=
  (divisorPosetOrderIsoChainProd hp hinj hn).trans (exponentBoxOrderIsoChainProd a).symm

@[simp, grind =] theorem coe_divisorPosetOrderIsoExponentBox_apply {d : ℕ} {p a : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {n : ℕ} (hn : n = ∏ i, p i ^ a i)
    (m : DivisorPoset n) (i : Fin d) :
    ((divisorPosetOrderIsoExponentBox hp hinj hn m : exponentBox a).1 i) =
      ((m.val : ℕ).factorization (p i) : ℤ) := by
  simp [divisorPosetOrderIsoExponentBox]

@[simp, grind =] theorem coe_divisorPosetOrderIsoExponentBox_symm_apply {d : ℕ} {p a : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {n : ℕ} (hn : n = ∏ i, p i ^ a i)
    (α : exponentBox a) :
    (((divisorPosetOrderIsoExponentBox hp hinj hn).symm α).val : ℕ) =
      ∏ i, p i ^ (α.1 i).toNat := by
  simp [divisorPosetOrderIsoExponentBox]

/-- Graph isomorphism between `divisibilityGraph n` and the comparability graph of the chain product
`(i : Fin d) → Fin (a i + 1)`. -/
def divisibilityGraphIsoChainProd {d : ℕ} {p a : Fin d → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) {n : ℕ} (hn : n = ∏ i, p i ^ a i) :
    divisibilityGraph n ≃g Order.comparabilityGraph ((i : Fin d) → Fin (a i + 1)) :=
  (divisibilityGraphIsoComparability n).trans
    (comparabilityGraphIsoOfOrderIso (divisorPosetOrderIsoChainProd hp hinj hn))

/-- Graph isomorphism between `divisibilityGraph n` and the comparability graph of
`exponentBox a`. -/
def divisibilityGraphIsoExponentBox {d : ℕ} {p a : Fin d → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) {n : ℕ} (hn : n = ∏ i, p i ^ a i) :
    divisibilityGraph n ≃g Order.comparabilityGraph (exponentBox a) :=
  (divisibilityGraphIsoComparability n).trans
    (comparabilityGraphIsoOfOrderIso (divisorPosetOrderIsoExponentBox hp hinj hn))

/-- Canonical prime-power product indexed by `Fin (factorizationType n).length`. -/
theorem prod_canonicalPrimeFactors_fin {n : ℕ} (hn : 0 < n) :
    n = ∏ i : Fin (factorizationType n).length,
      (canonicalPrimeFactors n).get (i.cast (by simp [factorizationType])) ^
        (factorizationType n).get i := by
  refine (prod_canonicalPrimeFactors_pow_factorization hn).symm.trans ?_
  let l := (canonicalPrimeFactors n).map (fun p ↦ p ^ n.factorization p)
  change l.prod = _
  rw [← List.ofFn_get l, List.prod_ofFn]
  have hlen : l.length = (factorizationType n).length := by simp [l, factorizationType]
  refine Finset.prod_bij (fun i _ ↦ i.cast hlen) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
    (fun j _ ↦ ⟨j.cast hlen.symm, Finset.mem_univ _, by ext; simp⟩) fun i _ ↦ ?_
  simp only [l, factorizationType, List.get_eq_getElem, List.getElem_map]; rfl

/-- Canonical order isomorphism from `DivisorPoset n` (`0 < n`) to the chain product indexed by
`factorizationType n`. -/
def divisorPosetOrderIsoCanonicalChainProd {n : ℕ} (hn : 0 < n) :
    DivisorPoset n ≃o ((i : Fin (factorizationType n).length) →
      Fin ((factorizationType n).get i + 1)) :=
  divisorPosetOrderIsoChainProd
    (p := fun i : Fin (factorizationType n).length ↦
      (canonicalPrimeFactors n).get (i.cast (by simp [factorizationType])))
    (a := (factorizationType n).get)
    (fun i ↦ prime_of_mem_canonicalPrimeFactors (List.get_mem _ _))
    (fun i j hij ↦ Fin.ext (by
      simpa using congr_arg Fin.val
        ((List.nodup_iff_injective_get.mp (nodup_canonicalPrimeFactors n)) hij)))
    (prod_canonicalPrimeFactors_fin hn)

/-- Canonical graph isomorphism between `divisibilityGraph n` (`0 < n`) and the comparability graph
of the chain product indexed by `factorizationType n`. -/
def divisibilityGraphIsoCanonicalChainProd {n : ℕ} (hn : 0 < n) :
    divisibilityGraph n ≃g
      Order.comparabilityGraph ((i : Fin (factorizationType n).length) →
        Fin ((factorizationType n).get i + 1)) :=
  (divisibilityGraphIsoComparability n).trans
    (comparabilityGraphIsoOfOrderIso (divisorPosetOrderIsoCanonicalChainProd hn))

/-- Canonical graph isomorphism between `divisibilityGraph n` (`0 < n`) and the comparability graph
of `exponentBox (factorizationType n).get`. -/
def divisibilityGraphIsoCanonicalExponentBox {n : ℕ} (hn : 0 < n) :
    divisibilityGraph n ≃g Order.comparabilityGraph (exponentBox (factorizationType n).get) :=
  (divisibilityGraphIsoCanonicalChainProd hn).trans
    (comparabilityGraphIsoOfOrderIso (exponentBoxOrderIsoChainProd (factorizationType n).get).symm)

/-- Transport of the chain-product poset along an equality of exponent lists. -/
@[expose] def chainProdOrderIsoOfListEq {l₁ l₂ : List ℕ} (h : l₁ = l₂) :
    ((i : Fin l₁.length) → Fin (l₁.get i + 1)) ≃o
      ((i : Fin l₂.length) → Fin (l₂.get i + 1)) :=
  h ▸ OrderIso.refl _

/-- If `0 < m`, `0 < n`, and `factorizationType m = factorizationType n`, then
`divisibilityGraph m ≃g divisibilityGraph n`. -/
def divisibilityGraphIsoOfFactorizationTypeEq {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hF : factorizationType m = factorizationType n) :
    divisibilityGraph m ≃g divisibilityGraph n :=
  ((divisibilityGraphIsoCanonicalChainProd hm).trans
    (comparabilityGraphIsoOfOrderIso (chainProdOrderIsoOfListEq hF))).trans
    (divisibilityGraphIsoCanonicalChainProd hn).symm

private theorem isComparabilityGraph_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hH : H.IsComparabilityGraph) : G.IsComparabilityGraph := by
  rw [SimpleGraph.isComparabilityGraph_iff_exists_partialOrder] at hH ⊢
  rcases hH with ⟨inst, rfl⟩
  let po : PartialOrder V := @PartialOrder.lift V W inst e e.injective
  refine ⟨po, ?_⟩
  ext x y
  rw [@Order.comparabilityGraph_adj V po, ← e.map_rel_iff, @Order.comparabilityGraph_adj W inst]
  rfl

/-- Every divisibility relation graph `divisibilityGraph n` is a comparability graph. -/
theorem isComparabilityGraph_divisibilityGraph (n : ℕ) :
    (divisibilityGraph n).IsComparabilityGraph :=
  isComparabilityGraph_of_iso (divisibilityGraphIsoComparability n)
    (Order.isComparabilityGraph_comparabilityGraph (DivisorPoset n))

end BoxAndChainProd

/-! ### 3. Finite field subfield lattice $L(\mathbb{F}_{p^n})$ and $D_{36}$ -/

section SubfieldLattice

private def divisorPosetOrderIsoOfEq {m n : ℕ} (h : m = n) :
    DivisorPoset m ≃o DivisorPoset n :=
  h ▸ OrderIso.refl _

private theorem divisorPosetOrderIsoOfEq_val {m n : ℕ} (h : m = n) (d : DivisorPoset m) :
    ((divisorPosetOrderIsoOfEq h d).val : ℕ) = (d.val : ℕ) := by
  subst h; rfl

/-- Canonical order isomorphism `DivisorPoset (Module.finrank K L) ≃o IntermediateField K L`
for any field extension `L / K` with `L` finite. -/
noncomputable def divisorPosetOrderIsoIntermediateField (K L : Type*) [Field K] [Field L]
    [Algebra K L] [Finite L] :
    DivisorPoset (Module.finrank K L) ≃o IntermediateField K L where
  toEquiv :=
    { toFun := fun d ↦ (IntermediateField.intermediateFieldEquivDivisors K L).symm d.val
      invFun := fun E ↦ ⟨IntermediateField.intermediateFieldEquivDivisors K L E⟩
      left_inv := fun d ↦ by ext; simp
      right_inv := fun E ↦
        (IntermediateField.intermediateFieldEquivDivisors K L).symm_apply_apply E }
  map_rel_iff' := by
    intro a b
    let e := IntermediateField.intermediateFieldEquivDivisors K L
    change e.symm a.val ≤ e.symm b.val ↔ (a.val : ℕ) ∣ (b.val : ℕ)
    rw [IntermediateField.intermediateFieldEquivDivisors_le_iff,
      e.apply_symm_apply, e.apply_symm_apply]

@[simp, grind =] theorem divisorPosetOrderIsoIntermediateField_apply (K L : Type*) [Field K]
    [Field L] [Algebra K L] [Finite L] (d : DivisorPoset (Module.finrank K L)) :
    divisorPosetOrderIsoIntermediateField K L d =
      (IntermediateField.intermediateFieldEquivDivisors K L).symm d.val := by
  dsimp only [divisorPosetOrderIsoIntermediateField]; convert rfl

@[simp, grind =] theorem coe_divisorPosetOrderIsoIntermediateField_symm_apply (K L : Type*)
    [Field K] [Field L] [Algebra K L] [Finite L] (E : IntermediateField K L) :
    (((divisorPosetOrderIsoIntermediateField K L).symm E).val : ℕ) = Module.finrank K E := by
  have happ := (divisorPosetOrderIsoIntermediateField K L).apply_symm_apply E
  rw [divisorPosetOrderIsoIntermediateField_apply] at happ
  have happ' := congr_arg (IntermediateField.intermediateFieldEquivDivisors K L) happ
  rw [(IntermediateField.intermediateFieldEquivDivisors K L).apply_symm_apply] at happ'
  have hval := congr_arg Subtype.val happ'
  rwa [IntermediateField.coe_intermediateFieldEquivDivisors_apply] at hval

/-- Graph isomorphism between `divisibilityGraph (Module.finrank K L)` and the comparability graph
of `IntermediateField K L` for any field extension `L / K` with `L` finite. -/
noncomputable def divisibilityGraphIsoIntermediateField (K L : Type*) [Field K] [Field L]
    [Algebra K L] [Finite L] :
    divisibilityGraph (Module.finrank K L) ≃g Order.comparabilityGraph (IntermediateField K L) :=
  (divisibilityGraphIsoComparability (Module.finrank K L)).trans
    (comparabilityGraphIsoOfOrderIso (divisorPosetOrderIsoIntermediateField K L))

/-- Canonical order isomorphism `Subfield L ≃o IntermediateField (ZMod p) L`. -/
def subfieldOrderIsoIntermediateFieldZMod (p : ℕ) [Fact p.Prime] (L : Type*) [Field L]
    [Algebra (ZMod p) L] :
    Subfield L ≃o IntermediateField (ZMod p) L where
  toEquiv :=
    { toFun := fun S ↦
        { toSubsemiring := S.toSubsemiring
          inv_mem' := fun _ hx ↦ S.inv_mem hx
          algebraMap_mem' := fun r ↦ by
            have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
            rw [← ZMod.natCast_zmod_val r, map_natCast]; exact natCast_mem S r.val }
      invFun := fun E ↦ E.toSubfield
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  map_rel_iff' := Iff.rfl

@[simp, grind =] theorem mem_subfieldOrderIsoIntermediateFieldZMod_apply (p : ℕ) [Fact p.Prime]
    (L : Type*) [Field L] [Algebra (ZMod p) L] (S : Subfield L) (x : L) :
    x ∈ subfieldOrderIsoIntermediateFieldZMod p L S ↔ x ∈ S := by
  dsimp only [subfieldOrderIsoIntermediateFieldZMod]; convert Iff.rfl

@[simp, grind =] theorem subfieldOrderIsoIntermediateFieldZMod_symm_apply (p : ℕ) [Fact p.Prime]
    (L : Type*) [Field L] [Algebra (ZMod p) L] (E : IntermediateField (ZMod p) L) :
    (subfieldOrderIsoIntermediateFieldZMod p L).symm E = E.toSubfield := by
  dsimp only [subfieldOrderIsoIntermediateFieldZMod]; rfl

/-- Canonical order isomorphism `DivisorPoset n ≃o Subfield (GaloisField p n)` (`0 < n`). -/
noncomputable def divisorPosetOrderIsoSubfield (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    DivisorPoset n ≃o Subfield (GaloisField p n) :=
  ((divisorPosetOrderIsoOfEq (GaloisField.finrank p hn.ne').symm).trans
    (divisorPosetOrderIsoIntermediateField (ZMod p) (GaloisField p n))).trans
    (subfieldOrderIsoIntermediateFieldZMod p (GaloisField p n)).symm

@[simp, grind =] theorem mem_divisorPosetOrderIsoSubfield_apply (p : ℕ) [Fact p.Prime] {n : ℕ}
    (hn : 0 < n) (d : DivisorPoset n) (x : GaloisField p n) :
    x ∈ divisorPosetOrderIsoSubfield p hn d ↔ x ^ (p ^ (d.val : ℕ)) = x := by
  have hfin : Module.finrank (ZMod p) (GaloisField p n) = n := GaloisField.finrank p hn.ne'
  have hd := divisorPosetOrderIsoOfEq_val hfin.symm d
  have heq : divisorPosetOrderIsoSubfield p hn d =
      (IntermediateField.frobeniusPow (ZMod p) (GaloisField p n) (d.val : ℕ)).toSubfield := by
    dsimp only [divisorPosetOrderIsoSubfield, OrderIso.trans_apply]
    rw [subfieldOrderIsoIntermediateFieldZMod_symm_apply,
      divisorPosetOrderIsoIntermediateField_apply,
      IntermediateField.intermediateFieldEquivDivisors_symm_apply, hd]
  rw [heq, IntermediateField.mem_toSubfield, IntermediateField.mem_frobeniusPow, Nat.card_zmod]

/-- The subfield of `GaloisField p n` corresponding to `d : DivisorPoset n` has cardinality
`p ^ (d.val : ℕ)`. -/
theorem card_divisorPosetOrderIsoSubfield (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n)
    (d : DivisorPoset n) :
    Nat.card (divisorPosetOrderIsoSubfield p hn d) = p ^ (d.val : ℕ) := by
  have hsub : divisorPosetOrderIsoSubfield p hn d =
      (IntermediateField.frobeniusPow (ZMod p) (GaloisField p n) (d.val : ℕ)).toSubfield := by
    ext x; rw [mem_divisorPosetOrderIsoSubfield_apply, IntermediateField.mem_toSubfield,
      IntermediateField.mem_frobeniusPow, Nat.card_zmod]
  have hdvd : (d.val : ℕ) ∣ Module.finrank (ZMod p) (GaloisField p n) := by
    rw [GaloisField.finrank p hn.ne']; exact Nat.dvd_of_mem_divisors d.val.2
  rw [hsub]
  change Nat.card (IntermediateField.frobeniusPow (ZMod p) (GaloisField p n) (d.val : ℕ)) = _
  rw [IntermediateField.natCard_frobeniusPow_of_dvd hdvd, Nat.card_zmod]

/-- Induced graph isomorphism $D_n \cong L(\mathbb{F}_{p^n})$ between `divisibilityGraph n` and the
comparability graph of `Subfield (GaloisField p n)`. -/
noncomputable def divisibilityGraphIsoSubfieldLattice (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    divisibilityGraph n ≃g Order.comparabilityGraph (Subfield (GaloisField p n)) :=
  (divisibilityGraphIsoComparability n).trans
    (comparabilityGraphIsoOfOrderIso (divisorPosetOrderIsoSubfield p hn))

@[simp] theorem card_divisibilityGraphIsoSubfieldLattice_apply (p : ℕ) [Fact p.Prime] {n : ℕ}
    (hn : 0 < n) (d : n.divisors) :
    Nat.card (divisibilityGraphIsoSubfieldLattice p hn d) = p ^ (d : ℕ) :=
  card_divisorPosetOrderIsoSubfield p hn ⟨d⟩

private def subfieldOrderIsoOfRingEquiv {K L : Type*} [Field K] [Field L] (φ : K ≃+* L) :
    Subfield K ≃o Subfield L where
  toEquiv :=
    { toFun := Subfield.map φ.toRingHom
      invFun := Subfield.map φ.symm.toRingHom
      left_inv := fun S ↦ by
        ext x; simp only [Subfield.mem_map]
        exact ⟨by rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
          fun hx ↦ ⟨φ x, ⟨x, hx, rfl⟩, φ.symm_apply_apply x⟩⟩
      right_inv := fun S ↦ by
        ext x; simp only [Subfield.mem_map]
        exact ⟨by rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
          fun hx ↦ ⟨φ.symm x, ⟨x, hx, rfl⟩, φ.apply_symm_apply x⟩⟩ }
  map_rel_iff' := by
    intro S₁ S₂
    refine ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
    · rcases Subfield.mem_map.mp (h (Subfield.mem_map.mpr ⟨x, hx, rfl⟩)) with ⟨z, hz, hzx⟩
      exact φ.injective hzx ▸ hz
    · rcases Subfield.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Subfield.mem_map.mpr ⟨x, h hx, rfl⟩

/-- Induced graph isomorphism $D_n \cong L(L)$ for any finite field `L` of cardinality `p ^ n`. -/
noncomputable def divisibilityGraphIsoSubfieldLatticeOfCard (p : ℕ) [Fact p.Prime] {n : ℕ}
    (hn : 0 < n) (L : Type*) [Field L] [Finite L] (hL : Nat.card L = p ^ n) :
    divisibilityGraph n ≃g Order.comparabilityGraph (Subfield L) := by
  have hp : p.Prime := Fact.out
  have : Fintype L := Fintype.ofFinite L
  have hchar : ringChar L = p := by
    obtain ⟨m, hq_prime, hm_card⟩ := FiniteField.card L (ringChar L)
    have hdvd : ringChar L ∣ p ^ n := by
      rw [← hL, Nat.card_eq_fintype_card, hm_card]; exact dvd_pow_self _ m.prop.ne'
    exact ((hp.dvd_iff_eq hq_prime.ne_one).mp (hq_prime.dvd_of_dvd_pow hdvd)).symm
  have : CharP L p := hchar ▸ ringChar.charP L
  let : Algebra (ZMod p) L := ZMod.algebra L p
  let φ : L ≃+* GaloisField p n := (GaloisField.algEquivGaloisField p n hL).toRingEquiv
  exact (divisibilityGraphIsoSubfieldLattice p hn).trans
    (comparabilityGraphIsoOfOrderIso (subfieldOrderIsoOfRingEquiv φ).symm)

/-- Under `divisorPosetOrderIsoSubfield p hn`, `1` maps to the prime subfield `⊥`. -/
theorem divisorPosetOrderIsoSubfield_one_eq_bot (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    divisorPosetOrderIsoSubfield p hn ⟨⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩⟩ = ⊥ := by
  apply (subfieldOrderIsoIntermediateFieldZMod p (GaloisField p n)).injective
  rw [OrderIso.map_bot]; ext x
  rw [mem_subfieldOrderIsoIntermediateFieldZMod_apply, mem_divisorPosetOrderIsoSubfield_apply]
  change x ^ (p ^ 1) = x ↔ x ∈ (⊥ : IntermediateField (ZMod p) (GaloisField p n))
  have hcardp : p ^ 1 = Nat.card (ZMod p) ^ 1 := by rw [Nat.card_zmod]
  rw [hcardp, ← IntermediateField.mem_frobeniusPow, IntermediateField.frobeniusPow_one]

/-- Under `divisorPosetOrderIsoSubfield p hn`, `n` maps to the whole field `⊤`. -/
theorem divisorPosetOrderIsoSubfield_self_eq_top (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    divisorPosetOrderIsoSubfield p hn ⟨⟨n, Nat.mem_divisors_self n hn.ne'⟩⟩ = ⊤ := by
  apply (subfieldOrderIsoIntermediateFieldZMod p (GaloisField p n)).injective
  rw [OrderIso.map_top]; ext x
  rw [mem_subfieldOrderIsoIntermediateFieldZMod_apply, mem_divisorPosetOrderIsoSubfield_apply]
  change x ^ (p ^ n) = x ↔ x ∈ (⊤ : IntermediateField (ZMod p) (GaloisField p n))
  have hfin : Module.finrank (ZMod p) (GaloisField p n) = n := GaloisField.finrank p hn.ne'
  have hcardp : p ^ n = Nat.card (ZMod p) ^ n := by rw [Nat.card_zmod]
  have htop : IntermediateField.frobeniusPow (ZMod p) (GaloisField p n) n = ⊤ := by
    calc IntermediateField.frobeniusPow (ZMod p) (GaloisField p n) n
      _ = IntermediateField.frobeniusPow (ZMod p) (GaloisField p n)
            (Module.finrank (ZMod p) (⊤ : IntermediateField (ZMod p) (GaloisField p n))) := by
          congr 1; symm; simpa using hfin
      _ = ⊤ := IntermediateField.frobeniusPow_finrank ⊤
  rw [hcardp, ← IntermediateField.mem_frobeniusPow, htop]

/-- Scoped finite type instance on `Subfield (GaloisField p n)`. -/
noncomputable scoped instance instFintypeSubfieldGaloisField (p : ℕ) [Fact p.Prime] (n : ℕ)
    [NeZero n] : Fintype (Subfield (GaloisField p n)) :=
  Fintype.ofEquiv (DivisorPoset n)
    (divisorPosetOrderIsoSubfield p (Nat.pos_of_ne_zero (NeZero.ne n))).toEquiv

/-- Scoped decidability of adjacency in `Order.comparabilityGraph (Subfield (GaloisField p n))`. -/
noncomputable scoped instance instDecidableRelComparabilitySubfieldGaloisField (p : ℕ)
    [Fact p.Prime] (n : ℕ) :
    DecidableRel (Order.comparabilityGraph (Subfield (GaloisField p n))).Adj :=
  Classical.decRel _

private theorem degree_iso_apply {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (v : V) :
    H.degree (e v) = G.degree v := by
  classical
  have hsub : H.neighborSet (e v) ⊆ Set.range e.toEmbedding := fun w _ ↦ ⟨e.symm w, by simp⟩
  exact SimpleGraph.Embedding.degree_eq_of_neighborSet_subset_range (f := e.toEmbedding) hsub

/-- Exact vertex degrees in $D_{36}$: `1, 36` have degree `8`; `4, 9` have degree `4`;
and `2, 3, 6, 12, 18` each have degree `6`. -/
theorem degree_divisibilityGraph_36 :
    (divisibilityGraph 36).degree ⟨1, by decide⟩ = 8 ∧
    (divisibilityGraph 36).degree ⟨36, by decide⟩ = 8 ∧
    (divisibilityGraph 36).degree ⟨4, by decide⟩ = 4 ∧
    (divisibilityGraph 36).degree ⟨9, by decide⟩ = 4 ∧
    (divisibilityGraph 36).degree ⟨2, by decide⟩ = 6 ∧
    (divisibilityGraph 36).degree ⟨3, by decide⟩ = 6 ∧
    (divisibilityGraph 36).degree ⟨6, by decide⟩ = 6 ∧
    (divisibilityGraph 36).degree ⟨12, by decide⟩ = 6 ∧
    (divisibilityGraph 36).degree ⟨18, by decide⟩ = 6 := by
  decide

/-- Degree distribution on the subfield comparability graph $L(\mathbb{F}_{2^{36}})$ via
`divisibilityGraphIsoSubfieldLattice 2`. -/
theorem degree_subfieldLattice_two_36 :
    (Order.comparabilityGraph (Subfield (GaloisField 2 36))).degree
      (divisibilityGraphIsoSubfieldLattice 2 (by decide : 0 < 36) ⟨1, by decide⟩) = 8 ∧
    (Order.comparabilityGraph (Subfield (GaloisField 2 36))).degree
      (divisibilityGraphIsoSubfieldLattice 2 (by decide : 0 < 36) ⟨36, by decide⟩) = 8 ∧
    (Order.comparabilityGraph (Subfield (GaloisField 2 36))).degree
      (divisibilityGraphIsoSubfieldLattice 2 (by decide : 0 < 36) ⟨4, by decide⟩) = 4 ∧
    (Order.comparabilityGraph (Subfield (GaloisField 2 36))).degree
      (divisibilityGraphIsoSubfieldLattice 2 (by decide : 0 < 36) ⟨9, by decide⟩) = 4 ∧
    (Order.comparabilityGraph (Subfield (GaloisField 2 36))).degree
      (divisibilityGraphIsoSubfieldLattice 2 (by decide : 0 < 36) ⟨2, by decide⟩) = 6 ∧
    (Order.comparabilityGraph (Subfield (GaloisField 2 36))).degree
      (divisibilityGraphIsoSubfieldLattice 2 (by decide : 0 < 36) ⟨3, by decide⟩) = 6 ∧
    (Order.comparabilityGraph (Subfield (GaloisField 2 36))).degree
      (divisibilityGraphIsoSubfieldLattice 2 (by decide : 0 < 36) ⟨6, by decide⟩) = 6 ∧
    (Order.comparabilityGraph (Subfield (GaloisField 2 36))).degree
      (divisibilityGraphIsoSubfieldLattice 2 (by decide : 0 < 36) ⟨12, by decide⟩) = 6 ∧
    (Order.comparabilityGraph (Subfield (GaloisField 2 36))).degree
      (divisibilityGraphIsoSubfieldLattice 2 (by decide : 0 < 36) ⟨18, by decide⟩) = 6 := by
  simp only [degree_iso_apply]
  exact degree_divisibilityGraph_36

end SubfieldLattice

/-! ### 4. Squarefree adjacency matrix via Lucas's theorem modulo $2$ -/

section SquarefreeLucas

private theorem sum_range_two_pow_lt (k : ℕ) : ∑ r ∈ Finset.range k, 2 ^ r < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

private theorem testBit_add_two_mul (b : Bool) (S m : ℕ) :
    ((if b then 1 else 0) + 2 * S).testBit m =
      match m with | 0 => b | m' + 1 => S.testBit m' := by
  cases m with
  | zero => cases b <;> simp [Nat.testBit_zero]
  | succ m' =>
    rw [Nat.testBit_succ]
    have hdiv : ((if b then 1 else 0) + 2 * S) / 2 = S := by cases b <;> simp; omega
    rw [hdiv]

private theorem testBit_sum_pow_two_fin :
    ∀ (k : ℕ) (f : Fin k → Bool) (m : ℕ),
      (∑ r : Fin k, if f r then 2 ^ (r : ℕ) else 0).testBit m =
        if h : m < k then f ⟨m, h⟩ else false
  | 0, _, _ => by simp
  | k + 1, f, m => by
    rw [Fin.sum_univ_succ]
    have hmul : (∑ x : Fin k, if f x.succ then 2 ^ (x.succ : ℕ) else 0) =
        2 * ∑ x : Fin k, if f x.succ then 2 ^ (x : ℕ) else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> simp [Fin.val_succ, pow_succ']
    have h0 : (if f 0 then 2 ^ ((0 : Fin (k + 1)) : ℕ) else 0) = if f 0 then 1 else 0 := by simp
    rw [h0, hmul, testBit_add_two_mul]
    cases m with
    | zero => simp
    | succ m' =>
      dsimp only; rw [testBit_sum_pow_two_fin k (fun x ↦ f x.succ) m']
      by_cases hm' : m' < k
      · have hmk : m' + 1 < k + 1 := Nat.succ_lt_succ hm'; simp [hm', hmk, Fin.succ]
      · have hmk : ¬ (m' + 1 < k + 1) := by omega
        rw [dite_eq_right_iff.mpr fun h ↦ absurd h hm',
          dite_eq_right_iff.mpr fun h ↦ absurd h hmk]

private theorem dvd_prod_ite_prime_iff {k : ℕ} {p : Fin k → ℕ} (hp : ∀ r, (p r).Prime)
    (hinj : Function.Injective p) (f : Fin k → Bool) (r : Fin k) :
    p r ∣ (∏ s : Fin k, if f s then p s else 1) ↔ f r = true := by
  refine ⟨fun hdvd ↦ ?_, fun hfr ↦ ?_⟩
  · by_contra hfr; have hfr' := Bool.eq_false_iff.mpr hfr
    have hcop : ∀ s ∈ (Finset.univ : Finset (Fin k)),
        Nat.Coprime (p r) (if f s then p s else 1) := by
      intro s _; split_ifs with hfs
      · have hrs : r ≠ s := fun h ↦ by subst h; simp [hfr'] at hfs
        exact (Nat.coprime_primes (hp r) (hp s)).mpr (hinj.ne hrs)
      · exact Nat.coprime_one_right _
    exact (hp r).not_dvd_one
      ((Nat.Coprime.prod_right hcop).dvd_of_dvd_mul_left (by simpa using hdvd))
  · simpa [hfr] using Finset.dvd_prod_of_mem (fun s ↦ if f s then p s else 1) (Finset.mem_univ r)

/-- Binary-expansion bijection between `Fin (2 ^ k)` and `n.divisors` for squarefree
$n = \prod_{r=0}^{k-1} p_r$. -/
@[expose] def squarefreeDivisorEquiv {k : ℕ} {p : Fin k → ℕ} (hp : ∀ r, (p r).Prime)
    (hinj : Function.Injective p) {n : ℕ} (hn : n = ∏ r, p r) :
    Fin (2 ^ k) ≃ n.divisors where
  toFun i := ⟨∏ r : Fin k, if (i : ℕ).testBit (r : ℕ) then p r else 1, by
    rw [Nat.mem_divisors, hn]
    refine ⟨Finset.prod_dvd_prod_of_dvd _ _ fun r _ ↦ by split_ifs <;> simp,
      Finset.prod_ne_zero_iff.mpr fun r _ ↦ (hp r).ne_zero⟩⟩
  invFun d := ⟨∑ r : Fin k, if p r ∣ (d : ℕ) then 2 ^ (r : ℕ) else 0, by
    calc (∑ r : Fin k, if p r ∣ (d : ℕ) then 2 ^ (r : ℕ) else 0)
        ≤ ∑ r : Fin k, 2 ^ (r : ℕ) := Finset.sum_le_sum fun r _ ↦ by split_ifs <;> simp
      _ = ∑ r ∈ Finset.range k, 2 ^ r := Fin.sum_univ_eq_sum_range (fun r ↦ 2 ^ r) k
      _ < 2 ^ k := sum_range_two_pow_lt k⟩
  left_inv i := by
    ext; dsimp only
    have hsum : (∑ r : Fin k, if p r ∣ ∏ s : Fin k, (if (i : ℕ).testBit (s : ℕ) then p s else 1)
        then 2 ^ (r : ℕ) else 0) =
        ∑ r : Fin k, if (i : ℕ).testBit (r : ℕ) then 2 ^ (r : ℕ) else 0 :=
      Finset.sum_congr rfl fun r _ ↦
        if_congr (dvd_prod_ite_prime_iff hp hinj (fun s ↦ (i : ℕ).testBit (s : ℕ)) r) rfl rfl
    rw [hsum]; apply Nat.eq_of_testBit_eq; intro m
    rw [testBit_sum_pow_two_fin k (fun r ↦ (i : ℕ).testBit (r : ℕ)) m]
    by_cases hm : m < k
    · simp [hm]
    · simp only [hm, ↓reduceDIte]; symm
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by decide)
        (Nat.le_of_not_lt hm)))
  right_inv d := by
    ext; dsimp only
    have hbit : ∀ r : Fin k,
        (∑ s : Fin k, if p s ∣ (d : ℕ) then 2 ^ (s : ℕ) else 0).testBit (r : ℕ) =
          decide (p r ∣ (d : ℕ)) := by
      intro r
      have hc : (∑ s : Fin k, if p s ∣ (d : ℕ) then 2 ^ (s : ℕ) else 0) =
          ∑ s : Fin k, if decide (p s ∣ (d : ℕ)) then 2 ^ (s : ℕ) else 0 :=
        Finset.sum_congr rfl fun s _ ↦ by simp
      rw [hc, testBit_sum_pow_two_fin k (fun s ↦ decide (p s ∣ (d : ℕ))) (r : ℕ)]; simp [r.isLt]
    have hprod_eq : (∏ r : Fin k,
        if (∑ s : Fin k, if p s ∣ (d : ℕ) then 2 ^ (s : ℕ) else 0).testBit (r : ℕ)
        then p r else 1) = ∏ r : Fin k, p r ^ (if p r ∣ (d : ℕ) then 1 else 0) := by
      refine Finset.prod_congr rfl fun r _ ↦ ?_; rw [hbit r]
      by_cases hpr : p r ∣ (d : ℕ) <;> simp [hpr]
    rw [hprod_eq]
    have hn0 : n ≠ 0 := hn ▸ Finset.prod_ne_zero_iff.mpr fun r _ ↦ (hp r).ne_zero
    have hd_dvd : (d : ℕ) ∣ n := Nat.dvd_of_mem_divisors d.2
    have hd0 := ne_zero_of_dvd_ne_zero hn0 hd_dvd
    have hprod0 : (∏ r : Fin k, p r ^ (if p r ∣ (d : ℕ) then 1 else 0)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ (hp r).ne_zero
    have hn_pow : n = ∏ r : Fin k, p r ^ (1 : ℕ) := by simpa using hn
    refine Nat.eq_of_factorization_eq hprod0 hd0 fun q ↦ ?_
    by_cases hq : ∃ r, q = p r
    · rcases hq with ⟨r, rfl⟩; rw [factorization_prod_prime_pow_apply hp hinj _ r]
      have hle := (factorization_dvd_prod_prime_pow_le hp hinj hn_pow hd_dvd).1 r
      by_cases hdvd_pr : p r ∣ (d : ℕ)
      · have hpos := (hp r).factorization_pos_of_dvd hd0 hdvd_pr
        simp only [hdvd_pr, ↓reduceIte]; omega
      · simp [hdvd_pr, Nat.factorization_eq_zero_of_not_dvd hdvd_pr]
    · push Not at hq; rw [factorization_prod_prime_pow_eq_zero_of_forall_ne hp _ hq,
        (factorization_dvd_prod_prime_pow_le hp hinj hn_pow hd_dvd).2 q hq]

@[simp, grind =] theorem coe_squarefreeDivisorEquiv_apply {k : ℕ} {p : Fin k → ℕ}
    (hp : ∀ r, (p r).Prime) (hinj : Function.Injective p) {n : ℕ} (hn : n = ∏ r, p r)
    (i : Fin (2 ^ k)) :
    ((squarefreeDivisorEquiv hp hinj hn i : n.divisors) : ℕ) =
      ∏ r : Fin k, if (i : ℕ).testBit (r : ℕ) then p r else 1 := rfl

private theorem dvd_squarefreeDivisorEquiv_iff {k : ℕ} {p : Fin k → ℕ} (hp : ∀ r, (p r).Prime)
    (hinj : Function.Injective p) {n : ℕ} (hn : n = ∏ r, p r) (i j : Fin (2 ^ k)) :
    ((squarefreeDivisorEquiv hp hinj hn j : n.divisors) : ℕ) ∣
      ((squarefreeDivisorEquiv hp hinj hn i : n.divisors) : ℕ) ↔
      ∀ r : Fin k, (j : ℕ).testBit (r : ℕ) = true → (i : ℕ).testBit (r : ℕ) = true := by
  refine ⟨fun hdvd r hjr ↦ ?_, fun hbits ↦ ?_⟩
  · have hpr_j : p r ∣ ((squarefreeDivisorEquiv hp hinj hn j : n.divisors) : ℕ) := by
      rw [coe_squarefreeDivisorEquiv_apply, dvd_prod_ite_prime_iff hp hinj]; exact hjr
    have hpr_i := hpr_j.trans hdvd
    rwa [coe_squarefreeDivisorEquiv_apply, dvd_prod_ite_prime_iff hp hinj] at hpr_i
  · rw [coe_squarefreeDivisorEquiv_apply, coe_squarefreeDivisorEquiv_apply]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun r _ ↦ ?_
    cases hjr : (j : ℕ).testBit (r : ℕ) <;> simp [hbits r, hjr]

/-- Modulo-$2$ characterization of binomial coefficients via Lucas's theorem. -/
theorem choose_mod_two_eq_one_iff (i j : ℕ) :
    i.choose j % 2 = 1 ↔ ∀ r, j.testBit r = true → i.testBit r = true := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction i using Nat.strong_induction_on generalizing j with
  | ind i ih =>
    rcases eq_or_ne i 0 with rfl | hi0
    · cases j with
      | zero => simp
      | succ j =>
        simp only [Nat.choose_zero_succ, Nat.zero_mod, zero_ne_one, false_iff, not_forall]
        obtain ⟨r, hr⟩ := Nat.exists_most_significant_bit (Nat.succ_ne_zero j)
        exact ⟨r, hr.1, by simp⟩
    · have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := i) (k := j) (p := 2)
      rw [Nat.ModEq] at hmod
      have hih := ih (i / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hi0) (by decide)) (j / 2)
      have hbit0 : (i % 2).choose (j % 2) =
          if j.testBit 0 = true → i.testBit 0 = true then 1 else 0 := by
        rcases Nat.mod_two_eq_zero_or_one i with hi_r | hi_r <;>
          rcases Nat.mod_two_eq_zero_or_one j with hj_r | hj_r <;>
          simp [Nat.testBit_zero, hi_r, hj_r]
      rw [hmod, hbit0]; split_ifs with hb0
      · rw [one_mul]; refine hih.trans ⟨fun hrec r ↦ ?_, fun hall r' ↦ ?_⟩
        · cases r with | zero => exact hb0 | succ r' => simpa [Nat.testBit_succ] using hrec r'
        · simpa [Nat.testBit_succ] using hall (r' + 1)
      · rw [zero_mul, Nat.zero_mod]; simp only [zero_ne_one, false_iff]
        exact fun hall ↦ hb0 (hall 0)

/-- Equivalent bitwise-AND formulation: `(i.choose j) % 2 = 1 ↔ j &&& i = j`. -/
theorem choose_mod_two_eq_one_iff_land (i j : ℕ) :
    i.choose j % 2 = 1 ↔ j &&& i = j := by
  rw [choose_mod_two_eq_one_iff]
  refine ⟨fun h ↦ Nat.eq_of_testBit_eq fun r ↦ ?_, fun h r hj ↦ ?_⟩
  · rw [Nat.testBit_and]; cases hj : j.testBit r <;> simp [hj, h r]
  · simpa [Nat.testBit_and, hj] using congr_arg (fun x ↦ x.testBit r) h

/-- Reindexing the adjacency matrix of $D_n$ for squarefree $n = \prod_{r=0}^{k-1} p_r$ along
`squarefreeDivisorEquiv` yields $\bigl(\binom{i}{j} + \binom{j}{i}\bigr) \bmod 2$. -/
theorem adjMatrix_reindex_squarefreeDivisorEquiv (R : Type*) [Semiring R] {k : ℕ}
    {p : Fin k → ℕ} (hp : ∀ r, (p r).Prime) (hinj : Function.Injective p) {n : ℕ}
    (hn : n = ∏ r, p r) (i j : Fin (2 ^ k)) :
    ((divisibilityGraph n).adjMatrix R).reindex (squarefreeDivisorEquiv hp hinj hn).symm
        (squarefreeDivisorEquiv hp hinj hn).symm i j =
      (((i : ℕ).choose (j : ℕ) + (j : ℕ).choose (i : ℕ)) % 2 : ℕ) := by
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, SimpleGraph.adjMatrix_apply]
  let e := squarefreeDivisorEquiv hp hinj hn
  have hadj : (divisibilityGraph n).Adj (e i) (e j) ↔
      i ≠ j ∧ ((∀ r : Fin k, (i : ℕ).testBit (r : ℕ) = true → (j : ℕ).testBit (r : ℕ) = true) ∨
        (∀ r : Fin k, (j : ℕ).testBit (r : ℕ) = true → (i : ℕ).testBit (r : ℕ) = true)) := by
    rw [divisibilityGraph_adj_iff_ne, e.injective.ne_iff,
      dvd_squarefreeDivisorEquiv_iff hp hinj hn, dvd_squarefreeDivisorEquiv_iff hp hinj hn]
  have hbit_full : ∀ a b : Fin (2 ^ k),
      (∀ r : Fin k, (a : ℕ).testBit (r : ℕ) = true → (b : ℕ).testBit (r : ℕ) = true) ↔
        ∀ r : ℕ, (a : ℕ).testBit r = true → (b : ℕ).testBit r = true := by
    intro a b; refine ⟨fun h r har ↦ ?_, fun h r ↦ h (r : ℕ)⟩
    by_cases hr : r < k
    · exact h ⟨r, hr⟩ har
    · exfalso
      have hf : (a : ℕ).testBit r = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hr)))
      rw [hf] at har; exact Bool.false_ne_true har
  rw [hbit_full i j, hbit_full j i, ← choose_mod_two_eq_one_iff,
    ← choose_mod_two_eq_one_iff] at hadj
  split_ifs with hadj_ij
  · rcases hadj.mp hadj_ij with ⟨hij, hji1 | hij1⟩
    · have hij0 : (i : ℕ).choose (j : ℕ) = 0 := by
        refine Nat.choose_eq_zero_of_lt ?_; by_contra hnl
        have hlt : (j : ℕ) < (i : ℕ) :=
          lt_of_le_of_ne (Nat.le_of_not_lt hnl) (Fin.val_ne_of_ne hij).symm
        rw [Nat.choose_eq_zero_of_lt hlt] at hji1; exact absurd hji1 (by decide)
      rw [hij0, zero_add, hji1, Nat.cast_one]
    · have hji0 : (j : ℕ).choose (i : ℕ) = 0 := by
        refine Nat.choose_eq_zero_of_lt ?_; by_contra hnl
        have hlt : (i : ℕ) < (j : ℕ) :=
          lt_of_le_of_ne (Nat.le_of_not_lt hnl) (Fin.val_ne_of_ne hij)
        rw [Nat.choose_eq_zero_of_lt hlt] at hij1; exact absurd hij1 (by decide)
      rw [hji0, add_zero, hij1, Nat.cast_one]
  · by_cases hij : i = j
    · subst hij; simp [Nat.choose_self]
    · have hnor : ¬ ((j : ℕ).choose (i : ℕ) % 2 = 1 ∨ (i : ℕ).choose (j : ℕ) % 2 = 1) :=
        fun hor ↦ hadj_ij (hadj.mpr ⟨hij, hor⟩)
      have hm1 : (i : ℕ).choose (j : ℕ) % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one ((i : ℕ).choose (j : ℕ)) with h0 | h1
        · exact h0
        · exact absurd (Or.inr h1) hnor
      have hm2 : (j : ℕ).choose (i : ℕ) % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one ((j : ℕ).choose (i : ℕ)) with h0 | h1
        · exact h0
        · exact absurd (Or.inl h1) hnor
      have hsum0 : ((i : ℕ).choose (j : ℕ) + (j : ℕ).choose (i : ℕ)) % 2 = 0 := by omega
      rw [hsum0, Nat.cast_zero]

/-- Existence of a binary-indexed bijection on `n.divisors` realizing the modulo-$2$ binomial
adjacency matrix of `divisibilityGraph n` for any positive squarefree `n`. -/
theorem exists_equiv_adjMatrix_squarefree (R : Type*) [Semiring R] {n : ℕ} (hn : 0 < n)
    (hsq : Squarefree n) :
    ∃ e : Fin (2 ^ ArithmeticFunction.cardDistinctFactors n) ≃ n.divisors,
      ∀ i j, (divisibilityGraph n).adjMatrix R (e i) (e j) =
        (((i : ℕ).choose (j : ℕ) + (j : ℕ).choose (i : ℕ)) % 2 : ℕ) := by
  let k := ArithmeticFunction.cardDistinctFactors n
  have hlen : (canonicalPrimeFactors n).length = k := length_canonicalPrimeFactors n
  let p : Fin k → ℕ := fun r ↦ (canonicalPrimeFactors n).get (r.cast hlen.symm)
  have hp : ∀ r, (p r).Prime := fun r ↦ prime_of_mem_canonicalPrimeFactors (List.get_mem _ _)
  have hinj : Function.Injective p := by
    intro r s hrs
    exact Fin.ext (by
      simpa using congr_arg Fin.val
        ((List.nodup_iff_injective_get.mp (nodup_canonicalPrimeFactors n)) hrs))
  have hn_prod : n = ∏ r, p r := by
    have h1 : n = ∏ q ∈ n.primeFactors, q := by
      refine (Nat.prod_primeFactors_pow_factorization hn.ne').trans
        (Finset.prod_congr rfl fun q hq ↦ ?_)
      have hq_mem := Nat.mem_primeFactors.mp hq
      rw [Nat.factorization_eq_one_of_squarefree hsq hq_mem.1 hq_mem.2.1, pow_one]
    have h2 : (∏ q ∈ n.primeFactors, q) = (canonicalPrimeFactors n).prod := by
      rw [← toFinset_canonicalPrimeFactors n]
      simpa using List.prod_toFinset (fun q ↦ q) (nodup_canonicalPrimeFactors n)
    rw [h1, h2]
    conv_lhs => rw [← List.ofFn_get (canonicalPrimeFactors n), List.prod_ofFn]
    refine Finset.prod_bij (fun i _ ↦ i.cast hlen) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
      (fun j _ ↦ ⟨j.cast hlen.symm, Finset.mem_univ _, by ext; simp⟩) fun i _ ↦ ?_
    simp only [p, List.get_eq_getElem]; rfl
  refine ⟨squarefreeDivisorEquiv hp hinj hn_prod, fun i j ↦ ?_⟩
  simpa using adjMatrix_reindex_squarefreeDivisorEquiv R hp hinj hn_prod i j

end SquarefreeLucas

end Papers.arxiv_2507_06873

end
