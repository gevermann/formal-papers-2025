module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Badie, R. Nikandish, and M. Pirniia,
   "Sombor index of clean graphs", arXiv:2505.10090 (sombor_index_clean_graph.tex),
   https://arxiv.org/abs/2505.10090. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.RingTheory.ZMod.LocalRing

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.LinearCombination

/-!
# Chinese Remainder Decompositions and Self-Inverse Arithmetic in `ZMod n`

Chinese remainder ring isomorphisms for finite products of pairwise coprime moduli and prime-power
factorizations of positive integers, scoped local-ring and finiteness instances on prime-power
factors, exact characterizations and counts of self-inverse elements (`x * x = 1`) modulo odd
prime powers and powers of `2`, and the general counting formula for self-inverse elements in
`ZMod n` (under standard Lean axioms).

## Main declarations

- `Papers.arxiv_2505_10090.chineseRemainderFinset`,
  `Papers.arxiv_2505_10090.chineseRemainderFin`: Chinese remainder ring equivalences for
  `Finset`-indexed and `Fin`-indexed pairwise coprime moduli.
- `Papers.arxiv_2505_10090.primePowPiRingEquiv`,
  `Papers.arxiv_2505_10090.instNeZeroPrimeFactorPow`,
  `Papers.arxiv_2505_10090.instIsLocalRingPrimeFactorPow`: prime-power Chinese remainder
  decomposition of `ZMod n` for `n ≠ 0` together with scoped `NeZero` and `IsLocalRing` instances
  on each prime-power factor.
- `Papers.arxiv_2505_10090.primePowFinRingEquiv`,
  `Papers.arxiv_2505_10090.prod_prime_pow_pos`,
  `Papers.arxiv_2505_10090.primeFactors_prod_prime_pow_card`: Chinese remainder isomorphism and
  prime-factor count for explicit products of distinct prime powers `∏ i : Fin k, p i ^ α i`.
- `Papers.arxiv_2505_10090.mul_self_eq_one_iff_of_odd_prime_pow`,
  `Papers.arxiv_2505_10090.one_ne_neg_one_of_odd_prime_pow`,
  `Papers.arxiv_2505_10090.natCard_mul_self_eq_one_odd_prime_pow`,
  `Papers.arxiv_2505_10090.card_mul_self_eq_one_odd_prime_pow`: classification and count (`2`) of
  square roots of unity modulo odd prime powers.
- `Papers.arxiv_2505_10090.mul_self_eq_one_iff_two_pow_of_three_le`,
  `Papers.arxiv_2505_10090.pairwise_ne_selfInverse_two_pow_of_three_le`,
  `Papers.arxiv_2505_10090.card_mul_self_eq_one_two_pow`: explicit 4-element classification for
  `2 ^ α` (`3 ≤ α`), pairwise distinctness, and general cardinality for all `2 ^ m`.
- `Papers.arxiv_2505_10090.selfInverseCount`,
  `Papers.arxiv_2505_10090.card_mul_self_eq_one`,
  `Papers.arxiv_2505_10090.two_pow_mul_prod_odd_prime_pow_pos`,
  `Papers.arxiv_2505_10090.selfInverseCount_two_pow_mul_prod_odd_prime_pow`,
  `Papers.arxiv_2505_10090.natCard_mul_self_eq_one_two_pow_mul_prod_odd_prime_pow`: general
  self-inverse count in `ZMod n` and explicit evaluation at `2 ^ m * ∏ i : Fin k, p i ^ α i`.

## Source correspondence

`sombor_index_clean_graph.tex`:
- Section 2 (`\label{dim2}`, lines 149–169, lines 387–395): `selfInverseCount`,
  `card_mul_self_eq_one`, `selfInverseCount_two_pow_mul_prod_odd_prime_pow`,
  `natCard_mul_self_eq_one_two_pow_mul_prod_odd_prime_pow`.
- Lemma `\label{dimfi}` proof (line 203): explicit description of `U'(ZMod (2 ^ α))` for `3 ≤ α`
  (`mul_self_eq_one_iff_two_pow_of_three_le`, `pairwise_ne_selfInverse_two_pow_of_three_le`).
- Lemma `\label{dimfinite}` proof (line 175) and general CRT decomposition for `ZMod n`:
  `mul_self_eq_one_iff_of_odd_prime_pow`, `card_mul_self_eq_one_odd_prime_pow`,
  `chineseRemainderFinset`, `chineseRemainderFin`, `primePowPiRingEquiv`,
  `primePowFinRingEquiv`.

## Formalization Notes

Clarifications on `sombor_index_clean_graph.tex`:
- Line 149 introduces `n = ∏ p_i ^ α_i` with `α_i` "non-negative integers", whereas positive
  exponents `0 < α_i` are needed so each `p_i` actually divides `n` as a prime factor; we include
  `hα : ∀ i, 0 < α i` explicitly.
- Line 203 cites `\ref{dim1}` instead of `\ref{dim2}` for `|U'(ZMod (2 ^ α))| = 4` (`3 ≤ α`).
- Line 585 writes `r = 8` for `n = 30 = 2 ^ 1 * 3 * 5` before substituting the true value `r = 4`
  in the subsequent calculation.
-/

@[expose] public section

namespace Papers.arxiv_2505_10090

section ChineseRemainder

/-- Chinese remainder ring equivalence for a finite set of pairwise coprime moduli. -/
def chineseRemainderFinset {ι : Type*} [DecidableEq ι] (s : Finset ι) (m : ι → ℕ)
    (h : (s : Set ι).Pairwise (Function.onFun Nat.Coprime m)) :
    ZMod (∏ i ∈ s, m i) ≃+* ∀ i : s, ZMod (m i) where
  toFun x i := ZMod.castHom (Finset.dvd_prod_of_mem m i.2) (ZMod (m i.1)) x
  invFun f :=
    if h0 : ∏ i ∈ s, m i = 0 then
      let i₀ := s.chooseX (fun i ↦ m i = 0) (by
        obtain ⟨i, hi, hmi⟩ := Finset.prod_eq_zero_iff.mp h0
        refine ⟨i, ⟨hi, hmi⟩, fun j ⟨hj, hmj⟩ ↦ ?_⟩
        by_contra hij
        have hcop : Nat.Coprime (m j) (m i) := h hj hi hij
        rw [hmj, hmi, Nat.coprime_zero_left] at hcop
        omega)
      ZMod.ringEquivCongr (i₀.2.2.trans h0.symm) (f ⟨i₀.1, i₀.2.1⟩)
    else
      let hm : ∀ i ∈ s, m i ≠ 0 := fun i hi hm0 ↦ h0 (Finset.prod_eq_zero hi hm0)
      ((Nat.chineseRemainderOfFinset
        (fun i ↦ if hi : i ∈ s then (f ⟨i, hi⟩).val else 0) m s hm h : ℕ) :
        ZMod (∏ i ∈ s, m i))
  left_inv x := by
    split_ifs with h0
    · obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
      dsimp only
      rw [map_intCast, ZMod.ringEquivCongr_intCast]
    · have : NeZero (∏ i ∈ s, m i) := ⟨h0⟩
      conv_rhs => rw [← ZMod.natCast_zmod_val x]
      rw [ZMod.natCast_eq_natCast_iff]
      set g : ℕ := (Nat.chineseRemainderOfFinset
        (fun j ↦ if hj : j ∈ s then
          (ZMod.castHom (Finset.dvd_prod_of_mem m hj) (ZMod (m j)) x).val else 0)
        m s (fun j hj hm0 ↦ h0 (Finset.prod_eq_zero hj hm0)) h : ℕ)
      have hmod_all : ∀ i ∈ s, g ≡ x.val [MOD m i] := by
        intro i hi
        have hmod := (Nat.chineseRemainderOfFinset
          (fun j ↦ if hj : j ∈ s then
            (ZMod.castHom (Finset.dvd_prod_of_mem m hj) (ZMod (m j)) x).val else 0)
          m s (fun j hj hm0 ↦ h0 (Finset.prod_eq_zero hj hm0)) h).2 i hi
        simp only [hi, ↓reduceDIte] at hmod
        have hval : (ZMod.castHom (Finset.dvd_prod_of_mem m hi) (ZMod (m i)) x).val ≡
            x.val [MOD m i] := by
          have hcast : ZMod.castHom (Finset.dvd_prod_of_mem m hi) (ZMod (m i)) x =
              (x.val : ZMod (m i)) := by
            rw [ZMod.castHom_apply, ZMod.cast_eq_val]
          rw [hcast, ZMod.val_natCast]
          exact Nat.mod_modEq x.val (m i)
        exact hmod.trans hval
      have hprod_mod : ∀ t : Finset ι, (t : Set ι).Pairwise (Function.onFun Nat.Coprime m) →
          (∀ i ∈ t, g ≡ x.val [MOD m i]) → g ≡ x.val [MOD ∏ i ∈ t, m i] := by
        intro t ht hmt
        induction t using Finset.induction_on with
        | empty => simp [Nat.modEq_one]
        | insert j t hj ih =>
          have hcop : Nat.Coprime (m j) (∏ i ∈ t, m i) :=
            Nat.coprime_prod_right_iff.mpr fun i hi ↦
              ht (Finset.mem_insert_self j t) (Finset.mem_insert_of_mem hi)
                (fun hij ↦ hj (hij ▸ hi))
          have hts : (t : Set ι).Pairwise (Function.onFun Nat.Coprime m) :=
            ht.mono (Finset.coe_subset.mpr (Finset.subset_insert j t))
          rw [Finset.prod_insert hj, ← Nat.modEq_and_modEq_iff_modEq_mul hcop]
          exact ⟨hmt j (Finset.mem_insert_self j t),
            ih hts fun i hi ↦ hmt i (Finset.mem_insert_of_mem hi)⟩
      exact hprod_mod s h hmod_all
  right_inv f := by
    ext1 j
    dsimp only
    split_ifs with h0
    · set i₀ := s.chooseX (fun i ↦ m i = 0) _
      by_cases hij : j.1 = i₀.1
      · have hj : j = ⟨i₀.1, i₀.2.1⟩ := Subtype.ext hij
        rw [hj]
        obtain ⟨k, hk⟩ := ZMod.intCast_surjective (f ⟨i₀.1, i₀.2.1⟩)
        rw [← hk, ZMod.ringEquivCongr_intCast, map_intCast]
      · have hm1 : m j.1 = 1 := by
          have hcop : Nat.Coprime (m j.1) (m i₀.1) := h j.2 i₀.2.1 hij
          rwa [i₀.2.2, Nat.coprime_zero_right] at hcop
        have : Subsingleton (ZMod (m j.1)) := ZMod.subsingleton_iff.mpr hm1
        exact Subsingleton.elim _ _
    · have hm : ∀ i ∈ s, m i ≠ 0 := fun i hi hm0 ↦ h0 (Finset.prod_eq_zero hi hm0)
      have hmod := (Nat.chineseRemainderOfFinset
        (fun i ↦ if hi : i ∈ s then (f ⟨i, hi⟩).val else 0) m s hm h).2 j.1 j.2
      simp only [j.2, ↓reduceDIte] at hmod
      have : NeZero (m j.1) := ⟨hm j.1 j.2⟩
      rw [map_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod, ZMod.natCast_zmod_val]
  map_mul' x y := by
    ext i
    simp [map_mul]
  map_add' x y := by
    ext i
    simp [map_add]

/-- Forward evaluation of `chineseRemainderFinset` at coordinate `i : s`. -/
@[simp, grind =]
theorem chineseRemainderFinset_apply {ι : Type*} [DecidableEq ι] (s : Finset ι) (m : ι → ℕ)
    (h : (s : Set ι).Pairwise (Function.onFun Nat.Coprime m))
    (x : ZMod (∏ i ∈ s, m i)) (i : s) :
    chineseRemainderFinset s m h x i =
      ZMod.castHom (Finset.dvd_prod_of_mem m i.2) (ZMod (m i.1)) x :=
  rfl

/-- Reducing `(chineseRemainderFinset s m h).symm f` to factor `i : s` recovers `f i`. -/
theorem castHom_chineseRemainderFinset_symm {ι : Type*} [DecidableEq ι] (s : Finset ι) (m : ι → ℕ)
    (h : (s : Set ι).Pairwise (Function.onFun Nat.Coprime m))
    (f : ∀ i : s, ZMod (m i)) (i : s) :
    ZMod.castHom (Finset.dvd_prod_of_mem m i.2) (ZMod (m i.1))
      ((chineseRemainderFinset s m h).symm f) = f i := by
  rw [← chineseRemainderFinset_apply s m h, RingEquiv.apply_symm_apply]

/-- Casting `(chineseRemainderFinset s m h).symm f` to `ZMod (m i.1)` recovers `f i`. -/
theorem cast_chineseRemainderFinset_symm {ι : Type*} [DecidableEq ι] (s : Finset ι) (m : ι → ℕ)
    (h : (s : Set ι).Pairwise (Function.onFun Nat.Coprime m))
    (f : ∀ i : s, ZMod (m i)) (i : s) :
    (ZMod.cast ((chineseRemainderFinset s m h).symm f) : ZMod (m i.1)) = f i := by
  simpa only [ZMod.castHom_apply] using castHom_chineseRemainderFinset_symm s m h f i

/-- Chinese remainder ring equivalence for a `Fin k`-indexed family of pairwise coprime moduli. -/
def chineseRemainderFin {k : ℕ} (m : Fin k → ℕ) (h : Pairwise (Function.onFun Nat.Coprime m)) :
    ZMod (∏ i : Fin k, m i) ≃+* ∀ i : Fin k, ZMod (m i) :=
  (chineseRemainderFinset Finset.univ m (fun _ _ _ _ hij ↦ h hij)).trans
    { toFun := fun f i ↦ f ⟨i, Finset.mem_univ i⟩
      invFun := fun f i ↦ f i.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }

/-- Forward evaluation of `chineseRemainderFin` at coordinate `i : Fin k`. -/
@[simp, grind =]
theorem chineseRemainderFin_apply {k : ℕ} (m : Fin k → ℕ)
    (h : Pairwise (Function.onFun Nat.Coprime m))
    (x : ZMod (∏ i : Fin k, m i)) (i : Fin k) :
    chineseRemainderFin m h x i =
      ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) (ZMod (m i)) x :=
  rfl

/-- Reducing `(chineseRemainderFin m h).symm f` to factor `i : Fin k` recovers `f i`. -/
theorem castHom_chineseRemainderFin_symm {k : ℕ} (m : Fin k → ℕ)
    (h : Pairwise (Function.onFun Nat.Coprime m))
    (f : ∀ i : Fin k, ZMod (m i)) (i : Fin k) :
    ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) (ZMod (m i))
      ((chineseRemainderFin m h).symm f) = f i := by
  rw [← chineseRemainderFin_apply m h, RingEquiv.apply_symm_apply]

/-- Casting `(chineseRemainderFin m h).symm f` to `ZMod (m i)` recovers `f i`. -/
theorem cast_chineseRemainderFin_symm {k : ℕ} (m : Fin k → ℕ)
    (h : Pairwise (Function.onFun Nat.Coprime m))
    (f : ∀ i : Fin k, ZMod (m i)) (i : Fin k) :
    (ZMod.cast ((chineseRemainderFin m h).symm f) : ZMod (m i)) = f i := by
  simpa only [ZMod.castHom_apply] using castHom_chineseRemainderFin_symm m h f i

/-- Chinese remainder ring equivalence decomposing `ZMod n` (`n ≠ 0`) into the product of
`ZMod (p.1 ^ n.factorization p.1)` over `p : n.primeFactors`. -/
def primePowPiRingEquiv (n : ℕ) [NeZero n] :
    ZMod n ≃+* ∀ p : n.primeFactors, ZMod (p.1 ^ n.factorization p.1) :=
  (ZMod.ringEquivCongr (Nat.prod_primeFactors_pow_factorization (NeZero.ne n))).trans
    (chineseRemainderFinset n.primeFactors (fun p ↦ p ^ n.factorization p)
      fun _ hp _ hq hpq ↦ Nat.coprime_pow_primes _ _
        (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq) hpq)

/-- Forward evaluation of `primePowPiRingEquiv` at prime factor `p : n.primeFactors`. -/
@[simp, grind =]
theorem primePowPiRingEquiv_apply (n : ℕ) [NeZero n] (x : ZMod n) (p : n.primeFactors) :
    primePowPiRingEquiv n x p =
      ZMod.castHom (Nat.ordProj_dvd n p.1) (ZMod (p.1 ^ n.factorization p.1)) x := by
  let f : ZMod n →+* ZMod (p.1 ^ n.factorization p.1) :=
    (Pi.evalRingHom (fun q : n.primeFactors ↦ ZMod (q.1 ^ n.factorization q.1)) p).comp
      (primePowPiRingEquiv n).toRingHom
  exact DFunLike.congr_fun
    (RingHom.ext_zmod f (ZMod.castHom (Nat.ordProj_dvd n p.1) _)) x

/-- For every `p : n.primeFactors`, the prime-power modulus `p.1 ^ n.factorization p.1` is
nonzero. -/
scoped instance instNeZeroPrimeFactorPow (n : ℕ) (p : n.primeFactors) :
    NeZero (p.1 ^ n.factorization p.1) :=
  ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩

/-- For every `p : n.primeFactors`, the prime-power residue ring
`ZMod (p.1 ^ n.factorization p.1)` is a local ring. -/
scoped instance instIsLocalRingPrimeFactorPow (n : ℕ) (p : n.primeFactors) :
    IsLocalRing (ZMod (p.1 ^ n.factorization p.1)) :=
  have hp : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  have hn : n ≠ 0 := (Nat.mem_primeFactors.mp p.2).2.2
  have : NeZero (n.factorization p.1) :=
    ⟨(Nat.Prime.factorization_pos_of_dvd hp.out hn (Nat.dvd_of_mem_primeFactors p.2)).ne'⟩
  inferInstance

section PrimePowFin

/-- A finite product of powers of prime numbers is strictly positive. -/
theorem prod_prime_pow_pos {k : ℕ} {p α : Fin k → ℕ} (hp : ∀ i, (p i).Prime) :
    0 < ∏ i : Fin k, p i ^ α i :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (pow_pos (hp i).pos (α i)).ne')

/-- Chinese remainder ring equivalence for an indexed product of powers of distinct primes. -/
def primePowFinRingEquiv {k : ℕ} {p α : Fin k → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) :
    ZMod (∏ i : Fin k, p i ^ α i) ≃+* ∀ i : Fin k, ZMod (p i ^ α i) :=
  chineseRemainderFin (fun i ↦ p i ^ α i) fun i j hij ↦
    Nat.coprime_pow_primes (α i) (α j) (hp i) (hp j) (hinj.ne hij)

/-- Forward evaluation of `primePowFinRingEquiv` at coordinate `i : Fin k`. -/
@[simp, grind =]
theorem primePowFinRingEquiv_apply {k : ℕ} {p α : Fin k → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (x : ZMod (∏ i : Fin k, p i ^ α i)) (i : Fin k) :
    primePowFinRingEquiv hp hinj x i =
      ZMod.castHom (Finset.dvd_prod_of_mem (fun j ↦ p j ^ α j) (Finset.mem_univ i))
        (ZMod (p i ^ α i)) x :=
  rfl

private lemma primeFactors_prod_prime_pow {k : ℕ} {p α : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hα : ∀ i, 0 < α i) :
    (∏ i : Fin k, p i ^ α i).primeFactors = Finset.image p Finset.univ := by
  classical
  have hpos : (∏ i : Fin k, p i ^ α i) ≠ 0 := (prod_prime_pow_pos hp).ne'
  ext q
  simp only [Nat.mem_primeFactors, ne_eq, hpos, not_false_eq_true, and_true, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hq, hdvd⟩
    obtain ⟨i, -, hqi⟩ := (Prime.dvd_finsetProd_iff hq.prime (fun i ↦ p i ^ α i)).mp hdvd
    exact ⟨i, (Nat.prime_dvd_prime_iff_eq hq (hp i)).mp (hq.dvd_of_dvd_pow hqi) |>.symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨hp i, dvd_trans (dvd_pow_self (p i) (hα i).ne')
      (Finset.dvd_prod_of_mem (fun j ↦ p j ^ α j) (Finset.mem_univ i))⟩

/-- A product `∏ i : Fin k, p i ^ α i` of positive powers of `k` distinct primes has exactly `k`
distinct prime factors. -/
theorem primeFactors_prod_prime_pow_card {k : ℕ} {p α : Fin k → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (hα : ∀ i, 0 < α i) :
    (∏ i : Fin k, p i ^ α i).primeFactors.card = k := by
  rw [primeFactors_prod_prime_pow hp hα, Finset.card_image_of_injective _ hinj, Finset.card_fin]

end PrimePowFin

end ChineseRemainder

section SelfInversePrimePower

section OddPrimePow

/-- In `ZMod (p ^ α)` for an odd prime `p` and `0 < α`, the only solutions to `x * x = 1` are
`1` and `-1`. -/
theorem mul_self_eq_one_iff_of_odd_prime_pow {p α : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hα : 0 < α) (x : ZMod (p ^ α)) : x * x = 1 ↔ x = 1 ∨ x = -1 := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have : Fact p.Prime := ⟨hp⟩
    have : NeZero α := ⟨hα.ne'⟩
    have h2unit : IsUnit (2 : ZMod (p ^ α)) := by
      rw [← Nat.cast_ofNat, ZMod.isUnit_iff_coprime]
      refine Nat.prime_two.coprime_iff_not_dvd.mpr fun h2p ↦ hp2 ?_
      exact ((Nat.dvd_prime hp).mp
        (Nat.prime_two.dvd_of_dvd_pow h2p)).resolve_left (by decide) |>.symm
    have hprod : (x - 1) * (x + 1) = 0 := by linear_combination hx
    have hunit : IsUnit (x - 1) ∨ IsUnit (x + 1) := by
      by_contra hnot
      push Not at hnot
      have h1 : x - 1 ∈ IsLocalRing.maximalIdeal (ZMod (p ^ α)) :=
        (IsLocalRing.mem_maximalIdeal _).mpr hnot.1
      have h2 : x + 1 ∈ IsLocalRing.maximalIdeal (ZMod (p ^ α)) :=
        (IsLocalRing.mem_maximalIdeal _).mpr hnot.2
      have hsub : (x + 1) - (x - 1) ∈ IsLocalRing.maximalIdeal (ZMod (p ^ α)) :=
        Ideal.sub_mem _ h2 h1
      rw [show (x + 1) - (x - 1) = (2 : ZMod (p ^ α)) by ring] at hsub
      exact (IsLocalRing.mem_maximalIdeal _).mp hsub h2unit
    rcases hunit with h | h
    · exact Or.inr (eq_neg_of_add_eq_zero_left (h.mul_right_eq_zero.mp hprod))
    · exact Or.inl (sub_eq_zero.mp (h.mul_left_eq_zero.mp hprod))
  · rintro (rfl | rfl) <;> simp

/-- In `ZMod (p ^ α)` for an odd prime `p` and `0 < α`, `1 ≠ -1`. -/
theorem one_ne_neg_one_of_odd_prime_pow {p α : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hα : 0 < α) :
    (1 : ZMod (p ^ α)) ≠ -1 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have h2lt : 2 < p ^ α := lt_of_lt_of_le (by omega) (Nat.le_self_pow hα.ne' p)
  have : Fact (2 < p ^ α) := ⟨h2lt⟩
  exact ZMod.neg_one_ne_one.symm

private def oddPrimePowSelfInverseEquiv {p α : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hα : 0 < α) :
    Bool ≃ {x : ZMod (p ^ α) // x * x = 1} where
  toFun b := if b then ⟨1, one_mul 1⟩ else ⟨-1, by simp⟩
  invFun x := decide (x.1 = 1)
  left_inv b := by
    have hne := one_ne_neg_one_of_odd_prime_pow hp hp2 hα
    cases b <;> simp [hne.symm]
  right_inv x := by
    have hne := one_ne_neg_one_of_odd_prime_pow hp hp2 hα
    rcases (mul_self_eq_one_iff_of_odd_prime_pow hp hp2 hα x.1).mp x.2 with hx | hx
    · ext; simp [hx]
    · ext; simp [hx, hne.symm]

/-- The number of self-inverse elements in `ZMod (p ^ α)` for an odd prime `p` and `0 < α` is `2`,
expressed using `Nat.card`. -/
theorem natCard_mul_self_eq_one_odd_prime_pow {p α : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hα : 0 < α) : Nat.card {x : ZMod (p ^ α) // x * x = 1} = 2 := by
  simpa using (Nat.card_congr (oddPrimePowSelfInverseEquiv hp hp2 hα)).symm

/-- The number of self-inverse elements in `ZMod (p ^ α)` for an odd prime `p` and `0 < α` is `2`,
expressed using `Fintype.card`. -/
theorem card_mul_self_eq_one_odd_prime_pow {p α : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hα : 0 < α) :
    Fintype.card {x : ZMod (p ^ α) // x * x = 1} = 2 := by
  rw [← Nat.card_eq_fintype_card]
  exact natCard_mul_self_eq_one_odd_prime_pow Fact.out hp2 hα

end OddPrimePow

section TwoPow

private lemma mul_self_eq_one_of_mem_two_pow {α : ℕ} (hα : 3 ≤ α) {x : ZMod (2 ^ α)}
    (hx : x = 1 ∨ x = ((2 ^ (α - 1) - 1 : ℕ) : ZMod (2 ^ α)) ∨
      x = ((2 ^ (α - 1) + 1 : ℕ) : ZMod (2 ^ α)) ∨ x = ((2 ^ α - 1 : ℕ) : ZMod (2 ^ α))) :
    x * x = 1 := by
  have h1le : 1 ≤ 2 ^ (α - 1) := Nat.one_le_pow _ 2 (by decide)
  have h1leα : 1 ≤ 2 ^ α := Nat.one_le_pow _ 2 (by decide)
  set a : ZMod (2 ^ α) := ((2 ^ (α - 1) : ℕ) : ZMod (2 ^ α))
  have ha2 : 2 * a = 0 := by
    have hpow : 2 * 2 ^ (α - 1) = 2 ^ α := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hcast : (2 : ZMod (2 ^ α)) * a = ((2 * 2 ^ (α - 1) : ℕ) : ZMod (2 ^ α)) := by
      dsimp only [a]
      push_cast
      rfl
    rw [hcast, hpow, ZMod.natCast_self]
  have haa : a * a = 0 := by
    have hdvd : α ≤ (α - 1) + (α - 1) := by omega
    have hcast : a * a = ((2 ^ ((α - 1) + (α - 1)) : ℕ) : ZMod (2 ^ α)) := by
      dsimp only [a]
      rw [← Nat.cast_mul, ← pow_add]
    rw [hcast, Nat.cast_pow, Nat.cast_ofNat]
    exact ZMod.natCast_pow_eq_zero_of_le 2 hdvd
  rcases hx with rfl | rfl | rfl | rfl
  · exact one_mul 1
  · rw [Nat.cast_sub h1le, Nat.cast_one]
    calc
      (a - 1) * (a - 1) = a * a - 2 * a + 1 := by ring
      _ = 1 := by rw [haa, ha2, sub_zero, zero_add]
  · rw [Nat.cast_add, Nat.cast_one]
    calc
      (a + 1) * (a + 1) = a * a + 2 * a + 1 := by ring
      _ = 1 := by rw [haa, ha2, add_zero, zero_add]
  · rw [Nat.cast_sub h1leα, Nat.cast_one,
      show ((2 ^ α : ℕ) : ZMod (2 ^ α)) = 0 from ZMod.natCast_self (2 ^ α), zero_sub]
    ring

/-- For `3 ≤ α`, the self-inverse elements of `ZMod (2 ^ α)` are precisely
`1`, `2 ^ (α - 1) - 1`, `2 ^ (α - 1) + 1`, and `2 ^ α - 1`. -/
theorem mul_self_eq_one_iff_two_pow_of_three_le {α : ℕ} (hα : 3 ≤ α) (x : ZMod (2 ^ α)) :
    x * x = 1 ↔ x = 1 ∨ x = ((2 ^ (α - 1) - 1 : ℕ) : ZMod (2 ^ α)) ∨
      x = ((2 ^ (α - 1) + 1 : ℕ) : ZMod (2 ^ α)) ∨ x = ((2 ^ α - 1 : ℕ) : ZMod (2 ^ α)) := by
  refine ⟨fun hx ↦ ?_, mul_self_eq_one_of_mem_two_pow hα⟩
  set n := x.val
  have hlt : n < 2 ^ α := x.val_lt
  have hxval : (n : ZMod (2 ^ α)) = x := ZMod.natCast_zmod_val x
  have h1lt : 1 < 2 ^ α := Nat.one_lt_two_pow (by omega)
  have hmod1 : n * n % 2 ^ α = 1 := by
    have hcast : ((n * n : ℕ) : ZMod (2 ^ α)) = ((1 : ℕ) : ZMod (2 ^ α)) := by
      rw [Nat.cast_mul, hxval, hx, Nat.cast_one]
    rw [ZMod.natCast_eq_natCast_iff'] at hcast
    simpa [Nat.mod_eq_of_lt h1lt] using hcast
  have hodd : Odd n := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro h2n
    have h2mod : 2 ∣ 2 ^ α := dvd_pow_self 2 (by omega)
    have h21 : 2 ∣ 1 := hmod1 ▸ (Nat.dvd_mod_iff h2mod).mpr (dvd_mul_of_dvd_left h2n n)
    omega
  obtain ⟨m, hm⟩ := hodd
  have hdvd4 : 2 ^ α ∣ 4 * (m * (m + 1)) := by
    have hcongr : 4 * (m * (m + 1)) + 1 ≡ 1 [MOD 2 ^ α] := by
      calc
        4 * (m * (m + 1)) + 1 = (2 * m + 1) * (2 * m + 1) := by ring
        _ = n * n := by rw [hm]
        _ ≡ 1 [MOD 2 ^ α] := by rw [Nat.ModEq, hmod1, Nat.mod_eq_of_lt h1lt]
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 hcongr)
  set k := α - 2
  have hαeq : α = k + 2 := by omega
  have hpowα : 2 ^ α = 4 * 2 ^ k := by
    rw [hαeq, pow_add, show 2 ^ 2 = 4 from rfl, mul_comm]
  have hpow_half : 2 ^ (α - 1) = 2 * 2 ^ k := by
    rw [show α - 1 = k + 1 from by omega, pow_succ']
  have hdvdk : 2 ^ k ∣ m * (m + 1) := by
    rw [hpowα] at hdvd4
    exact (Nat.mul_dvd_mul_iff_left (by decide)).mp hdvd4
  have hdiv_or : 2 ^ k ∣ m ∨ 2 ^ k ∣ m + 1 := by
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · left
      have hodd1 : Odd (m + 1) := ⟨r, by omega⟩
      have hcop1 : (2 ^ k).Coprime (m + 1) :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr
          (mt even_iff_two_dvd.mpr (Nat.not_even_iff_odd.mpr hodd1))).pow_left k
      exact hcop1.dvd_of_dvd_mul_right hdvdk
    · right
      have hcop0 : (2 ^ k).Coprime m :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr
          (mt even_iff_two_dvd.mpr (Nat.not_even_iff_odd.mpr ⟨r, hr⟩))).pow_left k
      exact hcop0.dvd_of_dvd_mul_left hdvdk
  rcases hdiv_or with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hq_lt : q < 2 := by nlinarith [pow_pos (by decide : 0 < 2) k]
    rcases show q = 0 ∨ q = 1 by omega with rfl | rfl
    · left
      rw [← hxval, hm, hq]; simp
    · right; right; left
      rw [← hxval, hm, hq, hpow_half]
      ring_nf
  · have hposk : 0 < 2 ^ k := pow_pos (by decide) k
    have hq_ge : 1 ≤ q := by nlinarith
    have hq_le : q ≤ 2 := by nlinarith
    rcases show q = 1 ∨ q = 2 by omega with rfl | rfl
    · right; left
      have hn_eq : n = 2 ^ (α - 1) - 1 := by omega
      rw [← hxval, hn_eq]
    · right; right; right
      have hn_eq : n = 2 ^ α - 1 := by omega
      rw [← hxval, hn_eq]

/-- For `3 ≤ α`, the four self-inverse residues `1`, `2 ^ (α - 1) - 1`, `2 ^ (α - 1) + 1`, and
`2 ^ α - 1` in `ZMod (2 ^ α)` are pairwise distinct. -/
theorem pairwise_ne_selfInverse_two_pow_of_three_le {α : ℕ} (hα : 3 ≤ α) :
    (1 : ZMod (2 ^ α)) ≠ ((2 ^ (α - 1) - 1 : ℕ) : ZMod (2 ^ α)) ∧
    (1 : ZMod (2 ^ α)) ≠ ((2 ^ (α - 1) + 1 : ℕ) : ZMod (2 ^ α)) ∧
    (1 : ZMod (2 ^ α)) ≠ ((2 ^ α - 1 : ℕ) : ZMod (2 ^ α)) ∧
    ((2 ^ (α - 1) - 1 : ℕ) : ZMod (2 ^ α)) ≠ ((2 ^ (α - 1) + 1 : ℕ) : ZMod (2 ^ α)) ∧
    ((2 ^ (α - 1) - 1 : ℕ) : ZMod (2 ^ α)) ≠ ((2 ^ α - 1 : ℕ) : ZMod (2 ^ α)) ∧
    ((2 ^ (α - 1) + 1 : ℕ) : ZMod (2 ^ α)) ≠ ((2 ^ α - 1 : ℕ) : ZMod (2 ^ α)) := by
  have h4 : 4 ≤ 2 ^ (α - 1) := by
    calc
      4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ (α - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow : 2 ^ α = 2 * 2 ^ (α - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have h0 : 1 < 2 ^ (α - 1) - 1 := by omega
  have h1 : 2 ^ (α - 1) - 1 < 2 ^ (α - 1) + 1 := by omega
  have h2 : 2 ^ (α - 1) + 1 < 2 ^ α - 1 := by omega
  have h3 : 2 ^ α - 1 < 2 ^ α := by omega
  have : Fact (1 < 2 ^ α) := ⟨by omega⟩
  have hv0 : (1 : ZMod (2 ^ α)).val = 1 := ZMod.val_one (2 ^ α)
  have hv1 : (((2 ^ (α - 1) - 1 : ℕ) : ZMod (2 ^ α))).val = 2 ^ (α - 1) - 1 :=
    ZMod.val_natCast_of_lt (by omega)
  have hv2 : (((2 ^ (α - 1) + 1 : ℕ) : ZMod (2 ^ α))).val = 2 ^ (α - 1) + 1 :=
    ZMod.val_natCast_of_lt (by omega)
  have hv3 : (((2 ^ α - 1 : ℕ) : ZMod (2 ^ α))).val = 2 ^ α - 1 :=
    ZMod.val_natCast_of_lt h3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;>
    have hval := congrArg ZMod.val heq <;> omega

private def twoPowSelfInverseEquiv {α : ℕ} (hα : 3 ≤ α) :
    Fin 4 ≃ {x : ZMod (2 ^ α) // x * x = 1} :=
  let v0 : {x : ZMod (2 ^ α) // x * x = 1} :=
    ⟨1, one_mul 1⟩
  let v1 : {x : ZMod (2 ^ α) // x * x = 1} :=
    ⟨((2 ^ (α - 1) - 1 : ℕ) : ZMod (2 ^ α)),
      mul_self_eq_one_of_mem_two_pow hα (Or.inr (Or.inl rfl))⟩
  let v2 : {x : ZMod (2 ^ α) // x * x = 1} :=
    ⟨((2 ^ (α - 1) + 1 : ℕ) : ZMod (2 ^ α)),
      mul_self_eq_one_of_mem_two_pow hα (Or.inr (Or.inr (Or.inl rfl)))⟩
  let v3 : {x : ZMod (2 ^ α) // x * x = 1} :=
    ⟨((2 ^ α - 1 : ℕ) : ZMod (2 ^ α)),
      mul_self_eq_one_of_mem_two_pow hα (Or.inr (Or.inr (Or.inr rfl)))⟩
  let hd := pairwise_ne_selfInverse_two_pow_of_three_le hα
  { toFun := ![v0, v1, v2, v3]
    invFun := fun x ↦
      if x.1 = v0.1 then 0
      else if x.1 = v1.1 then 1
      else if x.1 = v2.1 then 2
      else 3
    left_inv := fun i ↦ by
      fin_cases i <;> dsimp
      · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hd.1.symm),
          ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hd.2.1.symm),
          ite_eq_right_of_eq_false _ _ (eq_false hd.2.2.2.1.symm),
          ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hd.2.2.1.symm),
          ite_eq_right_of_eq_false _ _ (eq_false hd.2.2.2.2.1.symm),
          ite_eq_right_of_eq_false _ _ (eq_false hd.2.2.2.2.2.symm)]
    right_inv := fun ⟨x, hx2⟩ ↦ by
      rcases (mul_self_eq_one_iff_two_pow_of_three_le hα x).mp hx2 with
        rfl | rfl | rfl | rfl <;> apply Subtype.ext <;> dsimp
      · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]; rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hd.1.symm),
          ite_eq_left_of_eq_true _ _ (eq_true rfl)]; rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hd.2.1.symm),
          ite_eq_right_of_eq_false _ _ (eq_false hd.2.2.2.1.symm),
          ite_eq_left_of_eq_true _ _ (eq_true rfl)]; rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hd.2.2.1.symm),
          ite_eq_right_of_eq_false _ _ (eq_false hd.2.2.2.2.1.symm),
          ite_eq_right_of_eq_false _ _ (eq_false hd.2.2.2.2.2.symm)]; rfl }

/-- For every `m : ℕ`, the number of self-inverse elements in `ZMod (2 ^ m)` is `1` if `m ≤ 1`,
`2` if `m = 2`, and `4` if `3 ≤ m`. -/
theorem card_mul_self_eq_one_two_pow (m : ℕ) :
    Fintype.card {x : ZMod (2 ^ m) // x * x = 1} =
      if m ≤ 1 then 1 else if m = 2 then 2 else 4 := by
  match m with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | k + 3 =>
    have hm : 3 ≤ k + 3 := by omega
    have hm1 : ¬ k + 3 ≤ 1 := by omega
    have hm2 : k + 3 ≠ 2 := by omega
    simp only [hm1, ↓reduceIte, hm2]
    simpa using (Fintype.card_congr (twoPowSelfInverseEquiv hm)).symm

end TwoPow

end SelfInversePrimePower

section GeneralCount

/-- Formula for the number of self-inverse elements (`x * x = 1`) in `ZMod n` in terms of the
`2`-adic valuation and odd prime factors of `n`. -/
def selfInverseCount (n : ℕ) : ℕ :=
  if n.factorization 2 ≤ 1 then 2 ^ (n.primeFactors.erase 2).card
  else if n.factorization 2 = 2 then 2 ^ ((n.primeFactors.erase 2).card + 1)
  else 2 ^ ((n.primeFactors.erase 2).card + 2)

/-- Definitional expansion of `selfInverseCount`. -/
theorem selfInverseCount_def (n : ℕ) :
    selfInverseCount n =
      if n.factorization 2 ≤ 1 then 2 ^ (n.primeFactors.erase 2).card
      else if n.factorization 2 = 2 then 2 ^ ((n.primeFactors.erase 2).card + 1)
      else 2 ^ ((n.primeFactors.erase 2).card + 2) :=
  rfl

/-- For every nonzero natural number `n`, the number of self-inverse elements (`x * x = 1`) in
`ZMod n` equals `selfInverseCount n`. -/
theorem card_mul_self_eq_one (n : ℕ) [NeZero n] :
    Fintype.card {x : ZMod n // x * x = 1} = selfInverseCount n := by
  let e : {x : ZMod n // x * x = 1} ≃
      ∀ p : n.primeFactors, {y : ZMod (p.1 ^ n.factorization p.1) // y * y = 1} :=
    { toFun := fun x p ↦ ⟨primePowPiRingEquiv n x.1 p, by
        rw [← Pi.mul_apply, ← map_mul, x.2, map_one, Pi.one_apply]⟩
      invFun := fun f ↦ ⟨(primePowPiRingEquiv n).symm (fun p ↦ (f p).1), by
        apply (primePowPiRingEquiv n).injective
        ext p
        rw [map_mul, map_one, Pi.mul_apply, RingEquiv.apply_symm_apply, Pi.one_apply]
        exact (f p).2⟩
      left_inv := fun x ↦ Subtype.ext ((primePowPiRingEquiv n).symm_apply_apply x.1)
      right_inv := fun f ↦ funext fun p ↦ Subtype.ext (by
        exact congrArg (fun g : ∀ q : n.primeFactors, ZMod (q.1 ^ n.factorization q.1) ↦ g p)
          ((primePowPiRingEquiv n).apply_symm_apply (fun q ↦ (f q).1))) }
  have hcard : Fintype.card {x : ZMod n // x * x = 1} =
      ∏ p ∈ n.primeFactors, Nat.card {y : ZMod (p ^ n.factorization p) // y * y = 1} := by
    rw [Fintype.card_congr e, Fintype.card_pi]
    simp_rw [← Nat.card_eq_fintype_card]
    exact Finset.prod_coe_sort n.primeFactors
      (fun p ↦ Nat.card {y : ZMod (p ^ n.factorization p) // y * y = 1})
  rw [hcard, selfInverseCount_def]
  have hodd_prod : ∏ p ∈ n.primeFactors.erase 2,
      Nat.card {y : ZMod (p ^ n.factorization p) // y * y = 1} =
      2 ^ (n.primeFactors.erase 2).card := by
    rw [← Finset.prod_const (b := 2)]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_mem : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp
    have hp2 : p ≠ 2 := Finset.ne_of_mem_erase hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpos : 0 < n.factorization p :=
      hp_prime.factorization_pos_of_dvd (NeZero.ne n) (Nat.dvd_of_mem_primeFactors hp_mem)
    exact natCard_mul_self_eq_one_odd_prime_pow hp_prime hp2 hpos
  by_cases h2 : 2 ∈ n.primeFactors
  · rw [← Finset.mul_prod_erase n.primeFactors _ h2, hodd_prod,
      Nat.card_eq_fintype_card, card_mul_self_eq_one_two_pow]
    split_ifs <;> ring
  · have hfac : n.factorization 2 = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    have herase : n.primeFactors.erase 2 = n.primeFactors := Finset.erase_eq_of_notMem h2
    rw [herase] at hodd_prod
    rw [hodd_prod, hfac, herase]
    simp

section ExplicitTwoPowMulOdd

/-- A product `2 ^ m * ∏ i : Fin k, p i ^ α i` of a power of `2` and prime powers is strictly
positive. -/
theorem two_pow_mul_prod_odd_prime_pow_pos {m k : ℕ} {p α : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) : 0 < 2 ^ m * ∏ i : Fin k, p i ^ α i :=
  Nat.mul_pos (pow_pos (by decide) m) (prod_prime_pow_pos hp)

private lemma coprime_two_pow_prod_odd_prime_pow {m k : ℕ} {p α : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, p i ≠ 2) :
    Nat.Coprime (2 ^ m) (∏ i : Fin k, p i ^ α i) := by
  refine Nat.Coprime.pow_left m (Nat.coprime_prod_right_iff.mpr fun i _ ↦ ?_)
  exact Nat.Coprime.pow_right (α i)
    ((Nat.coprime_primes Nat.prime_two (hp i)).mpr (hp2 i).symm)

/-- Evaluation of `selfInverseCount` at `n = 2 ^ m * ∏ i : Fin k, p i ^ α i` for distinct odd
primes `p i` and positive exponents `α i`. -/
theorem selfInverseCount_two_pow_mul_prod_odd_prime_pow {m k : ℕ} {p α : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, p i ≠ 2) (hinj : Function.Injective p)
    (hα : ∀ i, 0 < α i) :
    selfInverseCount (2 ^ m * ∏ i : Fin k, p i ^ α i) =
      if m = 0 ∨ m = 1 then 2 ^ k else if m = 2 then 2 ^ (k + 1) else 2 ^ (k + 2) := by
  set P := ∏ i : Fin k, p i ^ α i
  have hP_pos : 0 < P := prod_prime_pow_pos hp
  have hcop : Nat.Coprime (2 ^ m) P := coprime_two_pow_prod_odd_prime_pow hp hp2
  have hP_pf : P.primeFactors = Finset.image p Finset.univ := primeFactors_prod_prime_pow hp hα
  have h2_not_mem : 2 ∉ P.primeFactors := by
    rw [hP_pf, Finset.mem_image]
    rintro ⟨i, -, hi⟩
    exact hp2 i hi
  have hfac2 : (2 ^ m * P).factorization 2 = m := by
    rw [Nat.factorization_mul (pow_ne_zero m (by decide)) hP_pos.ne', Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,
      Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization]), add_zero]
  have herase : ((2 ^ m * P).primeFactors.erase 2) = P.primeFactors := by
    rw [Nat.Coprime.primeFactors_mul hcop, Finset.erase_union_distrib,
      Finset.erase_eq_of_notMem h2_not_mem]
    have h2erase : (2 ^ m).primeFactors.erase 2 = ∅ := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · rw [Nat.primeFactors_prime_pow hm0 Nat.prime_two]
        simp
    rw [h2erase, Finset.empty_union]
  have hcard : ((2 ^ m * P).primeFactors.erase 2).card = k := by
    rw [herase, primeFactors_prod_prime_pow_card hp hinj hα]
  rw [selfInverseCount_def, hfac2, hcard]
  have hm1 : (m ≤ 1) ↔ (m = 0 ∨ m = 1) := by omega
  simp only [hm1]

/-- For `n = 2 ^ m * ∏ i : Fin k, p i ^ α i` with distinct odd primes `p i` and positive exponents
`α i`, the number of self-inverse elements (`x * x = 1`) in `ZMod n` is `2 ^ k` if `m ∈ {0, 1}`,
`2 ^ (k + 1)` if `m = 2`, and `2 ^ (k + 2)` if `3 ≤ m`. -/
theorem natCard_mul_self_eq_one_two_pow_mul_prod_odd_prime_pow {m k : ℕ} {p α : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, p i ≠ 2) (hinj : Function.Injective p)
    (hα : ∀ i, 0 < α i) :
    Nat.card {x : ZMod (2 ^ m * ∏ i : Fin k, p i ^ α i) // x * x = 1} =
      if m = 0 ∨ m = 1 then 2 ^ k else if m = 2 then 2 ^ (k + 1) else 2 ^ (k + 2) := by
  have : NeZero (2 ^ m * ∏ i : Fin k, p i ^ α i) :=
    ⟨(two_pow_mul_prod_odd_prime_pow_pos hp).ne'⟩
  rw [Nat.card_eq_fintype_card, card_mul_self_eq_one,
    selfInverseCount_two_pow_mul_prod_odd_prime_pow hp hp2 hinj hα]

end ExplicitTwoPowMulOdd

end GeneralCount

end Papers.arxiv_2505_10090
