module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadav Kohen, "A Linear Representation for
   Constant Term Sequences mod $p^a$ with Applications to Uniform Recurrence", arXiv:2503.21988,
   https://arxiv.org/abs/2503.21988. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21988.LinearRep

import Mathlib.Data.Nat.Factorization.Basic

/-!
# Prime-Power Frobenius Lifting, $\tilde{P}$ Reduction, and Modular Linear Representations

This module formalizes the reduction from prime-power moduli $\mathbb{Z}/p^a\mathbb{Z}$ ($a \ge 1$)
to a $p$-Frobenius-invariant Laurent polynomial $\tilde{P}$ in Section 5 of *A Linear
Representation for Constant Term Sequences mod $p^a$ with Applications to Uniform Recurrence*:

1. **Prime-power Frobenius lifting (`pow_prime_pow_eq_expandVars_zmod`)**: for every prime $p$,
   exponent $a \ge 1$, and Laurent polynomial $P$ over $\mathbb{Z}/p^a\mathbb{Z}$,
   $P(\mathbf{x})^{p^a} = P(\mathbf{x}^p)^{p^{a-1}}$.
2. **Maximal $p$-power exponent contraction (`maxPrimeExp`, `tildeLaurent`,
   `tildeLaurentZMod`)**: extracting the largest $p$-power factor $p^\ell$ dividing all nonzero
   exponents of $P(\mathbf{x})^{p^{a-1}} \bmod p^a$ and setting
   $\tilde{P} = \Lambda_{p^\ell}(P^{p^{a-1}})$, proving
   $P(\mathbf{x})^{p^{a-1}} = \tilde{P}(\mathbf{x}^{p^\ell})$,
   $\tilde{P}(\mathbf{x})^p = \tilde{P}(\mathbf{x}^p)$, idempotence
   $\tilde{\tilde{P}} = \tilde{P}$, and specialization $\tilde{P} = P$ when $a = 1$ and $\ell = 0$.
3. **Zero-divisibility equivalence (`exists_dvd_constantTerm_pow_iff_tildeLaurent`)**:
   $\exists n_0,\, p \mid \mathrm{ct}[P^{n_0}] \iff
   \exists n_1,\, p \mid \mathrm{ct}[\tilde{P}^{n_1}]$ with $n_1 = n_0$.
4. **Prime-power residue conversion (`constantTerm_pow_mul_add_prime_pow_sub_one`)**:
   $\mathrm{ct}[P^{p^{a-1} n + k} Q] \equiv
   \mathrm{ct}[\tilde{P}^n \Lambda_{p^\ell}(P^k Q)]$
   modulo $p^a$, together with the prime-power Rowland--Zeilberger congruence, uniform degree
   bound $\tilde{m}$, linear representation $(\mathrm{vec}(Q), \tilde{\gamma}, \tilde{V}(0))$,
   morphic fixed point $\tilde{\alpha}$, and zero contraction $\tilde{\gamma}(0)^{s'} = e_{C,C}$.

## Main declarations

* `ConstantTermSeq.pow_prime_pow_eq_expandVars_zmod`:
  $P(\mathbf{x})^{p^a} = P(\mathbf{x}^p)^{p^{a-1}}$ in $\mathbb{Z}/p^a\mathbb{Z}$.
* `ConstantTermSeq.maxPrimeExp`, `ConstantTermSeq.tildeLaurent`,
  `ConstantTermSeq.tildeLaurentZMod`, `ConstantTermSeq.tildeLaurent_def`,
  `ConstantTermSeq.tildeLaurentZMod_def`.
* `ConstantTermSeq.pow_prime_pow_sub_one_eq_expandVars_tildeLaurent`,
  `ConstantTermSeq.tildeLaurent_pow_prime_eq_expandVars`,
  `ConstantTermSeq.tildeLaurent_idempotent`,
  `ConstantTermSeq.tildeLaurent_one_of_maxPrimeExp_zero`.
* `ConstantTermSeq.dvd_constantTerm_tildeLaurent_pow_of_dvd`,
  `ConstantTermSeq.exists_dvd_constantTerm_pow_iff_tildeLaurent`.
* `ConstantTermSeq.constantTerm_pow_mul_add_prime_pow_sub_one`,
  `ConstantTermSeq.constantTerm_tildeLaurent_pow_mul_add`,
  `ConstantTermSeq.tildeLaurentDegBound`,
  `ConstantTermSeq.rzMatrix_tildeLaurent_mulVec_rzStateVec`,
  `ConstantTermSeq.rzFixedPoint_tildeLaurent_eq_rzStateVec`,
  `ConstantTermSeq.rzMatrix_tildeLaurent_zero_pow_eq_single`.

## Source correspondence

`LinRepForConstantTerms.tex` (Section 5, lines 270–335):
- Definition of $\tilde{P}(\mathbf{x})$: `ConstantTermSeq.maxPrimeExp`,
  `ConstantTermSeq.tildeLaurent`, `ConstantTermSeq.tildeLaurentZMod`,
  `ConstantTermSeq.pow_prime_pow_sub_one_eq_expandVars_tildeLaurent`,
  `ConstantTermSeq.tildeLaurent_pow_prime_eq_expandVars`,
  `ConstantTermSeq.tildeLaurent_idempotent`.
- `\label{zero_conversion}`: `ConstantTermSeq.dvd_constantTerm_tildeLaurent_pow_of_dvd`,
  `ConstantTermSeq.exists_dvd_constantTerm_pow_iff_tildeLaurent`.
- `\label{conversion}`: `ConstantTermSeq.constantTerm_pow_mul_add_prime_pow_sub_one`.
- Unlabeled prime-power RZ congruence, degree bound $\tilde{m}$, linear representation
  $\tilde{\gamma}, \tilde{V}, \tilde{\sigma}, \tilde{\alpha}$, and zero contraction
  $\tilde{\gamma}(0)^{s'} = e_{C,C}$: `ConstantTermSeq.constantTerm_tildeLaurent_pow_mul_add`,
  `ConstantTermSeq.tildeLaurentDegBound`,
  `ConstantTermSeq.rzMatrix_tildeLaurent_mulVec_rzStateVec`,
  `ConstantTermSeq.rzFixedPoint_tildeLaurent_eq_rzStateVec`,
  `ConstantTermSeq.rzMatrix_tildeLaurent_zero_pow_eq_single`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2503_21988

namespace ConstantTermSeq

/-! ### 1. Prime-Power Frobenius Lifting over $\mathbb{Z}/p^a\mathbb{Z}$ -/

section PrimePowerFrobenius

private lemma prime_dvd_choose_of_lt {p m : ℕ} (hp : p.Prime) (hm0 : m ≠ 0) (hmp : m < p) :
    p ∣ p.choose m := by
  have hmul : p.choose m * m.factorial * (p - m).factorial = p.factorial :=
    Nat.choose_mul_factorial_mul_factorial hmp.le
  have hdvd_fact : p ∣ p.factorial := hp.dvd_factorial.mpr le_rfl
  rw [← hmul] at hdvd_fact
  rcases hp.dvd_mul.mp hdvd_fact with h1 | hm2
  · rcases hp.dvd_mul.mp h1 with hchoose | hm1
    · exact hchoose
    · exact absurd (hp.dvd_factorial.mp hm1) (by omega)
  · exact absurd (hp.dvd_factorial.mp hm2) (by omega)

private lemma prime_pow_dvd_pow_prime_sub_pow_prime {R : Type*} [CommRing R] {p k : ℕ}
    (hp : p.Prime) (hk : 1 ≤ k) {x y : R} (hxy : (p : R) ^ k ∣ x - y) :
    (p : R) ^ (k + 1) ∣ x ^ p - y ^ p := by
  obtain ⟨c, hc⟩ := hxy
  have hx : x = y + (p : R) ^ k * c := sub_eq_iff_eq_add'.mp hc
  rw [hx, add_pow]
  have hsplit : ∑ m ∈ Finset.range (p + 1), y ^ m * ((p : R) ^ k * c) ^ (p - m) * (p.choose m : R) =
      (∑ m ∈ Finset.range p, y ^ m * ((p : R) ^ k * c) ^ (p - m) * (p.choose m : R)) + y ^ p := by
    rw [Finset.sum_range_succ]
    simp
  rw [hsplit, add_sub_cancel_right]
  refine Finset.dvd_sum fun m hm ↦ ?_
  have hmp : m < p := Finset.mem_range.mp hm
  have hpos : 1 ≤ p - m := by omega
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one]
    have hexp : k + 1 ≤ k * p := by
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith
    rw [mul_pow, ← pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (p : R) hexp) _
  · obtain ⟨q, hq⟩ := prime_dvd_choose_of_lt hp hm0 hmp
    have hexp : k ≤ k * (p - m) := Nat.le_mul_of_pos_right k hpos
    have hdvd1 : (p : R) ^ k ∣ ((p : R) ^ k * c) ^ (p - m) := by
      rw [mul_pow, ← pow_mul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (p : R) hexp) _
    have hdvd2 : (p : R) ∣ (p.choose m : R) := by
      refine ⟨(q : R), ?_⟩
      rw [← Nat.cast_mul]
      exact congrArg Nat.cast hq
    have hmul : (p : R) ^ (k + 1) ∣ ((p : R) ^ k * c) ^ (p - m) * (p.choose m : R) := by
      rw [pow_succ]
      exact mul_dvd_mul hdvd1 hdvd2
    have hrearr : y ^ m * ((p : R) ^ k * c) ^ (p - m) * (p.choose m : R) =
        y ^ m * (((p : R) ^ k * c) ^ (p - m) * (p.choose m : R)) := by ring
    rw [hrearr]
    exact dvd_mul_of_dvd_right hmul _

private lemma prime_pow_dvd_coeff_pow_prime_pow_sub {r p t : ℕ} (hp : p.Prime)
    (P : AddMonoidAlgebra ℤ (Fin r → ℤ)) (e : Fin r → ℤ) :
    ((p : ℤ) ^ (t + 1)) ∣
      ((P ^ (p ^ (t + 1))).coeff e - (expandVars p P ^ (p ^ t)).coeff e) := by
  induction t generalizing e with
  | zero =>
    simp only [zero_add, pow_one, pow_zero]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    let φ := Int.castRingHom (ZMod p)
    let Φ := AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ
    have h1 : ((P ^ p).coeff e : ZMod p) = ((Φ P) ^ p).coeff e := by
      rw [← map_pow]
      rfl
    have h2 : ((expandVars p P).coeff e : ZMod p) = (expandVars p (Φ P)).coeff e := by
      have hmap : Φ (expandVars p P) = expandVars p (Φ P) := (expandVars_map_ringHom φ p P).symm
      exact congrArg (fun f ↦ f.coeff e) hmap
    rw [h1, h2, pow_prime_eq_expandVars_zmod hp (Φ P), sub_self]
  | succ t ih =>
    let D := P ^ (p ^ (t + 1)) - expandVars p P ^ (p ^ t)
    have hD : ∀ e', ((p : ℤ) ^ (t + 1)) ∣ D.coeff e' := fun e' ↦ by
      simpa [D] using ih e'
    obtain ⟨Q, hQ⟩ : ∃ Q : AddMonoidAlgebra ℤ (Fin r → ℤ),
        D = ((p : ℤ) ^ (t + 1)) • Q := by
      classical
      let fQ : (Fin r → ℤ) →₀ ℤ :=
        Finsupp.onFinset D.coeff.support (fun e' ↦ (hD e').choose) fun e' he' ↦ by
          by_contra hns
          have h0 : D.coeff e' = 0 := Finsupp.notMem_support_iff.mp hns
          have hc : ((p : ℤ) ^ (t + 1)) * (hD e').choose = 0 := (hD e').choose_spec.symm.trans h0
          have hpne : ((p : ℤ) ^ (t + 1)) ≠ 0 := pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero)
          exact he' ((mul_eq_zero.mp hc).resolve_left hpne)
      refine ⟨AddMonoidAlgebra.ofCoeff fQ, ?_⟩
      ext e'
      rw [AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_ofCoeff]
      exact (hD e').choose_spec
    have hpow1 : p ^ (t + 1 + 1) = p ^ (t + 1) * p := by ring
    have hpow2 : p ^ (t + 1) = p ^ t * p := by ring
    have hsplit : P ^ (p ^ (t + 1 + 1)) - expandVars p P ^ (p ^ (t + 1)) =
        (expandVars p P ^ (p ^ t) + D) ^ p - (expandVars p P ^ (p ^ t)) ^ p := by
      have hsum : expandVars p P ^ (p ^ t) + D = P ^ (p ^ (t + 1)) := add_sub_cancel _ _
      have hlhs : P ^ (p ^ (t + 1 + 1)) = (expandVars p P ^ (p ^ t) + D) ^ p := by
        rw [hpow1, pow_mul, hsum]
      have hrhs : expandVars p P ^ (p ^ (t + 1)) = (expandVars p P ^ (p ^ t)) ^ p := by
        rw [hpow2, pow_mul]
      rw [hlhs, hrhs]
    have hcoeff_sub : (P ^ (p ^ (t + 1 + 1))).coeff e - (expandVars p P ^ (p ^ (t + 1))).coeff e =
        (P ^ (p ^ (t + 1 + 1)) - expandVars p P ^ (p ^ (t + 1))).coeff e := rfl
    rw [hcoeff_sub, hsplit, hQ]
    let B := expandVars p P ^ (p ^ t)
    let C := ((p : ℤ) ^ (t + 1)) • Q
    have hC : ((p : AddMonoidAlgebra ℤ (Fin r → ℤ)) ^ (t + 1)) ∣ C := by
      refine ⟨Q, ?_⟩
      dsimp only [C]
      rw [Algebra.smul_def]
      norm_cast
    have hdvd_alg : ((p : AddMonoidAlgebra ℤ (Fin r → ℤ)) ^ (t + 1 + 1)) ∣
        ((B + C) ^ p - B ^ p) :=
      prime_pow_dvd_pow_prime_sub_pow_prime hp (by omega)
        (by simpa [add_sub_cancel_left] using hC)
    obtain ⟨W, hW⟩ := hdvd_alg
    have hcoeff := congrArg (fun f : AddMonoidAlgebra ℤ (Fin r → ℤ) ↦ f.coeff e) hW
    refine ⟨W.coeff e, ?_⟩
    have hW_coeff : (((p : AddMonoidAlgebra ℤ (Fin r → ℤ)) ^ (t + 1 + 1)) * W).coeff e =
        ((p : ℤ) ^ (t + 1 + 1)) * W.coeff e := by
      have hsmul : ((p : AddMonoidAlgebra ℤ (Fin r → ℤ)) ^ (t + 1 + 1)) * W =
          ((p : ℤ) ^ (t + 1 + 1)) • W := by
        rw [Algebra.smul_def]
        norm_cast
      rw [hsmul, AddMonoidAlgebra.coeff_smul]
      rfl
    rw [hW_coeff] at hcoeff
    simpa [B, C] using hcoeff

/-- **Prime-power Frobenius lifting**: for every prime `p`, exponent `a ≥ 1`, and Laurent
polynomial `P` over `ZMod (p ^ a)`, $P(\mathbf{x})^{p^a} = P(\mathbf{x}^p)^{p^{a-1}}$. -/
theorem pow_prime_pow_eq_expandVars_zmod {r p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (P : AddMonoidAlgebra (ZMod (p ^ a)) (Fin r → ℤ)) :
    P ^ (p ^ a) = expandVars p (P ^ (p ^ (a - 1))) := by
  let P₀ : AddMonoidAlgebra ℤ (Fin r → ℤ) :=
    AddMonoidAlgebra.ofCoeff
      (P.coeff.mapRange (fun x : ZMod (p ^ a) ↦ (x.val : ℤ)) (by simp))
  let φ := Int.castRingHom (ZMod (p ^ a))
  let Φ := AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ
  have hlift : Φ P₀ = P := by
    ext e
    rw [AddMonoidAlgebra.coeff_mapRingHom]
    simpa [P₀, φ] using @ZMod.natCast_zmod_val (p ^ a) ⟨pow_ne_zero a hp.ne_zero⟩ (P.coeff e)
  have hexp_map : Φ (expandVars p (P₀ ^ (p ^ (a - 1)))) =
      expandVars p (Φ (P₀ ^ (p ^ (a - 1)))) :=
    (expandVars_map_ringHom φ p (P₀ ^ (p ^ (a - 1)))).symm
  conv_lhs => rw [← hlift]
  conv_rhs => rw [← hlift]
  rw [← map_pow, ← map_pow, ← hexp_map]
  ext e
  rw [AddMonoidAlgebra.coeff_mapRingHom, AddMonoidAlgebra.coeff_mapRingHom,
    ← sub_eq_zero]
  change ((P₀ ^ (p ^ a)).coeff e : ZMod (p ^ a)) -
    ((expandVars p (P₀ ^ (p ^ (a - 1)))).coeff e : ZMod (p ^ a)) = 0
  rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have ha_eq : (a - 1) + 1 = a := Nat.sub_add_cancel ha
  have h := prime_pow_dvd_coeff_pow_prime_pow_sub (t := a - 1) hp P₀ e
  rw [ha_eq, ← Nat.cast_pow, ← map_pow (expandVars p) P₀ (p ^ (a - 1))] at h
  exact h

end PrimePowerFrobenius

/-! ### 2. Maximal $p$-Power Exponent Contraction $\tilde{P}$ -/

section TildeLaurent

/-- The maximal `ℓ : ℕ` such that `(p ^ ℓ : ℤ)` divides every coordinate of every nonzero
exponent vector in the support of `G`, defaulting to `0` when all exponents in `G.coeff.support`
are zero. -/
noncomputable def maxPrimeExp {R : Type*} [Semiring R] {r : ℕ} (p : ℕ)
    (G : AddMonoidAlgebra R (Fin r → ℤ)) : ℕ :=
  let coords : Finset ℤ :=
    (G.coeff.support.biUnion fun e ↦ Finset.univ.image fun j ↦ e j).filter (· ≠ 0)
  if h : coords.Nonempty then
    coords.inf' h fun z ↦ z.natAbs.factorization p
  else 0

/-- Definitional equality for `ConstantTermSeq.maxPrimeExp`. -/
theorem maxPrimeExp_def {R : Type*} [Semiring R] {r : ℕ} (p : ℕ)
    (G : AddMonoidAlgebra R (Fin r → ℤ)) :
    maxPrimeExp p G =
      let coords : Finset ℤ :=
        (G.coeff.support.biUnion fun e ↦ Finset.univ.image fun j ↦ e j).filter (· ≠ 0)
      if h : coords.Nonempty then
        coords.inf' h fun z ↦ z.natAbs.factorization p
      else 0 := rfl

/-- For any `p`, `(p ^ maxPrimeExp p G : ℤ)` divides every coordinate of every exponent in
`G.coeff.support`. -/
theorem prime_pow_maxPrimeExp_dvd {R : Type*} [Semiring R] {r p : ℕ}
    (G : AddMonoidAlgebra R (Fin r → ℤ)) {e : Fin r → ℤ} (he : e ∈ G.coeff.support)
    (j : Fin r) :
    ((p ^ maxPrimeExp p G : ℕ) : ℤ) ∣ e j := by
  by_cases hej : e j = 0
  · simp [hej]
  · let coords : Finset ℤ :=
      (G.coeff.support.biUnion fun e' ↦ Finset.univ.image fun j' ↦ e' j').filter (· ≠ 0)
    have hmem : e j ∈ coords := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨e, he, ?_⟩, hej⟩
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    have hne : coords.Nonempty := ⟨e j, hmem⟩
    have hle : maxPrimeExp p G ≤ (e j).natAbs.factorization p := by
      simp only [maxPrimeExp_def]
      split_ifs with h
      · exact Finset.inf'_le (f := fun z : ℤ ↦ z.natAbs.factorization p) hmem
      · exact absurd hne h
    rw [Int.ofNat_dvd_left]
    exact (pow_dvd_pow p hle).trans (Nat.ordProj_dvd (e j).natAbs p)

/-- Maximality of `maxPrimeExp p G`: if `G` has at least one nonzero exponent coordinate in its
support, then `p ^ (maxPrimeExp p G + 1)` fails to divide some coordinate of some exponent in
`G.coeff.support`. -/
theorem exists_not_prime_pow_succ_maxPrimeExp_dvd {R : Type*} [Semiring R] {r p : ℕ}
    (hp : p.Prime) (G : AddMonoidAlgebra R (Fin r → ℤ))
    (hnonconst : ∃ e ∈ G.coeff.support, ∃ j : Fin r, e j ≠ 0) :
    ∃ e ∈ G.coeff.support, ∃ j : Fin r, ¬ (((p ^ (maxPrimeExp p G + 1) : ℕ) : ℤ) ∣ e j) := by
  let coords : Finset ℤ :=
    (G.coeff.support.biUnion fun e' ↦ Finset.univ.image fun j' ↦ e' j').filter (· ≠ 0)
  obtain ⟨e₀, he₀, j₀, he₀j₀⟩ := hnonconst
  have hmem₀ : e₀ j₀ ∈ coords := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨e₀, he₀, ?_⟩, he₀j₀⟩
    exact Finset.mem_image.mpr ⟨j₀, Finset.mem_univ j₀, rfl⟩
  have hne : coords.Nonempty := ⟨e₀ j₀, hmem₀⟩
  obtain ⟨z, hz_mem, hz_eq⟩ := Finset.exists_mem_eq_inf' hne fun z ↦ z.natAbs.factorization p
  obtain ⟨hz_bi, hz_ne⟩ := Finset.mem_filter.mp hz_mem
  obtain ⟨e, he, hz_im⟩ := Finset.mem_biUnion.mp hz_bi
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz_im
  refine ⟨e, he, j, fun hdvd ↦ ?_⟩
  rw [Int.ofNat_dvd_left] at hdvd
  have hle_inf : coords.inf' hne (fun z : ℤ ↦ z.natAbs.factorization p) = maxPrimeExp p G := by
    simp only [maxPrimeExp_def]
    split_ifs with h
    · rfl
    · exact absurd hne h
  have hle : maxPrimeExp p G + 1 ≤ (e j).natAbs.factorization p :=
    (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hz_ne)).mp hdvd
  omega

/-- Decimating `G` by `p ^ maxPrimeExp p G` and re-expanding variables recovers `G` identically. -/
theorem expandVars_laurentLambda_maxPrimeExp {R : Type*} [Semiring R] {r p : ℕ} (hp : p.Prime)
    (G : AddMonoidAlgebra R (Fin r → ℤ)) :
    expandVars (p ^ maxPrimeExp p G) (laurentLambda (p ^ maxPrimeExp p G) G) = G := by
  have hk_pos : 0 < p ^ maxPrimeExp p G := pow_pos hp.pos _
  ext e
  by_cases he : e ∈ G.coeff.support
  · have hdvd : ∀ j, ((p ^ maxPrimeExp p G : ℕ) : ℤ) ∣ e j :=
      fun j ↦ prime_pow_maxPrimeExp_dvd G he j
    let e' : Fin r → ℤ := fun j ↦ e j / ((p ^ maxPrimeExp p G : ℕ) : ℤ)
    have heq : (fun j ↦ ((p ^ maxPrimeExp p G : ℕ) : ℤ) * e' j) = e :=
      funext fun j ↦ Int.mul_ediv_cancel' (hdvd j)
    conv_lhs => rw [← heq]
    rw [coeff_expandVars_mul hk_pos, coeff_laurentLambda_of_pos hk_pos, heq]
  · have hzero : G.coeff e = 0 := Finsupp.notMem_support_iff.mp he
    rw [hzero]
    by_cases hex : ∃ e' : Fin r → ℤ, (fun j ↦ ((p ^ maxPrimeExp p G : ℕ) : ℤ) * e' j) = e
    · obtain ⟨e', rfl⟩ := hex
      rw [coeff_expandVars_mul hk_pos, coeff_laurentLambda_of_pos hk_pos, hzero]
    · rw [expandVars_def, AddMonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_of_notMem_range]
      rintro ⟨e', heq⟩
      exact hex ⟨e', heq⟩

/-- **Section 5 reduction $\tilde{P}$**: given a Laurent polynomial `P` over a semiring `R`,
prime `p`, and exponent `a ≥ 1`,
$\tilde{P}(\mathbf{x}) := \Lambda_{p^\ell}(P(\mathbf{x})^{p^{a-1}})$
where $\ell = \mathrm{maxPrimeExp}(p, P^{p^{a-1}})$. -/
noncomputable def tildeLaurent {R : Type*} [Semiring R] {r : ℕ} (p a : ℕ)
    (P : AddMonoidAlgebra R (Fin r → ℤ)) : AddMonoidAlgebra R (Fin r → ℤ) :=
  let G := P ^ (p ^ (a - 1))
  laurentLambda (p ^ maxPrimeExp p G) G

/-- Definitional equality for `ConstantTermSeq.tildeLaurent`. -/
theorem tildeLaurent_def {R : Type*} [Semiring R] {r : ℕ} (p a : ℕ)
    (P : AddMonoidAlgebra R (Fin r → ℤ)) :
    tildeLaurent p a P =
      laurentLambda (p ^ maxPrimeExp p (P ^ (p ^ (a - 1)))) (P ^ (p ^ (a - 1))) :=
  rfl

/-- Integer-coefficient wrapper for $\tilde{P}$ modulo $p^a$. -/
noncomputable def tildeLaurentZMod {r : ℕ} (p a : ℕ)
    (P : AddMonoidAlgebra ℤ (Fin r → ℤ)) : AddMonoidAlgebra (ZMod (p ^ a)) (Fin r → ℤ) :=
  tildeLaurent p a (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) (Int.castRingHom (ZMod (p ^ a))) P)

/-- Definitional equality for `ConstantTermSeq.tildeLaurentZMod`. -/
theorem tildeLaurentZMod_def {r : ℕ} (p a : ℕ) (P : AddMonoidAlgebra ℤ (Fin r → ℤ)) :
    tildeLaurentZMod p a P =
      tildeLaurent p a
        (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) (Int.castRingHom (ZMod (p ^ a))) P) :=
  rfl

/-- Defining expansion identity: $P(\mathbf{x})^{p^{a-1}} = \tilde{P}(\mathbf{x}^{p^\ell})$. -/
theorem pow_prime_pow_sub_one_eq_expandVars_tildeLaurent {R : Type*} [Semiring R] {r p : ℕ}
    (hp : p.Prime) (a : ℕ) (P : AddMonoidAlgebra R (Fin r → ℤ)) :
    P ^ (p ^ (a - 1)) =
      expandVars (p ^ maxPrimeExp p (P ^ (p ^ (a - 1)))) (tildeLaurent p a P) :=
  (expandVars_laurentLambda_maxPrimeExp hp (P ^ (p ^ (a - 1)))).symm

/-- **Frobenius invariance of $\tilde{P}$**: over `ZMod (p ^ a)` (`p` prime, `a ≥ 1`),
$\tilde{P}(\mathbf{x})^p = \tilde{P}(\mathbf{x}^p)$. -/
theorem tildeLaurent_pow_prime_eq_expandVars {r p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (P : AddMonoidAlgebra (ZMod (p ^ a)) (Fin r → ℤ)) :
    tildeLaurent p a P ^ p = expandVars p (tildeLaurent p a P) := by
  let ℓ := maxPrimeExp p (P ^ (p ^ (a - 1)))
  have hk_pos : 0 < p ^ ℓ := pow_pos hp.pos ℓ
  have hrel : P ^ (p ^ (a - 1)) = expandVars (p ^ ℓ) (tildeLaurent p a P) :=
    pow_prime_pow_sub_one_eq_expandVars_tildeLaurent hp a P
  have h1 : expandVars (p ^ ℓ) (tildeLaurent p a P ^ p) = P ^ (p ^ a) := by
    rw [map_pow, ← hrel, ← pow_mul]
    congr 1
    rw [← pow_succ, Nat.sub_add_cancel ha]
  have h2 : expandVars (p ^ ℓ) (expandVars p (tildeLaurent p a P)) = P ^ (p ^ a) := by
    rw [expandVars_expandVars, mul_comm, ← expandVars_expandVars, ← hrel,
      ← pow_prime_pow_eq_expandVars_zmod hp ha P]
  exact (Function.LeftInverse.injective (laurentLambda_expandVars hk_pos)) (h1.trans h2.symm)

/-- When `a = 1` and `maxPrimeExp p P = 0`, $\tilde{P}$ coincides identically with $P$. -/
theorem tildeLaurent_one_of_maxPrimeExp_zero {R : Type*} [Semiring R] {r : ℕ} (p : ℕ)
    (P : AddMonoidAlgebra R (Fin r → ℤ)) (hℓ : maxPrimeExp p P = 0) :
    tildeLaurent p 1 P = P := by
  simp [tildeLaurent_def, hℓ]

/-- **Idempotence $\tilde{\tilde{P}} = \tilde{P}$** over `ZMod (p ^ a)` (`p` prime, `a ≥ 1`). -/
theorem tildeLaurent_idempotent {r p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (P : AddMonoidAlgebra (ZMod (p ^ a)) (Fin r → ℤ)) :
    tildeLaurent p a (tildeLaurent p a P) = tildeLaurent p a P := by
  let P₁ := tildeLaurent p a P
  have hfrob : ∀ t : ℕ, P₁ ^ (p ^ t) = expandVars (p ^ t) P₁ := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, pow_mul, ih, ← map_pow, tildeLaurent_pow_prime_eq_expandVars hp ha,
        expandVars_expandVars]
  have hpow : P₁ ^ (p ^ (a - 1)) = expandVars (p ^ (a - 1)) P₁ := hfrob (a - 1)
  have hinj : Function.Injective (fun e : Fin r → ℤ ↦
      fun i ↦ ((p ^ (a - 1) : ℕ) : ℤ) * e i) := fun _ _ h ↦ funext fun i ↦
    mul_left_cancel₀ (Int.natCast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)) (congrFun h i)
  have hsupp_expand : ∀ f ∈ (expandVars (p ^ (a - 1)) P₁).coeff.support,
      ∃ e ∈ P₁.coeff.support, (fun i ↦ ((p ^ (a - 1) : ℕ) : ℤ) * e i) = f := by
    intro f hf
    rw [expandVars_def, Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mapDomain] at hf
    by_contra hns
    rw [Finsupp.mapDomain_of_notMem_range] at hf
    · exact hf rfl
    · rintro ⟨e, heq⟩
      exact hns ⟨e, Finsupp.mem_support_iff.mpr fun h0 ↦ by
        rw [← heq, Finsupp.mapDomain_apply_of_injective hinj, h0] at hf
        exact hf rfl, heq⟩
  by_cases hnonconst : ∃ e ∈ P₁.coeff.support, ∃ j : Fin r, e j ≠ 0
  · have hex := exists_not_prime_pow_succ_maxPrimeExp_dvd hp (P ^ (p ^ (a - 1)))
    obtain ⟨e₀, he₀, j₀, he₀j₀⟩ := hnonconst
    have hG_nonconst : ∃ e ∈ (P ^ (p ^ (a - 1))).coeff.support, ∃ j : Fin r, e j ≠ 0 := by
      let ℓ := maxPrimeExp p (P ^ (p ^ (a - 1)))
      have hk_pos : 0 < p ^ ℓ := pow_pos hp.pos ℓ
      refine ⟨fun j ↦ ((p ^ ℓ : ℕ) : ℤ) * e₀ j, ?_, j₀, ?_⟩
      · rw [Finsupp.mem_support_iff] at he₀ ⊢
        have hcoeff_eq : P₁.coeff e₀ = (P ^ (p ^ (a - 1))).coeff
            (fun j ↦ ((p ^ ℓ : ℕ) : ℤ) * e₀ j) := by
          change (tildeLaurent p a P).coeff e₀ = _
          rw [tildeLaurent_def, coeff_laurentLambda_of_pos hk_pos]
        rwa [← hcoeff_eq]
      · exact mul_ne_zero (Int.natCast_ne_zero.mpr hk_pos.ne') he₀j₀
    obtain ⟨e₁, he₁, j₁, hndvd₁⟩ := hex hG_nonconst
    let ℓ := maxPrimeExp p (P ^ (p ^ (a - 1)))
    have hk_pos : 0 < p ^ ℓ := pow_pos hp.pos ℓ
    let e₁' : Fin r → ℤ := fun j ↦ e₁ j / ((p ^ ℓ : ℕ) : ℤ)
    have hdvd₁ : ∀ j, ((p ^ ℓ : ℕ) : ℤ) ∣ e₁ j :=
      fun j ↦ prime_pow_maxPrimeExp_dvd (P ^ (p ^ (a - 1))) he₁ j
    have he₁_eq : (fun j ↦ ((p ^ ℓ : ℕ) : ℤ) * e₁' j) = e₁ :=
      funext fun j ↦ Int.mul_ediv_cancel' (hdvd₁ j)
    have he₁'_mem : e₁' ∈ P₁.coeff.support := by
      rw [Finsupp.mem_support_iff] at he₁ ⊢
      have hcoeff_eq : P₁.coeff e₁' = (P ^ (p ^ (a - 1))).coeff e₁ := by
        change (tildeLaurent p a P).coeff e₁' = _
        rw [tildeLaurent_def, coeff_laurentLambda_of_pos hk_pos, he₁_eq]
      rw [hcoeff_eq]
      exact he₁
    have hge_sub : a - 1 ≤ maxPrimeExp p (P₁ ^ (p ^ (a - 1))) := by
      simp only [maxPrimeExp_def]
      split_ifs with hcoords
      · refine Finset.le_inf' hcoords _ fun z hz ↦ ?_
        obtain ⟨hz_bi, hz_ne⟩ := Finset.mem_filter.mp hz
        obtain ⟨f, hf, hz_im⟩ := Finset.mem_biUnion.mp hz_bi
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz_im
        rw [hpow] at hf
        obtain ⟨e, _, rfl⟩ := hsupp_expand f hf
        have hnat : ((p ^ (a - 1) : ℕ) : ℤ) * e j ≠ 0 := hz_ne
        have hdvd_nat : p ^ (a - 1) ∣ (((p ^ (a - 1) : ℕ) : ℤ) * e j).natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          exact dvd_mul_right _ _
        exact (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hnat)).mp hdvd_nat
      · exfalso
        apply hcoords
        refine ⟨((p ^ (a - 1) : ℕ) : ℤ) * e₀ j₀, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
        · refine Finset.mem_biUnion.mpr ⟨fun i ↦ ((p ^ (a - 1) : ℕ) : ℤ) * e₀ i, ?_, ?_⟩
          · rw [hpow, Finsupp.mem_support_iff, coeff_expandVars_mul (pow_pos hp.pos _)]
            exact Finsupp.mem_support_iff.mp he₀
          · exact Finset.mem_image.mpr ⟨j₀, Finset.mem_univ j₀, rfl⟩
        · exact mul_ne_zero (Int.natCast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)) he₀j₀
    have hlt_succ : maxPrimeExp p (P₁ ^ (p ^ (a - 1))) < (a - 1) + 1 := by
      by_contra hnot
      have hle_exp : (a - 1) + 1 ≤ maxPrimeExp p (P₁ ^ (p ^ (a - 1))) := Nat.not_lt.mp hnot
      let f₁ : Fin r → ℤ := fun j ↦ ((p ^ (a - 1) : ℕ) : ℤ) * e₁' j
      have hf₁_mem : f₁ ∈ (P₁ ^ (p ^ (a - 1))).coeff.support := by
        rw [hpow, Finsupp.mem_support_iff, coeff_expandVars_mul (pow_pos hp.pos _)]
        exact Finsupp.mem_support_iff.mp he₁'_mem
      have hdvd_f₁ : ((p ^ maxPrimeExp p (P₁ ^ (p ^ (a - 1))) : ℕ) : ℤ) ∣
          ((p ^ (a - 1) : ℕ) : ℤ) * e₁' j₁ :=
        prime_pow_maxPrimeExp_dvd (P₁ ^ (p ^ (a - 1))) hf₁_mem j₁
      have hp_dvd_e₁' : (p : ℤ) ∣ e₁' j₁ := by
        have hp_pow_le : ((p ^ ((a - 1) + 1) : ℕ) : ℤ) ∣
            ((p ^ (a - 1) : ℕ) : ℤ) * e₁' j₁ :=
          (Int.ofNat_dvd.mpr (pow_dvd_pow p hle_exp)).trans hdvd_f₁
        rw [pow_succ] at hp_pow_le
        push_cast at hp_pow_le
        exact (mul_dvd_mul_iff_left
          (Int.natCast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero))).mp hp_pow_le
      apply hndvd₁
      have he₁_j₁ : e₁ j₁ = ((p ^ ℓ : ℕ) : ℤ) * e₁' j₁ := (congrFun he₁_eq j₁).symm
      rw [he₁_j₁, pow_succ]
      push_cast
      exact mul_dvd_mul_left _ hp_dvd_e₁'
    have hℓ_eq : maxPrimeExp p (P₁ ^ (p ^ (a - 1))) = a - 1 := by omega
    change tildeLaurent p a P₁ = P₁
    rw [tildeLaurent_def, hℓ_eq, hpow]
    exact laurentLambda_expandVars (pow_pos hp.pos _) P₁
  · push Not at hnonconst
    have hℓ_zero : maxPrimeExp p (P₁ ^ (p ^ (a - 1))) = 0 := by
      simp only [maxPrimeExp_def]
      split_ifs with hcoords
      · exfalso
        obtain ⟨z, hz⟩ := hcoords
        obtain ⟨hz_bi, hz_ne⟩ := Finset.mem_filter.mp hz
        obtain ⟨f, hf, hz_im⟩ := Finset.mem_biUnion.mp hz_bi
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz_im
        rw [hpow] at hf
        obtain ⟨e, he_s, rfl⟩ := hsupp_expand f hf
        exact hz_ne (by simp [hnonconst e he_s j])
      · rfl
    have hexp_id : expandVars (p ^ (a - 1)) P₁ = P₁ := by
      have hk_pos : 0 < p ^ (a - 1) := pow_pos hp.pos (a - 1)
      generalize hQ : P₁ = Q at hnonconst ⊢
      ext f
      by_cases hf : f ∈ (expandVars (p ^ (a - 1)) Q).coeff.support
      · rw [expandVars_def, Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mapDomain] at hf
        have hex : ∃ e ∈ Q.coeff.support, (fun i ↦ ((p ^ (a - 1) : ℕ) : ℤ) * e i) = f := by
          by_contra hns
          rw [Finsupp.mapDomain_of_notMem_range] at hf
          · exact hf rfl
          · rintro ⟨e, heq⟩
            exact hns ⟨e, Finsupp.mem_support_iff.mpr fun h0 ↦ by
              rw [← heq, Finsupp.mapDomain_apply_of_injective hinj, h0] at hf
              exact hf rfl, heq⟩
        obtain ⟨e, he_s, rfl⟩ := hex
        have he0 : e = 0 := funext fun j ↦ hnonconst e he_s j
        subst he0
        have heq_fn : (fun i ↦ ((p ^ (a - 1) : ℕ) : ℤ) * (0 : Fin r → ℤ) i) = 0 := by
          ext _; simp
        conv_lhs => rw [coeff_expandVars_mul hk_pos]
        rw [heq_fn]
      · have h1 : (expandVars (p ^ (a - 1)) Q).coeff f = 0 := Finsupp.notMem_support_iff.mp hf
        rw [h1]
        by_cases hfQ : f ∈ Q.coeff.support
        · have hf0 : f = 0 := funext fun j ↦ hnonconst f hfQ j
          subst hf0
          exfalso
          apply hf
          rw [Finsupp.mem_support_iff] at hfQ ⊢
          have heq0 : (0 : Fin r → ℤ) = fun j ↦ ((p ^ (a - 1) : ℕ) : ℤ) * (0 : Fin r → ℤ) j := by
            ext _; simp
          conv_lhs => rw [heq0, coeff_expandVars_mul hk_pos]
          exact hfQ
        · exact (Finsupp.notMem_support_iff.mp hfQ).symm
    change tildeLaurent p a P₁ = P₁
    rw [tildeLaurent_def, hℓ_zero, pow_zero, laurentLambda_one_apply, hpow, hexp_id]

end TildeLaurent

/-! ### 3. Zero Conversion (Lemma `\ref{zero_conversion}`) and Residue Conversion -/

section ConversionAndZeroEquiv

private lemma constantTerm_expandVars {R : Type*} [Semiring R] {r k : ℕ} (hk : 0 < k)
    (Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    constantTerm (expandVars k Q) = constantTerm Q := by
  have h0 : (0 : Fin r → ℤ) = fun _ ↦ (k : ℤ) * (0 : ℤ) := by ext _; simp
  rw [constantTerm_def, constantTerm_def]
  conv_lhs => rw [h0, coeff_expandVars_mul hk]
  rfl

/-- Constant term of $\tilde{P}_a^n$ in `ZMod (p ^ a)` agrees with the mod-$p^a$ reduction of
$\mathrm{ct}[P^{p^{a-1} n}]$. -/
theorem constantTerm_tildeLaurentZMod_pow {r p a : ℕ} (hp : p.Prime)
    (P : AddMonoidAlgebra ℤ (Fin r → ℤ)) (n : ℕ) :
    constantTerm (tildeLaurentZMod p a P ^ n) =
      ((constantTerm (P ^ (p ^ (a - 1) * n)) : ℤ) : ZMod (p ^ a)) := by
  let Φ := AddMonoidAlgebra.mapRingHom (Fin r → ℤ) (Int.castRingHom (ZMod (p ^ a)))
  let ℓ := maxPrimeExp p ((Φ P) ^ (p ^ (a - 1)))
  have hk_pos : 0 < p ^ ℓ := pow_pos hp.pos ℓ
  have h1 : constantTerm (tildeLaurentZMod p a P ^ n) =
      constantTerm (expandVars (p ^ ℓ) (tildeLaurentZMod p a P ^ n)) :=
    (constantTerm_expandVars hk_pos (tildeLaurentZMod p a P ^ n)).symm
  have h2 : expandVars (p ^ ℓ) (tildeLaurentZMod p a P ^ n) = (Φ P) ^ (p ^ (a - 1) * n) := by
    rw [map_pow, tildeLaurentZMod_def,
      ← pow_prime_pow_sub_one_eq_expandVars_tildeLaurent hp a (Φ P), ← pow_mul]
  rw [h1, h2, ← map_pow, constantTerm_map_ringHom]
  rfl

/-- **Lemma `\ref{zero_conversion}` (forward direction)**: if $p \mid \mathrm{ct}[P^{n_0}]$, then
$p \mid \mathrm{ct}[\tilde{P}^{n_0}]$ (stated as vanishing of the mod-$p$ cast of
`constantTerm (tildeLaurentZMod p a P ^ n₀)`). -/
theorem dvd_constantTerm_tildeLaurent_pow_of_dvd {r p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (P : AddMonoidAlgebra ℤ (Fin r → ℤ)) {n₀ : ℕ} (hdvd : (p : ℤ) ∣ constantTerm (P ^ n₀)) :
    ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p)
      (constantTerm (tildeLaurentZMod p a P ^ n₀)) = 0 := by
  rw [constantTerm_tildeLaurentZMod_pow hp]
  have hcast : ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p)
      ((constantTerm (P ^ (p ^ (a - 1) * n₀)) : ℤ) : ZMod (p ^ a)) =
      ((constantTerm (P ^ (p ^ (a - 1) * n₀)) : ℤ) : ZMod p) := by
    simp
  rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  let Φ₁ := AddMonoidAlgebra.mapRingHom (Fin r → ℤ) (Int.castRingHom (ZMod p))
  let m := laurentDeg (Φ₁ P)
  have hP : laurentDeg (Φ₁ P) - 1 ≤ m := Nat.sub_le _ _
  have h0 : constantTerm ((Φ₁ P) ^ n₀) = 0 := by
    rw [← map_pow, constantTerm_map_ringHom]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  have hV0 : rzMatrix (Φ₁ P) p m 0 ^ (m + 1) *ᵥ rzStateVec (Φ₁ P) m n₀ = 0 := by
    rw [rzMatrix_zero_pow_mulVec hp.two_le (Φ₁ P) le_rfl, rzStateVec_apply_boxZero, h0, zero_smul]
  have hV_iter : ∀ t : ℕ,
      rzStateVec (Φ₁ P) m (p ^ t * n₀) = rzMatrix (Φ₁ P) p m 0 ^ t *ᵥ rzStateVec (Φ₁ P) m n₀ := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hexp : p ^ (t + 1) * n₀ = p * (p ^ t * n₀) + 0 := by ring
      rw [hexp, ← rzMatrix_mulVec_rzStateVec hp.pos hp.pos (pow_prime_eq_expandVars_zmod hp (Φ₁ P))
        hP, ih, pow_succ', Matrix.mulVec_mulVec]
  have hV_all : rzMatrix (Φ₁ P) p m 0 ^ (m + 1) *ᵥ rzStateVec (Φ₁ P) m (p ^ (a - 1) * n₀) = 0 := by
    rw [hV_iter (a - 1), Matrix.mulVec_mulVec, ← pow_add, add_comm (m + 1), pow_add,
      ← Matrix.mulVec_mulVec, hV0, Matrix.mulVec_zero]
  rw [rzMatrix_zero_pow_eq_single_of_le hp.two_le (Φ₁ P) le_rfl] at hV_all
  have hct_mod : constantTerm ((Φ₁ P) ^ (p ^ (a - 1) * n₀)) = 0 := by
    have hbox := congrFun hV_all laurentBoxZero
    simpa [Matrix.single_mulVec_eq, ← AddMonoidAlgebra.one_def, rzStateVec_apply_boxZero] using hbox
  rw [← map_pow, constantTerm_map_ringHom] at hct_mod
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hct_mod

/-- **Lemma `\ref{zero_conversion}`**: there exists $n_0 \in \mathbb{N}$ with
$p \mid \mathrm{ct}[P^{n_0}]$ if and only if there exists $n_1 \in \mathbb{N}$ with
$p \mid \mathrm{ct}[\tilde{P}^{n_1}]$ (and one may take $n_1 = n_0$). -/
theorem exists_dvd_constantTerm_pow_iff_tildeLaurent {r p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (P : AddMonoidAlgebra ℤ (Fin r → ℤ)) :
    (∃ n₀ : ℕ, (p : ℤ) ∣ constantTerm (P ^ n₀)) ↔
      (∃ n₁ : ℕ, ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p)
        (constantTerm (tildeLaurentZMod p a P ^ n₁)) = 0) := by
  constructor
  · rintro ⟨n₀, hn₀⟩
    exact ⟨n₀, dvd_constantTerm_tildeLaurent_pow_of_dvd hp ha P hn₀⟩
  · rintro ⟨n₁, hn₁⟩
    rw [constantTerm_tildeLaurentZMod_pow hp] at hn₁
    have hcast : ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p)
        ((constantTerm (P ^ (p ^ (a - 1) * n₁)) : ℤ) : ZMod (p ^ a)) =
        ((constantTerm (P ^ (p ^ (a - 1) * n₁)) : ℤ) : ZMod p) := by
      simp
    rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hn₁
    exact ⟨p ^ (a - 1) * n₁, hn₁⟩

/-- **Proposition `\ref{conversion}`**: for all Laurent polynomials `P, Q` over `ZMod (p ^ a)`,
$n \in \mathbb{N}$, and $k \in \mathbb{N}$,
$\mathrm{ct}[P^{p^{a-1} n + k} Q] = \mathrm{ct}[\tilde{P}^n \cdot \Lambda_{p^\ell}(P^k Q)]$. -/
theorem constantTerm_pow_mul_add_prime_pow_sub_one {r p a : ℕ} (hp : p.Prime)
    (P Q : AddMonoidAlgebra (ZMod (p ^ a)) (Fin r → ℤ)) (n k : ℕ) :
    constantTerm (P ^ (p ^ (a - 1) * n + k) * Q) =
      constantTerm (tildeLaurent p a P ^ n *
        laurentLambda (p ^ maxPrimeExp p (P ^ (p ^ (a - 1)))) (P ^ k * Q)) := by
  let ℓ := maxPrimeExp p (P ^ (p ^ (a - 1)))
  have hk_pos : 0 < p ^ ℓ := pow_pos hp.pos ℓ
  rw [pow_add, pow_mul]
  conv_lhs => rw [pow_prime_pow_sub_one_eq_expandVars_tildeLaurent hp a P]
  rw [← map_pow, mul_assoc, constantTerm_expandVars_mul hk_pos]

/-! ### 4. Prime-Power RZ Congruence, Degree Bound $\tilde{m}$, and Linear Representation -/

/-- Prime-power Rowland--Zeilberger congruence for $\tilde{P}$ over `ZMod (p ^ a)`. -/
theorem constantTerm_tildeLaurent_pow_mul_add {r p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (P Q : AddMonoidAlgebra (ZMod (p ^ a)) (Fin r → ℤ)) (n k : ℕ) :
    constantTerm (tildeLaurent p a P ^ (p * n + k) * Q) =
      constantTerm (tildeLaurent p a P ^ n * laurentLambda p (tildeLaurent p a P ^ k * Q)) :=
  constantTerm_pow_mul_add_of_pow_eq_expandVars hp.pos
    (tildeLaurent_pow_prime_eq_expandVars hp ha P) Q n k

/-- Uniform degree bound
$\tilde{m} := \max(\deg(\tilde{P}) - 1, \max_{k < p^{a-1}} \deg(\Lambda_{p^\ell}(P^k Q)))$
covering all residue slices in Proposition `\ref{conversion}`. -/
noncomputable def tildeLaurentDegBound {r : ℕ} (p a : ℕ)
    (P Q : AddMonoidAlgebra (ZMod (p ^ a)) (Fin r → ℤ)) : ℕ :=
  let ℓ := maxPrimeExp p (P ^ (p ^ (a - 1)))
  max (laurentDeg (tildeLaurent p a P) - 1)
    (Finset.univ.sup fun k : Fin (p ^ (a - 1)) ↦
      laurentDeg (laurentLambda (p ^ ℓ) (P ^ (k : ℕ) * Q)))

/-- Definitional equality for `ConstantTermSeq.tildeLaurentDegBound`. -/
theorem tildeLaurentDegBound_def {r : ℕ} (p a : ℕ)
    (P Q : AddMonoidAlgebra (ZMod (p ^ a)) (Fin r → ℤ)) :
    tildeLaurentDegBound p a P Q =
      max (laurentDeg (tildeLaurent p a P) - 1)
        (Finset.univ.sup fun k : Fin (p ^ (a - 1)) ↦
          laurentDeg (laurentLambda (p ^ maxPrimeExp p (P ^ (p ^ (a - 1)))) (P ^ (k : ℕ) * Q))) :=
  rfl

theorem le_tildeLaurentDegBound_left {r : ℕ} (p a : ℕ)
    (P Q : AddMonoidAlgebra (ZMod (p ^ a)) (Fin r → ℤ)) :
    laurentDeg (tildeLaurent p a P) - 1 ≤ tildeLaurentDegBound p a P Q :=
  le_max_left _ _

theorem le_tildeLaurentDegBound_slice {r : ℕ} (p a : ℕ)
    (P Q : AddMonoidAlgebra (ZMod (p ^ a)) (Fin r → ℤ)) (k : Fin (p ^ (a - 1))) :
    laurentDeg (laurentLambda (p ^ maxPrimeExp p (P ^ (p ^ (a - 1)))) (P ^ (k : ℕ) * Q)) ≤
      tildeLaurentDegBound p a P Q := by
  let f : Fin (p ^ (a - 1)) → ℕ := fun k' ↦
    laurentDeg (laurentLambda (p ^ maxPrimeExp p (P ^ (p ^ (a - 1)))) (P ^ (k' : ℕ) * Q))
  exact (Finset.le_sup (f := f) (Finset.mem_univ k)).trans (le_max_right _ _)

/-- Prime-power reverse Rowland--Zeilberger recurrence
$\tilde{\gamma}(k) \tilde{V}(n) = \tilde{V}(pn + k)$. -/
theorem rzMatrix_tildeLaurent_mulVec_rzStateVec {r p a m k : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (hk : k < p) (P : AddMonoidAlgebra (ZMod (p ^ a)) (Fin r → ℤ))
    (hP : laurentDeg (tildeLaurent p a P) - 1 ≤ m) (n : ℕ) :
    rzMatrix (tildeLaurent p a P) p m k *ᵥ rzStateVec (tildeLaurent p a P) m n =
      rzStateVec (tildeLaurent p a P) m (p * n + k) :=
  rzMatrix_mulVec_rzStateVec hp.pos hk (tildeLaurent_pow_prime_eq_expandVars hp ha P) hP n

/-- Prime-power morphic fixed-point realization: $\tilde{\alpha}(n) = \tilde{V}(n)$. -/
theorem rzFixedPoint_tildeLaurent_eq_rzStateVec {r p a m : ℕ} [NeZero p] (hp : p.Prime)
    (ha : 1 ≤ a) (P : AddMonoidAlgebra (ZMod (p ^ a)) (Fin r → ℤ))
    (hP : laurentDeg (tildeLaurent p a P) - 1 ≤ m) (n : ℕ) :
    rzFixedPoint (tildeLaurent p a P) p m n = rzStateVec (tildeLaurent p a P) m n :=
  rzFixedPoint_eq_rzStateVec hp.two_le (tildeLaurent_pow_prime_eq_expandVars hp ha P) hP n

/-- Prime-power zero-digit contraction: $\tilde{\gamma}(0)^{s'} = e_{C, C}$ for all
$s' \ge m + 1$. -/
theorem rzMatrix_tildeLaurent_zero_pow_eq_single {r p a : ℕ} (hp : p.Prime)
    (P : AddMonoidAlgebra (ZMod (p ^ a)) (Fin r → ℤ)) (m : ℕ) {s' : ℕ} (hs' : m + 1 ≤ s') :
    rzMatrix (tildeLaurent p a P) p m 0 ^ s' =
      Matrix.single laurentBoxZero laurentBoxZero (1 : ZMod (p ^ a)) :=
  rzMatrix_zero_pow_eq_single_of_le hp.two_le (tildeLaurent p a P) hs'

end ConversionAndZeroEquiv

end ConstantTermSeq

end Papers.arxiv_2503_21988
