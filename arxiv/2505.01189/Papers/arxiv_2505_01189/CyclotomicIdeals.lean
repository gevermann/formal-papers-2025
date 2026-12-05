module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqi Zhou, "Principal Non-singularity of
   Fourier Matrices on $\mathbb Z_p \times \mathbb Z_q$ and $\mathbb Z_2^k \times \mathbb Z_q$",
   arXiv:2505.01189, https://arxiv.org/abs/2505.01189. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01189.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Cyclotomic Subrings, Prime Ideals $\langle 1 - \zeta_q \rangle$, and Residue Fields

Formalization of Lemmas 2, 3, and 5 from
Weiqi Zhou, *Principal Non-singularity of Fourier Matrices on $\mathbb Z_p \times \mathbb Z_q$
and $\mathbb Z_2^k \times \mathbb Z_q$* (`arXiv:2505.01189`).

## Main declarations

- `CyclotomicSubring`, `cyclotomicZeta`, `cyclotomicZetaLeft`, `cyclotomicZetaRight`:
  the cyclotomic integer ring $\mathbb Z[\zeta_n] \subseteq \mathbb C$ and the embedded roots
  $\zeta_m = \zeta_{mn}^n$ and $\zeta_n = \zeta_{mn}^m$ in $\mathbb Z[\zeta_{mn}]$.
- `cyclotomicSubringEquivRingOfIntegers`: canonical $\mathbb Z$-algebra isomorphism
  $\mathbb Z[\zeta_n] \simeqₐ[\mathbb Z] \mathcal O_{\mathbb Q(\zeta_n)}$.
- `exists_notMem_span_pow_of_ne_zero`: Krull-intersection divisibility bound in
  $\mathbb Z[\zeta_{mn}]$ allowing maximal powers of $1 - \zeta_n$ to be factored out of a
  non-zero vector.
- `isPrime_span_one_sub_zetaRight_iff`, `cyclotomicQuotientEquivGaloisField` (Lemma 2 /
  `\label{LmL1}`): for an odd prime `q` and `m` coprime to `q`, $\langle 1 - \zeta_q \rangle$ is
  prime in $\mathbb Z[\zeta_{mq}]$ iff `q` generates $(\mathbb Z/m\mathbb Z)^\times$, with
  residue field $\mathbb Z[\zeta_{mq}]/\langle 1 - \zeta_q \rangle \simeq+*
  \mathbb F_{q^{\varphi(m)}}$.
- `isPrimitiveRoot_quotient_zetaLeft` (Lemma 3 / `\label{LmL2}`): for distinct odd primes `p, q`,
  the image of $\zeta_p$ in $\mathbb Z[\zeta_{pq}]/\langle 1 - \zeta_q \rangle$ (when proper)
  is a primitive $p$-th root of unity.
- `isPrime_span_one_sub_zeta_prime`, `cyclotomicPrimeQuotientEquivZMod`,
  `cyclotomicSubring_two_mul_prime_eq` (Lemma 5 / `\label{LmF2}`): for a prime `q`,
  $\langle 1 - \zeta_q \rangle$ is prime in $\mathbb Z[\zeta_q]$ with quotient
  $\mathbb Z[\zeta_q]/\langle 1 - \zeta_q \rangle \simeq+* \mathbb Z/q\mathbb Z$, and
  $\mathbb Z[\zeta_{2q}] = \mathbb Z[\zeta_q]$ for odd prime `q`.

## Source correspondence

Corresponds to `fpq.tex`, Section 2, Lemmas 2, 3, and 5.

## Formalization Notes

None.
-/

@[expose] public section

open Algebra Ideal NumberField Polynomial

namespace Papers.arxiv_2505_01189

/-! ### Cyclotomic subrings $\mathbb Z[\zeta_n] \subseteq \mathbb C$ -/

section CyclotomicSubring

/-- The cyclotomic subring $\mathbb Z[\zeta_n] \subseteq \mathbb C$ generated over $\mathbb Z$ by
$\zeta_n = e^{2\pi i / n}$. -/
noncomputable def CyclotomicSubring (n : ℕ) : Subalgebra ℤ ℂ :=
  Algebra.adjoin ℤ ({stdRootOfUnity n} : Set ℂ)

/-- The canonical generator $\zeta_n \in \mathbb Z[\zeta_n]$. -/
noncomputable def cyclotomicZeta (n : ℕ) : CyclotomicSubring n :=
  ⟨stdRootOfUnity n, Algebra.self_mem_adjoin_singleton ℤ (stdRootOfUnity n)⟩

/-- Coercion of `cyclotomicZeta n` to `ℂ` is `stdRootOfUnity n`. -/
@[simp]
theorem coe_cyclotomicZeta (n : ℕ) :
    ((cyclotomicZeta n : CyclotomicSubring n) : ℂ) = stdRootOfUnity n :=
  rfl

/-- `cyclotomicZeta n` is a primitive `n`-th root of unity in `CyclotomicSubring n`. -/
theorem isPrimitiveRoot_cyclotomicZeta (n : ℕ) [NeZero n] :
    IsPrimitiveRoot (cyclotomicZeta n) n :=
  IsPrimitiveRoot.of_map_of_injective (f := Subalgebra.val (CyclotomicSubring n))
    (isPrimitiveRoot_stdRootOfUnity n) Subtype.val_injective

/-- The element $\zeta_{mn}^n \in \mathbb Z[\zeta_{mn}]$, which equals $\zeta_m$ when `n ≠ 0`. -/
noncomputable def cyclotomicZetaLeft (m n : ℕ) : CyclotomicSubring (m * n) :=
  (cyclotomicZeta (m * n)) ^ n

/-- Coercion of `cyclotomicZetaLeft m n` to `ℂ` is `stdRootOfUnity m`. -/
@[simp]
theorem coe_cyclotomicZetaLeft (m n : ℕ) [NeZero n] :
    ((cyclotomicZetaLeft m n : CyclotomicSubring (m * n)) : ℂ) = stdRootOfUnity m := by
  simp [cyclotomicZetaLeft, stdRootOfUnity_mul_pow_right]

/-- `cyclotomicZetaLeft m n` is a primitive `m`-th root of unity when `m ≠ 0` and `n ≠ 0`. -/
theorem isPrimitiveRoot_cyclotomicZetaLeft (m n : ℕ) [NeZero m] [NeZero n] :
    IsPrimitiveRoot (cyclotomicZetaLeft m n) m :=
  IsPrimitiveRoot.of_map_of_injective (f := Subalgebra.val (CyclotomicSubring (m * n)))
    (by
      change IsPrimitiveRoot (((cyclotomicZetaLeft m n : CyclotomicSubring (m * n)) : ℂ)) m
      rw [coe_cyclotomicZetaLeft]
      exact isPrimitiveRoot_stdRootOfUnity m)
    Subtype.val_injective

/-- The element $\zeta_{mn}^m \in \mathbb Z[\zeta_{mn}]$, which equals $\zeta_n$ when `m ≠ 0`. -/
noncomputable def cyclotomicZetaRight (m n : ℕ) : CyclotomicSubring (m * n) :=
  (cyclotomicZeta (m * n)) ^ m

/-- Coercion of `cyclotomicZetaRight m n` to `ℂ` is `stdRootOfUnity n`. -/
@[simp]
theorem coe_cyclotomicZetaRight (m n : ℕ) [NeZero m] :
    ((cyclotomicZetaRight m n : CyclotomicSubring (m * n)) : ℂ) = stdRootOfUnity n := by
  simp [cyclotomicZetaRight, stdRootOfUnity_mul_pow_left]

/-- `cyclotomicZetaRight m n` is a primitive `n`-th root of unity when `m ≠ 0` and `n ≠ 0`. -/
theorem isPrimitiveRoot_cyclotomicZetaRight (m n : ℕ) [NeZero m] [NeZero n] :
    IsPrimitiveRoot (cyclotomicZetaRight m n) n :=
  IsPrimitiveRoot.of_map_of_injective (f := Subalgebra.val (CyclotomicSubring (m * n)))
    (by
      change IsPrimitiveRoot (((cyclotomicZetaRight m n : CyclotomicSubring (m * n)) : ℂ)) n
      rw [coe_cyclotomicZetaRight]
      exact isPrimitiveRoot_stdRootOfUnity n)
    Subtype.val_injective

/-- Canonical $\mathbb Z$-algebra isomorphism between `CyclotomicSubring n` and the ring of
integers `𝓞 (CyclotomicField.{0} n ℚ)` sending `cyclotomicZeta n` to
`(IsCyclotomicExtension.zeta_spec n ℚ (CyclotomicField.{0} n ℚ)).toInteger`. -/
noncomputable def cyclotomicSubringEquivRingOfIntegers (n : ℕ) [NeZero n] :
    CyclotomicSubring n ≃ₐ[ℤ] 𝓞 (CyclotomicField.{0} n ℚ) := by
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField.{0} n ℚ) :=
    @CyclotomicField.isCyclotomicExtension n ‹_› ℚ _ ⟨Nat.cast_ne_zero.mpr (NeZero.ne n)⟩
  have hζℂ : IsPrimitiveRoot (stdRootOfUnity n) n := isPrimitiveRoot_stdRootOfUnity n
  have hζK : IsPrimitiveRoot (IsCyclotomicExtension.zeta n ℚ (CyclotomicField.{0} n ℚ)) n :=
    IsCyclotomicExtension.zeta_spec n ℚ (CyclotomicField.{0} n ℚ)
  let pbℂ : PowerBasis ℤ (CyclotomicSubring n) :=
    Algebra.adjoin.powerBasis' (hζℂ.isIntegral (NeZero.pos n))
  let pbK : PowerBasis ℤ (𝓞 (CyclotomicField.{0} n ℚ)) := hζK.integralPowerBasis
  have hmin : minpoly ℤ pbℂ.gen = minpoly ℤ pbK.gen := by
    have h1 : minpoly ℤ pbℂ.gen = Polynomial.cyclotomic n ℤ := by
      have hminℂ := (Polynomial.cyclotomic_eq_minpoly hζℂ (NeZero.pos n)).symm
      have hgen_val : (algebraMap (CyclotomicSubring n) ℂ) pbℂ.gen = stdRootOfUnity n := by
        simp only [pbℂ, Algebra.adjoin.powerBasis'_gen]
        rfl
      have hmin_alg : minpoly ℤ pbℂ.gen = minpoly ℤ (stdRootOfUnity n) := by
        rw [← hgen_val]
        exact (minpoly.algebraMap_eq
          (FaithfulSMul.algebraMap_injective (CyclotomicSubring n) ℂ) pbℂ.gen).symm
      rw [hmin_alg]
      exact hminℂ
    have h2 : minpoly ℤ pbK.gen = Polynomial.cyclotomic n ℤ := by
      rw [IsPrimitiveRoot.integralPowerBasis_gen]
      have hmin_alg : minpoly ℤ hζK.toInteger =
          minpoly ℤ (IsCyclotomicExtension.zeta n ℚ (CyclotomicField.{0} n ℚ)) :=
        (minpoly.algebraMap_eq
          (FaithfulSMul.algebraMap_injective
            (𝓞 (CyclotomicField.{0} n ℚ)) (CyclotomicField.{0} n ℚ))
          hζK.toInteger).symm
      rw [hmin_alg]
      exact (Polynomial.cyclotomic_eq_minpoly hζK (NeZero.pos n)).symm
    rw [h1, h2]
  exact pbℂ.equivOfMinpoly pbK hmin

/-- `cyclotomicSubringEquivRingOfIntegers` maps `cyclotomicZeta n` to `zeta_spec.toInteger`. -/
@[simp]
theorem cyclotomicSubringEquivRingOfIntegers_zeta (n : ℕ) [NeZero n]
    [IsCyclotomicExtension {n} ℚ (CyclotomicField.{0} n ℚ)] :
    cyclotomicSubringEquivRingOfIntegers n (cyclotomicZeta n) =
      (IsCyclotomicExtension.zeta_spec n ℚ (CyclotomicField.{0} n ℚ)).toInteger := by
  have hζℂ : IsPrimitiveRoot (stdRootOfUnity n) n := isPrimitiveRoot_stdRootOfUnity n
  let pbℂ : PowerBasis ℤ (CyclotomicSubring n) :=
    Algebra.adjoin.powerBasis' (hζℂ.isIntegral (NeZero.pos n))
  have hgen : pbℂ.gen = cyclotomicZeta n := by
    ext
    simp [pbℂ, Algebra.adjoin.powerBasis'_gen]
  rw [← hgen, cyclotomicSubringEquivRingOfIntegers]
  change (pbℂ.equivOfMinpoly
    (IsCyclotomicExtension.zeta_spec n ℚ (CyclotomicField.{0} n ℚ)).integralPowerBasis _)
    pbℂ.gen = _
  rw [PowerBasis.equivOfMinpoly_gen]
  exact IsPrimitiveRoot.integralPowerBasis_gen _

/-- `CyclotomicSubring n` is a Noetherian ring for `n ≠ 0`. -/
instance isNoetherianRing_cyclotomicSubring (n : ℕ) [NeZero n] :
    IsNoetherianRing (CyclotomicSubring n) :=
  isNoetherianRing_of_ringEquiv _ (cyclotomicSubringEquivRingOfIntegers n).symm.toRingEquiv

/-- In `CyclotomicSubring n`, for any non-unit `ϖ` and any `x ≠ 0`, there exists `k : ℕ`
such that `x ∉ Ideal.span {ϖ ^ (k + 1)}`. -/
theorem exists_notMem_span_pow_of_ne_zero {n : ℕ} [NeZero n]
    {ϖ : CyclotomicSubring n} (hϖ_unit : ¬ IsUnit ϖ)
    {x : CyclotomicSubring n} (hx : x ≠ 0) :
    ∃ k : ℕ, x ∉ Ideal.span {ϖ ^ (k + 1)} := by
  by_contra hall
  push Not at hall
  have hmem : x ∈ ⨅ k : ℕ, (Ideal.span {ϖ}) ^ k := by
    rw [Ideal.mem_iInf]
    intro k
    cases k with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ m =>
      rw [Ideal.span_singleton_pow]
      exact hall m
  have hinf := Ideal.iInf_pow_eq_bot_of_isDomain (Ideal.span {ϖ}) (by
    rw [ne_eq, Ideal.span_singleton_eq_top]
    exact hϖ_unit)
  rw [hinf, Submodule.mem_bot] at hmem
  exact hx hmem

end CyclotomicSubring

/-! ### Lemma 2: Primality of $\langle 1 - \zeta_q \rangle$ -/

section LemmaL1

/-- In the ring of integers of a field containing a primitive `q`-th root of unity (`q` prime),
the ideal `(q)` equals `(1 - ζ_q) ^ (q - 1)`. -/
lemma ideal_map_prime_eq_span_one_sub_pow {K : Type*} [Field K]
    {q : ℕ} [Fact q.Prime] {ζq : K} (hζq : IsPrimitiveRoot ζq q) :
    Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(q : ℤ)}) =
      Ideal.span {1 - hζq.toInteger} ^ (q - 1) := by
  have hassoc : Associated ((hζq.toInteger - 1) ^ (q - 1)) (q : 𝓞 K) :=
    IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime q hζq
  have hpow_eq : (1 - hζq.toInteger) ^ (q - 1) =
      (-1 : 𝓞 K) ^ (q - 1) * (hζq.toInteger - 1) ^ (q - 1) := by
    rw [← mul_pow, neg_one_mul, neg_sub]
  have hneg : Associated ((1 - hζq.toInteger) ^ (q - 1)) ((hζq.toInteger - 1) ^ (q - 1)) := by
    rw [hpow_eq]
    exact associated_unit_mul_left _ _ (isUnit_one.neg.pow (q - 1))
  have hassoc' : Associated ((1 - hζq.toInteger) ^ (q - 1)) (q : 𝓞 K) :=
    hneg.trans hassoc
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow,
    Ideal.span_singleton_eq_span_singleton]
  simpa using hassoc'.symm

private lemma ncard_primesOver_mul_orderOf_eq_totient
    {m q : ℕ} [NeZero m] [hp : Fact q.Prime] (hcop : Nat.Coprime m q) :
    let 𝔮 : Ideal ℤ := Ideal.span {(q : ℤ)}
    (𝔮.primesOver (𝓞 (CyclotomicField.{0} (m * q) ℚ))).ncard * orderOf (q : ZMod m) =
      m.totient := by
  intro 𝔮
  have : IsCyclotomicExtension {m * q} ℚ (CyclotomicField.{0} (m * q) ℚ) :=
    @CyclotomicField.isCyclotomicExtension (m * q) inferInstance ℚ _
      ⟨Nat.cast_ne_zero.mpr (NeZero.ne (m * q))⟩
  have : IsGalois ℚ (CyclotomicField.{0} (m * q) ℚ) :=
    IsCyclotomicExtension.isGalois {m * q} ℚ (CyclotomicField.{0} (m * q) ℚ)
  have hm_ndvd : ¬ q ∣ m := fun hdvd ↦ by
    have hg : q ∣ Nat.gcd m q := Nat.dvd_gcd hdvd (dvd_refl q)
    rw [hcop.gcd_eq_one] at hg
    exact hp.out.not_dvd_one hg
  have hmul : m * q = q ^ (0 + 1) * m := by ring
  have h_id := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    𝔮 (𝓞 (CyclotomicField.{0} (m * q) ℚ)) Gal(CyclotomicField.{0} (m * q) ℚ/ℚ)
  have hgal : Nat.card Gal(CyclotomicField.{0} (m * q) ℚ/ℚ) = (m * q).totient := by
    rw [IsGaloisGroup.card_eq_finrank Gal(CyclotomicField.{0} (m * q) ℚ/ℚ) ℚ
        (CyclotomicField.{0} (m * q) ℚ),
      IsCyclotomicExtension.Rat.finrank (m * q) (CyclotomicField.{0} (m * q) ℚ)]
  have hram : 𝔮.ramificationIdxIn (𝓞 (CyclotomicField.{0} (m * q) ℚ)) = q - 1 := by
    rw [IsCyclotomicExtension.Rat.ramificationIdxIn_eq (m * q) (CyclotomicField.{0} (m * q) ℚ)
      hmul hm_ndvd, pow_zero, one_mul]
  have hinert : 𝔮.inertiaDegIn (𝓞 (CyclotomicField.{0} (m * q) ℚ)) = orderOf (q : ZMod m) :=
    IsCyclotomicExtension.Rat.inertiaDegIn_eq (m * q) (CyclotomicField.{0} (m * q) ℚ) hmul hm_ndvd
  rw [hgal, hram, hinert, Nat.totient_mul hcop, Nat.totient_prime hp.out] at h_id
  have hq_pos : 0 < q - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have hmul_eq :
      ((𝔮.primesOver (𝓞 (CyclotomicField.{0} (m * q) ℚ))).ncard * orderOf (q : ZMod m)) *
        (q - 1) = m.totient * (q - 1) := by
    calc
      ((𝔮.primesOver (𝓞 (CyclotomicField.{0} (m * q) ℚ))).ncard * orderOf (q : ZMod m)) * (q - 1)
        = (𝔮.primesOver (𝓞 (CyclotomicField.{0} (m * q) ℚ))).ncard *
            ((q - 1) * orderOf (q : ZMod m)) := by ring
      _ = m.totient * (q - 1) := h_id
  exact Nat.eq_of_mul_eq_mul_right hq_pos hmul_eq

private lemma isPrime_map_iff_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) :
    (Ideal.map e.toRingHom I).IsPrime ↔ I.IsPrime := by
  constructor
  · intro h
    have hback : Ideal.map e.symm.toRingHom (Ideal.map e.toRingHom I) = I := by
      rw [Ideal.map_map]
      have hid : e.symm.toRingHom.comp e.toRingHom = RingHom.id R := by
        ext x; simp
      rw [hid, Ideal.map_id]
    rw [← hback]
    exact Ideal.map_isPrime_of_equiv e.symm
  · intro h
    exact Ideal.map_isPrime_of_equiv e

/-- **Lemma 2 (`\label{LmL1}`, primality criterion)**:
Let `q` be an odd prime and `m ∈ ℕ` (`m ≠ 0`) with `Nat.Coprime m q`. The ideal
`Ideal.span {1 - cyclotomicZetaRight m q}` is prime in `CyclotomicSubring (m * q)` if and only if
`orderOf (q : ZMod m) = m.totient` (i.e. `q` generates $(\mathbb Z/m\mathbb Z)^\times$). -/
theorem isPrime_span_one_sub_zetaRight_iff
    {m q : ℕ} [NeZero m] (hq : q.Prime) (hq_odd : q ≠ 2) (hcop : Nat.Coprime m q) :
    (Ideal.span {1 - cyclotomicZetaRight m q}).IsPrime ↔
      orderOf (q : ZMod m) = m.totient := by
  have _ := hq_odd
  have : Fact q.Prime := ⟨hq⟩
  have : IsCyclotomicExtension {m * q} ℚ (CyclotomicField.{0} (m * q) ℚ) :=
    @CyclotomicField.isCyclotomicExtension (m * q) inferInstance ℚ _
      ⟨Nat.cast_ne_zero.mpr (NeZero.ne (m * q))⟩
  have hm_ne : m ≠ 0 := NeZero.ne m
  let e := cyclotomicSubringEquivRingOfIntegers (m * q)
  have hζK : IsPrimitiveRoot
      (IsCyclotomicExtension.zeta (m * q) ℚ (CyclotomicField.{0} (m * q) ℚ)) (m * q) :=
    IsCyclotomicExtension.zeta_spec (m * q) ℚ (CyclotomicField.{0} (m * q) ℚ)
  have hζqK : IsPrimitiveRoot
      ((IsCyclotomicExtension.zeta (m * q) ℚ (CyclotomicField.{0} (m * q) ℚ)) ^ m) q :=
    hζK.pow (NeZero.pos (m * q)) rfl
  have he_gen : e (1 - cyclotomicZetaRight m q) = 1 - hζqK.toInteger := by
    simp only [map_sub, map_one, cyclotomicZetaRight, map_pow]
    congr 1
    exact congrArg (· ^ m) (cyclotomicSubringEquivRingOfIntegers_zeta (m * q))
  have hspan_map : Ideal.map e.toRingHom (Ideal.span {1 - cyclotomicZetaRight m q}) =
      Ideal.span {1 - hζqK.toInteger} := by
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun x ↦ Ideal.span {x}) he_gen
  rw [← isPrime_map_iff_of_ringEquiv e.toRingEquiv, hspan_map]
  let 𝔮 : Ideal ℤ := Ideal.span {(q : ℤ)}
  have hq_map := ideal_map_prime_eq_span_one_sub_pow (K := CyclotomicField.{0} (m * q) ℚ) hζqK
  have hprod := ncard_primesOver_mul_orderOf_eq_totient hcop
  dsimp only at hprod
  have hq1_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
  have h1_ne_zero : 1 - hζqK.toInteger ≠ 0 := by
    intro h0
    have h1 : hζqK.toInteger = 1 := (sub_eq_zero.mp h0).symm
    have h1K : (IsCyclotomicExtension.zeta (m * q) ℚ (CyclotomicField.{0} (m * q) ℚ)) ^ m = 1 :=
      congrArg Subtype.val h1
    exact hζqK.ne_one hq.one_lt h1K
  have h1_ne_bot : Ideal.span {1 - hζqK.toInteger} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact h1_ne_zero
  constructor
  · intro hP
    have hLies : (Ideal.span {1 - hζqK.toInteger}).LiesOver 𝔮 := by
      rw [Ideal.liesOver_iff, Ideal.under_def]
      have hcomap_prime :
          ((Ideal.span {1 - hζqK.toInteger}).comap
            (algebraMap ℤ (𝓞 (CyclotomicField.{0} (m * q) ℚ)))).IsPrime :=
        Ideal.IsPrime.comap _
      refine IsMaximal.eq_of_le (Int.ideal_span_isMaximal_of_prime q) hcomap_prime.ne_top' ?_
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, algebraMap_int_eq, map_natCast]
      have hpow_mem : (1 - hζqK.toInteger) ^ (q - 1) ∈ Ideal.span {1 - hζqK.toInteger} :=
        (Ideal.span {1 - hζqK.toInteger}).pow_mem_of_mem
          (Ideal.subset_span (Set.mem_singleton _)) (q - 1) hq1_pos
      rw [← Ideal.span_singleton_le_iff_mem] at hpow_mem ⊢
      rw [← Ideal.span_singleton_pow, ← hq_map, Ideal.map_span, Set.image_singleton,
        algebraMap_int_eq, map_natCast] at hpow_mem
      exact hpow_mem
    have hsub_single : 𝔮.primesOver (𝓞 (CyclotomicField.{0} (m * q) ℚ)) ⊆
        {Ideal.span {1 - hζqK.toInteger}} := by
      intro Q hQ
      rcases hQ with ⟨hQ_prime, hQ_lies⟩
      rw [Set.mem_singleton_iff]
      have hle_pow : Ideal.span {1 - hζqK.toInteger} ^ (q - 1) ≤ Q := by
        rw [← hq_map, Ideal.map_le_iff_le_comap, ← Ideal.under_def, ← hQ_lies.over]
      have hle_Q : Ideal.span {1 - hζqK.toInteger} ≤ Q :=
        hQ_prime.le_of_pow_le hle_pow
      exact (hP.isMaximal h1_ne_bot).eq_of_le hQ_prime.ne_top hle_Q |>.symm
    have hncard_le : (𝔮.primesOver (𝓞 (CyclotomicField.{0} (m * q) ℚ))).ncard ≤ 1 :=
      le_trans (Set.ncard_le_ncard hsub_single (Set.toFinite _)) (by simp)
    have hncard_pos : 0 < (𝔮.primesOver (𝓞 (CyclotomicField.{0} (m * q) ℚ))).ncard :=
      (IsDedekindDomain.primesOver_ncard_ne_zero 𝔮 (𝓞 (CyclotomicField.{0} (m * q) ℚ))).bot_lt
    have hncard_eq : (𝔮.primesOver (𝓞 (CyclotomicField.{0} (m * q) ℚ))).ncard = 1 :=
      le_antisymm hncard_le hncard_pos
    rw [hncard_eq, one_mul] at hprod
    exact hprod
  · intro hord
    rw [hord] at hprod
    have htot_pos : 0 < m.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm_ne)
    have hncard_eq : (𝔮.primesOver (𝓞 (CyclotomicField.{0} (m * q) ℚ))).ncard = 1 :=
      Nat.eq_of_mul_eq_mul_right htot_pos (hprod.trans (one_mul _).symm)
    obtain ⟨⟨P, hP_prime, hP_lies⟩⟩ :=
      𝔮.nonempty_primesOver (S := 𝓞 (CyclotomicField.{0} (m * q) ℚ))
    have : P.IsPrime := hP_prime
    have : P.LiesOver 𝔮 := hP_lies
    have hP_ne_bot : P ≠ ⊥ := by
      intro hbot
      have hq_ne : 𝔮 ≠ ⊥ :=
        Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hq.ne_zero)
      apply hq_ne
      rw [hP_lies.over, hbot, Ideal.under_def,
        Ideal.comap_bot_of_injective _
          (FaithfulSMul.algebraMap_injective ℤ (𝓞 (CyclotomicField.{0} (m * q) ℚ)))]
    have : IsGalois ℚ (CyclotomicField.{0} (m * q) ℚ) :=
      IsCyclotomicExtension.isGalois {m * q} ℚ (CyclotomicField.{0} (m * q) ℚ)
    let I₀ : Ideal (𝓞 (CyclotomicField.{0} (m * q) ℚ)) := Ideal.span {1 - hζqK.toInteger}
    have hle_P : I₀ ≤ P := by
      have hpow_le : I₀ ^ (q - 1) ≤ P := by
        rw [← hq_map, Ideal.map_le_iff_le_comap, ← Ideal.under_def, ← hP_lies.over]
      exact hP_prime.le_of_pow_le hpow_le
    have hnorm_I₀_pow : Ideal.absNorm I₀ ^ (q - 1) = (q ^ m.totient) ^ (q - 1) := by
      rw [← map_pow, ← hq_map, Ideal.absNorm_algebraMap, Ideal.absNorm_span_singleton,
        Algebra.norm_self, MonoidHom.id_apply, Int.natAbs_natCast, NumberField.RingOfIntegers.rank,
        IsCyclotomicExtension.Rat.finrank (m * q) (CyclotomicField.{0} (m * q) ℚ),
        Nat.totient_mul hcop, Nat.totient_prime hq, pow_mul]
    have hnorm_I₀ : Ideal.absNorm I₀ = q ^ m.totient :=
      Nat.pow_left_injective hq1_pos.ne' hnorm_I₀_pow
    have hmul : m * q = q ^ (0 + 1) * m := by ring
    have hm_ndvd : ¬ q ∣ m := fun hdvd ↦ by
      have hg : q ∣ Nat.gcd m q := Nat.dvd_gcd hdvd (dvd_refl q)
      rw [hcop.gcd_eq_one] at hg
      exact hq.not_dvd_one hg
    have hinert_P : Ideal.inertiaDeg P ℤ = m.totient := by
      rw [← Ideal.inertiaDegIn_eq_inertiaDeg 𝔮 P Gal(CyclotomicField.{0} (m * q) ℚ/ℚ),
        IsCyclotomicExtension.Rat.inertiaDegIn_eq (m * q) (CyclotomicField.{0} (m * q) ℚ)
          hmul hm_ndvd, hord]
    have hnorm_P : Ideal.absNorm P = q ^ m.totient := by
      rw [← Ideal.pow_inertiaDeg q P, hinert_P]
    have hfin_I₀ : Finite (𝓞 (CyclotomicField.{0} (m * q) ℚ) ⧸ I₀) :=
      Ideal.finiteQuotientOfFreeOfNeBot I₀ h1_ne_bot
    have hfin_P : Finite (𝓞 (CyclotomicField.{0} (m * q) ℚ) ⧸ P) :=
      Ideal.finiteQuotientOfFreeOfNeBot P hP_ne_bot
    let : Fintype (𝓞 (CyclotomicField.{0} (m * q) ℚ) ⧸ I₀) :=
      Fintype.ofFinite (𝓞 (CyclotomicField.{0} (m * q) ℚ) ⧸ I₀)
    let : Fintype (𝓞 (CyclotomicField.{0} (m * q) ℚ) ⧸ P) :=
      Fintype.ofFinite (𝓞 (CyclotomicField.{0} (m * q) ℚ) ⧸ P)
    have hcard_eq : Fintype.card (𝓞 (CyclotomicField.{0} (m * q) ℚ) ⧸ I₀) =
        Fintype.card (𝓞 (CyclotomicField.{0} (m * q) ℚ) ⧸ P) := by
      rw [Fintype.card_eq_nat_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hnorm_I₀,
        Fintype.card_eq_nat_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hnorm_P]
    let f := Ideal.Quotient.factor hle_P
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_surjective_and_card f).mpr
        ⟨Ideal.Quotient.factor_surjective hle_P, hcard_eq⟩
    have hI₀_eq_P : I₀ = P := by
      apply le_antisymm hle_P
      intro x hx
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      apply hbij.1
      rw [map_zero, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact hx
    change I₀.IsPrime
    rw [hI₀_eq_P]
    exact hP_prime

/-- **Lemma 2 (`\label{LmL1}`, residue field isomorphism)**:
When `q` is an odd prime coprime to `m` (`m ≠ 0`) generating $(\mathbb Z/m\mathbb Z)^\times$, the
quotient ring $\mathbb Z[\zeta_{mq}]/\langle 1 - \zeta_q \rangle$ is isomorphic to
`GaloisField q m.totient`. -/
noncomputable def cyclotomicQuotientEquivGaloisField
    {m q : ℕ} [NeZero m] [hq : Fact q.Prime] (hq_odd : q ≠ 2) (hcop : Nat.Coprime m q)
    (hgen : orderOf (q : ZMod m) = m.totient) :
    (CyclotomicSubring (m * q) ⧸ Ideal.span {1 - cyclotomicZetaRight m q}) ≃+*
      GaloisField q m.totient := by
  have : IsCyclotomicExtension {m * q} ℚ (CyclotomicField.{0} (m * q) ℚ) :=
    @CyclotomicField.isCyclotomicExtension (m * q) inferInstance ℚ _
      ⟨Nat.cast_ne_zero.mpr (NeZero.ne (m * q))⟩
  have hm_ne : m ≠ 0 := NeZero.ne m
  have hprime : (Ideal.span {1 - cyclotomicZetaRight m q}).IsPrime :=
    (isPrime_span_one_sub_zetaRight_iff hq.out hq_odd hcop).mpr hgen
  let e := cyclotomicSubringEquivRingOfIntegers (m * q)
  have hζK : IsPrimitiveRoot
      (IsCyclotomicExtension.zeta (m * q) ℚ (CyclotomicField.{0} (m * q) ℚ)) (m * q) :=
    IsCyclotomicExtension.zeta_spec (m * q) ℚ (CyclotomicField.{0} (m * q) ℚ)
  have hζqK : IsPrimitiveRoot
      ((IsCyclotomicExtension.zeta (m * q) ℚ (CyclotomicField.{0} (m * q) ℚ)) ^ m) q :=
    hζK.pow (NeZero.pos (m * q)) rfl
  have he_gen : e (1 - cyclotomicZetaRight m q) = 1 - hζqK.toInteger := by
    simp only [map_sub, map_one, cyclotomicZetaRight, map_pow]
    congr 1
    exact congrArg (· ^ m) (cyclotomicSubringEquivRingOfIntegers_zeta (m * q))
  let P : Ideal (𝓞 (CyclotomicField.{0} (m * q) ℚ)) := Ideal.span {1 - hζqK.toInteger}
  have hspan_map : Ideal.map e.toRingHom (Ideal.span {1 - cyclotomicZetaRight m q}) = P := by
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun x ↦ Ideal.span {x}) he_gen
  have : P.IsPrime := by
    rw [← hspan_map]
    exact Ideal.map_isPrime_of_equiv e.toRingEquiv
  have h1_ne : 1 - hζqK.toInteger ≠ 0 := by
    intro h0
    have h1 : hζqK.toInteger = 1 := (sub_eq_zero.mp h0).symm
    exact hζqK.ne_one hq.out.one_lt (congrArg Subtype.val h1)
  have h1_ne_bot : P ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact h1_ne
  have : P.IsMaximal := ‹P.IsPrime›.isMaximal h1_ne_bot
  let : Field (𝓞 (CyclotomicField.{0} (m * q) ℚ) ⧸ P) := Ideal.Quotient.field P
  let 𝔮 : Ideal ℤ := Ideal.span {(q : ℤ)}
  have hq_map := ideal_map_prime_eq_span_one_sub_pow (K := CyclotomicField.{0} (m * q) ℚ) hζqK
  have hq1_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq.out.one_lt
  have hLies : P.LiesOver 𝔮 := by
    rw [Ideal.liesOver_iff, Ideal.under_def]
    have hcomap_prime : (P.comap (algebraMap ℤ (𝓞 (CyclotomicField.{0} (m * q) ℚ)))).IsPrime :=
      Ideal.IsPrime.comap _
    refine IsMaximal.eq_of_le (Int.ideal_span_isMaximal_of_prime q) hcomap_prime.ne_top' ?_
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, algebraMap_int_eq, map_natCast]
    have hpow_mem : (1 - hζqK.toInteger) ^ (q - 1) ∈ P :=
      P.pow_mem_of_mem (Ideal.subset_span (Set.mem_singleton _)) (q - 1) hq1_pos
    rw [← Ideal.span_singleton_le_iff_mem] at hpow_mem ⊢
    rw [← Ideal.span_singleton_pow, ← hq_map, Ideal.map_span, Set.image_singleton,
      algebraMap_int_eq, map_natCast] at hpow_mem
    exact hpow_mem
  have : IsGalois ℚ (CyclotomicField.{0} (m * q) ℚ) :=
    IsCyclotomicExtension.isGalois {m * q} ℚ (CyclotomicField.{0} (m * q) ℚ)
  have hmul : m * q = q ^ (0 + 1) * m := by ring
  have hm_ndvd : ¬ q ∣ m := fun hdvd ↦ by
    have hg : q ∣ Nat.gcd m q := Nat.dvd_gcd hdvd (dvd_refl q)
    rw [hcop.gcd_eq_one] at hg
    exact hq.out.not_dvd_one hg
  have hinert : Ideal.inertiaDeg P ℤ = m.totient := by
    rw [← Ideal.inertiaDegIn_eq_inertiaDeg 𝔮 P Gal(CyclotomicField.{0} (m * q) ℚ/ℚ),
      IsCyclotomicExtension.Rat.inertiaDegIn_eq (m * q) (CyclotomicField.{0} (m * q) ℚ)
        hmul hm_ndvd, hgen]
  have hfin : Finite (𝓞 (CyclotomicField.{0} (m * q) ℚ) ⧸ P) :=
    Ideal.finiteQuotientOfFreeOfNeBot P h1_ne_bot
  let : Fintype (𝓞 (CyclotomicField.{0} (m * q) ℚ) ⧸ P) :=
    Fintype.ofFinite (𝓞 (CyclotomicField.{0} (m * q) ℚ) ⧸ P)
  let : Fintype (GaloisField q m.totient) := Fintype.ofFinite (GaloisField q m.totient)
  have htot_ne : m.totient ≠ 0 := (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm_ne)).ne'
  have hcard : Fintype.card (𝓞 (CyclotomicField.{0} (m * q) ℚ) ⧸ P) =
      Fintype.card (GaloisField q m.totient) := by
    rw [Fintype.card_eq_nat_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
      ← Ideal.pow_inertiaDeg q P, hinert, Fintype.card_eq_nat_card,
      GaloisField.card q m.totient htot_ne]
  let qEquiv :
      (CyclotomicSubring (m * q) ⧸ Ideal.span {1 - cyclotomicZetaRight m q}) ≃+*
        (𝓞 (CyclotomicField.{0} (m * q) ℚ) ⧸ P) :=
    Ideal.quotientEquiv _ P e.toRingEquiv hspan_map.symm
  exact qEquiv.trans (FiniteField.ringEquivOfCardEq hcard)

end LemmaL1

/-! ### Lemma 3: Image of $\zeta_p$ in
$\mathbb Z[\zeta_{pq}]/\langle 1 - \zeta_q \rangle$ -/

section LemmaL2

/-- **Lemma 3**:
Let `p` and `q` be distinct odd primes, and let `I` be any proper ideal of
`CyclotomicSubring (p * q)` containing `1 - cyclotomicZetaRight p q` (in particular
`Ideal.span {1 - cyclotomicZetaRight p q}`). Then the image of `cyclotomicZetaLeft p q`
(`ζ_p`) in `CyclotomicSubring (p * q) ⧸ I` is still a primitive `p`-th root of unity. -/
theorem isPrimitiveRoot_quotient_zetaLeft
    {p q : ℕ} [NeZero p] [NeZero q] (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {I : Ideal (CyclotomicSubring (p * q))} [Nontrivial (CyclotomicSubring (p * q) ⧸ I)]
    (hmem : 1 - cyclotomicZetaRight p q ∈ I) :
    IsPrimitiveRoot (Ideal.Quotient.mk I (cyclotomicZetaLeft p q)) p := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have : IsCyclotomicExtension {p * q} ℚ (CyclotomicField.{0} (p * q) ℚ) :=
    @CyclotomicField.isCyclotomicExtension (p * q) inferInstance ℚ _
      ⟨Nat.cast_ne_zero.mpr (NeZero.ne (p * q))⟩
  have hpow : (Ideal.Quotient.mk I (cyclotomicZetaLeft p q)) ^ p = 1 := by
    rw [← map_pow, (isPrimitiveRoot_cyclotomicZetaLeft p q).pow_eq_one, map_one]
  have hne1 : Ideal.Quotient.mk I (cyclotomicZetaLeft p q) ≠ 1 := by
    intro heq1
    have hmem_p : 1 - cyclotomicZetaLeft p q ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, heq1, sub_self]
    let e := cyclotomicSubringEquivRingOfIntegers (p * q)
    have hζK := IsCyclotomicExtension.zeta_spec (p * q) ℚ (CyclotomicField.{0} (p * q) ℚ)
    have hζpK : IsPrimitiveRoot
        ((IsCyclotomicExtension.zeta (p * q) ℚ (CyclotomicField.{0} (p * q) ℚ)) ^ q) p :=
      hζK.pow (NeZero.pos (p * q)) (mul_comm p q)
    have hζqK : IsPrimitiveRoot
        ((IsCyclotomicExtension.zeta (p * q) ℚ (CyclotomicField.{0} (p * q) ℚ)) ^ p) q :=
      hζK.pow (NeZero.pos (p * q)) rfl
    have hp_dvd : 1 - cyclotomicZetaLeft p q ∣ (p : CyclotomicSubring (p * q)) := by
      rw [← map_dvd_iff e.toRingEquiv]
      have hassoc := IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p hζpK
      have hneg : Associated (1 - hζpK.toInteger) (hζpK.toInteger - 1) := by
        rw [← neg_sub]; exact Associated.neg_left (Associated.refl _)
      have hdvd_pow : 1 - hζpK.toInteger ∣ (hζpK.toInteger - 1) ^ (p - 1) :=
        dvd_trans hneg.dvd (dvd_pow_self _ (Nat.sub_pos_of_lt hp.one_lt).ne')
      have hdvd_p : 1 - hζpK.toInteger ∣ (p : 𝓞 (CyclotomicField.{0} (p * q) ℚ)) :=
        dvd_trans hdvd_pow hassoc.dvd
      have hlhs : e.toRingEquiv (1 - cyclotomicZetaLeft p q) = 1 - hζpK.toInteger := by
        simp only [AlgEquiv.coe_toRingEquiv, map_sub, map_one, cyclotomicZetaLeft, map_pow]
        congr 1
        exact congrArg (· ^ q) (cyclotomicSubringEquivRingOfIntegers_zeta (p * q))
      rw [hlhs, map_natCast]
      exact hdvd_p
    have hq_dvd : 1 - cyclotomicZetaRight p q ∣ (q : CyclotomicSubring (p * q)) := by
      rw [← map_dvd_iff e.toRingEquiv]
      have hassoc := IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime q hζqK
      have hneg : Associated (1 - hζqK.toInteger) (hζqK.toInteger - 1) := by
        rw [← neg_sub]; exact Associated.neg_left (Associated.refl _)
      have hdvd_pow : 1 - hζqK.toInteger ∣ (hζqK.toInteger - 1) ^ (q - 1) :=
        dvd_trans hneg.dvd (dvd_pow_self _ (Nat.sub_pos_of_lt hq.one_lt).ne')
      have hdvd_q : 1 - hζqK.toInteger ∣ (q : 𝓞 (CyclotomicField.{0} (p * q) ℚ)) :=
        dvd_trans hdvd_pow hassoc.dvd
      have hlhs : e.toRingEquiv (1 - cyclotomicZetaRight p q) = 1 - hζqK.toInteger := by
        simp only [AlgEquiv.coe_toRingEquiv, map_sub, map_one, cyclotomicZetaRight, map_pow]
        congr 1
        exact congrArg (· ^ p) (cyclotomicSubringEquivRingOfIntegers_zeta (p * q))
      rw [hlhs, map_natCast]
      exact hdvd_q
    have hpI : (p : CyclotomicSubring (p * q)) ∈ I := I.mem_of_dvd hp_dvd hmem_p
    have hqI : (q : CyclotomicSubring (p * q)) ∈ I := I.mem_of_dvd hq_dvd hmem
    have hcop : IsCoprime (p : ℤ) (q : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr
        (hp.coprime_iff_not_dvd.mpr fun h ↦ hpq ((hq.dvd_iff_eq hp.ne_one).mp h).symm)
    obtain ⟨a, b, hab⟩ := hcop
    have h1I : (1 : CyclotomicSubring (p * q)) ∈ I := by
      have hlin :
          ((a : CyclotomicSubring (p * q)) * p + (b : CyclotomicSubring (p * q)) * q) ∈ I :=
        I.add_mem (I.mul_mem_left _ hpI) (I.mul_mem_left _ hqI)
      have hcast :
          ((a : CyclotomicSubring (p * q)) * p + (b : CyclotomicSubring (p * q)) * q) = 1 := by
        exact_mod_cast hab
      rwa [hcast] at hlin
    exact one_ne_zero (α := CyclotomicSubring (p * q) ⧸ I)
      (Ideal.Quotient.eq_zero_iff_mem.mpr h1I)
  refine ⟨hpow, fun l hl ↦ ?_⟩
  have hgcd_one : Ideal.Quotient.mk I (cyclotomicZetaLeft p q) ^ Nat.gcd p l = 1 :=
    pow_gcd_eq_one.mpr ⟨hpow, hl⟩
  rcases hp.eq_one_or_self_of_dvd (Nat.gcd p l) (Nat.gcd_dvd_left p l) with h1 | hp_eq
  · rw [h1, pow_one] at hgcd_one
    exact absurd hgcd_one hne1
  · rw [← hp_eq]
    exact Nat.gcd_dvd_right p l

end LemmaL2

/-! ### Lemma 5: Prime ideal $\langle 1 - \zeta_q \rangle$ in
$\mathbb Z[\zeta_q]$ -/

section LemmaF2

/-- **Lemma 5 (`\label{LmF2}`, primality)**:
If `q` is a prime, then `Ideal.span {1 - cyclotomicZeta q}` is prime in `CyclotomicSubring q`. -/
theorem isPrime_span_one_sub_zeta_prime {q : ℕ} (hq : q.Prime) :
    (Ideal.span {1 - cyclotomicZeta q}).IsPrime := by
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have : IsCyclotomicExtension {q} ℚ (CyclotomicField.{0} q ℚ) :=
    @CyclotomicField.isCyclotomicExtension q inferInstance ℚ _ ⟨Nat.cast_ne_zero.mpr hq.ne_zero⟩
  let e := cyclotomicSubringEquivRingOfIntegers q
  have hζK : IsPrimitiveRoot (IsCyclotomicExtension.zeta q ℚ (CyclotomicField.{0} q ℚ)) q :=
    IsCyclotomicExtension.zeta_spec q ℚ (CyclotomicField.{0} q ℚ)
  have he_gen : e (1 - cyclotomicZeta q) = 1 - hζK.toInteger := by
    rw [map_sub, map_one]
    exact congrArg (1 - ·) (cyclotomicSubringEquivRingOfIntegers_zeta q)
  have hspan_map : Ideal.map e.toRingHom (Ideal.span {1 - cyclotomicZeta q}) =
      Ideal.span {hζK.toInteger - 1} := by
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {e (1 - cyclotomicZeta q)} = _
    rw [he_gen, ← neg_sub, Ideal.span_singleton_neg]
  rw [← isPrime_map_iff_of_ringEquiv e.toRingEquiv, hspan_map]
  exact IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one' q hζK

/-- **Lemma 5 (`\label{LmF2}`, quotient field)**:
If `q` is a prime, then `CyclotomicSubring q ⧸ Ideal.span {1 - cyclotomicZeta q}` is isomorphic
to `ZMod q`. -/
noncomputable def cyclotomicPrimeQuotientEquivZMod {q : ℕ} (hq : q.Prime) :
    (CyclotomicSubring q ⧸ Ideal.span {1 - cyclotomicZeta q}) ≃+* ZMod q := by
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hcyc : IsCyclotomicExtension {q} ℚ (CyclotomicField.{0} q ℚ) :=
    @CyclotomicField.isCyclotomicExtension q inferInstance ℚ _ ⟨Nat.cast_ne_zero.mpr hq.ne_zero⟩
  have hprime := isPrime_span_one_sub_zeta_prime hq
  let e := cyclotomicSubringEquivRingOfIntegers q
  have hζK : IsPrimitiveRoot (IsCyclotomicExtension.zeta q ℚ (CyclotomicField.{0} q ℚ)) q :=
    IsCyclotomicExtension.zeta_spec q ℚ (CyclotomicField.{0} q ℚ)
  let P : Ideal (𝓞 (CyclotomicField.{0} q ℚ)) := Ideal.span {hζK.toInteger - 1}
  have hspan_map : Ideal.map e.toRingHom (Ideal.span {1 - cyclotomicZeta q}) = P := by
    rw [Ideal.map_span, Set.image_singleton]
    have he_gen : e (1 - cyclotomicZeta q) = 1 - hζK.toInteger := by
      rw [map_sub, map_one]
      exact congrArg (1 - ·) (cyclotomicSubringEquivRingOfIntegers_zeta q)
    change Ideal.span {e (1 - cyclotomicZeta q)} = P
    rw [he_gen, ← neg_sub, Ideal.span_singleton_neg]
  have : P.IsPrime := IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one' q hζK
  have : IsCyclotomicExtension {q ^ (0 + 1)} ℚ (CyclotomicField.{0} q ℚ) := by
    rw [zero_add, pow_one]
    exact hcyc
  have hζK_pow : IsPrimitiveRoot
      (IsCyclotomicExtension.zeta q ℚ (CyclotomicField.{0} q ℚ)) (q ^ (0 + 1)) := by
    rw [zero_add, pow_one]
    exact hζK
  have : P.IsMaximal := ‹P.IsPrime›.isMaximal
    (IsCyclotomicExtension.Rat.span_zeta_sub_one_ne_bot q 0 hζK_pow)
  let : Field (𝓞 (CyclotomicField.{0} q ℚ) ⧸ P) := Ideal.Quotient.field P
  have hfin : Finite (𝓞 (CyclotomicField.{0} q ℚ) ⧸ P) :=
    hζK.finite_quotient_toInteger_sub_one hq.one_lt
  let : Fintype (𝓞 (CyclotomicField.{0} q ℚ) ⧸ P) :=
    Fintype.ofFinite (𝓞 (CyclotomicField.{0} q ℚ) ⧸ P)
  have hcard : Fintype.card (𝓞 (CyclotomicField.{0} q ℚ) ⧸ P) = Fintype.card (ZMod q) := by
    rw [Fintype.card_eq_nat_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
      IsCyclotomicExtension.Rat.absNorm_span_zeta_sub_one q 0 hζK_pow,
      ZMod.card q]
  let qEquiv :
      (CyclotomicSubring q ⧸ Ideal.span {1 - cyclotomicZeta q}) ≃+*
        (𝓞 (CyclotomicField.{0} q ℚ) ⧸ P) :=
    Ideal.quotientEquiv _ P e.toRingEquiv hspan_map.symm
  exact qEquiv.trans (FiniteField.ringEquivOfCardEq hcard)

/-- For an odd prime `q`, $\zeta_{2q} = -\zeta_q^{(q+1)/2}$, so
`CyclotomicSubring (2 * q) = CyclotomicSubring q`. -/
theorem cyclotomicSubring_two_mul_prime_eq {q : ℕ} (hq : q.Prime) (hq_odd : q ≠ 2) :
    CyclotomicSubring (2 * q) = CyclotomicSubring q := by
  have : Fact q.Prime := ⟨hq⟩
  have hq_odd_nat : Odd q := hq.odd_of_ne_two hq_odd
  obtain ⟨k, rfl⟩ := hq_odd_nat
  apply le_antisymm
  · rw [CyclotomicSubring, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    have hpow : stdRootOfUnity (2 * (2 * k + 1)) = -(stdRootOfUnity (2 * k + 1)) ^ (k + 1) := by
      have hq_ne : ((2 * k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [stdRootOfUnity_def, stdRootOfUnity_def, ← Complex.exp_nat_mul,
        ← neg_one_mul, ← Complex.exp_pi_mul_I, ← Complex.exp_add]
      conv_lhs =>
        rw [← mul_one (Complex.exp _), ← Complex.exp_two_pi_mul_I, ← Complex.exp_add]
      congr 1
      push_cast
      have hq_ne' : (2 : ℂ) * (k : ℂ) + 1 ≠ 0 := by exact_mod_cast hq_ne
      field_simp
      ring
    rw [hpow]
    exact Subalgebra.neg_mem _
      (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℤ _) (k + 1))
  · rw [CyclotomicSubring, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    rw [← stdRootOfUnity_mul_pow_left 2 (2 * k + 1)]
    exact Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℤ _) 2

end LemmaF2

end Papers.arxiv_2505_01189
