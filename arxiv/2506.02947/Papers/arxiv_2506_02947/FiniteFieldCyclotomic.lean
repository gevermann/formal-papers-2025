module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tarek Emmrich and Stefan Kunis, "Real and
   finite field versions of Chebotarev's theorem", arXiv:2506.02947 (version dated 2025-09-30),
   https://arxiv.org/abs/2506.02947. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02947.SchurPrerequisites
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization

import PaperLib.NumberTheory.Cyclotomic.FrobeniusRamanujan
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.FieldTheory.Finite.MinpolyOrbit

/-!
# Cyclotomic Polynomials, Finite Fields, and Commuting Reduction Diagrams

This module formalizes the finite-field cyclotomic setup, splitting behavior, canonical integer
lifts, Fourier matrices over finite fields, commuting reduction diagrams, and modular column
scaling / zero-modulus Schur counts from Tarek Emmrich and Stefan Kunis, *Real and finite field
versions of Chebotarev's theorem* (`arXiv:2506.02947`, version dated `2025-09-30`, Section 4):

1. **Cyclotomic irreducibility and Frobenius roots over $\mathbb{F}_q$**: for distinct primes
   $p, q$, $\overline{\Phi_p(X)} \in \mathbb{F}_q[X]$ is irreducible if and only if
   $\mathrm{ord}_p(q) = p - 1$, and in general splits into $(p - 1)/r$ irreducible factors of
   degree $r = \mathrm{ord}_p(q)$ whose roots are Frobenius orbits $X^{q^i}$ inside
   $\mathbb{F}_{q^r} \cong \mathbb{F}_q[X]/(\overline{P})$.
2. **Canonical integer lift and finite-field Fourier matrix**: lifting $\overline{P} \in
   \mathbb{F}_q[X]$ to $P \in \mathbb{Z}[X]$ via least nonnegative residues, and defining the
   finite-field Fourier matrix
   `finiteFieldFourierMatrix p Pbar = fourierMatrix p (AdjoinRoot.root Pbar)` over
   $\mathbb{F}_q[X]/(\overline{P}) \cong \mathbb{F}_{q^r}$.
3. **Commuting reduction diagrams**: the commuting squares relating $\mathbb{Z}[X]$,
   $\mathbb{Z}[X]/(\Phi_p)$, $\mathbb{F}_q[X]$, and $\mathbb{F}_q[X]/(\overline{P})$ in both the
   primitive ($\overline{P} = \overline{\Phi_p}$, kernel $\langle q, \Phi_p \rangle$) and general
   ($\overline{P} \mid \overline{\Phi_p}$, kernel $\langle q, P \rangle = \langle q, P, \Phi_p
   \rangle$) cases.
4. **Concrete example ($p = 7, q = 11$)**: `orderOf (11 : ZMod 7) = 3`, explicit irreducible
   cubic factorization of $\overline{\Phi_7}$ in $\mathbb{F}_{11}[X]$, and the powers
   $X^3, X^4, X^5, X^6$ in $\mathbb{F}_{11}[X]/(X^3 + 7X^2 + 6X + 10)$.
5. **Modular column scaling and $m_{A, B}$**: `scaleFin p l b` modeling $l \cdot B \pmod p$ on
   column tuples `Fin k → Fin p`, together with `schurZeroModCount p a b` ($m_{A, B}$), its
   column-permutation invariance, and its scaling invariance under $p \nmid l$.

## Main declarations

- `Papers.arxiv_2506_02947.cyclotomic_eq_sum_range`,
  `Papers.arxiv_2506_02947.irreducible_cyclotomic_zmod_iff`,
  `Papers.arxiv_2506_02947.squarefree_cyclotomic_zmod`,
  `Papers.arxiv_2506_02947.natDegree_mem_normalizedFactors_cyclotomic_zmod`,
  `Papers.arxiv_2506_02947.card_normalizedFactors_cyclotomic_zmod`,
  `Papers.arxiv_2506_02947.natDegree_of_dvd_cyclotomic_zmod`,
  `Papers.arxiv_2506_02947.isPrimitiveRoot_adjoinRoot_cyclotomicFactor`,
  `Papers.arxiv_2506_02947.card_adjoinRoot_cyclotomicFactor`,
  `Papers.arxiv_2506_02947.adjoinRoot_algEquiv_galoisField`,
  `Papers.arxiv_2506_02947.roots_map_cyclotomicFactor_eq_frobenius`,
  `Papers.arxiv_2506_02947.frobenius_pow_bijOn_Ico`,
  `Papers.arxiv_2506_02947.splits_cyclotomic_zmod_galoisField`.
- `Papers.arxiv_2506_02947.liftZModPoly`,
  `Papers.arxiv_2506_02947.map_liftZModPoly`,
  `Papers.arxiv_2506_02947.monic_and_natDegree_liftZModPoly`,
  `Papers.arxiv_2506_02947.finiteFieldFourierMatrix`.
- `Papers.arxiv_2506_02947.intPolyToCyclotomic`,
  `Papers.arxiv_2506_02947.intPolyToZModPoly`,
  `Papers.arxiv_2506_02947.zmodPolyToQuot`,
  `Papers.arxiv_2506_02947.cyclotomicIntToFiniteFactor`,
  `Papers.arxiv_2506_02947.cyclotomicDiagram_comm`,
  `Papers.arxiv_2506_02947.ker_comp_zmodPolyToQuot`,
  `Papers.arxiv_2506_02947.ker_cyclotomicIntToFiniteFactor`,
  `Papers.arxiv_2506_02947.span_prime_lift_eq_span_prime_lift_cyclotomic`,
  `Papers.arxiv_2506_02947.ker_comp_zmodPolyToQuot_primitive`,
  `Papers.arxiv_2506_02947.ker_cyclotomicIntToFiniteFactor_primitive`.
- `Papers.arxiv_2506_02947.orderOf_eleven_zmod_seven`,
  `Papers.arxiv_2506_02947.cyclotomic_seven_zmod_eleven_factorization`,
  `Papers.arxiv_2506_02947.adjoinRoot_seven_eleven_powers`.
- `Papers.arxiv_2506_02947.scaleFin`,
  `Papers.arxiv_2506_02947.scaleFin_injective`,
  `Papers.arxiv_2506_02947.schurZeroModCount`,
  `Papers.arxiv_2506_02947.schurZeroModCount_comp_perm`,
  `Papers.arxiv_2506_02947.schurZeroModCount_scaleFin`.

## Source correspondence

Corresponds to `main.tex`, Section 4:
- Cyclotomic factorization over $\mathbb{F}_q$ (`lines 504–513`):
  `Papers.arxiv_2506_02947.irreducible_cyclotomic_zmod_iff`,
  `Papers.arxiv_2506_02947.card_normalizedFactors_cyclotomic_zmod`,
  `Papers.arxiv_2506_02947.natDegree_mem_normalizedFactors_cyclotomic_zmod`,
  `Papers.arxiv_2506_02947.roots_map_cyclotomicFactor_eq_frobenius`,
  `Papers.arxiv_2506_02947.splits_cyclotomic_zmod_galoisField`.
- Example $p = 7, q = 11$ (`lines 515–520`, `lines 543–549`):
  `Papers.arxiv_2506_02947.orderOf_eleven_zmod_seven`,
  `Papers.arxiv_2506_02947.cyclotomic_seven_zmod_eleven_factorization`,
  `Papers.arxiv_2506_02947.adjoinRoot_seven_eleven_powers`.
- Definition `\label{def:FourierFiniteField}` (`lines 538–542`), modular scaling (`lines 550–551`),
  bijection `l ↦ q^l mod p` (`lines 572–574`), and `m_{A, B}` (`lines 598–602`):
  `Papers.arxiv_2506_02947.liftZModPoly`,
  `Papers.arxiv_2506_02947.finiteFieldFourierMatrix`,
  `Papers.arxiv_2506_02947.scaleFin`,
  `Papers.arxiv_2506_02947.scaleFin_injective`,
  `Papers.arxiv_2506_02947.frobenius_pow_bijOn_Ico`,
  `Papers.arxiv_2506_02947.schurZeroModCount`,
  `Papers.arxiv_2506_02947.schurZeroModCount_comp_perm`,
  `Papers.arxiv_2506_02947.schurZeroModCount_scaleFin`.
- Figures `\label{fig:CyclotomicFinite}`, `\label{fig:CyclotomicFiniteSmallOrder}` and Lemma
  `\label{thm:CommutingDiagrams}` (`lines 572–584`, `lines 687–699`, `lines 905–916`):
  `Papers.arxiv_2506_02947.cyclotomicDiagram_comm`,
  `Papers.arxiv_2506_02947.ker_comp_zmodPolyToQuot`,
  `Papers.arxiv_2506_02947.ker_cyclotomicIntToFiniteFactor`,
  `Papers.arxiv_2506_02947.span_prime_lift_eq_span_prime_lift_cyclotomic`,
  `Papers.arxiv_2506_02947.ker_comp_zmodPolyToQuot_primitive`,
  `Papers.arxiv_2506_02947.ker_cyclotomicIntToFiniteFactor_primitive`.

## Formalization Notes

In Example `lines 543–549` (`p = 7, q = 11`), `main.tex` line 548 displays `-6X` in the modulus
`X^3 + 7X^2 - 6X + 10` (instead of line 544's `X^3 + 7X^2 + 6X + 10`) and writes
`X^4 = -X^2 - X - 4`, whereas in `𝔽_{11}[X]/(X^3 + 7X^2 + 6X + 10)` the actual identity is
`X^4 = -X^2 - X + 4 ≠ -X^2 - X - 4`.
-/

public section

namespace Papers.arxiv_2506_02947

open Polynomial

/-! ### 1. Cyclotomic polynomials and Frobenius roots over `ZMod q` -/

section CyclotomicOverFiniteField

private lemma prime_coprime_of_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    q.Coprime p :=
  (Nat.coprime_primes hq hp).mpr hpq.symm

private lemma neZero_prime_in_zmod {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    NeZero ((p : ℕ) : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  refine ⟨fun h0 ↦ hpq.symm ?_⟩
  have hdvd : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp h0
  exact ((Nat.dvd_prime hp).mp hdvd).resolve_left hq.ne_one

/-- For any prime `p` and commutative ring `R`, `Polynomial.cyclotomic p R = ∑ i ∈ range p, X^i`.
-/
theorem cyclotomic_eq_sum_range (R : Type*) [CommRing R] {p : ℕ} (hp : p.Prime) :
    Polynomial.cyclotomic p R = ∑ i ∈ Finset.range p, (Polynomial.X : R[X]) ^ i := by
  have : Fact p.Prime := ⟨hp⟩
  exact Polynomial.cyclotomic_prime R p

/-- For distinct primes `p, q`, `Polynomial.cyclotomic p (ZMod q)` is irreducible over `ZMod q`
if and only if `orderOf (q : ZMod p) = p - 1`. -/
theorem irreducible_cyclotomic_zmod_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Irreducible (Polynomial.cyclotomic p (ZMod q)) ↔ orderOf (q : ZMod p) = p - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hcop : q.Coprime p := prime_coprime_of_ne hp hq hpq
  refine ⟨fun hirr ↦ ?_, fun hord ↦ ?_⟩
  · have h := Polynomial.natDegree_of_dvd_cyclotomic_of_irreducible
      (K := ZMod q) (p := q) (f := 1) (n := p) (by simp) hcop dvd_rfl hirr
    rw [← orderOf_units, ZMod.coe_unitOfCoprime, pow_one,
      Polynomial.natDegree_cyclotomic, Nat.totient_prime hp] at h
    exact h.symm
  · have hdeg : (Polynomial.cyclotomic p (ZMod q)).natDegree =
        orderOf (ZMod.unitOfCoprime q hcop) := by
      rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp, ← orderOf_units,
        ZMod.coe_unitOfCoprime, hord]
    exact ZMod.irreducible_of_dvd_cyclotomic_of_natDegree (p := q) (n := p)
      (hq.coprime_iff_not_dvd.mp hcop) dvd_rfl hdeg

/-- For distinct primes `p, q`, `Polynomial.cyclotomic p (ZMod q)` is squarefree. -/
theorem squarefree_cyclotomic_zmod {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Squarefree (Polynomial.cyclotomic p (ZMod q)) := by
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero ((p : ℕ) : ZMod q) := neZero_prime_in_zmod hp hq hpq
  exact Polynomial.squarefree_cyclotomic p (ZMod q)

/-- For distinct primes `p, q` with `r = orderOf (q : ZMod p)`, every irreducible factor
`P ∈ normalizedFactors (cyclotomic p (ZMod q))` has degree `r`. -/
theorem natDegree_mem_normalizedFactors_cyclotomic_zmod {p q : ℕ} (hp : p.Prime) [Fact q.Prime]
    (hpq : p ≠ q) {P : (ZMod q)[X]}
    (hP : P ∈ UniqueFactorizationMonoid.normalizedFactors (Polynomial.cyclotomic p (ZMod q))) :
    P.natDegree = orderOf (q : ZMod p) := by
  have hq : q.Prime := Fact.out
  have hcop : q.Coprime p := prime_coprime_of_ne hp hq hpq
  have h := Polynomial.natDegree_of_mem_normalizedFactors_cyclotomic
    (K := ZMod q) (p := q) (f := 1) (n := p) (by simp) hcop hP
  simpa [pow_one, ← orderOf_units, ZMod.coe_unitOfCoprime] using h

/-- For distinct primes `p, q` with `r = orderOf (q : ZMod p)`, `cyclotomic p (ZMod q)` splits
into `(p - 1) / r` distinct irreducible factors. -/
theorem card_normalizedFactors_cyclotomic_zmod {p q : ℕ} (hp : p.Prime) [Fact q.Prime]
    (hpq : p ≠ q) :
    (UniqueFactorizationMonoid.normalizedFactors (Polynomial.cyclotomic p (ZMod q))).toFinset.card =
      (p - 1) / orderOf (q : ZMod p) := by
  have hq : q.Prime := Fact.out
  have hcop : q.Coprime p := prime_coprime_of_ne hp hq hpq
  have h := Polynomial.normalizedFactors_cyclotomic_card
    (K := ZMod q) (p := q) (f := 1) (n := p) (by simp) hcop
  simpa [Nat.totient_prime hp, pow_one, ← orderOf_units, ZMod.coe_unitOfCoprime] using h

/-- Any irreducible factor `P ∣ cyclotomic p (ZMod q)` has degree `orderOf (q : ZMod p)`. -/
theorem natDegree_of_dvd_cyclotomic_zmod {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {P : (ZMod q)[X]} (hP : P ∣ Polynomial.cyclotomic p (ZMod q)) (hPirr : Irreducible P) :
    P.natDegree = orderOf (q : ZMod p) := by
  have : Fact q.Prime := ⟨hq⟩
  have hcop : q.Coprime p := prime_coprime_of_ne hp hq hpq
  have h := Polynomial.natDegree_of_dvd_cyclotomic_of_irreducible
    (K := ZMod q) (p := q) (f := 1) (n := p) (by simp) hcop hP hPirr
  simpa [pow_one, ← orderOf_units, ZMod.coe_unitOfCoprime] using h

/-- In `AdjoinRoot P` for an irreducible factor `P ∣ cyclotomic p (ZMod q)`, `AdjoinRoot.root P`
is a primitive `p`-th root of unity. -/
theorem isPrimitiveRoot_adjoinRoot_cyclotomicFactor {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {P : (ZMod q)[X]} (hP : P ∣ Polynomial.cyclotomic p (ZMod q))
    (hPirr : Irreducible P) :
    IsPrimitiveRoot (AdjoinRoot.root P) p := by
  have : Fact (Irreducible P) := ⟨hPirr⟩
  have : Fact q.Prime := ⟨hq⟩
  have hnz_q : NeZero ((p : ℕ) : ZMod q) := neZero_prime_in_zmod hp hq hpq
  have hnz_K : NeZero ((p : ℕ) : AdjoinRoot P) := by
    refine ⟨fun h0 ↦ hnz_q.out ?_⟩
    rw [← map_natCast (AdjoinRoot.of P), ← map_zero (AdjoinRoot.of P)] at h0
    exact (AdjoinRoot.of P).injective h0
  rw [← Polynomial.isRoot_cyclotomic_iff (n := p) (R := AdjoinRoot P)]
  have hdvd : P.map (AdjoinRoot.of P) ∣ Polynomial.cyclotomic p (AdjoinRoot P) := by
    simpa [Polynomial.map_cyclotomic] using
      map_dvd (Polynomial.mapRingHom (AdjoinRoot.of P)) hP
  exact (AdjoinRoot.isRoot_root P).dvd hdvd

/-- If `P` is an irreducible factor of `cyclotomic p (ZMod q)`, then `AdjoinRoot P` has
cardinality `q ^ r` where `r = orderOf (q : ZMod p)`. -/
theorem card_adjoinRoot_cyclotomicFactor {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {P : (ZMod q)[X]} (hP : P ∣ Polynomial.cyclotomic p (ZMod q)) (hPirr : Irreducible P) :
    Nat.card (AdjoinRoot P) = q ^ orderOf (q : ZMod p) := by
  have : Fact (Irreducible P) := ⟨hPirr⟩
  have : Fact q.Prime := ⟨hq⟩
  let pb := AdjoinRoot.powerBasis hPirr.ne_zero
  have : Module.Finite (ZMod q) (AdjoinRoot P) := pb.finite
  have hfin : Module.finrank (ZMod q) (AdjoinRoot P) = P.natDegree := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim]
  have hcard : Nat.card (AdjoinRoot P) =
      (Nat.card (ZMod q)) ^ Module.finrank (ZMod q) (AdjoinRoot P) :=
    Module.natCard_eq_pow_finrank
  rw [hcard, Nat.card_zmod, hfin, natDegree_of_dvd_cyclotomic_zmod hp hq hpq hP hPirr]

/-- For any irreducible factor `P ∣ cyclotomic p (ZMod q)` (with `r = orderOf (q : ZMod p)`),
`AdjoinRoot P` is `ZMod q`-algebra isomorphic to `GaloisField q r`. -/
theorem adjoinRoot_algEquiv_galoisField {p q : ℕ} (hp : p.Prime) [Fact q.Prime] (hpq : p ≠ q)
    {P : (ZMod q)[X]} (hP : P ∣ Polynomial.cyclotomic p (ZMod q)) (hPirr : Irreducible P) :
    Nonempty (AdjoinRoot P ≃ₐ[ZMod q] GaloisField q (orderOf (q : ZMod p))) := by
  have hq : q.Prime := Fact.out
  have : Fact (Irreducible P) := ⟨hPirr⟩
  exact ⟨GaloisField.algEquivGaloisField q (orderOf (q : ZMod p))
    (card_adjoinRoot_cyclotomicFactor hp hq hpq hP hPirr)⟩

/-- Over `AdjoinRoot P`, the roots of a monic irreducible factor `P ∣ cyclotomic p (ZMod q)` are
the `r` distinct Frobenius powers `(AdjoinRoot.root P) ^ q ^ i` for `i < r`, where
`r = orderOf (q : ZMod p)`. -/
theorem roots_map_cyclotomicFactor_eq_frobenius {p q : ℕ} (hp : p.Prime) [Fact q.Prime]
    (hpq : p ≠ q) {P : (ZMod q)[X]} (hP : P ∣ Polynomial.cyclotomic p (ZMod q))
    [Fact (Irreducible P)] (hPmon : P.Monic) :
    let ω : AdjoinRoot P := AdjoinRoot.root P
    let r : ℕ := orderOf (q : ZMod p)
    (P.map (algebraMap (ZMod q) (AdjoinRoot P))).roots =
      ((Finset.range r).image fun i : ℕ ↦ ω ^ q ^ i).val := by
  intro ω r
  have hq : q.Prime := Fact.out
  have hPirr : Irreducible P := Fact.out
  have hω : IsPrimitiveRoot ω p := isPrimitiveRoot_adjoinRoot_cyclotomicFactor hp hq hpq hP hPirr
  have hdeg : P.natDegree = r := natDegree_of_dvd_cyclotomic_zmod hp hq hpq hP hPirr
  have hcop : q.Coprime p := prime_coprime_of_ne hp hq hpq
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime q hcop
  have hord_u : orderOf u = r := by
    rw [← orderOf_units, ZMod.coe_unitOfCoprime]
  have hinj : Set.InjOn (fun i : ℕ ↦ ω ^ q ^ i) (Finset.range r) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    have hω_fin : IsOfFinOrder ω := isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp.pos, hω.pow_eq_one⟩
    have hmod : q ^ i ≡ q ^ j [MOD p] := by
      simpa [hω.eq_orderOf] using hω_fin.pow_eq_pow_iff_modEq.mp hij
    have hz : ((q : ZMod p) ^ i) = ((q : ZMod p) ^ j) := by
      rw [← Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
      exact hmod
    have hu_eq : u ^ i = u ^ j := Units.ext (by simpa [u, ZMod.coe_unitOfCoprime] using hz)
    have hpow := (pow_eq_pow_iff_modEq (x := u)).mp hu_eq
    exact hpow.eq_of_lt_of_lt (hord_u ▸ hi) (hord_u ▸ hj)
  have hcard : ((Finset.range r).image fun i : ℕ ↦ ω ^ q ^ i).card = r := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have : Module.Finite (ZMod q) (AdjoinRoot P) := (AdjoinRoot.powerBasis hPirr.ne_zero).finite
  have : Algebra.IsAlgebraic (ZMod q) (AdjoinRoot P) := Algebra.IsAlgebraic.of_finite _ _
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod q) (AdjoinRoot P)
  have hφ_pow : ∀ i : ℕ, (φ ^ i) ω = ω ^ q ^ i := by
    intro i
    simp [φ, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card]
  have hPmap_monic : (P.map (algebraMap (ZMod q) (AdjoinRoot P))).Monic := hPmon.map _
  have hPmap_deg : (P.map (algebraMap (ZMod q) (AdjoinRoot P))).degree = (r : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hPmap_monic.ne_zero, hPmon.natDegree_map, hdeg]
  refine Polynomial.roots_eq_of_degree_eq_card ?_ (by rw [hcard, hPmap_deg])
  intro x hx
  rw [Finset.mem_image] at hx
  obtain ⟨i, _, rfl⟩ := hx
  rw [Polynomial.eval_map, ← Polynomial.aeval_def, ← hφ_pow i, ← AlgEquiv.coe_toAlgHom,
    Polynomial.aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]

/-- When `orderOf (q : ZMod p) = p - 1`, the map `i ↦ q ^ i % p` maps `Finset.range (p - 1)`
bijectively onto `Finset.Ico 1 p`. -/
theorem frobenius_pow_bijOn_Ico {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hord : orderOf (q : ZMod p) = p - 1) :
    Set.BijOn (fun i : ℕ ↦ q ^ i % p) (Finset.range (p - 1)) (Finset.Ico 1 p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcop : q.Coprime p := prime_coprime_of_ne hp hq hpq
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime q hcop
  have hord_u : orderOf u = p - 1 := by
    rw [← orderOf_units, ZMod.coe_unitOfCoprime]
    exact hord
  refine ⟨?_, ?_, ?_⟩
  · intro i _
    rw [Finset.mem_coe, Finset.mem_Ico]
    refine ⟨Nat.pos_of_ne_zero fun h0 ↦ ?_, Nat.mod_lt _ hp.pos⟩
    have hdvd : p ∣ q ^ i := Nat.dvd_of_mod_eq_zero h0
    have hdvd_q : p ∣ q := hp.dvd_of_dvd_pow hdvd
    exact hpq (((Nat.dvd_prime hq).mp hdvd_q).resolve_left hp.ne_one)
  · intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    have hmod : q ^ i ≡ q ^ j [MOD p] := hij
    have hz : ((q : ZMod p) ^ i) = ((q : ZMod p) ^ j) := by
      rw [← Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
      exact hmod
    have hu_eq : u ^ i = u ^ j := Units.ext (by simpa [u, ZMod.coe_unitOfCoprime] using hz)
    have hpow := (pow_eq_pow_iff_modEq (x := u)).mp hu_eq
    exact hpow.eq_of_lt_of_lt (hord_u ▸ hi) (hord_u ▸ hj)
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_Ico] at hm
    have hm_nz : ¬ p ∣ m := fun h ↦ by
      have := Nat.le_of_dvd hm.1 h
      omega
    let v : (ZMod p)ˣ := ZMod.unitOfCoprime m (hp.coprime_iff_not_dvd.mpr hm_nz).symm
    classical
    have hinj_pow : Set.InjOn (fun i : ℕ ↦ u ^ i) (Finset.range (p - 1)) := fun a ha b hb hab ↦ by
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      have hpow := (pow_eq_pow_iff_modEq (x := u)).mp hab
      exact hpow.eq_of_lt_of_lt (hord_u ▸ ha) (hord_u ▸ hb)
    have himg : (Finset.range (p - 1)).image (fun i : ℕ ↦ u ^ i) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_image_of_injOn hinj_pow, Finset.card_range, ZMod.card_units_eq_totient,
        Nat.totient_prime hp]
    have hv_mem : v ∈ (Finset.range (p - 1)).image (fun i : ℕ ↦ u ^ i) :=
      himg ▸ Finset.mem_univ v
    obtain ⟨k, hk_range, hk⟩ := Finset.mem_image.mp hv_mem
    refine ⟨k, hk_range, ?_⟩
    have hval : ((u ^ k : (ZMod p)ˣ) : ZMod p) = (v : ZMod p) := congrArg Units.val hk
    simp only [Units.val_pow_eq_pow_val, u, v, ZMod.coe_unitOfCoprime, ← Nat.cast_pow,
      ZMod.natCast_eq_natCast_iff] at hval
    rw [Nat.ModEq, Nat.mod_eq_of_lt hm.2] at hval
    exact hval

/-- For distinct primes `p, q` with `r = orderOf (q : ZMod p)`, `Polynomial.cyclotomic p (ZMod q)`
splits over `GaloisField q r` (`𝔽_{q^r}`). -/
theorem splits_cyclotomic_zmod_galoisField {p q : ℕ} (hp : p.Prime) [Fact q.Prime]
    (hpq : p ≠ q) :
    ((Polynomial.cyclotomic p (ZMod q)).map
      (algebraMap (ZMod q) (GaloisField q (orderOf (q : ZMod p))))).Splits := by
  have hq : q.Prime := Fact.out
  have : Fact p.Prime := ⟨hp⟩
  have hcop : q.Coprime p := prime_coprime_of_ne hp hq hpq
  have hord_pos : 0 < orderOf (q : ZMod p) := by
    rw [← ZMod.coe_unitOfCoprime q hcop, orderOf_units]
    exact (isOfFinOrder_of_finite (ZMod.unitOfCoprime q hcop)).orderOf_pos
  let K := GaloisField q (orderOf (q : ZMod p))
  have hcard : Nat.card K = q ^ orderOf (q : ZMod p) :=
    GaloisField.card q _ hord_pos.ne'
  have hdvd_qr : p ∣ q ^ orderOf (q : ZMod p) - 1 := by
    have hq1 : ((q ^ orderOf (q : ZMod p) : ℕ) : ZMod p) = 1 := by
      simp [Nat.cast_pow]
    have hq_ge : 1 ≤ q ^ orderOf (q : ZMod p) := Nat.one_le_pow _ _ hq.pos
    have hsub0 : ((q ^ orderOf (q : ZMod p) - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub hq_ge, hq1, Nat.cast_one, sub_self]
    exact (ZMod.natCast_eq_zero_iff _ p).mp hsub0
  classical
  let instF : Fintype K := Fintype.ofFinite K
  have hdvd_card : p ∣ Fintype.card Kˣ := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card, hcard]
    exact hdvd_qr
  obtain ⟨ζu, hζu⟩ := exists_prime_orderOf_dvd_card p hdvd_card
  have hζ : IsPrimitiveRoot (ζu : K) p := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨?_, fun l hl ↦ ?_⟩
    · have hp_eq : ζu ^ p = 1 :=
        (congrArg (fun n ↦ ζu ^ n = 1) hζu).mp (pow_orderOf_eq_one ζu)
      simpa using congrArg Units.val hp_eq
    · have hu_pow : ζu ^ l = 1 := Units.ext (by simpa using hl)
      exact (congrArg (· ∣ l) hζu).mp (orderOf_dvd_of_pow_eq_one hu_pow)
  have hsp : Polynomial.Splits (Polynomial.X ^ p - 1 : K[X]) := by
    simpa using Polynomial.X_pow_sub_one_splits hζ
  rw [Polynomial.map_cyclotomic]
  exact Polynomial.Splits.of_dvd hsp (by simpa using Polynomial.X_pow_sub_C_ne_zero hp.pos (1 : K))
    (Polynomial.cyclotomic.dvd_X_pow_sub_one p K)

end CyclotomicOverFiniteField

/-! ### 2. Canonical integer lifts and finite-field Fourier matrix -/

section CanonicalLiftAndFourier

/-- Canonical integer preimage `P(X) ∈ ℤ[X]` of a polynomial `Pbar ∈ (ZMod q)[X]`, obtained by
lifting each coefficient via its canonical representative in `{0, …, q - 1}`. -/
noncomputable def liftZModPoly {q : ℕ} (P : (ZMod q)[X]) : ℤ[X] :=
  P.sum fun i a ↦ Polynomial.C (a.val : ℤ) * Polynomial.X ^ i

/-- Definitional expansion of `Papers.arxiv_2506_02947.liftZModPoly`. -/
theorem liftZModPoly_def {q : ℕ} (P : (ZMod q)[X]) :
    liftZModPoly P = P.sum fun i a ↦ Polynomial.C (a.val : ℤ) * Polynomial.X ^ i :=
  (rfl)

/-- Every coefficient of `liftZModPoly P` equals `(P.coeff i).val : ℤ`. -/
@[simp]
theorem coeff_liftZModPoly {q : ℕ} [NeZero q] (P : (ZMod q)[X]) (i : ℕ) :
    (liftZModPoly P).coeff i = (P.coeff i).val := by
  rw [liftZModPoly_def, Polynomial.sum, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  by_cases hi : i ∈ P.support
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi
      have hne : i ≠ b := hbi.symm
      simp [hne]
    · exact fun h ↦ absurd hi h
  · have hc : P.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
    rw [hc, ZMod.val_zero, Nat.cast_zero]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hne : i ≠ b := fun h ↦ hi (h ▸ hb)
    simp [hne]

/-- Reducing `liftZModPoly P` modulo `q` recovers `P` whenever `NeZero q`. -/
@[simp]
theorem map_liftZModPoly {q : ℕ} [NeZero q] (P : (ZMod q)[X]) :
    (liftZModPoly P).map (Int.castRingHom (ZMod q)) = P := by
  ext i
  rw [Polynomial.coeff_map, coeff_liftZModPoly]
  simp

/-- If `1 < q` and `P ∈ (ZMod q)[X]` is monic, then `liftZModPoly P ∈ ℤ[X]` is monic of the same
`natDegree`. -/
theorem monic_and_natDegree_liftZModPoly {q : ℕ} [NeZero q] (hq : 1 < q) {P : (ZMod q)[X]}
    (hP : P.Monic) :
    (liftZModPoly P).Monic ∧ (liftZModPoly P).natDegree = P.natDegree := by
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr hq.ne'
  have hlead : P.coeff P.natDegree = 1 := by
    rwa [Polynomial.Monic, Polynomial.leadingCoeff] at hP
  have hdeg_le : (liftZModPoly P).natDegree ≤ P.natDegree := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    rw [coeff_liftZModPoly, Polynomial.coeff_eq_zero_of_natDegree_lt hn, ZMod.val_zero,
      Nat.cast_zero]
  have hval1 : (1 : ZMod q).val = 1 := by
    rw [← Nat.cast_one (R := ZMod q), ZMod.val_natCast, Nat.mod_eq_of_lt hq]
  have hlead_nz : (liftZModPoly P).coeff P.natDegree ≠ 0 := by
    rw [coeff_liftZModPoly, hlead, hval1]
    norm_num
  have hdeg_eq : (liftZModPoly P).natDegree = P.natDegree :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero hlead_nz)
  refine ⟨?_, hdeg_eq⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, coeff_liftZModPoly, hlead,
    hval1, Nat.cast_one]

/-- The finite-field Fourier matrix `F_p = V(1, X, X^2, …, X^{p-1})` over `AdjoinRoot P` for an
irreducible factor `P` of `cyclotomic p (ZMod q)`. -/
noncomputable def finiteFieldFourierMatrix (p : ℕ) {q : ℕ} (P : (ZMod q)[X]) :
    Matrix (Fin p) (Fin p) (AdjoinRoot P) :=
  fourierMatrix p (AdjoinRoot.root P)

/-- Definitional expansion of `Papers.arxiv_2506_02947.finiteFieldFourierMatrix`. -/
theorem finiteFieldFourierMatrix_def (p : ℕ) {q : ℕ} (P : (ZMod q)[X]) :
    finiteFieldFourierMatrix p P = fourierMatrix p (AdjoinRoot.root P) :=
  (rfl)

/-- Mapping `finiteFieldFourierMatrix p P` along an algebra equivalence
`e : AdjoinRoot P ≃ₐ[ZMod q] F` gives `fourierMatrix p (e (AdjoinRoot.root P))`. -/
theorem finiteFieldFourierMatrix_map_algEquiv (p : ℕ) {q : ℕ} (P : (ZMod q)[X])
    {F : Type*} [Field F] [Algebra (ZMod q) F] (e : AdjoinRoot P ≃ₐ[ZMod q] F) :
    (finiteFieldFourierMatrix p P).map e.toRingHom =
      fourierMatrix p (e (AdjoinRoot.root P)) := by
  rw [finiteFieldFourierMatrix_def, fourierMatrix_map]
  rfl

end CanonicalLiftAndFourier

/-! ### 3. Commuting reduction diagrams (`fig:CyclotomicFinite`, `fig:CyclotomicFiniteSmallOrder`)
-/

section CommutingDiagrams

/-- Canonical quotient map `ℤ[X] →+* ℤ[X]/(Φ_p(X))`. -/
noncomputable def intPolyToCyclotomic (p : ℕ) :
    ℤ[X] →+* AdjoinRoot (Polynomial.cyclotomic p ℤ) :=
  AdjoinRoot.mk (Polynomial.cyclotomic p ℤ)

/-- Canonical reduction map `ℤ[X] →+* (ZMod q)[X]`. -/
noncomputable def intPolyToZModPoly (q : ℕ) : ℤ[X] →+* (ZMod q)[X] :=
  Polynomial.mapRingHom (Int.castRingHom (ZMod q))

/-- Canonical quotient map `(ZMod q)[X] →+* (ZMod q)[X]/(Pbar)`. -/
noncomputable def zmodPolyToQuot {q : ℕ} (Pbar : (ZMod q)[X]) :
    (ZMod q)[X] →+* AdjoinRoot Pbar :=
  AdjoinRoot.mk Pbar

/-- Canonical reduction map `ℤ[X]/(Φ_p(X)) →+* (ZMod q)[X]/(Pbar)` induced when
`Pbar ∣ cyclotomic p (ZMod q)`. -/
noncomputable def cyclotomicIntToFiniteFactor (p q : ℕ) (Pbar : (ZMod q)[X])
    (hdvd : Pbar ∣ Polynomial.cyclotomic p (ZMod q)) :
    AdjoinRoot (Polynomial.cyclotomic p ℤ) →+* AdjoinRoot Pbar :=
  AdjoinRoot.lift ((AdjoinRoot.of Pbar).comp (Int.castRingHom (ZMod q))) (AdjoinRoot.root Pbar)
    (by
      have hev : (Polynomial.cyclotomic p ℤ).eval₂
          ((AdjoinRoot.of Pbar).comp (Int.castRingHom (ZMod q))) (AdjoinRoot.root Pbar) =
          Polynomial.aeval (AdjoinRoot.root Pbar) (Polynomial.cyclotomic p (ZMod q)) := by
        rw [Polynomial.aeval_def, ← Polynomial.eval₂_map, Polynomial.map_cyclotomic]
        rfl
      rw [hev]
      obtain ⟨Q, hQ⟩ := hdvd
      rw [hQ, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul])

/-- **Commutativity of the cyclotomic reduction diagrams** (`fig:CyclotomicFinite`,
`thm:CommutingDiagrams`, and `fig:CyclotomicFiniteSmallOrder`):
`cyclotomicIntToFiniteFactor ∘ intPolyToCyclotomic = zmodPolyToQuot ∘ intPolyToZModPoly`. -/
theorem cyclotomicDiagram_comm (p q : ℕ) (Pbar : (ZMod q)[X])
    (hdvd : Pbar ∣ Polynomial.cyclotomic p (ZMod q)) :
    (cyclotomicIntToFiniteFactor p q Pbar hdvd).comp (intPolyToCyclotomic p) =
      (zmodPolyToQuot Pbar).comp (intPolyToZModPoly q) := by
  apply Polynomial.ringHom_ext
  · intro n
    simp [intPolyToCyclotomic, cyclotomicIntToFiniteFactor, zmodPolyToQuot, intPolyToZModPoly]
  · simp [intPolyToCyclotomic, cyclotomicIntToFiniteFactor, zmodPolyToQuot, intPolyToZModPoly,
      AdjoinRoot.mk_X, AdjoinRoot.lift_root]

private lemma exists_mul_C_of_map_intCast_eq_zero {q : ℕ} {h : ℤ[X]}
    (hh : h.map (Int.castRingHom (ZMod q)) = 0) :
    ∃ k : ℤ[X], h = Polynomial.C (q : ℤ) * k := by
  refine ⟨h.sum fun i a ↦ Polynomial.C (a / q) * Polynomial.X ^ i, ?_⟩
  ext i
  rw [Polynomial.coeff_C_mul, Polynomial.sum]
  conv_rhs => rw [← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  have hmod0 : (h.coeff i : ZMod q) = 0 := by
    have := congrArg (fun f ↦ f.coeff i) hh
    simpa [Polynomial.coeff_map] using this
  have hdvd : (q : ℤ) ∣ h.coeff i := (ZMod.intCast_zmod_eq_zero_iff_dvd (h.coeff i) q).mp hmod0
  by_cases hi : i ∈ h.support
  · rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      exact (Int.mul_ediv_cancel' hdvd).symm
    · intro b _ hbi
      have hne : i ≠ b := hbi.symm
      simp [hne]
    · exact fun hnot ↦ absurd hi hnot
  · have hc : h.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
    rw [hc]
    have hsum0 : ∑ b ∈ h.support, (if i = b then h.coeff b / (q : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by
        have hne : i ≠ b := fun h ↦ hi (h ▸ hb)
        simp [hne]
    rw [hsum0, mul_zero]

/-- **Kernel of the composite map `ℤ[X] → (ZMod q)[X]/(Pbar)`**: for any integer lift `P` of `Pbar`
(`P.map (Int.castRingHom (ZMod q)) = Pbar`), the kernel equals `Ideal.span {C (q : ℤ), P}`. -/
theorem ker_comp_zmodPolyToQuot {q : ℕ} [NeZero q] (Pbar : (ZMod q)[X]) (P : ℤ[X])
    (hP : P.map (Int.castRingHom (ZMod q)) = Pbar) :
    RingHom.ker ((zmodPolyToQuot Pbar).comp (intPolyToZModPoly q)) =
      Ideal.span {(Polynomial.C (q : ℤ)), P} := by
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker, RingHom.comp_apply, intPolyToZModPoly, Polynomial.coe_mapRingHom,
      zmodPolyToQuot, AdjoinRoot.mk_eq_zero] at hf
    obtain ⟨gbar, hgbar⟩ := hf
    let g : ℤ[X] := liftZModPoly gbar
    have hfg : (f - P * g).map (Int.castRingHom (ZMod q)) = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_mul, hP, map_liftZModPoly, hgbar, sub_self]
    obtain ⟨k, hk⟩ := exists_mul_C_of_map_intCast_eq_zero hfg
    have hf_eq : f = k * Polynomial.C (q : ℤ) + g * P := by
      have : f = (f - P * g) + P * g := by ring
      rw [this, hk]
      ring
    rw [hf_eq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ k (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_left _ g (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  · rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, intPolyToZModPoly,
        Polynomial.coe_mapRingHom, Polynomial.map_C, eq_intCast, Int.cast_natCast,
        ZMod.natCast_self, Polynomial.C_0, map_zero]
    · rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, intPolyToZModPoly,
        Polynomial.coe_mapRingHom, hP, zmodPolyToQuot, AdjoinRoot.mk_self]

/-- **Kernel of `cyclotomicIntToFiniteFactor : ℤ[X]/(Φ_p) → (ZMod q)[X]/(Pbar)`**
(`lines 908–916`): for any lift `P` of `Pbar`, the kernel equals
`Ideal.span {((q : ℤ) : AdjoinRoot (cyclotomic p ℤ)), AdjoinRoot.mk (cyclotomic p ℤ) P}`. -/
theorem ker_cyclotomicIntToFiniteFactor (p q : ℕ) [NeZero q] (Pbar : (ZMod q)[X])
    (hdvd : Pbar ∣ Polynomial.cyclotomic p (ZMod q)) (P : ℤ[X])
    (hP : P.map (Int.castRingHom (ZMod q)) = Pbar) :
    RingHom.ker (cyclotomicIntToFiniteFactor p q Pbar hdvd) =
      Ideal.span {((q : ℤ) : AdjoinRoot (Polynomial.cyclotomic p ℤ)),
        AdjoinRoot.mk (Polynomial.cyclotomic p ℤ) P} := by
  apply le_antisymm
  · intro x hx
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
    have hf_ker : f ∈ RingHom.ker ((zmodPolyToQuot Pbar).comp (intPolyToZModPoly q)) := by
      rw [← cyclotomicDiagram_comm p q Pbar hdvd, RingHom.mem_ker, RingHom.comp_apply]
      exact hx
    rw [ker_comp_zmodPolyToQuot Pbar P hP, Ideal.mem_span_pair] at hf_ker
    obtain ⟨a, b, hab⟩ := hf_ker
    have hx_eq : AdjoinRoot.mk (Polynomial.cyclotomic p ℤ) f =
        AdjoinRoot.mk (Polynomial.cyclotomic p ℤ) a *
          ((q : ℤ) : AdjoinRoot (Polynomial.cyclotomic p ℤ)) +
        AdjoinRoot.mk (Polynomial.cyclotomic p ℤ) b *
          AdjoinRoot.mk (Polynomial.cyclotomic p ℤ) P := by
      rw [← hab, map_add, map_mul, map_mul, AdjoinRoot.mk_C, eq_intCast]
    rw [hx_eq, Ideal.mem_span_pair]
    exact ⟨AdjoinRoot.mk _ a, AdjoinRoot.mk _ b, rfl⟩
  · rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · have hq0 : ((q : ℤ) : AdjoinRoot Pbar) = 0 := by
        rw [Int.cast_natCast, ← map_natCast (AdjoinRoot.of Pbar), ZMod.natCast_self, map_zero]
      rw [SetLike.mem_coe, RingHom.mem_ker, map_intCast, hq0]
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      have hcomm := congrArg (fun φ ↦ φ P) (cyclotomicDiagram_comm p q Pbar hdvd)
      dsimp only [RingHom.comp_apply, intPolyToCyclotomic, intPolyToZModPoly,
        zmodPolyToQuot] at hcomm
      rw [hcomm, Polynomial.coe_mapRingHom, hP, AdjoinRoot.mk_self]

/-- When `Pbar ∣ cyclotomic p (ZMod q)` and `P` lifts `Pbar`, `cyclotomic p ℤ` already lies in
`Ideal.span {C (q : ℤ), P}`, so `⟨q, P⟩ = ⟨q, P, Φ_p⟩` (`lines 694–698`). -/
theorem span_prime_lift_eq_span_prime_lift_cyclotomic (p q : ℕ) [NeZero q] (Pbar : (ZMod q)[X])
    (hdvd : Pbar ∣ Polynomial.cyclotomic p (ZMod q)) (P : ℤ[X])
    (hP : P.map (Int.castRingHom (ZMod q)) = Pbar) :
    Ideal.span {(Polynomial.C (q : ℤ)), P} =
      Ideal.span {(Polynomial.C (q : ℤ)), P, Polynomial.cyclotomic p ℤ} := by
  have hmem : Polynomial.cyclotomic p ℤ ∈ Ideal.span {(Polynomial.C (q : ℤ)), P} := by
    rw [← ker_comp_zmodPolyToQuot Pbar P hP, RingHom.mem_ker, RingHom.comp_apply,
      intPolyToZModPoly, Polynomial.coe_mapRingHom, Polynomial.map_cyclotomic, zmodPolyToQuot,
      AdjoinRoot.mk_eq_zero]
    exact hdvd
  apply le_antisymm
  · refine Ideal.span_mono ?_
    intro x hx
    rcases hx with rfl | rfl <;> simp
  · rw [Ideal.span_le]
    rintro x (rfl | rfl | rfl)
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · exact hmem

/-- **Primitive case (`fig:CyclotomicFinite` & `thm:CommutingDiagrams`, `lines 575–584`,
`687–699`)**: the composite `ℤ[X] → (ZMod q)[X]/(Φ_p)` has kernel `⟨q, Φ_p(X)⟩`. -/
theorem ker_comp_zmodPolyToQuot_primitive (p q : ℕ) [NeZero q] :
    RingHom.ker ((zmodPolyToQuot (Polynomial.cyclotomic p (ZMod q))).comp (intPolyToZModPoly q)) =
      Ideal.span {(Polynomial.C (q : ℤ)), Polynomial.cyclotomic p ℤ} :=
  ker_comp_zmodPolyToQuot (Polynomial.cyclotomic p (ZMod q)) (Polynomial.cyclotomic p ℤ)
    (Polynomial.map_cyclotomic p (Int.castRingHom (ZMod q)))

/-- **Primitive case**: `ℤ[X]/(Φ_p) → (ZMod q)[X]/(Φ_p)` has kernel `⟨q⟩`. -/
theorem ker_cyclotomicIntToFiniteFactor_primitive (p q : ℕ) [NeZero q] :
    RingHom.ker (cyclotomicIntToFiniteFactor p q (Polynomial.cyclotomic p (ZMod q)) dvd_rfl) =
      Ideal.span {((q : ℤ) : AdjoinRoot (Polynomial.cyclotomic p ℤ))} := by
  rw [ker_cyclotomicIntToFiniteFactor p q _ dvd_rfl (Polynomial.cyclotomic p ℤ)
      (Polynomial.map_cyclotomic p (Int.castRingHom (ZMod q))),
    AdjoinRoot.mk_self, Set.pair_comm, Ideal.span_insert_zero]

end CommutingDiagrams

/-! ### 4. Concrete example (`p = 7, q = 11`, `lines 515–520` and `543–549`) -/

section ExampleSevenEleven

/-- Multiplicative order witness: `orderOf (11 : ZMod 7) = 3`. -/
theorem orderOf_eleven_zmod_seven : orderOf (11 : ZMod 7) = 3 := by
  refine orderOf_eq_prime ?_ (by decide)
  decide

/-- Factorization and irreducibility of `Φ_7(X)` in `𝔽_{11}[X]` (`lines 515–520`):
`Φ_7(X) = (X^3 + 7 X^2 + 6 X + 10) * (X^3 + 5 X^2 + 4 X + 10)` in `(ZMod 11)[X]`, and both
cubic factors are irreducible. -/
theorem cyclotomic_seven_zmod_eleven_factorization :
    let f₁ : (ZMod 11)[X] :=
      Polynomial.X ^ 3 + 7 * Polynomial.X ^ 2 + 6 * Polynomial.X + 10
    let f₂ : (ZMod 11)[X] :=
      Polynomial.X ^ 3 + 5 * Polynomial.X ^ 2 + 4 * Polynomial.X + 10
    f₁ * f₂ = Polynomial.cyclotomic 7 (ZMod 11) ∧ Irreducible f₁ ∧ Irreducible f₂ := by
  intro f₁ f₂
  have hprod : f₁ * f₂ = Polynomial.cyclotomic 7 (ZMod 11) := by
    rw [cyclotomic_eq_sum_range (ZMod 11) (by decide)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have h11 : (11 : (ZMod 11)[X]) = 0 := by
      change ((11 : ℕ) : (ZMod 11)[X]) = 0
      rw [← Polynomial.C_eq_natCast, ZMod.natCast_self, map_zero]
    dsimp [f₁, f₂]
    linear_combination
      (Polynomial.X ^ 5 + 4 * Polynomial.X ^ 4 + 7 * Polynomial.X ^ 3 +
        13 * Polynomial.X ^ 2 + 9 * Polynomial.X + 9) * h11
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hord : orderOf (ZMod.unitOfCoprime 11 (Nat.prime_eleven.coprime_iff_not_dvd.mpr
      (by decide) : Nat.Coprime 11 7)) = 3 := by
    rw [← orderOf_units, ZMod.coe_unitOfCoprime]
    exact orderOf_eleven_zmod_seven
  have hdeg1 : f₁.natDegree = 3 := by
    dsimp [f₁]
    compute_degree!
  have hdeg2 : f₂.natDegree = 3 := by
    dsimp [f₂]
    compute_degree!
  have hirr1 : Irreducible f₁ :=
    ZMod.irreducible_of_dvd_cyclotomic_of_natDegree (p := 11) (n := 7) (by decide)
      ⟨f₂, hprod.symm⟩ (hdeg1.trans hord.symm)
  have hirr2 : Irreducible f₂ :=
    ZMod.irreducible_of_dvd_cyclotomic_of_natDegree (p := 11) (n := 7) (by decide)
      ⟨f₁, by rw [mul_comm, hprod]⟩ (hdeg2.trans hord.symm)
  exact ⟨hprod, hirr1, hirr2⟩

/-- Explicit powers of `x = AdjoinRoot.root (X^3 + 7 X^2 + 6 X + 10)` in
`𝔽_{11}[X]/(X^3 + 7 X^2 + 6 X + 10)` (`lines 543–549`): `x` is a primitive `7`-th root of unity
with `x^3 = 4x^2 + 5x + 1`, `x^4 = -x^2 - x + 4`, `x^5 = -5x^2 - x - 1`, and
`x^6 = x^2 - 4x - 5`. -/
theorem adjoinRoot_seven_eleven_powers :
    let f₁ : (ZMod 11)[X] :=
      Polynomial.X ^ 3 + 7 * Polynomial.X ^ 2 + 6 * Polynomial.X + 10
    let x : AdjoinRoot f₁ := AdjoinRoot.root f₁
    IsPrimitiveRoot x 7 ∧
      x ^ 3 = 4 * x ^ 2 + 5 * x + 1 ∧
      x ^ 4 = -x ^ 2 - x + 4 ∧
      x ^ 5 = -5 * x ^ 2 - x - 1 ∧
      x ^ 6 = x ^ 2 - 4 * x - 5 := by
  intro f₁ x
  obtain ⟨hprod, hirr1, _⟩ := cyclotomic_seven_zmod_eleven_factorization
  have hprim : IsPrimitiveRoot x 7 :=
    isPrimitiveRoot_adjoinRoot_cyclotomicFactor (by decide) (by decide) (by decide)
      ⟨_, hprod.symm⟩ hirr1
  have hroot : x ^ 3 + 7 * x ^ 2 + 6 * x + 10 = 0 := by
    have hev := AdjoinRoot.eval₂_root f₁
    simpa [f₁, x] using hev
  have h11 : (11 : AdjoinRoot f₁) = 0 := by
    change ((11 : ℕ) : AdjoinRoot f₁) = 0
    rw [← map_natCast (AdjoinRoot.of f₁), ZMod.natCast_self, map_zero]
  have hx3 : x ^ 3 = 4 * x ^ 2 + 5 * x + 1 := by
    linear_combination hroot - (x ^ 2 + x + 1) * h11
  have hx4 : x ^ 4 = -x ^ 2 - x + 4 := by
    linear_combination (x - 7) * hroot + (4 * x ^ 2 + 3 * x + 6) * h11
  have hx5 : x ^ 5 = -5 * x ^ 2 - x - 1 := by
    linear_combination (x ^ 2 - 7 * x + 43) * hroot - (24 * x ^ 2 + 17 * x + 39) * h11
  have hx6 : x ^ 6 = x ^ 2 - 4 * x - 5 := by
    linear_combination
      (x ^ 3 - 7 * x ^ 2 + 43 * x - 269) * hroot + (154 * x ^ 2 + 108 * x + 245) * h11
  exact ⟨hprim, hx3, hx4, hx5, hx6⟩

end ExampleSevenEleven

/-! ### 5. Modular column scaling (`l • B`) and zero-modulus Schur count `m_{A, B}` -/

section ModularScaling

/-- Modular scaling of column indices `(l • b)_j = (l * b_j) mod p` on `Fin k → Fin p`
(`lines 550–551`). -/
def scaleFin (p l : ℕ) {k : ℕ} (b : Fin k → Fin p) : Fin k → Fin p :=
  fun j ↦ ⟨(l * (b j : ℕ)) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (b j).isLt)⟩

/-- Definitional expansion of `Papers.arxiv_2506_02947.scaleFin`. -/
theorem scaleFin_def (p l : ℕ) {k : ℕ} (b : Fin k → Fin p) :
    scaleFin p l b =
      fun j ↦ ⟨(l * (b j : ℕ)) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (b j).isLt)⟩ :=
  (rfl)

@[simp, grind =]
theorem scaleFin_apply (p l : ℕ) {k : ℕ} (b : Fin k → Fin p) (j : Fin k) :
    (scaleFin p l b j : ℕ) = (l * (b j : ℕ)) % p :=
  (rfl)

@[simp]
theorem scaleFin_one (p : ℕ) {k : ℕ} (b : Fin k → Fin p) :
    scaleFin p 1 b = b := by
  ext j
  simp [Nat.mod_eq_of_lt (b j).isLt]

theorem scaleFin_mul (p l₁ l₂ : ℕ) {k : ℕ} (b : Fin k → Fin p) :
    scaleFin p l₁ (scaleFin p l₂ b) = scaleFin p (l₁ * l₂) b := by
  ext j
  simp [Nat.mul_mod, mul_assoc]

/-- For a prime `p` and `¬ p ∣ l`, scaling by `l` modulo `p` preserves injectivity of column
tuples `b : Fin k → Fin p` (`line 551`). -/
theorem scaleFin_injective {p : ℕ} (hp : p.Prime) {l : ℕ} (hl : ¬ p ∣ l) {k : ℕ}
    {b : Fin k → Fin p} (hb : Function.Injective b) :
    Function.Injective (scaleFin p l b) := by
  have : Fact p.Prime := ⟨hp⟩
  intro j₁ j₂ hij
  apply hb
  apply Fin.ext
  have hmod : l * (b j₁ : ℕ) ≡ l * (b j₂ : ℕ) [MOD p] := congrArg Fin.val hij
  have hz : ((l : ZMod p) * (b j₁ : ZMod p)) = (l : ZMod p) * (b j₂ : ZMod p) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
    exact hmod
  have hl_nz : (l : ZMod p) ≠ 0 := fun h0 ↦ hl ((ZMod.natCast_eq_zero_iff l p).mp h0)
  have hbj : ((b j₁ : ℕ) : ZMod p) = ((b j₂ : ℕ) : ZMod p) := mul_left_cancel₀ hl_nz hz
  rw [ZMod.natCast_eq_natCast_iff] at hbj
  exact hbj.eq_of_lt_of_lt (b j₁).isLt (b j₂).isLt

/-- The zero-modulus Schur monomial count `m_{A, B}` (`lines 598–602`): the sum of coefficients
`c_μ` of `s_A(x₁, …, x_k) = ∑_μ c_μ x^μ` over monomials `μ` satisfying `p ∣ ∑ j, μ_j * b_j`. -/
noncomputable def schurZeroModCount (p : ℕ) {k : ℕ} (a : Fin k ↪o Fin p) (b : Fin k → Fin p) :
    ℕ :=
  ∑ μ ∈ (schurOfOrderEmb ℕ a).support,
    if p ∣ ∑ j : Fin k, μ j * (b j : ℕ) then (schurOfOrderEmb ℕ a).coeff μ else 0

/-- Definitional expansion of `Papers.arxiv_2506_02947.schurZeroModCount`. -/
theorem schurZeroModCount_def (p : ℕ) {k : ℕ} (a : Fin k ↪o Fin p) (b : Fin k → Fin p) :
    schurZeroModCount p a b =
      ∑ μ ∈ (schurOfOrderEmb ℕ a).support,
        if p ∣ ∑ j : Fin k, μ j * (b j : ℕ) then (schurOfOrderEmb ℕ a).coeff μ else 0 :=
  (rfl)

/-- Permutation invariance of `schurZeroModCount` (`\label{remarkProof}`, `line 671`): permuting the
column tuple `b` does not change `m_{A, B}` because `schurOfOrderEmb ℕ a` is symmetric. -/
theorem schurZeroModCount_comp_perm (p : ℕ) {k : ℕ} (a : Fin k ↪o Fin p) (b : Fin k → Fin p)
    (σ : Equiv.Perm (Fin k)) :
    schurZeroModCount p a (b ∘ σ) = schurZeroModCount p a b := by
  classical
  rw [schurZeroModCount_def, schurZeroModCount_def]
  have hsym : MvPolynomial.rename σ (schurOfOrderEmb ℕ a) = schurOfOrderEmb ℕ a :=
    schurOfOrderEmb_isSymmetric ℕ a σ
  have hcoeff : ∀ μ : Fin k →₀ ℕ,
      (schurOfOrderEmb ℕ a).coeff (Finsupp.mapDomain σ μ) =
        (schurOfOrderEmb ℕ a).coeff μ := by
    intro μ
    conv_lhs => rw [← hsym]
    rw [MvPolynomial.coeff_rename_mapDomain σ σ.injective]
  have hsupp : ∀ μ : Fin k →₀ ℕ,
      μ ∈ (schurOfOrderEmb ℕ a).support ↔
        Finsupp.mapDomain σ μ ∈ (schurOfOrderEmb ℕ a).support := by
    intro μ
    simp only [MvPolynomial.mem_support_iff, hcoeff μ]
  refine Finset.sum_nbij' (fun μ ↦ Finsupp.mapDomain σ μ)
    (fun ν ↦ Finsupp.mapDomain σ.symm ν) ?_ ?_ ?_ ?_ ?_
  · intro μ hμ
    exact (hsupp μ).mp hμ
  · intro ν hν
    have hinv : Finsupp.mapDomain σ (Finsupp.mapDomain σ.symm ν) = ν := by
      rw [← Finsupp.mapDomain_comp]
      simp
    rw [hsupp, hinv]
    exact hν
  · intro μ _
    rw [← Finsupp.mapDomain_comp]
    simp
  · intro ν _
    rw [← Finsupp.mapDomain_comp]
    simp
  · intro μ _
    have hsum : ∑ j : Fin k, (Finsupp.mapDomain σ μ) j * (b j : ℕ) =
        ∑ j : Fin k, μ j * ((b ∘ σ) j : ℕ) := by
      rw [← Equiv.sum_comp σ (fun j ↦ (Finsupp.mapDomain σ μ) j * (b j : ℕ))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finsupp.mapDomain_apply_of_injective σ.injective]
      rfl
    rw [hsum, hcoeff μ]

/-- Scaling invariance of `schurZeroModCount`: for a prime `p` and `¬ p ∣ l`,
`schurZeroModCount p a (scaleFin p l b) = schurZeroModCount p a b`. -/
theorem schurZeroModCount_scaleFin {p : ℕ} (hp : p.Prime) {l : ℕ} (hl : ¬ p ∣ l)
    {k : ℕ} (a : Fin k ↪o Fin p) (b : Fin k → Fin p) :
    schurZeroModCount p a (scaleFin p l b) = schurZeroModCount p a b := by
  rw [schurZeroModCount_def, schurZeroModCount_def]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hdvd_iff : p ∣ ∑ j : Fin k, μ j * (scaleFin p l b j : ℕ) ↔
      p ∣ ∑ j : Fin k, μ j * (b j : ℕ) := by
    have : Fact p.Prime := ⟨hp⟩
    rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_sum, Nat.cast_mul, scaleFin_apply, ZMod.natCast_mod]
    have hmul : (∑ x : Fin k, (μ x : ZMod p) * ((l : ZMod p) * ((b x : ℕ) : ZMod p))) =
        (l : ZMod p) * ∑ x : Fin k, (μ x : ZMod p) * ((b x : ℕ) : ZMod p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hmul, mul_eq_zero]
    have hl_nz : (l : ZMod p) ≠ 0 := fun h0 ↦ hl ((ZMod.natCast_eq_zero_iff l p).mp h0)
    simp [hl_nz]
  simp only [hdvd_iff]

end ModularScaling

end Papers.arxiv_2506_02947
