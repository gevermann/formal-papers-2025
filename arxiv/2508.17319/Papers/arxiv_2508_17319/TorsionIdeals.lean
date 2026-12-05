module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. A. Kurdachenko, O. O. Pypka, M. M.
   Semko, "Leibniz rings: some basic and structural results", arXiv:2508.17319,
   https://arxiv.org/abs/2508.17319v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17319.Basic
public import PaperLib.GroupTheory.Torsion.PrimaryDecomposition
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.GroupTheory.Torsion

/-!
# Torsion Subgroups, Primary Components, and Multiple Ideals for Leibniz Rings

This module formalizes Propositions 7 and 13 and Corollaries 8-12 from Section 1 of Kurdachenko,
Pypka, and Semko (`arXiv:2508.17319v1`, `LRings.tex`, lines 304-352) on canonical `Mathlib`,
`PaperLib`, and `Papers.arxiv_2508_17319.Basic` carriers.

## Main declarations

- `mem_torsionBy_nat_iff`, `prop7_isIdeal_torsionBy`: Proposition 7, showing
  `Λ_n(L) = AddSubgroup.torsionBy L (n : ℤ)` is an ideal of `L`.
- `omegaSubgroup`, `cor8_isIdeal_omegaSubgroup`, `cor8_isIdeal_omegaSubgroup_map`: Corollary 8,
  showing `Ω_n(P)` is an ideal of `L`.
- `isAddPGroup_primaryComponent`, `le_primaryComponent_of_isAddPGroup`,
  `cor9_isIdeal_primaryComponent`: Corollary 9, showing the maximal `p`-subgroup
  `AddCommGroup.primaryComponent L p` is an ideal of `L`.
- `cor10_isIdeal_piSubgroup`: Corollary 10, showing `piSubgroup π L` is an ideal
  of `L`.
- `cor11_isIdeal_torsion`: Corollary 11, showing `AddCommGroup.torsion L` is an
  ideal of `L`.
- `primeSpectrum`, `cor12_primary_internal_directSum`, `cor12_primary_bracket_eq_bot`,
  `torsionEquivPrimaryDirectSum`, `cor12_torsion_primary_ideals`: Corollary 12,
  establishing the primary internal direct-sum decomposition of `AddCommGroup.torsion L` into
  pairwise-orthogonal primary ideals.
- `nsmulSubgroup`, `mem_nsmulSubgroup_iff`, `nsmulSubgroup_eq_closure`,
  `prop13_isIdeal_nsmulSubgroup`: Proposition 13, showing `nL` is an ideal of `L`.

## Source correspondence

- `\label{P7}` (`LRings.tex:304-316`): `mem_torsionBy_nat_iff`, `prop7_isIdeal_torsionBy`.
- `\label{C8}` (`LRings.tex:306-307,318-320`): `omegaSubgroup`, `mem_omegaSubgroup_iff`,
  `omegaSubgroup_eq_torsionBy`, `map_torsionBy_primaryComponent_eq_omegaSubgroup`,
  `cor8_isIdeal_omegaSubgroup`, `cor8_isIdeal_omegaSubgroup_map`.
- `\label{C9}` (`LRings.tex:322-324`): `isAddPGroup_primaryComponent`,
  `le_primaryComponent_of_isAddPGroup`, `primaryComponent_eq_piSubgroup_singleton`,
  `cor9_isIdeal_primaryComponent`.
- `\label{C10}` (`LRings.tex:326-328`): `cor10_isIdeal_piSubgroup`.
- `\label{C11}` (`LRings.tex:330-332`): `torsion_eq_piSubgroup_univ`, `cor11_isIdeal_torsion`.
- `\label{C12}` (`LRings.tex:334-340`): `primeSpectrum`, `cor12_primary_internal_directSum`,
  `cor12_primary_bracket_eq_bot`, `torsionEquivPrimaryDirectSum`,
  `cor12_torsion_primary_ideals`.
- `\label{P13}` (`LRings.tex:342-352`): `nsmulSubgroup`, `mem_nsmulSubgroup_iff`,
  `nsmulSubgroup_eq_closure`, `prop13_isIdeal_nsmulSubgroup`.

## Formalization Notes

None in this module (note the minor typo `\Lambda_n(A)` for `\Lambda_n(L)` in the proof of
Proposition 7 in `LRings.tex`).
-/

public section

namespace Papers.arxiv_2508_17319

open scoped DirectSum

universe u

/-! ### Proposition 7 and Corollary 8: `Λ_n(L)` and `Ω_n(P)` -/

section TorsionByAndOmega

/-- Membership in the `n`-torsion subgroup `Λ_n(A) = AddSubgroup.torsionBy A (n : ℤ)` in terms
of natural-number scalar multiplication. -/
theorem mem_torsionBy_nat_iff {A : Type u} [AddCommGroup A] {n : ℕ} {a : A} :
    a ∈ AddSubgroup.torsionBy A (n : ℤ) ↔ n • a = 0 :=
  AddSubgroup.torsionBy.nsmul_iff

/-- **Proposition 7**: For every `n : ℕ` (in particular every positive integer),
`Λ_n(L) = AddSubgroup.torsionBy L (n : ℤ)` is an ideal of `L`. -/
theorem prop7_isIdeal_torsionBy (L : Type u) [LeftLeibnizRing L] (n : ℕ) :
    IsIdeal (AddSubgroup.torsionBy L (n : ℤ)) := by
  rw [isIdeal_iff_forall]
  intro x a ha
  have hna : n • a = 0 := mem_torsionBy_nat_iff.mp ha
  rw [mem_torsionBy_nat_iff, mem_torsionBy_nat_iff]
  exact ⟨by rw [← LeftLeibnizRing.lie_nsmul, hna, LeftLeibnizRing.lie_zero],
    by rw [← LeftLeibnizRing.nsmul_lie, hna, LeftLeibnizRing.zero_lie]⟩

/-- The subgroup `Ω_n(P) = {a ∈ P | p^n • a = 0}` inside the additive `p`-primary component
`P = AddCommGroup.primaryComponent L p`, viewed as an additive subgroup of `L`. -/
def omegaSubgroup (L : Type u) [AddCommGroup L] (p n : ℕ) : AddSubgroup L :=
  AddCommGroup.primaryComponent L p ⊓ AddSubgroup.torsionBy L ((p ^ n : ℕ) : ℤ)

/-- Definitional formula for `omegaSubgroup`. -/
theorem omegaSubgroup_def (L : Type u) [AddCommGroup L] (p n : ℕ) :
    omegaSubgroup L p n =
      AddCommGroup.primaryComponent L p ⊓ AddSubgroup.torsionBy L ((p ^ n : ℕ) : ℤ) := by
  rfl

/-- Membership characterization for `omegaSubgroup`. -/
@[simp]
theorem mem_omegaSubgroup_iff {L : Type u} [AddCommGroup L] {p n : ℕ} {a : L} :
    a ∈ omegaSubgroup L p n ↔ a ∈ AddCommGroup.primaryComponent L p ∧ (p ^ n) • a = 0 := by
  rw [omegaSubgroup_def, AddSubgroup.mem_inf, mem_torsionBy_nat_iff]

/-- Every element killed by `p ^ n` lies in `AddCommGroup.primaryComponent L p`, so
`omegaSubgroup L p n = AddSubgroup.torsionBy L ((p ^ n : ℕ) : ℤ)`. -/
theorem omegaSubgroup_eq_torsionBy (L : Type u) [AddCommGroup L] (p n : ℕ) :
    omegaSubgroup L p n = AddSubgroup.torsionBy L ((p ^ n : ℕ) : ℤ) := by
  ext a
  rw [mem_omegaSubgroup_iff, mem_torsionBy_nat_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨AddCommGroup.mem_primaryComponent.mpr ⟨n, h⟩, h⟩⟩

/-- Mapping `AddSubgroup.torsionBy P ((p ^ n : ℕ) : ℤ)` from `P = AddCommGroup.primaryComponent L p`
into `L` yields `omegaSubgroup L p n`. -/
theorem map_torsionBy_primaryComponent_eq_omegaSubgroup (L : Type u) [AddCommGroup L] (p n : ℕ) :
    (AddSubgroup.torsionBy (AddCommGroup.primaryComponent L p) ((p ^ n : ℕ) : ℤ)).map
      (AddCommGroup.primaryComponent L p).subtype = omegaSubgroup L p n := by
  ext a
  rw [AddSubgroup.mem_map, mem_omegaSubgroup_iff]
  constructor
  · rintro ⟨⟨b, hb⟩, hbn, rfl⟩
    exact ⟨hb, by simpa using congrArg Subtype.val (mem_torsionBy_nat_iff.mp hbn)⟩
  · rintro ⟨ha, hna⟩
    exact ⟨⟨a, ha⟩, mem_torsionBy_nat_iff.mpr (Subtype.ext (by simpa using hna)), rfl⟩

/-- **Corollary 8**: For `P = AddCommGroup.primaryComponent L p`, the subgroup
`Ω_n(P) = omegaSubgroup L p n` is an ideal of `L`. -/
theorem cor8_isIdeal_omegaSubgroup (L : Type u) [LeftLeibnizRing L] (p n : ℕ) :
    IsIdeal (omegaSubgroup L p n) := by
  rw [omegaSubgroup_eq_torsionBy]
  exact prop7_isIdeal_torsionBy L (p ^ n)

/-- **Corollary 8 (`\label{C8}`, subtype map form)**: The image of `Ω_n(P)` from
`P = AddCommGroup.primaryComponent L p` into `L` is an ideal of `L`. -/
theorem cor8_isIdeal_omegaSubgroup_map (L : Type u) [LeftLeibnizRing L] (p n : ℕ) :
    IsIdeal ((AddSubgroup.torsionBy (AddCommGroup.primaryComponent L p) ((p ^ n : ℕ) : ℤ)).map
      (AddCommGroup.primaryComponent L p).subtype) := by
  rw [map_torsionBy_primaryComponent_eq_omegaSubgroup]
  exact cor8_isIdeal_omegaSubgroup L p n

end TorsionByAndOmega

/-! ### Corollaries 9, 10, and 11: primary, `π`-, and periodic ideals -/

section PrimaryPiAndTorsion

/-- The `p`-primary component `AddCommGroup.primaryComponent A p` is an additive `p`-group. -/
theorem isAddPGroup_primaryComponent (A : Type u) [AddCommGroup A] (p : ℕ) :
    IsAddPGroup p (AddCommGroup.primaryComponent A p) := by
  intro ⟨a, k, hk⟩
  exact ⟨k, Subtype.ext (by simpa using hk)⟩

/-- `AddCommGroup.primaryComponent A p` is the maximal additive `p`-subgroup of `A`: every
additive `p`-subgroup `H ≤ A` satisfies `H ≤ AddCommGroup.primaryComponent A p`. -/
theorem le_primaryComponent_of_isAddPGroup {A : Type u} [AddCommGroup A] {p : ℕ}
    {H : AddSubgroup A} (hH : IsAddPGroup p H) : H ≤ AddCommGroup.primaryComponent A p := by
  intro a ha
  obtain ⟨k, hk⟩ := hH ⟨a, ha⟩
  exact AddCommGroup.mem_primaryComponent.mpr ⟨k, by simpa using congrArg Subtype.val hk⟩

/-- For a prime `p`, the `p`-primary component equals the maximal `{p}`-subgroup `piSubgroup {p} A`.
-/
theorem primaryComponent_eq_piSubgroup_singleton {A : Type u} [AddCommGroup A] {p : ℕ}
    (hp : p.Prime) : AddCommGroup.primaryComponent A p = piSubgroup {p} A := by
  refine le_antisymm ?_ ?_
  · intro a ha
    obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp ha
    have hfin : IsOfFinAddOrder a :=
      isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p ^ k, pow_pos hp.pos k, hk⟩
    have hdvd : addOrderOf a ∣ p ^ k := addOrderOf_dvd_of_nsmul_eq_zero hk
    refine mem_piSubgroup_iff.mpr ⟨hfin, fun q hq hqa ↦ ?_⟩
    exact Set.mem_singleton_iff.mpr
      ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow (hqa.trans hdvd)))
  · intro a ha
    obtain ⟨hfin, hprimes⟩ := mem_piSubgroup_iff.mp ha
    have hsub : (addOrderOf a).primeFactors ⊆ p.primeFactors := by
      intro q hq
      rw [Nat.mem_primeFactors] at hq
      have hqp : q = p := Set.mem_singleton_iff.mp (hprimes q hq.1 hq.2.1)
      rw [hqp]
      exact Nat.mem_primeFactors.mpr ⟨hp, dvd_rfl, hp.ne_zero⟩
    obtain ⟨k, hk⟩ := (Nat.exists_dvd_pow_iff hfin.addOrderOf_pos.ne' hp.ne_zero).mpr hsub
    exact AddCommGroup.mem_primaryComponent.mpr ⟨k, addOrderOf_dvd_iff_nsmul_eq_zero.mp hk⟩

/-- **Corollary 9**: For any `p : ℕ` (in particular every prime `p`), the maximal
`p`-subgroup `AddCommGroup.primaryComponent L p` is an ideal of `L`. -/
theorem cor9_isIdeal_primaryComponent (L : Type u) [LeftLeibnizRing L] (p : ℕ) :
    IsIdeal (AddCommGroup.primaryComponent L p) := by
  rw [isIdeal_iff_forall]
  intro x a ha
  obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp ha
  have hideal := isIdeal_iff_forall.mp (prop7_isIdeal_torsionBy L (p ^ k)) x a
    (mem_torsionBy_nat_iff.mpr hk)
  exact ⟨AddCommGroup.mem_primaryComponent.mpr ⟨k, mem_torsionBy_nat_iff.mp hideal.1⟩,
    AddCommGroup.mem_primaryComponent.mpr ⟨k, mem_torsionBy_nat_iff.mp hideal.2⟩⟩

/-- **Corollary 10**: For any set of primes (or naturals) `π`, the maximal
`π`-subgroup `piSubgroup π L` is an ideal of `L` (the maximal `π`-ideal of `L`). -/
theorem cor10_isIdeal_piSubgroup (L : Type u) [LeftLeibnizRing L] (π : Set ℕ) :
    IsIdeal (piSubgroup π L) := by
  rw [isIdeal_iff_forall]
  intro x a ha
  obtain ⟨hfin, hprimes⟩ := mem_piSubgroup_iff.mp ha
  have hideal := isIdeal_iff_forall.mp (prop7_isIdeal_torsionBy L (addOrderOf a)) x a
    (mem_torsionBy_nat_iff.mpr (addOrderOf_nsmul_eq_zero a))
  have hx_nsmul : addOrderOf a • ⁅x, a⁆ = 0 := mem_torsionBy_nat_iff.mp hideal.1
  have ha_nsmul : addOrderOf a • ⁅a, x⁆ = 0 := mem_torsionBy_nat_iff.mp hideal.2
  have hx_dvd : addOrderOf ⁅x, a⁆ ∣ addOrderOf a := addOrderOf_dvd_of_nsmul_eq_zero hx_nsmul
  have ha_dvd : addOrderOf ⁅a, x⁆ ∣ addOrderOf a := addOrderOf_dvd_of_nsmul_eq_zero ha_nsmul
  refine ⟨mem_piSubgroup_iff.mpr ⟨?_, fun q hq hqd ↦ hprimes q hq (hqd.trans hx_dvd)⟩,
    mem_piSubgroup_iff.mpr ⟨?_, fun q hq hqd ↦ hprimes q hq (hqd.trans ha_dvd)⟩⟩
  · exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨addOrderOf a, hfin.addOrderOf_pos, hx_nsmul⟩
  · exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨addOrderOf a, hfin.addOrderOf_pos, ha_nsmul⟩

/-- The periodic part `AddCommGroup.torsion A` equals `piSubgroup Set.univ A`. -/
theorem torsion_eq_piSubgroup_univ (A : Type u) [AddCommGroup A] :
    AddCommGroup.torsion A = piSubgroup Set.univ A := by
  ext a
  simp [AddCommGroup.mem_torsion, mem_piSubgroup_iff]

/-- **Corollary 11**: The periodic part `AddCommGroup.torsion L` of the additive
group of a Leibniz ring `L` is an ideal of `L`. -/
theorem cor11_isIdeal_torsion (L : Type u) [LeftLeibnizRing L] :
    IsIdeal (AddCommGroup.torsion L) := by
  rw [torsion_eq_piSubgroup_univ]
  exact cor10_isIdeal_piSubgroup L Set.univ

end PrimaryPiAndTorsion

/-! ### Corollary 12: primary decomposition of the periodic ideal -/

section PrimaryDecomposition

/-- The prime spectrum `Π(L)` of primes `p` with nontrivial `p`-primary component
`AddCommGroup.primaryComponent L p ≠ ⊥`. -/
abbrev primeSpectrum (L : Type u) [AddCommGroup L] : Type :=
  {p : ℕ // p.Prime ∧ AddCommGroup.primaryComponent L p ≠ ⊥}

/-- For every prime `p`, the `p`-primary component lies in the periodic part
`AddCommGroup.torsion A`. -/
theorem primaryComponent_le_torsion (A : Type u) [AddCommGroup A] {p : ℕ} (hp : p.Prime) :
    AddCommGroup.primaryComponent A p ≤ AddCommGroup.torsion A := by
  intro a ha
  obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp ha
  exact (AddCommGroup.mem_torsion a).mpr
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p ^ k, pow_pos hp.pos k, hk⟩)

/-- For distinct primes `p ≠ q`, the `p`- and `q`-primary components are disjoint. -/
theorem primaryComponent_disjoint (A : Type u) [AddCommGroup A] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Disjoint (AddCommGroup.primaryComponent A p) (AddCommGroup.primaryComponent A q) := by
  rw [AddSubgroup.disjoint_def]
  intro a hap haq
  obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp hap
  obtain ⟨m, hm⟩ := AddCommGroup.mem_primaryComponent.mp haq
  have hcop : Nat.Coprime (p ^ k) (q ^ m) := ((Nat.coprime_primes hp hq).mpr hne).pow k m
  exact AddSubgroup.mem_bot.mp
    (AddSubgroup.mem_of_nsmul_mem_of_coprime (H := ⊥) (AddSubgroup.mem_bot.mpr hk)
      (AddSubgroup.mem_bot.mpr hm) hcop)

private noncomputable def primaryToPrimesHom (L : Type u) [AddCommGroup L]
    (p : primeSpectrum L) :
    AddCommGroup.primaryComponent L p.1 →+
      ⨁ q : Nat.Primes, AddCommGroup.primaryComponent L q.1 :=
  DirectSum.of (fun q : Nat.Primes ↦ AddCommGroup.primaryComponent L q.1)
    (⟨p.1, p.2.1⟩ : Nat.Primes)

private noncomputable def primaryDirectSumToPrimes (L : Type u) [AddCommGroup L] :
    (⨁ p : primeSpectrum L, AddCommGroup.primaryComponent L p.1) →+
      (⨁ p : Nat.Primes, AddCommGroup.primaryComponent L p.1) :=
  DirectSum.toAddMonoid (primaryToPrimesHom L)

private lemma primaryDirectSumToPrimes_of (L : Type u) [AddCommGroup L]
    (p : primeSpectrum L) (x : AddCommGroup.primaryComponent L p.1) :
    primaryDirectSumToPrimes L
      (DirectSum.of (fun q : primeSpectrum L ↦ AddCommGroup.primaryComponent L q.1) p x) =
      DirectSum.of (fun q : Nat.Primes ↦ AddCommGroup.primaryComponent L q.1)
        (⟨p.1, p.2.1⟩ : Nat.Primes) x :=
  DirectSum.toAddMonoid_of (primaryToPrimesHom L) p x

private noncomputable def primesToPrimaryHom (L : Type u) [AddCommGroup L] (q : Nat.Primes) :
    AddCommGroup.primaryComponent L q.1 →+
      ⨁ p : primeSpectrum L, AddCommGroup.primaryComponent L p.1 :=
  @dite _ (AddCommGroup.primaryComponent L q.1 ≠ ⊥) (Classical.propDecidable _)
    (fun hq ↦ DirectSum.of (fun p : primeSpectrum L ↦ AddCommGroup.primaryComponent L p.1)
      ⟨q.1, q.2, hq⟩)
    (fun _ ↦ 0)

private lemma primesToPrimaryHom_of_ne_bot (L : Type u) [AddCommGroup L]
    (q : Nat.Primes) (hq : AddCommGroup.primaryComponent L q.1 ≠ ⊥) :
    primesToPrimaryHom L q =
      DirectSum.of (fun p : primeSpectrum L ↦ AddCommGroup.primaryComponent L p.1)
        ⟨q.1, q.2, hq⟩ := by
  dsimp only [primesToPrimaryHom]
  split_ifs
  rfl

private lemma primesToPrimaryHom_of_eq_bot (L : Type u) [AddCommGroup L]
    (q : Nat.Primes) (hq : ¬ AddCommGroup.primaryComponent L q.1 ≠ ⊥) :
    primesToPrimaryHom L q = 0 := by
  dsimp only [primesToPrimaryHom]
  split_ifs
  rfl

private noncomputable def primesToPrimaryDirectSum (L : Type u) [AddCommGroup L] :
    (⨁ p : Nat.Primes, AddCommGroup.primaryComponent L p.1) →+
      (⨁ p : primeSpectrum L, AddCommGroup.primaryComponent L p.1) :=
  DirectSum.toAddMonoid (primesToPrimaryHom L)

private lemma primesToPrimaryDirectSum_of (L : Type u) [AddCommGroup L]
    (q : Nat.Primes) (x : AddCommGroup.primaryComponent L q.1) :
    primesToPrimaryDirectSum L
      (DirectSum.of (fun r : Nat.Primes ↦ AddCommGroup.primaryComponent L r.1) q x) =
      primesToPrimaryHom L q x :=
  DirectSum.toAddMonoid_of (primesToPrimaryHom L) q x

/-- Canonical isomorphism between the primary direct sum over `primeSpectrum L` and the full
primary direct sum over `Nat.Primes`. -/
noncomputable def primaryDirectSumEquivPrimes (L : Type u) [AddCommGroup L] :
    (⨁ p : primeSpectrum L, AddCommGroup.primaryComponent L p.1) ≃+
      (⨁ p : Nat.Primes, AddCommGroup.primaryComponent L p.1) where
  toFun := primaryDirectSumToPrimes L
  invFun := primesToPrimaryDirectSum L
  left_inv x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of p x =>
      rcases p with ⟨p, hp, hne⟩
      refine (congrArg (primesToPrimaryDirectSum L)
        (primaryDirectSumToPrimes_of L ⟨p, hp, hne⟩ x)).trans ?_
      refine (primesToPrimaryDirectSum_of L ⟨p, hp⟩ x).trans ?_
      exact congrArg (fun f ↦ f x) (primesToPrimaryHom_of_ne_bot L ⟨p, hp⟩ hne)
    | add x y ihx ihy => simp only [map_add, ihx, ihy]
  right_inv y := by
    induction y using DirectSum.induction_on with
    | zero => simp
    | of q x =>
      rcases q with ⟨q, hq_prime⟩
      refine (congrArg (primaryDirectSumToPrimes L)
        (primesToPrimaryDirectSum_of L ⟨q, hq_prime⟩ x)).trans ?_
      by_cases hq : AddCommGroup.primaryComponent L q ≠ ⊥
      · have hd := primesToPrimaryHom_of_ne_bot L ⟨q, hq_prime⟩ hq
        exact (congrArg (fun f ↦ primaryDirectSumToPrimes L (f x)) hd).trans
          (primaryDirectSumToPrimes_of L ⟨q, hq_prime, hq⟩ x)
      · have hd := primesToPrimaryHom_of_eq_bot L ⟨q, hq_prime⟩ hq
        have hbot : AddCommGroup.primaryComponent L q = ⊥ := not_ne_iff.mp hq
        have hx0 : x = 0 := Subtype.ext (AddSubgroup.mem_bot.mp (hbot ▸ x.2))
        have hzero : primaryDirectSumToPrimes L (primesToPrimaryHom L ⟨q, hq_prime⟩ x) = 0 := by
          rw [hd, AddMonoidHom.zero_apply, map_zero]
        have hzero' : DirectSum.of (fun p : Nat.Primes ↦ AddCommGroup.primaryComponent L p.1)
            ⟨q, hq_prime⟩ x = 0 :=
          (congrArg (DirectSum.of (fun p : Nat.Primes ↦ AddCommGroup.primaryComponent L p.1)
            ⟨q, hq_prime⟩) hx0).trans (map_zero _)
        exact hzero.trans hzero'.symm
    | add x y ihx ihy => simp only [map_add, ihx, ihy]
  map_add' := map_add _

private lemma primaryDirectSumEquivPrimes_of (L : Type u) [AddCommGroup L]
    (p : primeSpectrum L) (x : AddCommGroup.primaryComponent L p.1) :
    primaryDirectSumEquivPrimes L
      (DirectSum.of (fun q : primeSpectrum L ↦ AddCommGroup.primaryComponent L q.1) p x) =
      DirectSum.of (fun q : Nat.Primes ↦ AddCommGroup.primaryComponent L q.1)
        (⟨p.1, p.2.1⟩ : Nat.Primes) x :=
  primaryDirectSumToPrimes_of L p x

private noncomputable def directSumAddSubgroupOfEquiv (L : Type u) [AddCommGroup L] :
    (⨁ p : primeSpectrum L,
      (AddCommGroup.primaryComponent L p.1).addSubgroupOf (AddCommGroup.torsion L)) ≃+
      (⨁ p : primeSpectrum L, AddCommGroup.primaryComponent L p.1) where
  toFun := DirectSum.toAddMonoid fun p : primeSpectrum L ↦
    (DirectSum.of (fun q : primeSpectrum L ↦ AddCommGroup.primaryComponent L q.1) p).comp
      (AddSubgroup.addSubgroupOfEquivOfLe
        (primaryComponent_le_torsion L p.2.1)).toAddMonoidHom
  invFun := DirectSum.toAddMonoid fun p : primeSpectrum L ↦
    (DirectSum.of (fun q : primeSpectrum L ↦
        (AddCommGroup.primaryComponent L q.1).addSubgroupOf (AddCommGroup.torsion L)) p).comp
      (AddSubgroup.addSubgroupOfEquivOfLe
        (primaryComponent_le_torsion L p.2.1)).symm.toAddMonoidHom
  left_inv x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of p x => simp
    | add x y ihx ihy => simp only [map_add, ihx, ihy]
  right_inv y := by
    induction y using DirectSum.induction_on with
    | zero => simp
    | of p y => simp
    | add x y ihx ihy => simp only [map_add, ihx, ihy]
  map_add' := map_add _

private lemma directSumAddSubgroupOfEquiv_of (L : Type u) [AddCommGroup L]
    (p : primeSpectrum L)
    (x : (AddCommGroup.primaryComponent L p.1).addSubgroupOf (AddCommGroup.torsion L)) :
    directSumAddSubgroupOfEquiv L
      (DirectSum.of (fun q : primeSpectrum L ↦
        (AddCommGroup.primaryComponent L q.1).addSubgroupOf (AddCommGroup.torsion L)) p x) =
      DirectSum.of (fun q : primeSpectrum L ↦ AddCommGroup.primaryComponent L q.1)
        p ⟨x.1.1, x.2⟩ := by
  change (DirectSum.toAddMonoid fun r : primeSpectrum L ↦
    (DirectSum.of (fun q : primeSpectrum L ↦ AddCommGroup.primaryComponent L q.1) r).comp
      (AddSubgroup.addSubgroupOfEquivOfLe
        (primaryComponent_le_torsion L r.2.1)).toAddMonoidHom)
      (DirectSum.of (fun q : primeSpectrum L ↦
        (AddCommGroup.primaryComponent L q.1).addSubgroupOf (AddCommGroup.torsion L)) p x) = _
  rw [DirectSum.toAddMonoid_of]
  rfl

/-- **Corollary 12 (`\label{C12}`, internal direct sum)**: The periodic part
`AddCommGroup.torsion L` is the internal direct sum of its nontrivial `p`-primary ideals
`AddCommGroup.primaryComponent L p` over `p ∈ primeSpectrum L`. -/
theorem cor12_primary_internal_directSum (L : Type u) [AddCommGroup L] :
    DirectSum.IsInternal (fun p : primeSpectrum L ↦
      (AddCommGroup.primaryComponent L p.1).addSubgroupOf (AddCommGroup.torsion L)) := by
  let S : primeSpectrum L → AddSubgroup (AddCommGroup.torsion L) := fun p ↦
    (AddCommGroup.primaryComponent L p.1).addSubgroupOf (AddCommGroup.torsion L)
  let e : (⨁ p : primeSpectrum L, S p) ≃+ AddCommGroup.torsion L :=
    (directSumAddSubgroupOfEquiv L).trans
      ((primaryDirectSumEquivPrimes L).trans (AddCommGroup.primaryDirectSumEquivTorsion L))
  have heq : DirectSum.coeAddMonoidHom S = e.toAddMonoidHom := by
    refine DirectSum.addHom_ext fun p x ↦ ?_
    rw [DirectSum.coeAddMonoidHom_of]
    refine Subtype.ext ?_
    change (x : AddCommGroup.torsion L).1 =
      (AddCommGroup.primaryDirectSumEquivTorsion L
        (primaryDirectSumEquivPrimes L
          (directSumAddSubgroupOfEquiv L (DirectSum.of (fun q ↦ S q) p x))) : L)
    rw [directSumAddSubgroupOfEquiv_of, primaryDirectSumEquivPrimes_of]
    symm
    exact (AddCommGroup.coe_primaryDirectSumEquivTorsion_apply _).trans
      (AddCommGroup.primaryDirectSumToAddCommGroup_of (⟨p.1, p.2.1⟩ : Nat.Primes) ⟨x.1.1, x.2⟩)
  change Function.Bijective (DirectSum.coeAddMonoidHom S)
  rw [heq]
  exact e.bijective

/-- **Corollary 12 (`\label{C12}`, orthogonality of distinct primary ideals)**: For distinct primes
`p ≠ q`, the bracket `[S_p, S_q]` vanishes. -/
theorem cor12_primary_bracket_eq_bot (L : Type u) [LeftLeibnizRing L] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    subgroupBracket (AddCommGroup.primaryComponent L p)
      (AddCommGroup.primaryComponent L q) = ⊥ := by
  rw [eq_bot_iff, subgroupBracket_le_iff]
  intro a ha b hb
  have hmem_p : ⁅a, b⁆ ∈ AddCommGroup.primaryComponent L p :=
    (cor9_isIdeal_primaryComponent L p).lie_mem_right ha b
  have hmem_q : ⁅a, b⁆ ∈ AddCommGroup.primaryComponent L q :=
    (cor9_isIdeal_primaryComponent L q).lie_mem_left a hb
  exact AddSubgroup.mem_bot.mpr
    (AddSubgroup.disjoint_def.mp (primaryComponent_disjoint L hp hq hne) hmem_p hmem_q)

/-- Canonical additive isomorphism between `AddCommGroup.torsion L` and the primary direct sum
`⨁ p : primeSpectrum L, AddCommGroup.primaryComponent L p.1`. -/
noncomputable def torsionEquivPrimaryDirectSum (L : Type u) [AddCommGroup L] :
    AddCommGroup.torsion L ≃+
      ⨁ p : primeSpectrum L, AddCommGroup.primaryComponent L p.1 :=
  ((primaryDirectSumEquivPrimes L).trans (AddCommGroup.primaryDirectSumEquivTorsion L)).symm

/-- Definitional formula for `torsionEquivPrimaryDirectSum`. -/
theorem torsionEquivPrimaryDirectSum_def (L : Type u) [AddCommGroup L] :
    torsionEquivPrimaryDirectSum L =
      ((primaryDirectSumEquivPrimes L).trans
        (AddCommGroup.primaryDirectSumEquivTorsion L)).symm := by
  rfl

/-- Evaluating the inverse of `torsionEquivPrimaryDirectSum L` on a single primary summand. -/
@[simp]
theorem coe_torsionEquivPrimaryDirectSum_symm_of (L : Type u) [AddCommGroup L]
    (p : primeSpectrum L) (x : AddCommGroup.primaryComponent L p.1) :
    ((torsionEquivPrimaryDirectSum L).symm
      (DirectSum.of (fun q : primeSpectrum L ↦ AddCommGroup.primaryComponent L q.1) p x) : L) =
      x.1 := by
  rw [torsionEquivPrimaryDirectSum_def]
  simp only [AddEquiv.symm_symm, AddEquiv.trans_apply]
  rw [primaryDirectSumEquivPrimes_of]
  exact (AddCommGroup.coe_primaryDirectSumEquivTorsion_apply _).trans
    (AddCommGroup.primaryDirectSumToAddCommGroup_of (⟨p.1, p.2.1⟩ : Nat.Primes) x)

/-- **Corollary 12**: Every `p`-primary component
`AddCommGroup.primaryComponent L p` is an ideal of `L`, and the periodic ideal
`AddCommGroup.torsion L` is isomorphic to
`⨁ p : primeSpectrum L, AddCommGroup.primaryComponent L p.1`. -/
theorem cor12_torsion_primary_ideals (L : Type u) [LeftLeibnizRing L] :
    (∀ p : ℕ, IsIdeal (AddCommGroup.primaryComponent L p)) ∧
      Nonempty (AddCommGroup.torsion L ≃+
        ⨁ p : primeSpectrum L, AddCommGroup.primaryComponent L p.1) :=
  ⟨cor9_isIdeal_primaryComponent L, ⟨torsionEquivPrimaryDirectSum L⟩⟩

end PrimaryDecomposition

/-! ### Proposition 13: the ideal `nL` -/

section NsmulIdeal

/-- The additive subgroup `nL = {n • a | a ∈ L}` of `n`-multiples in `L`, realized as the range
of `nsmulAddMonoidHom n`. -/
def nsmulSubgroup (L : Type u) [AddCommGroup L] (n : ℕ) : AddSubgroup L :=
  (nsmulAddMonoidHom n : L →+ L).range

/-- Definitional formula for `nsmulSubgroup`. -/
theorem nsmulSubgroup_def (L : Type u) [AddCommGroup L] (n : ℕ) :
    nsmulSubgroup L n = (nsmulAddMonoidHom n : L →+ L).range := by
  rfl

/-- Membership characterization for `nsmulSubgroup`. -/
@[simp]
theorem mem_nsmulSubgroup_iff {L : Type u} [AddCommGroup L] {n : ℕ} {x : L} :
    x ∈ nsmulSubgroup L n ↔ ∃ a : L, n • a = x := by
  rw [nsmulSubgroup_def, AddMonoidHom.mem_range]
  rfl

/-- The range `nsmulSubgroup L n` equals the additive subgroup generated by `{n • a | a ∈ L}`. -/
theorem nsmulSubgroup_eq_closure (L : Type u) [AddCommGroup L] (n : ℕ) :
    nsmulSubgroup L n = AddSubgroup.closure {x : L | ∃ a : L, n • a = x} := by
  refine le_antisymm ?_ ?_
  · intro x hx
    obtain ⟨a, ha⟩ := mem_nsmulSubgroup_iff.mp hx
    exact AddSubgroup.subset_closure ⟨a, ha⟩
  · rw [AddSubgroup.closure_le]
    intro x hx
    exact mem_nsmulSubgroup_iff.mpr hx

/-- **Proposition 13**: For every `n : ℕ` (in particular every positive integer),
`nL = nsmulSubgroup L n` is an ideal of `L`. -/
theorem prop13_isIdeal_nsmulSubgroup (L : Type u) [LeftLeibnizRing L] (n : ℕ) :
    IsIdeal (nsmulSubgroup L n) := by
  rw [isIdeal_iff_forall]
  intro x a ha
  obtain ⟨b, rfl⟩ := mem_nsmulSubgroup_iff.mp ha
  rw [mem_nsmulSubgroup_iff, mem_nsmulSubgroup_iff]
  exact ⟨⟨⁅x, b⁆, (LeftLeibnizRing.lie_nsmul n x b).symm⟩,
    ⟨⁅b, x⁆, (LeftLeibnizRing.nsmul_lie n b x).symm⟩⟩

end NsmulIdeal

end Papers.arxiv_2508_17319
