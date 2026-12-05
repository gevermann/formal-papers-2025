module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Franz Lemmermeyer, "Octic Hilbert 2-class fields of Q(sqrt(2p))" ("Octic Hilbert 2-class fields
of real quadratic fields with discriminant 8p"), arXiv:2510.10295 (v1),
https://arxiv.org/abs/2510.10295. Original paper copyright (c) 2025 Franz Lemmermeyer, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2510_10295.TernaryEquation
public import Papers.arxiv_2510_10295.OcticRamification
public import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Basic
import Mathlib.Tactic.NormNum.Prime
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Reciprocity
import TauCeti.NumberTheory.Multiquadratic.Quadratic.TwoRank
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Ramification
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
import TauCeti.NumberTheory.RamificationInertia.Tower

/-!
# Artin Splitting, Galois-Tower Compatibility, and Benchmarks for $\mathbb{Q}(\sqrt{2p})$

This module establishes:
1. Artin/Frobenius non-splitting of the ramified prime $\mathfrak{p}_p \mid p$ in the cyclic
   quartic extension $K = k(\sqrt{e + f\sqrt{2}})$ over $k = \mathbb{Q}(\sqrt{2p})$ when $e > 0$
   and $e \equiv 7 \pmod 8$, deducing $8 \nmid |\mathrm{Cl}^+(k)|$.
2. Equivalence of the unnormalized congruence $e + f\sqrt{2} \equiv 1 \pmod 4$ ($e \equiv 1 \pmod
   4$, $4 \mid f$) with the normalized congruence $3 + 2\sqrt{2} \pmod 4$ via multiplication by
   $(1 + \sqrt{2})^2 = 3 + 2\sqrt{2}$.
3. Coherent Galois-tower restriction and inclusion homomorphisms across
   $\mathbb{Q}(\sqrt{2p}) \subseteq k_{\mathrm{gen}} \subseteq K \subseteq K_8$.
4. Verification of Table 1 (both normalized rows and the $p = 97$ sign/ramification discrepancy),
   Tables 3–4, the composite-$e$ denominator-clearing benchmark at $p = 2593$, and the negative-$u$
   dyadic ramification counterexample for $p = 113$.

## Main declarations

* `ncard_primesOver_quarticClassField_ne_four_of_mod_eight_eq_seven`,
  `not_eight_dvd_card_narrowClassGroup_of_mod_eight_eq_seven`: Frobenius non-splitting at
  $\mathfrak{p}_p$ and $8 \nmid h^+(k)$ when $e > 0$ and $e \equiv 7 \pmod 8$.
* `quarticClassField_shift_eq`,
  `isUnramifiedIn_quarticClassField_over_baseField_of_mod_four_eq_one`,
  `cyclic_unramified_quarticClassField_of_mod_four_eq_one`: invariance of $K$ under
  $(3 + 2\sqrt{2})$-shifts and finite-prime unramifiedness for $e \equiv 1 \pmod 4, 4 \mid f$.
* `includeGenusToBaseOcticGal`, `restrictOcticToQuarticOverBaseField`,
  `surjective_restrictOcticToQuarticOverBaseField`,
  `restrictOcticToQuarticOverBaseField_generator_and_sq`,
  `exists_coherent_galoisGroup_octic_quartic_equivs`: coherent Galois-tower maps and cyclic
  compatibility.
* `table1_p97_sign_discrepancy`, `table1_normalized_benchmarks`,
  `table3_totallyReal_octic_benchmarks`, `table4_totallyComplex_octic_benchmarks`,
  `p2593_octicField_unramified`, `counterexample_p113_neg_u_ramifies_at_two`: Table 1, Table 3,
  Table 4, $p = 2593$, and errata witnesses.

## Source correspondence

* `Hcf-2p.tex`:
  - Section 1 (`\label{HC2}`, L94–119, L132–177, L241–265): quartic normalization shift, Table 1,
    and narrow class number bound for $e \equiv 7 \pmod 8$.
  - Section 2 (`\label{Tab3}`, `\label{Tab4}`, `\label{E2p1}`, L361–371, L410–477): Galois tower,
    $p = 2593$ example, and octic benchmark tables.

## Formalization notes

See `README.md#formalization-notes` for `table1_p97_sign_discrepancy` and
`counterexample_p113_neg_u_ramifies_at_two`.
-/

public section

namespace Papers.arxiv_2510_10295

open IntermediateField Polynomial NumberField IsDedekindDomain
open scoped NumberField nonZeroDivisors

/-! ### 1. Frobenius non-splitting at $\mathfrak{p}_p$ and $8 \nmid h^+(k)$ for $e \equiv 7$ -/

private lemma not_eight_dvd_card_of_unique_involution_hom_four
    {G H : Type*} [CommGroup G] [Finite G] [Group H]
    (htwo : Nat.card {g : G // g ^ 2 = 1} = 2) (hcardH : Nat.card H = 4)
    {c : G} (hc1 : c ≠ 1) (hc2 : c ^ 2 = 1) (φ : G →* H) (hφc : φ c ≠ 1) :
    ¬ 8 ∣ Nat.card G := by
  let T := {g : G // g ^ 2 = 1}
  have _ : Fintype T := Fintype.ofFinite T
  have hcardT : Fintype.card T = 2 := (Fintype.card_eq_nat_card).trans htwo
  have huniq : ∀ g : G, g ^ 2 = 1 → g ≠ 1 → g = c := fun g hg2 hg1 => by
    by_contra hgc
    let t0 : T := ⟨1, one_pow 2⟩; let t1 : T := ⟨c, hc2⟩; let t2 : T := ⟨g, hg2⟩
    have h01 : t0 ≠ t1 := fun h => hc1 (congrArg Subtype.val h).symm
    have h02 : t0 ≠ t2 := fun h => hg1 (congrArg Subtype.val h).symm
    have h12 : t1 ≠ t2 := fun h => hgc (congrArg Subtype.val h).symm
    classical
    have h3 : ({t0, t1, t2} : Finset T).card = 3 := by simp [h01, h02, h12]
    have hle : ({t0, t1, t2} : Finset T).card ≤ Fintype.card T := Finset.card_le_univ _
    omega
  let s : G →* G := ⟨⟨fun g => g ^ 2, one_pow 2⟩, fun a b => mul_pow a b 2⟩
  have hcard_sker : Nat.card s.ker = 2 :=
    (Nat.card_congr ⟨fun x => ⟨x.1, x.2⟩, fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩).trans
      htwo
  have hG_eq : Nat.card G = Nat.card s.range * 2 := by
    rw [← hcard_sker, Subgroup.card_eq_card_quotient_mul_card_subgroup s.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange s).toEquiv]
  let s' : s.range →* G := s.comp s.range.subtype
  have hs'ker_pos : 0 < Nat.card s'.ker := Nat.card_pos
  have hs'ker_le : Nat.card s'.ker ≤ 2 := by
    have _ : Fintype s'.ker := Fintype.ofFinite s'.ker
    rw [← Fintype.card_eq_nat_card]
    exact (Fintype.card_le_of_injective (fun x : s'.ker => (⟨x.1.1, x.2⟩ : T))
      fun x y h => Subtype.ext (Subtype.ext (congrArg (·.1) h))).trans hcardT.le
  have hs_range_eq : Nat.card s.range = Nat.card s'.range * Nat.card s'.ker := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup s'.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange s').toEquiv]
  intro h8
  have _ : Fintype s'.range := Fintype.ofFinite s'.range
  have h2_dvd : 2 ∣ Fintype.card s'.range := by
    rw [Fintype.card_eq_nat_card]; interval_cases Nat.card s'.ker <;> omega
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨z, hz_ord⟩ := exists_prime_orderOf_dvd_card 2 h2_dvd
  have hz_ordG : orderOf (z : G) = 2 := (Subgroup.orderOf_coe z).trans hz_ord
  have hz_sq : (z : G) ^ 2 = 1 := by rw [← hz_ordG, pow_orderOf_eq_one]
  have hz_ne1 : (z : G) ≠ 1 := fun h1 => by rw [h1, orderOf_one] at hz_ordG; omega
  have hzc : (z : G) = c := huniq (z : G) hz_sq hz_ne1
  obtain ⟨⟨_, ⟨g, rfl⟩⟩, hz_eq⟩ := z.2
  have hcg4 : g ^ 4 = c := by rw [← hzc, ← hz_eq]; change g ^ 4 = (g ^ 2) ^ 2; group
  exact hφc (by rw [← hcg4, map_pow, ← hcardH, pow_card_eq_one'])

private lemma baseField_quadratic_setup {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ∃ θB : 𝓞 (baseField p),
      Squarefree (2 * (p : ℤ)) ∧
      minpoly ℤ θB = X ^ 2 - C (2 * (p : ℤ)) ∧
      Algebra.adjoin ℚ {(θB : baseField p)} = ⊤ ∧
      TauCeti.Multiquadratic.fundamentalDiscriminant (2 * (p : ℤ)) = 8 * (p : ℤ) := by
  have hp2 : p ≠ 2 := by omega
  let zB : baseField p := ⟨sqrtTwoPrimeC p, by rw [baseField_def]; exact mem_adjoin_simple_self ℚ _⟩
  have hzB_sq : zB ^ 2 = algebraMap ℤ (baseField p) (2 * (p : ℤ)) := by
    apply Subtype.ext; change (sqrtTwoPrimeC p) ^ 2 = _; rw [sqrtTwoPrimeC_sq]; push_cast; rfl
  let θB : 𝓞 (baseField p) := NumberField.integralSqrt hzB_sq
  have hsf : Squarefree (2 * (p : ℤ)) := by
    have h2 : Prime (2 : ℤ) := Int.prime_two
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hndvd : ¬ (2 : ℤ) ∣ (p : ℤ) := fun hdvd =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Int.natCast_dvd_natCast.mp hdvd)).symm
    exact squarefree_mul_iff.mpr
      ⟨(h2.coprime_iff_not_dvd.mpr hndvd).isRelPrime, h2.squarefree, hpZ.squarefree⟩
  have hnsq : ¬ IsSquare (((2 * (p : ℤ) : ℤ) : ℚ)) :=
    not_isSquare_intCast_of_squarefree_of_ne_one hsf (by omega)
  have hminB : minpoly ℤ θB = X ^ 2 - C (2 * (p : ℤ)) :=
    NumberField.minpoly_integralSqrt hzB_sq hnsq
  have hgenB : Algebra.adjoin ℚ {(θB : baseField p)} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic _)]
    refine congrArg IntermediateField.toSubalgebra (eq_top_iff.mpr fun y _ => ?_)
    have hyC : y.1 ∈ IntermediateField.adjoin ℚ {sqrtTwoPrimeC p} := by
      rw [← baseField_def]; exact y.2
    have hmap : (IntermediateField.adjoin ℚ {(θB : baseField p)}).map (baseField p).val =
        IntermediateField.adjoin ℚ {sqrtTwoPrimeC p} := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]
      have hval : (baseField p).val (θB : baseField p) = sqrtTwoPrimeC p := by
        change (algebraMap (𝓞 (baseField p)) (baseField p) θB : ℂ) = sqrtTwoPrimeC p
        rw [NumberField.algebraMap_integralSqrt]
      rw [hval]
    rw [← hmap, IntermediateField.mem_map] at hyC
    obtain ⟨w, hw, hwy⟩ := hyC
    exact (Subtype.ext hwy : w = y) ▸ hw
  have hfd : TauCeti.Multiquadratic.fundamentalDiscriminant (2 * (p : ℤ)) = 8 * (p : ℤ) := by
    rw [TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one (by omega)]; ring
  exact ⟨θB, hsf, hminB, hgenB, hfd⟩

private lemma narrowTwoRank_baseField_eq_one {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    NumberField.NarrowClassGroup.twoRank (baseField p) = 1 ∧
      p ∈ ramifiedPrimes (baseField p) := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨θB, hsf, hminB, hgenB, hfd⟩ := baseField_quadratic_setup hp hp4
  have hmem_p : p ∈ ramifiedPrimes (baseField p) := by
    rw [TauCeti.Multiquadratic.mem_ramifiedPrimes_iff_dvd_fundamentalDiscriminant hminB hgenB hsf
      hp, hfd]
    exact ⟨8, by ring⟩
  classical
  let s : Finset ℤ := {8, (p : ℤ)}
  have h8_ne_p : (8 : ℤ) ≠ (p : ℤ) := fun h => by
    have hp8 : p = 8 := by exact_mod_cast h.symm
    subst hp8; exact (by decide : ¬ Nat.Prime 8) hp
  have hs_disc : ∀ P ∈ s, TauCeti.Multiquadratic.IsPrimeDiscriminant P := fun P hP => by
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl
    · exact TauCeti.Multiquadratic.isPrimeDiscriminant_eight
    · rw [← TauCeti.Multiquadratic.oddPrimeDiscriminant_of_mod_four_eq_one hp4]
      exact TauCeti.Multiquadratic.isPrimeDiscriminant_oddPrimeDiscriminant hp
        (hp.odd_of_ne_two hp2)
  have hprod : ∏ P ∈ s, P = TauCeti.Multiquadratic.fundamentalDiscriminant (2 * (p : ℤ)) := by
    rw [Finset.prod_pair h8_ne_p, hfd]
  have hncard : (ramifiedPrimes (baseField p)).ncard = 2 := by
    rw [TauCeti.Multiquadratic.ncard_ramifiedPrimes_eq_card hminB hgenB hsf hs_disc hprod,
      Finset.card_pair h8_ne_p]
  rw [TauCeti.Multiquadratic.narrowTwoRank_eq_ncard_ramifiedPrimes_sub_one hminB hgenB hsf, hncard]
  exact ⟨rfl, hmem_p⟩

private lemma isUnramifiedIn_of_algEquiv {k E₁ E₂ : Type*} [Field k]
    [Field E₁] [Field E₂] [Algebra k E₁] [Algebra k E₂]
    (φ : E₁ ≃ₐ[k] E₂) {𝔭 : Ideal (𝓞 k)}
    (h : Algebra.IsUnramifiedIn (𝓞 E₁) 𝔭) :
    Algebra.IsUnramifiedIn (𝓞 E₂) 𝔭 := by
  intro P _ hPover
  let eO : 𝓞 E₁ ≃ₐ[𝓞 k] 𝓞 E₂ := NumberField.RingOfIntegers.mapAlgEquiv φ
  let fO : 𝓞 E₁ →+* 𝓞 E₂ := eO.toRingEquiv
  let Q : Ideal (𝓞 E₁) := Ideal.comap fO P
  have _ : Q.IsPrime := Ideal.IsPrime.comap _
  have hQP : Q = Ideal.comap fO P := rfl
  have hQover : Q.LiesOver 𝔭 := ⟨by
    rw [hPover.over]; ext x
    change algebraMap (𝓞 k) (𝓞 E₂) x ∈ P ↔ eO (algebraMap (𝓞 k) (𝓞 E₁) x) ∈ P
    rw [eO.commutes]⟩
  have _ : Algebra.FormallyUnramified (𝓞 k) (Localization.AtPrime Q) := h Q inferInstance hQover
  let eLoc : Localization.AtPrime Q ≃ₐ[𝓞 k] Localization.AtPrime P :=
    { Localization.localRingEquiv Q P eO.toRingEquiv hQP with
      commutes' := fun x => by
        rw [IsScalarTower.algebraMap_apply (𝓞 k) (𝓞 E₁) (Localization.AtPrime Q),
          IsScalarTower.algebraMap_apply (𝓞 k) (𝓞 E₂) (Localization.AtPrime P)]
        exact (Localization.localRingHom_to_map Q P fO hQP _).trans (congrArg _ (eO.commutes x)) }
  exact Algebra.FormallyUnramified.of_equiv eLoc

private lemma numberField_extendScalars_quartic (p : ℕ) (e f : ℤ) :
    NumberField (IntermediateField.extendScalars (baseField_le_quarticClassField p e f)) where
  to_charZero := inferInstance
  to_finiteDimensional := by
    let eQ : quarticClassField p e f ≃ₐ[ℚ]
        IntermediateField.extendScalars (baseField_le_quarticClassField p e f) :=
      { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
    exact eQ.toLinearEquiv.finiteDimensional

private lemma isAdmissibleModulus_extendScalars_quartic
    {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1) {e f : ℤ}
    (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he4 : e % 4 = 3) (hf4 : f % 4 = 2)
    [NumberField (IntermediateField.extendScalars (baseField_le_quarticClassField p e f))] :
    TauCeti.ClassFieldTheory.IsAdmissibleModulus (baseField p)
      (IntermediateField.extendScalars (baseField_le_quarticClassField p e f))
      (TauCeti.GlobalNumberFields.narrowModulus (baseField p)) := by
  let k := baseField p
  let K := IntermediateField.extendScalars (baseField_le_quarticClassField p e f)
  have _ : FiniteDimensional k K :=
    .of_finrank_pos (by rw [finrank_quarticClassField_over_baseField hp (by omega) hef]; decide)
  have _ : IsAbelianGalois k K :=
    isAbelianGalois_quarticClassField_over_baseField hp (by omega) hef
  rw [TauCeti.ClassFieldTheory.isAdmissibleModulus_narrowModulus_iff]
  intro w
  let pw : Ideal (𝓞 k) := Ideal.under (𝓞 k) w.asIdeal
  have hw_over : w.asIdeal.LiesOver pw := ⟨rfl⟩
  let eQK : quarticClassField p e f ≃ₐ[k] K :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  have hunrK : Algebra.IsUnramifiedIn (𝓞 K) pw :=
    isUnramifiedIn_of_algEquiv eQK
      (isUnramifiedIn_quarticClassField_over_baseField hp hp8 hef he4 hf4 pw)
  exact hunrK w.asIdeal w.isPrime hw_over

private lemma not_exists_sq_eq_two_mul_e_of_mod_eight_eq_seven
    {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1) {e f : ℤ}
    (hrep : IsNormRep p e f) (he_pos : 0 < e) (he7 : e % 8 = 7) :
    ¬ ∃ x : ZMod p, x ^ 2 = 2 * (e : ZMod p) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨hef, _, _, hf_pos⟩ := isNormRep_iff.mp hrep
  obtain ⟨hcop_ef, hnot_p_e, _⟩ := normRep_coprime hp hp2 hef
  have he_ne : (e : ZMod p) ≠ 0 := (CharP.intCast_eq_zero_iff (ZMod p) p e).not.mpr hnot_p_e
  have h2f2 : 2 * (f : ZMod p) ^ 2 = (e : ZMod p) ^ 2 := by
    have hcast := congrArg (Int.cast : ℤ → ZMod p) hef
    simp only [Int.cast_natCast, CharP.cast_eq_zero, Int.cast_sub, Int.cast_pow, Int.cast_mul,
      Int.cast_ofNat] at hcast
    exact (sub_eq_zero.mp hcast.symm).symm
  rintro ⟨x, hx⟩
  let y : ZMod p := x * (f : ZMod p) * (e : ZMod p)⁻¹
  have hy2 : y * y = (e : ZMod p) := by
    have he2_inv : (e : ZMod p) ^ 2 * ((e : ZMod p)⁻¹) ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ he_ne, one_pow]
    calc y * y = x ^ 2 * (f : ZMod p) ^ 2 * ((e : ZMod p)⁻¹) ^ 2 := by dsimp [y]; ring
      _ = (2 * (f : ZMod p) ^ 2) * (e : ZMod p) * ((e : ZMod p)⁻¹) ^ 2 := by rw [hx]; ring
      _ = (e : ZMod p) * ((e : ZMod p) ^ 2 * ((e : ZMod p)⁻¹) ^ 2) := by rw [h2f2]; ring
      _ = (e : ZMod p) := by rw [he2_inv, mul_one]
  have hleg1 : legendreSym p e = 1 := (legendreSym.eq_one_iff p he_ne).mpr ⟨y, hy2.symm⟩
  have hleg_neg1 : legendreSym p e = -1 := by
    rw [← TauCeti.kroneckerSym_eq_legendreSym e p hp2]
    have he_nat : e = (e.natAbs : ℤ) := (Int.ofNat_natAbs_of_nonneg he_pos.le).symm
    have he_abs_odd : Odd e.natAbs := Int.natAbs_odd.mpr (Int.odd_iff.mpr (by omega))
    rw [he_nat, ← TauCeti.kroneckerSym_reciprocity_one_mod_four_left (by omega) he_abs_odd]
    have hp_congr : (p : ℤ) % (e.natAbs : ℤ) = (-2 * f ^ 2) % (e.natAbs : ℤ) := by
      rw [show (p : ℤ) = -2 * f ^ 2 + (e.natAbs : ℤ) * (e.natAbs : ℤ) by rw [hef, ← he_nat]; ring,
        Int.add_mul_emod_self_left]
    rw [TauCeti.kroneckerSym_eq_jacobiSym _ he_abs_odd, jacobiSym.mod_left' hp_congr,
      ← TauCeti.kroneckerSym_eq_jacobiSym _ he_abs_odd]
    have hcop_fe : f.gcd (e.natAbs : ℤ) = 1 := by
      rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, ← Nat.coprime_iff_gcd_eq_one]
      exact hcop_ef.symm
    rw [TauCeti.kroneckerSym_mul_sq hf_pos.ne' hcop_fe, ← he_nat,
      TauCeti.kroneckerSym_neg_two_of_odd (Int.odd_iff.mpr (by omega))]
    split_ifs <;> [omega; rfl]
  omega

/-- **Frobenius / prime non-splitting at $\mathfrak{p}_p$ when $e > 0$ and $e \equiv 7 \pmod 8$**:
the unique prime ideal $\mathfrak{p}_p$ of $\mathcal{O}_k$ above $p$ does **not** split completely
into $4$ primes in the cyclic quartic extension $K = k(\sqrt{e + f\sqrt{2}})$. -/
theorem ncard_primesOver_quarticClassField_ne_four_of_mod_eight_eq_seven
    {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1) {e f : ℤ}
    (hrep : IsNormRep p e f) (he_pos : 0 < e) (he7 : e % 8 = 7)
    (𝔭 : Ideal (𝓞 (baseField p))) [𝔭.IsPrime] [𝔭.LiesOver (Ideal.span {(p : ℤ)})] :
    (𝔭.primesOver
      (𝓞 (IntermediateField.extendScalars (baseField_le_quarticClassField p e f)))).ncard ≠ 4 := by
  have hp2 : p ≠ 2 := by omega
  have hp4 : p % 4 = 1 := by omega
  obtain ⟨hef, he4, hf4, hf_pos⟩ := isNormRep_iff.mp hrep
  let k := baseField p
  let K := IntermediateField.extendScalars (baseField_le_quarticClassField p e f)
  have _ : NumberField K := numberField_extendScalars_quartic p e f
  have hfinK : Module.finrank k K = 4 := finrank_quarticClassField_over_baseField hp hp2 hef
  have _ : FiniteDimensional k K := .of_finrank_pos (by rw [hfinK]; decide)
  have _ : IsAbelianGalois k K := isAbelianGalois_quarticClassField_over_baseField hp hp2 hef
  have hAdm := isAdmissibleModulus_extendScalars_quartic hp hp8 hef he4 hf4
  have hspan_ne : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simpa using Int.natCast_ne_zero.mpr hp.ne_zero
  have h𝔭_ne : 𝔭 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hspan_ne 𝔭
  have _ : 𝔭.IsMaximal := (inferInstance : 𝔭.IsPrime).isMaximal h𝔭_ne
  let Ip : TauCeti.GlobalNumberFields.integralIdealsPrimeTo
      (TauCeti.GlobalNumberFields.narrowModulus k) :=
    ⟨𝔭, by
      rw [TauCeti.NumberFieldArithmetic.mem_integralIdealsAway_iff,
        TauCeti.GlobalNumberFields.narrowModulus_support]
      exact ⟨h𝔭_ne, fun _ hv => absurd hv (Finset.notMem_empty _)⟩⟩
  have _ : (Ip : Ideal (𝓞 k)).IsMaximal := ‹𝔭.IsMaximal›
  intro hncard4
  have hartin1 : TauCeti.ClassFieldTheory.rayClassArtinMap
      (TauCeti.GlobalNumberFields.narrowModulus k) hAdm
      (TauCeti.GlobalNumberFields.idealClass (TauCeti.GlobalNumberFields.narrowModulus k) Ip) = 1 :=
    (TauCeti.ClassFieldTheory.ncard_primesOver_eq_finrank_iff_rayClassArtinMap_idealClass_eq_one
      (h := hAdm) Ip).mp (hncard4.trans hfinK.symm)
  obtain ⟨𝔓, h𝔓_mem⟩ : (𝔭.primesOver (𝓞 K)).Nonempty :=
    Set.nonempty_of_ncard_ne_zero
      (by rw [show (𝔭.primesOver (𝓞 K)).ncard = 4 from hncard4]; decide)
  have _ : 𝔓.IsPrime := h𝔓_mem.1
  have _ : 𝔓.LiesOver (Ip : Ideal (𝓞 k)) := h𝔓_mem.2
  have _ : 𝔓.LiesOver 𝔭 := h𝔓_mem.2
  have _ : 𝔓.LiesOver (Ideal.span {(p : ℤ)}) := Ideal.LiesOver.trans 𝔓 𝔭 _
  have _ : 𝔓.IsMaximal :=
    (inferInstance : 𝔓.IsPrime).isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot h𝔭_ne 𝔓)
  have hf_rel : 𝔓.inertiaDeg (𝓞 k) = 1 := by
    rw [← TauCeti.ClassFieldTheory.orderOf_rayClassArtinMap_idealClass (h := hAdm) Ip 𝔓,
      hartin1, orderOf_one]
  have hf_base : 𝔭.inertiaDeg ℤ = 1 :=
    NumberField.inertiaDeg_eq_one_of_mem_ramifiedPrimes (finrank_baseField hp hp2)
      (narrowTwoRank_baseField_eq_one hp hp4).2 𝔭
  have _ : IsScalarTower ℤ (𝓞 k) (𝓞 K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have habs : Ideal.absNorm 𝔓 = p := by
    rw [← Ideal.natAbs_pow_inertiaDeg (p : ℤ) 𝔓, Ideal.inertiaDeg_tower (R := ℤ) 𝔭 𝔓,
      hf_base, hf_rel, mul_one, pow_one, Int.natAbs_natCast]
  have _ : Finite (𝓞 K ⧸ 𝔓) := (Ideal.absNorm_ne_zero_iff 𝔓).mp (by rw [habs]; exact hp.ne_zero)
  have _ : Fintype (𝓞 K ⧸ 𝔓) := Fintype.ofFinite _
  have _ : Field (𝓞 K ⧸ 𝔓) := Ideal.Quotient.field 𝔓
  have hcard_quot : Fintype.card (𝓞 K ⧸ 𝔓) = p := by
    rw [Fintype.card_eq_nat_card, ← Ideal.absNorm_eq_natCard, habs]
  have _ : Fact p.Prime := ⟨hp⟩
  let q : 𝓞 K →+* ZMod p :=
    (ZMod.ringEquivOfPrime (𝓞 K ⧸ 𝔓) hp hcard_quot).symm.toRingHom.comp (Ideal.Quotient.mk 𝔓)
  let w2K : K := ⟨sqrtTwoC, sqrtTwoC_mem_quarticClassField p hf_pos.ne'⟩
  let z1K : K := ⟨sqrtAlphaC e f, by
    change sqrtAlphaC e f ∈ quarticClassField p e f
    rw [quarticClassField_def]; exact subset_adjoin ℚ _ (by simp)⟩
  let z2K : K := ⟨sqrtAlphaConjC e f, sqrtAlphaConjC_mem_quarticClassField hef hf_pos.ne'⟩
  let w2O : 𝓞 K := ⟨w2K, IsIntegral.of_pow two_pos (by
    have h : w2K ^ 2 = algebraMap ℤ K 2 := Subtype.ext sqrtTwoC_sq
    exact h ▸ isIntegral_algebraMap)⟩
  have hw2O_sq : w2O ^ 2 = 2 := by ext; exact sqrtTwoC_sq
  let z1O : 𝓞 K := ⟨z1K, isIntegral_trans (R := ℤ) _ (IsIntegral.of_pow two_pos (by
    have h : z1K ^ 2 = algebraMap (𝓞 K) K ((e : 𝓞 K) + (f : 𝓞 K) * w2O) := by
      apply Subtype.ext; change (sqrtAlphaC e f) ^ 2 = (e : ℂ) + (f : ℂ) * sqrtTwoC
      rw [sqrtAlphaC_sq, alphaC_eq]
    exact h ▸ isIntegral_algebraMap))⟩
  let z2O : 𝓞 K := ⟨z2K, isIntegral_trans (R := ℤ) _ (IsIntegral.of_pow two_pos (by
    have h : z2K ^ 2 = algebraMap (𝓞 K) K ((e : 𝓞 K) - (f : 𝓞 K) * w2O) := by
      apply Subtype.ext; change (sqrtAlphaConjC e f) ^ 2 = (e : ℂ) - (f : ℂ) * sqrtTwoC
      rw [sqrtAlphaConjC_sq, alphaConjC_eq]
    exact h ▸ isIntegral_algebraMap))⟩
  have hz1O_sq : z1O ^ 2 = (e : 𝓞 K) + (f : 𝓞 K) * w2O := by
    ext; change (sqrtAlphaC e f) ^ 2 = _; rw [sqrtAlphaC_sq, alphaC_eq]; push_cast; rfl
  have hz2O_sq : z2O ^ 2 = (e : 𝓞 K) - (f : 𝓞 K) * w2O := by
    ext; change (sqrtAlphaConjC e f) ^ 2 = _; rw [sqrtAlphaConjC_sq, alphaConjC_eq]; push_cast; rfl
  have hprod_sq : (z1O * z2O) ^ 2 = (p : 𝓞 K) := by
    have hefO : (p : 𝓞 K) = (e : 𝓞 K) ^ 2 - 2 * (f : 𝓞 K) ^ 2 := by exact_mod_cast hef
    rw [mul_pow, hz1O_sq, hz2O_sq]
    linear_combination -hefO - (f : 𝓞 K) ^ 2 * hw2O_sq
  have hsum_sq : z1O ^ 2 + z2O ^ 2 = 2 * (e : 𝓞 K) := by rw [hz1O_sq, hz2O_sq]; ring
  have hq_prod0 : q z1O * q z2O = 0 := eq_zero_of_pow_eq_zero (n := 2)
    (by rw [← map_mul, ← map_pow, hprod_sq, map_natCast, CharP.cast_eq_zero])
  have hq_sum : (q z1O) ^ 2 + (q z2O) ^ 2 = 2 * (e : ZMod p) := by
    simpa [map_add, map_pow, map_mul, map_ofNat, map_intCast] using congrArg q hsum_sq
  refine not_exists_sq_eq_two_mul_e_of_mod_eight_eq_seven hp hp8 hrep he_pos he7 ?_
  rcases mul_eq_zero.mp hq_prod0 with h1 | h2
  · exact ⟨q z2O, by rw [h1, zero_pow two_ne_zero, zero_add] at hq_sum; exact hq_sum⟩
  · exact ⟨q z1O, by rw [h2, zero_pow two_ne_zero, add_zero] at hq_sum; exact hq_sum⟩

/-- **Narrow class number bound for $e > 0, e \equiv 7 \pmod 8$**: for a prime
$p \equiv 1 \pmod 8$ with normalized representation $p = e^2 - 2f^2$, $e > 0$, and
$e \equiv 7 \pmod 8$, the narrow class number $h^+(k) = |\mathrm{Cl}^+(\mathbb{Q}(\sqrt{2p}))|$
is **not** divisible by $8$. -/
theorem not_eight_dvd_card_narrowClassGroup_of_mod_eight_eq_seven
    {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1) {e f : ℤ}
    (hrep : IsNormRep p e f) (he_pos : 0 < e) (he7 : e % 8 = 7) :
    ¬ 8 ∣ Nat.card (NumberField.NarrowClassGroup (baseField p)) := by
  have hp2 : p ≠ 2 := by omega
  have hp4 : p % 4 = 1 := by omega
  obtain ⟨hef, he4, hf4, _⟩ := isNormRep_iff.mp hrep
  let k := baseField p
  let K := IntermediateField.extendScalars (baseField_le_quarticClassField p e f)
  have _ : NumberField K := numberField_extendScalars_quartic p e f
  have hfinK : Module.finrank k K = 4 := finrank_quarticClassField_over_baseField hp hp2 hef
  have _ : FiniteDimensional k K := .of_finrank_pos (by rw [hfinK]; decide)
  have _ : IsGalois k K := isGalois_quarticClassField_over_baseField hp hef
  have _ : IsAbelianGalois k K := isAbelianGalois_quarticClassField_over_baseField hp hp2 hef
  have hAdm := isAdmissibleModulus_extendScalars_quartic hp hp8 hef he4 hf4
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨𝔭, h𝔭_prime, h𝔭_over⟩ :=
    (inferInstance : Nonempty ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 k)))
  have _ : 𝔭.IsPrime := h𝔭_prime
  have _ : 𝔭.LiesOver (Ideal.span {(p : ℤ)}) := h𝔭_over
  have hspan_ne : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simpa using Int.natCast_ne_zero.mpr hp.ne_zero
  have h𝔭_ne : 𝔭 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hspan_ne 𝔭
  have _ : 𝔭.IsMaximal := h𝔭_prime.isMaximal h𝔭_ne
  let Ip : TauCeti.GlobalNumberFields.integralIdealsPrimeTo
      (TauCeti.GlobalNumberFields.narrowModulus k) :=
    ⟨𝔭, by
      rw [TauCeti.NumberFieldArithmetic.mem_integralIdealsAway_iff,
        TauCeti.GlobalNumberFields.narrowModulus_support]
      exact ⟨h𝔭_ne, fun _ hv => absurd hv (Finset.notMem_empty _)⟩⟩
  have _ : (Ip : Ideal (𝓞 k)).IsMaximal := ‹𝔭.IsMaximal›
  have hartin_ne : TauCeti.ClassFieldTheory.rayClassArtinMap
      (TauCeti.GlobalNumberFields.narrowModulus k) hAdm
      (TauCeti.GlobalNumberFields.idealClass (TauCeti.GlobalNumberFields.narrowModulus k) Ip) ≠ 1 :=
    fun h1 => ncard_primesOver_quarticClassField_ne_four_of_mod_eight_eq_seven hp hp8 hrep he_pos
      he7 𝔭
      (((TauCeti.ClassFieldTheory.ncard_primesOver_eq_finrank_iff_rayClassArtinMap_idealClass_eq_one
        (h := hAdm) Ip).mpr h1).trans hfinK)
  let Jp : (Ideal (𝓞 k))⁰ := ⟨𝔭, mem_nonZeroDivisors_of_ne_zero h𝔭_ne⟩
  let c : NumberField.NarrowClassGroup k := NumberField.NarrowClassGroup.mk0 Jp
  have hc_eq : TauCeti.GlobalNumberFields.narrowEquivNarrowClassGroup
      (TauCeti.GlobalNumberFields.idealClass
        (TauCeti.GlobalNumberFields.narrowModulus k) Ip) = c := by
    rw [TauCeti.GlobalNumberFields.idealClass_apply,
      TauCeti.GlobalNumberFields.narrowEquivNarrowClassGroup_rayClassMk]
    have hu : (TauCeti.NumberFieldArithmetic.integralIdealsAwayHom k
        (TauCeti.GlobalNumberFields.narrowModulus k).support Ip :
        (FractionalIdeal (𝓞 k)⁰ k)ˣ) = FractionalIdeal.mk0 k Jp := by
      ext; rw [TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom, FractionalIdeal.coe_mk0]
    rw [hu, NumberField.NarrowClassGroup.mk_mk0]
  obtain ⟨h2rank, hmem_ram⟩ := narrowTwoRank_baseField_eq_one hp hp4
  have hsq_span : ((Jp ^ 2 : (Ideal (𝓞 k))⁰) : Ideal (𝓞 k)) =
      Ideal.span {(((p : ℤ) : 𝓞 k))} := by
    change 𝔭 ^ 2 = Ideal.span {(((p : ℤ) : 𝓞 k))}
    rw [← NumberField.map_span_eq_sq_of_mem_ramifiedPrimes (finrank_baseField hp hp2) hmem_ram 𝔭,
      Ideal.map_span, Set.image_singleton]
    simp only [eq_intCast]; norm_cast
  have ha_pos : NumberField.IsTotallyPositive (((p : ℤ) : 𝓞 k) : k) := by
    rw [show (((p : ℤ) : 𝓞 k) : k) = ((p : ℤ) : k) by simp]
    exact NumberField.isTotallyPositive_intCast (by exact_mod_cast hp.pos)
  have hc2 : c ^ 2 = 1 := by
    dsimp [c]; rw [← map_pow]
    exact NumberField.NarrowClassGroup.mk0_eq_one_of_isTotallyPositive (a := ((p : ℤ) : 𝓞 k))
      (by exact_mod_cast hp.ne_zero) ha_pos hsq_span
  let φ : NumberField.NarrowClassGroup k →* (K ≃ₐ[k] K) :=
    (TauCeti.ClassFieldTheory.rayClassArtinMap
      (TauCeti.GlobalNumberFields.narrowModulus k) hAdm).comp
      TauCeti.GlobalNumberFields.narrowEquivNarrowClassGroup.symm.toMonoidHom
  have hφc : φ c ≠ 1 := by dsimp [φ]; rw [← hc_eq, MulEquiv.symm_apply_apply]; exact hartin_ne
  have htwo : Nat.card {g : NumberField.NarrowClassGroup k // g ^ 2 = 1} = 2 := by
    rw [← TauCeti.card_elementaryTwoQuotient_eq_card_twoTorsion,
      ← NumberField.NarrowClassGroup.ElementaryTwoQuotient,
      NumberField.NarrowClassGroup.card_elementaryTwoQuotient_eq_two_pow_twoRank, h2rank, pow_one]
  exact not_eight_dvd_card_of_unique_involution_hom_four htwo
    ((IsGalois.card_aut_eq_finrank k K).trans hfinK)
    (fun h1 => hφc (by rw [h1, map_one])) hc2 φ hφc

/-! ### 2. Unnormalized $e + f\sqrt{2} \equiv 1 \pmod 4$ quartic construction -/

private lemma cSqrtReal_sq_pos_mul {u x : ℝ} (hu : 0 < u) :
    cSqrtReal (u ^ 2 * x) = (u : ℂ) * cSqrtReal x := by
  by_cases hx : 0 ≤ x
  · rw [cSqrtReal_of_nonneg (mul_nonneg (sq_nonneg u) hx), cSqrtReal_of_nonneg hx,
      Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu.le, Complex.ofReal_mul]
  · have hx' : x < 0 := lt_of_not_ge hx
    rw [cSqrtReal_of_neg (mul_neg_of_pos_of_neg (pow_pos hu 2) hx'), cSqrtReal_of_neg hx',
      show -(u ^ 2 * x) = u ^ 2 * (-x) by ring, Real.sqrt_mul (sq_nonneg u),
      Real.sqrt_sq hu.le, Complex.ofReal_mul]
    ring

private lemma sqrtAlphaC_shift_eq (e f : ℤ) :
    sqrtAlphaC (3 * e + 4 * f) (2 * e + 3 * f) = (1 + sqrtTwoC) * sqrtAlphaC e f := by
  have hu_pos : (0 : ℝ) < 1 + Real.sqrt 2 := by positivity
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hal : alphaReal (3 * e + 4 * f) (2 * e + 3 * f) =
      (1 + Real.sqrt 2) ^ 2 * alphaReal e f := by
    rw [alphaReal_def, alphaReal_def]; push_cast
    linear_combination -((2 * (f : ℝ) + (e : ℝ)) + (f : ℝ) * Real.sqrt 2) * h2
  rw [sqrtAlphaC_def, sqrtAlphaC_def, hal, cSqrtReal_sq_pos_mul hu_pos, sqrtTwoC_def]
  push_cast; rfl

/-- Multiplying $\alpha = e + f\sqrt{2}$ by the totally positive square $(1 + \sqrt{2})^2 =
3 + 2\sqrt{2}$ leaves the quartic field $K = k(\sqrt{\alpha})$ unchanged as a subfield of
$\mathbb{C}$. -/
theorem quarticClassField_shift_eq {p : ℕ} (hp : p.Prime)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) :
    quarticClassField p (3 * e + 4 * f) (2 * e + 3 * f) = quarticClassField p e f := by
  have hef' : (p : ℤ) = (3 * e + 4 * f) ^ 2 - 2 * (2 * e + 3 * f) ^ 2 := by linear_combination hef
  have hf : f ≠ 0 := f_ne_zero_of_pell hp hef
  have hf' : 2 * e + 3 * f ≠ 0 := f_ne_zero_of_pell hp hef'
  have h1w2_ne : (1 : ℂ) + sqrtTwoC ≠ 0 := by
    rw [sqrtTwoC_def, ← Complex.ofReal_one, ← Complex.ofReal_add, ne_eq, Complex.ofReal_eq_zero]
    positivity
  apply le_antisymm <;> rw [quarticClassField_def, adjoin_le_iff] <;> rintro z (rfl | rfl)
  · rw [quarticClassField_def]; exact subset_adjoin ℚ _ (by simp)
  · rw [sqrtAlphaC_shift_eq]
    refine mul_mem (add_mem (one_mem _) (sqrtTwoC_mem_quarticClassField p hf)) ?_
    rw [quarticClassField_def]; exact subset_adjoin ℚ _ (by simp)
  · rw [quarticClassField_def]; exact subset_adjoin ℚ _ (by simp)
  · rw [show sqrtAlphaC e f = sqrtAlphaC (3 * e + 4 * f) (2 * e + 3 * f) / (1 + sqrtTwoC) by
      rw [sqrtAlphaC_shift_eq, mul_div_cancel_left₀ _ h1w2_ne]]
    refine div_mem ?_ (add_mem (one_mem _) (sqrtTwoC_mem_quarticClassField p hf'))
    rw [quarticClassField_def]; exact subset_adjoin ℚ _ (by simp)

/-- **Finite-prime unramifiedness for the unnormalized $e + f\sqrt{2} \equiv 1 \pmod 4$ case**:
if $p \equiv 1 \pmod 8$ is prime and $p = e^2 - 2f^2$ with $e \equiv 1 \pmod 4$ and $4 \mid f$,
then $K = k(\sqrt{e + f\sqrt{2}})$ is unramified at all finite primes of $k =
\mathbb{Q}(\sqrt{2p})$. -/
theorem isUnramifiedIn_quarticClassField_over_baseField_of_mod_four_eq_one
    {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1) {e f : ℤ}
    (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he4 : e % 4 = 1) (hf4 : 4 ∣ f)
    (𝔭 : Ideal (𝓞 (baseField p))) [𝔭.IsPrime] :
    Algebra.IsUnramifiedIn (𝓞 (quarticClassField p e f)) 𝔭 := by
  let e' : ℤ := 3 * e + 4 * f
  let f' : ℤ := 2 * e + 3 * f
  have hef' : (p : ℤ) = e' ^ 2 - 2 * f' ^ 2 := by dsimp [e', f']; linear_combination hef
  obtain ⟨m, hfm⟩ := hf4
  have he4' : e' % 4 = 3 := by dsimp [e']; rw [hfm]; omega
  have hf4' : f' % 4 = 2 := by dsimp [f']; rw [hfm]; omega
  have hEq : quarticClassField p e' f' = quarticClassField p e f :=
    quarticClassField_shift_eq hp hef
  let φ : quarticClassField p e' f' ≃ₐ[baseField p] quarticClassField p e f :=
    { toFun := fun x => ⟨x.1, hEq ▸ x.2⟩, invFun := fun x => ⟨x.1, hEq.symm ▸ x.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  exact isUnramifiedIn_of_algEquiv φ
    (isUnramifiedIn_quarticClassField_over_baseField hp hp8 hef' he4' hf4' 𝔭)

/-- **Cyclic unramified quartic extension for $e \equiv 1 \pmod 4, 4 \mid f$**
(`Hcf-2p.tex` L94–96): for a prime $p \equiv 1 \pmod 8$ with $p = e^2 - 2f^2$, $e \equiv 1 \pmod
4$, and $4 \mid f$, $K = k(\sqrt{e + f\sqrt{2}})$ is a cyclic quartic extension of
$k = \mathbb{Q}(\sqrt{2p})$ unramified at all finite primes. -/
theorem cyclic_unramified_quarticClassField_of_mod_four_eq_one
    {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1) {e f : ℤ}
    (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he4 : e % 4 = 1) (hf4 : 4 ∣ f) :
    let K := IntermediateField.extendScalars (baseField_le_quarticClassField p e f)
    IsGalois (baseField p) K ∧
      Module.finrank (baseField p) K = 4 ∧
      Nonempty ((K ≃ₐ[baseField p] K) ≃* Multiplicative (ZMod 4)) ∧
      ∀ (𝔭 : Ideal (𝓞 (baseField p))) [𝔭.IsPrime],
        Algebra.IsUnramifiedIn (𝓞 (quarticClassField p e f)) 𝔭 := by
  have hp2 : p ≠ 2 := by omega
  exact ⟨isGalois_quarticClassField_over_baseField hp hef,
    finrank_quarticClassField_over_baseField hp hp2 hef,
    nonempty_galoisGroup_quarticClassField_over_baseField_equiv hp hp2 hef,
    fun 𝔭 _ => isUnramifiedIn_quarticClassField_over_baseField_of_mod_four_eq_one
      hp hp8 hef he4 hf4 𝔭⟩

/-! ### 3. Coherent Galois-tower compatibility (`Gal(K_8/k)`, `Gal(K/k)`, `Gal(K_8/k_gen)`) -/

/-- Canonical inclusion homomorphism $\mathrm{Gal}(K_8 / k_{\mathrm{gen}}) \hookrightarrow
\mathrm{Gal}(K_8 / k)$ induced by $k = \mathbb{Q}(\sqrt{2p}) \subseteq k_{\mathrm{gen}}$. -/
noncomputable def includeGenusToBaseOcticGal (p : ℕ) (e f u r s sgn : ℤ) :
    (IntermediateField.extendScalars (genusField2p_le_octicField p e f u r s sgn) ≃ₐ[genusField2p p]
      IntermediateField.extendScalars (genusField2p_le_octicField p e f u r s sgn)) →*
    (IntermediateField.extendScalars (baseField_le_octicField p e f u r s sgn) ≃ₐ[baseField p]
      IntermediateField.extendScalars (baseField_le_octicField p e f u r s sgn)) where
  toFun g :=
    { toFun := fun x => ⟨(g ⟨x.1, x.2⟩).1, (g ⟨x.1, x.2⟩).2⟩
      invFun := fun x => ⟨(g.symm ⟨x.1, x.2⟩).1, (g.symm ⟨x.1, x.2⟩).2⟩
      left_inv := fun x => Subtype.ext (congrArg Subtype.val (g.symm_apply_apply ⟨x.1, x.2⟩))
      right_inv := fun x => Subtype.ext (congrArg Subtype.val (g.apply_symm_apply ⟨x.1, x.2⟩))
      map_mul' := fun x y =>
        Subtype.ext (congrArg Subtype.val (g.map_mul ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
      map_add' := fun x y =>
        Subtype.ext (congrArg Subtype.val (g.map_add ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
      commutes' := fun b =>
        Subtype.ext (congrArg Subtype.val (g.commutes ⟨b.1, baseField_le_genusField2p p b.2⟩)) }
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

/-- Evaluation of `includeGenusToBaseOcticGal` in $\mathbb{C}$. -/
@[simp]
theorem includeGenusToBaseOcticGal_apply_coe (p : ℕ) (e f u r s sgn : ℤ)
    (g : IntermediateField.extendScalars (genusField2p_le_octicField p e f u r s sgn)
      ≃ₐ[genusField2p p]
      IntermediateField.extendScalars (genusField2p_le_octicField p e f u r s sgn))
    (x : IntermediateField.extendScalars (baseField_le_octicField p e f u r s sgn)) :
    (includeGenusToBaseOcticGal p e f u r s sgn g x : ℂ) = (g ⟨x.1, x.2⟩ : ℂ) := by rfl

/-- `includeGenusToBaseOcticGal` is injective. -/
theorem injective_includeGenusToBaseOcticGal (p : ℕ) (e f u r s sgn : ℤ) :
    Function.Injective (includeGenusToBaseOcticGal p e f u r s sgn) := fun _ _ h => by
  ext x; exact congrArg Subtype.val (AlgEquiv.congr_fun h ⟨x.1, x.2⟩)

private lemma mem_quarticClassField_of_octicAut {p : ℕ} (hp : p.Prime)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (u r s sgn : ℤ)
    (σ : IntermediateField.extendScalars (baseField_le_octicField p e f u r s sgn) ≃ₐ[baseField p]
      IntermediateField.extendScalars (baseField_le_octicField p e f u r s sgn))
    {z : ℂ} (hz : z ∈ quarticClassField p e f) :
    (σ ⟨z, quarticClassField_le_octicField_all p e f u r s sgn hz⟩ : ℂ) ∈
      quarticClassField p e f := by
  have _ : IsGalois ℚ (quarticClassField p e f) := isGalois_quarticClassField_over_rat hp hef
  let ι : quarticClassField p e f →+*
      IntermediateField.extendScalars (baseField_le_octicField p e f u r s sgn) :=
    { toFun := fun y => ⟨y.1, quarticClassField_le_octicField_all p e f u r s sgn y.2⟩,
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let φ : quarticClassField p e f →ₐ[ℚ] ℂ :=
    { (IntermediateField.extendScalars (baseField_le_octicField p e f u r s sgn)).val.toRingHom.comp
        (σ.toRingEquiv.toRingHom.comp ι) with
      commutes' := fun q => congrArg Subtype.val (σ.commutes (algebraMap ℚ (baseField p) q)) }
  exact (AlgHom.fieldRange_of_normal φ).le ⟨⟨z, hz⟩, rfl⟩

/-- Canonical restriction homomorphism $\mathrm{Gal}(K_8 / k) \to \mathrm{Gal}(K / k)$ induced by
the normal intermediate field $k \subseteq K \subseteq K_8$. -/
noncomputable def restrictOcticToQuarticOverBaseField {p : ℕ} (hp : p.Prime)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (u r s sgn : ℤ) :
    (IntermediateField.extendScalars (baseField_le_octicField p e f u r s sgn) ≃ₐ[baseField p]
      IntermediateField.extendScalars (baseField_le_octicField p e f u r s sgn)) →*
    (IntermediateField.extendScalars (baseField_le_quarticClassField p e f) ≃ₐ[baseField p]
      IntermediateField.extendScalars (baseField_le_quarticClassField p e f)) where
  toFun σ :=
    { toFun := fun x =>
        ⟨(σ ⟨x.1, quarticClassField_le_octicField_all p e f u r s sgn x.2⟩).1,
          mem_quarticClassField_of_octicAut hp hef u r s sgn σ x.2⟩
      invFun := fun x =>
        ⟨(σ.symm ⟨x.1, quarticClassField_le_octicField_all p e f u r s sgn x.2⟩).1,
          mem_quarticClassField_of_octicAut hp hef u r s sgn σ.symm x.2⟩
      left_inv := fun x => Subtype.ext (congrArg (·.1)
        (σ.symm_apply_apply ⟨x.1, quarticClassField_le_octicField_all p e f u r s sgn x.2⟩))
      right_inv := fun x => Subtype.ext (congrArg (·.1)
        (σ.apply_symm_apply ⟨x.1, quarticClassField_le_octicField_all p e f u r s sgn x.2⟩))
      map_mul' := fun x y => Subtype.ext (congrArg (·.1)
        (σ.map_mul ⟨x.1, quarticClassField_le_octicField_all p e f u r s sgn x.2⟩
          ⟨y.1, quarticClassField_le_octicField_all p e f u r s sgn y.2⟩))
      map_add' := fun x y => Subtype.ext (congrArg (·.1)
        (σ.map_add ⟨x.1, quarticClassField_le_octicField_all p e f u r s sgn x.2⟩
          ⟨y.1, quarticClassField_le_octicField_all p e f u r s sgn y.2⟩))
      commutes' := fun b => Subtype.ext (congrArg (·.1) (σ.commutes b)) }
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

/-- Evaluation of `restrictOcticToQuarticOverBaseField` in $\mathbb{C}$. -/
@[simp]
theorem restrictOcticToQuarticOverBaseField_apply_coe {p : ℕ} (hp : p.Prime)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (u r s sgn : ℤ)
    (σ : IntermediateField.extendScalars (baseField_le_octicField p e f u r s sgn) ≃ₐ[baseField p]
      IntermediateField.extendScalars (baseField_le_octicField p e f u r s sgn))
    (x : IntermediateField.extendScalars (baseField_le_quarticClassField p e f)) :
    (restrictOcticToQuarticOverBaseField hp hef u r s sgn σ x : ℂ) =
      (σ ⟨x.1, quarticClassField_le_octicField_all p e f u r s sgn x.2⟩ : ℂ) := by rfl

/-- **Generator compatibility across $\mathrm{Gal}(K_8/k) \twoheadrightarrow \mathrm{Gal}(K/k)$ and
$\mathrm{Gal}(K_8/k_{\mathrm{gen}}) \hookrightarrow \mathrm{Gal}(K_8/k)$**: for every generator
$\tau$ of $\mathrm{Gal}(K_8 / k)$, its restriction generates $\mathrm{Gal}(K / k)$ of order $4$,
and $\tau^2$ is the image under `includeGenusToBaseOcticGal` of an order-$4$ generator of
$\mathrm{Gal}(K_8 / k_{\mathrm{gen}})$. -/
theorem restrictOcticToQuarticOverBaseField_generator_and_sq
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f u r s sgn : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e) (hu_pos : 0 < u)
    (hc4 : u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (τ : IntermediateField.extendScalars (baseField_le_octicField p e f u r s sgn) ≃ₐ[baseField p]
      IntermediateField.extendScalars (baseField_le_octicField p e f u r s sgn))
    (hτ : Subgroup.zpowers τ = ⊤) :
    let res := restrictOcticToQuarticOverBaseField hp hef u r s sgn
    let inc := includeGenusToBaseOcticGal p e f u r s sgn
    Subgroup.zpowers (res τ) = ⊤ ∧
      orderOf (res τ) = 4 ∧
      ∃ τ_gen :
          IntermediateField.extendScalars (genusField2p_le_octicField p e f u r s sgn)
            ≃ₐ[genusField2p p]
            IntermediateField.extendScalars (genusField2p_le_octicField p e f u r s sgn),
        inc τ_gen = τ ^ 2 ∧ Subgroup.zpowers τ_gen = ⊤ ∧ orderOf τ_gen = 4 := by
  let E8 := IntermediateField.extendScalars (baseField_le_octicField p e f u r s sgn)
  let EK := IntermediateField.extendScalars (baseField_le_quarticClassField p e f)
  let Egen := IntermediateField.extendScalars (genusField2p_le_octicField p e f u r s sgn)
  let res := restrictOcticToQuarticOverBaseField hp hef u r s sgn
  let inc := includeGenusToBaseOcticGal p e f u r s sgn
  have hrel := relative_finranks_octicField hp hp2 hef he_pos hu_pos hc4 hsgn
  have hfin8 : Module.finrank (baseField p) E8 = 8 := hrel.2.2
  have hfin4_gen : Module.finrank (genusField2p p) Egen = 4 := hrel.2.1
  have hfin4 : Module.finrank (baseField p) EK = 4 :=
    finrank_quarticClassField_over_baseField hp hp2 hef
  have _ : FiniteDimensional (baseField p) E8 := .of_finrank_pos (by rw [hfin8]; decide)
  have _ : FiniteDimensional (genusField2p p) Egen := .of_finrank_pos (by rw [hfin4_gen]; decide)
  have _ : FiniteDimensional (baseField p) EK := .of_finrank_pos (by rw [hfin4]; decide)
  obtain ⟨hgal8, _, _⟩ :=
    nonempty_galoisGroup_octicField_over_baseField_equiv hp hp2 hef he_pos hu_pos hc4 hsgn
  obtain ⟨hgal_gen, _, _⟩ :=
    nonempty_galoisGroup_octicField_over_genusField2p_equiv hp hp2 hef he_pos hu_pos hc4 hsgn
  have _ : IsGalois (baseField p) E8 := hgal8
  have _ : IsGalois (genusField2p p) Egen := hgal_gen
  have _ : IsGalois (baseField p) EK := isGalois_quarticClassField_over_baseField hp hef
  have hcard8 : Nat.card (E8 ≃ₐ[baseField p] E8) = 8 := by rw [IsGalois.card_aut_eq_finrank, hfin8]
  have hcard4 : Nat.card (EK ≃ₐ[baseField p] EK) = 4 := by rw [IsGalois.card_aut_eq_finrank, hfin4]
  have hcard4_gen : Nat.card (Egen ≃ₐ[genusField2p p] Egen) = 4 := by
    rw [IsGalois.card_aut_eq_finrank, hfin4_gen]
  have hord8 : orderOf τ = 8 := by rw [← Nat.card_zpowers, hτ, Subgroup.card_top, hcard8]
  have hord_τ2 : orderOf (τ ^ 2) = 4 := by rw [orderOf_pow, hord8]; decide
  have hsq_ne1 : (res τ) ^ 2 ≠ 1 := fun hsq1 => by
    have hres_τ2 : res (τ ^ 2) = 1 := by rw [map_pow, hsq1]
    let F : IntermediateField (baseField p) E8 :=
      IntermediateField.fixedField (Subgroup.zpowers (τ ^ 2))
    have _ : Module.Free (baseField p) F := Module.Free.of_divisionRing (baseField p) F
    have hfinFE : Module.finrank F E8 = 4 := by
      rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, hord_τ2]
    have hmul := Module.finrank_mul_finrank (baseField p) F E8
    rw [hfinFE, hfin8] at hmul
    have hfix1 : ∀ x : EK,
        (τ ^ 2) ⟨x.1, quarticClassField_le_octicField_all p e f u r s sgn x.2⟩ =
          ⟨x.1, quarticClassField_le_octicField_all p e f u r s sgn x.2⟩ := fun x => by
      have hx := congrArg Subtype.val (AlgEquiv.congr_fun hres_τ2 x)
      rw [restrictOcticToQuarticOverBaseField_apply_coe] at hx
      exact Subtype.ext hx
    have hmemF : ∀ x : EK,
        (⟨x.1, quarticClassField_le_octicField_all p e f u r s sgn x.2⟩ : E8) ∈ F := fun x => by
      rw [IntermediateField.mem_fixedField_iff]
      intro g hg
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
      have hpow : ∀ n : ℕ,
          ((τ ^ 2) ^ n) ⟨x.1, quarticClassField_le_octicField_all p e f u r s sgn x.2⟩ =
            ⟨x.1, quarticClassField_le_octicField_all p e f u r s sgn x.2⟩ := fun n => by
        induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hfix1 x]
      cases m with
      | ofNat n => exact hpow n
      | negSucc n =>
        rw [zpow_negSucc]
        exact (AlgEquiv.symm_apply_eq ((τ ^ 2) ^ (n + 1))).mpr (hpow (n + 1)).symm
    let ι : EK →ₐ[baseField p] F :=
      { toFun := fun x => ⟨⟨x.1, quarticClassField_le_octicField_all p e f u r s sgn x.2⟩, hmemF x⟩,
        map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl,
        commutes' := fun _ => rfl }
    have hle : Module.finrank (baseField p) EK ≤ Module.finrank (baseField p) F :=
      LinearMap.finrank_le_finrank_of_injective (f := ι.toLinearMap) ι.injective
    omega
  have hord_res : orderOf (res τ) = 4 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by rw [← hcard4, pow_card_eq_one']) ?_
    intro q hq hqdvd
    have hle : q ≤ 4 := Nat.le_of_dvd (by decide) hqdvd
    have hge := hq.two_le
    have hq2 : q = 2 := by
      interval_cases q <;> [rfl; norm_num at hqdvd; exact absurd hq (by decide)]
    subst hq2; exact hsq_ne1
  have hres_top : Subgroup.zpowers (res τ) = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord_res, hcard4])
  have hcomm : ∀ a b : E8 ≃ₐ[baseField p] E8, a * b = b * a := fun a b => by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hτ ▸ Subgroup.mem_top a)
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hτ ▸ Subgroup.mem_top b)
    rw [← zpow_add, ← zpow_add, add_comm]
  have _ : inc.range.Normal := ⟨fun n hn g => by
    rwa [show g * n * g⁻¹ = n by rw [hcomm g n, mul_assoc, mul_inv_cancel, mul_one]]⟩
  have hinc_inj := injective_includeGenusToBaseOcticGal p e f u r s sgn
  have hcard_range : Nat.card inc.range = 4 :=
    (Nat.card_congr (Equiv.ofBijective inc.rangeRestrict
      ⟨fun a b h => hinc_inj (congrArg Subtype.val h), inc.rangeRestrict_surjective⟩).symm).trans
      hcard4_gen
  have hquot_card : Nat.card ((E8 ≃ₐ[baseField p] E8) ⧸ inc.range) = 2 := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup inc.range
    rw [hcard8, hcard_range] at hmul
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 4) (hmul.symm.trans (by decide : 8 = 2 * 4))
  have hq_sq1 : (QuotientGroup.mk τ : (E8 ≃ₐ[baseField p] E8) ⧸ inc.range) ^ 2 = 1 := by
    rw [← hquot_card, pow_card_eq_one']
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hq_sq1
  obtain ⟨τ_gen, hτ_gen_eq⟩ := hq_sq1
  have hord_gen : orderOf τ_gen = 4 := by
    rw [← orderOf_injective inc hinc_inj τ_gen, hτ_gen_eq, hord_τ2]
  have htop_gen : Subgroup.zpowers τ_gen = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord_gen, hcard4_gen])
  exact ⟨hres_top, hord_res, τ_gen, hτ_gen_eq, htop_gen, hord_gen⟩

/-- The canonical restriction $\mathrm{Gal}(K_8 / k) \to \mathrm{Gal}(K / k)$ is surjective. -/
theorem surjective_restrictOcticToQuarticOverBaseField
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f u r s sgn : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e) (hu_pos : 0 < u)
    (hc4 : u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    Function.Surjective (restrictOcticToQuarticOverBaseField hp hef u r s sgn) := by
  obtain ⟨_, ⟨⟨τ, hτ_mem⟩⟩, _⟩ :=
    nonempty_galoisGroup_octicField_over_baseField_equiv hp hp2 hef he_pos hu_pos hc4 hsgn
  have hτ_top : Subgroup.zpowers τ = ⊤ :=
    eq_top_iff.mpr fun x _ => Subgroup.mem_zpowers_iff.mpr (hτ_mem x)
  obtain ⟨hres_top, _, _⟩ :=
    restrictOcticToQuarticOverBaseField_generator_and_sq hp hp2 hef he_pos hu_pos hc4 hsgn τ hτ_top
  intro y
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hres_top ▸ Subgroup.mem_top y)
  exact ⟨τ ^ m, map_zpow _ τ m⟩

/-- **Coherent cyclic group equivalences across $k \subseteq k_{\mathrm{gen}} \subseteq K \subseteq
K_8$**: there exist `MulEquiv`s $e_8 : \mathrm{Gal}(K_8/k) \simeq^* C_8$,
$e_4 : \mathrm{Gal}(K/k) \simeq^* C_4$, and $e_{4,\mathrm{gen}} : \mathrm{Gal}(K_8/k_{\mathrm{gen}})
\simeq^* C_4$ commuting with `restrictOcticToQuarticOverBaseField` (via
`ZMod.castHom (4 ∣ 8) (ZMod 4)`) and `includeGenusToBaseOcticGal` (via $x \mapsto 2x \bmod 8$). -/
theorem exists_coherent_galoisGroup_octic_quartic_equivs
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f u r s sgn : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e) (hu_pos : 0 < u)
    (hc4 : u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    let E8 := IntermediateField.extendScalars (baseField_le_octicField p e f u r s sgn)
    let EK := IntermediateField.extendScalars (baseField_le_quarticClassField p e f)
    let Egen := IntermediateField.extendScalars (genusField2p_le_octicField p e f u r s sgn)
    ∃ (e8 : (E8 ≃ₐ[baseField p] E8) ≃* Multiplicative (ZMod 8))
      (e4 : (EK ≃ₐ[baseField p] EK) ≃* Multiplicative (ZMod 4))
      (e4_gen : (Egen ≃ₐ[genusField2p p] Egen) ≃* Multiplicative (ZMod 4)),
      (∀ g : E8 ≃ₐ[baseField p] E8,
        Multiplicative.toAdd (e4 (restrictOcticToQuarticOverBaseField hp hef u r s sgn g)) =
          ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) (Multiplicative.toAdd (e8 g))) ∧
      (∀ h : Egen ≃ₐ[genusField2p p] Egen,
        Multiplicative.toAdd (e8 (includeGenusToBaseOcticGal p e f u r s sgn h)) =
          2 * ((Multiplicative.toAdd (e4_gen h)).val : ZMod 8)) := by
  set E8 := IntermediateField.extendScalars (baseField_le_octicField p e f u r s sgn)
  set EK := IntermediateField.extendScalars (baseField_le_quarticClassField p e f)
  set Egen := IntermediateField.extendScalars (genusField2p_le_octicField p e f u r s sgn)
  have hrel := relative_finranks_octicField hp hp2 hef he_pos hu_pos hc4 hsgn
  have hfin8 : Module.finrank (baseField p) E8 = 8 := hrel.2.2
  have hfin4_gen : Module.finrank (genusField2p p) Egen = 4 := hrel.2.1
  have hfin4 : Module.finrank (baseField p) EK = 4 :=
    finrank_quarticClassField_over_baseField hp hp2 hef
  have _ : FiniteDimensional (baseField p) E8 := .of_finrank_pos (by rw [hfin8]; decide)
  have _ : FiniteDimensional (genusField2p p) Egen := .of_finrank_pos (by rw [hfin4_gen]; decide)
  have _ : FiniteDimensional (baseField p) EK := .of_finrank_pos (by rw [hfin4]; decide)
  obtain ⟨hgal8, ⟨⟨τ, hτ_mem⟩⟩, _⟩ :=
    nonempty_galoisGroup_octicField_over_baseField_equiv hp hp2 hef he_pos hu_pos hc4 hsgn
  obtain ⟨hgal_gen, _, _⟩ :=
    nonempty_galoisGroup_octicField_over_genusField2p_equiv hp hp2 hef he_pos hu_pos hc4 hsgn
  have _ : IsGalois (baseField p) E8 := hgal8
  have _ : IsGalois (genusField2p p) Egen := hgal_gen
  have _ : IsGalois (baseField p) EK := isGalois_quarticClassField_over_baseField hp hef
  have hcard8 : Nat.card (E8 ≃ₐ[baseField p] E8) = 8 := by rw [IsGalois.card_aut_eq_finrank, hfin8]
  have hcard4 : Nat.card (EK ≃ₐ[baseField p] EK) = 4 := by rw [IsGalois.card_aut_eq_finrank, hfin4]
  have hcard4_gen : Nat.card (Egen ≃ₐ[genusField2p p] Egen) = 4 := by
    rw [IsGalois.card_aut_eq_finrank, hfin4_gen]
  have hτ_top : Subgroup.zpowers τ = ⊤ :=
    eq_top_iff.mpr fun x _ => Subgroup.mem_zpowers_iff.mpr (hτ_mem x)
  have hτ_zpow : ∀ x, x ∈ Subgroup.zpowers τ := fun x => hτ_top ▸ Subgroup.mem_top x
  obtain ⟨hres_top, _, τ_gen, hτ_gen_eq, hgen_top, _⟩ :=
    restrictOcticToQuarticOverBaseField_generator_and_sq hp hp2 hef he_pos hu_pos hc4 hsgn τ hτ_top
  have hres_zpow : ∀ x,
      x ∈ Subgroup.zpowers (restrictOcticToQuarticOverBaseField hp hef u r s sgn τ) :=
    fun x => hres_top ▸ Subgroup.mem_top x
  have hgen_zpow : ∀ x, x ∈ Subgroup.zpowers τ_gen := fun x => hgen_top ▸ Subgroup.mem_top x
  refine ⟨(zmodMulEquivOfGenerator hτ_zpow hcard8).symm,
    (zmodMulEquivOfGenerator hres_zpow hcard4).symm,
    (zmodMulEquivOfGenerator hgen_zpow hcard4_gen).symm, ?_, ?_⟩
  · intro g
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hτ_zpow g)
    rw [map_zpow, zmodMulEquivOfGenerator_symm_apply_zpow, zmodMulEquivOfGenerator_symm_apply_zpow]
    simp
  · intro h
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hgen_zpow h)
    have hinc_pow : includeGenusToBaseOcticGal p e f u r s sgn (τ_gen ^ j) = τ ^ (2 * j) := by
      rw [map_zpow, hτ_gen_eq, ← zpow_natCast τ 2, ← zpow_mul]; rfl
    rw [hinc_pow, zmodMulEquivOfGenerator_symm_apply_zpow, zmodMulEquivOfGenerator_symm_apply_zpow]
    change ((2 * j : ℤ) : ZMod 8) = (2 : ZMod 8) * (((j : ZMod 4).val : ℕ) : ZMod 8)
    have hsub : ((j - ((j : ZMod 4).val : ℤ) : ℤ) : ZMod 4) = 0 := by simp
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hsub
    push_cast at hq
    have h2j : 2 * j = 2 * ((j : ZMod 4).val : ℤ) + 8 * q := by omega
    rw [h2j]; push_cast
    have h80 : (8 : ZMod 8) = 0 := rfl
    rw [h80, zero_mul, add_zero]

/-! ### 4. Table 1, Tables 3–4 benchmarks, and dyadic ramification counterexamples -/

private lemma not_isUnramifiedIn_dyadic_of_eisenstein_sqrtTwo
    {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    {L : Type*} [Field L] [NumberField L] [Algebra (baseField p) L]
    (w2 τ a b : 𝓞 L) (hw2 : w2 ^ 2 = 2) (hτ : τ * (τ - w2 * a) = w2 * b)
    (hb : ∀ (Q : Ideal (𝓞 L)), Q.IsPrime → (2 : 𝓞 L) ∈ Q → b ∉ Q)
    (𝔭 : Ideal (𝓞 (baseField p))) [𝔭.IsPrime] [𝔭.LiesOver (Ideal.span {(2 : ℤ)})] :
    ¬ Algebra.IsUnramifiedIn (𝓞 L) 𝔭 := by
  have hp2 : p ≠ 2 := by omega
  have _ : IsScalarTower ℤ (𝓞 (baseField p)) (𝓞 L) :=
    IsScalarTower.of_algebraMap_eq fun n => by simp
  intro hunr
  let p2 : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have _ : p2.IsPrime := (Ideal.span_singleton_prime (by decide)).mpr Int.prime_two
  have hp2_ne : p2 ≠ ⊥ := by simp [p2]
  have h𝔭_ne : 𝔭 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp2_ne 𝔭
  obtain ⟨Q, hQ_prime, hQ_over⟩ := (inferInstance : Nonempty (𝔭.primesOver (𝓞 L)))
  have _ : Q.IsPrime := hQ_prime
  have _ : Q.LiesOver 𝔭 := hQ_over
  have hQ_Z : Q.LiesOver p2 := Ideal.LiesOver.trans Q 𝔭 p2
  have h2_in_Q : (2 : 𝓞 L) ∈ Q := by
    have hmem : (2 : ℤ) ∈ Q.under ℤ := hQ_Z.over ▸ Ideal.mem_span_singleton_self 2
    simpa [Ideal.under] using hmem
  have hQ_ne_bot : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot h𝔭_ne Q
  have hQ_max : Q.IsMaximal := hQ_prime.isMaximal hQ_ne_bot
  have hw2_in_Q : w2 ∈ Q := hQ_prime.mem_of_pow_mem 2 (hw2 ▸ h2_in_Q)
  have hb_notMem : b ∉ Q := hb Q hQ_prime h2_in_Q
  have hprod_in_Q : τ * (τ - w2 * a) ∈ Q := hτ ▸ Ideal.mul_mem_right b Q hw2_in_Q
  have hτ_in_Q : τ ∈ Q := by
    rcases hQ_prime.mem_or_mem hprod_in_Q with h1 | h2
    · exact h1
    · have := add_mem h2 (Ideal.mul_mem_right a Q hw2_in_Q); simpa using this
  have hτa_in_Q : τ - w2 * a ∈ Q := sub_mem hτ_in_Q (Ideal.mul_mem_right a Q hw2_in_Q)
  have hQ2_mul : Q ^ 2 ∣ Ideal.span {w2} * Ideal.span {b} := by
    rw [Ideal.span_singleton_mul_span_singleton, ← hτ, ← Ideal.span_singleton_mul_span_singleton,
      sq]
    exact mul_dvd_mul (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem Q).mpr hτ_in_Q))
      (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem Q).mpr hτa_in_Q))
  have hcop : IsCoprime (Q ^ 2) (Ideal.span {b}) := by
    apply IsCoprime.pow_left; rw [Ideal.isCoprime_iff_sup_eq]; by_contra hne
    have heq : Q = Q ⊔ Ideal.span {b} := hQ_max.eq_of_le hne le_sup_left
    exact hb_notMem ((heq ▸ le_sup_right) (Ideal.mem_span_singleton_self b))
  have hQ4_2 : Q ^ 4 ∣ p2.map (algebraMap ℤ (𝓞 L)) := by
    have hmap2 : p2.map (algebraMap ℤ (𝓞 L)) = (Ideal.span {w2}) ^ 2 := by
      dsimp [p2]; rw [Ideal.map_span, Set.image_singleton, map_ofNat, Ideal.span_singleton_pow, hw2]
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hmap2]
    exact pow_dvd_pow_of_dvd (hcop.dvd_of_dvd_mul_right hQ2_mul) 2
  have hmap2_ne : p2.map (algebraMap ℤ (𝓞 L)) ≠ ⊥ := fun hbot => by
    have h2_mem : (2 : 𝓞 L) ∈ p2.map (algebraMap ℤ (𝓞 L)) := by
      dsimp [p2]; rw [Ideal.map_span, Set.image_singleton, map_ofNat]
      exact Ideal.mem_span_singleton_self _
    have h20 : (2 : 𝓞 L) = 0 := Ideal.mem_bot.mp (hbot ▸ h2_mem)
    exact absurd h20 (by exact_mod_cast (by decide : (2 : ℤ) ≠ 0))
  obtain ⟨J, hJ⟩ := hQ4_2
  have hJ_ne : J ≠ 0 := fun h0 => by rw [h0, mul_zero] at hJ; exact hmap2_ne hJ
  have hcount : 4 ≤
      (UniqueFactorizationMonoid.normalizedFactors (p2.map (algebraMap ℤ (𝓞 L)))).count Q := by
    rw [hJ, UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero 4 hQ_ne_bot) hJ_ne,
      UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_add, Multiset.count_nsmul,
      UniqueFactorizationMonoid.normalizedFactors_irreducible
        (Ideal.prime_of_isPrime hQ_ne_bot hQ_prime).irreducible,
      normalize_eq Q, Multiset.count_singleton_self]
    omega
  have heQ : Q.ramificationIdx ℤ = 𝔭.ramificationIdx ℤ :=
    (TauCeti.RamificationInertia.ramificationIdx_eq_one_iff_ramificationIdx_eq (R := ℤ) 𝔭 Q).mp
      (hunr.ramificationIdx_eq_one hQ_over)
  obtain ⟨θB, hsf, hminB, hgenB, hfd⟩ := baseField_quadratic_setup hp hp4
  have h2_ram : 2 ∈ ramifiedPrimes (baseField p) := by
    rw [TauCeti.Multiquadratic.mem_ramifiedPrimes_iff_dvd_fundamentalDiscriminant hminB hgenB hsf
      Nat.prime_two, hfd]
    exact ⟨4 * (p : ℤ), by ring⟩
  have he𝔭 : 𝔭.ramificationIdx ℤ = 2 :=
    NumberField.ramificationIdx_eq_two_of_mem_ramifiedPrimes (finrank_baseField hp hp2) h2_ram 𝔭
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count p2 Q hmap2_ne, he𝔭] at heQ
  omega

/-- **Table 1 discrepancy at $p = 97$ (`Hcf-2p.tex` L105 vs Proposition 1)**:
Table 1 lists $(p, e, f) = (97, 13, 6)$ in the $h = 2, h^+ = 4$ subtable, where $13 \equiv 1
\pmod 4$ and $4 \nmid 6$ (`¬ IsNormRep 97 13 6`): `quarticClassField 97 13 6` is totally real and
ramifies at every dyadic prime of `baseField 97`. Negating $e$ to $(-13, 6)$ satisfies
`IsNormRep 97 (-13) 6` ($-13 \equiv 3 \pmod 4, 6 \equiv 2 \pmod 4, -13 < 0$) and yields the
totally complex, everywhere finite-prime unramified cyclic quartic extension of `baseField 97`. -/
theorem table1_p97_sign_discrepancy :
    let K_pos := quarticClassField 97 13 6
    let K_neg := quarticClassField 97 (-13) 6
    let EK_neg := IntermediateField.extendScalars (baseField_le_quarticClassField 97 (-13) 6)
    Nat.Prime 97 ∧ 97 % 8 = 1 ∧
      (97 : ℤ) = 13 ^ 2 - 2 * 6 ^ 2 ∧ (13 : ℤ) % 4 = 1 ∧ ¬ ((4 : ℤ) ∣ 6) ∧
      ¬ IsNormRep 97 13 6 ∧ IsTotallyReal K_pos ∧
      (∀ (𝔭 : Ideal (𝓞 (baseField 97))) [𝔭.IsPrime] [𝔭.LiesOver (Ideal.span {(2 : ℤ)})],
        ¬ Algebra.IsUnramifiedIn (𝓞 K_pos) 𝔭) ∧
      IsNormRep 97 (-13) 6 ∧ (-13 : ℤ) < 0 ∧
      IsGalois (baseField 97) EK_neg ∧ Module.finrank (baseField 97) EK_neg = 4 ∧
      Nonempty ((EK_neg ≃ₐ[baseField 97] EK_neg) ≃* Multiplicative (ZMod 4)) ∧
      (∀ (𝔭 : Ideal (𝓞 (baseField 97))) [𝔭.IsPrime], Algebra.IsUnramifiedIn (𝓞 K_neg) 𝔭) ∧
      IsTotallyComplex K_neg := by
  have hp97 : Nat.Prime 97 := by norm_num
  have hef_pos : (97 : ℤ) = 13 ^ 2 - 2 * 6 ^ 2 := by norm_num
  have hef_neg : (97 : ℤ) = (-13) ^ 2 - 2 * 6 ^ 2 := by norm_num
  refine ⟨hp97, by norm_num, hef_pos, by norm_num, by omega,
    fun h => absurd (isNormRep_iff.mp h).2.1 (by omega),
    (isTotallyReal_quarticClassField_iff hp97 (by norm_num) hef_pos).mpr (by norm_num), ?_,
    isNormRep_iff.mpr ⟨hef_neg, by norm_num, by norm_num, by norm_num⟩, by norm_num,
    isGalois_quarticClassField_over_baseField hp97 hef_neg,
    finrank_quarticClassField_over_baseField hp97 (by norm_num) hef_neg,
    nonempty_galoisGroup_quarticClassField_over_baseField_equiv hp97 (by norm_num) hef_neg,
    fun 𝔭 _ => isUnramifiedIn_quarticClassField_over_baseField hp97 (by norm_num) hef_neg
      (by norm_num) (by norm_num) 𝔭,
    (isTotallyComplex_quarticClassField_iff hp97 (by norm_num) hef_neg).mpr (by norm_num)⟩
  intro 𝔭 _ _
  let L := quarticClassField 97 13 6
  let w2L : L := ⟨sqrtTwoC, sqrtTwoC_mem_quarticClassField 97 (by norm_num : (6 : ℤ) ≠ 0)⟩
  let sqaL : L := ⟨sqrtAlphaC 13 6, by
    change sqrtAlphaC 13 6 ∈ quarticClassField 97 13 6
    rw [quarticClassField_def]; exact subset_adjoin ℚ _ (by simp)⟩
  let w2O : 𝓞 L := ⟨w2L, IsIntegral.of_pow two_pos (by
    have h : w2L ^ 2 = algebraMap ℤ L 2 := Subtype.ext sqrtTwoC_sq
    exact h ▸ isIntegral_algebraMap)⟩
  have hw2_sq : w2O ^ 2 = 2 := by ext; exact sqrtTwoC_sq
  let τL : L := (1 - sqaL) / w2L
  let pτ : (𝓞 L)[X] := X ^ 2 - C w2O * X - C (6 + 3 * w2O)
  have hτ_int : IsIntegral (𝓞 L) τL := ⟨pτ, by dsimp [pτ]; monicity!, by
    simp only [pτ, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_ofNat,
      map_add, map_ofNat, map_mul]
    apply Subtype.ext
    change ((1 - sqrtAlphaC 13 6) / sqrtTwoC) ^ 2 -
      sqrtTwoC * ((1 - sqrtAlphaC 13 6) / sqrtTwoC) - (6 + 3 * sqrtTwoC) = 0
    apply mul_left_cancel₀ (pow_ne_zero 2 sqrtTwoC_ne_zero)
    have hdiv1 : sqrtTwoC ^ 2 * ((1 - sqrtAlphaC 13 6) / sqrtTwoC) ^ 2 =
        (1 - sqrtAlphaC 13 6) ^ 2 := by
      rw [← mul_pow, mul_div_cancel₀ _ sqrtTwoC_ne_zero]
    have hdiv2 : sqrtTwoC ^ 2 * (sqrtTwoC * ((1 - sqrtAlphaC 13 6) / sqrtTwoC)) =
        sqrtTwoC ^ 2 * (1 - sqrtAlphaC 13 6) := by
      have h1 : sqrtTwoC * ((1 - sqrtAlphaC 13 6) / sqrtTwoC) = 1 - sqrtAlphaC 13 6 :=
        mul_div_cancel₀ _ sqrtTwoC_ne_zero
      rw [h1]
    calc sqrtTwoC ^ 2 * (((1 - sqrtAlphaC 13 6) / sqrtTwoC) ^ 2 -
            sqrtTwoC * ((1 - sqrtAlphaC 13 6) / sqrtTwoC) - (6 + 3 * sqrtTwoC))
        = (sqrtTwoC ^ 2 * ((1 - sqrtAlphaC 13 6) / sqrtTwoC) ^ 2) -
            (sqrtTwoC ^ 2 * (sqrtTwoC * ((1 - sqrtAlphaC 13 6) / sqrtTwoC))) -
            sqrtTwoC ^ 2 * (6 + 3 * sqrtTwoC) := by ring
      _ = (1 - 2 * sqrtAlphaC 13 6 + (sqrtAlphaC 13 6) ^ 2) -
            sqrtTwoC ^ 2 * (1 - sqrtAlphaC 13 6) - sqrtTwoC ^ 2 * (6 + 3 * sqrtTwoC) := by
            rw [hdiv1, hdiv2]; ring
      _ = sqrtTwoC ^ 2 * 0 := by
            rw [sqrtAlphaC_sq, alphaC_eq, sqrtTwoC_sq]; push_cast; ring⟩
  let τO : 𝓞 L := ⟨τL, isIntegral_trans (R := ℤ) _ hτ_int⟩
  have hτ_eq : τO * (τO - w2O * 1) = w2O * (3 * (1 + w2O)) := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L; apply Subtype.ext
    change ((1 - sqrtAlphaC 13 6) / sqrtTwoC) *
        (((1 - sqrtAlphaC 13 6) / sqrtTwoC) - sqrtTwoC * 1) = sqrtTwoC * (3 * (1 + sqrtTwoC))
    apply mul_left_cancel₀ (pow_ne_zero 2 sqrtTwoC_ne_zero)
    have h1 : sqrtTwoC * ((1 - sqrtAlphaC 13 6) / sqrtTwoC) = 1 - sqrtAlphaC 13 6 :=
      mul_div_cancel₀ _ sqrtTwoC_ne_zero
    calc sqrtTwoC ^ 2 * (((1 - sqrtAlphaC 13 6) / sqrtTwoC) *
            (((1 - sqrtAlphaC 13 6) / sqrtTwoC) - sqrtTwoC * 1))
        = (sqrtTwoC * ((1 - sqrtAlphaC 13 6) / sqrtTwoC)) *
            ((sqrtTwoC * ((1 - sqrtAlphaC 13 6) / sqrtTwoC)) - sqrtTwoC ^ 2) := by ring
      _ = (1 - sqrtAlphaC 13 6) * ((1 - sqrtAlphaC 13 6) - 2) := by rw [h1, sqrtTwoC_sq]
      _ = (sqrtAlphaC 13 6) ^ 2 - 1 := by ring
      _ = sqrtTwoC ^ 2 * (sqrtTwoC * (3 * (1 + sqrtTwoC))) := by
            rw [sqrtAlphaC_sq, alphaC_eq, sqrtTwoC_sq]; push_cast
            linear_combination -6 * sqrtTwoC_sq
  refine not_isUnramifiedIn_dyadic_of_eisenstein_sqrtTwo hp97 (by norm_num) w2O τO 1 (3 * (1 + w2O))
    hw2_sq hτ_eq (fun Q hQp h2Q hbQ => ?_) 𝔭
  have hm3 : (-3 : 𝓞 L) ∈ Q := by
    have hid : (3 * (1 + w2O)) * (1 - w2O) = (-3 : 𝓞 L) := by linear_combination -3 * hw2_sq
    exact hid ▸ Ideal.mul_mem_right (1 - w2O) Q hbQ
  have h1Q : (1 : 𝓞 L) ∈ Q := by
    have hid : (1 : 𝓞 L) = 2 * (2 : 𝓞 L) + (-3 : 𝓞 L) := by norm_num
    rw [hid]; exact add_mem (Ideal.mul_mem_left Q 2 h2Q) hm3
  exact hQp.ne_top (Ideal.eq_top_of_isUnit_mem Q h1Q isUnit_one)

/-- Verification of the nine normalized rows of Table 1 (`Hcf-2p.tex` L99–119):
for $(p, e, f) \in \{(17, -5, 2), (73, -9, 2), (89, -17, 10), (193, -29, 18)\}$ ($e < 0$), $K$ is a
totally complex unramified cyclic quartic extension of $k$; for $(p, e, f) \in \{(41, 7, 2),
(113, 11, 2), (137, 23, 14), (257, 35, 22), (313, 31, 18)\}$ ($e > 0$), $K$ is a totally real
unramified cyclic quartic extension of $k$, and for $p \in \{41, 137, 313\}$ ($e \equiv 7 \pmod 8$),
$8 \nmid |\mathrm{Cl}^+(k)|$. -/
theorem table1_normalized_benchmarks :
    let checkNeg (p : ℕ) (e f : ℤ) : Prop :=
      p.Prime ∧ IsNormRep p e f ∧
        (∀ (𝔭 : Ideal (𝓞 (baseField p))) [𝔭.IsPrime],
          Algebra.IsUnramifiedIn (𝓞 (quarticClassField p e f)) 𝔭) ∧
        IsTotallyComplex (quarticClassField p e f)
    let checkPos (p : ℕ) (e f : ℤ) : Prop :=
      p.Prime ∧ IsNormRep p e f ∧
        (∀ (𝔭 : Ideal (𝓞 (baseField p))) [𝔭.IsPrime],
          Algebra.IsUnramifiedIn (𝓞 (quarticClassField p e f)) 𝔭) ∧
        IsTotallyReal (quarticClassField p e f)
    checkNeg 17 (-5) 2 ∧ checkNeg 73 (-9) 2 ∧ checkNeg 89 (-17) 10 ∧ checkNeg 193 (-29) 18 ∧
      checkPos 41 7 2 ∧ checkPos 113 11 2 ∧ checkPos 137 23 14 ∧ checkPos 257 35 22 ∧
      checkPos 313 31 18 ∧
      ¬ 8 ∣ Nat.card (NumberField.NarrowClassGroup (baseField 41)) ∧
      ¬ 8 ∣ Nat.card (NumberField.NarrowClassGroup (baseField 137)) ∧
      ¬ 8 ∣ Nat.card (NumberField.NarrowClassGroup (baseField 313)) := by
  let mkNeg : ∀ {p : ℕ} {e f : ℤ}, p.Prime →
      (p % 8 = 1 ∧ (p : ℤ) = e ^ 2 - 2 * f ^ 2 ∧ e % 4 = 3 ∧ f % 4 = 2 ∧ 0 < f ∧ e < 0) →
      p.Prime ∧ IsNormRep p e f ∧
        (∀ (𝔭 : Ideal (𝓞 (baseField p))) [𝔭.IsPrime],
          Algebra.IsUnramifiedIn (𝓞 (quarticClassField p e f)) 𝔭) ∧
        IsTotallyComplex (quarticClassField p e f) :=
    fun hp ⟨hp8, hef, he4, hf4, hf, he⟩ => ⟨hp, isNormRep_iff.mpr ⟨hef, he4, hf4, hf⟩,
      fun 𝔭 _ => isUnramifiedIn_quarticClassField_over_baseField hp hp8 hef he4 hf4 𝔭,
      (isTotallyComplex_quarticClassField_iff hp (by omega) hef).mpr he⟩
  let mkPos : ∀ {p : ℕ} {e f : ℤ}, p.Prime →
      (p % 8 = 1 ∧ (p : ℤ) = e ^ 2 - 2 * f ^ 2 ∧ e % 4 = 3 ∧ f % 4 = 2 ∧ 0 < f ∧ 0 < e) →
      p.Prime ∧ IsNormRep p e f ∧
        (∀ (𝔭 : Ideal (𝓞 (baseField p))) [𝔭.IsPrime],
          Algebra.IsUnramifiedIn (𝓞 (quarticClassField p e f)) 𝔭) ∧
        IsTotallyReal (quarticClassField p e f) :=
    fun hp ⟨hp8, hef, he4, hf4, hf, he⟩ => ⟨hp, isNormRep_iff.mpr ⟨hef, he4, hf4, hf⟩,
      fun 𝔭 _ => isUnramifiedIn_quarticClassField_over_baseField hp hp8 hef he4 hf4 𝔭,
      (isTotallyReal_quarticClassField_iff hp (by omega) hef).mpr he⟩
  exact ⟨mkNeg (by norm_num) (by norm_num), mkNeg (by norm_num) (by norm_num),
    mkNeg (by norm_num) (by norm_num), mkNeg (by norm_num) (by norm_num),
    mkPos (by norm_num) (by norm_num), mkPos (by norm_num) (by norm_num),
    mkPos (by norm_num) (by norm_num), mkPos (by norm_num) (by norm_num),
    mkPos (by norm_num) (by norm_num),
    not_eight_dvd_card_narrowClassGroup_of_mod_eight_eq_seven (e := 7) (f := 2) (by norm_num)
      (by norm_num) (isNormRep_iff.mpr (by norm_num)) (by norm_num) (by norm_num),
    not_eight_dvd_card_narrowClassGroup_of_mod_eight_eq_seven (e := 23) (f := 14) (by norm_num)
      (by norm_num) (isNormRep_iff.mpr (by norm_num)) (by norm_num) (by norm_num),
    not_eight_dvd_card_narrowClassGroup_of_mod_eight_eq_seven (e := 31) (f := 18) (by norm_num)
      (by norm_num) (isNormRep_iff.mpr (by norm_num)) (by norm_num) (by norm_num)⟩

private lemma octicBenchmark_step {p : ℕ} {e f u r s sgn : ℤ}
    (hp : p.Prime) (hp8 : p % 8 = 1) (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2)
    (he_pos : 0 < e) (hu_pos : 0 < u) (he8 : e % 8 = 3) (hf4 : f % 4 = 2)
    (hc4 : u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2)
    (hprim : Int.gcd u (Int.gcd r s) = 1) (hsgn : sgn = 1 ∨ sgn = -1)
    (hcond : (u + r + s + f / 2) % 4 = (1 + sgn) % 4) :
    let E8 := IntermediateField.extendScalars (baseField_le_octicField p e f u r s sgn)
    IsGalois (baseField p) E8 ∧
      Module.finrank (baseField p) E8 = 8 ∧
      Nonempty ((E8 ≃ₐ[baseField p] E8) ≃* Multiplicative (ZMod 8)) ∧
      ∀ (𝔭 : Ideal (𝓞 (baseField p))) [𝔭.IsPrime],
        Algebra.IsUnramifiedIn (𝓞 (octicField p e f u r s sgn)) 𝔭 := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨hgal8, _, heqv8⟩ :=
    nonempty_galoisGroup_octicField_over_baseField_equiv hp hp2 hef he_pos hu_pos hc4 hsgn
  exact ⟨hgal8, (relative_finranks_octicField hp hp2 hef he_pos hu_pos hc4 hsgn).2.2, heqv8,
    fun 𝔭 _ => isUnramifiedIn_octicField_over_baseField hp hp8 hef he_pos hu_pos he8 hf4 hc4 hprim
      hsgn hcond 𝔭⟩

/-- **Table 3 benchmarks (`\label{Tab3}`, `Hcf-2p.tex` L410–428)**: for all six primes
$p \in \{113, 1201, 1217, 1601, 1777, 2113\}$ with $\varepsilon = 1 + \sqrt{2}$ (`sgn = 1`),
`octicField p e f u r s 1` is a totally real cyclic octic extension of `baseField p` unramified at
all finite primes. -/
theorem table3_totallyReal_octic_benchmarks :
    let isRealOctic (p : ℕ) (e f u r s : ℤ) : Prop :=
      let E8 := IntermediateField.extendScalars (baseField_le_octicField p e f u r s 1)
      p.Prime ∧ IsGalois (baseField p) E8 ∧ Module.finrank (baseField p) E8 = 8 ∧
        Nonempty ((E8 ≃ₐ[baseField p] E8) ≃* Multiplicative (ZMod 8)) ∧
        (∀ (𝔭 : Ideal (𝓞 (baseField p))) [𝔭.IsPrime],
          Algebra.IsUnramifiedIn (𝓞 (octicField p e f u r s 1)) 𝔭) ∧
        IsTotallyReal (octicField p e f u r s 1)
    isRealOctic 113 11 2 5 1 (-1) ∧
      isRealOctic 1201 43 18 37 7 (-3) ∧
      isRealOctic 1217 35 2 19 3 (-1) ∧
      isRealOctic 1601 67 38 7 1 (-1) ∧
      isRealOctic 1777 43 6 47 5 3 ∧
      isRealOctic 2113 99 62 7 1 (-1) := by
  let row : ∀ {p : ℕ} {e f u r s : ℤ}, p.Prime →
      (p % 8 = 1 ∧ (p : ℤ) = e ^ 2 - 2 * f ^ 2 ∧ 0 < e ∧ 0 < u ∧ e % 8 = 3 ∧ f % 4 = 2 ∧
        u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2 ∧
        Int.gcd u (Int.gcd r s) = 1 ∧ (u + r + s + f / 2) % 4 = (1 + (1 : ℤ)) % 4) →
      let E8 := IntermediateField.extendScalars (baseField_le_octicField p e f u r s 1)
      p.Prime ∧ IsGalois (baseField p) E8 ∧ Module.finrank (baseField p) E8 = 8 ∧
        Nonempty ((E8 ≃ₐ[baseField p] E8) ≃* Multiplicative (ZMod 8)) ∧
        (∀ (𝔭 : Ideal (𝓞 (baseField p))) [𝔭.IsPrime],
          Algebra.IsUnramifiedIn (𝓞 (octicField p e f u r s 1)) 𝔭) ∧
        IsTotallyReal (octicField p e f u r s 1) :=
    fun hp ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => by
      obtain ⟨g1, g2, g3, g4⟩ := octicBenchmark_step hp h1 h2 h3 h4 h5 h6 h7 h8 (Or.inl rfl) h9
      exact ⟨hp, g1, g2, g3, g4, isTotallyReal_octicField_plus hp h2 h3 h4 h7⟩
  exact ⟨row (by norm_num) (by norm_num), row (by norm_num) (by norm_num),
    row (by norm_num) (by norm_num), row (by norm_num) (by norm_num),
    row (by norm_num) (by norm_num), row (by norm_num) (by norm_num)⟩

/-- **Table 4 benchmarks (`\label{Tab4}`, `Hcf-2p.tex` L431–454)**: for all nine primes
$p \in \{257, 337, 353, 577, 593, 881, 1153, 1249, 1553\}$ with $\varepsilon = 1 - \sqrt{2}$
(`sgn = -1`), `octicField p e f u r s (-1)` is a totally complex cyclic octic extension of
`baseField p` unramified at all finite primes. -/
theorem table4_totallyComplex_octic_benchmarks :
    let isComplexOctic (p : ℕ) (e f u r s : ℤ) : Prop :=
      let E8 := IntermediateField.extendScalars (baseField_le_octicField p e f u r s (-1))
      p.Prime ∧ IsGalois (baseField p) E8 ∧ Module.finrank (baseField p) E8 = 8 ∧
        Nonempty ((E8 ≃ₐ[baseField p] E8) ≃* Multiplicative (ZMod 8)) ∧
        (∀ (𝔭 : Ideal (𝓞 (baseField p))) [𝔭.IsPrime],
          Algebra.IsUnramifiedIn (𝓞 (octicField p e f u r s (-1))) 𝔭) ∧
        IsTotallyComplex (octicField p e f u r s (-1))
    isComplexOctic 257 35 22 11 3 (-1) ∧
      isComplexOctic 337 27 14 5 1 (-1) ∧
      isComplexOctic 353 19 2 7 1 (-1) ∧
      isComplexOctic 577 35 18 13 3 (-1) ∧
      isComplexOctic 593 59 38 5 1 (-1) ∧
      isComplexOctic 881 43 22 23 5 (-3) ∧
      isComplexOctic 1153 35 6 9 1 (-1) ∧
      isComplexOctic 1249 51 26 7 1 (-1) ∧
      isComplexOctic 1553 91 58 35 7 (-3) := by
  let row : ∀ {p : ℕ} {e f u r s : ℤ}, p.Prime →
      (p % 8 = 1 ∧ (p : ℤ) = e ^ 2 - 2 * f ^ 2 ∧ 0 < e ∧ 0 < u ∧ e % 8 = 3 ∧ f % 4 = 2 ∧
        u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2 ∧
        Int.gcd u (Int.gcd r s) = 1 ∧ (u + r + s + f / 2) % 4 = (1 + (-1 : ℤ)) % 4) →
      let E8 := IntermediateField.extendScalars (baseField_le_octicField p e f u r s (-1))
      p.Prime ∧ IsGalois (baseField p) E8 ∧ Module.finrank (baseField p) E8 = 8 ∧
        Nonempty ((E8 ≃ₐ[baseField p] E8) ≃* Multiplicative (ZMod 8)) ∧
        (∀ (𝔭 : Ideal (𝓞 (baseField p))) [𝔭.IsPrime],
          Algebra.IsUnramifiedIn (𝓞 (octicField p e f u r s (-1))) 𝔭) ∧
        IsTotallyComplex (octicField p e f u r s (-1)) :=
    fun hp ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => by
      obtain ⟨g1, g2, g3, g4⟩ := octicBenchmark_step hp h1 h2 h3 h4 h5 h6 h7 h8 (Or.inr rfl) h9
      exact ⟨hp, g1, g2, g3, g4, isTotallyComplex_octicField_minus hp h2 h3 h4 h7⟩
  exact ⟨row (by norm_num) (by norm_num), row (by norm_num) (by norm_num),
    row (by norm_num) (by norm_num), row (by norm_num) (by norm_num),
    row (by norm_num) (by norm_num), row (by norm_num) (by norm_num),
    row (by norm_num) (by norm_num), row (by norm_num) (by norm_num),
    row (by norm_num) (by norm_num)⟩

/-- **Composite-$e$ denominator-clearing benchmark at $p = 2593$ (`Hcf-2p.tex` L361–371)**:
for $p = 2593 = 51^2 - 2 \cdot 2^2$ ($e = 51 = 3 \cdot 17$), clearing the denominator $g = 3$ of
$(u, t, s) = (19, 115, -1)$ yields $(gu, gr, gs) = (57, 7, -3)$, and
`octicField 2593 51 2 57 7 (-3) 1` is a totally real cyclic octic extension of `baseField 2593`
unramified at all finite primes. -/
theorem p2593_octicField_unramified :
    let E8 := IntermediateField.extendScalars (baseField_le_octicField 2593 51 2 57 7 (-3) 1)
    Nat.Prime 2593 ∧ IsGalois (baseField 2593) E8 ∧ Module.finrank (baseField 2593) E8 = 8 ∧
      Nonempty ((E8 ≃ₐ[baseField 2593] E8) ≃* Multiplicative (ZMod 8)) ∧
      (∀ (𝔭 : Ideal (𝓞 (baseField 2593))) [𝔭.IsPrime],
        Algebra.IsUnramifiedIn (𝓞 (octicField 2593 51 2 57 7 (-3) 1)) 𝔭) ∧
      IsTotallyReal (octicField 2593 51 2 57 7 (-3) 1) := by
  have hp : Nat.Prime 2593 := by norm_num
  have hef : (2593 : ℤ) = 51 ^ 2 - 2 * 2 ^ 2 := by norm_num
  have hc4 : (57 : ℤ) ^ 2 = 51 * 7 ^ 2 + 4 * 2 * 7 * (-3) + 2 * 51 * (-3) ^ 2 := by norm_num
  obtain ⟨g1, g2, g3, g4⟩ := octicBenchmark_step hp (by norm_num) hef (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hc4 (by norm_num) (Or.inl rfl) (by norm_num)
  exact ⟨hp, g1, g2, g3, g4, isTotallyReal_octicField_plus hp hef (by norm_num) (by norm_num) hc4⟩

/-- **Counterexample witness (`u < 0` with $\varepsilon = 1 + \sqrt{2}$ for $p = 113$)**:
for $p = 113, e = 11, f = 2$ (where $h(k) = 8 \equiv 0 \pmod 8$), taking the negative-$u$ primitive
solution $(u, r, s) = (-5, 1, -1)$ with $\varepsilon = 1 + \sqrt{2}$ (`sgn = 1`) violates the dyadic
congruence ($(-5 + 1 + (-1) + 1) \bmod 4 = 0 \neq 2$), flips `octicField 113 11 2 (-5) 1 (-1) 1` to
a **totally complex** field, and **ramifies at every dyadic prime** of `baseField 113`. -/
theorem counterexample_p113_neg_u_ramifies_at_two :
    ((-5 : ℤ) ^ 2 = 11 * (1 : ℤ) ^ 2 + 4 * 2 * 1 * (-1) + 2 * 11 * (-1) ^ 2) ∧
      Int.gcd (-5) (Int.gcd 1 (-1)) = 1 ∧
      ((-5 + 1 + (-1) + (2 : ℤ) / 2) % 4 ≠ (1 + 1) % 4) ∧
      IsTotallyComplex (octicField 113 11 2 (-5) 1 (-1) 1) ∧
      ∀ (𝔭 : Ideal (𝓞 (baseField 113))) [𝔭.IsPrime] [𝔭.LiesOver (Ideal.span {(2 : ℤ)})],
        ¬ Algebra.IsUnramifiedIn (𝓞 (octicField 113 11 2 (-5) 1 (-1) 1)) 𝔭 := by
  have hp113 : Nat.Prime 113 := by norm_num
  have hef113 : (113 : ℤ) = 11 ^ 2 - 2 * 2 ^ 2 := by norm_num
  have hc4_pos : (5 : ℤ) ^ 2 = 11 * (-1 : ℤ) ^ 2 + 4 * 2 * (-1) * 1 + 2 * 11 * 1 ^ 2 := by norm_num
  have hsqrt_eq : sqrtOcticC 11 2 (-5) 1 (-1) 1 =
      (1 + sqrtTwoC) * sqrtOcticC 11 2 5 (-1) 1 (-1) := by
    have hu_pos : (0 : ℝ) < 1 + Real.sqrt 2 := by positivity
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hrad : octicRadicandReal1 11 2 (-5) 1 (-1) 1 =
        (1 + Real.sqrt 2) ^ 2 * octicRadicandReal1 11 2 5 (-1) 1 (-1) := by
      rw [octicRadicandReal1_def, octicRadicandReal1_def, octicRawReal1_def, octicRawReal1_def]
      push_cast
      linear_combination
        (5 * Real.sqrt 2 * (Real.sqrt 2 + 1) +
          ((Real.sqrt 2) ^ 2 - 1) * Real.sqrt (alphaReal 11 2)) * h2
    rw [sqrtOcticC_def, sqrtOcticC_def, hrad, cSqrtReal_sq_pos_mul hu_pos, sqrtTwoC_def]
    push_cast; rfl
  have h1w2_ne : (1 : ℂ) + sqrtTwoC ≠ 0 := by
    rw [sqrtTwoC_def, ← Complex.ofReal_one, ← Complex.ofReal_add, ne_eq, Complex.ofReal_eq_zero]
    positivity
  have hfield_eq : octicField 113 11 2 (-5) 1 (-1) 1 = octicField 113 11 2 5 (-1) 1 (-1) := by
    apply le_antisymm <;> rw [octicField_def, adjoin_le_iff] <;>
      rintro z (rfl | rfl | rfl | rfl)
    · rw [octicField_def]; exact subset_adjoin ℚ _ (by simp)
    · rw [octicField_def]; exact subset_adjoin ℚ _ (by simp)
    · rw [octicField_def]; exact subset_adjoin ℚ _ (by simp)
    · rw [hsqrt_eq]
      refine mul_mem (add_mem (one_mem _) ?_) ?_ <;>
        (rw [octicField_def]; exact subset_adjoin ℚ _ (by simp))
    · rw [octicField_def]; exact subset_adjoin ℚ _ (by simp)
    · rw [octicField_def]; exact subset_adjoin ℚ _ (by simp)
    · rw [octicField_def]; exact subset_adjoin ℚ _ (by simp)
    · rw [show sqrtOcticC 11 2 5 (-1) 1 (-1) = sqrtOcticC 11 2 (-5) 1 (-1) 1 / (1 + sqrtTwoC) by
        rw [hsqrt_eq, mul_div_cancel_left₀ _ h1w2_ne]]
      refine div_mem ?_ (add_mem (one_mem _) ?_) <;>
        (rw [octicField_def]; exact subset_adjoin ℚ _ (by simp))
  have hTC : IsTotallyComplex (octicField 113 11 2 (-5) 1 (-1) 1) := by
    have hTC' := isTotallyComplex_octicField_minus hp113 hef113 (by norm_num) (by norm_num) hc4_pos
    exact hfield_eq.symm ▸ hTC'
  refine ⟨by norm_num, by norm_num, by omega, hTC, ?_⟩
  intro 𝔭 _ _
  let K := quarticClassField 113 11 2
  let L := octicField 113 11 2 (-5) 1 (-1) 1
  obtain ⟨μm, xO, qO, hμm_coe, hxq⟩ :=
    octicRadicand_sq_congr_mod_four (u := -5) (r := 1) (s := -1) hp113 hef113 (by norm_num)
      (by norm_num) (by norm_num) ⟨-3, by norm_num⟩ ⟨0, by norm_num⟩ ⟨-1, by norm_num⟩
      (Or.inr rfl) (by norm_num)
  let w2K : 𝓞 K := ⟨⟨sqrtTwoC, sqrtTwoC_mem_quarticClassField 113 (by norm_num : (2 : ℤ) ≠ 0)⟩,
    IsIntegral.of_pow two_pos (by
      have h :
          (⟨sqrtTwoC, sqrtTwoC_mem_quarticClassField 113 (by norm_num : (2 : ℤ) ≠ 0)⟩ : K) ^ 2 =
            algebraMap ℤ K 2 := Subtype.ext sqrtTwoC_sq
      exact h ▸ isIntegral_algebraMap)⟩
  have hw2K_sq : w2K ^ 2 = 2 := by ext; exact sqrtTwoC_sq
  have hw2K_C : ((w2K : K) : ℂ) = sqrtTwoC := rfl
  let μp : 𝓞 K := -(1 + w2K) ^ 2 * μm
  have hμp_C : ((μp : K) : ℂ) = octicRadicandC 11 2 (-5) 1 (-1) 1 := by
    change -((1 + ((w2K : K) : ℂ)) ^ 2) * ((μm : K) : ℂ) = _
    rw [hw2K_C, hμm_coe, octicRadicandC_eq (by norm_num) hp113 hef113,
      octicRadicandC_eq (by norm_num) hp113 hef113]
    push_cast
    linear_combination
      ((-5 * sqrtTwoC + (1 + -1 * sqrtTwoC) * sqrtAlphaC 11 2) * (1 + sqrtTwoC)) * sqrtTwoC_sq
  let uO : 𝓞 K := (1 + w2K) * xO ^ 2 - (1 + w2K) ^ 2 * w2K * qO
  have hdiffK : xO ^ 2 - μp = 2 * w2K * uO := by
    have hμm_eq : μm = xO ^ 2 - 4 * qO := by linear_combination -hxq
    dsimp [μp, uO]; rw [hμm_eq]
    linear_combination (-xO ^ 2 + 2 * (1 + w2K) ^ 2 * qO) * hw2K_sq
  let w2L : 𝓞 L := algebraMap (𝓞 K) (𝓞 L) w2K
  let xL : 𝓞 L := algebraMap (𝓞 K) (𝓞 L) xO
  let uL : 𝓞 L := algebraMap (𝓞 K) (𝓞 L) uO
  have hw2L_sq : w2L ^ 2 = 2 := by dsimp [w2L]; rw [← map_pow, hw2K_sq, map_ofNat]
  let γ : L := ⟨sqrtOcticC 11 2 (-5) 1 (-1) 1, by
    change sqrtOcticC 11 2 (-5) 1 (-1) 1 ∈ octicField 113 11 2 (-5) 1 (-1) 1
    rw [octicField_def]; exact subset_adjoin ℚ _ (by simp)⟩
  have hγ_sq : γ ^ 2 = algebraMap (𝓞 K) L μp := by
    apply Subtype.ext; change (sqrtOcticC 11 2 (-5) 1 (-1) 1) ^ 2 = ((μp : K) : ℂ)
    rw [sqrtOcticC_sq, hμp_C]
  have hw2L_ne : (w2L : L) ≠ 0 := fun h0 => sqrtTwoC_ne_zero (congrArg Subtype.val h0)
  let τL : L := ((xL : L) - γ) / (w2L : L)
  have hτL_eq : τL * (τL - (w2L : L) * (xL : L)) = (w2L : L) * (-(uL : L)) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hw2L_ne)
    have h1 : (w2L : L) * τL = (xL : L) - γ := mul_div_cancel₀ _ hw2L_ne
    have hw2_2 : (w2L : L) ^ 2 = 2 := by
      have h := congrArg (algebraMap (𝓞 L) L) hw2L_sq
      rw [map_pow, map_ofNat] at h; exact h
    have hdiffL : (xL : L) ^ 2 - γ ^ 2 = 2 * (w2L : L) * (uL : L) := by
      rw [hγ_sq]
      change (algebraMap (𝓞 K) L xO) ^ 2 - algebraMap (𝓞 K) L μp =
        2 * algebraMap (𝓞 K) L w2K * algebraMap (𝓞 K) L uO
      simpa only [map_sub, map_pow, map_mul, map_ofNat] using congrArg (algebraMap (𝓞 K) L) hdiffK
    calc (w2L : L) ^ 2 * (τL * (τL - (w2L : L) * (xL : L)))
        = ((w2L : L) * τL) * (((w2L : L) * τL) - (w2L : L) ^ 2 * (xL : L)) := by ring
      _ = ((xL : L) - γ) * ((xL : L) - γ - 2 * (xL : L)) := by rw [h1, hw2_2]
      _ = -((xL : L) ^ 2 - γ ^ 2) := by ring
      _ = (w2L : L) ^ 2 * ((w2L : L) * (-(uL : L))) := by rw [hdiffL, hw2_2]; ring
  let pτ : (𝓞 L)[X] := X ^ 2 - C (w2L * xL) * X + C (w2L * uL)
  have hτ_int : IsIntegral (𝓞 L) τL := ⟨pτ, by dsimp [pτ]; monicity!, by
    simp only [pτ, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, map_mul]
    linear_combination hτL_eq⟩
  let τO : 𝓞 L := ⟨τL, isIntegral_trans (R := ℤ) _ hτ_int⟩
  have hτO_eq : τO * (τO - w2L * xL) = w2L * (-uL) := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    simp only [map_mul, map_sub, map_neg]
    exact hτL_eq
  refine not_isUnramifiedIn_dyadic_of_eisenstein_sqrtTwo hp113 (by norm_num) w2L τO xL (-uL)
    hw2L_sq hτO_eq (fun Q hQp h2Q hbuQ => ?_) 𝔭
  have hw2Q : w2L ∈ Q := hQp.mem_of_pow_mem 2 (hw2L_sq ▸ h2Q)
  have huLQ : uL ∈ Q := (Ideal.neg_mem_iff Q).mp hbuQ
  have h1w2_x2_Q : (1 + w2L) * xL ^ 2 ∈ Q := by
    have hEq : (1 + w2L) * xL ^ 2 =
        uL + (1 + w2L) ^ 2 * w2L * algebraMap (𝓞 K) (𝓞 L) qO := by
      dsimp [uL, uO, w2L, xL]; simp only [map_sub, map_mul, map_add, map_one, map_pow]; ring
    rw [hEq]; exact add_mem huLQ (Ideal.mul_mem_right _ Q (Ideal.mul_mem_left Q _ hw2Q))
  have hx2Q : xL ^ 2 ∈ Q := by
    have hm := Ideal.mul_mem_left Q (1 - w2L) h1w2_x2_Q
    have hunit : (1 - w2L) * ((1 + w2L) * xL ^ 2) = -xL ^ 2 := by
      linear_combination -(xL ^ 2) * hw2L_sq
    rw [hunit] at hm; exact (Ideal.neg_mem_iff Q).mp hm
  have hμm_Q : algebraMap (𝓞 K) (𝓞 L) μm ∈ Q := by
    have hEq : algebraMap (𝓞 K) (𝓞 L) μm =
        xL ^ 2 - 2 * (2 : 𝓞 L) * algebraMap (𝓞 K) (𝓞 L) qO := by
      have h1 : μm = xO ^ 2 - 2 * 2 * qO := by linear_combination -hxq
      simpa only [xL, map_sub, map_pow, map_mul, map_ofNat] using
        congrArg (algebraMap (𝓞 K) (𝓞 L)) h1
    rw [hEq]; exact sub_mem hx2Q (Ideal.mul_mem_right _ Q (Ideal.mul_mem_left Q 2 h2Q))
  let sqaK : 𝓞 K := ⟨⟨sqrtAlphaC 11 2, by
    change sqrtAlphaC 11 2 ∈ quarticClassField 113 11 2
    rw [quarticClassField_def]; exact subset_adjoin ℚ _ (by simp)⟩,
    isIntegral_trans (R := ℤ) _ (IsIntegral.of_pow two_pos (by
      have h : (⟨sqrtAlphaC 11 2, by
          change sqrtAlphaC 11 2 ∈ quarticClassField 113 11 2
          rw [quarticClassField_def]; exact subset_adjoin ℚ _ (by simp)⟩ : K) ^ 2 =
          algebraMap (𝓞 K) K (11 + 2 * w2K) := by
        apply Subtype.ext; change (sqrtAlphaC 11 2) ^ 2 = 11 + 2 * sqrtTwoC
        rw [sqrtAlphaC_sq, alphaC_eq]; push_cast; rfl
      exact h ▸ isIntegral_algebraMap))⟩
  let sqapK : 𝓞 K := ⟨⟨sqrtAlphaConjC 11 2,
    sqrtAlphaConjC_mem_quarticClassField hef113 (by norm_num : (2 : ℤ) ≠ 0)⟩,
    isIntegral_trans (R := ℤ) _ (IsIntegral.of_pow two_pos (by
      have h : (⟨sqrtAlphaConjC 11 2,
          sqrtAlphaConjC_mem_quarticClassField hef113 (by norm_num : (2 : ℤ) ≠ 0)⟩ : K) ^ 2 =
          algebraMap (𝓞 K) K (11 - 2 * w2K) := by
        apply Subtype.ext; change (sqrtAlphaConjC 11 2) ^ 2 = 11 - 2 * sqrtTwoC
        rw [sqrtAlphaConjC_sq, alphaConjC_eq]; push_cast; rfl
      exact h ▸ isIntegral_algebraMap))⟩
  let restO : 𝓞 K :=
    ((-5 * w2K - (1 - w2K) * sqaK) * (1 - w2K)) *
      (((5 * w2K + (1 + w2K) * sqapK) * (1 + w2K)) *
        ((5 * w2K - (1 + w2K) * sqapK) * (1 + w2K)))
  have hnorm113 : μm * restO = (113 : 𝓞 K) := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K; apply Subtype.ext
    change ((μm : K) : ℂ) * ((restO : K) : ℂ) = 113
    have hrest_C : ((restO : K) : ℂ) =
        ((-5 * sqrtTwoC - (1 - sqrtTwoC) * sqrtAlphaC 11 2) * (1 - sqrtTwoC)) *
          (((5 * sqrtTwoC + (1 + sqrtTwoC) * sqrtAlphaConjC 11 2) * (1 + sqrtTwoC)) *
            ((5 * sqrtTwoC - (1 + sqrtTwoC) * sqrtAlphaConjC 11 2) * (1 + sqrtTwoC))) := by
      dsimp [restO]; push_cast; rfl
    rw [hμm_coe, octicRadicandC_eq (by norm_num) hp113 hef113, hrest_C]
    push_cast
    have hp13 : (-5 * sqrtTwoC + (1 + -1 * sqrtTwoC) * sqrtAlphaC 11 2) *
        (-5 * sqrtTwoC - (1 - sqrtTwoC) * sqrtAlphaC 11 2) =
        (sqrtAlphaConjC 11 2) ^ 2 * (1 + sqrtTwoC) ^ 2 := by
      calc _ = (-5 * sqrtTwoC) ^ 2 - (1 - sqrtTwoC) ^ 2 * (sqrtAlphaC 11 2) ^ 2 := by ring
        _ = _ := by
          rw [sqrtAlphaC_sq, sqrtAlphaConjC_sq, alphaC_eq, alphaConjC_eq]; push_cast
          linear_combination 11 * sqrtTwoC_sq
    have hp24 : (5 * sqrtTwoC + (1 + sqrtTwoC) * sqrtAlphaConjC 11 2) *
        (5 * sqrtTwoC - (1 + sqrtTwoC) * sqrtAlphaConjC 11 2) =
        (sqrtAlphaC 11 2) ^ 2 * (1 - sqrtTwoC) ^ 2 := by
      calc _ = (5 * sqrtTwoC) ^ 2 - (1 + sqrtTwoC) ^ 2 * (sqrtAlphaConjC 11 2) ^ 2 := by ring
        _ = _ := by
          rw [sqrtAlphaC_sq, sqrtAlphaConjC_sq, alphaC_eq, alphaConjC_eq]; push_cast
          linear_combination 11 * sqrtTwoC_sq
    have haa : (sqrtAlphaC 11 2) ^ 2 * (sqrtAlphaConjC 11 2) ^ 2 = 113 := by
      rw [sqrtAlphaC_sq, sqrtAlphaConjC_sq, alphaC_eq, alphaConjC_eq]; push_cast
      linear_combination -4 * sqrtTwoC_sq
    have h12 : (1 + sqrtTwoC) * (1 - sqrtTwoC) = -1 := by linear_combination -sqrtTwoC_sq
    calc _ = ((-5 * sqrtTwoC + (1 + -1 * sqrtTwoC) * sqrtAlphaC 11 2) *
              (-5 * sqrtTwoC - (1 - sqrtTwoC) * sqrtAlphaC 11 2)) *
            ((5 * sqrtTwoC + (1 + sqrtTwoC) * sqrtAlphaConjC 11 2) *
              (5 * sqrtTwoC - (1 + sqrtTwoC) * sqrtAlphaConjC 11 2)) *
            ((1 + sqrtTwoC) * (1 - sqrtTwoC)) ^ 2 := by ring
      _ = ((sqrtAlphaC 11 2) ^ 2 * (sqrtAlphaConjC 11 2) ^ 2) *
            ((1 + sqrtTwoC) * (1 - sqrtTwoC)) ^ 4 := by rw [hp13, hp24]; ring
      _ = 113 := by rw [haa, h12]; ring
  have h113_Q : (113 : 𝓞 L) ∈ Q := by
    have hm := Ideal.mul_mem_right (algebraMap (𝓞 K) (𝓞 L) restO) Q hμm_Q
    rwa [← map_mul, hnorm113, map_ofNat] at hm
  have h1Q : (1 : 𝓞 L) ∈ Q := by
    have hid : (1 : 𝓞 L) = (113 : 𝓞 L) - 56 * (2 : 𝓞 L) := by norm_num
    rw [hid]; exact sub_mem h113_Q (Ideal.mul_mem_left Q 56 h2Q)
  exact hQp.ne_top (Ideal.eq_top_of_isUnit_mem Q h1Q isUnit_one)

/-- Explicit ternary and denominator-clearing parameters for the non-primitive `p = 113`
counterexample `(u, t, s) = (15, 21, -3)`: `11 * 15^2 = 21^2 + 2 * 113 * (-3)^2`,
`denomG 11 2 21 (-3) = 1`, `numGR 11 2 21 (-3) = 3`, and `(15 + 3 - 3 + 2 / 2) % 4 = 0`. -/
theorem counterexample_p113_nonprimitive_ternary_params :
    IsTernarySol 113 11 15 21 (-3) ∧
      denomG 11 2 21 (-3) = 1 ∧
      numGR 11 2 21 (-3) = 3 ∧
      (15 + 3 - 3 + (2 : ℤ) / 2) % 4 = 0 := by
  refine ⟨isTernarySol_iff.mpr (by decide), ?_, ?_, by decide⟩
  · rw [denomG_def]; norm_num
  · rw [numGR_def]; norm_num

end Papers.arxiv_2510_10295

end
