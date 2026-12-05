module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Franz Lemmermeyer, "Octic Hilbert 2-class fields of Q(sqrt(2p))" ("Octic Hilbert 2-class fields
of real quadratic fields with discriminant 8p"), arXiv:2510.10295 (v1),
https://arxiv.org/abs/2510.10295. Original paper copyright (c) 2025 Franz Lemmermeyer, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2510_10295.QuadraticClassGroup
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import TauCeti.NumberTheory.Multiquadratic.Legendre.PrimeDiscriminant.Character
import TauCeti.NumberTheory.Multiquadratic.Prime.Discriminant.Basic
import TauCeti.NumberTheory.Multiquadratic.Prime.Discriminant.Even
import TauCeti.NumberTheory.Multiquadratic.Prime.Discriminants
import TauCeti.NumberTheory.Multiquadratic.Quadratic.GenusCharacter.NarrowClassGroup
import TauCeti.NumberTheory.NumberField.IntegralSqrt
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.ElementaryTwoQuotient
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Ambiguous.Narrow
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Norm.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers
import TauCeti.NumberTheory.NumberField.Quadratic.TotalRamification

/-!
# Genus Theory, Hilbert $2$-Class Fields, and the $p = 173$ Counterexample

This module formalizes the genus-theory and Hilbert $2$-class-field results for
$k = \mathbb{Q}(\sqrt{2p})$ in `arXiv:2510.10295v1`, together with the Footnote 1 reasonableness
property of $E = \mathbb{Q}(\sqrt{2})$:
* Evenness of $h(k)$ and $h^+(k)$ for primes $p \equiv 1 \pmod 4$, via the totally real unramified
  quadratic extension $k_{\mathrm{gen}} = \mathbb{Q}(\sqrt{2}, \sqrt{p}) / k$.
* Exact $2$-divisibility $h^+(k) \equiv 2 \pmod 4$ for all odd primes $p \not\equiv 1 \pmod 8$,
  proved via quadratic genus characters on $\mathrm{Cl}^+(k)$.
* Canonical definitions and degree/universal-property APIs for the Hilbert $2$-class field
  `hilbertTwoClassField p` and narrow Hilbert $2$-class field `narrowHilbertTwoClassField p`.
* Identification of `hilbertTwoClassField p` with $k_{\mathrm{gen}}$ when $p \equiv 5 \pmod 8$
  (and more generally when $p \equiv 1 \pmod 4$, $h(k) \equiv 2 \pmod 4$, and
  $N(\varepsilon_{2p}) = -1$), non-existence of finite-unramified cyclic quartic extensions in
  that regime, non-vacuity at $p = 5$, and the $p = 173$ counterexample showing $6 \mid h(k)$ so
  the full Hilbert class field has degree $\neq 2$.
* Footnote 1: $\mathbb{Q}(\sqrt{2})$ is totally real and has odd narrow class number.

## Main declarations

* `even_classNumber_of_mod_four_eq_one`: for prime $p \equiv 1 \pmod 4$, $k_{\mathrm{gen}} / k$ is
  an everywhere-unramified abelian quadratic extension, $k_{\mathrm{gen}}$ is totally real, and
  $2 \mid h(k)$, $2 \mid h^+(k)$.
* `narrowClassNumber_mod_four_eq_two_of_mod_eight_ne_one`: for odd prime $p \not\equiv 1 \pmod 8$,
  $h^+(k) \equiv 2 \pmod 4$.
* `hilbertTwoClassField`, `narrowHilbertTwoClassField`, `hilbertTwoClassField_def`,
  `narrowHilbertTwoClassField_def`, `finrank_hilbertTwoClassField`,
  `finrank_narrowHilbertTwoClassField`, `fieldRange_le_hilbertTwoClassField_iff`,
  `fieldRange_le_narrowHilbertTwoClassField_iff`: Hilbert and narrow Hilbert $2$-class fields.
* `classNumber_and_hilbertTwoClassField_of_mod_eight_eq_five`: sharp $p \equiv 5 \pmod 8$ theorem.
* `hilbertTwoClassField_of_two_mod_four_and_neg_norm`,
  `nonvacuous_two_mod_four_and_neg_norm_p5`: $h(k) \equiv 2 \pmod 4$, $N(\varepsilon_{2p}) = -1$
  regime and its $p = 5$ witness.
* `counterexample_p173_hilbertClassField_ne_genusField`: for $p = 173 \equiv 5 \pmod 8$,
  $6 \mid h(\mathbb{Q}(\sqrt{346}))$ and the full Hilbert class field is not isomorphic to
  $k_{\mathrm{gen}}$ over $k$.
* `isReasonable_sqrtTwoField`: $\mathbb{Q}(\sqrt{2})$ is totally real with odd narrow class
  number.

## Source correspondence

* `Hcf-2p.tex`: Section 1 (L88–90, L127–130, L161–169, L263–265)
  and Section 2 (L277–279, Footnote 1).

## Formalization notes

* In `Hcf-2p.tex` L88–90 (`arXiv:2510.10295v1`), the opening summary writes that for
  $p \equiv 5 \pmod 8$ "the Hilbert class field of $k$ coincides with the genus class field
  $k_{\mathrm{gen}} = \mathbb{Q}(\sqrt{2}, \sqrt{p})$" (whereas L263–264 writes "Hilbert $2$-class
  field"). Because $h(k) \equiv 2 \pmod 4$ can have nontrivial odd factors, only the Hilbert
  $2$-class field unconditionally coincides with $k_{\mathrm{gen}}$; for $p = 173$,
  `counterexample_p173_hilbertClassField_ne_genusField` proves $6 \mid h(\mathbb{Q}(\sqrt{346}))$,
  while `classNumber_and_hilbertTwoClassField_of_mod_eight_eq_five` proves the sharp statement for
  `hilbertTwoClassField p` and shows the full Hilbert class field equals $k_{\mathrm{gen}}$ iff
  $h(k) = 2$.
-/

public section

namespace Papers.arxiv_2510_10295

open IntermediateField Polynomial NumberField IsDedekindDomain
open scoped NumberField nonZeroDivisors

/-! ### 1. Genus field unramifiedness and evenness of $h(k)$ for $p \equiv 1 \pmod 4$ -/

/-- For every $p$, the genus field $k_{\mathrm{gen}} = \mathbb{Q}(\sqrt{2}, \sqrt{p})$ is totally
real. -/
instance instIsTotallyRealGenusField2p (p : ℕ) : IsTotallyReal (genusField2p p) := by
  have _ : IsGalois ℚ (genusField2p p) := (isAbelianGalois_genusField2p p).toIsGalois
  rw [isTotallyReal_iff_forall_im_eq_zero]
  intro x
  let Rfix : IntermediateField ℚ ℂ := (Complex.ofRealAm.fieldRange).restrictScalars ℚ
  have hle : genusField2p p ≤ Rfix := by
    rw [genusField2p_def, adjoin_le_iff]
    rintro z (rfl | rfl)
    · change sqrtTwoC ∈ Complex.ofRealAm.fieldRange; rw [sqrtTwoC_def]; exact ⟨Real.sqrt 2, rfl⟩
    · change sqrtPrimeC p ∈ Complex.ofRealAm.fieldRange
      rw [sqrtPrimeC_def]; exact ⟨Real.sqrt p, rfl⟩
  obtain ⟨r, hr⟩ := hle x.2
  rw [← hr]; exact Complex.ofReal_im r

private noncomputable def genusExtendEquiv (p : ℕ) :
    genusField2p p ≃ₐ[baseField p]
      IntermediateField.extendScalars (baseField_le_genusField2p p) where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private lemma numberField_extendGenusField2p (p : ℕ) :
    NumberField (IntermediateField.extendScalars (baseField_le_genusField2p p)) where
  to_finiteDimensional := by
    let eQ : genusField2p p ≃ₐ[ℚ]
        IntermediateField.extendScalars (baseField_le_genusField2p p) :=
      { (genusExtendEquiv p).toRingEquiv with commutes' := fun _ => rfl }
    exact Module.Finite.equiv eQ.toLinearEquiv

private lemma isAbelianGalois_extendGenusField2p (p : ℕ) :
    IsAbelianGalois (baseField p)
      (IntermediateField.extendScalars (baseField_le_genusField2p p)) := by
  have _ : IsScalarTower ℚ (baseField p) (genusField2p p) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsGalois ℚ (genusField2p p) := (isAbelianGalois_genusField2p p).toIsGalois
  have hGal : IsGalois (baseField p) (genusField2p p) :=
    IsGalois.tower_top_of_isGalois ℚ (baseField p) (genusField2p p)
  have hAb0 : IsAbelianGalois (baseField p) (genusField2p p) :=
    { toIsGalois := hGal
      is_comm := ⟨fun σ τ => by
        ext x
        change ((σ.restrictScalars ℚ * τ.restrictScalars ℚ) x : ℂ) =
          ((τ.restrictScalars ℚ * σ.restrictScalars ℚ) x : ℂ)
        exact congrArg (fun ρ : genusField2p p ≃ₐ[ℚ] genusField2p p => (ρ x : ℂ))
          ((isAbelianGalois_genusField2p p).is_comm.comm
            (σ.restrictScalars ℚ) (τ.restrictScalars ℚ))⟩ }
  let e := genusExtendEquiv p
  exact
    { toIsGalois := e.transfer_galois.mp hAb0.toIsGalois
      is_comm := ⟨fun σ τ => (AlgEquiv.autCongr e.symm).injective (by
        simpa only [map_mul] using
          hAb0.is_comm.comm (AlgEquiv.autCongr e.symm σ) (AlgEquiv.autCongr e.symm τ))⟩ }

private lemma isUnramifiedAt_of_algEquiv_local {K L L' : Type*} [Field K]
    [Field L] [Algebra K L] [Field L'] [Algebra K L'] (eL : L ≃ₐ[K] L')
    (hunr : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal)
    (w' : HeightOneSpectrum (𝓞 L')) :
    Algebra.IsUnramifiedAt (𝓞 K) w'.asIdeal := by
  let eO : 𝓞 L ≃ₐ[𝓞 K] 𝓞 L' := NumberField.RingOfIntegers.mapAlgEquiv eL
  let _ : Algebra (𝓞 L) (𝓞 L') := eO.toAlgHom.toRingHom.toAlgebra
  have _ : IsScalarTower (𝓞 K) (𝓞 L) (𝓞 L') :=
    IsScalarTower.of_algebraMap_eq fun x => (eO.commutes x).symm
  let pL : Ideal (𝓞 L) := w'.asIdeal.comap eO.toRingEquiv.toRingHom
  have _ : pL.IsPrime := Ideal.comap_isPrime eO.toRingEquiv.toRingHom w'.asIdeal
  have hpL_ne : pL ≠ ⊥ := fun hbot => by
    have hmap : pL.map eO.toRingEquiv.toRingHom = w'.asIdeal :=
      Ideal.map_comap_of_surjective eO.toRingEquiv.toRingHom eO.surjective w'.asIdeal
    rw [hbot, Ideal.map_bot] at hmap; exact w'.ne_bot hmap.symm
  have _ : Algebra.IsUnramifiedAt (𝓞 K) pL := hunr ⟨pL, inferInstance, hpL_ne⟩
  have _ : w'.asIdeal.LiesOver pL := ⟨rfl⟩
  let eOL : 𝓞 L ≃ₐ[𝓞 L] 𝓞 L' := { eO.toRingEquiv with commutes' := fun _ => rfl }
  have _ : Algebra.FormallyUnramified (𝓞 L) (𝓞 L') := Algebra.FormallyUnramified.of_equiv eOL
  have _ : Algebra.FormallyUnramified (𝓞 L') (Localization.AtPrime w'.asIdeal) :=
    Algebra.FormallyUnramified.of_isLocalization w'.asIdeal.primeCompl
  have _ : Algebra.IsUnramifiedAt (𝓞 L) w'.asIdeal :=
    Algebra.FormallyUnramified.comp (𝓞 L) (𝓞 L') (Localization.AtPrime w'.asIdeal)
  exact Algebra.IsUnramifiedAt.comp (R := 𝓞 K) pL w'.asIdeal

/-- For a prime $p \equiv 1 \pmod 4$, $k_{\mathrm{gen}}$ (viewed over $k = \mathbb{Q}(\sqrt{2p})$)
is unramified at every finite prime ideal. -/
theorem isUnramifiedAt_extendGenusField2p {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (w : HeightOneSpectrum (𝓞 (IntermediateField.extendScalars (baseField_le_genusField2p p)))) :
    Algebra.IsUnramifiedAt (𝓞 (baseField p)) w.asIdeal :=
  isUnramifiedAt_of_algEquiv_local (genusExtendEquiv p)
    (isUnramifiedAt_of_forall_isUnramifiedIn
      (fun 𝔭 _ _ => isUnramifiedIn_genusField2p_over_baseField hp hp4 𝔭)) w

/-- For a prime $p \equiv 1 \pmod 4$, the genus field $k_{\mathrm{gen}} = \mathbb{Q}(\sqrt{2},
\sqrt{p})$ is a totally real abelian quadratic extension of $k = \mathbb{Q}(\sqrt{2p})$ unramified
at all finite and infinite places, so both $h(k)$ and $h^+(k)$ are even. -/
theorem even_classNumber_of_mod_four_eq_one {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    2 ∣ NumberField.classNumber (baseField p) ∧
      2 ∣ Nat.card (NarrowClassGroup (baseField p)) ∧
      IsAbelianGalois (baseField p)
        (IntermediateField.extendScalars (baseField_le_genusField2p p)) ∧
      Module.finrank (baseField p)
        (IntermediateField.extendScalars (baseField_le_genusField2p p)) = 2 ∧
      (∀ w : HeightOneSpectrum
          (𝓞 (IntermediateField.extendScalars (baseField_le_genusField2p p))),
        Algebra.IsUnramifiedAt (𝓞 (baseField p)) w.asIdeal) ∧
      IsUnramifiedAtInfinitePlaces (baseField p)
        (IntermediateField.extendScalars (baseField_le_genusField2p p)) ∧
      IsTotallyReal (genusField2p p) := by
  have hp2 : p ≠ 2 := by omega
  let L := IntermediateField.extendScalars (baseField_le_genusField2p p)
  have _ : NumberField L := numberField_extendGenusField2p p
  have _ : IsAbelianGalois (baseField p) L := isAbelianGalois_extendGenusField2p p
  have _ : IsUnramifiedAtInfinitePlaces (baseField p) L :=
    (isUnramifiedAtInfinitePlaces_iff_isTotallyReal (genusField2p p)
      (baseField_le_genusField2p p)).mpr inferInstance
  have hdeg : Module.finrank (baseField p) L = 2 := finrank_genusField2p_over_baseField hp hp2
  have hunr := isUnramifiedAt_extendGenusField2p hp hp4
  exact ⟨hdeg ▸ finrank_dvd_classNumber_of_unramified L hunr,
    hdeg ▸ finrank_dvd_narrowClassNumber_of_unramified L hunr,
    inferInstance, hdeg, hunr, inferInstance, inferInstance⟩

/-! ### 2. Exact $2$-divisibility $h^+(k) \equiv 2 \pmod 4$ for $p \not\equiv 1 \pmod 8$ -/

private lemma eq_or_eq_of_natCard_eq_two {T : Type*} [Finite T] (hT : Nat.card T = 2)
    {a b : T} (hab : a ≠ b) (t : T) : t = a ∨ t = b := by
  by_contra hnot
  push Not at hnot
  let f : Fin 3 → T := fun i => if i = 0 then a else if i = 1 then b else t
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hab hij).elim
    · exact (hnot.1 hij.symm).elim
    · exact (hab hij.symm).elim
    · rfl
    · exact (hnot.2 hij.symm).elim
    · exact (hnot.1 hij).elim
    · exact (hnot.2 hij).elim
    · rfl
  have hle := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_fin, hT] at hle; omega

private lemma not_four_dvd_card_of_twoTorsion_eq_two_of_hom_neg_one
    {G : Type*} [CommGroup G] [Finite G] (h2 : Nat.card {g : G // g ^ 2 = 1} = 2)
    {c : G} (hc_sq : c ^ 2 = 1) (χ : G →* ℤˣ) (hχ : χ c = -1) :
    ¬ 4 ∣ Nat.card G := by
  intro hdvd
  let sqHom : G →* G :=
    { toFun := fun x => x ^ 2, map_one' := one_pow 2, map_mul' := fun x y => mul_pow x y 2 }
  let eqv : sqHom.ker ≃ {g : G // g ^ 2 = 1} :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hker_eq : Nat.card sqHom.ker = 2 := (Nat.card_congr eqv).trans h2
  have hmul := Subgroup.card_mul_index sqHom.ker
  have hind : sqHom.ker.index = Nat.card sqHom.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv
  rw [hker_eq, hind] at hmul
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨y, hy_ord⟩ := exists_prime_orderOf_dvd_card' 2 (by omega : 2 ∣ Nat.card sqHom.range)
  have hy_sq : (y : G) ^ 2 = 1 := by
    rw [← Subgroup.coe_pow, ← hy_ord, pow_orderOf_eq_one, Subgroup.coe_one]
  have hy_ne1 : (y : G) ≠ 1 := fun h => by
    have hy1 : y = 1 := Subtype.ext h; rw [hy1, orderOf_one] at hy_ord; omega
  have hc_ne1 : c ≠ 1 := fun h => by
    rw [h, map_one] at hχ; exact absurd (congrArg Units.val hχ) (by decide)
  have h_one_ne_c : (⟨1, one_pow 2⟩ : {g : G // g ^ 2 = 1}) ≠ ⟨c, hc_sq⟩ :=
    fun h => hc_ne1 (congrArg Subtype.val h).symm
  rcases eq_or_eq_of_natCard_eq_two h2 h_one_ne_c ⟨y.1, hy_sq⟩ with hy1 | hyc
  · exact hy_ne1 (congrArg Subtype.val hy1)
  · obtain ⟨g, hg⟩ := y.2
    have hgc : g ^ 2 = c := hg.trans (show y.1 = c from congrArg Subtype.val hyc)
    have hχ_sq : (χ g) ^ 2 = -1 := by rw [← map_pow, hgc, hχ]
    rw [Int.units_sq] at hχ_sq
    exact absurd (congrArg Units.val hχ_sq) (by decide)

private lemma exists_ramifiedPrime_narrowClass_involution {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq_mem : q ∈ NumberField.ramifiedPrimes (baseField p)) :
    ∃ I : (Ideal (𝓞 (baseField p)))⁰,
      Ideal.absNorm (I : Ideal (𝓞 (baseField p))) = q ∧
      (NumberField.NarrowClassGroup.mk0 I) ^ 2 = 1 := by
  have hq : q.Prime := NumberField.prime_of_mem_ramifiedPrimes hq_mem
  have : Fact q.Prime := ⟨hq⟩
  have hK : Module.finrank ℚ (baseField p) = 2 := finrank_baseField hp hp2
  obtain ⟨𝔭, _, _⟩ :=
    (inferInstance : Nonempty ((Ideal.span {(q : ℤ)} : Ideal ℤ).primesOver (𝓞 (baseField p))))
  have hspan_ne : (Ideal.span {(q : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simpa using Int.natCast_ne_zero.mpr hq.ne_zero
  let I : (Ideal (𝓞 (baseField p)))⁰ :=
    ⟨𝔭, mem_nonZeroDivisors_iff_ne_zero.mpr (Ideal.ne_bot_of_liesOver_of_ne_bot hspan_ne 𝔭)⟩
  have hfix := NumberField.map_eq_self_of_mem_ramifiedPrimes hK hq_mem 𝔭
    (NumberField.ringOfIntegersQuadraticConj
      (minpoly_thetaBaseInt hp hp2) (adjoin_thetaBaseInt p))
  exact ⟨I, NumberField.absNorm_eq_of_mem_ramifiedPrimes hK hq_mem 𝔭,
    NumberField.NarrowClassGroup.mk0_sq_eq_one_of_map_ringOfIntegersQuadraticConj_eq_self
      (minpoly_thetaBaseInt hp hp2) (adjoin_thetaBaseInt p) hfix⟩

private lemma exists_genusChar_neg_one_pair {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {P_even P_odd : ℤ}
    (hev : TauCeti.Multiquadratic.IsEvenPrimeDiscriminant P_even)
    (hoddD : TauCeti.Multiquadratic.IsPrimeDiscriminant P_odd)
    (hn_ev : ¬ TauCeti.Multiquadratic.IsEvenPrimeDiscriminant P_odd)
    (hprod0 : P_even * P_odd = 8 * (p : ℤ))
    {I : (Ideal (𝓞 (baseField p)))⁰} {P : ℤ} (hP : P = P_even ∨ P = P_odd)
    (hcop : IsCoprime (Ideal.absNorm (I : Ideal (𝓞 (baseField p))) : ℤ) P)
    (hval_neg : TauCeti.Multiquadratic.primeDiscriminantCharFun P
      (Ideal.absNorm (I : Ideal (𝓞 (baseField p))) : ℤ) = -1) :
    ∃ χ : NarrowClassGroup (baseField p) →* ℤˣ,
      χ (NumberField.NarrowClassGroup.mk0 I) = -1 := by
  let s : Finset ℤ := {P_even, P_odd}
  have hne : P_even ≠ P_odd := fun h => hn_ev (h ▸ hev)
  have hs : ∀ Q ∈ s, TauCeti.Multiquadratic.IsPrimeDiscriminant Q := by
    intro Q hQ; simp only [s, Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl
    · exact hev.isPrimeDiscriminant
    · exact hoddD
  have heven : ∀ Q ∈ s, ∀ Q' ∈ s,
      TauCeti.Multiquadratic.IsEvenPrimeDiscriminant Q →
        TauCeti.Multiquadratic.IsEvenPrimeDiscriminant Q' → Q = Q' := by
    intro Q hQ Q' hQ' heQ heQ'
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hQ hQ'
    rcases hQ with rfl | rfl <;> rcases hQ' with rfl | rfl
    · rfl
    · exact (hn_ev heQ').elim
    · exact (hn_ev heQ).elim
    · rfl
  have hprod : ∏ Q ∈ s, Q = TauCeti.Multiquadratic.fundamentalDiscriminant (2 * (p : ℤ)) := by
    rw [Finset.prod_pair hne, hprod0,
      TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one (by omega)]
    ring
  have hPs : P ∈ s := by simp [s, hP]
  let χ := TauCeti.Multiquadratic.genusCharFunNarrowClassGroupHom hs heven hprod
    (minpoly_thetaBaseInt hp hp2) (adjoin_thetaBaseInt p) (squarefree_two_mul_prime hp hp2)
    (Finset.singleton_subset_iff.mpr hPs)
  refine ⟨χ, Units.ext ?_⟩
  change ((χ (NumberField.NarrowClassGroup.mk0 I) : ℤˣ) : ℤ) = -1
  have hχ :=
    TauCeti.Multiquadratic.genusCharFunNarrowClassGroupHom_mk0_eq_primeDiscriminantCharFun_absNorm
      hs heven hprod (minpoly_thetaBaseInt hp hp2) (adjoin_thetaBaseInt p)
      (squarefree_two_mul_prime hp hp2) I.1 I.2 P hPs hcop
  rw [hχ, hval_neg]

/-- For every odd prime $p$ with $p \not\equiv 1 \pmod 8$ (i.e. $p \equiv 3, 5, 7 \pmod 8$), the
narrow class number satisfies $h^+(\mathbb{Q}(\sqrt{2p})) \equiv 2 \pmod 4$. -/
theorem narrowClassNumber_mod_four_eq_two_of_mod_eight_ne_one {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp8 : p % 8 ≠ 1) :
    Nat.card (NarrowClassGroup (baseField p)) % 4 = 2 := by
  have h2tors := card_twoTorsion_narrowClassGroup hp hp2
  have h2_dvd : 2 ∣ Nat.card (NarrowClassGroup (baseField p)) := by
    have _ : Nontrivial {C : NarrowClassGroup (baseField p) // C ^ 2 = 1} :=
      Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x, hx⟩ :=
      exists_ne (⟨1, one_pow 2⟩ : {C : NarrowClassGroup (baseField p) // C ^ 2 = 1})
    have hord : orderOf x.1 = 2 := orderOf_eq_prime x.2 (fun h => hx (Subtype.ext h))
    exact hord ▸ orderOf_dvd_natCard x.1
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hp_mod2 : p % 2 = 1 := Nat.odd_iff.mp hodd
  have hram := (ramifiedPrimes_baseField hp hp2).1
  obtain ⟨I₂, hnorm₂, hsq₂⟩ :=
    exists_ramifiedPrime_narrowClass_involution (q := 2) hp hp2 (by rw [hram]; simp)
  obtain ⟨Ip, hnormp, hsqp⟩ :=
    exists_ramifiedPrime_narrowClass_involution (q := p) hp hp2 (by rw [hram]; simp)
  have hcop2p : IsCoprime (2 : ℤ) (p : ℤ) :=
    Int.prime_two.coprime_iff_not_dvd.mpr fun hdvd =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
        (Int.natCast_dvd_natCast.mp hdvd)).symm
  have hzmod8 : ∀ (z r : ℤ), z % 8 = r → (z : ZMod 8) = (r : ZMod 8) := fun z r hzr => by
    have hz_eq : z = 8 * (z / 8) + r := by omega
    rw [hz_eq]; push_cast; rw [show (8 : ZMod 8) = 0 from rfl]; ring
  have hnot4 : ¬ 4 ∣ Nat.card (NarrowClassGroup (baseField p)) := by
    by_cases hp4 : p % 4 = 1
    · have hp_oddp := TauCeti.Multiquadratic.oddPrimeDiscriminant_of_mod_four_eq_one hp4
      have hP_disc : TauCeti.Multiquadratic.IsPrimeDiscriminant (p : ℤ) :=
        hp_oddp ▸ TauCeti.Multiquadratic.isPrimeDiscriminant_oddPrimeDiscriminant hp hodd
      have hn_ev : ¬ TauCeti.Multiquadratic.IsEvenPrimeDiscriminant (p : ℤ) :=
        hp_oddp ▸ TauCeti.Multiquadratic.not_isEvenPrimeDiscriminant_oddPrimeDiscriminant hodd
      have hval : TauCeti.Multiquadratic.primeDiscriminantCharFun (p : ℤ)
          (Ideal.absNorm (I₂ : Ideal (𝓞 (baseField p))) : ℤ) = -1 := by
        rw [hnorm₂]; push_cast
        rw [TauCeti.Multiquadratic.primeDiscriminantCharFun_two hP_disc,
          hzmod8 (p : ℤ) 5 (by omega)]
        decide
      obtain ⟨χ, hχ⟩ := exists_genusChar_neg_one_pair hp hp2
        TauCeti.Multiquadratic.isEvenPrimeDiscriminant_eight hP_disc hn_ev rfl
        (Or.inr rfl) (by rw [hnorm₂]; exact hcop2p) hval
      exact not_four_dvd_card_of_twoTorsion_eq_two_of_hom_neg_one h2tors hsq₂ χ hχ
    · have hp4_3 : p % 4 = 3 := by omega
      have hp_oddp := TauCeti.Multiquadratic.oddPrimeDiscriminant_of_mod_four_eq_three hp4_3
      have hP_disc : TauCeti.Multiquadratic.IsPrimeDiscriminant (-(p : ℤ)) :=
        hp_oddp ▸ TauCeti.Multiquadratic.isPrimeDiscriminant_oddPrimeDiscriminant hp hodd
      have hn_ev : ¬ TauCeti.Multiquadratic.IsEvenPrimeDiscriminant (-(p : ℤ)) :=
        hp_oddp ▸ TauCeti.Multiquadratic.not_isEvenPrimeDiscriminant_oddPrimeDiscriminant hodd
      have hp8_cases : p % 8 = 3 ∨ p % 8 = 7 := by omega
      rcases hp8_cases with hp8_3 | hp8_7
      · have hval : TauCeti.Multiquadratic.primeDiscriminantCharFun (-(p : ℤ))
            (Ideal.absNorm (I₂ : Ideal (𝓞 (baseField p))) : ℤ) = -1 := by
          rw [hnorm₂]; push_cast
          rw [TauCeti.Multiquadratic.primeDiscriminantCharFun_two hP_disc,
            hzmod8 (-(p : ℤ)) 5 (by omega)]
          decide
        obtain ⟨χ, hχ⟩ := exists_genusChar_neg_one_pair hp hp2
          TauCeti.Multiquadratic.isEvenPrimeDiscriminant_neg_eight hP_disc hn_ev (by ring)
          (Or.inr rfl) (by rw [hnorm₂]; exact hcop2p.neg_right) hval
        exact not_four_dvd_card_of_twoTorsion_eq_two_of_hom_neg_one h2tors hsq₂ χ hχ
      · have hval : TauCeti.Multiquadratic.primeDiscriminantCharFun (-8)
            (Ideal.absNorm (Ip : Ideal (𝓞 (baseField p))) : ℤ) = -1 := by
          rw [hnormp, TauCeti.Multiquadratic.primeDiscriminantCharFun_neg_eight,
            hzmod8 (p : ℤ) 7 (by omega)]
          decide
        have hcop_p8 : IsCoprime (Ideal.absNorm (Ip : Ideal (𝓞 (baseField p))) : ℤ) (-8 : ℤ) := by
          rw [hnormp]
          exact (TauCeti.Multiquadratic.isCoprime_evenPrimeDiscriminant_iff_not_two_dvd
            TauCeti.Multiquadratic.isEvenPrimeDiscriminant_neg_eight).mpr (by omega)
        obtain ⟨χ, hχ⟩ := exists_genusChar_neg_one_pair hp hp2
          TauCeti.Multiquadratic.isEvenPrimeDiscriminant_neg_eight hP_disc hn_ev (by ring)
          (Or.inl rfl) hcop_p8 hval
        exact not_four_dvd_card_of_twoTorsion_eq_two_of_hom_neg_one h2tors hsqp χ hχ
  omega

/-! ### 3. Hilbert $2$-class field and narrow Hilbert $2$-class field -/

private def oddOrderSubgroup (G : Type*) [Group G] [IsMulCommutative G] : Subgroup G where
  carrier := {g : G | Odd (orderOf g)}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    have hab : Commute a b := IsMulCommutative.is_comm.comm a b
    have hdvd : orderOf (a * b) ∣ orderOf a * orderOf b := by
      rw [orderOf_dvd_iff_pow_eq_one, hab.mul_pow, pow_mul, pow_orderOf_eq_one,
        one_pow, one_mul, mul_comm (orderOf a), pow_mul, pow_orderOf_eq_one, one_pow]
    exact Odd.of_dvd_nat (ha.mul hb) hdvd
  inv_mem' {a} ha := by
    change Odd (orderOf a⁻¹)
    rwa [orderOf_inv]

private lemma normal_of_isMulCommutative {G : Type*} [Group G] [IsMulCommutative G]
    (N : Subgroup G) : N.Normal :=
  ⟨fun n hn g => by
    have hgn : g * n * g⁻¹ = n := by
      rw [IsMulCommutative.is_comm.comm g n, mul_inv_cancel_right]
    rwa [hgn]⟩

private lemma pow_natCard_eq_one_local {G : Type*} [Group G] [Finite G] (x : G) :
    x ^ Nat.card G = 1 := by
  have := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one

private lemma oddOrderSubgroup_index {G : Type*} [Group G] [IsMulCommutative G] [Finite G] :
    (oddOrderSubgroup G).index = 2 ^ (Nat.factorization (Nat.card G) 2) := by
  let N := oddOrderSubgroup G
  have _ : N.Normal := normal_of_isMulCommutative N
  let v := (Nat.card G).factorization 2
  have hG_pos : 0 < Nat.card G := Nat.card_pos
  have hdvd_v : 2 ^ v ∣ Nat.card G := Nat.ordProj_dvd (Nat.card G) 2
  let m := Nat.card G / 2 ^ v
  have hG_eq : Nat.card G = 2 ^ v * m := (Nat.mul_div_cancel' hdvd_v).symm
  have hm_not2 : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hG_pos.ne'
  have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
  have hN_not2 : ¬ 2 ∣ Nat.card N := by
    intro h2
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 h2
    have hordG : orderOf (x : G) = 2 := by rw [Subgroup.orderOf_coe, hx]
    have hx_odd : Odd (orderOf (x : G)) := x.2
    rw [hordG] at hx_odd
    exact absurd (Nat.odd_iff.mp hx_odd) (by decide)
  have hquot_pow : ∀ z : G ⧸ N, z ^ (2 ^ v) = 1 := by
    intro z
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N z
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    change Odd (orderOf (g ^ (2 ^ v)))
    have hpow_m : (g ^ (2 ^ v)) ^ m = 1 := by
      rw [← pow_mul, ← hG_eq, pow_natCard_eq_one_local]
    exact Odd.of_dvd_nat hm_odd (orderOf_dvd_iff_pow_eq_one.mpr hpow_m)
  have hprime_quot : ∀ q : ℕ, q.Prime → q ∣ Nat.card (G ⧸ N) → q = 2 := by
    intro q hq hdvd_q
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' q hdvd_q
    have hqdvd : q ∣ 2 ^ v := hz ▸ orderOf_dvd_iff_pow_eq_one.mpr (hquot_pow z)
    exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hqdvd)
  have hind_pos : 0 < Nat.card (G ⧸ N) := Nat.card_pos
  let k₀ := (Nat.card (G ⧸ N)).factorization 2
  have hk₀ : Nat.card (G ⧸ N) = 2 ^ k₀ := by
    have hdvd_k : 2 ^ k₀ ∣ Nat.card (G ⧸ N) := Nat.ordProj_dvd _ 2
    let r := Nat.card (G ⧸ N) / 2 ^ k₀
    have hr_eq : Nat.card (G ⧸ N) = 2 ^ k₀ * r := (Nat.mul_div_cancel' hdvd_k).symm
    have hr_not2 : ¬ 2 ∣ r := Nat.not_dvd_ordCompl Nat.prime_two hind_pos.ne'
    have hr1 : r = 1 := by
      by_contra hr_ne1
      obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hr_ne1
      exact hr_not2 ((hprime_quot q hq_prime (hr_eq ▸ dvd_mul_of_dvd_right hq_dvd _)) ▸ hq_dvd)
    rw [hr_eq, hr1, mul_one]
  change Nat.card (G ⧸ N) = 2 ^ v
  rw [hk₀]
  have hmul := Subgroup.card_mul_index N
  change Nat.card N * Nat.card (G ⧸ N) = Nat.card G at hmul
  rw [hk₀, hG_eq] at hmul
  have hcopN : Nat.Coprime (2 ^ v) (Nat.card N) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr hN_not2).pow_left v
  have hcopm : Nat.Coprime (2 ^ k₀) m :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr hm_not2).pow_left k₀
  exact Nat.dvd_antisymm
    (hcopm.dvd_of_dvd_mul_right ⟨Nat.card N, by linarith⟩)
    (hcopN.dvd_of_dvd_mul_left ⟨m, by linarith⟩)

private noncomputable def maxTwoSubfield {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    (H : IntermediateField F Ω) [IsAbelianGalois F H] :
    IntermediateField F Ω :=
  (IntermediateField.fixedField (oddOrderSubgroup (H ≃ₐ[F] H))).map H.val

private lemma maxTwoSubfield_le {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    (H : IntermediateField F Ω) [IsAbelianGalois F H] :
    maxTwoSubfield H ≤ H :=
  fun _ ⟨y, _, hy⟩ => hy ▸ y.2

private lemma finrank_maxTwoSubfield {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    (H : IntermediateField F Ω) [FiniteDimensional F H] [IsAbelianGalois F H] :
    Module.finrank F (maxTwoSubfield H) = 2 ^ (Nat.factorization (Module.finrank F H) 2) := by
  let N := oddOrderSubgroup (H ≃ₐ[F] H)
  let M₀ := IntermediateField.fixedField N
  have heq : Module.finrank F (maxTwoSubfield H) = Module.finrank F M₀ :=
    (IntermediateField.equivMap M₀ H.val).toLinearEquiv.finrank_eq.symm
  rw [heq]
  have h1 := Module.finrank_mul_finrank F M₀ H
  rw [IntermediateField.finrank_fixedField_eq_card N] at h1
  have h2 := Subgroup.card_mul_index N
  rw [mul_comm (Nat.card N), oddOrderSubgroup_index, IsGalois.card_aut_eq_finrank F H] at h2
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h1.trans h2.symm)

private lemma le_maxTwoSubfield_iff {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    (H : IntermediateField F Ω) [FiniteDimensional F H] [IsAbelianGalois F H]
    (E : IntermediateField F Ω) :
    E ≤ maxTwoSubfield H ↔ E ≤ H ∧ ∃ m : ℕ, Module.finrank F E = 2 ^ m := by
  constructor
  · intro hle
    have hEH : E ≤ H := hle.trans (maxTwoSubfield_le H)
    let _ : Algebra E (maxTwoSubfield H) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
    have _ : IsScalarTower F E (maxTwoSubfield H) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hdvd : Module.finrank F E ∣ 2 ^ (Nat.factorization (Module.finrank F H) 2) := by
      rw [← finrank_maxTwoSubfield H]
      exact ⟨Module.finrank E (maxTwoSubfield H),
        (Module.finrank_mul_finrank F E (maxTwoSubfield H)).symm⟩
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    exact ⟨hEH, m, hm⟩
  · rintro ⟨hEH, m, hm⟩
    let E₀ : IntermediateField F H := E.comap H.val
    have hmap : E₀.map H.val = E := by
      ext x; simp only [IntermediateField.mem_map]
      exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, hEH hx⟩, hx, rfl⟩⟩
    have hfinE₀ : Module.finrank F E₀ = 2 ^ m := by
      have heq := (IntermediateField.equivMap E₀ H.val).toLinearEquiv.finrank_eq
      rwa [hmap, hm] at heq
    have _ : IsGalois E₀ H := IsGalois.tower_top_of_isGalois F E₀ H
    have _ : E₀.fixingSubgroup.Normal := normal_of_isMulCommutative E₀.fixingSubgroup
    have hcard_fix : Nat.card E₀.fixingSubgroup = Module.finrank E₀ H := by
      have hc := IntermediateField.finrank_fixedField_eq_card E₀.fixingSubgroup
      rw [IsGalois.fixedField_fixingSubgroup E₀] at hc; exact hc.symm
    have hind_fix : E₀.fixingSubgroup.index = 2 ^ m := by
      have h1 := Module.finrank_mul_finrank F E₀ H
      rw [hfinE₀, ← hcard_fix] at h1
      have h2 := Subgroup.card_mul_index E₀.fixingSubgroup
      rw [IsGalois.card_aut_eq_finrank F H] at h2
      nlinarith [(Nat.card_pos : 0 < Nat.card E₀.fixingSubgroup)]
    have hN_le : oddOrderSubgroup (H ≃ₐ[F] H) ≤ E₀.fixingSubgroup := by
      intro σ hσ
      have hσ_odd : Odd (orderOf σ) := hσ
      let q := (QuotientGroup.mk σ : (H ≃ₐ[F] H) ⧸ E₀.fixingSubgroup)
      have hq_pow : q ^ (2 ^ m) = 1 := by
        have hcardQ : Nat.card ((H ≃ₐ[F] H) ⧸ E₀.fixingSubgroup) = 2 ^ m := hind_fix
        rw [← hcardQ]; exact pow_natCard_eq_one_local q
      have hq_odd : Odd (orderOf q) := by
        refine Odd.of_dvd_nat hσ_odd (orderOf_dvd_iff_pow_eq_one.mpr ?_)
        change (QuotientGroup.mk' E₀.fixingSubgroup σ) ^ orderOf σ = 1
        rw [← map_pow, pow_orderOf_eq_one, map_one]
      obtain ⟨j, _, hj⟩ :=
        (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_iff_pow_eq_one.mpr hq_pow)
      have hj0 : j = 0 := by
        by_contra hj_ne
        rw [hj] at hq_odd
        obtain ⟨k, hk⟩ := dvd_pow_self 2 hj_ne
        have := Nat.odd_iff.mp hq_odd; omega
      exact (QuotientGroup.eq_one_iff σ).mp (orderOf_eq_one_iff.mp (by rw [hj, hj0, pow_zero]))
    have hE₀_le : E₀ ≤ IntermediateField.fixedField (oddOrderSubgroup (H ≃ₐ[F] H)) := by
      rw [← IsGalois.fixedField_fixingSubgroup E₀]
      intro y hy; rw [IntermediateField.mem_fixedField_iff] at hy ⊢
      exact fun σ hσ => hy σ (hN_le hσ)
    exact fun x hx => ⟨⟨x, hEH hx⟩, hE₀_le (show (⟨x, hEH hx⟩ : H) ∈ E₀ from hx), rfl⟩

private lemma sSup_twoPow_eq_maxTwoSubfield {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    (H : IntermediateField F Ω) [FiniteDimensional F H] [IsAbelianGalois F H] :
    sSup {E : IntermediateField F Ω | E ≤ H ∧ ∃ m : ℕ, Module.finrank F E = 2 ^ m} =
      maxTwoSubfield H :=
  le_antisymm (sSup_le fun E hE => (le_maxTwoSubfield_iff H E).mpr hE)
    (le_sSup ⟨maxTwoSubfield_le H, _, finrank_maxTwoSubfield H⟩)

/-- The Hilbert $2$-class field of $k = \mathbb{Q}(\sqrt{2p})$ inside its separable closure,
defined as the compositum of all $2$-power-degree subextensions of the Hilbert class field. -/
noncomputable def hilbertTwoClassField (p : ℕ) :
    IntermediateField (baseField p) (SeparableClosure (baseField p)) :=
  sSup {E : IntermediateField (baseField p) (SeparableClosure (baseField p)) |
    E ≤ TauCeti.ClassFieldTheory.hilbertClassField (baseField p) ∧
      ∃ m : ℕ, Module.finrank (baseField p) E = 2 ^ m}

/-- Defining characterization of `hilbertTwoClassField`. -/
theorem hilbertTwoClassField_def (p : ℕ) :
    hilbertTwoClassField p =
      sSup {E : IntermediateField (baseField p) (SeparableClosure (baseField p)) |
        E ≤ TauCeti.ClassFieldTheory.hilbertClassField (baseField p) ∧
          ∃ m : ℕ, Module.finrank (baseField p) E = 2 ^ m} := by rfl

/-- The narrow Hilbert $2$-class field of $k = \mathbb{Q}(\sqrt{2p})$ inside its separable
closure, defined as the compositum of all $2$-power-degree subextensions of the narrow Hilbert
class field. -/
noncomputable def narrowHilbertTwoClassField (p : ℕ) :
    IntermediateField (baseField p) (SeparableClosure (baseField p)) :=
  sSup {E : IntermediateField (baseField p) (SeparableClosure (baseField p)) |
    E ≤ TauCeti.ClassFieldTheory.narrowHilbertClassField (baseField p) ∧
      ∃ m : ℕ, Module.finrank (baseField p) E = 2 ^ m}

/-- Defining characterization of `narrowHilbertTwoClassField`. -/
theorem narrowHilbertTwoClassField_def (p : ℕ) :
    narrowHilbertTwoClassField p =
      sSup {E : IntermediateField (baseField p) (SeparableClosure (baseField p)) |
        E ≤ TauCeti.ClassFieldTheory.narrowHilbertClassField (baseField p) ∧
          ∃ m : ℕ, Module.finrank (baseField p) E = 2 ^ m} := by rfl

private lemma hilbertTwoClassField_eq_maxTwoSubfield (p : ℕ) :
    hilbertTwoClassField p =
      maxTwoSubfield (TauCeti.ClassFieldTheory.hilbertClassField (baseField p)) :=
  sSup_twoPow_eq_maxTwoSubfield _

private lemma narrowHilbertTwoClassField_eq_maxTwoSubfield (p : ℕ) :
    narrowHilbertTwoClassField p =
      maxTwoSubfield (TauCeti.ClassFieldTheory.narrowHilbertClassField (baseField p)) :=
  sSup_twoPow_eq_maxTwoSubfield _

/-- `hilbertTwoClassField p` is contained in `hilbertClassField (baseField p)`. -/
theorem hilbertTwoClassField_le_hilbertClassField (p : ℕ) :
    hilbertTwoClassField p ≤ TauCeti.ClassFieldTheory.hilbertClassField (baseField p) := by
  rw [hilbertTwoClassField_eq_maxTwoSubfield]; exact maxTwoSubfield_le _

/-- `narrowHilbertTwoClassField p` is contained in `narrowHilbertClassField (baseField p)`. -/
theorem narrowHilbertTwoClassField_le_narrowHilbertClassField (p : ℕ) :
    narrowHilbertTwoClassField p ≤
      TauCeti.ClassFieldTheory.narrowHilbertClassField (baseField p) := by
  rw [narrowHilbertTwoClassField_eq_maxTwoSubfield]; exact maxTwoSubfield_le _

/-- `hilbertTwoClassField p` is contained in `narrowHilbertTwoClassField p`. -/
theorem hilbertTwoClassField_le_narrowHilbertTwoClassField (p : ℕ) :
    hilbertTwoClassField p ≤ narrowHilbertTwoClassField p :=
  sSup_le_sSup fun _ ⟨hE, hm⟩ =>
    ⟨hE.trans
      (TauCeti.ClassFieldTheory.hilbertClassField_le_narrowHilbertClassField (baseField p)), hm⟩

/-- Degree formula $[k_2^1 : k] = 2^{v_2(h(k))}$ for the Hilbert $2$-class field. -/
theorem finrank_hilbertTwoClassField (p : ℕ) :
    Module.finrank (baseField p) (hilbertTwoClassField p) =
      2 ^ (Nat.factorization (NumberField.classNumber (baseField p)) 2) := by
  rw [hilbertTwoClassField_eq_maxTwoSubfield, finrank_maxTwoSubfield,
    TauCeti.ClassFieldTheory.finrank_hilbertClassField]

/-- Degree formula $[k_2^{+,1} : k] = 2^{v_2(h^+(k))}$ for the narrow Hilbert $2$-class field. -/
theorem finrank_narrowHilbertTwoClassField (p : ℕ) :
    Module.finrank (baseField p) (narrowHilbertTwoClassField p) =
      2 ^ (Nat.factorization (Nat.card (NarrowClassGroup (baseField p))) 2) := by
  rw [narrowHilbertTwoClassField_eq_maxTwoSubfield, finrank_maxTwoSubfield,
    TauCeti.ClassFieldTheory.finrank_narrowHilbertClassField]

/-- Subfield characterization of `hilbertTwoClassField p`. -/
theorem le_hilbertTwoClassField_iff (p : ℕ)
    (E : IntermediateField (baseField p) (SeparableClosure (baseField p))) :
    E ≤ hilbertTwoClassField p ↔
      E ≤ TauCeti.ClassFieldTheory.hilbertClassField (baseField p) ∧
        ∃ m : ℕ, Module.finrank (baseField p) E = 2 ^ m := by
  rw [hilbertTwoClassField_eq_maxTwoSubfield]; exact le_maxTwoSubfield_iff _ E

/-- Subfield characterization of `narrowHilbertTwoClassField p`. -/
theorem le_narrowHilbertTwoClassField_iff (p : ℕ)
    (E : IntermediateField (baseField p) (SeparableClosure (baseField p))) :
    E ≤ narrowHilbertTwoClassField p ↔
      E ≤ TauCeti.ClassFieldTheory.narrowHilbertClassField (baseField p) ∧
        ∃ m : ℕ, Module.finrank (baseField p) E = 2 ^ m := by
  rw [narrowHilbertTwoClassField_eq_maxTwoSubfield]; exact le_maxTwoSubfield_iff _ E

private noncomputable def algEquivFieldRangeLocal {K L M : Type*} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] (ι : L →ₐ[K] M) : L ≃ₐ[K] ↥ι.fieldRange :=
  IntermediateField.topEquiv.symm.trans
    ((IntermediateField.equivMap (⊤ : IntermediateField K L) ι).trans
      (IntermediateField.equivOfEq (by ext x; simp [IntermediateField.mem_map])))

/-- Universal property of `hilbertTwoClassField p`: a finite $2$-power-degree extension $L / k$
embeds into `hilbertClassField (baseField p)` via $\iota$ if and only if its image lies in
`hilbertTwoClassField p`. -/
theorem fieldRange_le_hilbertTwoClassField_iff {p : ℕ} {L : Type*} [Field L]
    [Algebra (baseField p) L] {m : ℕ} (hdeg : Module.finrank (baseField p) L = 2 ^ m)
    (ι : L →ₐ[baseField p] SeparableClosure (baseField p)) :
    ι.fieldRange ≤ hilbertTwoClassField p ↔
      ι.fieldRange ≤ TauCeti.ClassFieldTheory.hilbertClassField (baseField p) := by
  rw [le_hilbertTwoClassField_iff]
  have hfr_deg : Module.finrank (baseField p) ι.fieldRange = 2 ^ m :=
    (algEquivFieldRangeLocal ι).toLinearEquiv.finrank_eq.symm.trans hdeg
  exact ⟨fun h => h.1, fun h => ⟨h, m, hfr_deg⟩⟩

/-- Universal property of `narrowHilbertTwoClassField p`: a finite $2$-power-degree extension
$L / k$ embeds into `narrowHilbertClassField (baseField p)` via $\iota$ if and only if its image
lies in `narrowHilbertTwoClassField p`. -/
theorem fieldRange_le_narrowHilbertTwoClassField_iff {p : ℕ} {L : Type*} [Field L]
    [Algebra (baseField p) L] {m : ℕ} (hdeg : Module.finrank (baseField p) L = 2 ^ m)
    (ι : L →ₐ[baseField p] SeparableClosure (baseField p)) :
    ι.fieldRange ≤ narrowHilbertTwoClassField p ↔
      ι.fieldRange ≤ TauCeti.ClassFieldTheory.narrowHilbertClassField (baseField p) := by
  rw [le_narrowHilbertTwoClassField_iff]
  have hfr_deg : Module.finrank (baseField p) ι.fieldRange = 2 ^ m :=
    (algEquivFieldRangeLocal ι).toLinearEquiv.finrank_eq.symm.trans hdeg
  exact ⟨fun h => h.1, fun h => ⟨h, m, hfr_deg⟩⟩

/-! ### 4. Identification of `hilbertTwoClassField` with $k_{\mathrm{gen}}$ -/

private lemma factorization_two_eq_one_of_mod_four_eq_two {n : ℕ} (hn : n % 4 = 2) :
    n.factorization 2 = 1 := by
  let q := n / 2
  have hnq : n = 2 * q := by omega
  have hq0 : q ≠ 0 := by omega
  have hq_odd : ¬ 2 ∣ q := by omega
  rw [hnq, Nat.factorization_mul (by decide) hq0, Finsupp.coe_add, Pi.add_apply,
    Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hq_odd]

private lemma eq_of_le_of_finrank_eq_local {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    {M N : IntermediateField F Ω} (hle : M ≤ N) [FiniteDimensional F N]
    (hdeg : Module.finrank F M = Module.finrank F N) : M = N := by
  apply le_antisymm hle
  let f : M →ₗ[F] N :=
    { toFun := fun x => ⟨x.1, hle x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective f := fun a b hab =>
    Subtype.ext (show (f a).1 = (f b).1 from congrArg Subtype.val hab)
  have hrange_top : LinearMap.range f = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hinj, hdeg]
  intro x hxN
  have hx_mem : (⟨x, hxN⟩ : N) ∈ LinearMap.range f := hrange_top.symm ▸ Submodule.mem_top
  obtain ⟨m, hm⟩ := hx_mem
  have hxm : (m : Ω) = x := congrArg Subtype.val hm
  exact hxm ▸ m.2

private lemma finrank_le_of_le_local {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    {M N : IntermediateField F Ω} (hle : M ≤ N) [FiniteDimensional F N] :
    Module.finrank F M ≤ Module.finrank F N := by
  let f : M →ₗ[F] N :=
    { toFun := fun x => ⟨x.1, hle x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective f := fun a b hab =>
    Subtype.ext (show (f a).1 = (f b).1 from congrArg Subtype.val hab)
  exact LinearMap.finrank_le_finrank_of_injective hinj

private lemma nonempty_algEquiv_of_fieldRange_eq {K L M : Type*} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] (ι : L →ₐ[K] M) {E : IntermediateField K M}
    (h : ι.fieldRange = E) : Nonempty (E ≃ₐ[K] L) :=
  ⟨(IntermediateField.equivOfEq h.symm).trans (algEquivFieldRangeLocal ι).symm⟩

private lemma numberField_intermediate_sepClosure {K : Type} [Field K] [NumberField K]
    (L : IntermediateField K (SeparableClosure K)) [FiniteDimensional K L] : NumberField L where
  to_finiteDimensional := Module.Finite.trans K L

private lemma le_narrowHilbert_of_unramified_intermediate {K : Type} [Field K] [NumberField K]
    (L : IntermediateField K (SeparableClosure K)) [FiniteDimensional K L] [IsGalois K L]
    (hCyc : IsCyclic (L ≃ₐ[K] L))
    (hunr : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) :
    L ≤ TauCeti.ClassFieldTheory.narrowHilbertClassField K := by
  have _ : NumberField L := numberField_intermediate_sepClosure L
  have _ : IsAbelianGalois K L := @IsAbelianGalois.of_isCyclic _ _ _ _ _ inferInstance hCyc
  have hfr : L.val.fieldRange ≤ TauCeti.ClassFieldTheory.narrowHilbertClassField K :=
    (TauCeti.ClassFieldTheory.fieldRange_le_narrowHilbertClassField_iff L.val).mpr hunr
  exact fun x hx => hfr ⟨⟨x, hx⟩, rfl⟩

private lemma fieldRange_extendGenus_le_hilbertClassField {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (ι : IntermediateField.extendScalars (baseField_le_genusField2p p) →ₐ[baseField p]
      SeparableClosure (baseField p)) :
    ι.fieldRange ≤ TauCeti.ClassFieldTheory.hilbertClassField (baseField p) := by
  let L := IntermediateField.extendScalars (baseField_le_genusField2p p)
  have _ : NumberField L := numberField_extendGenusField2p p
  have _ : IsAbelianGalois (baseField p) L := isAbelianGalois_extendGenusField2p p
  have hinf : IsUnramifiedAtInfinitePlaces (baseField p) L :=
    (isUnramifiedAtInfinitePlaces_iff_isTotallyReal (genusField2p p)
      (baseField_le_genusField2p p)).mpr inferInstance
  exact (TauCeti.ClassFieldTheory.fieldRange_le_hilbertClassField_iff ι).mpr
    ⟨isUnramifiedAt_extendGenusField2p hp hp4, hinf⟩

/-- For any prime $p \equiv 1 \pmod 4$ with $h(k) \equiv 2 \pmod 4$ and
$N(\varepsilon_{2p}) = -1$, every $k$-embedding of $k_{\mathrm{gen}}$ into
$\overline{k}^{\mathrm{sep}}$ has image equal to both `hilbertTwoClassField p` and
`narrowHilbertTwoClassField p`, and $k$ admits no cyclic quartic extension unramified at all
finite primes. -/
theorem hilbertTwoClassField_of_two_mod_four_and_neg_norm {p : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 1) (hh : NumberField.classNumber (baseField p) % 4 = 2)
    (hnorm : Algebra.norm ℚ ((fundamentalUnit2p p hp (by omega) : 𝓞 (baseField p)) :
      baseField p) = -1) :
    (∀ ι : IntermediateField.extendScalars (baseField_le_genusField2p p) →ₐ[baseField p]
        SeparableClosure (baseField p),
      ι.fieldRange = hilbertTwoClassField p ∧
        ι.fieldRange = narrowHilbertTwoClassField p) ∧
    Nonempty (hilbertTwoClassField p ≃ₐ[baseField p]
      IntermediateField.extendScalars (baseField_le_genusField2p p)) ∧
    ¬ ∃ L : IntermediateField (baseField p) (SeparableClosure (baseField p)),
        IsGalois (baseField p) L ∧
        IsCyclic (L ≃ₐ[baseField p] L) ∧
        Module.finrank (baseField p) L = 4 ∧
        ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 (baseField p)) w.asIdeal := by
  have hp2 : p ≠ 2 := by omega
  let Lgen := IntermediateField.extendScalars (baseField_le_genusField2p p)
  have _ : NumberField Lgen := numberField_extendGenusField2p p
  have hcard_eq : Nat.card (NarrowClassGroup (baseField p)) =
      NumberField.classNumber (baseField p) :=
    (card_narrowClassGroup_eq_classNumber_iff hp hp2).mpr hnorm
  have hdeg_gen : Module.finrank (baseField p) Lgen = 2 ^ 1 := by
    rw [pow_one]; exact finrank_genusField2p_over_baseField hp hp2
  have hdeg_h2 : Module.finrank (baseField p) (hilbertTwoClassField p) = 2 := by
    rw [finrank_hilbertTwoClassField, factorization_two_eq_one_of_mod_four_eq_two hh, pow_one]
  have hdeg_nh2 : Module.finrank (baseField p) (narrowHilbertTwoClassField p) = 2 := by
    rw [finrank_narrowHilbertTwoClassField, hcard_eq,
      factorization_two_eq_one_of_mod_four_eq_two hh, pow_one]
  have _ : FiniteDimensional (baseField p) (hilbertTwoClassField p) :=
    .of_finrank_pos (by rw [hdeg_h2]; decide)
  have _ : FiniteDimensional (baseField p) (narrowHilbertTwoClassField p) :=
    .of_finrank_pos (by rw [hdeg_nh2]; decide)
  have hall : ∀ ι : Lgen →ₐ[baseField p] SeparableClosure (baseField p),
      ι.fieldRange = hilbertTwoClassField p ∧
        ι.fieldRange = narrowHilbertTwoClassField p := by
    intro ι
    have hle_h2 : ι.fieldRange ≤ hilbertTwoClassField p :=
      (fieldRange_le_hilbertTwoClassField_iff hdeg_gen ι).mpr
        (fieldRange_extendGenus_le_hilbertClassField hp hp4 ι)
    have hfr_deg : Module.finrank (baseField p) ι.fieldRange = 2 :=
      (algEquivFieldRangeLocal ι).toLinearEquiv.finrank_eq.symm.trans
        (finrank_genusField2p_over_baseField hp hp2)
    exact ⟨eq_of_le_of_finrank_eq_local hle_h2 (hfr_deg.trans hdeg_h2.symm),
      eq_of_le_of_finrank_eq_local
        (hle_h2.trans (hilbertTwoClassField_le_narrowHilbertTwoClassField p))
        (hfr_deg.trans hdeg_nh2.symm)⟩
  obtain ⟨ι₀⟩ : Nonempty (Lgen →ₐ[baseField p] SeparableClosure (baseField p)) :=
    ⟨IsSepClosed.lift⟩
  refine ⟨hall, nonempty_algEquiv_of_fieldRange_eq ι₀ (hall ι₀).1, ?_⟩
  rintro ⟨L, hGal, hCyc, hdeg4, hunr⟩
  have _ : FiniteDimensional (baseField p) L := .of_finrank_pos (by rw [hdeg4]; decide)
  have hle_nh : L ≤ TauCeti.ClassFieldTheory.narrowHilbertClassField (baseField p) :=
    @le_narrowHilbert_of_unramified_intermediate (baseField p) _ _ L _ hGal hCyc hunr
  have hle_nh2 : L ≤ narrowHilbertTwoClassField p :=
    (le_narrowHilbertTwoClassField_iff p L).mpr ⟨hle_nh, 2, hdeg4⟩
  have hle_deg := finrank_le_of_le_local hle_nh2
  rw [hdeg4, hdeg_nh2] at hle_deg
  omega

/-- For any prime $p \equiv 5 \pmod 8$, $h(k) \equiv 2 \pmod 4$, $h^+(k) = h(k)$,
$N(\varepsilon_{2p}) = -1$, `hilbertTwoClassField p` has degree $2$ over $k$ and coincides with
every image of $k_{\mathrm{gen}}$ in $\overline{k}^{\mathrm{sep}}$, whereas the full
`hilbertClassField (baseField p)` coincides with $k_{\mathrm{gen}}$ if and only if $h(k) = 2$. -/
theorem classNumber_and_hilbertTwoClassField_of_mod_eight_eq_five {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 5) :
    NumberField.classNumber (baseField p) % 4 = 2 ∧
      Nat.card (NarrowClassGroup (baseField p)) = NumberField.classNumber (baseField p) ∧
      Algebra.norm ℚ ((fundamentalUnit2p p hp (by omega) : 𝓞 (baseField p)) : baseField p) = -1 ∧
      Module.finrank (baseField p) (hilbertTwoClassField p) = 2 ∧
      Nonempty (hilbertTwoClassField p ≃ₐ[baseField p]
        IntermediateField.extendScalars (baseField_le_genusField2p p)) ∧
      (∀ ι : IntermediateField.extendScalars (baseField_le_genusField2p p) →ₐ[baseField p]
          SeparableClosure (baseField p),
        ι.fieldRange = hilbertTwoClassField p ∧
          (ι.fieldRange = TauCeti.ClassFieldTheory.hilbertClassField (baseField p) ↔
            NumberField.classNumber (baseField p) = 2)) := by
  have hp2 : p ≠ 2 := by omega
  have hp4 : p % 4 = 1 := by omega
  have hnarrow_mod4 := narrowClassNumber_mod_four_eq_two_of_mod_eight_ne_one hp hp2 (by omega)
  have heven_h := (even_classNumber_of_mod_four_eq_one hp hp4).1
  have hnorm :
      Algebra.norm ℚ ((fundamentalUnit2p p hp hp2 : 𝓞 (baseField p)) : baseField p) = -1 := by
    rcases norm_fundamentalUnit2p_dichotomy hp hp2 with h1 | hneg1
    · have htwo := (card_narrowClassGroup_eq_two_mul_classNumber_iff hp hp2).mpr h1
      obtain ⟨k, hk⟩ := heven_h
      rw [htwo, hk] at hnarrow_mod4; omega
    · exact hneg1
  have hcard_eq : Nat.card (NarrowClassGroup (baseField p)) =
      NumberField.classNumber (baseField p) :=
    (card_narrowClassGroup_eq_classNumber_iff hp hp2).mpr hnorm
  have hh_mod4 : NumberField.classNumber (baseField p) % 4 = 2 := hcard_eq ▸ hnarrow_mod4
  have hdeg_h2 : Module.finrank (baseField p) (hilbertTwoClassField p) = 2 := by
    rw [finrank_hilbertTwoClassField,
      factorization_two_eq_one_of_mod_four_eq_two hh_mod4, pow_one]
  obtain ⟨hall, hnonempty, _⟩ :=
    hilbertTwoClassField_of_two_mod_four_and_neg_norm hp hp4 hh_mod4 hnorm
  refine ⟨hh_mod4, hcard_eq, hnorm, hdeg_h2, hnonempty, fun ι => ⟨(hall ι).1, ?_⟩⟩
  have hfr_deg : Module.finrank (baseField p) ι.fieldRange = 2 :=
    (algEquivFieldRangeLocal ι).toLinearEquiv.finrank_eq.symm.trans
      (finrank_genusField2p_over_baseField hp hp2)
  constructor
  · intro heq
    have hdeg_hcf := congrArg
      (fun E : IntermediateField (baseField p) (SeparableClosure (baseField p)) =>
        Module.finrank (baseField p) E) heq
    rw [hfr_deg, TauCeti.ClassFieldTheory.finrank_hilbertClassField] at hdeg_hcf
    exact hdeg_hcf.symm
  · intro hh2
    exact eq_of_le_of_finrank_eq_local (fieldRange_extendGenus_le_hilbertClassField hp hp4 ι)
      (by rw [hfr_deg, TauCeti.ClassFieldTheory.finrank_hilbertClassField, hh2])

/-- Non-vacuity witness at $p = 5$ for `hilbertTwoClassField_of_two_mod_four_and_neg_norm`. -/
theorem nonvacuous_two_mod_four_and_neg_norm_p5 :
    Nat.Prime 5 ∧
      5 % 4 = 1 ∧
      NumberField.classNumber (baseField 5) % 4 = 2 ∧
      Algebra.norm ℚ
        ((fundamentalUnit2p 5 (by decide) (by decide) : 𝓞 (baseField 5)) : baseField 5) = -1 := by
  have hp5 : Nat.Prime 5 := by decide
  obtain ⟨hh, _, hnorm, _, _, _⟩ :=
    classNumber_and_hilbertTwoClassField_of_mod_eight_eq_five hp5 (by decide)
  exact ⟨hp5, by decide, hh, hnorm⟩

/-! ### 5. Counterexample at $p = 173$: $6 \mid h(\mathbb{Q}(\sqrt{346}))$ -/

private lemma ideal_eq_of_mul_eq_of_coprime {R : Type*} [CommRing R]
    {I J A B : Ideal R} (hmul : I * J = A * B) (hIB : IsCoprime I B) (hAJ : IsCoprime A J) :
    I = A := by
  apply le_antisymm
  · obtain ⟨a₀, ha₀, j₀, hj₀, h1⟩ := Ideal.isCoprime_iff_exists.mp hAJ
    intro x hx
    have hx1 : x = x * a₀ + x * j₀ := by linear_combination -x * h1
    have hxj : x * j₀ ∈ A * B := by rw [← hmul]; exact Ideal.mul_mem_mul hx hj₀
    rw [hx1]
    exact Ideal.add_mem A (Ideal.mul_mem_left A x ha₀) (Ideal.mul_le_left hxj)
  · obtain ⟨i₀, hi₀, b₀, hb₀, h1⟩ := Ideal.isCoprime_iff_exists.mp hIB
    intro y hy
    have hy1 : y = y * i₀ + y * b₀ := by linear_combination -y * h1
    have hyb : y * b₀ ∈ I * J := by rw [hmul]; exact Ideal.mul_mem_mul hy hb₀
    rw [hy1]
    exact Ideal.add_mem I (Ideal.mul_mem_left I y hi₀) (Ideal.mul_le_left hyb)

private lemma exists_zpow_mem_Ico {x c : ℝ} (hx : 0 < x) (hc : 1 < c) :
    ∃ n : ℤ, 1 ≤ x * c ^ n ∧ x * c ^ n < c := by
  have hc_pos : 0 < c := by linarith
  have hlogc : 0 < Real.log c := Real.log_pos hc
  let t : ℝ := Real.log x / Real.log c
  let n : ℤ := -⌊t⌋
  have hexp : (t + (n : ℝ)) * Real.log c = Real.log (x * c ^ n) := by
    rw [add_mul, div_mul_cancel₀ _ hlogc.ne', Real.log_mul hx.ne' (zpow_pos hc_pos n).ne',
      Real.log_zpow]
  refine ⟨n, ?_, ?_⟩
  · have hle : ⌊t⌋ ≤ t := Int.floor_le t
    have h0 : 0 ≤ Real.log (x * c ^ n) :=
      hexp ▸ mul_nonneg (by dsimp [n]; push_cast; linarith) hlogc.le
    rw [← Real.log_one] at h0
    exact (Real.log_le_log_iff zero_lt_one (mul_pos hx (zpow_pos hc_pos n))).mp h0
  · have hlt : t < ⌊t⌋ + 1 := Int.lt_floor_add_one t
    have h1 : Real.log (x * c ^ n) < Real.log c := by
      rw [← hexp]
      have htn : t + (n : ℝ) < 1 := by dsimp [n]; push_cast; linarith
      nlinarith
    exact (Real.log_lt_log_iff (mul_pos hx (zpow_pos hc_pos n)) hc_pos).mp h1

private lemma sq_ne_of_lt_sq {a k N : ℤ} (h1 : k ^ 2 < N) (h2 : N < (k + 1) ^ 2) :
    a ^ 2 ≠ N := by
  intro h
  have ha : a ≤ k ∨ k + 1 ≤ a := by omega
  have hna : -a ≤ k ∨ k + 1 ≤ -a := by omega
  rcases ha with ha | ha <;> rcases hna with hna | hna <;> nlinarith

private lemma norm_int_quadratic_173 (hp173 : Nat.Prime 173) (a b : ℤ) :
    Algebra.norm ℤ ((a : 𝓞 (baseField 173)) + (b : 𝓞 (baseField 173)) * thetaBaseInt 173) =
      a ^ 2 - 346 * b ^ 2 := by
  have hp2 : (173 : ℕ) ≠ 2 := by decide
  have hmin := minpoly_thetaBaseInt hp173 hp2
  have hgen := adjoin_thetaBaseInt 173
  let θ := thetaBaseInt 173
  let σ := NumberField.ringOfIntegersQuadraticConj hmin hgen
  have hθ_sq : θ ^ 2 = (346 : 𝓞 (baseField 173)) := by simpa using NumberField.gen_sq hmin
  have hσθ : σ θ = -θ := NumberField.ringOfIntegersQuadraticConj_gen hmin hgen
  let z : 𝓞 (baseField 173) := (a : 𝓞 (baseField 173)) + (b : 𝓞 (baseField 173)) * θ
  have hmul : z * σ z = ((a ^ 2 - 346 * b ^ 2 : ℤ) : 𝓞 (baseField 173)) := by
    dsimp [z]; rw [map_add, map_mul, map_intCast, map_intCast, hσθ]; push_cast
    linear_combination -(b : 𝓞 (baseField 173)) ^ 2 * hθ_sq
  have hQ := (NumberField.norm_eq_intCast_iff_mul_ringOfIntegersQuadraticConj_eq_intCast
    hmin hgen (x := z) (n := a ^ 2 - 346 * b ^ 2)).mpr hmul
  have hcast : ((Algebra.norm ℤ z : ℤ) : ℚ) = ((a ^ 2 - 346 * b ^ 2 : ℤ) : ℚ) := by
    rw [Algebra.coe_norm_int]; exact hQ
  exact_mod_cast hcast

private lemma exists_coords_ringOfIntegers_173 (hp173 : Nat.Prime 173) (z : 𝓞 (baseField 173)) :
    ∃ a b : ℤ, z = (a : 𝓞 (baseField 173)) + (b : 𝓞 (baseField 173)) * thetaBaseInt 173 := by
  have hp2 : (173 : ℕ) ≠ 2 := by decide
  have hmin := minpoly_thetaBaseInt hp173 hp2
  have htop := NumberField.adjoin_gen_eq_top_of_mod_four_ne_one hmin (adjoin_thetaBaseInt 173)
    (squarefree_two_mul_prime hp173 hp2) (by decide)
  let θ := thetaBaseInt 173
  have hθ_sq : θ ^ 2 = (346 : 𝓞 (baseField 173)) := by simpa using NumberField.gen_sq hmin
  have hz_mem : z ∈ Algebra.adjoin ℤ {θ} := by rw [htop]; trivial
  refine Algebra.adjoin_induction
    (p := fun w _ => ∃ a b : ℤ, w = (a : 𝓞 (baseField 173)) + (b : 𝓞 (baseField 173)) * θ)
    (fun x hx => ⟨0, 1, by simp [Set.mem_singleton_iff.mp hx]⟩) (fun r => ⟨r, 0, by simp⟩)
    (fun _ _ _ _ ⟨a₁, b₁, hx⟩ ⟨a₂, b₂, hy⟩ => ⟨a₁ + a₂, b₁ + b₂, by rw [hx, hy]; push_cast; ring⟩)
    (fun _ _ _ _ ⟨a₁, b₁, hx⟩ ⟨a₂, b₂, hy⟩ => ⟨a₁ * a₂ + 346 * b₁ * b₂, a₁ * b₂ + b₁ * a₂, by
      rw [hx, hy]; push_cast
      linear_combination (b₁ : 𝓞 (baseField 173)) * (b₂ : 𝓞 (baseField 173)) * hθ_sq⟩)
    hz_mem

private noncomputable def reHom173 : 𝓞 (baseField 173) →+* ℝ where
  toFun z := (((z : 𝓞 (baseField 173)) : baseField 173) : ℂ).re
  map_one' := Complex.one_re
  map_zero' := Complex.zero_re
  map_add' _ _ := Complex.add_re _ _
  map_mul' x y := by
    have him : ∀ w : baseField 173, (w : ℂ).im = 0 := fun w =>
      Complex.conj_eq_iff_im.mp (congrFun (congrArg DFunLike.coe
        (IsTotallyReal.complexEmbedding_isReal (baseField 173).val.toRingHom)) w)
    have hmulC : (((x * y : 𝓞 (baseField 173)) : baseField 173) : ℂ) =
        (((x : 𝓞 (baseField 173)) : baseField 173) : ℂ) *
          (((y : 𝓞 (baseField 173)) : baseField 173) : ℂ) := rfl
    rw [hmulC, Complex.mul_re, him _, him _, mul_zero, sub_zero]

private lemma reHom173_theta : reHom173 (thetaBaseInt 173) = Real.sqrt 346 := by
  change (((thetaBaseInt 173 : 𝓞 (baseField 173)) : baseField 173) : ℂ).re = Real.sqrt 346
  rw [thetaBaseInt_coe_complex, sqrtTwoPrimeC_def, sqrtTwoC_def, sqrtPrimeC_def,
    ← Complex.ofReal_mul, Complex.ofReal_re, ← Real.sqrt_mul (by norm_num)]
  norm_num

private lemma three_dvd_classNumber_173 (hp173 : Nat.Prime 173) :
    3 ∣ NumberField.classNumber (baseField 173) := by
  let R := 𝓞 (baseField 173)
  let θ : R := thetaBaseInt 173
  have hθ_sq : θ ^ 2 = (346 : R) := by
    simpa using NumberField.gen_sq (minpoly_thetaBaseInt hp173 (by decide))
  let 𝔮₃ : Ideal R := Ideal.span {(3 : R), 1 + θ}
  let 𝔮₃' : Ideal R := Ideal.span {(3 : R), 1 - θ}
  have hprod3 : 𝔮₃ * 𝔮₃' = Ideal.span {(3 : R)} := by
    apply le_antisymm
    · rw [Ideal.mul_le]; intro a ha b hb
      rw [Ideal.mem_span_pair] at ha hb; obtain ⟨x₁, y₁, rfl⟩ := ha; obtain ⟨x₂, y₂, rfl⟩ := hb
      exact Ideal.mem_span_singleton.mpr
        ⟨3 * x₁ * x₂ + x₁ * y₂ * (1 - θ) + y₁ * x₂ * (1 + θ) - 115 * y₁ * y₂, by
          linear_combination -y₁ * y₂ * hθ_sq⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      have h9 : (3 : R) * 3 ∈ 𝔮₃ * 𝔮₃' :=
        Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
      have h345 : (1 + θ) * (1 - θ) ∈ 𝔮₃ * 𝔮₃' :=
        Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
      have h3_eq : (3 : R) = (-38 : R) * ((3 : R) * 3) - (1 + θ) * (1 - θ) := by
        linear_combination -hθ_sq
      exact h3_eq ▸ Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h9) h345
  let γ : R := 373 - 20 * θ
  let γ' : R := 373 + 20 * θ
  have hγγ' : γ * γ' = (3 : R) ^ 6 := by dsimp [γ, γ']; linear_combination -400 * hθ_sq
  have hmul6 : 𝔮₃ ^ 6 * 𝔮₃' ^ 6 = Ideal.span {γ} * Ideal.span {γ'} := by
    rw [← mul_pow, hprod3, Ideal.span_singleton_pow,
      Ideal.span_singleton_mul_span_singleton, hγγ']
  have hcop_q_γ' : IsCoprime 𝔮₃ (Ideal.span {γ'}) :=
    Ideal.isCoprime_iff_exists.mpr ⟨118 * (3 : R) + 20 * (1 + θ),
      Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))),
      -γ', neg_mem (Ideal.subset_span rfl), by dsimp [γ']; ring⟩
  have hcop_γ_q' : IsCoprime (Ideal.span {γ}) 𝔮₃' :=
    Ideal.isCoprime_iff_exists.mpr ⟨-γ, neg_mem (Ideal.subset_span rfl),
      118 * (3 : R) + 20 * (1 - θ),
      Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))), by dsimp [γ]; ring⟩
  have hq6_eq : 𝔮₃ ^ 6 = Ideal.span {γ} :=
    ideal_eq_of_mul_eq_of_coprime hmul6 hcop_q_γ'.pow_left hcop_γ_q'.pow_right
  have hq_ne : 𝔮₃ ≠ ⊥ := fun hbot => by
    have h3in : (3 : R) ∈ 𝔮₃ := Ideal.subset_span (by simp)
    rw [hbot, Ideal.mem_bot] at h3in
    have h3 : reHom173 (3 : R) = 3 := map_ofNat reHom173 3
    rw [h3in, map_zero] at h3; norm_num at h3
  let J : (Ideal R)⁰ := ⟨𝔮₃ ^ 2, mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero 2 hq_ne)⟩
  have hJ3_one : (ClassGroup.mk0 J) ^ 3 = 1 := by
    have hq6_mem : 𝔮₃ ^ 6 ∈ (Ideal R)⁰ :=
      mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero 6 hq_ne)
    have hJ3_eq : J ^ 3 = ⟨𝔮₃ ^ 6, hq6_mem⟩ := Subtype.ext (by
      change (𝔮₃ ^ 2) ^ 3 = 𝔮₃ ^ 6; rw [← pow_mul])
    rw [← map_pow, hJ3_eq, ClassGroup.mk0_eq_one_iff]
    exact ⟨⟨γ, hq6_eq⟩⟩
  have hq2_ne_span3 : 𝔮₃ ^ 2 ≠ Ideal.span {(3 : R)} := by
    intro heq3
    have hcop_qq' : IsCoprime 𝔮₃ 𝔮₃' :=
      Ideal.isCoprime_iff_exists.mpr ⟨(3 : R) - (1 + θ),
        Ideal.sub_mem _ (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)),
        -(1 - θ), neg_mem (Ideal.subset_span (by simp)), by ring⟩
    obtain ⟨u, hu, v, hv, h1⟩ := Ideal.isCoprime_iff_exists.mp (hcop_qq'.pow_left (m := 2))
    rw [heq3] at hu
    have hu' : u ∈ 𝔮₃' :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (by simp))) hu
    obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.mp (h1 ▸ Ideal.add_mem _ hu' hv)
    have hdiv3 : 1 + θ = (3 : R) * (x * (1 + θ) - 115 * y) := by
      have hmul1 : (x * 3 + y * (1 - θ)) * (1 + θ) = 1 + θ := by rw [hxy, one_mul]
      linear_combination -hmul1 - y * hθ_sq
    have hdvd_norm := congrArg (Algebra.norm ℤ) hdiv3
    have hn1 : Algebra.norm ℤ (1 + θ) = -345 := by
      simpa using norm_int_quadratic_173 hp173 1 1
    have hn3 : Algebra.norm ℤ (3 : R) = 9 := by
      simpa using norm_int_quadratic_173 hp173 3 0
    rw [map_mul, hn1, hn3] at hdvd_norm
    omega
  have hJ_ne1 : ClassGroup.mk0 J ≠ 1 := by
    intro h1
    obtain ⟨⟨α, hα_span⟩⟩ := (ClassGroup.mk0_eq_one_iff J.2).mp h1
    change 𝔮₃ ^ 2 = Ideal.span {α} at hα_span
    have hspan6 : Ideal.span {α ^ 3} = Ideal.span {γ} := by
      rw [← Ideal.span_singleton_pow, ← hα_span, ← pow_mul, hq6_eq]
    obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan6
    have hu_norm_mul : Algebra.norm ℤ (u : R) * Algebra.norm ℤ ((u⁻¹ : Rˣ) : R) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hγ_norm : Algebra.norm ℤ γ = 729 := by
      have hγ_eq : γ = ((373 : ℤ) : R) + ((-20 : ℤ) : R) * thetaBaseInt 173 := by
        dsimp [γ, θ]; push_cast; ring
      rw [hγ_eq]; exact norm_int_quadratic_173 hp173 373 (-20)
    have hα3_norm : (Algebra.norm ℤ α) ^ 3 * Algebra.norm ℤ (u : R) = 729 := by
      have := congrArg (Algebra.norm ℤ) hu; rwa [map_mul, map_pow, hγ_norm] at this
    have hα_norm : Algebra.norm ℤ α = 9 ∨ Algebra.norm ℤ α = -9 := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hu_norm_mul with ⟨hu1, _⟩ | ⟨hu1, _⟩
      · left; exact (Odd.strictMono_pow (by decide : Odd 3)).injective
          (by rw [hu1, mul_one] at hα3_norm; omega : (Algebra.norm ℤ α) ^ 3 = 9 ^ 3)
      · right; exact (Odd.strictMono_pow (by decide : Odd 3)).injective
          (by rw [hu1] at hα3_norm; omega : (Algebra.norm ℤ α) ^ 3 = (-9) ^ 3)
    let η_val : R := 93 + 5 * θ
    let η_inv : R := -93 + 5 * θ
    have hη_mul : η_val * η_inv = 1 := by dsimp [η_val, η_inv]; linear_combination 25 * hθ_sq
    let η : Rˣ := ⟨η_val, η_inv, hη_mul, mul_comm η_val η_inv ▸ hη_mul⟩
    have hsqrt_gt : (18.6 : ℝ) < Real.sqrt 346 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 18.6)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt_lt : Real.sqrt 346 < 18.61 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 18.61)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hη_re : reHom173 (η : R) = 93 + 5 * Real.sqrt 346 := by
      change reHom173 (93 + 5 * thetaBaseInt 173) = _
      rw [map_add, map_mul, map_ofNat, map_ofNat, reHom173_theta]
    have hα_re_ne0 : reHom173 α ≠ 0 := by
      obtain ⟨a₀, b₀, hα0⟩ := exists_coords_ringOfIntegers_173 hp173 α
      intro hre0
      have hre_val : (a₀ : ℝ) + (b₀ : ℝ) * Real.sqrt 346 = 0 := by
        rw [hα0] at hre0; simpa [map_add, map_mul, reHom173_theta] using hre0
      have hprod0 : ((a₀ : ℝ) + (b₀ : ℝ) * Real.sqrt 346) *
          ((a₀ : ℝ) - (b₀ : ℝ) * Real.sqrt 346) =
          (a₀ : ℝ) ^ 2 - 346 * (b₀ : ℝ) ^ 2 := by
        linear_combination -(b₀ : ℝ) ^ 2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 346)
      rw [hre_val, zero_mul] at hprod0
      rw [hα0, norm_int_quadratic_173 hp173] at hα_norm
      rcases hα_norm with h9 | h9
      · have h9R : (a₀ : ℝ) ^ 2 - 346 * (b₀ : ℝ) ^ 2 = 9 := by exact_mod_cast h9
        linarith
      · have h9R : (a₀ : ℝ) ^ 2 - 346 * (b₀ : ℝ) ^ 2 = -9 := by exact_mod_cast h9
        linarith
    let α₁ : R := if 0 < reHom173 α then α else -α
    have hα₁_pos : 0 < reHom173 α₁ := by
      dsimp [α₁]; split_ifs with h
      · exact h
      · rw [map_neg]; exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hα_re_ne0)
    have hα₁_span : Ideal.span {α₁} = Ideal.span {α} := by
      dsimp [α₁]; split_ifs
      · rfl
      · exact Ideal.span_singleton_neg α
    have hα₁_norm : Algebra.norm ℤ α₁ = 9 ∨ Algebra.norm ℤ α₁ = -9 := by
      dsimp [α₁]; split_ifs
      · exact hα_norm
      · have hneg1 : Algebra.norm ℤ (-1 : R) = 1 := by
          simpa using norm_int_quadratic_173 hp173 (-1) 0
        rwa [show -α = (-1 : R) * α by ring, map_mul, hneg1, one_mul]
    obtain ⟨n, hn_ge1, hn_lt⟩ := exists_zpow_mem_Ico hα₁_pos (by linarith : 1 < reHom173 (η : R))
    let β : R := α₁ * ((η ^ n : Rˣ) : R)
    have hβ_span : Ideal.span {β} = Ideal.span {α} := by
      dsimp [β]; rw [Ideal.span_singleton_mul_right_unit (η ^ n).isUnit, hα₁_span]
    have hηn_re : reHom173 ((η ^ n : Rˣ) : R) = (reHom173 (η : R)) ^ n := by
      let φ : Rˣ →* ℝˣ := Units.map reHom173.toMonoidHom
      change ((φ (η ^ n) : ℝˣ) : ℝ) = (((φ η : ℝˣ) : ℝ)) ^ n
      rw [map_zpow, Units.val_zpow_eq_zpow_val]
    have hβ_ge1 : 1 ≤ reHom173 β := by dsimp [β]; rw [map_mul, hηn_re]; exact hn_ge1
    have hβ_lt187 : reHom173 β < 187 := by dsimp [β]; rw [map_mul, hηn_re]; linarith
    have hηn_norm : Algebra.norm ℤ ((η ^ n : Rˣ) : R) = 1 ∨
        Algebra.norm ℤ ((η ^ n : Rˣ) : R) = -1 := by
      have hm : Algebra.norm ℤ ((η ^ n : Rˣ) : R) *
          Algebra.norm ℤ (((η ^ n)⁻¹ : Rˣ) : R) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hm with ⟨h1', _⟩ | ⟨h1', _⟩
      · exact Or.inl h1'
      · exact Or.inr h1'
    have hβ_norm : Algebra.norm ℤ β = 9 ∨ Algebra.norm ℤ β = -9 := by
      dsimp [β]; rw [map_mul]
      rcases hα₁_norm with h9 | h9 <;> rcases hηn_norm with hu1 | hu1 <;> rw [h9, hu1]
      · exact Or.inl (by norm_num)
      · exact Or.inr (by norm_num)
      · exact Or.inr (by norm_num)
      · exact Or.inl (by norm_num)
    obtain ⟨a, b, hβ_ab⟩ := exists_coords_ringOfIntegers_173 hp173 β
    have hab_norm : a ^ 2 - 346 * b ^ 2 = 9 ∨ a ^ 2 - 346 * b ^ 2 = -9 := by
      rwa [hβ_ab, norm_int_quadratic_173 hp173] at hβ_norm
    have hx_eq : reHom173 β = (a : ℝ) + (b : ℝ) * Real.sqrt 346 := by
      rw [hβ_ab]; simp [map_add, map_mul, reHom173_theta]
    let x : ℝ := (a : ℝ) + (b : ℝ) * Real.sqrt 346
    let y : ℝ := (a : ℝ) - (b : ℝ) * Real.sqrt 346
    have hx_ge1 : 1 ≤ x := by dsimp [x]; linarith
    have hx_lt187 : x < 187 := by dsimp [x]; linarith
    have hxy : x * y = 9 ∨ x * y = -9 := by
      have hprod_xy : x * y = (a : ℝ) ^ 2 - 346 * (b : ℝ) ^ 2 := by
        dsimp [x, y]; linear_combination -(b : ℝ) ^ 2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 346)
      rw [hprod_xy]
      rcases hab_norm with h9 | h9
      · left; exact_mod_cast h9
      · right; exact_mod_cast h9
    have hy_bounds : -9 ≤ y ∧ y ≤ 9 := by
      rcases hxy with h9 | h9 <;> constructor <;> nlinarith
    have hdiff : 2 * (b : ℝ) * Real.sqrt 346 = x - y := by dsimp [x, y]; ring
    have hb_nonneg : 0 ≤ b := by
      by_contra hb_neg
      have hb_le : (b : ℝ) ≤ -1 := by exact_mod_cast (show b ≤ -1 by omega)
      nlinarith
    have hb_le5 : b ≤ 5 := by
      by_contra hb_gt
      have hb_ge : (6 : ℝ) ≤ b := by exact_mod_cast (show 6 ≤ b by omega)
      nlinarith
    interval_cases b
    · simp only [sq, mul_zero, sub_zero] at hab_norm
      rcases hab_norm with ha9 | ha9
      · have ha_ge1R : (1 : ℝ) ≤ (a : ℝ) := by
          rw [Int.cast_zero, zero_mul, add_zero] at hx_eq
          linarith
        have ha_pos : 1 ≤ a := by exact_mod_cast ha_ge1R
        have ha3 : a = 3 := by nlinarith
        have hβ3 : β = (3 : R) := by rw [hβ_ab, ha3]; simp
        exact hq2_ne_span3 (hα_span.trans (hβ_span.symm.trans (by rw [hβ3])))
      · nlinarith
    · rcases hab_norm with h | h
      · exact sq_ne_of_lt_sq (a := a) (k := 18) (N := 355) (by norm_num) (by norm_num) (by omega)
      · exact sq_ne_of_lt_sq (a := a) (k := 18) (N := 337) (by norm_num) (by norm_num) (by omega)
    · rcases hab_norm with h | h
      · exact sq_ne_of_lt_sq (a := a) (k := 37) (N := 1393) (by norm_num) (by norm_num) (by omega)
      · exact sq_ne_of_lt_sq (a := a) (k := 37) (N := 1375) (by norm_num) (by norm_num) (by omega)
    · rcases hab_norm with h | h
      · exact sq_ne_of_lt_sq (a := a) (k := 55) (N := 3123) (by norm_num) (by norm_num) (by omega)
      · exact sq_ne_of_lt_sq (a := a) (k := 55) (N := 3105) (by norm_num) (by norm_num) (by omega)
    · rcases hab_norm with h | h
      · exact sq_ne_of_lt_sq (a := a) (k := 74) (N := 5545) (by norm_num) (by norm_num) (by omega)
      · exact sq_ne_of_lt_sq (a := a) (k := 74) (N := 5527) (by norm_num) (by norm_num) (by omega)
    · rcases hab_norm with h | h
      · exact sq_ne_of_lt_sq (a := a) (k := 93) (N := 8659) (by norm_num) (by norm_num) (by omega)
      · exact sq_ne_of_lt_sq (a := a) (k := 92) (N := 8641) (by norm_num) (by norm_num) (by omega)
  have hord3 : orderOf (ClassGroup.mk0 J) = 3 := orderOf_eq_prime hJ3_one hJ_ne1
  rw [NumberField.classNumber, ← hord3]
  exact orderOf_dvd_card

/-- **Counterexample at $p = 173$**: $173 \equiv 5 \pmod 8$ is prime with
$h(\mathbb{Q}(\sqrt{346})) \equiv 2 \pmod 4$, yet $6 \mid h(\mathbb{Q}(\sqrt{346}))$, so the full
Hilbert class field `hilbertClassField (baseField 173)` does not have degree $2$ over
$\mathbb{Q}(\sqrt{346})$ and is not isomorphic over $\mathbb{Q}(\sqrt{346})$ to
$k_{\mathrm{gen}} = \mathbb{Q}(\sqrt{2}, \sqrt{173})$. -/
theorem counterexample_p173_hilbertClassField_ne_genusField :
    Nat.Prime 173 ∧
      173 % 8 = 5 ∧
      NumberField.classNumber (baseField 173) % 4 = 2 ∧
      6 ∣ NumberField.classNumber (baseField 173) ∧
      Module.finrank (baseField 173)
        (TauCeti.ClassFieldTheory.hilbertClassField (baseField 173)) ≠ 2 ∧
      IsEmpty (TauCeti.ClassFieldTheory.hilbertClassField (baseField 173) ≃ₐ[baseField 173]
        IntermediateField.extendScalars (baseField_le_genusField2p 173)) := by
  have hp173 : Nat.Prime 173 := by norm_num
  have hp8 : 173 % 8 = 5 := by decide
  obtain ⟨hh_mod4, _, _, _, _, _⟩ :=
    classNumber_and_hilbertTwoClassField_of_mod_eight_eq_five hp173 hp8
  have h6 : 6 ∣ NumberField.classNumber (baseField 173) :=
    (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd (by omega)
      (three_dvd_classNumber_173 hp173)
  have hpos : 0 < NumberField.classNumber (baseField 173) := NumberField.classNumber_pos _
  have hne2 : Module.finrank (baseField 173)
      (TauCeti.ClassFieldTheory.hilbertClassField (baseField 173)) ≠ 2 := by
    rw [TauCeti.ClassFieldTheory.finrank_hilbertClassField]; omega
  refine ⟨hp173, hp8, hh_mod4, h6, hne2, ⟨fun e => hne2 ?_⟩⟩
  rw [e.toLinearEquiv.finrank_eq]
  exact finrank_genusField2p_over_baseField hp173 (by decide)

/-! ### 6. Reasonableness of $F = \mathbb{Q}(\sqrt{2})$ -/

/-- `sqrtTwoField` ($\mathbb{Q}(\sqrt{2})$) is a `NumberField`. -/
instance instNumberFieldSqrtTwoField : NumberField sqrtTwoField where
  to_finiteDimensional := .of_finrank_pos (by rw [finrank_sqrtTwoField]; decide)

private noncomputable def thetaTwo : 𝓞 sqrtTwoField :=
  NumberField.integralSqrt (d := 2)
    (x := ⟨sqrtTwoC, by rw [sqrtTwoField_def]; exact mem_adjoin_simple_self ℚ _⟩)
    (by apply Subtype.ext; change sqrtTwoC ^ 2 = _; rw [sqrtTwoC_sq]; rfl)

private lemma adjoin_thetaTwo : Algebra.adjoin ℚ {(thetaTwo : sqrtTwoField)} = ⊤ := by
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic _)]
  have htop : IntermediateField.adjoin ℚ {(thetaTwo : sqrtTwoField)} = ⊤ := by
    apply eq_top_iff.mpr; intro y _
    have hyC : y.1 ∈ IntermediateField.adjoin ℚ {sqrtTwoC} := by
      rw [← sqrtTwoField_def]; exact y.2
    have hmap : (IntermediateField.adjoin ℚ {(thetaTwo : sqrtTwoField)}).map sqrtTwoField.val =
        IntermediateField.adjoin ℚ {sqrtTwoC} := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]
      have hval : sqrtTwoField.val (thetaTwo : sqrtTwoField) = sqrtTwoC := by
        change (algebraMap (𝓞 sqrtTwoField) sqrtTwoField thetaTwo : ℂ) = sqrtTwoC
        rw [thetaTwo, NumberField.algebraMap_integralSqrt]
      rw [hval]
    have hyM : y.1 ∈
        (IntermediateField.adjoin ℚ {(thetaTwo : sqrtTwoField)}).map sqrtTwoField.val :=
      hmap.symm ▸ hyC
    rw [IntermediateField.mem_map] at hyM
    obtain ⟨w, hw, hwy⟩ := hyM
    exact (Subtype.ext hwy : w = y) ▸ hw
  exact congrArg IntermediateField.toSubalgebra htop

/-- `sqrtTwoField` ($\mathbb{Q}(\sqrt{2})$) is totally real. -/
instance instIsTotallyRealSqrtTwoField : IsTotallyReal sqrtTwoField := by
  refine NumberField.isTotallyReal_of_sq_ratCast_of_nonneg
    (x := (thetaTwo : sqrtTwoField)) (r := (2 : ℚ)) ?_ adjoin_thetaTwo (by positivity)
  apply Subtype.ext
  change (((thetaTwo : 𝓞 sqrtTwoField) : sqrtTwoField) : ℂ) ^ 2 = _
  have hval : (((thetaTwo : 𝓞 sqrtTwoField) : sqrtTwoField) : ℂ) = sqrtTwoC := by
    change (algebraMap (𝓞 sqrtTwoField) sqrtTwoField thetaTwo : ℂ) = sqrtTwoC
    rw [thetaTwo, NumberField.algebraMap_integralSqrt]
  rw [hval, sqrtTwoC_sq]; push_cast; rfl

/-- $F = \mathbb{Q}(\sqrt{2})$ is a *reasonable* number field, meaning it is totally real and has
odd narrow class number $h^+(\mathbb{Q}(\sqrt{2}))$. -/
theorem isReasonable_sqrtTwoField :
    IsTotallyReal sqrtTwoField ∧ Odd (Nat.card (NarrowClassGroup sqrtTwoField)) := by
  refine ⟨inferInstance, ?_⟩
  have hsf : Squarefree (2 : ℤ) := Int.prime_two.squarefree
  have hmin : minpoly ℤ thetaTwo = X ^ 2 - C 2 :=
    NumberField.minpoly_integralSqrt _
      (not_isSquare_intCast_of_squarefree_of_ne_one hsf (by decide))
  have hfd : TauCeti.Multiquadratic.fundamentalDiscriminant (2 : ℤ) = 8 := by
    rw [TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one (by decide)]; rfl
  have hram : NumberField.ramifiedPrimes sqrtTwoField = {2} := by
    ext q; simp only [Set.mem_singleton_iff]; constructor
    · intro hq_mem
      have hq : q.Prime := NumberField.prime_of_mem_ramifiedPrimes hq_mem
      have hdvd : (q : ℤ) ∣ 8 := hfd ▸
        (TauCeti.Multiquadratic.mem_ramifiedPrimes_iff_dvd_fundamentalDiscriminant
          hmin adjoin_thetaTwo hsf hq).mp hq_mem
      have hdvdN : q ∣ 2 ^ 3 := by exact_mod_cast hdvd
      exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hdvdN)
    · rintro rfl
      exact (TauCeti.Multiquadratic.mem_ramifiedPrimes_iff_dvd_fundamentalDiscriminant
        hmin adjoin_thetaTwo hsf Nat.prime_two).mpr (by rw [hfd]; exact ⟨4, by ring⟩)
  have hrank0 : NumberField.NarrowClassGroup.twoRank sqrtTwoField = 0 := by
    rw [TauCeti.Multiquadratic.narrowTwoRank_eq_ncard_ramifiedPrimes_sub_one
      hmin adjoin_thetaTwo hsf, hram, Set.ncard_singleton]
  have hcard2 : Nat.card {C : NarrowClassGroup sqrtTwoField // C ^ 2 = 1} = 1 := by
    rw [← TauCeti.card_elementaryTwoQuotient_eq_card_twoTorsion]
    change Nat.card (NumberField.NarrowClassGroup.ElementaryTwoQuotient sqrtTwoField) = 1
    rw [NumberField.NarrowClassGroup.card_elementaryTwoQuotient_eq_two_pow_twoRank,
      hrank0, pow_zero]
  have hnot2 : ¬ 2 ∣ Nat.card (NarrowClassGroup sqrtTwoField) := by
    intro h2
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' 2 h2
    have hc_sq : c ^ 2 = 1 := by rw [← hc, pow_orderOf_eq_one]
    have hc_ne1 : c ≠ 1 := fun h => by rw [h, orderOf_one] at hc; omega
    have hsub : Subsingleton {C : NarrowClassGroup sqrtTwoField // C ^ 2 = 1} :=
      Finite.card_le_one_iff_subsingleton.mp hcard2.le
    exact hc_ne1 (congrArg Subtype.val (hsub.elim ⟨c, hc_sq⟩ ⟨1, one_pow 2⟩))
  exact Nat.odd_iff.mpr (by omega)

end Papers.arxiv_2510_10295

end
