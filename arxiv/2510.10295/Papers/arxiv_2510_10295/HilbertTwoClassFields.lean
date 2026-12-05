module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Franz Lemmermeyer, "Octic Hilbert 2-class fields of Q(sqrt(2p))" ("Octic Hilbert 2-class fields
of real quadratic fields with discriminant 8p"), arXiv:2510.10295 (v1),
https://arxiv.org/abs/2510.10295. Original paper copyright (c) 2025 Franz Lemmermeyer, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2510_10295.ArtinSplitting
public import Papers.arxiv_2510_10295.GenusClassTheory
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import TauCeti.Algebra.Squarefree
import TauCeti.NumberTheory.NumberField.IntegralSqrt
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Norm.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers

/-!
# Quartic and Octic Hilbert $2$-Class Fields of $\mathbb{Q}(\sqrt{2p})$

This module completes the formalization of Section 1 and Section 2 of `arXiv:2510.10295v1`
under standard Lean axioms, synthesizing the class-group, quartic-residue, ternary-equation,
Galois-tower, and ramification results into the main class-number criteria and Hilbert
$2$-class-field constructions for $k = \mathbb{Q}(\sqrt{2p})$:
* Necessary and sufficient criterion (`p % 8 = 1`) for the existence of a cyclic quartic
  extension of $k$ unramified at all finite primes.
* **Proposition 1**: complete $2$-class-number and fundamental-unit norm table for primes
  $p \equiv 1 \pmod 8$ in terms of normalized representations $p = e^2 - 2f^2$.
* **Proposition 2 (`\label{Pr01}`)**: characterization of $8 \mid h^+(k)$ and of
  $(h(k) \equiv 4 \pmod 8 \wedge N(\varepsilon_{2p}) = -1)$ for all odd primes $p$ via
  $p \bmod 16$ and the rational quartic symbol $(2/p)_4$.
* Deduction of $e \equiv 3 \pmod 8$ from $8 \mid h^+(k)$ (or $8 \mid h(k)$) for any positive
  representation $p = e^2 - 2f^2$ with $f \equiv 2 \pmod 4$.
* **Proposition 4**: cyclic quartic unramified extension $K = k(\sqrt{e + f\sqrt{2}})$ and
  equivalence of its real/complex signature with class-number divisibility and the sign of $e$.
* **Section 2 opening equivalence, $C_4$ Legendre chain, and dyadic mod-$4$ cases**: existence
  of finite-unramified cyclic octic extensions iff $8 \mid h^+(k)$, positivity of
  $(2e/p) = (e/p) = (-2/e) = 1$, and the $f \equiv 2, 6 \pmod 8$ dyadic congruences.
* **Theorem 6 (`\label{E2p1}`)**: invariance of the dyadic sign congruence via $h(k) \bmod 8$,
  unramifiedness outside $2\infty$ over $k_{\mathrm{gen}}$ and $k$ for both unit signs
  $\varepsilon = 1 \pm \sqrt{2}$, global finite-prime unramifiedness and embedding into
  `narrowHilbertTwoClassField p` (and `hilbertTwoClassField p` when $8 \mid h(k)$) for
  `unitSign p`, and non-vacuity / benchmark consequences across Tables 1–4.

## Main declarations

* `exists_cyclic_quartic_unramified_iff_mod_eight_eq_one`
* `four_dvd_classNumber_iff_pos`, `classNumber_mod_four_eq_two_iff_neg`,
  `proposition1_classNumber_and_unit_criteria`
* `proposition2_narrowClassNumber_and_four_mod_eight`
* `mod_eight_eq_three_of_eight_dvd_narrowClassNumber`,
  `mod_eight_eq_three_of_eight_dvd_classNumber`
* `proposition4_cyclic_quartic_extension`
* `exists_cyclic_octic_unramified_iff`, `legendreSym_two_mul_e_eq_one`,
  `dyadicHalf_sq_cases_mod_four`
* `unitSign`, `dyadicSign_eq_of_classNumber`,
  `theorem6_cyclic_octic_unramified_construction`, `theorem6_nonvacuity_p113_and_p257`
* `table1_classNumber_and_unit_consequences`,
  `table2_table3_table4_classNumber_consequences`

## Source correspondence

* `Hcf-2p.tex`: Section 1 (L91–119, L132–177, L225–261) and
  Section 2 (L272–286, L339–353, L398–477).

## Formalization notes

See `README.md#formalization-notes` for the statement hypotheses made explicit in Theorem 6
($e > 0$, primitivity via `IsPrimPosTernarySol`, and $\varepsilon = 1 + \sqrt{2}$ when
$8 \mid h(k)$).
-/

public section

namespace Papers.arxiv_2510_10295

open IntermediateField Polynomial NumberField IsDedekindDomain
open scoped NumberField

/-! ### 1. Private scalar-extension and unramifiedness bridges -/

private noncomputable def quarticExtendEquiv (p : ℕ) (e f : ℤ) :
    quarticClassField p e f ≃ₐ[baseField p]
      IntermediateField.extendScalars (baseField_le_quarticClassField p e f) where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private noncomputable def octicExtendEquiv (p : ℕ) (e f u r s sgn : ℤ) :
    octicField p e f u r s sgn ≃ₐ[baseField p]
      IntermediateField.extendScalars (baseField_le_octicField p e f u r s sgn) where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private lemma numberField_extendScalars {E F : IntermediateField ℚ ℂ} (h : E ≤ F)
    [NumberField F] : NumberField (IntermediateField.extendScalars h) where
  to_finiteDimensional := by
    let eQ : F ≃ₐ[ℚ] IntermediateField.extendScalars h :=
      { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
    exact Module.Finite.equiv eQ.toLinearEquiv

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
    rw [hbot, Ideal.map_bot] at hmap
    exact w'.ne_bot hmap.symm
  have _ : Algebra.IsUnramifiedAt (𝓞 K) pL := hunr ⟨pL, inferInstance, hpL_ne⟩
  have _ : w'.asIdeal.LiesOver pL := ⟨rfl⟩
  let eOL : 𝓞 L ≃ₐ[𝓞 L] 𝓞 L' := { eO.toRingEquiv with commutes' := fun _ => rfl }
  have _ : Algebra.FormallyUnramified (𝓞 L) (𝓞 L') := Algebra.FormallyUnramified.of_equiv eOL
  have _ : Algebra.FormallyUnramified (𝓞 L') (Localization.AtPrime w'.asIdeal) :=
    Algebra.FormallyUnramified.of_isLocalization w'.asIdeal.primeCompl
  have _ : Algebra.IsUnramifiedAt (𝓞 L) w'.asIdeal :=
    Algebra.FormallyUnramified.comp (𝓞 L) (𝓞 L') (Localization.AtPrime w'.asIdeal)
  exact Algebra.IsUnramifiedAt.comp (R := 𝓞 K) pL w'.asIdeal

private lemma isUnramifiedIn_of_algEquiv_local {k E₁ E₂ : Type*} [Field k]
    [Field E₁] [Field E₂] [Algebra k E₁] [Algebra k E₂]
    (φ : E₁ ≃ₐ[k] E₂) {𝔭 : Ideal (𝓞 k)} (h : Algebra.IsUnramifiedIn (𝓞 E₁) 𝔭) :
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

private lemma isUnramifiedAt_extendQuartic {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he4 : e % 4 = 3) (hf4 : f % 4 = 2)
    (w : HeightOneSpectrum
      (𝓞 (IntermediateField.extendScalars (baseField_le_quarticClassField p e f)))) :
    Algebra.IsUnramifiedAt (𝓞 (baseField p)) w.asIdeal :=
  isUnramifiedAt_of_algEquiv_local (quarticExtendEquiv p e f)
    (isUnramifiedAt_of_forall_isUnramifiedIn fun 𝔭 _ _ =>
      isUnramifiedIn_quarticClassField_over_baseField hp hp8 hef he4 hf4 𝔭) w

private lemma isUnramifiedAt_extendOctic {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1)
    {e f u r s sgn : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e) (hu_pos : 0 < u)
    (he8 : e % 8 = 3) (hf4 : f % 4 = 2)
    (hc4 : u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2)
    (hprim : Int.gcd u (Int.gcd r s) = 1) (hsgn : sgn = 1 ∨ sgn = -1)
    (hcond : (u + r + s + f / 2) % 4 = (1 + sgn) % 4)
    (w : HeightOneSpectrum
      (𝓞 (IntermediateField.extendScalars (baseField_le_octicField p e f u r s sgn)))) :
    Algebra.IsUnramifiedAt (𝓞 (baseField p)) w.asIdeal :=
  isUnramifiedAt_of_algEquiv_local (octicExtendEquiv p e f u r s sgn)
    (isUnramifiedAt_of_forall_isUnramifiedIn fun 𝔭 _ _ =>
      isUnramifiedIn_octicField_over_baseField hp hp8 hef he_pos hu_pos he8 hf4 hc4 hprim
        hsgn hcond 𝔭) w

private lemma exists_cyclic_two_pow_unramified_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (m : ℕ) :
    (∃ M : IntermediateField (baseField p) (SeparableClosure (baseField p)),
      IsGalois (baseField p) M ∧ IsCyclic (M ≃ₐ[baseField p] M) ∧
        Module.finrank (baseField p) M = 2 ^ m ∧
        ∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 (baseField p)) w.asIdeal) ↔
      2 ^ m ∣ Nat.card (NarrowClassGroup (baseField p)) := by
  constructor
  · rintro ⟨M, hGal, hCyc, hdeg, hunr⟩
    have _ : FiniteDimensional (baseField p) M := .of_finrank_pos (by rw [hdeg]; positivity)
    have _ : NumberField M := { to_finiteDimensional := Module.Finite.trans (baseField p) M }
    have _ : IsAbelianGalois (baseField p) M := @IsAbelianGalois.of_isCyclic _ _ _ _ _ hGal hCyc
    exact hdeg ▸ finrank_dvd_narrowClassNumber_of_unramified M hunr
  · intro hdvd
    obtain ⟨M, _, hGal, hCyc, hdeg, hunr⟩ :=
      (two_pow_dvd_narrowClassNumber_iff_exists_cyclic_subfield hp hp2 m).mp hdvd
    exact ⟨M, hGal, hCyc, hdeg, hunr⟩

private lemma classNumber_dvd_narrowClassNumber {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    NumberField.classNumber (baseField p) ∣ Nat.card (NarrowClassGroup (baseField p)) := by
  rcases norm_fundamentalUnit2p_dichotomy hp hp2 with h1 | hm1
  · rw [(card_narrowClassGroup_eq_two_mul_classNumber_iff hp hp2).mpr h1]
    exact dvd_mul_left _ 2
  · rw [(card_narrowClassGroup_eq_classNumber_iff hp hp2).mpr hm1]

/-! ### 2. Quartic existence, Proposition 1, Proposition 2, and Proposition 4 -/

/-- For every odd prime $p$, $k = \mathbb{Q}(\sqrt{2p})$ admits a cyclic quartic extension inside
$\overline{k}^{\mathrm{sep}}$ unramified at all finite primes if and only if $4 \mid h^+(k)$,
which holds if and only if $p \equiv 1 \pmod 8$. -/
theorem exists_cyclic_quartic_unramified_iff_mod_eight_eq_one {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) :
    ((∃ M : IntermediateField (baseField p) (SeparableClosure (baseField p)),
        IsGalois (baseField p) M ∧ IsCyclic (M ≃ₐ[baseField p] M) ∧
          Module.finrank (baseField p) M = 4 ∧
          ∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 (baseField p)) w.asIdeal) ↔
      4 ∣ Nat.card (NarrowClassGroup (baseField p))) ∧
    (4 ∣ Nat.card (NarrowClassGroup (baseField p)) ↔ p % 8 = 1) := by
  refine ⟨exists_cyclic_two_pow_unramified_iff hp hp2 2, ?_⟩
  by_cases hp8 : p % 8 = 1
  · refine ⟨fun _ => hp8, fun _ => ?_⟩
    obtain ⟨e, f, hrep⟩ := exists_isNormRep hp hp8
    obtain ⟨hef, he4, hf4, _⟩ := isNormRep_iff.mp hrep
    let EK := IntermediateField.extendScalars (baseField_le_quarticClassField p e f)
    have : NumberField EK := numberField_extendScalars _
    have : IsAbelianGalois (baseField p) EK :=
      isAbelianGalois_quarticClassField_over_baseField hp hp2 hef
    have hdeg : Module.finrank (baseField p) EK = 4 :=
      finrank_quarticClassField_over_baseField hp hp2 hef
    exact hdeg ▸ finrank_dvd_narrowClassNumber_of_unramified EK
      (isUnramifiedAt_extendQuartic hp hp8 hef he4 hf4)
  · have hmod := narrowClassNumber_mod_four_eq_two_of_mod_eight_ne_one hp hp2 hp8
    exact ⟨fun h4 => absurd h4 (by omega), fun h => absurd h hp8⟩

/-- For a prime $p \equiv 1 \pmod 8$ with $p = e^2 - 2f^2$, $e \equiv 3 \pmod 4$, and
$f \equiv 2 \pmod 4$, the ordinary class number $h(\mathbb{Q}(\sqrt{2p}))$ is divisible by $4$
if and only if $e > 0$. -/
theorem four_dvd_classNumber_iff_pos {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he4 : e % 4 = 3) (hf4 : f % 4 = 2) :
    4 ∣ NumberField.classNumber (baseField p) ↔ 0 < e := by
  have hp2 : p ≠ 2 := by omega
  let EK := IntermediateField.extendScalars (baseField_le_quarticClassField p e f)
  have : NumberField EK := numberField_extendScalars _
  have : IsAbelianGalois (baseField p) EK :=
    isAbelianGalois_quarticClassField_over_baseField hp hp2 hef
  have hdeg : Module.finrank (baseField p) EK = 2 ^ 2 :=
    finrank_quarticClassField_over_baseField hp hp2 hef
  rw [show (4 : ℕ) = 2 ^ 2 from rfl,
    ← isUnramifiedAtInfinitePlaces_iff_two_pow_dvd_classNumber hp hp2 EK hdeg
      (isUnramifiedAt_extendQuartic hp hp8 hef he4 hf4),
    isUnramifiedAtInfinitePlaces_iff_isTotallyReal (quarticClassField p e f)
      (baseField_le_quarticClassField p e f),
    isTotallyReal_quarticClassField_iff hp hp2 hef]

/-- For a prime $p \equiv 1 \pmod 8$ with $p = e^2 - 2f^2$, $e \equiv 3 \pmod 4$, and
$f \equiv 2 \pmod 4$, $h(\mathbb{Q}(\sqrt{2p})) \equiv 2 \pmod 4$ holds if and only if $e < 0$,
and in that case $N(\varepsilon_{2p}) = +1$ holds automatically. -/
theorem classNumber_mod_four_eq_two_iff_neg {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he4 : e % 4 = 3) (hf4 : f % 4 = 2) :
    (NumberField.classNumber (baseField p) % 4 = 2 ↔ e < 0) ∧
      ((NumberField.classNumber (baseField p) % 4 = 2 ∧
          Algebra.norm ℚ ((fundamentalUnit2p p hp (by omega) : 𝓞 (baseField p)) :
            baseField p) = 1) ↔
        e < 0) := by
  have hp2 : p ≠ 2 := by omega
  have heven : 2 ∣ NumberField.classNumber (baseField p) :=
    (even_classNumber_of_mod_four_eq_one hp (by omega)).1
  have h4_iff := four_dvd_classNumber_iff_pos hp hp8 hef he4 hf4
  have hmod2_iff : NumberField.classNumber (baseField p) % 4 = 2 ↔ e < 0 := by
    refine ⟨fun hm => ?_, fun hneg => ?_⟩
    · have hnpos : ¬ 0 < e := fun hp0 => by have := h4_iff.mpr hp0; omega
      omega
    · have hn4 : ¬ 4 ∣ NumberField.classNumber (baseField p) := fun h4 => by
        have := h4_iff.mp h4; omega
      omega
  refine ⟨hmod2_iff, ⟨fun h => hmod2_iff.mp h.1, fun hneg => ⟨hmod2_iff.mpr hneg, ?_⟩⟩⟩
  have h4_narrow : 4 ∣ Nat.card (NarrowClassGroup (baseField p)) :=
    (exists_cyclic_quartic_unramified_iff_mod_eight_eq_one hp hp2).2.mpr hp8
  have hmod2 : NumberField.classNumber (baseField p) % 4 = 2 := hmod2_iff.mpr hneg
  rcases norm_fundamentalUnit2p_dichotomy hp hp2 with h1 | hm1
  · exact h1
  · have heq := (card_narrowClassGroup_eq_classNumber_iff hp hp2).mpr hm1
    omega

private lemma eight_dvd_narrowClassNumber_iff_mod_eight_eq_orb {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) :
    8 ∣ Nat.card (NarrowClassGroup (baseField p)) ↔
      (NumberField.classNumber (baseField p) % 8 = 0 ∨
        (NumberField.classNumber (baseField p) % 8 = 4 ∧
          Algebra.norm ℚ ((fundamentalUnit2p p hp hp2 : 𝓞 (baseField p)) : baseField p) = 1)) := by
  rcases norm_fundamentalUnit2p_dichotomy hp hp2 with h1 | hm1
  · have h2 := (card_narrowClassGroup_eq_two_mul_classNumber_iff hp hp2).mpr h1
    rw [h2]; simp only [h1, and_true]; omega
  · have h1_eq := (card_narrowClassGroup_eq_classNumber_iff hp hp2).mpr hm1
    have hne :
        Algebra.norm ℚ ((fundamentalUnit2p p hp hp2 : 𝓞 (baseField p)) : baseField p) ≠ 1 := by
      rw [hm1]; norm_num
    rw [h1_eq]; simp only [hne, and_false, or_false]; omega

/-- For a prime $p \equiv 1 \pmod 8$ and any normalized representation $p = e^2 - 2f^2$
(`IsNormRep p e f`: $e \equiv 3 \pmod 4$, $f \equiv 2 \pmod 4$, $f > 0$), the $2$-divisibility
of $h(k), h^+(k)$ and the norm of $\varepsilon_{2p}$ in $k = \mathbb{Q}(\sqrt{2p})$ are completely
determined by the sign and residue modulo $8$ of $e$. -/
theorem proposition1_classNumber_and_unit_criteria {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1)
    {e f : ℤ} (hrep : IsNormRep p e f) :
    ((NumberField.classNumber (baseField p) % 4 = 2 ∧
        Algebra.norm ℚ ((fundamentalUnit2p p hp (by omega) : 𝓞 (baseField p)) :
          baseField p) = 1) ↔
      e < 0) ∧
    ((NumberField.classNumber (baseField p) % 8 = 4 ∧
        Algebra.norm ℚ ((fundamentalUnit2p p hp (by omega) : 𝓞 (baseField p)) :
          baseField p) = -1) ↔
      (0 < e ∧ e % 8 = 7)) ∧
    (((NumberField.classNumber (baseField p) % 8 = 4 ∧
          Algebra.norm ℚ ((fundamentalUnit2p p hp (by omega) : 𝓞 (baseField p)) :
            baseField p) = 1) ∨
        NumberField.classNumber (baseField p) % 8 = 0) ↔
      (0 < e ∧ e % 8 = 3)) ∧
    (8 ∣ Nat.card (NarrowClassGroup (baseField p)) ↔ (0 < e ∧ e % 8 = 3)) := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨hef, he4, hf4, _⟩ := isNormRep_iff.mp hrep
  have hrow1 := (classNumber_mod_four_eq_two_iff_neg hp hp8 hef he4 hf4).2
  have h4_iff := four_dvd_classNumber_iff_pos hp hp8 hef he4 hf4
  have h8_narrow : 8 ∣ Nat.card (NarrowClassGroup (baseField p)) ↔ (0 < e ∧ e % 8 = 3) := by
    constructor
    · intro h8
      have he_pos : 0 < e := by
        by_contra hnp
        have hneg : e < 0 := by omega
        obtain ⟨hm2, hnorm1⟩ := hrow1.mpr hneg
        have h2c := (card_narrowClassGroup_eq_two_mul_classNumber_iff hp hp2).mpr hnorm1
        omega
      refine ⟨he_pos, ?_⟩
      by_contra he3
      have he7 : e % 8 = 7 := by omega
      exact not_eight_dvd_card_narrowClassGroup_of_mod_eight_eq_seven hp hp8 hrep he_pos he7 h8
    · rintro ⟨he_pos, he8⟩
      obtain ⟨u, t, s, hsol⟩ := exists_isPrimPosTernarySol hp hef he_pos he8 hf4
      obtain ⟨hc4_tr, _, _, _⟩ := isC4IntTriple_of_isPrimPosTernarySol hp hef he_pos he8 hf4 hsol
      obtain ⟨hc4, hgu_pos, ⟨ku, hku⟩, ⟨kr, hkr⟩, ⟨ks, hks⟩, hprim⟩ := isC4IntTriple_iff.mp hc4_tr
      set gu : ℤ := (denomG e f t s : ℤ) * u
      set gr : ℤ := numGR e f t s
      set gs : ℤ := (denomG e f t s : ℤ) * s
      set sgn : ℤ := if (gu + gr + gs + f / 2) % 4 = 2 then 1 else -1
      have hsgn : sgn = 1 ∨ sgn = -1 := by dsimp [sgn]; split_ifs <;> simp
      have hcond : (gu + gr + gs + f / 2) % 4 = (1 + sgn) % 4 := by
        have hpar : (gu + gr + gs + f / 2) % 2 = 0 := by omega
        dsimp [sgn]; split_ifs <;> omega
      let E8 := IntermediateField.extendScalars (baseField_le_octicField p e f gu gr gs sgn)
      have _ : NumberField E8 := numberField_extendScalars _
      obtain ⟨hgal8, hcyc8, _⟩ :=
        nonempty_galoisGroup_octicField_over_baseField_equiv hp hp2 hef he_pos hgu_pos hc4 hsgn
      have _ : IsAbelianGalois (baseField p) E8 :=
        @IsAbelianGalois.of_isCyclic _ _ _ _ _ hgal8 hcyc8
      have hdeg8 : Module.finrank (baseField p) E8 = 8 :=
        (relative_finranks_octicField hp hp2 hef he_pos hgu_pos hc4 hsgn).2.2
      exact hdeg8 ▸ finrank_dvd_narrowClassNumber_of_unramified E8
        (isUnramifiedAt_extendOctic hp hp8 hef he_pos hgu_pos he8 hf4 hc4 hprim hsgn hcond)
  have hrow2 :
      (NumberField.classNumber (baseField p) % 8 = 4 ∧
          Algebra.norm ℚ ((fundamentalUnit2p p hp hp2 : 𝓞 (baseField p)) : baseField p) = -1) ↔
        (0 < e ∧ e % 8 = 7) := by
    constructor
    · rintro ⟨hm4, hnm1⟩
      have he_pos : 0 < e := h4_iff.mp (by omega)
      have heq := (card_narrowClassGroup_eq_classNumber_iff hp hp2).mpr hnm1
      have hn8 : ¬ 8 ∣ Nat.card (NarrowClassGroup (baseField p)) := by omega
      have hn3 : e % 8 ≠ 3 := fun he3 => hn8 (h8_narrow.mpr ⟨he_pos, he3⟩)
      exact ⟨he_pos, by omega⟩
    · rintro ⟨he_pos, he7⟩
      have h4 : 4 ∣ NumberField.classNumber (baseField p) := h4_iff.mpr he_pos
      have hn8 : ¬ 8 ∣ Nat.card (NarrowClassGroup (baseField p)) :=
        fun h8 => absurd (h8_narrow.mp h8).2 (by omega)
      rcases norm_fundamentalUnit2p_dichotomy hp hp2 with h1 | hm1
      · have h2c := (card_narrowClassGroup_eq_two_mul_classNumber_iff hp hp2).mpr h1
        exact absurd (by omega : 8 ∣ Nat.card (NarrowClassGroup (baseField p))) hn8
      · have heq := (card_narrowClassGroup_eq_classNumber_iff hp hp2).mpr hm1
        exact ⟨by omega, hm1⟩
  have hrow34 :
      ((NumberField.classNumber (baseField p) % 8 = 4 ∧
            Algebra.norm ℚ ((fundamentalUnit2p p hp hp2 : 𝓞 (baseField p)) : baseField p) = 1) ∨
          NumberField.classNumber (baseField p) % 8 = 0) ↔
        (0 < e ∧ e % 8 = 3) := by
    rw [or_comm, ← eight_dvd_narrowClassNumber_iff_mod_eight_eq_orb hp hp2]
    exact h8_narrow
  exact ⟨hrow1, hrow2, hrow34, h8_narrow⟩

/-- For every odd prime $p$:
1. $8 \mid h^+(\mathbb{Q}(\sqrt{2p}))$ if and only if $p \equiv 1 \pmod{16}$ and $(2/p)_4 = +1$;
2. $h(\mathbb{Q}(\sqrt{2p})) \equiv 4 \pmod 8$ and $N(\varepsilon_{2p}) = -1$ if and only if
   $p \equiv 9 \pmod{16}$ and $(2/p)_4 = -1$. -/
theorem proposition2_narrowClassNumber_and_four_mod_eight {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (8 ∣ Nat.card (NarrowClassGroup (baseField p)) ↔
      (p % 16 = 1 ∧ ratFourthPowerTwo p = 1)) ∧
    ((NumberField.classNumber (baseField p) % 8 = 4 ∧
        Algebra.norm ℚ ((fundamentalUnit2p p hp hp2 : 𝓞 (baseField p)) : baseField p) = -1) ↔
      (p % 16 = 9 ∧ ratFourthPowerTwo p = -1)) := by
  by_cases hp8 : p % 8 = 1
  · obtain ⟨e, f, hrep⟩ := exists_isNormRep hp hp8
    obtain ⟨hef, he4, hf4, _⟩ := isNormRep_iff.mp hrep
    obtain ⟨_, hrow2, _, h8_narrow⟩ := proposition1_classNumber_and_unit_criteria hp hp8 hrep
    have h16_1 := mod_sixteen_eq_one_iff_mod_eight_eq_three hef he4 hf4
    have h16_9 := mod_sixteen_eq_nine_iff_mod_eight_eq_seven hef he4 hf4
    have h2_1 := ratFourthPowerAtTwo_eq_one_iff hp8
    have h2_m1 := ratFourthPowerAtTwo_eq_neg_one_iff hp8
    have heq_pos := ratFourthPowerAtTwo_eq_ratFourthPowerTwo_iff hp hp8 hef he4 hf4
    constructor
    · rw [h8_narrow]
      refine ⟨fun ⟨he_pos, he3⟩ => ⟨h16_1.mpr he3, ?_⟩, fun ⟨hp16, hr4⟩ => ?_⟩
      · exact (heq_pos.mpr he_pos).symm.trans (h2_1.mpr (h16_1.mpr he3))
      · exact ⟨heq_pos.mp ((h2_1.mpr hp16).trans hr4.symm), h16_1.mp hp16⟩
    · rw [hrow2]
      refine ⟨fun ⟨he_pos, he7⟩ => ⟨h16_9.mpr he7, ?_⟩, fun ⟨hp16, hr4⟩ => ?_⟩
      · exact (heq_pos.mpr he_pos).symm.trans (h2_m1.mpr (h16_9.mpr he7))
      · exact ⟨heq_pos.mp ((h2_m1.mpr hp16).trans hr4.symm), h16_9.mp hp16⟩
  · have hmod := narrowClassNumber_mod_four_eq_two_of_mod_eight_ne_one hp hp2 hp8
    have hdvd := classNumber_dvd_narrowClassNumber hp hp2
    constructor
    · exact ⟨fun h8 => absurd h8 (by omega), fun ⟨hp16, _⟩ => absurd (by omega : p % 8 = 1) hp8⟩
    · refine ⟨fun ⟨hm4, _⟩ => ?_, fun ⟨hp16, _⟩ => absurd (by omega : p % 8 = 1) hp8⟩
      have h4 : 4 ∣ Nat.card (NarrowClassGroup (baseField p)) :=
        dvd_trans (by omega : 4 ∣ NumberField.classNumber (baseField p)) hdvd
      omega

/-- For any prime $p \equiv 1 \pmod 8$ with $8 \mid h^+(\mathbb{Q}(\sqrt{2p}))$ and any positive
integer $e > 0$ and integer $f \equiv 2 \pmod 4$ satisfying $p = e^2 - 2f^2$ (without assuming
$e \equiv 3 \pmod 4$ a priori), one necessarily has $e \equiv 3 \pmod 8$. -/
theorem mod_eight_eq_three_of_eight_dvd_narrowClassNumber {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1) (h8 : 8 ∣ Nat.card (NarrowClassGroup (baseField p)))
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e) (hf4 : f % 4 = 2) :
    e % 8 = 3 := by
  obtain ⟨hp16, hr4⟩ :=
    (proposition2_narrowClassNumber_and_four_mod_eight hp (by omega)).1.mp h8
  have hkron : TauCeti.kroneckerSym (-2) e = 1 := by
    have h := ratFourthPowerTwo_eq_kroneckerSym_natAbs hp hp8 hef hf4
    rw [Int.ofNat_natAbs_of_nonneg he_pos.le, hr4] at h
    exact h.symm
  have he_odd : Odd e := by
    rw [Int.odd_iff]
    rcases Int.emod_two_eq_zero_or_one e with h0 | h1
    · exfalso
      have hsq : e ^ 2 % 2 = 1 := by omega
      rw [sq, Int.mul_emod, h0] at hsq; omega
    · exact h1
  rw [TauCeti.kroneckerSym_neg_two_of_odd he_odd] at hkron
  have he13 : e % 8 = 1 ∨ e % 8 = 3 := by
    split_ifs at hkron with h
    exact h
  have hf16 : (2 * f ^ 2) % 16 = 8 := by
    set kf : ℤ := (f - 2) / 4
    have hfk : f = 4 * kf + 2 := by omega
    rw [hfk, show 2 * (4 * kf + 2) ^ 2 = 16 * (2 * kf ^ 2 + 2 * kf) + 8 by ring]; omega
  have he2_16 : e ^ 2 % 16 = 9 := by
    have hpZ16 : (p : ℤ) % 16 = 1 := by omega
    have hsum : e ^ 2 = (p : ℤ) + 2 * f ^ 2 := by linarith
    omega
  rcases he13 with he1 | he3
  · exfalso
    set ke : ℤ := (e - 1) / 8
    have hek : e = 8 * ke + 1 := by omega
    rw [hek, show (8 * ke + 1) ^ 2 = 16 * (4 * ke ^ 2 + ke) + 1 by ring] at he2_16
    omega
  · exact he3

/-- Special case of `mod_eight_eq_three_of_eight_dvd_narrowClassNumber` when
$8 \mid h(\mathbb{Q}(\sqrt{2p}))$. -/
theorem mod_eight_eq_three_of_eight_dvd_classNumber {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1) (h8 : 8 ∣ NumberField.classNumber (baseField p))
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e) (hf4 : f % 4 = 2) :
    e % 8 = 3 :=
  mod_eight_eq_three_of_eight_dvd_narrowClassNumber hp hp8
    (h8.trans (classNumber_dvd_narrowClassNumber hp (by omega))) hef he_pos hf4

/-- For a prime $p = e^2 - 2f^2 \equiv 1 \pmod 8$ with $e \equiv 3 \pmod 4$ and
$f \equiv 2 \pmod 4$, $K = k(\sqrt{e + f\sqrt{2}})$ is a cyclic quartic extension of
$k = \mathbb{Q}(\sqrt{2p})$ unramified at all finite primes, totally real iff $4 \mid h(k)$ iff
$e > 0$, and totally complex iff $(h(k) \equiv 2 \pmod 4 \wedge N(\varepsilon_{2p}) = +1)$ iff
$e < 0$. -/
theorem proposition4_cyclic_quartic_extension {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he4 : e % 4 = 3) (hf4 : f % 4 = 2) :
    let K := quarticClassField p e f
    let EK := IntermediateField.extendScalars (baseField_le_quarticClassField p e f)
    (IsGalois (baseField p) EK ∧
      Module.finrank (baseField p) EK = 4 ∧
      Nonempty ((EK ≃ₐ[baseField p] EK) ≃* Multiplicative (ZMod 4)) ∧
      ∀ (𝔭 : Ideal (𝓞 (baseField p))) [𝔭.IsPrime], Algebra.IsUnramifiedIn (𝓞 K) 𝔭) ∧
    ((IsTotallyReal K ↔ 4 ∣ NumberField.classNumber (baseField p)) ∧
      (4 ∣ NumberField.classNumber (baseField p) ↔ 0 < e)) ∧
    ((IsTotallyComplex K ↔
        (NumberField.classNumber (baseField p) % 4 = 2 ∧
          Algebra.norm ℚ ((fundamentalUnit2p p hp (by omega) : 𝓞 (baseField p)) :
            baseField p) = 1)) ∧
      ((NumberField.classNumber (baseField p) % 4 = 2 ∧
          Algebra.norm ℚ ((fundamentalUnit2p p hp (by omega) : 𝓞 (baseField p)) :
            baseField p) = 1) ↔
        e < 0)) := by
  have hp2 : p ≠ 2 := by omega
  have h4 := four_dvd_classNumber_iff_pos hp hp8 hef he4 hf4
  have h2 := (classNumber_mod_four_eq_two_iff_neg hp hp8 hef he4 hf4).2
  have hTR := isTotallyReal_quarticClassField_iff hp hp2 hef
  have hTC := isTotallyComplex_quarticClassField_iff hp hp2 hef
  exact ⟨⟨isGalois_quarticClassField_over_baseField hp hef,
      finrank_quarticClassField_over_baseField hp hp2 hef,
      nonempty_galoisGroup_quarticClassField_over_baseField_equiv hp hp2 hef,
      fun 𝔭 _ => isUnramifiedIn_quarticClassField_over_baseField hp hp8 hef he4 hf4 𝔭⟩,
    ⟨hTR.trans h4.symm, h4⟩,
    ⟨hTC.trans h2.symm, h2⟩⟩

/-! ### 3. Octic existence equivalence, $C_4$ Legendre chain, and dyadic mod-$4$ cases -/

/-- For every odd prime $p$, cyclic octic extensions of $k = \mathbb{Q}(\sqrt{2p})$ unramified at
all finite primes exist if and only if $8 \mid h^+(k)$, which holds if and only if either
$h(k) \equiv 0 \pmod 8$ or $(h(k) \equiv 4 \pmod 8 \wedge N(\varepsilon_{2p}) = +1)$. -/
theorem exists_cyclic_octic_unramified_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ((∃ M : IntermediateField (baseField p) (SeparableClosure (baseField p)),
        IsGalois (baseField p) M ∧ IsCyclic (M ≃ₐ[baseField p] M) ∧
          Module.finrank (baseField p) M = 8 ∧
          ∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 (baseField p)) w.asIdeal) ↔
      8 ∣ Nat.card (NarrowClassGroup (baseField p))) ∧
    (8 ∣ Nat.card (NarrowClassGroup (baseField p)) ↔
      (NumberField.classNumber (baseField p) % 8 = 0 ∨
        (NumberField.classNumber (baseField p) % 8 = 4 ∧
          Algebra.norm ℚ ((fundamentalUnit2p p hp hp2 : 𝓞 (baseField p)) : baseField p) = 1))) :=
  ⟨exists_cyclic_two_pow_unramified_iff hp hp2 3,
    eight_dvd_narrowClassNumber_iff_mod_eight_eq_orb hp hp2⟩

/-- For a prime $p \equiv 1 \pmod 8$ with $p = e^2 - 2f^2$, $e > 0$, and $e \equiv 3 \pmod 8$,
$\left(\frac{2e}{p}\right) = \left(\frac{e}{p}\right) = \left(\frac{-2}{e}\right) = +1$. -/
theorem legendreSym_two_mul_e_eq_one {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 1)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e) (he8 : e % 8 = 3) :
    legendreSym p (2 * e) = 1 ∧ legendreSym p e = 1 ∧ TauCeti.kroneckerSym (-2) e = 1 := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hp4 : p % 4 = 1 := by omega
  have hf_ne : f ≠ 0 := f_ne_zero_of_pell hp hef
  obtain ⟨hcop_ef, _, _⟩ := normRep_coprime hp hp2 hef
  have he_odd : Odd e := Int.odd_iff.mpr (by omega)
  have hkron : TauCeti.kroneckerSym (-2) e = 1 := by
    rw [TauCeti.kroneckerSym_neg_two_of_odd he_odd,
      ite_eq_left_iff.mpr (fun h => absurd (Or.inr he8) h)]
  have hleg_e : legendreSym p e = 1 := by
    rw [← TauCeti.kroneckerSym_eq_legendreSym e p hp2]
    have he_nat : e = (e.natAbs : ℤ) := (Int.ofNat_natAbs_of_nonneg he_pos.le).symm
    have he_abs_odd : Odd e.natAbs := Int.natAbs_odd.mpr he_odd
    rw [he_nat, ← TauCeti.kroneckerSym_reciprocity_one_mod_four_left hp4 he_abs_odd]
    have hp_congr : (p : ℤ) % (e.natAbs : ℤ) = (-2 * f ^ 2) % (e.natAbs : ℤ) := by
      rw [show (p : ℤ) = -2 * f ^ 2 + (e.natAbs : ℤ) * (e.natAbs : ℤ) by rw [hef, ← he_nat]; ring,
        Int.add_mul_emod_self_left]
    rw [TauCeti.kroneckerSym_eq_jacobiSym _ he_abs_odd, jacobiSym.mod_left' hp_congr,
      ← TauCeti.kroneckerSym_eq_jacobiSym _ he_abs_odd]
    have hcop_fe : f.gcd (e.natAbs : ℤ) = 1 := by
      rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, ← Nat.coprime_iff_gcd_eq_one]
      exact hcop_ef.symm
    rw [TauCeti.kroneckerSym_mul_sq hf_ne hcop_fe, ← he_nat, hkron]
  have hleg_2 : legendreSym p 2 = 1 := by
    rw [← TauCeti.kroneckerSym_eq_legendreSym 2 p hp2,
      TauCeti.kroneckerSym_two_left_of_odd (Int.odd_natCast _ |>.mpr (hp.odd_of_ne_two hp2)),
      ZMod.χ₈_int_eq_if_mod_eight, ite_eq_right_iff.mpr (by omega),
      ite_eq_left_iff.mpr (fun h => absurd (Or.inl (by omega)) h)]
  rw [legendreSym.mul, hleg_2, hleg_e, one_mul]
  exact ⟨rfl, rfl, hkron⟩

/-- For $p = e^2 - 2f^2$ prime with $e \equiv 3 \pmod 8$ and $f \equiv 2 \pmod 4$, either
$f \equiv 2 \pmod 8$ and $((1 + \sqrt{\alpha})/\sqrt{2})^2 \equiv 2 + \sqrt{2} + \sqrt{\alpha}
\pmod{4\mathcal{O}_K}$, or $f \equiv 6 \pmod 8$ and $((1 + \sqrt{\alpha})/\sqrt{2})^2 \equiv
2 - \sqrt{2} + \sqrt{\alpha} \pmod{4\mathcal{O}_K}$. -/
theorem dyadicHalf_sq_cases_mod_four {p : ℕ} (hp : p.Prime)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he8 : e % 8 = 3) (hf4 : f % 4 = 2) :
    ∃ (w2O sqaO yO : 𝓞 (quarticClassField p e f)),
      ((w2O : quarticClassField p e f) : ℂ) = sqrtTwoC ∧
      ((sqaO : quarticClassField p e f) : ℂ) = sqrtAlphaC e f ∧
      ((yO : quarticClassField p e f) : ℂ) = (1 + sqrtAlphaC e f) / sqrtTwoC ∧
      (f % 8 = 2 ∨ f % 8 = 6) ∧
      (f % 8 = 2 → ∃ q₂ : 𝓞 (quarticClassField p e f), yO ^ 2 - (2 + w2O + sqaO) = 4 * q₂) ∧
      (f % 8 = 6 → ∃ q₆ : 𝓞 (quarticClassField p e f), yO ^ 2 - (2 - w2O + sqaO) = 4 * q₆) := by
  obtain ⟨w2O, sqaO, _, yO, q, hw2, hsqa, _, hy, _, _, hcongr⟩ :=
    dyadicHalf_sq_congr_mod_four hp hef he8 hf4
  refine ⟨w2O, sqaO, yO, hw2, hsqa, hy, by omega, fun hf8 => ?_, fun hf8 => ?_⟩
  · set m : ℤ := f / 8
    have hm : f / 2 = 4 * m + 1 := by omega
    refine ⟨q + (m : 𝓞 (quarticClassField p e f)) * w2O, ?_⟩
    rw [hm] at hcongr; push_cast at hcongr
    linear_combination hcongr
  · set m : ℤ := (f + 2) / 8
    have hm : f / 2 = 4 * m - 1 := by omega
    refine ⟨q + (m : 𝓞 (quarticClassField p e f)) * w2O, ?_⟩
    rw [hm] at hcongr; push_cast at hcongr
    linear_combination hcongr

/-! ### 4. Canonical unit sign, octic $2$-class field construction, and benchmarks -/

/-- Canonical unit-sign selector for the octic $2$-class-field construction: `+1`
($\varepsilon = 1 + \sqrt{2}$) when $h(\mathbb{Q}(\sqrt{2p})) \equiv 0 \pmod 8$, and `-1`
($\varepsilon = 1 - \sqrt{2}$) otherwise (in particular when
$h(\mathbb{Q}(\sqrt{2p})) \equiv 4 \pmod 8$). -/
noncomputable def unitSign (p : ℕ) : ℤ :=
  if NumberField.classNumber (baseField p) % 8 = 0 then 1 else -1

/-- Definitional formula for `unitSign`. -/
theorem unitSign_def (p : ℕ) :
    unitSign p = if NumberField.classNumber (baseField p) % 8 = 0 then 1 else -1 := by rfl

@[simp]
theorem unitSign_eq_one_iff {p : ℕ} :
    unitSign p = 1 ↔ NumberField.classNumber (baseField p) % 8 = 0 := by
  rw [unitSign_def]; split_ifs with h <;> simp [h]

@[simp]
theorem unitSign_eq_neg_one_iff {p : ℕ} :
    unitSign p = -1 ↔ NumberField.classNumber (baseField p) % 8 ≠ 0 := by
  rw [unitSign_def]; split_ifs with h <;> simp [h]

/-- `unitSign p` always lies in `{1, -1}`. -/
theorem unitSign_dichotomy (p : ℕ) : unitSign p = 1 ∨ unitSign p = -1 := by
  rw [unitSign_def]; split_ifs <;> simp

private lemma not_isTotallyReal_and_isTotallyComplex_octic {p : ℕ} (hp : p.Prime)
    {e f u r s sgn : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e) (hu_pos : 0 < u)
    (hc4 : u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2) (hsgn : sgn = 1 ∨ sgn = -1)
    (hTR : IsTotallyReal (octicField p e f u r s sgn))
    (hTC : IsTotallyComplex (octicField p e f u r s sgn)) : False := by
  have : IsGalois ℚ (octicField p e f u r s sgn) :=
    isGalois_octicField_over_rat hp hef he_pos hu_pos hc4 hsgn
  obtain ⟨x, hx⟩ := (isTotallyComplex_iff_exists_im_ne_zero _).mp hTC
  exact hx ((isTotallyReal_iff_forall_im_eq_zero _).mp hTR x)

private lemma isTotallyReal_octicField_iff_eq_one {p : ℕ} (hp : p.Prime)
    {e f u r s sgn : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e) (hu_pos : 0 < u)
    (hc4 : u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2) (hsgn : sgn = 1 ∨ sgn = -1) :
    IsTotallyReal (octicField p e f u r s sgn) ↔ sgn = 1 := by
  rcases hsgn with rfl | rfl
  · simp [isTotallyReal_octicField_plus hp hef he_pos hu_pos hc4]
  · refine ⟨fun hTR => False.elim ?_, fun h => absurd h (by decide)⟩
    exact not_isTotallyReal_and_isTotallyComplex_octic hp hef he_pos hu_pos hc4 (Or.inr rfl) hTR
      (isTotallyComplex_octicField_minus hp hef he_pos hu_pos hc4)

private lemma isTotallyComplex_octicField_iff_eq_neg_one {p : ℕ} (hp : p.Prime)
    {e f u r s sgn : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e) (hu_pos : 0 < u)
    (hc4 : u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2) (hsgn : sgn = 1 ∨ sgn = -1) :
    IsTotallyComplex (octicField p e f u r s sgn) ↔ sgn = -1 := by
  rcases hsgn with rfl | rfl
  · refine ⟨fun hTC => False.elim ?_, fun h => absurd h (by decide)⟩
    exact not_isTotallyReal_and_isTotallyComplex_octic hp hef he_pos hu_pos hc4 (Or.inl rfl)
      (isTotallyReal_octicField_plus hp hef he_pos hu_pos hc4) hTC
  · simp [isTotallyComplex_octicField_minus hp hef he_pos hu_pos hc4]

/-- For a prime $p \equiv 1 \pmod 8$ with $p = e^2 - 2f^2$, $e > 0$, $e \equiv 3 \pmod 8$,
$f \equiv 2 \pmod 4$, and any primitive odd $C_4$ integer triple `IsC4IntTriple e f gu gr gs`,
the dyadic congruence $(g_u + g_r + g_s + f/2) \bmod 4 \in \{2, 0\}$ depends only on
$h(\mathbb{Q}(\sqrt{2p})) \bmod 8 \in \{0, 4\}$ and matches `unitSign p`. -/
theorem dyadicSign_eq_of_classNumber {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1)
    {e f gu gr gs : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e)
    (he8 : e % 8 = 3) (hf4 : f % 4 = 2) (hc4_tr : IsC4IntTriple e f gu gr gs) :
    (NumberField.classNumber (baseField p) % 8 = 0 ∨
        NumberField.classNumber (baseField p) % 8 = 4) ∧
      ((gu + gr + gs + f / 2) % 4 = 2 ↔ NumberField.classNumber (baseField p) % 8 = 0) ∧
      ((gu + gr + gs + f / 2) % 4 = 0 ↔ NumberField.classNumber (baseField p) % 8 = 4) ∧
      (gu + gr + gs + f / 2) % 4 = (1 + unitSign p) % 4 := by
  have hp2 : p ≠ 2 := by omega
  have h4 : 4 ∣ NumberField.classNumber (baseField p) :=
    (four_dvd_classNumber_iff_pos hp hp8 hef (by omega) hf4).mpr he_pos
  have hmod8_or : NumberField.classNumber (baseField p) % 8 = 0 ∨
      NumberField.classNumber (baseField p) % 8 = 4 := by omega
  obtain ⟨hc4, hgu_pos, ⟨ku, hku⟩, ⟨kr, hkr⟩, ⟨ks, hks⟩, hprim⟩ := isC4IntTriple_iff.mp hc4_tr
  have hpar : (gu + gr + gs + f / 2) % 2 = 0 := by omega
  set sgn₀ : ℤ := if (gu + gr + gs + f / 2) % 4 = 2 then 1 else -1
  have hsgn₀ : sgn₀ = 1 ∨ sgn₀ = -1 := by dsimp [sgn₀]; split_ifs <;> simp
  have hcond₀ : (gu + gr + gs + f / 2) % 4 = (1 + sgn₀) % 4 := by
    dsimp [sgn₀]; split_ifs <;> omega
  let E8 := IntermediateField.extendScalars (baseField_le_octicField p e f gu gr gs sgn₀)
  have : NumberField E8 := numberField_extendScalars _
  obtain ⟨hgal8, hcyc8, _⟩ :=
    nonempty_galoisGroup_octicField_over_baseField_equiv hp hp2 hef he_pos hgu_pos hc4 hsgn₀
  have : IsAbelianGalois (baseField p) E8 := @IsAbelianGalois.of_isCyclic _ _ _ _ _ hgal8 hcyc8
  have hdeg8 : Module.finrank (baseField p) E8 = 2 ^ 3 :=
    (relative_finranks_octicField hp hp2 hef he_pos hgu_pos hc4 hsgn₀).2.2
  have hunr8 := isUnramifiedAt_extendOctic hp hp8 hef he_pos hgu_pos he8 hf4 hc4 hprim
    hsgn₀ hcond₀
  have h8_iff_TR : 8 ∣ NumberField.classNumber (baseField p) ↔
      IsTotallyReal (octicField p e f gu gr gs sgn₀) := by
    rw [show (8 : ℕ) = 2 ^ 3 from rfl,
      ← isUnramifiedAtInfinitePlaces_iff_two_pow_dvd_classNumber hp hp2 E8 hdeg8 hunr8,
      isUnramifiedAtInfinitePlaces_iff_isTotallyReal (octicField p e f gu gr gs sgn₀)
        (baseField_le_octicField p e f gu gr gs sgn₀)]
  have hTR_iff : IsTotallyReal (octicField p e f gu gr gs sgn₀) ↔
      (gu + gr + gs + f / 2) % 4 = 2 := by
    rw [isTotallyReal_octicField_iff_eq_one hp hef he_pos hgu_pos hc4 hsgn₀]
    dsimp [sgn₀]; split_ifs with hm2 <;> simp [hm2]
  have hm2_iff : (gu + gr + gs + f / 2) % 4 = 2 ↔
      NumberField.classNumber (baseField p) % 8 = 0 := by
    rw [← hTR_iff, ← h8_iff_TR]; omega
  have hm0_iff : (gu + gr + gs + f / 2) % 4 = 0 ↔
      NumberField.classNumber (baseField p) % 8 = 4 := by
    refine ⟨fun h0 => ?_, fun h4m => ?_⟩
    · have hn2 : (gu + gr + gs + f / 2) % 4 ≠ 2 := by omega
      have hn0 := mt hm2_iff.mpr hn2; omega
    · have hn0 : NumberField.classNumber (baseField p) % 8 ≠ 0 := by omega
      have hn2 := mt hm2_iff.mp hn0; omega
  have hcond_unit : (gu + gr + gs + f / 2) % 4 = (1 + unitSign p) % 4 := by
    rw [unitSign_def]
    split_ifs with h0
    · rw [hm2_iff.mpr h0]; decide
    · have h4m : NumberField.classNumber (baseField p) % 8 = 4 := by omega
      rw [hm0_iff.mpr h4m]; decide
  exact ⟨hmod8_or, hm2_iff, hm0_iff, hcond_unit⟩

private lemma isUnramifiedIn_octicField_outside_two_over_genus_and_base
    {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1)
    {e f u r s sgn : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e) (hu_pos : 0 < u)
    (he8 : e % 8 = 3) (hf4 : f % 4 = 2)
    (hc4 : u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2)
    (hprim : Int.gcd u (Int.gcd r s) = 1) (hsgn : sgn = 1 ∨ sgn = -1) :
    let Egen := IntermediateField.extendScalars (genusField2p_le_octicField p e f u r s sgn)
    (∀ (𝔭 : Ideal (𝓞 (genusField2p p))) [𝔭.IsPrime],
      (2 : 𝓞 (genusField2p p)) ∉ 𝔭 → Algebra.IsUnramifiedIn (𝓞 Egen) 𝔭) ∧
    (∀ (𝔭 : Ideal (𝓞 (baseField p))) [𝔭.IsPrime],
      (2 : 𝓞 (baseField p)) ∉ 𝔭 →
        Algebra.IsUnramifiedIn (𝓞 (octicField p e f u r s sgn)) 𝔭) := by
  have hp2 : p ≠ 2 := by omega
  have he4 : e % 4 = 3 := by omega
  have hf : f ≠ 0 := f_ne_zero_of_pell hp hef
  constructor
  · intro 𝔭 _ h2_not
    let Egen4 := IntermediateField.extendScalars
      (genusField2p_le_quarticClassField p (e := e) hf)
    let _ : Algebra (genusField2p p) (quarticClassField p e f) :=
      (IntermediateField.inclusion
        (genusField2p_le_quarticClassField p (e := e) hf)).toRingHom.toAlgebra
    let _ : Algebra (genusField2p p) (octicField p e f u r s sgn) :=
      (IntermediateField.inclusion
        (genusField2p_le_octicField p e f u r s sgn)).toRingHom.toAlgebra
    have : IsScalarTower ℚ (genusField2p p) (quarticClassField p e f) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsScalarTower (genusField2p p) (quarticClassField p e f)
        (octicField p e f u r s sgn) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    let eGen4 : Egen4 ≃ₐ[genusField2p p] quarticClassField p e f :=
      { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
    let eGen : octicField p e f u r s sgn ≃ₐ[genusField2p p]
        IntermediateField.extendScalars (genusField2p_le_octicField p e f u r s sgn) :=
      { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
    refine isUnramifiedIn_of_algEquiv_local eGen
      (isUnramifiedIn_tower (F := genusField2p p) (M := quarticClassField p e f)
        (L := octicField p e f u r s sgn)
        (isUnramifiedIn_of_algEquiv_local eGen4
          (isUnramifiedIn_quarticClassField_over_genusField2p hp hp8 hef he4 hf4 𝔭))
        fun 𝔓 _ hlo => ?_)
    refine isUnramifiedIn_octicField_over_quartic_outside_two hp hp2 hef he_pos hu_pos hc4 hprim
      hsgn 𝔓 fun h2𝔓 => h2_not ?_
    rw [hlo.over, Ideal.mem_comap, map_ofNat]
    exact h2𝔓
  · intro 𝔭 _ h2_not
    refine isUnramifiedIn_tower (F := baseField p) (M := quarticClassField p e f)
      (L := octicField p e f u r s sgn)
      (isUnramifiedIn_quarticClassField_over_baseField hp hp8 hef he4 hf4 𝔭)
      fun 𝔓 _ hlo => ?_
    refine isUnramifiedIn_octicField_over_quartic_outside_two hp hp2 hef he_pos hu_pos hc4 hprim
      hsgn 𝔓 fun h2𝔓 => h2_not ?_
    rw [hlo.over, Ideal.mem_comap, map_ofNat]
    exact h2𝔓

private lemma factorization_two_eq_three_of_mod_sixteen_eq_eight {n : ℕ} (hn : n % 16 = 8) :
    n.factorization 2 = 3 := by
  let q := n / 8
  have hnq : n = 2 ^ 3 * q := by omega
  have hq0 : q ≠ 0 := by omega
  have hq_odd : ¬ 2 ∣ q := by omega
  rw [hnq, Nat.factorization_mul (by decide) hq0, Finsupp.coe_add, Pi.add_apply,
    Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Nat.Prime.factorization_self Nat.prime_two, mul_one,
    Nat.factorization_eq_zero_of_not_dvd hq_odd, add_zero]

private lemma eq_of_le_of_finrank_eq_sep {p : ℕ}
    {M N : IntermediateField (baseField p) (SeparableClosure (baseField p))}
    (hle : M ≤ N) (hpos : 0 < Module.finrank (baseField p) N)
    (hdeg : Module.finrank (baseField p) M = Module.finrank (baseField p) N) : M = N := by
  have : FiniteDimensional (baseField p) N := .of_finrank_pos hpos
  apply le_antisymm hle
  let f : M →ₗ[baseField p] N :=
    { toFun := fun x => ⟨x.1, hle x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective f := fun a b hab =>
    Subtype.ext (show (f a).1 = (f b).1 from congrArg Subtype.val hab)
  have htop : LinearMap.range f = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hinj, hdeg]
  intro x hxN
  have hx_mem : (⟨x, hxN⟩ : N) ∈ LinearMap.range f := htop.symm ▸ Submodule.mem_top
  obtain ⟨m, hm⟩ := hx_mem
  have hxm : (m : SeparableClosure (baseField p)) = x := congrArg Subtype.val hm
  exact hxm ▸ m.2

private noncomputable def algEquivFieldRangeSep {p : ℕ} {L : Type*} [Field L]
    [Algebra (baseField p) L] (ι : L →ₐ[baseField p] SeparableClosure (baseField p)) :
    L ≃ₐ[baseField p] ↥ι.fieldRange :=
  IntermediateField.topEquiv.symm.trans
    ((IntermediateField.equivMap (⊤ : IntermediateField (baseField p) L) ι).trans
      (IntermediateField.equivOfEq (by ext x; simp [IntermediateField.mem_map])))

private lemma octic_fieldRange_hilbertTwoClassField_of_unramified {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (L : Type*) [Field L] [NumberField L] [Algebra (baseField p) L]
    [hAb : IsAbelianGalois (baseField p) L] (hdeg : Module.finrank (baseField p) L = 2 ^ 3)
    (hunr : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 (baseField p)) w.asIdeal)
    (ι : L →ₐ[baseField p] SeparableClosure (baseField p)) :
    ι.fieldRange ≤ narrowHilbertTwoClassField p ∧
      ι.fieldRange ≤ TauCeti.ClassFieldTheory.narrowHilbertClassField (baseField p) ∧
      (Nat.card (NarrowClassGroup (baseField p)) % 16 = 8 →
        ι.fieldRange = narrowHilbertTwoClassField p) ∧
      (NumberField.classNumber (baseField p) % 8 = 0 →
        ι.fieldRange ≤ hilbertTwoClassField p ∧
          ι.fieldRange ≤ TauCeti.ClassFieldTheory.hilbertClassField (baseField p) ∧
          (NumberField.classNumber (baseField p) % 16 = 8 →
            ι.fieldRange = hilbertTwoClassField p)) := by
  let eL : L ≃ₐ[baseField p] ↥ι.fieldRange := algEquivFieldRangeSep ι
  have hdeg_fr : Module.finrank (baseField p) ι.fieldRange = 2 ^ 3 :=
    eL.toLinearEquiv.finrank_eq.symm.trans hdeg
  have : FiniteDimensional (baseField p) ↥ι.fieldRange := Module.Finite.equiv eL.toLinearEquiv
  have : NumberField ↥ι.fieldRange :=
    { to_finiteDimensional := Module.Finite.trans (baseField p) _ }
  have : IsAbelianGalois (baseField p) ↥ι.fieldRange :=
    { toIsGalois := eL.transfer_galois.mp hAb.toIsGalois
      is_comm := ⟨fun σ τ => (AlgEquiv.autCongr eL.symm).injective (by
        simpa only [map_mul] using
          hAb.is_comm.comm (AlgEquiv.autCongr eL.symm σ) (AlgEquiv.autCongr eL.symm τ))⟩ }
  have hfr_val : (ι.fieldRange.val).fieldRange = ι.fieldRange := by
    ext x; exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have hunr_fr := isUnramifiedAt_of_algEquiv_local eL hunr
  have hle_nhcf : ι.fieldRange ≤ TauCeti.ClassFieldTheory.narrowHilbertClassField (baseField p) :=
    hfr_val ▸ (TauCeti.ClassFieldTheory.fieldRange_le_narrowHilbertClassField_iff
      ι.fieldRange.val).mpr hunr_fr
  have hle_nh2 : ι.fieldRange ≤ narrowHilbertTwoClassField p :=
    (fieldRange_le_narrowHilbertTwoClassField_iff hdeg ι).mpr hle_nhcf
  refine ⟨hle_nh2, hle_nhcf, fun hm16 => ?_, fun hm8_0 => ?_⟩
  · apply eq_of_le_of_finrank_eq_sep hle_nh2
      (by rw [finrank_narrowHilbertTwoClassField]; positivity)
    rw [hdeg_fr, finrank_narrowHilbertTwoClassField,
      factorization_two_eq_three_of_mod_sixteen_eq_eight hm16]
  · have hle_hcf : ι.fieldRange ≤ TauCeti.ClassFieldTheory.hilbertClassField (baseField p) :=
      (subfield_le_iff_two_pow_dvd_finrank hp hp2 hle_nhcf
        (TauCeti.ClassFieldTheory.hilbertClassField_le_narrowHilbertClassField (baseField p))
        hdeg_fr).mpr (by rw [TauCeti.ClassFieldTheory.finrank_hilbertClassField]; omega)
    have hle_h2 : ι.fieldRange ≤ hilbertTwoClassField p :=
      (fieldRange_le_hilbertTwoClassField_iff hdeg ι).mpr hle_hcf
    refine ⟨hle_h2, hle_hcf, fun hh16 => ?_⟩
    apply eq_of_le_of_finrank_eq_sep hle_h2
      (by rw [finrank_hilbertTwoClassField]; positivity)
    rw [hdeg_fr, finrank_hilbertTwoClassField,
      factorization_two_eq_three_of_mod_sixteen_eq_eight hh16]

/-- Complete cyclic octic construction and Hilbert / narrow Hilbert $2$-class-field theorem for
$k = \mathbb{Q}(\sqrt{2p})$ when $p \equiv 1 \pmod 8$ is prime and $p = e^2 - 2f^2$ with $e > 0$,
$e \equiv 3 \pmod 8$, and $f \equiv 2 \pmod 4$. -/
theorem theorem6_cyclic_octic_unramified_construction {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e)
    (he8 : e % 8 = 3) (hf4 : f % 4 = 2) :
    ((∃ u t s : ℤ, IsPrimPosTernarySol p e u t s) ∧
      (∃ u t s : ℤ, 0 < u ∧ u ≠ 0 ∧ t ≠ 0 ∧ s ≠ 0 ∧
        IsTernarySol p e u t s ∧ t ≡ 2 * f * s [ZMOD e])) ∧
    (NumberField.classNumber (baseField p) % 8 = 0 ∨
      NumberField.classNumber (baseField p) % 8 = 4) ∧
    (∀ {u t s : ℤ}, IsPrimPosTernarySol p e u t s →
      let g : ℤ := (denomG e f t s : ℤ)
      let gu : ℤ := g * u
      let gr : ℤ := numGR e f t s
      let gs : ℤ := g * s
      (((t - 2 * f * s : ℤ) : ℚ) / (e : ℚ)).den = denomG e f t s ∧
      (∀ sgn ∈ ({1, -1} : Set ℤ),
        let Egen := IntermediateField.extendScalars (genusField2p_le_octicField p e f gu gr gs sgn)
        let E8 := IntermediateField.extendScalars (baseField_le_octicField p e f gu gr gs sgn)
        IsGalois (genusField2p p) Egen ∧
          Module.finrank (genusField2p p) Egen = 4 ∧
          Nonempty ((Egen ≃ₐ[genusField2p p] Egen) ≃* Multiplicative (ZMod 4)) ∧
          IsGalois (baseField p) E8 ∧
          Module.finrank (baseField p) E8 = 8 ∧
          Nonempty ((E8 ≃ₐ[baseField p] E8) ≃* Multiplicative (ZMod 8)) ∧
          (∀ (𝔓 : Ideal (𝓞 (quarticClassField p e f))) [𝔓.IsPrime],
            (2 : 𝓞 (quarticClassField p e f)) ∉ 𝔓 →
              Algebra.IsUnramifiedIn (𝓞 (octicField p e f gu gr gs sgn)) 𝔓) ∧
          (∀ (𝔭 : Ideal (𝓞 (genusField2p p))) [𝔭.IsPrime],
            (2 : 𝓞 (genusField2p p)) ∉ 𝔭 → Algebra.IsUnramifiedIn (𝓞 Egen) 𝔭) ∧
          (∀ (𝔭 : Ideal (𝓞 (baseField p))) [𝔭.IsPrime],
            (2 : 𝓞 (baseField p)) ∉ 𝔭 →
              Algebra.IsUnramifiedIn (𝓞 (octicField p e f gu gr gs sgn)) 𝔭)) ∧
      (let sgn := unitSign p
       let E8 := IntermediateField.extendScalars (baseField_le_octicField p e f gu gr gs sgn)
       IsGalois (baseField p) E8 ∧
         Module.finrank (baseField p) E8 = 8 ∧
         Nonempty ((E8 ≃ₐ[baseField p] E8) ≃* Multiplicative (ZMod 8)) ∧
         (∀ (𝔭 : Ideal (𝓞 (baseField p))) [𝔭.IsPrime],
           Algebra.IsUnramifiedIn (𝓞 (octicField p e f gu gr gs sgn)) 𝔭) ∧
         (IsTotallyReal (octicField p e f gu gr gs sgn) ↔
           NumberField.classNumber (baseField p) % 8 = 0) ∧
         (IsTotallyComplex (octicField p e f gu gr gs sgn) ↔
           NumberField.classNumber (baseField p) % 8 = 4) ∧
         (∀ ι : E8 →ₐ[baseField p] SeparableClosure (baseField p),
           ι.fieldRange ≤ narrowHilbertTwoClassField p ∧
             ι.fieldRange ≤ TauCeti.ClassFieldTheory.narrowHilbertClassField (baseField p) ∧
             (Nat.card (NarrowClassGroup (baseField p)) % 16 = 8 →
               ι.fieldRange = narrowHilbertTwoClassField p) ∧
             (NumberField.classNumber (baseField p) % 8 = 0 →
               ι.fieldRange ≤ hilbertTwoClassField p ∧
                 ι.fieldRange ≤ TauCeti.ClassFieldTheory.hilbertClassField (baseField p) ∧
                 (NumberField.classNumber (baseField p) % 16 = 8 →
                   ι.fieldRange = hilbertTwoClassField p))))) := by
  have hp2 : p ≠ 2 := by omega
  have h4 : 4 ∣ NumberField.classNumber (baseField p) :=
    (four_dvd_classNumber_iff_pos hp hp8 hef (by omega) hf4).mpr he_pos
  have hmod8_or : NumberField.classNumber (baseField p) % 8 = 0 ∨
      NumberField.classNumber (baseField p) % 8 = 4 := by omega
  refine ⟨⟨exists_isPrimPosTernarySol hp hef he_pos he8 hf4,
      (exists_isTernarySol_congr_mod_e hp hef he_pos he8 hf4).1⟩,
    hmod8_or, fun {u t s} hsol => ?_⟩
  obtain ⟨hc4_tr, _, _, _, hden⟩ :=
    isC4IntTriple_of_isPrimPosTernarySol hp hef he_pos he8 hf4 hsol
  obtain ⟨hc4, hgu_pos, _, _, _, hprim⟩ := isC4IntTriple_iff.mp hc4_tr
  set g : ℤ := (denomG e f t s : ℤ)
  set gu : ℤ := g * u
  set gr : ℤ := numGR e f t s
  set gs : ℤ := g * s
  refine ⟨hden, ?_, ?_⟩
  · intro sgn hsgn_set
    have hsgn : sgn = 1 ∨ sgn = -1 := by simpa using hsgn_set
    have hrel := relative_finranks_octicField hp hp2 hef he_pos hgu_pos hc4 hsgn
    obtain ⟨hgal_gen, _, heqv_gen⟩ :=
      nonempty_galoisGroup_octicField_over_genusField2p_equiv hp hp2 hef he_pos hgu_pos hc4 hsgn
    obtain ⟨hgal8, _, heqv8⟩ :=
      nonempty_galoisGroup_octicField_over_baseField_equiv hp hp2 hef he_pos hgu_pos hc4 hsgn
    obtain ⟨hunr_gen, hunr_base⟩ :=
      isUnramifiedIn_octicField_outside_two_over_genus_and_base hp hp8 hef he_pos hgu_pos
        he8 hf4 hc4 hprim hsgn
    exact ⟨hgal_gen, hrel.2.1, heqv_gen, hgal8, hrel.2.2, heqv8,
      fun 𝔓 _ h2 =>
        isUnramifiedIn_octicField_over_quartic_outside_two hp hp2 hef he_pos hgu_pos hc4 hprim
          hsgn 𝔓 h2,
      hunr_gen, hunr_base⟩
  · set sgn := unitSign p
    have hsgn : sgn = 1 ∨ sgn = -1 := unitSign_dichotomy p
    obtain ⟨_, _, _, hcond⟩ := dyadicSign_eq_of_classNumber hp hp8 hef he_pos he8 hf4 hc4_tr
    have hrel := relative_finranks_octicField hp hp2 hef he_pos hgu_pos hc4 hsgn
    obtain ⟨hgal8, hcyc8, heqv8⟩ :=
      nonempty_galoisGroup_octicField_over_baseField_equiv hp hp2 hef he_pos hgu_pos hc4 hsgn
    let E8 := IntermediateField.extendScalars (baseField_le_octicField p e f gu gr gs sgn)
    have : NumberField E8 := numberField_extendScalars _
    have : IsAbelianGalois (baseField p) E8 := @IsAbelianGalois.of_isCyclic _ _ _ _ _ hgal8 hcyc8
    have hdeg8 : Module.finrank (baseField p) E8 = 2 ^ 3 := hrel.2.2
    have hunr_in : ∀ (𝔭 : Ideal (𝓞 (baseField p))) [𝔭.IsPrime],
        Algebra.IsUnramifiedIn (𝓞 (octicField p e f gu gr gs sgn)) 𝔭 :=
      fun 𝔭 _ => isUnramifiedIn_octicField_over_baseField hp hp8 hef he_pos hgu_pos he8 hf4 hc4
        hprim hsgn hcond 𝔭
    have hunr_at := isUnramifiedAt_extendOctic hp hp8 hef he_pos hgu_pos he8 hf4 hc4 hprim
      hsgn hcond
    have hTR_iff : IsTotallyReal (octicField p e f gu gr gs sgn) ↔
        NumberField.classNumber (baseField p) % 8 = 0 :=
      (isTotallyReal_octicField_iff_eq_one hp hef he_pos hgu_pos hc4 hsgn).trans unitSign_eq_one_iff
    have hTC_iff : IsTotallyComplex (octicField p e f gu gr gs sgn) ↔
        NumberField.classNumber (baseField p) % 8 = 4 := by
      rw [isTotallyComplex_octicField_iff_eq_neg_one hp hef he_pos hgu_pos hc4 hsgn,
        unitSign_eq_neg_one_iff]
      omega
    exact ⟨hgal8, hrel.2.2, heqv8, hunr_in, hTR_iff, hTC_iff,
      octic_fieldRange_hilbertTwoClassField_of_unramified hp hp2 E8 hdeg8 hunr_at⟩

/-- Joint intended-domain non-vacuity for both real and complex branches of the octic
$2$-class-field construction (`p = 113` and `p = 257`):
* at $p = 113$ ($113 = 11^2 - 2 \cdot 2^2$), $8 \mid h(\mathbb{Q}(\sqrt{226}))$, `unitSign 113 = 1`,
  and the construction produces the **totally real** unramified cyclic octic extension embedding
  into `hilbertTwoClassField 113`;
* at $p = 257$ ($257 = 35^2 - 2 \cdot 22^2$), $h(\mathbb{Q}(\sqrt{514})) \equiv 4 \pmod 8$,
  `unitSign 257 = -1`, and the construction produces the **totally complex** finite-unramified
  cyclic octic extension embedding into `narrowHilbertTwoClassField 257`. -/
theorem theorem6_nonvacuity_p113_and_p257 :
    (NumberField.classNumber (baseField 113) % 8 = 0 ∧
      unitSign 113 = 1 ∧
      IsTotallyReal (octicField 113 11 2 5 1 (-1) (unitSign 113)) ∧
      (∀ (𝔭 : Ideal (𝓞 (baseField 113))) [𝔭.IsPrime],
        Algebra.IsUnramifiedIn (𝓞 (octicField 113 11 2 5 1 (-1) (unitSign 113))) 𝔭) ∧
      ∀ ι : IntermediateField.extendScalars
          (baseField_le_octicField 113 11 2 5 1 (-1) (unitSign 113)) →ₐ[baseField 113]
          SeparableClosure (baseField 113),
        ι.fieldRange ≤ hilbertTwoClassField 113) ∧
    (NumberField.classNumber (baseField 257) % 8 = 4 ∧
      unitSign 257 = -1 ∧
      IsTotallyComplex (octicField 257 35 22 11 3 (-1) (unitSign 257)) ∧
      (∀ (𝔭 : Ideal (𝓞 (baseField 257))) [𝔭.IsPrime],
        Algebra.IsUnramifiedIn (𝓞 (octicField 257 35 22 11 3 (-1) (unitSign 257))) 𝔭) ∧
      ∀ ι : IntermediateField.extendScalars
          (baseField_le_octicField 257 35 22 11 3 (-1) (unitSign 257)) →ₐ[baseField 257]
          SeparableClosure (baseField 257),
        ι.fieldRange ≤ narrowHilbertTwoClassField 257) := by
  have hp113 : Nat.Prime 113 := by norm_num
  have hsol113 : IsPrimPosTernarySol 113 11 5 7 (-1) :=
    isPrimPosTernarySol_iff.mpr ⟨isTernarySol_iff.mpr (by norm_num), by norm_num, by norm_num⟩
  have hc4_113 : IsC4IntTriple 11 2 5 1 (-1) :=
    isC4IntTriple_iff.mpr ⟨by norm_num, by norm_num, Int.odd_iff.mpr (by norm_num),
      Int.odd_iff.mpr (by norm_num), Int.odd_iff.mpr (by norm_num), by norm_num⟩
  have hh113 : NumberField.classNumber (baseField 113) % 8 = 0 :=
    (dyadicSign_eq_of_classNumber hp113 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hc4_113).2.1.mp (by norm_num)
  have hu113 : unitSign 113 = 1 := unitSign_eq_one_iff.mpr hh113
  have ht113 := (theorem6_cyclic_octic_unramified_construction (p := 113) (e := 11) (f := 2)
    hp113 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2 hsol113
  have hg113 : (denomG 11 2 7 (-1) : ℤ) * 5 = 5 ∧ numGR 11 2 7 (-1) = 1 ∧
      (denomG 11 2 7 (-1) : ℤ) * (-1) = -1 := by rw [denomG_def, numGR_def]; norm_num
  obtain ⟨_, _, _, hunr113, hTR113, _, hemb113⟩ := ht113.2.2
  rw [hg113.1, hg113.2.1, hg113.2.2] at hunr113 hTR113 hemb113
  have hp257 : Nat.Prime 257 := by norm_num
  have hsol257 : IsPrimPosTernarySol 257 35 11 61 (-1) :=
    isPrimPosTernarySol_iff.mpr ⟨isTernarySol_iff.mpr (by norm_num), by norm_num, by norm_num⟩
  have hc4_257 : IsC4IntTriple 35 22 11 3 (-1) :=
    isC4IntTriple_iff.mpr ⟨by norm_num, by norm_num, Int.odd_iff.mpr (by norm_num),
      Int.odd_iff.mpr (by norm_num), Int.odd_iff.mpr (by norm_num), by norm_num⟩
  have hh257 : NumberField.classNumber (baseField 257) % 8 = 4 :=
    (dyadicSign_eq_of_classNumber hp257 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hc4_257).2.2.1.mp (by norm_num)
  have hu257 : unitSign 257 = -1 := unitSign_eq_neg_one_iff.mpr (by omega)
  have ht257 := (theorem6_cyclic_octic_unramified_construction (p := 257) (e := 35) (f := 22)
    hp257 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2 hsol257
  have hg257 : (denomG 35 22 61 (-1) : ℤ) * 11 = 11 ∧ numGR 35 22 61 (-1) = 3 ∧
      (denomG 35 22 61 (-1) : ℤ) * (-1) = -1 := by rw [denomG_def, numGR_def]; norm_num
  obtain ⟨_, _, _, hunr257, _, hTC257, hemb257⟩ := ht257.2.2
  rw [hg257.1, hg257.2.1, hg257.2.2] at hunr257 hTC257 hemb257
  exact ⟨⟨hh113, hu113, hTR113.mpr hh113, hunr113, fun ι => (hemb113 ι).2.2.2 hh113 |>.1⟩,
    ⟨hh257, hu257, hTC257.mpr hh257, hunr257, fun ι => (hemb257 ι).1⟩⟩

private lemma norm_int_quadratic_baseField {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a b : ℤ) :
    Algebra.norm ℤ ((a : 𝓞 (baseField p)) + (b : 𝓞 (baseField p)) * thetaBaseInt p) =
      a ^ 2 - 2 * (p : ℤ) * b ^ 2 := by
  have hmin := minpoly_thetaBaseInt hp hp2
  have hgen := adjoin_thetaBaseInt p
  let θ := thetaBaseInt p
  let σ := NumberField.ringOfIntegersQuadraticConj hmin hgen
  have hθ_sq : θ ^ 2 = 2 * (p : 𝓞 (baseField p)) := by
    simpa [map_mul, map_ofNat, map_natCast] using NumberField.gen_sq hmin
  have hσθ : σ θ = -θ := NumberField.ringOfIntegersQuadraticConj_gen hmin hgen
  let z : 𝓞 (baseField p) := (a : 𝓞 (baseField p)) + (b : 𝓞 (baseField p)) * θ
  have hmul : z * σ z = ((a ^ 2 - 2 * (p : ℤ) * b ^ 2 : ℤ) : 𝓞 (baseField p)) := by
    dsimp [z]; rw [map_add, map_mul, map_intCast, map_intCast, hσθ]; push_cast
    linear_combination -(b : 𝓞 (baseField p)) ^ 2 * hθ_sq
  have hQ := (NumberField.norm_eq_intCast_iff_mul_ringOfIntegersQuadraticConj_eq_intCast
    hmin hgen (x := z) (n := a ^ 2 - 2 * (p : ℤ) * b ^ 2)).mpr hmul
  have hcast : ((Algebra.norm ℤ z : ℤ) : ℚ) = ((a ^ 2 - 2 * (p : ℤ) * b ^ 2 : ℤ) : ℚ) := by
    rw [Algebra.coe_norm_int]; exact hQ
  exact_mod_cast hcast

private lemma norm_fundamentalUnit2p_eq_neg_one_of_pell {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (a b : ℤ) (hpell : a ^ 2 - 2 * (p : ℤ) * b ^ 2 = -1) :
    Algebra.norm ℚ ((fundamentalUnit2p p hp hp2 : 𝓞 (baseField p)) : baseField p) = -1 := by
  let θ := thetaBaseInt p
  have hθ_sq : θ ^ 2 = 2 * (p : 𝓞 (baseField p)) := by
    simpa [map_mul, map_ofNat, map_natCast] using NumberField.gen_sq (minpoly_thetaBaseInt hp hp2)
  let u₀ : 𝓞 (baseField p) := (a : 𝓞 (baseField p)) + (b : 𝓞 (baseField p)) * θ
  let u₁ : 𝓞 (baseField p) := (-a : ℤ) + (b : 𝓞 (baseField p)) * θ
  have hmul : u₀ * u₁ = 1 := by
    dsimp [u₀, u₁]
    have ha : ((2 * (p : ℤ) * b ^ 2 - a ^ 2 : ℤ) : 𝓞 (baseField p)) = 1 := by
      have : 2 * (p : ℤ) * b ^ 2 - a ^ 2 = 1 := by linarith
      rw [this, Int.cast_one]
    push_cast at ha ⊢
    linear_combination (b : 𝓞 (baseField p)) ^ 2 * hθ_sq + ha
  let u : (𝓞 (baseField p))ˣ := ⟨u₀, u₁, hmul, mul_comm u₀ u₁ ▸ hmul⟩
  refine (norm_fundamentalUnit2p_eq_neg_one_iff hp hp2).mpr ⟨u, ?_⟩
  rw [← Algebra.coe_norm_int]
  change ((Algebra.norm ℤ u₀ : ℤ) : ℚ) = -1
  rw [norm_int_quadratic_baseField hp hp2, hpell]; norm_num

private lemma exists_coords_ringOfIntegers_baseField {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (z : 𝓞 (baseField p)) :
    ∃ a b : ℤ, z = (a : 𝓞 (baseField p)) + (b : 𝓞 (baseField p)) * thetaBaseInt p := by
  have hmin := minpoly_thetaBaseInt hp hp2
  have htop := NumberField.adjoin_gen_eq_top_of_mod_four_ne_one hmin (adjoin_thetaBaseInt p)
    (squarefree_two_mul_prime hp hp2) (by
      have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
      omega)
  let θ := thetaBaseInt p
  have hθ_sq : θ ^ 2 = 2 * (p : 𝓞 (baseField p)) := by
    simpa [map_mul, map_ofNat, map_natCast] using NumberField.gen_sq hmin
  have hz_mem : z ∈ Algebra.adjoin ℤ {θ} := by rw [htop]; trivial
  refine Algebra.adjoin_induction
    (p := fun w _ => ∃ a b : ℤ, w = (a : 𝓞 (baseField p)) + (b : 𝓞 (baseField p)) * θ)
    (fun x hx => ⟨0, 1, by simp [Set.mem_singleton_iff.mp hx]⟩) (fun r => ⟨r, 0, by simp⟩)
    (fun _ _ _ _ ⟨a₁, b₁, hx⟩ ⟨a₂, b₂, hy⟩ => ⟨a₁ + a₂, b₁ + b₂, by rw [hx, hy]; push_cast; ring⟩)
    (fun _ _ _ _ ⟨a₁, b₁, hx⟩ ⟨a₂, b₂, hy⟩ => ⟨a₁ * a₂ + 2 * (p : ℤ) * b₁ * b₂,
      a₁ * b₂ + b₁ * a₂, by
        rw [hx, hy]; push_cast
        linear_combination (b₁ : 𝓞 (baseField p)) * (b₂ : 𝓞 (baseField p)) * hθ_sq⟩)
    hz_mem

private lemma coords_eq_zero_of_add_mul_theta_eq_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {a b : ℤ} (h : (a : 𝓞 (baseField p)) + (b : 𝓞 (baseField p)) * thetaBaseInt p = 0) :
    a = 0 ∧ b = 0 := by
  have hn0 : Algebra.norm ℤ (0 : 𝓞 (baseField p)) = 0 := by simp
  have hn := congrArg (Algebra.norm ℤ) h
  rw [norm_int_quadratic_baseField hp hp2, hn0] at hn
  have hb0 : b = 0 := by
    by_contra hb_ne
    have hnsq : ¬ IsSquare ((2 * (p : ℤ) : ℤ) : ℚ) :=
      not_isSquare_intCast_of_squarefree_of_ne_one (squarefree_two_mul_prime hp hp2) (by omega)
    exact hnsq ⟨(a : ℚ) / (b : ℚ), by
      have hq : (a : ℚ) ^ 2 = 2 * (p : ℚ) * (b : ℚ) ^ 2 := by
        exact_mod_cast (by linarith : a ^ 2 = 2 * (p : ℤ) * b ^ 2)
      have hb_q : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb_ne
      rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 hb_q), Int.cast_mul, Int.cast_ofNat,
        Int.cast_natCast]
      linarith⟩
  subst hb0
  exact ⟨by nlinarith, rfl⟩

private lemma norm_fundamentalUnit2p_1217_eq_one (hp1217 : Nat.Prime 1217) :
    Algebra.norm ℚ
      ((fundamentalUnit2p 1217 hp1217 (by decide) : 𝓞 (baseField 1217)) : baseField 1217) =
      1 := by
  have hp2 : (1217 : ℕ) ≠ 2 := by decide
  rcases norm_fundamentalUnit2p_dichotomy hp1217 hp2 with h1 | hm1
  · exact h1
  · exfalso
    let θ := thetaBaseInt 1217
    have hθ_sq : θ ^ 2 = (2434 : 𝓞 (baseField 1217)) := by
      simpa using NumberField.gen_sq (minpoly_thetaBaseInt hp1217 hp2)
    let η₀ : 𝓞 (baseField 1217) := ((21905 : ℤ) : 𝓞 (baseField 1217)) + (444 : ℤ) * θ
    let η₁ : 𝓞 (baseField 1217) := ((21905 : ℤ) : 𝓞 (baseField 1217)) - (444 : ℤ) * θ
    have hη_mul : η₀ * η₁ = 1 := by
      dsimp [η₀, η₁]
      have hid : ((21905 ^ 2 - 2 * (1217 : ℤ) * 444 ^ 2 : ℤ) : 𝓞 (baseField 1217)) = 1 := by
        norm_num
      push_cast at hid ⊢
      linear_combination -(444 : 𝓞 (baseField 1217)) ^ 2 * hθ_sq + hid
    let η : (𝓞 (baseField 1217))ˣ := ⟨η₀, η₁, hη_mul, mul_comm η₀ η₁ ▸ hη_mul⟩
    let ε := fundamentalUnit2p 1217 hp1217 hp2
    have hε_gt1 := (fundamentalUnit2p_spec hp1217 hp2).1
    have him : ∀ w : baseField 1217, (w : ℂ).im = 0 := fun w =>
      Complex.conj_eq_iff_im.mp (congrFun (congrArg DFunLike.coe
        (IsTotallyReal.complexEmbedding_isReal (baseField 1217).val.toRingHom)) w)
    let reHom : baseField 1217 →+* ℝ :=
      { toFun := fun w => (w : ℂ).re
        map_one' := Complex.one_re
        map_zero' := Complex.zero_re
        map_add' := fun _ _ => Complex.add_re _ _
        map_mul' := fun x y => by
          have hxy : (((x * y : baseField 1217) : ℂ)) = (x : ℂ) * (y : ℂ) := rfl
          rw [hxy, Complex.mul_re, him x, him y, mul_zero, sub_zero] }
    let φR : (𝓞 (baseField 1217))ˣ →* ℝˣ :=
      Units.map (reHom.comp (algebraMap (𝓞 (baseField 1217)) (baseField 1217))).toMonoidHom
    have hη_re : 0 < ((φR η : ℝˣ) : ℝ) := by
      change 0 < ((((η₀ : 𝓞 (baseField 1217)) : baseField 1217) : ℂ).re)
      have hθ_re : (((θ : 𝓞 (baseField 1217)) : baseField 1217) : ℂ) = sqrtTwoPrimeC 1217 :=
        thetaBaseInt_coe_complex 1217
      change 0 < ((21905 : ℂ) + 444 * (((θ : 𝓞 (baseField 1217)) : baseField 1217) : ℂ)).re
      rw [hθ_re, sqrtTwoPrimeC_def, sqrtTwoC_def, sqrtPrimeC_def, ← Complex.ofReal_mul,
        show (21905 : ℂ) = ((21905 : ℝ) : ℂ) by norm_num,
        show (444 : ℂ) = ((444 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, ← Complex.ofReal_add,
        Complex.ofReal_re]
      positivity
    obtain ⟨n, hn | hn⟩ := (fundamentalUnit2p_spec hp1217 hp2).2.1 η
    · let φN : (𝓞 (baseField 1217))ˣ →* ℚˣ :=
        Units.map ((Algebra.norm ℚ).comp
          (algebraMap (𝓞 (baseField 1217)) (baseField 1217)).toMonoidHom)
      have hnorm_η : Algebra.norm ℚ ((η : 𝓞 (baseField 1217)) : baseField 1217) = 1 := by
        rw [← Algebra.coe_norm_int]
        change ((Algebra.norm ℤ η₀ : ℤ) : ℚ) = 1
        rw [norm_int_quadratic_baseField hp1217 hp2]; norm_num
      have hnorm_εn : Algebra.norm ℚ
          (((ε ^ n : (𝓞 (baseField 1217))ˣ) : 𝓞 (baseField 1217)) : baseField 1217) =
          (-1 : ℚ) ^ n := by
        change ((φN (ε ^ n) : ℚˣ) : ℚ) = (-1 : ℚ) ^ n
        rw [map_zpow, Units.val_zpow_eq_zpow_val]
        change (Algebra.norm ℚ ((ε : 𝓞 (baseField 1217)) : baseField 1217)) ^ n = (-1 : ℚ) ^ n
        rw [hm1]
      have hpow_one : (-1 : ℚ) ^ n = 1 := hnorm_εn.symm.trans (hn ▸ hnorm_η)
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · let u : (𝓞 (baseField 1217))ˣ := ε ^ k
        have hu2 : (u : 𝓞 (baseField 1217)) ^ 2 = η₀ := by
          have hu_eq : u ^ 2 = η := by dsimp [u]; rw [sq, ← zpow_add, hn]
          simpa [η, Units.val_pow_eq_pow_val] using
            congrArg (Units.val : (𝓞 (baseField 1217))ˣ → 𝓞 (baseField 1217)) hu_eq
        obtain ⟨x, y, hxy_u⟩ :=
          exists_coords_ringOfIntegers_baseField hp1217 hp2 (u : 𝓞 (baseField 1217))
        have hdiff0 : ((x ^ 2 + 2434 * y ^ 2 - 21905 : ℤ) : 𝓞 (baseField 1217)) +
            ((2 * x * y - 444 : ℤ) : 𝓞 (baseField 1217)) * θ = 0 := by
          have hu2' := hu2
          rw [hxy_u] at hu2'
          dsimp [η₀] at hu2'
          push_cast
          linear_combination hu2' - (y : 𝓞 (baseField 1217)) ^ 2 * hθ_sq
        obtain ⟨h1, h2⟩ := coords_eq_zero_of_add_mul_theta_eq_zero hp1217 hp2 hdiff0
        have heq1 : x ^ 2 + 2434 * y ^ 2 = 21905 := by omega
        have heq2 : x * y = 222 := by linarith
        have hy_ge : -2 ≤ y := by nlinarith [sq_nonneg x]
        have hy_le : y ≤ 2 := by nlinarith [sq_nonneg x]
        interval_cases y <;> nlinarith
      · rw [zpow_add₀ (by norm_num), zpow_mul, zpow_one] at hpow_one
        have hm1_sq : (-1 : ℚ) ^ (2 : ℤ) = 1 := by norm_num
        rw [hm1_sq, one_zpow, one_mul] at hpow_one
        norm_num at hpow_one
    · have hη_neg : ((φR η : ℝˣ) : ℝ) = -(((φR ε : ℝˣ) : ℝ) ^ n) := by
        have hneg : ((φR (-(ε ^ n)) : ℝˣ) : ℝ) = -((φR (ε ^ n) : ℝˣ) : ℝ) := by
          change ((((-(ε ^ n) : (𝓞 (baseField 1217))ˣ) : 𝓞 (baseField 1217)) :
              baseField 1217) : ℂ).re =
            -((((((ε ^ n : (𝓞 (baseField 1217))ˣ) : 𝓞 (baseField 1217)) :
              baseField 1217) : ℂ).re))
          simp [Complex.neg_re]
        rw [hn, hneg, map_zpow, Units.val_zpow_eq_zpow_val]
      have hε_pos : 0 < ((φR ε : ℝˣ) : ℝ) := by
        change 0 < (((ε : 𝓞 (baseField 1217)) : baseField 1217) : ℂ).re
        linarith
      have hpow_pos : 0 < ((φR ε : ℝˣ) : ℝ) ^ n := zpow_pos hε_pos n
      linarith

/-- Class-number and unit-norm consequences for all ten rows of Table 1 (`Hcf-2p.tex` L99–119):
* for $p \in \{17, 73, 89, 97, 193\}$ ($e < 0$ after sign normalization at $p = 97$):
  $h(k) \equiv 2 \pmod 4$, $h^+(k) \equiv 4 \pmod 8$, and $N(\varepsilon_{2p}) = +1$;
* for $p \in \{41, 137, 313\}$ ($e > 0, e \equiv 7 \pmod 8$):
  $h(k) \equiv 4 \pmod 8$, $h^+(k) \equiv 4 \pmod 8$, and $N(\varepsilon_{2p}) = -1$;
* for $p = 113$ ($e = 11 > 0, e \equiv 3 \pmod 8$):
  $8 \mid h(k)$, $8 \mid h^+(k)$, and $N(\varepsilon_{2 \cdot 113}) = -1$;
* for $p = 257$ ($e = 35 > 0, e \equiv 3 \pmod 8$):
  $h(k) \equiv 4 \pmod 8$, $8 \mid h^+(k)$, and $N(\varepsilon_{2 \cdot 257}) = +1$. -/
theorem table1_classNumber_and_unit_consequences :
    let rowNeg (p : ℕ) : Prop :=
      ∃ hp : p.Prime, ∃ hp2 : p ≠ 2,
        NumberField.classNumber (baseField p) % 4 = 2 ∧
          Nat.card (NarrowClassGroup (baseField p)) % 8 = 4 ∧
          Algebra.norm ℚ ((fundamentalUnit2p p hp hp2 : 𝓞 (baseField p)) : baseField p) = 1
    let rowSeven (p : ℕ) : Prop :=
      ∃ hp : p.Prime, ∃ hp2 : p ≠ 2,
        NumberField.classNumber (baseField p) % 8 = 4 ∧
          Nat.card (NarrowClassGroup (baseField p)) % 8 = 4 ∧
          Algebra.norm ℚ ((fundamentalUnit2p p hp hp2 : 𝓞 (baseField p)) : baseField p) = -1
    rowNeg 17 ∧ rowNeg 73 ∧ rowNeg 89 ∧ rowNeg 97 ∧ rowNeg 193 ∧
      rowSeven 41 ∧ rowSeven 137 ∧ rowSeven 313 ∧
      (∃ hp : Nat.Prime 113, ∃ hp2 : (113 : ℕ) ≠ 2,
        8 ∣ NumberField.classNumber (baseField 113) ∧
          8 ∣ Nat.card (NarrowClassGroup (baseField 113)) ∧
          Algebra.norm ℚ
            ((fundamentalUnit2p 113 hp hp2 : 𝓞 (baseField 113)) : baseField 113) = -1) ∧
      (∃ hp : Nat.Prime 257, ∃ hp2 : (257 : ℕ) ≠ 2,
        NumberField.classNumber (baseField 257) % 8 = 4 ∧
          8 ∣ Nat.card (NarrowClassGroup (baseField 257)) ∧
          Algebra.norm ℚ
            ((fundamentalUnit2p 257 hp hp2 : 𝓞 (baseField 257)) : baseField 257) = 1) := by
  let mkNeg : ∀ {p : ℕ} {e f : ℤ}, p.Prime →
      (p % 8 = 1 ∧ (p : ℤ) = e ^ 2 - 2 * f ^ 2 ∧ e % 4 = 3 ∧ f % 4 = 2 ∧ 0 < f ∧ e < 0) →
      ∃ hp : p.Prime, ∃ hp2 : p ≠ 2,
        NumberField.classNumber (baseField p) % 4 = 2 ∧
          Nat.card (NarrowClassGroup (baseField p)) % 8 = 4 ∧
          Algebra.norm ℚ ((fundamentalUnit2p p hp hp2 : 𝓞 (baseField p)) : baseField p) = 1 :=
    fun {p e f} hp ⟨hp8, hef, he4, hf4, hf, he_neg⟩ => by
      have hp2 : p ≠ 2 := by omega
      obtain ⟨hmod2, hnorm1⟩ :=
        (proposition1_classNumber_and_unit_criteria hp hp8
          (isNormRep_iff.mpr ⟨hef, he4, hf4, hf⟩)).1.mpr he_neg
      have h2c := (card_narrowClassGroup_eq_two_mul_classNumber_iff hp hp2).mpr hnorm1
      exact ⟨hp, hp2, hmod2, by omega, hnorm1⟩
  let mkSeven : ∀ {p : ℕ} {e f : ℤ}, p.Prime →
      (p % 8 = 1 ∧ (p : ℤ) = e ^ 2 - 2 * f ^ 2 ∧ e % 4 = 3 ∧ f % 4 = 2 ∧
        0 < f ∧ 0 < e ∧ e % 8 = 7) →
      ∃ hp : p.Prime, ∃ hp2 : p ≠ 2,
        NumberField.classNumber (baseField p) % 8 = 4 ∧
          Nat.card (NarrowClassGroup (baseField p)) % 8 = 4 ∧
          Algebra.norm ℚ ((fundamentalUnit2p p hp hp2 : 𝓞 (baseField p)) : baseField p) = -1 :=
    fun {p e f} hp ⟨hp8, hef, he4, hf4, hf, he_pos, he7⟩ => by
      have hp2 : p ≠ 2 := by omega
      obtain ⟨hmod4, hnorm_m1⟩ :=
        (proposition1_classNumber_and_unit_criteria hp hp8
          (isNormRep_iff.mpr ⟨hef, he4, hf4, hf⟩)).2.1.mpr ⟨he_pos, he7⟩
      have heq := (card_narrowClassGroup_eq_classNumber_iff hp hp2).mpr hnorm_m1
      exact ⟨hp, hp2, hmod4, by omega, hnorm_m1⟩
  have h113 : ∃ hp : Nat.Prime 113, ∃ hp2 : (113 : ℕ) ≠ 2,
      8 ∣ NumberField.classNumber (baseField 113) ∧
        8 ∣ Nat.card (NarrowClassGroup (baseField 113)) ∧
        Algebra.norm ℚ
          ((fundamentalUnit2p 113 hp hp2 : 𝓞 (baseField 113)) : baseField 113) = -1 := by
    have hp113 : Nat.Prime 113 := by norm_num
    have hp2 : (113 : ℕ) ≠ 2 := by decide
    have hc4 : IsC4IntTriple 11 2 5 1 (-1) := isC4IntTriple_iff.mpr
      ⟨by norm_num, by norm_num, Int.odd_iff.mpr (by norm_num), Int.odd_iff.mpr (by norm_num),
        Int.odd_iff.mpr (by norm_num), by norm_num⟩
    have hh0 : NumberField.classNumber (baseField 113) % 8 = 0 :=
      (dyadicSign_eq_of_classNumber hp113 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hc4).2.1.mp (by norm_num)
    have h8n : 8 ∣ Nat.card (NarrowClassGroup (baseField 113)) :=
      (proposition1_classNumber_and_unit_criteria hp113 (by norm_num)
        ((isNormRep_iff (e := 11) (f := 2)).mpr (by norm_num))).2.2.2.mpr ⟨by norm_num, by norm_num⟩
    exact ⟨hp113, hp2, by omega, h8n,
      norm_fundamentalUnit2p_eq_neg_one_of_pell hp113 hp2 15 1 (by norm_num)⟩
  have h257 : ∃ hp : Nat.Prime 257, ∃ hp2 : (257 : ℕ) ≠ 2,
      NumberField.classNumber (baseField 257) % 8 = 4 ∧
        8 ∣ Nat.card (NarrowClassGroup (baseField 257)) ∧
        Algebra.norm ℚ
          ((fundamentalUnit2p 257 hp hp2 : 𝓞 (baseField 257)) : baseField 257) = 1 := by
    have hp257 : Nat.Prime 257 := by norm_num
    have hp2 : (257 : ℕ) ≠ 2 := by decide
    have hc4 : IsC4IntTriple 35 22 11 3 (-1) := isC4IntTriple_iff.mpr
      ⟨by norm_num, by norm_num, Int.odd_iff.mpr (by norm_num), Int.odd_iff.mpr (by norm_num),
        Int.odd_iff.mpr (by norm_num), by norm_num⟩
    have hh4 : NumberField.classNumber (baseField 257) % 8 = 4 :=
      (dyadicSign_eq_of_classNumber hp257 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hc4).2.2.1.mp (by norm_num)
    have h8n : 8 ∣ Nat.card (NarrowClassGroup (baseField 257)) :=
      (proposition1_classNumber_and_unit_criteria hp257 (by norm_num)
        ((isNormRep_iff (e := 35) (f := 22)).mpr (by norm_num))).2.2.2.mpr
        ⟨by norm_num, by norm_num⟩
    have hor := (eight_dvd_narrowClassNumber_iff_mod_eight_eq_orb hp257 hp2).mp h8n
    have hnorm1 : Algebra.norm ℚ
        ((fundamentalUnit2p 257 hp257 hp2 : 𝓞 (baseField 257)) : baseField 257) = 1 := by
      rcases hor with h0 | ⟨_, hn1⟩
      · omega
      · exact hn1
    exact ⟨hp257, hp2, hh4, h8n, hnorm1⟩
  exact ⟨mkNeg (e := -5) (f := 2) (by norm_num) (by norm_num),
    mkNeg (e := -9) (f := 2) (by norm_num) (by norm_num),
    mkNeg (e := -17) (f := 10) (by norm_num) (by norm_num),
    mkNeg (e := -13) (f := 6) (by norm_num) (by norm_num),
    mkNeg (e := -29) (f := 18) (by norm_num) (by norm_num),
    mkSeven (e := 7) (f := 2) (by norm_num) (by norm_num),
    mkSeven (e := 23) (f := 14) (by norm_num) (by norm_num),
    mkSeven (e := 31) (f := 18) (by norm_num) (by norm_num),
    h113, h257⟩

/-- Class-number and unit-norm consequences for all fifteen $8 \mid h^+(k)$ octic prime benchmarks
(covering all nine rows of Table 2 plus all six rows of Table 3 and all nine rows of Table 4):
* for all six totally real octic primes $p \in \{113, 1201, 1217, 1601, 1777, 2113\}$,
  $8 \mid h(k)$, $8 \mid h^+(k)$, `unitSign p = 1`, $N(\varepsilon_{2p}) = -1$ for
  $p \in \{113, 1201, 1601, 1777, 2113\}$, and $N(\varepsilon_{2 \cdot 1217}) = +1$;
* for all nine totally complex octic primes
  $p \in \{257, 337, 353, 577, 593, 881, 1153, 1249, 1553\}$,
  $h(k) \equiv 4 \pmod 8$, $8 \mid h^+(k)$, $N(\varepsilon_{2p}) = +1$, and `unitSign p = -1`. -/
theorem table2_table3_table4_classNumber_consequences :
    let rowReal (p : ℕ) (epsNorm : ℚ) : Prop :=
      ∃ hp : p.Prime, ∃ hp2 : p ≠ 2,
        8 ∣ NumberField.classNumber (baseField p) ∧
          8 ∣ Nat.card (NarrowClassGroup (baseField p)) ∧
          Algebra.norm ℚ ((fundamentalUnit2p p hp hp2 : 𝓞 (baseField p)) : baseField p) =
            epsNorm ∧
          unitSign p = 1
    let rowComplex (p : ℕ) : Prop :=
      ∃ hp : p.Prime, ∃ hp2 : p ≠ 2,
        NumberField.classNumber (baseField p) % 8 = 4 ∧
          8 ∣ Nat.card (NarrowClassGroup (baseField p)) ∧
          Algebra.norm ℚ ((fundamentalUnit2p p hp hp2 : 𝓞 (baseField p)) : baseField p) = 1 ∧
          unitSign p = -1
    (rowReal 113 (-1) ∧ rowReal 1201 (-1) ∧ rowReal 1217 1 ∧
        rowReal 1601 (-1) ∧ rowReal 1777 (-1) ∧ rowReal 2113 (-1)) ∧
      (rowComplex 257 ∧ rowComplex 337 ∧ rowComplex 353 ∧ rowComplex 577 ∧ rowComplex 593 ∧
        rowComplex 881 ∧ rowComplex 1153 ∧ rowComplex 1249 ∧ rowComplex 1553) := by
  let mkReal : ∀ {p : ℕ} {e f u r s : ℤ} {epsNorm : ℚ} (hp : p.Prime),
      (p % 8 = 1 ∧ (p : ℤ) = e ^ 2 - 2 * f ^ 2 ∧ e % 4 = 3 ∧ f % 4 = 2 ∧ 0 < f ∧
        0 < e ∧ e % 8 = 3 ∧ u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2 ∧
        0 < u ∧ u % 2 = 1 ∧ r % 2 = 1 ∧ s % 2 = 1 ∧ Int.gcd u (Int.gcd r s) = 1 ∧
        (u + r + s + f / 2) % 4 = 2) →
      (∀ hp2 : p ≠ 2,
        Algebra.norm ℚ ((fundamentalUnit2p p hp hp2 : 𝓞 (baseField p)) : baseField p) =
          epsNorm) →
      ∃ hp : p.Prime, ∃ hp2 : p ≠ 2,
        8 ∣ NumberField.classNumber (baseField p) ∧
          8 ∣ Nat.card (NarrowClassGroup (baseField p)) ∧
          Algebra.norm ℚ ((fundamentalUnit2p p hp hp2 : 𝓞 (baseField p)) : baseField p) =
            epsNorm ∧
          unitSign p = 1 :=
    fun {p e f u r s epsNorm} hp
        ⟨hp8, hef, he4, hf4, hf, he_pos, he8, hc4, hu, hu2, hr2, hs2, hprim, hm2⟩ heps => by
      have hp2 : p ≠ 2 := by omega
      have hc4_tr : IsC4IntTriple e f u r s := isC4IntTriple_iff.mpr
        ⟨hc4, hu, Int.odd_iff.mpr hu2, Int.odd_iff.mpr hr2, Int.odd_iff.mpr hs2, hprim⟩
      have hh0 : NumberField.classNumber (baseField p) % 8 = 0 :=
        (dyadicSign_eq_of_classNumber hp hp8 hef he_pos he8 hf4 hc4_tr).2.1.mp hm2
      have h8n : 8 ∣ Nat.card (NarrowClassGroup (baseField p)) :=
        (proposition1_classNumber_and_unit_criteria hp hp8
          (isNormRep_iff.mpr ⟨hef, he4, hf4, hf⟩)).2.2.2.mpr ⟨he_pos, he8⟩
      exact ⟨hp, hp2, by omega, h8n, heps hp2, unitSign_eq_one_iff.mpr hh0⟩
  let mkComplex : ∀ {p : ℕ} {e f u r s : ℤ}, p.Prime →
      (p % 8 = 1 ∧ (p : ℤ) = e ^ 2 - 2 * f ^ 2 ∧ e % 4 = 3 ∧ f % 4 = 2 ∧ 0 < f ∧
        0 < e ∧ e % 8 = 3 ∧ u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2 ∧
        0 < u ∧ u % 2 = 1 ∧ r % 2 = 1 ∧ s % 2 = 1 ∧ Int.gcd u (Int.gcd r s) = 1 ∧
        (u + r + s + f / 2) % 4 = 0) →
      ∃ hp : p.Prime, ∃ hp2 : p ≠ 2,
        NumberField.classNumber (baseField p) % 8 = 4 ∧
          8 ∣ Nat.card (NarrowClassGroup (baseField p)) ∧
          Algebra.norm ℚ ((fundamentalUnit2p p hp hp2 : 𝓞 (baseField p)) : baseField p) = 1 ∧
          unitSign p = -1 :=
    fun {p e f u r s} hp
        ⟨hp8, hef, he4, hf4, hf, he_pos, he8, hc4, hu, hu2, hr2, hs2, hprim, hm0⟩ => by
      have hp2 : p ≠ 2 := by omega
      have hc4_tr : IsC4IntTriple e f u r s := isC4IntTriple_iff.mpr
        ⟨hc4, hu, Int.odd_iff.mpr hu2, Int.odd_iff.mpr hr2, Int.odd_iff.mpr hs2, hprim⟩
      have hh4 : NumberField.classNumber (baseField p) % 8 = 4 :=
        (dyadicSign_eq_of_classNumber hp hp8 hef he_pos he8 hf4 hc4_tr).2.2.1.mp hm0
      have h8n : 8 ∣ Nat.card (NarrowClassGroup (baseField p)) :=
        (proposition1_classNumber_and_unit_criteria hp hp8
          (isNormRep_iff.mpr ⟨hef, he4, hf4, hf⟩)).2.2.2.mpr ⟨he_pos, he8⟩
      have hor := (eight_dvd_narrowClassNumber_iff_mod_eight_eq_orb hp hp2).mp h8n
      have hnorm1 :
          Algebra.norm ℚ ((fundamentalUnit2p p hp hp2 : 𝓞 (baseField p)) : baseField p) = 1 := by
        rcases hor with h0 | ⟨_, hn1⟩
        · omega
        · exact hn1
      exact ⟨hp, hp2, hh4, h8n, hnorm1, unitSign_eq_neg_one_iff.mpr (by omega)⟩
  exact ⟨⟨mkReal (e := 11) (f := 2) (u := 5) (r := 1) (s := -1) (epsNorm := -1)
        (by norm_num) (by norm_num) (fun hp2 =>
          norm_fundamentalUnit2p_eq_neg_one_of_pell (by norm_num) hp2 15 1 (by norm_num)),
      mkReal (e := 43) (f := 18) (u := 37) (r := 7) (s := -3) (epsNorm := -1)
        (by norm_num) (by norm_num) (fun hp2 =>
          norm_fundamentalUnit2p_eq_neg_one_of_pell (by norm_num) hp2 49 1 (by norm_num)),
      mkReal (e := 35) (f := 2) (u := 19) (r := 3) (s := -1) (epsNorm := 1)
        (by norm_num) (by norm_num) (fun _ => norm_fundamentalUnit2p_1217_eq_one (by norm_num)),
      mkReal (e := 67) (f := 38) (u := 7) (r := 1) (s := -1) (epsNorm := -1)
        (by norm_num) (by norm_num) (fun hp2 =>
          norm_fundamentalUnit2p_eq_neg_one_of_pell (by norm_num) hp2 1641 29 (by norm_num)),
      mkReal (e := 43) (f := 6) (u := 47) (r := 5) (s := 3) (epsNorm := -1)
        (by norm_num) (by norm_num) (fun hp2 =>
          norm_fundamentalUnit2p_eq_neg_one_of_pell (by norm_num) hp2 775 13 (by norm_num)),
      mkReal (e := 99) (f := 62) (u := 7) (r := 1) (s := -1) (epsNorm := -1)
        (by norm_num) (by norm_num) (fun hp2 =>
          norm_fundamentalUnit2p_eq_neg_one_of_pell (by norm_num) hp2 65 1 (by norm_num))⟩,
    ⟨mkComplex (e := 35) (f := 22) (u := 11) (r := 3) (s := -1) (by norm_num) (by norm_num),
      mkComplex (e := 27) (f := 14) (u := 5) (r := 1) (s := -1) (by norm_num) (by norm_num),
      mkComplex (e := 19) (f := 2) (u := 7) (r := 1) (s := -1) (by norm_num) (by norm_num),
      mkComplex (e := 35) (f := 18) (u := 13) (r := 3) (s := -1) (by norm_num) (by norm_num),
      mkComplex (e := 59) (f := 38) (u := 5) (r := 1) (s := -1) (by norm_num) (by norm_num),
      mkComplex (e := 43) (f := 22) (u := 23) (r := 5) (s := -3) (by norm_num) (by norm_num),
      mkComplex (e := 35) (f := 6) (u := 9) (r := 1) (s := -1) (by norm_num) (by norm_num),
      mkComplex (e := 51) (f := 26) (u := 7) (r := 1) (s := -1) (by norm_num) (by norm_num),
      mkComplex (e := 91) (f := 58) (u := 35) (r := 7) (s := -3) (by norm_num) (by norm_num)⟩⟩

end Papers.arxiv_2510_10295

end
