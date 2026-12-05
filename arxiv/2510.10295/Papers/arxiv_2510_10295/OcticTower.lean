module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Franz Lemmermeyer, "Octic Hilbert 2-class fields of Q(sqrt(2p))" ("Octic Hilbert 2-class fields
of real quadratic fields with discriminant 8p"), arXiv:2510.10295 (v1),
https://arxiv.org/abs/2510.10295. Original paper copyright (c) 2025 Franz Lemmermeyer, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2510_10295.CoherentFieldTower
import Mathlib.RingTheory.Ideal.NatInt
import TauCeti.Algebra.Squarefree
import TauCeti.FieldTheory.IntermediateField.ScalarTower
import TauCeti.NumberTheory.Multiquadratic.Prime.Discriminant.Ramification
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Ramification
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.IntegralSqrt
import TauCeti.NumberTheory.NumberField.Kummer.Ramification
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.RingTheory.DedekindDomain.Different.Derivative

/-!
# Quartic Unramifiedness, Signatures, and Octic Radicand Tower for $\mathbb{Q}(\sqrt{2p})$

This module continues `Papers.«arxiv-2510.10295».CoherentFieldTower` with:
* Finite-prime unramifiedness and the real/complex signature dichotomy of the genus field
  $k_{\mathrm{gen}}$ and the cyclic quartic extension $K = k(\sqrt{\alpha})$ over
  $k = \mathbb{Q}(\sqrt{2p})$ (Section 1).
* The raw octic radicand conjugates $\mu_0$, the `\eqref{EqC4}` relative-norm identities, the
  `(++--)` signature theorem when $u > 0$, and the coherent octic radical field
  $K_8 = k_{\mathrm{gen}}(\sqrt{\mu_0 \varepsilon})$ with its scalar-tower instances (Section 2).

## Main declarations

* `isUnramifiedIn_quadratic_of_sq_congr_four`,
  `isUnramifiedIn_genusField2p_over_baseField`,
  `isUnramifiedIn_quarticClassField_over_baseField`: finite-prime unramifiedness
  of $k_{\mathrm{gen}} / k$ and $K / k$.
* `isTotallyReal_quarticClassField_iff`,
  `isTotallyComplex_quarticClassField_iff`: real/complex dichotomy of $K$.
* `octicRawReal1`, `octicRawReal2`,
  `octicRawReal3`, `octicRawReal4`,
  `octicSignature_ppmm`, `octicField`: octic radicand conjugates,
  `(++--)` signature theorem, and octic field carrier.

## Source correspondence

* `Hcf-2p.tex`:
  - Section 1 (`\label{HC2}`, L92–97, L147–158, L241–261): quartic unramifiedness and
    real/complex signature characterization.
  - Section 2 (`\label{EqC4}`, L290–298, L379–395): `\eqref{EqC4}` norm identities, `(++--)`
    signature theorem, and octic radical tower.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_10295

open IntermediateField Polynomial NumberField IsDedekindDomain
open scoped NumberField


/-! ### Part 3: Unramifiedness of $k_{\mathrm{gen}} / k$ and $K / k$, and quartic signatures -/

/-- Kummer/different-ideal unramifiedness criterion for a quadratic extension $L = M(\gamma)$
with $\gamma^2 = \delta \in \mathcal{O}_M$: a nonzero ideal $\mathfrak{P} \subset \mathcal{O}_M$
is unramified in $\mathcal{O}_L$ if either $2\delta \notin \mathfrak{P}$, or
$\delta \notin \mathfrak{P}$ and $\delta \equiv x^2 \pmod{4\mathcal{O}_M}$ for some
$x \in \mathcal{O}_M$. -/
theorem isUnramifiedIn_quadratic_of_sq_congr_four
    {M L : Type*} [Field M] [NumberField M] [Field L] [NumberField L] [Algebra M L]
    {γ : L} (hgen : IntermediateField.adjoin M {γ} = ⊤)
    {δ : 𝓞 M} (hγsq : γ ^ 2 = algebraMap (𝓞 M) L δ)
    {𝔓 : Ideal (𝓞 M)}
    (hcase : (2 : 𝓞 M) * δ ∉ 𝔓 ∨ ∃ x q : 𝓞 M, x ^ 2 - δ = 4 * q ∧ δ ∉ 𝔓) :
    Algebra.IsUnramifiedIn (𝓞 L) 𝔓 := by
  have hγ_int_M : IsIntegral (𝓞 M) γ := IsIntegral.of_pow two_pos (hγsq ▸ isIntegral_algebraMap)
  let γO : 𝓞 L := ⟨γ, isIntegral_trans (R := ℤ) _ hγ_int_M⟩
  have hγO_coe : (γO : L) = γ := rfl
  have hγO_sq : γO ^ 2 = algebraMap (𝓞 M) (𝓞 L) δ := by
    ext; change γ ^ 2 = algebraMap M L (δ : M)
    simpa [IsScalarTower.algebraMap_apply (𝓞 M) M L] using hγsq
  rcases hcase with hodd | ⟨x, q, hcongr, hδ_notMem⟩
  · refine TauCeti.NumberField.isUnramifiedIn_of_pow_eq (α := γO) (n := 2) (a := δ) ?_ hγO_sq ?_
    · simpa [hγO_coe] using hgen
    · simpa using hodd
  · have hnum_sq : ((algebraMap (𝓞 M) L x + γ) / 2) ^ 2 -
        algebraMap (𝓞 M) L x * ((algebraMap (𝓞 M) L x + γ) / 2) +
        algebraMap (𝓞 M) L q = 0 := by
      have hcongrL : (algebraMap (𝓞 M) L x) ^ 2 - algebraMap (𝓞 M) L δ =
          4 * algebraMap (𝓞 M) L q := by
        simpa [map_sub, map_pow, map_mul, map_ofNat] using congrArg (algebraMap (𝓞 M) L) hcongr
      calc ((algebraMap (𝓞 M) L x + γ) / 2) ^ 2 -
            algebraMap (𝓞 M) L x * ((algebraMap (𝓞 M) L x + γ) / 2) + algebraMap (𝓞 M) L q
          = (γ ^ 2 - (algebraMap (𝓞 M) L x) ^ 2 + 4 * algebraMap (𝓞 M) L q) / 4 := by ring
        _ = 0 := by rw [hγsq, ← hcongrL]; ring
    let pZ : (𝓞 M)[X] := X ^ 2 - C x * X + C q
    have hpZ_monic : pZ.Monic := by dsimp [pZ]; monicity!
    have hθ_int_M : IsIntegral (𝓞 M) ((algebraMap (𝓞 M) L x + γ) / 2) :=
      ⟨pZ, hpZ_monic, by
        simpa [pZ, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C] using hnum_sq⟩
    let θO : 𝓞 L := ⟨(algebraMap (𝓞 M) L x + γ) / 2, isIntegral_trans (R := ℤ) _ hθ_int_M⟩
    have hθ_gen : Algebra.adjoin M {algebraMap (𝓞 L) L θO} = ⊤ := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic _)]
      have htop_eq : IntermediateField.adjoin M {algebraMap (𝓞 L) L θO} = ⊤ := by
        rw [eq_top_iff, ← hgen, IntermediateField.adjoin_simple_le_iff]
        have hγ_eq : γ = 2 * (algebraMap (𝓞 L) L θO) - algebraMap M L (x : M) := by
          change γ = 2 * ((algebraMap (𝓞 M) L x + γ) / 2) - algebraMap (𝓞 M) L x; ring
        rw [hγ_eq]
        exact sub_mem (mul_mem (IntermediateField.natCast_mem _ 2)
          (IntermediateField.mem_adjoin_simple_self M _))
          (IntermediateField.algebraMap_mem _ _)
      exact congrArg IntermediateField.toSubalgebra htop_eq
    have hθO_coe : algebraMap (𝓞 L) L θO = (algebraMap (𝓞 M) L x + γ) / 2 := rfl
    have hγO_map : algebraMap (𝓞 L) L γO = γ := rfl
    have hpθ : aeval θO pZ = 0 := by
      apply FaithfulSMul.algebraMap_injective (𝓞 L) L
      rw [map_zero]
      have hmap : algebraMap (𝓞 L) L (aeval θO pZ) =
          ((algebraMap (𝓞 M) L x + γ) / 2) ^ 2 -
            algebraMap (𝓞 M) L x * ((algebraMap (𝓞 M) L x + γ) / 2) +
            algebraMap (𝓞 M) L q := by
        simp only [pZ, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
          ← IsScalarTower.algebraMap_apply (𝓞 M) (𝓞 L) L, hθO_coe]
      rw [hmap, hnum_sq]
    have hder_mem := TauCeti.aeval_derivative_mem_differentIdeal_of_aeval_eq_zero
      (A := 𝓞 M) (K := M) (L := L) (B := 𝓞 L) hθ_gen hpθ
    have hder_eq : aeval θO (derivative pZ) = γO := by
      apply FaithfulSMul.algebraMap_injective (𝓞 L) L
      have h1 : derivative pZ = 2 * X - C x := by
        dsimp [pZ]; simp [derivative_add, derivative_sub, derivative_mul]; ring
      rw [h1]
      simp only [map_sub, map_mul, map_ofNat, aeval_X, aeval_C,
        ← IsScalarTower.algebraMap_apply (𝓞 M) (𝓞 L) L, hθO_coe, hγO_map]
      ring
    rw [hder_eq] at hder_mem
    have hδ_mem : algebraMap (𝓞 M) (𝓞 L) δ ∈ differentIdeal (𝓞 M) (𝓞 L) := by
      rw [← hγO_sq, sq]; exact Ideal.mul_mem_left _ γO hder_mem
    intro Q _ _
    by_contra hQ
    have hmem := Ideal.le_of_dvd (dvd_differentIdeal_iff.mpr hQ) hδ_mem
    exact hδ_notMem ((Ideal.mem_of_liesOver Q 𝔓 _).mpr hmem)

/-- Transitivity of `Algebra.IsUnramifiedIn` along a tower of number fields $F \to M \to L$. -/
theorem isUnramifiedIn_tower {F M L : Type*} [Field F] [Field M] [Field L]
    [Algebra F M] [Algebra M L] [Algebra F L] [IsScalarTower F M L]
    {𝔭 : Ideal (𝓞 F)}
    (hFM : Algebra.IsUnramifiedIn (𝓞 M) 𝔭)
    (hML : ∀ (𝔓 : Ideal (𝓞 M)) [𝔓.IsPrime], 𝔓.LiesOver 𝔭 → Algebra.IsUnramifiedIn (𝓞 L) 𝔓) :
    Algebra.IsUnramifiedIn (𝓞 L) 𝔭 := by
  intro Q _ hQ𝔭
  let 𝔓 : Ideal (𝓞 M) := Q.under (𝓞 M)
  have hQ𝔓 : Q.LiesOver 𝔓 := ⟨rfl⟩
  have h𝔓𝔭 : 𝔓.LiesOver 𝔭 := ⟨by
    change 𝔭 = Ideal.comap (algebraMap (𝓞 F) (𝓞 M)) (Ideal.comap (algebraMap (𝓞 M) (𝓞 L)) Q)
    rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq (𝓞 F) (𝓞 M) (𝓞 L)]
    exact hQ𝔭.over⟩
  have _ : Algebra.IsUnramifiedAt (𝓞 F) 𝔓 := hFM 𝔓 inferInstance h𝔓𝔭
  have _ : Algebra.IsUnramifiedAt (𝓞 M) Q := (hML 𝔓 h𝔓𝔭) Q inferInstance hQ𝔓
  exact Algebra.IsUnramifiedAt.comp (R := 𝓞 F) 𝔓 Q

/-- `baseField p` is a `NumberField` for any odd prime $p$. -/
theorem numberField_baseField {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    NumberField (baseField p) where
  to_finiteDimensional := .of_finrank_pos (by rw [finrank_baseField hp hp2]; decide)

/-- `genusField2p p` is a `NumberField` for any odd prime $p$. -/
theorem numberField_genusField2p {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    NumberField (genusField2p p) where
  to_finiteDimensional := .of_finrank_pos (by rw [finrank_genusField2p hp hp2]; decide)

/-- `quarticClassField p e f` is a `NumberField` for any odd prime $p = e^2 - 2f^2$. -/
theorem numberField_quarticClassField {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) :
    NumberField (quarticClassField p e f) where
  to_finiteDimensional := .of_finrank_pos (by rw [finrank_quarticClassField hp hp2 hef]; decide)

noncomputable instance instAlgebraBaseGenusField2p (p : ℕ) :
    Algebra (baseField p) (genusField2p p) :=
  (IntermediateField.inclusion (baseField_le_genusField2p p)).toRingHom.toAlgebra

noncomputable instance instAlgebraBaseQuarticClassField (p : ℕ) (e f : ℤ) :
    Algebra (baseField p) (quarticClassField p e f) :=
  (IntermediateField.inclusion (baseField_le_quarticClassField p e f)).toRingHom.toAlgebra

/-- Helper: $\alpha = e + f\sqrt{2} > 0$ and $\alpha' = e - f\sqrt{2} > 0$ when $p = e^2 - 2f^2$
is prime and $e > 0$. -/
theorem alphaReal_pos_of_pos {p : ℕ} (hp : p.Prime) {e f : ℤ}
    (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e) :
    0 < alphaReal e f ∧ 0 < alphaConjReal e f ∧ alphaReal e f * alphaConjReal e f = p := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have heR : (0 : ℝ) < e := by exact_mod_cast he_pos
  have hefR : (p : ℝ) = (e : ℝ) ^ 2 - 2 * (f : ℝ) ^ 2 := by exact_mod_cast hef
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmul : alphaReal e f * alphaConjReal e f = p := by
    rw [alphaReal_def, alphaConjReal_def]; linear_combination -hefR - (f : ℝ) ^ 2 * h2
  have hsum : alphaReal e f + alphaConjReal e f = 2 * e := by
    rw [alphaReal_def, alphaConjReal_def]; ring
  exact ⟨by nlinarith, by nlinarith, hmul⟩

/-- Helper: $\alpha = e + f\sqrt{2} < 0$ and $\alpha' = e - f\sqrt{2} < 0$ when $p = e^2 - 2f^2$
is prime and $e < 0$. -/
theorem alphaReal_neg_of_neg {p : ℕ} (hp : p.Prime) {e f : ℤ}
    (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_neg : e < 0) :
    alphaReal e f < 0 ∧ alphaConjReal e f < 0 ∧ (-alphaReal e f) * (-alphaConjReal e f) = p := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have heR : (e : ℝ) < 0 := by exact_mod_cast he_neg
  have hefR : (p : ℝ) = (e : ℝ) ^ 2 - 2 * (f : ℝ) ^ 2 := by exact_mod_cast hef
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmul : alphaReal e f * alphaConjReal e f = p := by
    rw [alphaReal_def, alphaConjReal_def]; linear_combination -hefR - (f : ℝ) ^ 2 * h2
  have hsum : alphaReal e f + alphaConjReal e f = 2 * e := by
    rw [alphaReal_def, alphaConjReal_def]; ring
  exact ⟨by nlinarith, by nlinarith, by linarith⟩

/-- For a prime $p \equiv 1 \pmod 4$, the genus field $k_{\mathrm{gen}} = \mathbb{Q}(\sqrt{2},
\sqrt{p})$ is unramified at all finite primes over $k = \mathbb{Q}(\sqrt{2p})$. -/
theorem isUnramifiedIn_genusField2p_over_baseField {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (𝔭 : Ideal (𝓞 (baseField p))) [𝔭.IsPrime] :
    Algebra.IsUnramifiedIn (𝓞 (genusField2p p)) 𝔭 := by
  have hp2 : p ≠ 2 := by omega
  have _ : NumberField (baseField p) := numberField_baseField hp hp2
  have _ : NumberField (genusField2p p) := numberField_genusField2p hp hp2
  have _ : IsScalarTower ℚ (baseField p) (genusField2p p) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let D : Fin 2 → ℤ := ![8, (p : ℤ)]
  let root : Fin 2 → genusField2p p :=
    ![⟨sqrtTwoC, by rw [genusField2p_def]; exact subset_adjoin ℚ _ (by simp)⟩,
      ⟨sqrtPrimeC p, by rw [genusField2p_def]; exact subset_adjoin ℚ _ (by simp)⟩]
  have hodd_p : Odd p := hp.odd_of_ne_two hp2
  have hp_oddp : TauCeti.Multiquadratic.oddPrimeDiscriminant p = (p : ℤ) :=
    TauCeti.Multiquadratic.oddPrimeDiscriminant_of_mod_four_eq_one hp4
  have hD : ∀ i, TauCeti.Multiquadratic.IsPrimeDiscriminant (D i) := by
    intro i; fin_cases i
    · exact TauCeti.Multiquadratic.isPrimeDiscriminant_eight
    · dsimp [D]; rw [← hp_oddp]
      exact TauCeti.Multiquadratic.isPrimeDiscriminant_oddPrimeDiscriminant hp hodd_p
  have hinj : Function.Injective D := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [D] at hij ⊢ <;> omega
  have heven : ∀ i j, TauCeti.Multiquadratic.IsEvenPrimeDiscriminant (D i) →
      TauCeti.Multiquadratic.IsEvenPrimeDiscriminant (D j) → D i = D j := by
    intro i j hi hj
    have hnot : ¬ TauCeti.Multiquadratic.IsEvenPrimeDiscriminant (p : ℤ) := by
      rw [← hp_oddp]
      exact TauCeti.Multiquadratic.not_isEvenPrimeDiscriminant_oddPrimeDiscriminant hodd_p
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hnot hj).elim
    · exact (hnot hi).elim
    · rfl
  have hroot : ∀ i, (root i) ^ 2 = algebraMap ℚ (genusField2p p)
      (((TauCeti.Multiquadratic.primeDiscriminantRadicand (D i) : ℤ) : ℚ)) := by
    intro i; fin_cases i
    · apply Subtype.ext
      have hrad0 : TauCeti.Multiquadratic.primeDiscriminantRadicand (D 0) = 2 :=
        TauCeti.Multiquadratic.primeDiscriminantRadicand_eight
      change sqrtTwoC ^ 2 = ((TauCeti.Multiquadratic.primeDiscriminantRadicand (D 0) : ℤ) : ℂ)
      rw [sqrtTwoC_sq, hrad0]; norm_num
    · apply Subtype.ext
      have hrad1 : TauCeti.Multiquadratic.primeDiscriminantRadicand (D 1) = (p : ℤ) := by
        change TauCeti.Multiquadratic.primeDiscriminantRadicand (p : ℤ) = (p : ℤ)
        rw [← hp_oddp, TauCeti.Multiquadratic.primeDiscriminantRadicand_oddPrimeDiscriminant hodd_p]
      change (sqrtPrimeC p) ^ 2 = ((TauCeti.Multiquadratic.primeDiscriminantRadicand (D 1) : ℤ) : ℂ)
      rw [sqrtPrimeC_sq, hrad1]; norm_cast
  have htop : IntermediateField.adjoin ℚ (Set.range root) = ⊤ := by
    apply eq_top_iff.mpr; intro y _
    have hyC : y.1 ∈ IntermediateField.adjoin ℚ {sqrtTwoC, sqrtPrimeC p} := by
      rw [← genusField2p_def]; exact y.2
    have hmap : (IntermediateField.adjoin ℚ (Set.range root)).map (genusField2p p).val =
        IntermediateField.adjoin ℚ {sqrtTwoC, sqrtPrimeC p} := by
      rw [IntermediateField.adjoin_map]; congr 1; ext w
      simp [root]; tauto
    have hyM : y.1 ∈ (IntermediateField.adjoin ℚ (Set.range root)).map (genusField2p p).val :=
      hmap.symm ▸ hyC
    rw [IntermediateField.mem_map] at hyM
    obtain ⟨w, hw, hwy⟩ := hyM
    exact (Subtype.ext hwy : w = y) ▸ hw
  let zB : baseField p := ⟨sqrtTwoPrimeC p, by rw [baseField_def]; exact mem_adjoin_simple_self ℚ _⟩
  have hzB_sq : zB ^ 2 = algebraMap ℤ (baseField p) (2 * (p : ℤ)) := by
    apply Subtype.ext; change (sqrtTwoPrimeC p) ^ 2 = _; rw [sqrtTwoPrimeC_sq]; push_cast; rfl
  let θB : 𝓞 (baseField p) := NumberField.integralSqrt hzB_sq
  have hsf : Squarefree (2 * (p : ℤ)) := by
    have h2 : Prime (2 : ℤ) := Int.prime_two
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hndvd : ¬ (2 : ℤ) ∣ (p : ℤ) := fun hdvd =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
        (Int.natCast_dvd_natCast.mp hdvd)).symm
    exact squarefree_mul_iff.mpr
      ⟨(h2.coprime_iff_not_dvd.mpr hndvd).isRelPrime, h2.squarefree, hpZ.squarefree⟩
  have hnsq : ¬ IsSquare (((2 * (p : ℤ) : ℤ) : ℚ)) :=
    not_isSquare_intCast_of_squarefree_of_ne_one hsf (by omega)
  have hminB : minpoly ℤ θB = X ^ 2 - C (2 * (p : ℤ)) :=
    NumberField.minpoly_integralSqrt hzB_sq hnsq
  have hgenB : Algebra.adjoin ℚ {(θB : baseField p)} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic _)]
    have htopB : IntermediateField.adjoin ℚ {(θB : baseField p)} = ⊤ := by
      apply eq_top_iff.mpr; intro y _
      have hyC : y.1 ∈ IntermediateField.adjoin ℚ {sqrtTwoPrimeC p} := by
        rw [← baseField_def]; exact y.2
      have hmap : (IntermediateField.adjoin ℚ {(θB : baseField p)}).map (baseField p).val =
          IntermediateField.adjoin ℚ {sqrtTwoPrimeC p} := by
        rw [IntermediateField.adjoin_map, Set.image_singleton]
        have hval : (baseField p).val (θB : baseField p) = sqrtTwoPrimeC p := by
          change (algebraMap (𝓞 (baseField p)) (baseField p) θB : ℂ) = sqrtTwoPrimeC p
          rw [NumberField.algebraMap_integralSqrt]
        rw [hval]
      have hyM : y.1 ∈ (IntermediateField.adjoin ℚ {(θB : baseField p)}).map (baseField p).val :=
        hmap.symm ▸ hyC
      rw [IntermediateField.mem_map] at hyM
      obtain ⟨w, hw, hwy⟩ := hyM
      exact (Subtype.ext hwy : w = y) ▸ hw
    exact congrArg IntermediateField.toSubalgebra htopB
  classical
  have hunder : (Ideal.under ℤ 𝔭).IsPrime := inferInstance
  rcases Ideal.isPrime_int_iff.mp hunder with hbot | ⟨q, hq, hspan⟩
  · have h𝔭 : 𝔭 = ⊥ := by
      by_contra hne
      exact Ideal.IsIntegral.under_ne_bot (R := ℤ) hne hbot
    subst h𝔭
    exact Algebra.isUnramifiedIn_bot
  · have hlies : 𝔭.LiesOver (Ideal.span {(q : ℤ)}) := ⟨hspan.symm⟩
    refine TauCeti.RamificationInertia.isUnramifiedIn_of_forall_ramificationIdx_le (R := ℤ) 𝔭 ?_
    intro Q _ hQ𝔭
    have _ : Q.LiesOver 𝔭 := hQ𝔭
    have hQq : Q.LiesOver (Ideal.span {(q : ℤ)}) := Ideal.LiesOver.trans Q 𝔭 _
    by_cases hex : ∃ i, q = TauCeti.Multiquadratic.primeDiscriminantPrime (D i)
    · obtain ⟨i, rfl⟩ := hex
      have hQ2 : Q.ramificationIdx ℤ = 2 :=
        TauCeti.Multiquadratic.ramificationIdx_eq_two_of_liesOver_primeDiscriminantPrime
          D root hD hinj heven hroot htop i Q
      have hdvd : ((TauCeti.Multiquadratic.primeDiscriminantPrime (D i) : ℕ) : ℤ) ∣
          TauCeti.Multiquadratic.fundamentalDiscriminant (2 * (p : ℤ)) := by
        have hfd : TauCeti.Multiquadratic.fundamentalDiscriminant (2 * (p : ℤ)) = 8 * (p : ℤ) := by
          rw [TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one (by omega)]; ring
        rw [hfd]; fin_cases i
        · have hp0 : TauCeti.Multiquadratic.primeDiscriminantPrime (D 0) = 2 :=
            TauCeti.Multiquadratic.primeDiscriminantPrime_of_isEvenPrimeDiscriminant
              TauCeti.Multiquadratic.isEvenPrimeDiscriminant_eight
          dsimp; rw [hp0]; exact ⟨4 * (p : ℤ), by ring⟩
        · have hp1 : TauCeti.Multiquadratic.primeDiscriminantPrime (D 1) = p := by
            change TauCeti.Multiquadratic.primeDiscriminantPrime (p : ℤ) = p
            rw [← hp_oddp,
              TauCeti.Multiquadratic.primeDiscriminantPrime_oddPrimeDiscriminant hodd_p]
          dsimp; rw [hp1]; exact ⟨8, by ring⟩
      have h𝔭2 : 𝔭.ramificationIdx ℤ = 2 :=
        TauCeti.Multiquadratic.ramificationIdx_eq_two_of_dvd_fundamentalDiscriminant
          hminB hgenB hsf hdvd
      omega
    · simp only [not_exists] at hex
      rw [(TauCeti.Multiquadratic.isUnramifiedIn_of_forall_ne_primeDiscriminantPrime
        D root hD hroot htop hq hex).ramificationIdx_eq_one hQq]
      exact 𝔭.ramificationIdx_pos ℤ

private lemma isCoprime_two_mul_f_and_p {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) :
    IsCoprime (2 * f) (p : ℤ) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnot_dvd : ¬ (p : ℤ) ∣ 2 * f := by
    intro hdvd
    rcases hpZ.dvd_or_dvd hdvd with h2 | hf_dvd
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (Int.natCast_dvd_natCast.mp h2))
    · obtain ⟨k, hk⟩ := hf_dvd
      have hp_dvd_e2 : (p : ℤ) ∣ e ^ 2 :=
        ⟨1 + 2 * p * k ^ 2, by
          have hef' : (p : ℤ) = e ^ 2 - 2 * (p * k) ^ 2 := by rw [← hk]; exact hef
          linear_combination -hef'⟩
      obtain ⟨m, hm⟩ := hpZ.dvd_of_dvd_pow hp_dvd_e2
      have h1 : (p : ℤ) * (m ^ 2 - 2 * k ^ 2) = 1 := by
        apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero)
        calc (p : ℤ) * ((p : ℤ) * (m ^ 2 - 2 * k ^ 2))
            = e ^ 2 - 2 * f ^ 2 := by rw [hm, hk]; ring
          _ = (p : ℤ) * 1 := by rw [← hef]; ring
      exact hpZ.not_isUnit (IsUnit.of_mul_eq_one (m ^ 2 - 2 * k ^ 2) h1)
  exact (hpZ.coprime_iff_not_dvd.mpr hnot_dvd).symm

private lemma isUnramifiedIn_of_algEquiv_tower {k E₁ E₂ : Type*} [Field k]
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

/-- For $p = e^2 - 2f^2 \equiv 1 \pmod 8$ with $e \equiv 3 \pmod 4$ and $f \equiv 2 \pmod 4$,
the quadratic extension $K = k_{\mathrm{gen}}(\sqrt{\alpha}) / k_{\mathrm{gen}}$ is unramified at
all finite primes of $\mathcal{O}_{k_{\mathrm{gen}}}$. -/
theorem isUnramifiedIn_quarticClassField_over_genusField2p {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1) {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2)
    (he4 : e % 4 = 3) (hf4 : f % 4 = 2)
    (𝔓 : Ideal (𝓞 (genusField2p p))) [𝔓.IsPrime] :
    Algebra.IsUnramifiedIn
      (𝓞 (IntermediateField.extendScalars
        (genusField2p_le_quarticClassField p (e := e) (f_ne_zero_of_pell hp hef)))) 𝔓 := by
  have hp2 : p ≠ 2 := by omega
  have hf : f ≠ 0 := f_ne_zero_of_pell hp hef
  have _ : NumberField (genusField2p p) := numberField_genusField2p hp hp2
  have _ : NumberField (quarticClassField p e f) := numberField_quarticClassField hp hp2 hef
  let M := genusField2p p
  let L := IntermediateField.extendScalars (genusField2p_le_quarticClassField p (e := e) hf)
  let eQL : quarticClassField p e f ≃ₐ[ℚ] L :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  have _ : NumberField L := { to_finiteDimensional := Module.Finite.equiv eQL.toLinearEquiv }
  have hAlg : ∀ x : M, (algebraMap M L x : ℂ) = (x : ℂ) := fun _ => rfl
  let sq2M : M := ⟨sqrtTwoC, by
    change sqrtTwoC ∈ genusField2p p
    rw [genusField2p_def]; exact subset_adjoin ℚ _ (by simp)⟩
  have hsq2M_sq : sq2M ^ 2 = algebraMap ℤ M 2 := by
    apply Subtype.ext; change sqrtTwoC ^ 2 = 2; exact sqrtTwoC_sq
  let w2 : 𝓞 M := NumberField.integralSqrt hsq2M_sq
  have hw2_coe : algebraMap (𝓞 M) M w2 = sq2M := NumberField.algebraMap_integralSqrt hsq2M_sq
  have hw2_sq : w2 ^ 2 = 2 := by
    simpa only [map_ofNat] using NumberField.integralSqrt_sq hsq2M_sq
  let αO : 𝓞 M := (e : 𝓞 M) + (f : 𝓞 M) * w2
  let α'O : 𝓞 M := (e : 𝓞 M) - (f : 𝓞 M) * w2
  have hαO_map : (algebraMap (𝓞 M) M αO : ℂ) = (e : ℂ) + (f : ℂ) * sqrtTwoC := by
    simp only [αO, map_add, map_mul, map_intCast, hw2_coe]
    rfl
  have hα'O_map : (algebraMap (𝓞 M) M α'O : ℂ) = (e : ℂ) - (f : ℂ) * sqrtTwoC := by
    simp only [α'O, map_sub, map_mul, map_intCast, hw2_coe]
    rfl
  have hnormO : αO * α'O = (p : 𝓞 M) := by
    apply FaithfulSMul.algebraMap_injective (𝓞 M) M
    apply Subtype.ext
    change (algebraMap (𝓞 M) M (αO * α'O) : ℂ) = (algebraMap (𝓞 M) M (p : 𝓞 M) : ℂ)
    rw [map_mul, map_natCast]
    change (algebraMap (𝓞 M) M αO : ℂ) * (algebraMap (𝓞 M) M α'O : ℂ) = (p : ℂ)
    rw [hαO_map, hα'O_map]
    have hefC : (p : ℂ) = (e : ℂ) ^ 2 - 2 * (f : ℂ) ^ 2 := by exact_mod_cast hef
    linear_combination -hefC - (f : ℂ) ^ 2 * sqrtTwoC_sq
  let γ1 : L := ⟨sqrtAlphaC e f, by
    change sqrtAlphaC e f ∈ quarticClassField p e f
    rw [quarticClassField_def]; exact subset_adjoin ℚ _ (by simp)⟩
  let γ2 : L := ⟨sqrtAlphaConjC e f, by
    have hα' : sqrtAlphaConjC e f ∈ alphaConjSubfield e f := by
      rw [alphaConjSubfield_def]; exact subset_adjoin ℚ _ (by simp)
    exact alphaConjSubfield_le_quarticClassField hef hf hα'⟩
  have hγ1_sq : γ1 ^ 2 = algebraMap (𝓞 M) L αO := by
    apply Subtype.ext
    rw [IsScalarTower.algebraMap_apply (𝓞 M) M L, hAlg]
    change (sqrtAlphaC e f) ^ 2 = (algebraMap (𝓞 M) M αO : ℂ)
    rw [sqrtAlphaC_sq, alphaC_eq, hαO_map]
  have hγ2_sq : γ2 ^ 2 = algebraMap (𝓞 M) L α'O := by
    apply Subtype.ext
    rw [IsScalarTower.algebraMap_apply (𝓞 M) M L, hAlg]
    change (sqrtAlphaConjC e f) ^ 2 = (algebraMap (𝓞 M) M α'O : ℂ)
    rw [sqrtAlphaConjC_sq, alphaConjC_eq, hα'O_map]
  let sqpM : M := ⟨sqrtPrimeC p, by
    change sqrtPrimeC p ∈ genusField2p p
    rw [genusField2p_def]; exact subset_adjoin ℚ _ (by simp)⟩
  have hγ1_gen : IntermediateField.adjoin M {γ1} = ⊤ := by
    apply eq_top_iff.mpr; intro y _
    set N := ((IntermediateField.adjoin M {γ1}).restrictScalars ℚ).map (L.val.restrictScalars ℚ)
    have hLN : quarticClassField p e f ≤ N := by
      rw [quarticClassField_eq_adjoin_genus p hf, adjoin_le_iff]
      rintro z (rfl | rfl | rfl) <;>
        rw [SetLike.mem_coe, IntermediateField.mem_map]
      · exact ⟨algebraMap M L sq2M,
          IntermediateField.algebraMap_mem (IntermediateField.adjoin M {γ1}) sq2M, hAlg sq2M⟩
      · exact ⟨algebraMap M L sqpM,
          IntermediateField.algebraMap_mem (IntermediateField.adjoin M {γ1}) sqpM, hAlg sqpM⟩
      · exact ⟨γ1, mem_adjoin_simple_self M γ1, rfl⟩
    have hyN : y.1 ∈ N := hLN y.2
    rw [IntermediateField.mem_map] at hyN
    obtain ⟨w, hw, hwy⟩ := hyN
    exact (Subtype.ext hwy : w = y) ▸ hw
  have hγ2_gen : IntermediateField.adjoin M {γ2} = ⊤ := by
    apply eq_top_iff.mpr; intro y _
    let pmSqpM : M := if 0 ≤ e then sqpM else -sqpM
    have hprod : γ1 * γ2 = algebraMap M L pmSqpM := by
      apply Subtype.ext
      change sqrtAlphaC e f * sqrtAlphaConjC e f = (algebraMap M L pmSqpM : ℂ)
      rw [hAlg pmSqpM]
      have hpm : (pmSqpM : ℂ) = if 0 ≤ e then sqrtPrimeC p else -sqrtPrimeC p := by
        dsimp [pmSqpM]; split_ifs <;> rfl
      rw [hpm]
      have hp_pos : 0 < p := hp.pos
      by_cases he : 0 ≤ e
      · have he_pos : 0 < e := lt_of_le_of_ne he (by
          rintro rfl; have : (0 : ℤ) < p := by exact_mod_cast hp_pos
          nlinarith [sq_nonneg f])
        obtain ⟨ha1, ha2, hmul⟩ := alphaReal_pos_of_pos hp hef he_pos
        rw [ite_eq_left he, sqrtAlphaC_def, sqrtAlphaConjC_def, cSqrtReal_of_nonneg ha1.le,
          cSqrtReal_of_nonneg ha2.le, sqrtPrimeC_def, ← Complex.ofReal_mul, ← Real.sqrt_mul ha1.le,
          hmul]
      · have he_neg : e < 0 := lt_of_not_ge he
        obtain ⟨ha1, ha2, hmul⟩ := alphaReal_neg_of_neg hp hef he_neg
        rw [ite_eq_right he, sqrtAlphaC_def, sqrtAlphaConjC_def, cSqrtReal_of_neg ha1,
          cSqrtReal_of_neg ha2, sqrtPrimeC_def]
        calc (Complex.I * ((Real.sqrt (-alphaReal e f) : ℝ) : ℂ)) *
              (Complex.I * ((Real.sqrt (-alphaConjReal e f) : ℝ) : ℂ))
            = (Complex.I ^ 2) * (((Real.sqrt (-alphaReal e f) *
                Real.sqrt (-alphaConjReal e f) : ℝ)) : ℂ) := by push_cast; ring
          _ = -(((Real.sqrt ((-alphaReal e f) * (-alphaConjReal e f)) : ℝ)) : ℂ) := by
              rw [Complex.I_sq, ← Real.sqrt_mul (by linarith)]; ring
          _ = -((Real.sqrt p : ℝ) : ℂ) := by rw [hmul]
    have hγ2_ne : γ2 ≠ 0 := fun h0 => by
      have h0' := congrArg Subtype.val (h0 ▸ hprod : γ1 * 0 = _)
      rw [mul_zero, hAlg pmSqpM] at h0'
      change (0 : ℂ) = (pmSqpM : ℂ) at h0'
      dsimp [pmSqpM] at h0'
      split_ifs at h0'
      · exact sqrtPrimeC_ne_zero hp.pos (by simpa [sqpM] using h0'.symm)
      · exact sqrtPrimeC_ne_zero hp.pos (neg_eq_zero.mp (by simpa [sqpM] using h0'.symm))
    have hγ1_mem : γ1 ∈ IntermediateField.adjoin M {γ2} := by
      have hdiv := div_mem
        (IntermediateField.algebraMap_mem (IntermediateField.adjoin M {γ2}) pmSqpM)
        (mem_adjoin_simple_self M γ2)
      rwa [← hprod, mul_div_cancel_right₀ _ hγ2_ne] at hdiv
    have hle : IntermediateField.adjoin M {γ1} ≤ IntermediateField.adjoin M {γ2} :=
      adjoin_simple_le_iff.mpr hγ1_mem
    rw [hγ1_gen] at hle
    exact hle trivial
  have h𝔓prime : 𝔓.IsPrime := inferInstance
  by_cases h2𝔓 : (2 : 𝓞 M) ∈ 𝔓
  · have hp_notMem : (p : 𝓞 M) ∉ 𝔓 := by
      intro hp𝔓
      obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.mp Nat.prime_two).coprime_iff_not_dvd.mpr
        (fun hdvd => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
          (Int.natCast_dvd_natCast.mp hdvd)).symm)
      have h1 : (1 : 𝓞 M) ∈ 𝔓 := by
        have habO : (a : 𝓞 M) * 2 + (b : 𝓞 M) * (p : 𝓞 M) = 1 := by exact_mod_cast hab
        rw [← habO]
        exact Ideal.add_mem 𝔓 (Ideal.mul_mem_left 𝔓 _ h2𝔓) (Ideal.mul_mem_left 𝔓 _ hp𝔓)
      exact h𝔓prime.ne_top (Ideal.eq_top_of_isUnit_mem 𝔓 h1 isUnit_one)
    have hαO_notMem : αO ∉ 𝔓 := fun hα =>
      hp_notMem (hnormO ▸ Ideal.mul_mem_right α'O 𝔓 hα)
    have hcongr_e : ∃ ke : ℤ, 3 - e = 4 * ke := ⟨(3 - e) / 4, by omega⟩
    have hcongr_f : ∃ kf : ℤ, 2 - f = 4 * kf := ⟨(2 - f) / 4, by omega⟩
    obtain ⟨ke, hke⟩ := hcongr_e
    obtain ⟨kf, hkf⟩ := hcongr_f
    refine isUnramifiedIn_quadratic_of_sq_congr_four hγ1_gen hγ1_sq
      (Or.inr ⟨1 + w2, (ke : 𝓞 M) + (kf : 𝓞 M) * w2, ?_, hαO_notMem⟩)
    dsimp [αO]
    have hkeO : (3 : 𝓞 M) - (e : 𝓞 M) = 4 * (ke : 𝓞 M) := by exact_mod_cast hke
    have hkfO : (2 : 𝓞 M) - (f : 𝓞 M) = 4 * (kf : 𝓞 M) := by exact_mod_cast hkf
    linear_combination hw2_sq + hkeO + w2 * hkfO
  · by_cases hα𝔓 : αO ∈ 𝔓
    · have hα'_notMem : α'O ∉ 𝔓 := by
        intro hα'𝔓
        have hp𝔓 : (p : 𝓞 M) ∈ 𝔓 := hnormO ▸ Ideal.mul_mem_right α'O 𝔓 hα𝔓
        have hdiff : ((2 * f : ℤ) : 𝓞 M) * w2 ∈ 𝔓 := by
          have heq : ((2 * f : ℤ) : 𝓞 M) * w2 = αO - α'O := by
            dsimp [αO, α'O]; push_cast; ring
          rw [heq]; exact Ideal.sub_mem 𝔓 hα𝔓 hα'𝔓
        have hsq_mem : (((2 * f : ℤ) : 𝓞 M) ^ 2) * 2 ∈ 𝔓 := by
          have heq : (((2 * f : ℤ) : 𝓞 M) ^ 2) * 2 =
              (((2 * f : ℤ) : 𝓞 M) * w2) * (((2 * f : ℤ) : 𝓞 M) * w2) := by
            linear_combination -(((2 * f : ℤ) : 𝓞 M) ^ 2) * hw2_sq
          rw [heq]; exact Ideal.mul_mem_left 𝔓 _ hdiff
        rcases h𝔓prime.mem_or_mem hsq_mem with h2f_sq | h2_in
        · have h2f_in : ((2 * f : ℤ) : 𝓞 M) ∈ 𝔓 := h𝔓prime.mem_of_pow_mem 2 h2f_sq
          obtain ⟨a, b, hab⟩ := isCoprime_two_mul_f_and_p hp hp2 hef
          have h1 : (1 : 𝓞 M) ∈ 𝔓 := by
            have habO : (a : 𝓞 M) * ((2 * f : ℤ) : 𝓞 M) + (b : 𝓞 M) * (p : 𝓞 M) = 1 := by
              exact_mod_cast hab
            rw [← habO]
            exact Ideal.add_mem 𝔓 (Ideal.mul_mem_left 𝔓 _ h2f_in) (Ideal.mul_mem_left 𝔓 _ hp𝔓)
          exact h𝔓prime.ne_top (Ideal.eq_top_of_isUnit_mem 𝔓 h1 isUnit_one)
        · exact h2𝔓 h2_in
      exact isUnramifiedIn_quadratic_of_sq_congr_four hγ2_gen hγ2_sq
        (Or.inl (h𝔓prime.mul_notMem h2𝔓 hα'_notMem))
    · exact isUnramifiedIn_quadratic_of_sq_congr_four hγ1_gen hγ1_sq
        (Or.inl (h𝔓prime.mul_notMem h2𝔓 hα𝔓))

/-- **Quartic finite-prime unramifiedness** (Section 1 main quartic proposition): for a prime
$p = e^2 - 2f^2 \equiv 1 \pmod 8$ with $e \equiv 3 \pmod 4$ and $f \equiv 2 \pmod 4$, the cyclic
quartic extension $K = k(\sqrt{\alpha})$ is unramified at all finite primes over
$k = \mathbb{Q}(\sqrt{2p})$. -/
theorem isUnramifiedIn_quarticClassField_over_baseField {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1) {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2)
    (he4 : e % 4 = 3) (hf4 : f % 4 = 2)
    (𝔭 : Ideal (𝓞 (baseField p))) [𝔭.IsPrime] :
    Algebra.IsUnramifiedIn (𝓞 (quarticClassField p e f)) 𝔭 := by
  have hp2 : p ≠ 2 := by omega
  have hp4 : p % 4 = 1 := by omega
  have hf : f ≠ 0 := f_ne_zero_of_pell hp hef
  have _ : NumberField (baseField p) := numberField_baseField hp hp2
  have _ : NumberField (genusField2p p) := numberField_genusField2p hp hp2
  have _ : NumberField (quarticClassField p e f) := numberField_quarticClassField hp hp2 hef
  let Egen := IntermediateField.extendScalars (genusField2p_le_quarticClassField p (e := e) hf)
  let _ : Algebra (genusField2p p) (quarticClassField p e f) :=
    (IntermediateField.inclusion
      (genusField2p_le_quarticClassField p (e := e) hf)).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ (genusField2p p) (quarticClassField p e f) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower (baseField p) (genusField2p p) (quarticClassField p e f) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let eGen : Egen ≃ₐ[genusField2p p] quarticClassField p e f :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  exact isUnramifiedIn_tower (F := baseField p) (M := genusField2p p)
    (L := quarticClassField p e f)
    (isUnramifiedIn_genusField2p_over_baseField hp hp4 𝔭)
    (fun 𝔓 _ _ =>
      isUnramifiedIn_of_algEquiv_tower eGen
        (isUnramifiedIn_quarticClassField_over_genusField2p hp hp8 hef he4 hf4 𝔓))

/-! #### Signature dichotomy of $K = k(\sqrt{\alpha})$ (Section 1) -/

/-- A Galois `IntermediateField ℚ ℂ` is totally real iff every element in it has zero imaginary
part under the canonical inclusion into `ℂ`. -/
theorem isTotallyReal_iff_forall_im_eq_zero (E : IntermediateField ℚ ℂ) [IsGalois ℚ E] :
    IsTotallyReal E ↔ ∀ x : E, (x : ℂ).im = 0 := by
  constructor
  · intro hTR x
    have hreal : ComplexEmbedding.IsReal E.val.toRingHom :=
      IsTotallyReal.complexEmbedding_isReal E.val.toRingHom
    exact Complex.conj_eq_iff_im.mp (congrFun (congrArg DFunLike.coe hreal) x)
  · intro him
    refine ⟨fun v => ?_⟩
    rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
    ext x
    let φA : E →ₐ[ℚ] ℂ := v.embedding.toRatAlgHom
    have hrange : φA.fieldRange = E := AlgHom.fieldRange_of_normal φA
    have hmem : φA x ∈ E := hrange.le ⟨x, rfl⟩
    exact Complex.conj_eq_iff_im.mpr (him ⟨φA x, hmem⟩)

/-- A Galois `IntermediateField ℚ ℂ` is totally complex iff the canonical inclusion `E →+* ℂ` is
not real (i.e., some element of `E` has nonzero imaginary part). -/
theorem isTotallyComplex_iff_exists_im_ne_zero (E : IntermediateField ℚ ℂ) [IsGalois ℚ E] :
    IsTotallyComplex E ↔ ∃ x : E, (x : ℂ).im ≠ 0 := by
  constructor
  · intro hTC
    have hnot : ¬ ComplexEmbedding.IsReal E.val.toRingHom :=
      IsTotallyComplex.complexEmbedding_not_isReal E.val.toRingHom
    rw [ComplexEmbedding.isReal_iff] at hnot
    by_contra hall
    push Not at hall
    apply hnot
    ext x
    exact Complex.conj_eq_iff_im.mpr (hall x)
  · rintro ⟨x₀, hx₀⟩
    refine ⟨fun v => ?_⟩
    rw [InfinitePlace.isComplex_iff, ComplexEmbedding.isReal_iff]
    intro hreal
    let φA : E →ₐ[ℚ] ℂ := v.embedding.toRatAlgHom
    let σ : E ≃ₐ[ℚ] E := φA.restrictNormal' E
    have hcomm : ∀ y : E, (σ y : ℂ) = φA y := φA.restrictNormal_commutes E
    obtain ⟨y, rfl⟩ := σ.surjective x₀
    have him0 : (φA y).im = 0 :=
      Complex.conj_eq_iff_im.mp (congrFun (congrArg DFunLike.coe hreal) y)
    rw [← hcomm y] at him0
    exact hx₀ him0

/-- **Quartic real signature characterization** (Section 1): for an odd prime $p = e^2 - 2f^2$,
$K = k(\sqrt{\alpha})$ is totally real if and only if $e > 0$ (and then is unramified at all
infinite places over $k$). -/
theorem isTotallyReal_quarticClassField_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) :
    IsTotallyReal (quarticClassField p e f) ↔ 0 < e := by
  have _ : NumberField (quarticClassField p e f) := numberField_quarticClassField hp hp2 hef
  have _ : IsGalois ℚ (quarticClassField p e f) := isGalois_quarticClassField_over_rat hp hef
  rw [isTotallyReal_iff_forall_im_eq_zero]
  constructor
  · intro hall
    by_contra hnot
    have he_neg : e < 0 := lt_of_le_of_ne (le_of_not_gt hnot) (by
      rintro rfl; have : (0 : ℤ) < p := by exact_mod_cast hp.pos
      nlinarith [sq_nonneg f])
    obtain ⟨ha1, _, _⟩ := alphaReal_neg_of_neg hp hef he_neg
    let z1 : quarticClassField p e f :=
      ⟨sqrtAlphaC e f, by rw [quarticClassField_def]; exact subset_adjoin ℚ _ (by simp)⟩
    have him := hall z1
    change (sqrtAlphaC e f).im = 0 at him
    rw [sqrtAlphaC_def, cSqrtReal_of_neg ha1] at him
    simp only [Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_re, one_mul,
      zero_add] at him
    exact (Real.sqrt_pos.mpr (by linarith)).ne' him
  · intro he_pos
    have ha1 : 0 ≤ alphaReal e f := (alphaReal_pos_of_pos hp hef he_pos).1.le
    let Rfix : IntermediateField ℚ ℂ := (Complex.ofRealAm.fieldRange).restrictScalars ℚ
    have hle : quarticClassField p e f ≤ Rfix := by
      rw [quarticClassField_def, adjoin_le_iff]
      rintro z (rfl | rfl)
      · change sqrtTwoPrimeC p ∈ Complex.ofRealAm.fieldRange
        rw [sqrtTwoPrimeC_def, sqrtTwoC_def, sqrtPrimeC_def, ← Complex.ofReal_mul]
        exact ⟨Real.sqrt 2 * Real.sqrt p, rfl⟩
      · change sqrtAlphaC e f ∈ Complex.ofRealAm.fieldRange
        rw [sqrtAlphaC_def, cSqrtReal_of_nonneg ha1]
        exact ⟨Real.sqrt (alphaReal e f), rfl⟩
    intro x
    obtain ⟨r, hr⟩ := hle x.2
    rw [← hr]
    exact Complex.ofReal_im r

/-- **Quartic complex signature characterization** (Section 1): for an odd prime $p = e^2 - 2f^2$,
$K = k(\sqrt{\alpha})$ is totally complex if and only if $e < 0$. -/
theorem isTotallyComplex_quarticClassField_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) :
    IsTotallyComplex (quarticClassField p e f) ↔ e < 0 := by
  have _ : NumberField (quarticClassField p e f) := numberField_quarticClassField hp hp2 hef
  have _ : IsGalois ℚ (quarticClassField p e f) := isGalois_quarticClassField_over_rat hp hef
  have he_ne0 : e ≠ 0 := by
    rintro rfl; have : (0 : ℤ) < p := by exact_mod_cast hp.pos
    nlinarith [sq_nonneg f]
  constructor
  · intro hTC
    by_contra hnot
    have he_pos : 0 < e := lt_of_le_of_ne (le_of_not_gt hnot) he_ne0.symm
    have hTR : IsTotallyReal (quarticClassField p e f) :=
      (isTotallyReal_quarticClassField_iff hp hp2 hef).mpr he_pos
    exact IsTotallyComplex.not_isTotallyReal (K := quarticClassField p e f) hTR
  · intro he_neg
    rw [isTotallyComplex_iff_exists_im_ne_zero]
    obtain ⟨ha1, _, _⟩ := alphaReal_neg_of_neg hp hef he_neg
    refine ⟨⟨sqrtAlphaC e f, by rw [quarticClassField_def]; exact subset_adjoin ℚ _ (by simp)⟩, ?_⟩
    change (sqrtAlphaC e f).im ≠ 0
    rw [sqrtAlphaC_def, cSqrtReal_of_neg ha1]
    simp only [Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_re, one_mul,
      zero_add]
    exact (Real.sqrt_pos.mpr (by linarith)).ne'

/-! ### Part 4: Octic radicands, `(++--)` signature theorem, and octic field lattice -/

/-- First real conjugate $u\sqrt{2} + (r + s\sqrt{2})\sqrt{e + f\sqrt{2}}$ of the raw octic
radicand $\mu_0 = u\sqrt{2} + (r + s\sqrt{2})\sqrt{\alpha}$ (over $+\sqrt{2}, +\sqrt{\alpha}$). -/
noncomputable def octicRawReal1 (e f u r s : ℤ) : ℝ :=
  (u : ℝ) * Real.sqrt 2 + ((r : ℝ) + (s : ℝ) * Real.sqrt 2) * Real.sqrt (alphaReal e f)

theorem octicRawReal1_def (e f u r s : ℤ) :
    octicRawReal1 e f u r s =
      (u : ℝ) * Real.sqrt 2 + ((r : ℝ) + (s : ℝ) * Real.sqrt 2) * Real.sqrt (alphaReal e f) := by
  rfl

/-- Second real conjugate $u\sqrt{2} - (r + s\sqrt{2})\sqrt{e + f\sqrt{2}}$ of the raw octic
radicand $\mu_0$ (over $+\sqrt{2}, -\sqrt{\alpha}$). -/
noncomputable def octicRawReal3 (e f u r s : ℤ) : ℝ :=
  (u : ℝ) * Real.sqrt 2 - ((r : ℝ) + (s : ℝ) * Real.sqrt 2) * Real.sqrt (alphaReal e f)

theorem octicRawReal3_def (e f u r s : ℤ) :
    octicRawReal3 e f u r s =
      (u : ℝ) * Real.sqrt 2 - ((r : ℝ) + (s : ℝ) * Real.sqrt 2) * Real.sqrt (alphaReal e f) := by
  rfl

/-- Third real conjugate $-u\sqrt{2} + (r - s\sqrt{2})\sqrt{e - f\sqrt{2}}$ of the raw octic
radicand $\mu_0$ (over $-\sqrt{2}, +\sqrt{\alpha'}$). -/
noncomputable def octicRawReal2 (e f u r s : ℤ) : ℝ :=
  -(u : ℝ) * Real.sqrt 2 + ((r : ℝ) - (s : ℝ) * Real.sqrt 2) * Real.sqrt (alphaConjReal e f)

theorem octicRawReal2_def (e f u r s : ℤ) :
    octicRawReal2 e f u r s =
      -(u : ℝ) * Real.sqrt 2 +
        ((r : ℝ) - (s : ℝ) * Real.sqrt 2) * Real.sqrt (alphaConjReal e f) := by
  rfl

/-- Fourth real conjugate $-u\sqrt{2} - (r - s\sqrt{2})\sqrt{e - f\sqrt{2}}$ of the raw octic
radicand $\mu_0$ (over $-\sqrt{2}, -\sqrt{\alpha'}$). -/
noncomputable def octicRawReal4 (e f u r s : ℤ) : ℝ :=
  -(u : ℝ) * Real.sqrt 2 - ((r : ℝ) - (s : ℝ) * Real.sqrt 2) * Real.sqrt (alphaConjReal e f)

theorem octicRawReal4_def (e f u r s : ℤ) :
    octicRawReal4 e f u r s =
      -(u : ℝ) * Real.sqrt 2 -
        ((r : ℝ) - (s : ℝ) * Real.sqrt 2) * Real.sqrt (alphaConjReal e f) := by
  rfl

/-- **Equation (1) (`\eqref{EqC4}`) norm identity**: if $u^2 = e r^2 + 4 f r s + 2 e s^2$, then
$(u\sqrt{2})^2 - \alpha (r + s\sqrt{2})^2 = \alpha' (r - s\sqrt{2})^2$ and
$(-u\sqrt{2})^2 - \alpha' (r - s\sqrt{2})^2 = \alpha (r + s\sqrt{2})^2$. -/
theorem eqC4_norm_identities {e f u r s : ℤ}
    (hc4 : u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2) :
    ((u : ℝ) * Real.sqrt 2) ^ 2 - alphaReal e f * ((r : ℝ) + (s : ℝ) * Real.sqrt 2) ^ 2 =
      alphaConjReal e f * ((r : ℝ) - (s : ℝ) * Real.sqrt 2) ^ 2 ∧
    (-(u : ℝ) * Real.sqrt 2) ^ 2 - alphaConjReal e f * ((r : ℝ) - (s : ℝ) * Real.sqrt 2) ^ 2 =
      alphaReal e f * ((r : ℝ) + (s : ℝ) * Real.sqrt 2) ^ 2 := by
  have hc4R : (u : ℝ) ^ 2 = (e : ℝ) * (r : ℝ) ^ 2 + 4 * (f : ℝ) * (r : ℝ) * (s : ℝ) +
      2 * (e : ℝ) * (s : ℝ) ^ 2 := by exact_mod_cast hc4
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [alphaReal_def, alphaConjReal_def]
  constructor
  · linear_combination 2 * hc4R + (u : ℝ) ^ 2 * h2 -
      ((e : ℝ) * (s : ℝ) ^ 2 + 2 * (f : ℝ) * (r : ℝ) * (s : ℝ) +
        (f : ℝ) * (s : ℝ) ^ 2 * Real.sqrt 2) * h2 -
      ((e : ℝ) * (s : ℝ) ^ 2 + 2 * (f : ℝ) * (r : ℝ) * (s : ℝ) -
        (f : ℝ) * (s : ℝ) ^ 2 * Real.sqrt 2) * h2
  · linear_combination 2 * hc4R + (u : ℝ) ^ 2 * h2 -
      ((e : ℝ) * (s : ℝ) ^ 2 + 2 * (f : ℝ) * (r : ℝ) * (s : ℝ) +
        (f : ℝ) * (s : ℝ) ^ 2 * Real.sqrt 2) * h2 -
      ((e : ℝ) * (s : ℝ) ^ 2 + 2 * (f : ℝ) * (r : ℝ) * (s : ℝ) -
        (f : ℝ) * (s : ℝ) ^ 2 * Real.sqrt 2) * h2

theorem irrational_quadratic_ne_zero {r s : ℤ} (hrs : r ≠ 0 ∨ s ≠ 0) :
    (r : ℝ) + (s : ℝ) * Real.sqrt 2 ≠ 0 := by
  intro h0
  have hsq : (r : ℝ) ^ 2 = 2 * (s : ℝ) ^ 2 := by
    have h1 : (r : ℝ) = -(s : ℝ) * Real.sqrt 2 := by linarith
    calc (r : ℝ) ^ 2 = (-(s : ℝ) * Real.sqrt 2) ^ 2 := by rw [h1]
      _ = (s : ℝ) ^ 2 * (Real.sqrt 2) ^ 2 := by ring
      _ = 2 * (s : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; ring
  have hsqQ : (r : ℚ) ^ 2 = 2 * (s : ℚ) ^ 2 := by exact_mod_cast hsq
  by_cases hs : s = 0
  · subst hs
    have hr0 : r = 0 := by
      exact_mod_cast sq_eq_zero_iff.mp (by simpa using hsqQ : (r : ℚ) ^ 2 = 0)
    subst hr0; simp at hrs
  · have hsQ : (s : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hs
    have h2sq : IsSquare (2 : ℚ) := ⟨(r : ℚ) / (s : ℚ), by field_simp; linear_combination -hsqQ⟩
    have hnsq : ¬ IsSquare (2 : ℚ) :=
      not_isSquare_intCast_of_squarefree_of_ne_one Int.prime_two.squarefree (by decide)
    exact hnsq h2sq

/-- **The `(++--)` signature theorem** (Section 2): for an odd prime $p = e^2 - 2f^2$ with $e > 0$
and an integer solution $u^2 = e r^2 + 4 f r s + 2 e s^2$ with $u > 0$, the two embeddings over
$+\sqrt{2}$ are strictly positive (`octicRawReal1 > 0`, `octicRawReal3 > 0`) while the two
embeddings over $-\sqrt{2}$ are strictly negative (`octicRawReal2 < 0`, `octicRawReal4 < 0`). -/
theorem octicSignature_ppmm {p : ℕ} (hp : p.Prime) {e f u r s : ℤ}
    (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e) (hu_pos : 0 < u)
    (hc4 : u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2) :
    0 < octicRawReal1 e f u r s ∧ 0 < octicRawReal3 e f u r s ∧
      octicRawReal2 e f u r s < 0 ∧ octicRawReal4 e f u r s < 0 := by
  have hrs : r ≠ 0 ∨ s ≠ 0 := by
    by_contra h; push Not at h; obtain ⟨rfl, rfl⟩ := h
    have : u ^ 2 = 0 := by simpa using hc4
    nlinarith
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have heR : (0 : ℝ) < e := by exact_mod_cast he_pos
  have hefR : (p : ℝ) = (e : ℝ) ^ 2 - 2 * (f : ℝ) ^ 2 := by exact_mod_cast hef
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmul_a : alphaReal e f * alphaConjReal e f = p := by
    rw [alphaReal_def, alphaConjReal_def]; linear_combination -hefR - (f : ℝ) ^ 2 * h2
  have hsum_a : alphaReal e f + alphaConjReal e f = 2 * e := by
    rw [alphaReal_def, alphaConjReal_def]; ring
  have ha_pos : 0 < alphaReal e f := by nlinarith
  have hap_pos : 0 < alphaConjReal e f := by nlinarith
  obtain ⟨hn1, hn2⟩ := eqC4_norm_identities hc4
  have hC_ne : (r : ℝ) - (s : ℝ) * Real.sqrt 2 ≠ 0 := fun h0 =>
    irrational_quadratic_ne_zero (r := r) (s := -s) (by omega) (by push_cast; linarith)
  have hB_ne : (r : ℝ) + (s : ℝ) * Real.sqrt 2 ≠ 0 := irrational_quadratic_ne_zero hrs
  have hprod13 : octicRawReal1 e f u r s * octicRawReal3 e f u r s > 0 := by
    have heq : octicRawReal1 e f u r s * octicRawReal3 e f u r s =
        alphaConjReal e f * ((r : ℝ) - (s : ℝ) * Real.sqrt 2) ^ 2 := by
      rw [octicRawReal1_def, octicRawReal3_def]
      calc ((u : ℝ) * Real.sqrt 2 + ((r : ℝ) + (s : ℝ) * Real.sqrt 2) * Real.sqrt (alphaReal e f)) *
            ((u : ℝ) * Real.sqrt 2 - ((r : ℝ) + (s : ℝ) * Real.sqrt 2) * Real.sqrt (alphaReal e f))
          = ((u : ℝ) * Real.sqrt 2) ^ 2 -
              ((r : ℝ) + (s : ℝ) * Real.sqrt 2) ^ 2 * (Real.sqrt (alphaReal e f)) ^ 2 := by ring
        _ = ((u : ℝ) * Real.sqrt 2) ^ 2 -
              alphaReal e f * ((r : ℝ) + (s : ℝ) * Real.sqrt 2) ^ 2 := by
            rw [Real.sq_sqrt ha_pos.le]; ring
        _ = alphaConjReal e f * ((r : ℝ) - (s : ℝ) * Real.sqrt 2) ^ 2 := hn1
    rw [heq]; exact mul_pos hap_pos (sq_pos_of_ne_zero hC_ne)
  have hsum13 : octicRawReal1 e f u r s + octicRawReal3 e f u r s > 0 := by
    rw [octicRawReal1_def, octicRawReal3_def]
    have huR : (0 : ℝ) < u := by exact_mod_cast hu_pos
    have hsq2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith [mul_pos huR hsq2]
  have hprod24 : octicRawReal2 e f u r s * octicRawReal4 e f u r s > 0 := by
    have heq : octicRawReal2 e f u r s * octicRawReal4 e f u r s =
        alphaReal e f * ((r : ℝ) + (s : ℝ) * Real.sqrt 2) ^ 2 := by
      rw [octicRawReal2_def, octicRawReal4_def]
      calc (-(u : ℝ) * Real.sqrt 2 +
              ((r : ℝ) - (s : ℝ) * Real.sqrt 2) * Real.sqrt (alphaConjReal e f)) *
            (-(u : ℝ) * Real.sqrt 2 -
              ((r : ℝ) - (s : ℝ) * Real.sqrt 2) * Real.sqrt (alphaConjReal e f))
          = (-(u : ℝ) * Real.sqrt 2) ^ 2 -
              ((r : ℝ) - (s : ℝ) * Real.sqrt 2) ^ 2 * (Real.sqrt (alphaConjReal e f)) ^ 2 := by
            ring
        _ = (-(u : ℝ) * Real.sqrt 2) ^ 2 -
              alphaConjReal e f * ((r : ℝ) - (s : ℝ) * Real.sqrt 2) ^ 2 := by
            rw [Real.sq_sqrt hap_pos.le]; ring
        _ = alphaReal e f * ((r : ℝ) + (s : ℝ) * Real.sqrt 2) ^ 2 := hn2
    rw [heq]; exact mul_pos ha_pos (sq_pos_of_ne_zero hB_ne)
  have hsum24 : octicRawReal2 e f u r s + octicRawReal4 e f u r s < 0 := by
    rw [octicRawReal2_def, octicRawReal4_def]
    have huR : (0 : ℝ) < u := by exact_mod_cast hu_pos
    have hsq2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith [mul_pos huR hsq2]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- Unit-shifted real octic radicand $\mu = \mu_0 (1 + \mathrm{sgn} \cdot \sqrt{2}) \in \mathbb{R}$
where `sgn = 1` corresponds to $\varepsilon = 1 + \sqrt{2}$ (totally positive when $u > 0$) and
`sgn = -1` corresponds to $\varepsilon = 1 - \sqrt{2}$ (totally negative when $u > 0$). -/
noncomputable def octicRadicandReal1 (e f u r s sgn : ℤ) : ℝ :=
  octicRawReal1 e f u r s * (1 + (sgn : ℝ) * Real.sqrt 2)

theorem octicRadicandReal1_def (e f u r s sgn : ℤ) :
    octicRadicandReal1 e f u r s sgn =
      octicRawReal1 e f u r s * (1 + (sgn : ℝ) * Real.sqrt 2) := by rfl

/-- Complex coercion of $\mu = \mu_0 (1 + \mathrm{sgn} \cdot \sqrt{2})$. -/
noncomputable def octicRadicandC (e f u r s sgn : ℤ) : ℂ :=
  ((octicRadicandReal1 e f u r s sgn : ℝ) : ℂ)

theorem octicRadicandC_def (e f u r s sgn : ℤ) :
    octicRadicandC e f u r s sgn = ((octicRadicandReal1 e f u r s sgn : ℝ) : ℂ) := by rfl

/-- Canonical square root $\sqrt{\mu} \in \mathbb{C}$ via `cSqrtReal`. -/
noncomputable def sqrtOcticC (e f u r s sgn : ℤ) : ℂ :=
  cSqrtReal (octicRadicandReal1 e f u r s sgn)

theorem sqrtOcticC_def (e f u r s sgn : ℤ) :
    sqrtOcticC e f u r s sgn = cSqrtReal (octicRadicandReal1 e f u r s sgn) := by rfl

@[simp] theorem sqrtOcticC_sq (e f u r s sgn : ℤ) :
    (sqrtOcticC e f u r s sgn) ^ 2 = octicRadicandC e f u r s sgn := by
  rw [sqrtOcticC_def, cSqrtReal_sq, octicRadicandC_def]

/-- **The octic class field candidate** $K_8 = k_{\mathrm{gen}}(\sqrt{\mu})$ inside `ℂ`, where
$\mu = (u\sqrt{2} + (r + s\sqrt{2})\sqrt{\alpha})(1 + \mathrm{sgn} \cdot \sqrt{2})$. -/
noncomputable def octicField (p : ℕ) (e f u r s sgn : ℤ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {sqrtTwoC, sqrtPrimeC p, sqrtAlphaC e f, sqrtOcticC e f u r s sgn}

theorem octicField_def (p : ℕ) (e f u r s sgn : ℤ) :
    octicField p e f u r s sgn =
      IntermediateField.adjoin ℚ
        {sqrtTwoC, sqrtPrimeC p, sqrtAlphaC e f, sqrtOcticC e f u r s sgn} := by rfl

/-- Inclusion $K = k(\sqrt{\alpha}) \subseteq K_8$. -/
theorem quarticClassField_le_octicField {p : ℕ} {e f : ℤ} (hf : f ≠ 0) (u r s sgn : ℤ) :
    quarticClassField p e f ≤ octicField p e f u r s sgn := by
  rw [quarticClassField_eq_adjoin_genus p hf, octicField_def]
  exact adjoin.mono ℚ _ _ (by intro x hx; simp at hx ⊢; tauto)

/-- Inclusion $k_{\mathrm{gen}} \subseteq K_8$. -/
theorem genusField2p_le_octicField (p : ℕ) (e f u r s sgn : ℤ) :
    genusField2p p ≤ octicField p e f u r s sgn := by
  rw [genusField2p_def, octicField_def]
  exact adjoin.mono ℚ _ _ (by intro x hx; simp at hx ⊢; tauto)

/-- Inclusion $k = \mathbb{Q}(\sqrt{2p}) \subseteq K_8$. -/
theorem baseField_le_octicField (p : ℕ) (e f u r s sgn : ℤ) :
    baseField p ≤ octicField p e f u r s sgn :=
  (baseField_le_genusField2p p).trans (genusField2p_le_octicField p e f u r s sgn)

theorem octicRadicandC_eq {e f : ℤ} (he_pos : 0 < e) {p : ℕ} (hp : p.Prime)
    (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (u r s sgn : ℤ) :
    octicRadicandC e f u r s sgn =
      ((u : ℂ) * sqrtTwoC + ((r : ℂ) + (s : ℂ) * sqrtTwoC) * sqrtAlphaC e f) *
        (1 + (sgn : ℂ) * sqrtTwoC) := by
  have ha_pos : 0 ≤ alphaReal e f := (alphaReal_pos_of_pos hp hef he_pos).1.le
  rw [octicRadicandC_def, octicRadicandReal1_def, octicRawReal1_def, sqrtAlphaC_def,
    cSqrtReal_of_nonneg ha_pos, sqrtTwoC_def]
  push_cast; rfl

/-- Unconditional inclusion $K = k(\sqrt{\alpha}) \subseteq K_8$. -/
theorem quarticClassField_le_octicField_all (p : ℕ) (e f u r s sgn : ℤ) :
    quarticClassField p e f ≤ octicField p e f u r s sgn := by
  rw [quarticClassField_def, octicField_def, adjoin_le_iff]
  rintro x (rfl | rfl)
  · rw [sqrtTwoPrimeC_def]
    exact mul_mem (subset_adjoin ℚ _ (by simp)) (subset_adjoin ℚ _ (by simp))
  · exact subset_adjoin ℚ _ (by simp)

noncomputable instance instAlgebraBaseOcticField (p : ℕ) (e f u r s sgn : ℤ) :
    Algebra (baseField p) (octicField p e f u r s sgn) :=
  (IntermediateField.inclusion (baseField_le_octicField p e f u r s sgn)).toRingHom.toAlgebra

noncomputable instance instAlgebraQuarticOcticField (p : ℕ) (e f u r s sgn : ℤ) :
    Algebra (quarticClassField p e f) (octicField p e f u r s sgn) :=
  (IntermediateField.inclusion
    (quarticClassField_le_octicField_all p e f u r s sgn)).toRingHom.toAlgebra

instance instIsScalarTowerRatQuarticOctic (p : ℕ) (e f u r s sgn : ℤ) :
    IsScalarTower ℚ (quarticClassField p e f) (octicField p e f u r s sgn) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance instIsScalarTowerBaseQuarticOctic (p : ℕ) (e f u r s sgn : ℤ) :
    IsScalarTower (baseField p) (quarticClassField p e f) (octicField p e f u r s sgn) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

private lemma isAlgebraic_of_sq_mem {K : IntermediateField ℚ ℂ} {z : ℂ}
    [FiniteDimensional ℚ K] (hz : z ^ 2 ∈ K) : IsAlgebraic ℚ z := by
  have hK_alg : IsAlgebraic ℚ (⟨z ^ 2, hz⟩ : K) := Algebra.IsAlgebraic.isAlgebraic _
  obtain ⟨P, hP_ne, hP_eval⟩ := hK_alg
  refine ⟨P.comp (X ^ 2), ?_, ?_⟩
  · intro h0
    have hdeg := congrArg Polynomial.natDegree h0
    by_cases hP0 : P.natDegree = 0
    · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hP0
      rw [Polynomial.C_comp] at h0
      exact hP_ne h0
    · rw [Polynomial.natDegree_comp, Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one,
        Polynomial.natDegree_zero] at hdeg
      omega
  · rw [Polynomial.aeval_comp]
    have hval := congrArg Subtype.val hP_eval
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] using hval

instance instNumberFieldBaseField (p : ℕ) : NumberField (baseField p) where
  to_finiteDimensional := by
    rw [baseField_def]
    have halg : IsAlgebraic ℚ (sqrtTwoPrimeC p) :=
      isAlgebraic_of_sq_mem (K := ⊥) (by
        rw [sqrtTwoPrimeC_sq]
        exact mul_mem (ofNat_mem (⊥ : IntermediateField ℚ ℂ) 2)
          ((⊥ : IntermediateField ℚ ℂ).natCast_mem p))
    exact IntermediateField.finiteDimensional_adjoin fun x hx => by
      simp only [Set.mem_singleton_iff] at hx; exact hx ▸ halg.isIntegral

instance instNumberFieldGenusField2p (p : ℕ) : NumberField (genusField2p p) where
  to_finiteDimensional := by
    rw [genusField2p_def]
    have halg2 : IsAlgebraic ℚ sqrtTwoC :=
      isAlgebraic_of_sq_mem (K := ⊥) (by
        rw [sqrtTwoC_sq]; exact ofNat_mem (⊥ : IntermediateField ℚ ℂ) 2)
    have halgp : IsAlgebraic ℚ (sqrtPrimeC p) :=
      isAlgebraic_of_sq_mem (K := ⊥) (by
        rw [sqrtPrimeC_sq]; exact (⊥ : IntermediateField ℚ ℂ).natCast_mem p)
    exact IntermediateField.finiteDimensional_adjoin fun x hx => by
      rcases hx with rfl | rfl
      · exact halg2.isIntegral
      · exact halgp.isIntegral

private lemma isAlgebraic_sqrtAlphaC (e f : ℤ) : IsAlgebraic ℚ (sqrtAlphaC e f) := by
  let F := genusField2p 2
  have hw2 : sqrtTwoC ∈ F := by
    change sqrtTwoC ∈ genusField2p 2
    rw [genusField2p_def]; exact subset_adjoin ℚ _ (by simp)
  have hmem : (sqrtAlphaC e f) ^ 2 ∈ F := by
    rw [sqrtAlphaC_sq, alphaC_eq]
    exact add_mem (F.intCast_mem e) (mul_mem (F.intCast_mem f) hw2)
  exact isAlgebraic_of_sq_mem hmem

instance instNumberFieldQuarticClassField (p : ℕ) (e f : ℤ) :
    NumberField (quarticClassField p e f) where
  to_finiteDimensional := by
    rw [quarticClassField_def]
    have halg1 : IsAlgebraic ℚ (sqrtTwoPrimeC p) :=
      isAlgebraic_of_sq_mem (K := ⊥) (by
        rw [sqrtTwoPrimeC_sq]
        exact mul_mem (ofNat_mem (⊥ : IntermediateField ℚ ℂ) 2)
          ((⊥ : IntermediateField ℚ ℂ).natCast_mem p))
    exact IntermediateField.finiteDimensional_adjoin fun x hx => by
      rcases hx with rfl | rfl
      · exact halg1.isIntegral
      · exact (isAlgebraic_sqrtAlphaC e f).isIntegral

instance instNumberFieldOcticField (p : ℕ) (e f u r s sgn : ℤ) :
    NumberField (octicField p e f u r s sgn) where
  to_finiteDimensional := by
    rw [octicField_def]
    let M : IntermediateField ℚ ℂ :=
      IntermediateField.adjoin ℚ {sqrtTwoC, sqrtAlphaC e f, ((Real.sqrt (alphaReal e f) : ℝ) : ℂ)}
    have halg2 : IsAlgebraic ℚ sqrtTwoC :=
      isAlgebraic_of_sq_mem (K := ⊥) (by
        rw [sqrtTwoC_sq]; exact ofNat_mem (⊥ : IntermediateField ℚ ℂ) 2)
    have halgp : IsAlgebraic ℚ (sqrtPrimeC p) :=
      isAlgebraic_of_sq_mem (K := ⊥) (by
        rw [sqrtPrimeC_sq]; exact (⊥ : IntermediateField ℚ ℂ).natCast_mem p)
    have halgr : IsAlgebraic ℚ ((Real.sqrt (alphaReal e f) : ℝ) : ℂ) := by
      by_cases ha : 0 ≤ alphaReal e f
      · have heq : ((Real.sqrt (alphaReal e f) : ℝ) : ℂ) = sqrtAlphaC e f := by
          rw [sqrtAlphaC_def, cSqrtReal_of_nonneg ha]
        exact heq ▸ isAlgebraic_sqrtAlphaC e f
      · have h0 : Real.sqrt (alphaReal e f) = 0 := Real.sqrt_eq_zero_of_nonpos (le_of_not_ge ha)
        rw [h0, Complex.ofReal_zero]; exact isAlgebraic_zero
    have _ : FiniteDimensional ℚ M :=
      IntermediateField.finiteDimensional_adjoin fun x hx => by
        rcases hx with rfl | rfl | rfl
        · exact halg2.isIntegral
        · exact (isAlgebraic_sqrtAlphaC e f).isIntegral
        · exact halgr.isIntegral
    have halg_oct : IsAlgebraic ℚ (sqrtOcticC e f u r s sgn) := by
      refine isAlgebraic_of_sq_mem (K := M) ?_
      rw [sqrtOcticC_sq, octicRadicandC_def, octicRadicandReal1_def, octicRawReal1_def]
      push_cast
      rw [← sqrtTwoC_def]
      have hw2M : sqrtTwoC ∈ M := subset_adjoin ℚ _ (by simp)
      have hrM : ((Real.sqrt (alphaReal e f) : ℝ) : ℂ) ∈ M := subset_adjoin ℚ _ (by simp)
      exact mul_mem
        (add_mem (mul_mem (M.intCast_mem u) hw2M)
          (mul_mem (add_mem (M.intCast_mem r) (mul_mem (M.intCast_mem s) hw2M)) hrM))
        (add_mem M.one_mem (mul_mem (M.intCast_mem sgn) hw2M))
    exact IntermediateField.finiteDimensional_adjoin fun x hx => by
      rcases hx with rfl | rfl | rfl | rfl
      · exact halg2.isIntegral
      · exact halgp.isIntegral
      · exact (isAlgebraic_sqrtAlphaC e f).isIntegral
      · exact halg_oct.isIntegral

/-- When $r + s\sqrt{2} \neq 0$, $\sqrt{\alpha}$ lies in $\mathbb{Q}(\sqrt{2}, \sqrt{\mu})$, so
$K_8 = k_{\mathrm{gen}}(\sqrt{\mu}) = \mathbb{Q}(\sqrt{2}, \sqrt{p}, \sqrt{\mu})$ is generated over
$k_{\mathrm{gen}}$ by $\sqrt{\mu}$ alone. -/
theorem octicField_eq_adjoin_genus {p : ℕ} (hp : p.Prime) {e f u r s sgn : ℤ}
    (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e)
    (hrs : r ≠ 0 ∨ s ≠ 0) (hsgn : sgn = 1 ∨ sgn = -1) :
    octicField p e f u r s sgn =
      IntermediateField.adjoin ℚ {sqrtTwoC, sqrtPrimeC p, sqrtOcticC e f u r s sgn} := by
  apply le_antisymm
  · rw [octicField_def, adjoin_le_iff]
    rintro x (rfl | rfl | rfl | rfl)
    · exact subset_adjoin ℚ _ (by simp)
    · exact subset_adjoin ℚ _ (by simp)
    · set F := IntermediateField.adjoin ℚ {sqrtTwoC, sqrtPrimeC p, sqrtOcticC e f u r s sgn}
      have hw2 : sqrtTwoC ∈ F := subset_adjoin ℚ _ (by simp)
      have hmu : octicRadicandC e f u r s sgn ∈ F := by
        rw [← sqrtOcticC_sq]; exact pow_mem (subset_adjoin ℚ _ (by simp)) 2
      rw [octicRadicandC_eq he_pos hp hef] at hmu
      have heps : 1 + (sgn : ℂ) * sqrtTwoC ∈ F :=
        add_mem F.one_mem (mul_mem (F.intCast_mem sgn) hw2)
      have heps_ne : (1 : ℂ) + (sgn : ℂ) * sqrtTwoC ≠ 0 := by
        have hprod : (1 + (sgn : ℂ) * sqrtTwoC) * (1 - (sgn : ℂ) * sqrtTwoC) = -1 := by
          have hsgn2 : (sgn : ℂ) ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
          linear_combination -(sgn : ℂ) ^ 2 * sqrtTwoC_sq + (-2) * hsgn2
        intro h0; rw [h0, zero_mul] at hprod; norm_num at hprod
      have hraw : (u : ℂ) * sqrtTwoC + ((r : ℂ) + (s : ℂ) * sqrtTwoC) * sqrtAlphaC e f ∈ F := by
        have hdiv := div_mem hmu heps
        rwa [mul_div_cancel_right₀ _ heps_ne] at hdiv
      have hB : (r : ℂ) + (s : ℂ) * sqrtTwoC ∈ F :=
        add_mem (F.intCast_mem r) (mul_mem (F.intCast_mem s) hw2)
      have hB_ne : (r : ℂ) + (s : ℂ) * sqrtTwoC ≠ 0 := by
        rw [sqrtTwoC_def]
        have hcast : (r : ℂ) + (s : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) =
            (((r : ℝ) + (s : ℝ) * Real.sqrt 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, ne_eq, Complex.ofReal_eq_zero]
        exact irrational_quadratic_ne_zero hrs
      have hsub := sub_mem hraw (mul_mem (F.intCast_mem u) hw2)
      simp only [add_sub_cancel_left] at hsub
      have hdiv2 := div_mem hsub hB
      rwa [mul_div_cancel_left₀ _ hB_ne] at hdiv2
    · exact subset_adjoin ℚ _ (by simp)
  · rw [octicField_def]
    exact adjoin.mono ℚ _ _ (by intro x hx; simp at hx ⊢; tauto)

end Papers.arxiv_2510_10295

end
