module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Caruso, Florian Fürnsinn, Daniel
   Vargas-Montoya, Wadim Zudilin, "Galois Groups of Apéry-like Series Modulo Primes",
   arXiv:2510.23298, https://arxiv.org/abs/2510.23298, DOI:
   https://doi.org/10.1017/S0004972725100932. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23298.QuadraticResidues
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import TauCeti.FieldTheory.Kummer.Cyclic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.Polynomial.IsIntegral
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.FieldTheory.Kummer.Character
import TauCeti.FieldTheory.Kummer.Degree

/-!
# Kummer Ratio Map, Cyclic Kummer Subextensions, and `RatFunc` Square Descent

This module formalizes under standard Lean axioms the Kummer-ratio embedding
`Gal(L / K) ↪ (ZMod p)ˣ`, the top-to-middle Kummer step `M / Fx`, the degree and squareness
dichotomy for `Ft⟮f⟯ / Ft`, quadratic discriminant square splitting, and polynomial square
descent from `RatFunc K` (`arXiv:2510.23298`).

## Main declarations

* **Roots of unity & Kummer ratio (`kummerRatioHom`)**:
  - `hasEnoughRootsOfUnity_zmod_sub_one`, `hasEnoughRootsOfUnity_zmod_of_dvd`,
    `hasEnoughRootsOfUnity_of_algebra_zmod`.
  - `kummerRatioHom`, `algebraMap_kummerRatioHom`, `apply_eq_algebraMap_kummerRatioHom_mul`,
    `kummerRatioHom_injective`, `kummerRatioHom_range_eq_squaresSubgroup`,
    `kummerRatioHom_range_eq_top`,
    `kummerRatioHom_range_eq_squaresSubgroup_iff_isSquare`,
    `kummerRatioHom_range_eq_top_iff_not_isSquare`,
    `kummerRatioHom_range_eq_squaresSubgroup_iff_isSquare_inv`,
    `kummerRatioHom_range_eq_top_iff_not_isSquare_inv`.
* **Top-middle Kummer extension `M = Fx⟮w⟯` & subfield `Ft⟮f⟯`**:
  - `w_ne_zero`, `w_pow_sub_one_eq`, `w_pow_sub_one_mem`, `isGalois_top_middle`,
    `isCyclic_top_middle`, `finiteDimensional_top_middle`, `finrank_top_middle`,
    `mulEquiv_gal_top_middle_zmod`, `kummerRatioHom_top_middle_range`,
    `mulEquiv_gal_top_middle_squares`.
  - `f_ne_zero`, `f_pow_sub_one_eq`, `isGalois_adjoin_f`, `isCyclic_adjoin_f`,
    `finrank_top_bottom`, `finrank_adjoin_f_cases`,
    `finrank_adjoin_f_eq_div_two_of_not_isCyclic`,
    `kummerRatioHom_adjoin_f_eq_squaresSubgroup_iff`, `kummerRatioHom_adjoin_f_eq_top_iff`,
    `finrank_adjoin_f_eq_div_two_iff_isSquare`,
    `finrank_adjoin_f_eq_sub_one_iff_not_isSquare`.
* **Quadratic discriminant splitting & `RatFunc` square descent**:
  - `isSquare_or_eq_disc_mul_sq`, `isSquare_or_isSquare_mul_disc`,
    `isSquare_mul_disc_of_not_isSquare`, `not_isSquare_iff_isSquare_mul_disc`.
  - `isSquare_algebraMap_ratFunc_iff`, `exists_eq_sq_of_isSquare_algebraMap_ratFunc`,
    `exists_eq_mul_sq_of_isSquare_mul_algebraMap_ratFunc`, `exists_eq_mul_sq_of_eq_mul_sq_ratFunc`.

## Source correspondence

`apery.tex`:
* Introduction (L208–215): canonical Kummer embedding `σ ↦ σ(f) / f` into `𝔽_p^×`
  (`kummerRatioHom`).
* Section 2 (L351–352, L458, L478–485): Kummer structure of `𝔽_p(x, h^2) / 𝔽_p(x)` of degree
  `e = (p - 1) / 2` with Galois group `S`, cyclic subextension `𝔽_p(t, f) / 𝔽_p(t)`, quadratic
  discriminant dichotomy `A_p = u^2` vs `Δ v^2`, and polynomial descent to `𝔽_p[t]`.
-/

public section

namespace Papers.arxiv_2510_23298

open IntermediateField Polynomial

section RootsOfUnityAndKummerRatio

/-- For any prime `p`, `ZMod p` has enough `(p - 1)`-th roots of unity. -/
theorem hasEnoughRootsOfUnity_zmod_sub_one (p : ℕ) [Fact p.Prime] :
    HasEnoughRootsOfUnity (ZMod p) (p - 1) := by
  have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  exact ⟨⟨(g : ZMod p), by rw [IsPrimitiveRoot.iff_orderOf, orderOf_units, hord]⟩,
    rootsOfUnity.isCyclic (ZMod p) (p - 1)⟩

/-- For any prime `p` and divisor `d ∣ p - 1`, `ZMod p` has enough `d`-th roots of unity. -/
theorem hasEnoughRootsOfUnity_zmod_of_dvd {p d : ℕ} [Fact p.Prime] (hd : d ∣ p - 1) :
    HasEnoughRootsOfUnity (ZMod p) d := by
  have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt⟩
  have := hasEnoughRootsOfUnity_zmod_sub_one p
  exact HasEnoughRootsOfUnity.of_dvd (ZMod p) hd

/-- Any field `K` over `ZMod p` has enough `d`-th roots of unity for every `d ∣ p - 1`. -/
theorem hasEnoughRootsOfUnity_of_algebra_zmod {p d : ℕ} [Fact p.Prime] (hd : d ∣ p - 1)
    (K : Type*) [Field K] [Algebra (ZMod p) K] : HasEnoughRootsOfUnity K d := by
  have hp : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt
  have : NeZero d := ⟨ne_zero_of_dvd_ne_zero hp hd⟩
  have := hasEnoughRootsOfUnity_zmod_of_dvd hd
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (ZMod p) d
  exact ⟨⟨algebraMap (ZMod p) K ζ, hζ.map_of_injective (algebraMap (ZMod p) K).injective⟩,
    rootsOfUnity.isCyclic K d⟩

/-- An element of a field is a square if and only if its inverse is a square. -/
theorem isSquare_inv_iff {F : Type*} [Field F] {a : F} : IsSquare a⁻¹ ↔ IsSquare a :=
  ⟨fun ⟨r, hr⟩ ↦ ⟨r⁻¹, by rw [← inv_inv a, hr, mul_inv]⟩,
    fun ⟨r, hr⟩ ↦ ⟨r⁻¹, by rw [hr, mul_inv]⟩⟩

private theorem existsUnique_zmod_unit_of_pow_eq_one {L : Type*} [Field L] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) L] {x : L} (hx : x ^ (p - 1) = 1) :
    ∃! z : (ZMod p)ˣ, algebraMap (ZMod p) L (z : ZMod p) = x := by
  have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt⟩
  have := hasEnoughRootsOfUnity_zmod_sub_one p
  obtain ⟨z, hz⟩ := TauCeti.exists_eq_algebraMap_mul_of_pow_eq (K := ZMod p) (n := p - 1)
    (x := x) (y := 1) (by rw [hx, one_pow])
  exact ⟨z, by simpa using hz.symm, fun w hw ↦
    Units.ext ((algebraMap (ZMod p) L).injective (hw.trans (by simpa using hz)))⟩

private theorem ratio_pow_sub_one_eq_one {K L : Type*} [Field K] [Field L] [Algebra K L]
    (p : ℕ) {y : L} (hy0 : y ≠ 0) (hy : y ^ (p - 1) ∈ Set.range (algebraMap K L))
    (σ : L ≃ₐ[K] L) : (σ y / y) ^ (p - 1) = 1 := by
  obtain ⟨_, ha⟩ := hy
  exact TauCeti.apply_div_pow_eq_one hy0 (by rw [← ha, AlgEquiv.commutes])

private noncomputable def ratioUnit {K L : Type*} [Field K] [Field L] [Algebra K L]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) L] {y : L} (hy0 : y ≠ 0)
    (hy : y ^ (p - 1) ∈ Set.range (algebraMap K L)) (σ : L ≃ₐ[K] L) : (ZMod p)ˣ :=
  (existsUnique_zmod_unit_of_pow_eq_one p (ratio_pow_sub_one_eq_one p hy0 hy σ)).choose

private theorem ratioUnit_spec {K L : Type*} [Field K] [Field L] [Algebra K L]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) L] {y : L} (hy0 : y ≠ 0)
    (hy : y ^ (p - 1) ∈ Set.range (algebraMap K L)) (σ : L ≃ₐ[K] L) :
    algebraMap (ZMod p) L ((ratioUnit p hy0 hy σ : (ZMod p)ˣ) : ZMod p) = σ y / y :=
  (existsUnique_zmod_unit_of_pow_eq_one p
    (ratio_pow_sub_one_eq_one p hy0 hy σ)).choose_spec.1

private theorem ratioUnit_unique {K L : Type*} [Field K] [Field L] [Algebra K L]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) L] {y : L} (hy0 : y ≠ 0)
    (hy : y ^ (p - 1) ∈ Set.range (algebraMap K L)) (σ : L ≃ₐ[K] L) {z : (ZMod p)ˣ}
    (hz : algebraMap (ZMod p) L (z : ZMod p) = σ y / y) :
    z = ratioUnit p hy0 hy σ :=
  (existsUnique_zmod_unit_of_pow_eq_one p
    (ratio_pow_sub_one_eq_one p hy0 hy σ)).choose_spec.2 z hz

section KummerRatio

variable (K L : Type*) [Field K] [Field L] [Algebra K L] (p : ℕ) [Fact p.Prime]
  [Algebra (ZMod p) K] [Algebra (ZMod p) L] [IsScalarTower (ZMod p) K L]
  (y : L) (hy0 : y ≠ 0) (hy : y ^ (p - 1) ∈ Set.range (algebraMap K L))

/-- The canonical Kummer ratio homomorphism `Gal(L / K) →* (ZMod p)ˣ` sending `σ` to `σ y / y`
when `y ^ (p - 1) ∈ range (algebraMap K L)`. -/
noncomputable def kummerRatioHom : (L ≃ₐ[K] L) →* (ZMod p)ˣ where
  toFun σ := ratioUnit p hy0 hy σ
  map_one' := (ratioUnit_unique p hy0 hy 1 (by simp [hy0])).symm
  map_mul' σ τ := by
    refine (ratioUnit_unique p hy0 hy (σ * τ) ?_).symm
    have hσ' : σ y = algebraMap (ZMod p) L ((ratioUnit p hy0 hy σ : (ZMod p)ˣ) : ZMod p) * y :=
      ((eq_div_iff hy0).mp (ratioUnit_spec p hy0 hy σ)).symm
    have hτ' : τ y = algebraMap (ZMod p) L ((ratioUnit p hy0 hy τ : (ZMod p)ˣ) : ZMod p) * y :=
      ((eq_div_iff hy0).mp (ratioUnit_spec p hy0 hy τ)).symm
    have hfix : ∀ z : ZMod p, σ (algebraMap (ZMod p) L z) = algebraMap (ZMod p) L z := fun z ↦ by
      rw [IsScalarTower.algebraMap_apply (ZMod p) K L, AlgEquiv.commutes]
    rw [Units.val_mul, map_mul, AlgEquiv.mul_apply]
    conv_rhs => rw [hτ', map_mul, hfix, hσ']
    rw [← mul_assoc, mul_div_cancel_right₀ _ hy0, mul_comm]

/-- Reading `kummerRatioHom K L p y hy0 hy σ` inside `L` recovers `σ y / y`. -/
@[simp, grind =]
theorem algebraMap_kummerRatioHom (σ : L ≃ₐ[K] L) :
    algebraMap (ZMod p) L ((kummerRatioHom K L p y hy0 hy σ : (ZMod p)ˣ) : ZMod p) = σ y / y :=
  ratioUnit_spec p hy0 hy σ

/-- `σ y` is the scalar multiple of `y` by `kummerRatioHom K L p y hy0 hy σ`. -/
theorem apply_eq_algebraMap_kummerRatioHom_mul (σ : L ≃ₐ[K] L) :
    σ y = algebraMap (ZMod p) L ((kummerRatioHom K L p y hy0 hy σ : (ZMod p)ˣ) : ZMod p) * y := by
  rw [algebraMap_kummerRatioHom, div_mul_cancel₀ _ hy0]

include hy in
/-- When `y` generates `L` over `K`, `kummerRatioHom` is injective. -/
theorem kummerRatioHom_injective (hgen : K⟮y⟯ = ⊤) :
    Function.Injective (kummerRatioHom K L p y hy0 hy) := by
  intro σ τ hστ
  have hy_eq : σ y = τ y := (div_left_inj₀ hy0).mp (by
    rw [← algebraMap_kummerRatioHom K L p y hy0 hy σ,
      ← algebraMap_kummerRatioHom K L p y hy0 hy τ, hστ])
  obtain ⟨_, ha⟩ := hy
  have hint : IsIntegral K y := IsIntegral.of_pow
    (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt) (by rw [← ha]; exact isIntegral_algebraMap)
  have htop : Algebra.adjoin K {y} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
      hgen, IntermediateField.top_toSubalgebra]
  exact AlgEquiv.coe_toAlgHom_injective
    (AlgHom.ext_of_adjoin_eq_top htop (Set.eqOn_singleton.2 hy_eq))

include hy in
/-- When `K⟮y⟯ = ⊤`, `[L : K] = (p - 1) / 2`, and `L / K` is finite Galois, the image of
`kummerRatioHom` is `squaresSubgroup p`. -/
theorem kummerRatioHom_range_eq_squaresSubgroup (hp2 : p ≠ 2) (hgen : K⟮y⟯ = ⊤)
    [FiniteDimensional K L] [IsGalois K L] (hdeg : Module.finrank K L = (p - 1) / 2) :
    (kummerRatioHom K L p y hy0 hy).range = squaresSubgroup p := by
  apply eq_squaresSubgroup_of_natCard_eq hp2
  rw [Nat.card_congr (MonoidHom.ofInjective
    (kummerRatioHom_injective K L p y hy0 hy hgen)).toEquiv.symm,
    IsGalois.card_aut_eq_finrank K L, hdeg]

include hy in
/-- When `K⟮y⟯ = ⊤`, `[L : K] = p - 1`, and `L / K` is finite Galois, `kummerRatioHom` is
surjective onto `(ZMod p)ˣ`. -/
theorem kummerRatioHom_range_eq_top (hgen : K⟮y⟯ = ⊤) [FiniteDimensional K L] [IsGalois K L]
    (hdeg : Module.finrank K L = p - 1) : (kummerRatioHom K L p y hy0 hy).range = ⊤ := by
  apply eq_top_of_natCard_eq
  rw [Nat.card_congr (MonoidHom.ofInjective
    (kummerRatioHom_injective K L p y hy0 hy hgen)).toEquiv.symm,
    IsGalois.card_aut_eq_finrank K L, hdeg]

include hy in
/-- For a cyclic Kummer extension `L = K⟮y⟯` of degree `(p - 1) / 2` or `p - 1` with
`y ^ (p - 1) = algebraMap K L A`, the image of `kummerRatioHom` equals `squaresSubgroup p` if
and only if `A` is a square in `K`. -/
theorem kummerRatioHom_range_eq_squaresSubgroup_iff_isSquare (hp2 : p ≠ 2) (hgen : K⟮y⟯ = ⊤)
    [FiniteDimensional K L] [IsGalois K L]
    (hdeg : Module.finrank K L = (p - 1) / 2 ∨ Module.finrank K L = p - 1)
    {A : K} (hyA : y ^ (p - 1) = algebraMap K L A) :
    (kummerRatioHom K L p y hy0 hy).range = squaresSubgroup p ↔ IsSquare A := by
  have := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hp2
  have := Nat.Prime.pos (Fact.out : p.Prime)
  have he2 : ((p - 1) / 2) * 2 = p - 1 := by omega
  constructor
  · intro hrange
    have hfix : ∀ σ : L ≃ₐ[K] L, σ (y ^ ((p - 1) / 2)) = y ^ ((p - 1) / 2) := fun σ ↦ by
      have hmem : kummerRatioHom K L p y hy0 hy σ ∈ squaresSubgroup p := hrange ▸ ⟨σ, rfl⟩
      have hpow1 := (mem_squaresSubgroup_iff_pow_div_two_eq_one hp2 _).mp hmem
      have hpowL : (σ y / y) ^ ((p - 1) / 2) = 1 := by
        rw [← algebraMap_kummerRatioHom K L p y hy0 hy σ, ← map_pow, ← Units.val_pow_eq_pow_val,
          hpow1, Units.val_one, map_one]
      rwa [div_pow, ← map_pow, div_eq_one_iff_eq (pow_ne_zero _ hy0)] at hpowL
    obtain ⟨b, hb⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (y ^ ((p - 1) / 2))).mpr hfix
    exact ⟨b, (algebraMap K L).injective (by rw [map_mul, ← sq, hb, ← pow_mul, he2, hyA])⟩
  · rintro ⟨b, hb⟩
    rcases hdeg with h | h
    · exact kummerRatioHom_range_eq_squaresSubgroup K L p y hy0 hy hp2 hgen h
    · exfalso
      obtain ⟨c, hc⟩ : y ^ ((p - 1) / 2) ∈ Set.range (algebraMap K L) := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp
            (by rw [← pow_mul, he2, hyA, hb, sq, map_mul] :
              (y ^ ((p - 1) / 2)) ^ 2 = (algebraMap K L b) ^ 2) with h' | h'
        · exact ⟨b, h'.symm⟩
        · exact ⟨-b, by rw [map_neg, h']⟩
      have hle : (kummerRatioHom K L p y hy0 hy).range ≤ squaresSubgroup p := by
        rintro _ ⟨σ, rfl⟩
        rw [mem_squaresSubgroup_iff_pow_div_two_eq_one hp2]
        apply Units.ext; apply (algebraMap (ZMod p) L).injective
        rw [Units.val_pow_eq_pow_val, map_pow, algebraMap_kummerRatioHom, Units.val_one, map_one,
          div_pow, ← map_pow, ← hc, AlgEquiv.commutes, div_self (hc ▸ pow_ne_zero _ hy0)]
      rw [kummerRatioHom_range_eq_top K L p y hy0 hy hgen h, top_le_iff] at hle
      have hidx := squaresSubgroup_index_eq_two hp2
      rw [hle, Subgroup.index_top] at hidx; omega

include hy in
/-- Under the same hypotheses, `(kummerRatioHom K L p y hy0 hy).range = ⊤` if and only if
`A` is not a square in `K`. -/
theorem kummerRatioHom_range_eq_top_iff_not_isSquare (hp2 : p ≠ 2) (hgen : K⟮y⟯ = ⊤)
    [FiniteDimensional K L] [IsGalois K L]
    (hdeg : Module.finrank K L = (p - 1) / 2 ∨ Module.finrank K L = p - 1)
    {A : K} (hyA : y ^ (p - 1) = algebraMap K L A) :
    (kummerRatioHom K L p y hy0 hy).range = ⊤ ↔ ¬ IsSquare A := by
  rw [← kummerRatioHom_range_eq_squaresSubgroup_iff_isSquare K L p y hy0 hy hp2 hgen hdeg hyA]
  refine ⟨fun htop hsq ↦ ?_, fun hne ↦ hdeg.elim
    (fun h ↦ absurd (kummerRatioHom_range_eq_squaresSubgroup K L p y hy0 hy hp2 hgen h) hne)
    (kummerRatioHom_range_eq_top K L p y hy0 hy hgen)⟩
  have hidx := squaresSubgroup_index_eq_two hp2; rw [← hsq, htop, Subgroup.index_top] at hidx; omega

include hy in
/-- Inverse-radicand form: when `(y ^ (p - 1))⁻¹ = algebraMap K L A`, the image of
`kummerRatioHom` is `squaresSubgroup p` if and only if `A` is a square in `K`. -/
theorem kummerRatioHom_range_eq_squaresSubgroup_iff_isSquare_inv (hp2 : p ≠ 2) (hgen : K⟮y⟯ = ⊤)
    [FiniteDimensional K L] [IsGalois K L]
    (hdeg : Module.finrank K L = (p - 1) / 2 ∨ Module.finrank K L = p - 1)
    {A : K} (hyA : (y ^ (p - 1))⁻¹ = algebraMap K L A) :
    (kummerRatioHom K L p y hy0 hy).range = squaresSubgroup p ↔ IsSquare A := by
  have hyA' : y ^ (p - 1) = algebraMap K L A⁻¹ := by rw [map_inv₀, ← hyA, inv_inv]
  rw [kummerRatioHom_range_eq_squaresSubgroup_iff_isSquare K L p y hy0 hy hp2 hgen hdeg hyA',
    isSquare_inv_iff]

include hy in
/-- Inverse-radicand form: when `(y ^ (p - 1))⁻¹ = algebraMap K L A`, `kummerRatioHom` is
surjective onto `(ZMod p)ˣ` if and only if `A` is not a square in `K`. -/
theorem kummerRatioHom_range_eq_top_iff_not_isSquare_inv (hp2 : p ≠ 2) (hgen : K⟮y⟯ = ⊤)
    [FiniteDimensional K L] [IsGalois K L]
    (hdeg : Module.finrank K L = (p - 1) / 2 ∨ Module.finrank K L = p - 1)
    {A : K} (hyA : (y ^ (p - 1))⁻¹ = algebraMap K L A) :
    (kummerRatioHom K L p y hy0 hy).range = ⊤ ↔ ¬ IsSquare A := by
  have hyA' : y ^ (p - 1) = algebraMap K L A⁻¹ := by rw [map_inv₀, ← hyA, inv_inv]
  rw [kummerRatioHom_range_eq_top_iff_not_isSquare K L p y hy0 hy hp2 hgen hdeg hyA',
    isSquare_inv_iff]

end KummerRatio

end RootsOfUnityAndKummerRatio

section KummerSubextensions

private theorem odd_prime_two_mul_div_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    2 * ((p - 1) / 2) = p - 1 := by
  have := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hp2; omega

private theorem odd_prime_div_two_pos {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    0 < (p - 1) / 2 := by
  have := (Fact.out : p.Prime).two_le
  have := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hp2; omega

private theorem odd_prime_div_two_dvd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (p - 1) / 2 ∣ p - 1 :=
  ⟨2, by rw [mul_comm, odd_prime_two_mul_div_two hp2]⟩

private theorem neZero_two_of_algebra_zmod {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) [Algebra (ZMod p) F] : NeZero (2 : F) :=
  ⟨fun h2 ↦ hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp
      ((algebraMap (ZMod p) F).injective (by rw [map_natCast, Nat.cast_ofNat, map_zero, h2]))))⟩

/-- Standard `Ft`-basis `{1, s}` of a characteristic-`≠ 2` quadratic extension `Fx / Ft` with
`s ∉ Ft` and `s ^ 2 ∈ Ftˣ`. -/
theorem exists_quadratic_basis (Ft Fx : Type*) [Field Ft] [Field Fx] [Algebra Ft Fx]
    [NeZero (2 : Ft)] [Algebra.IsQuadraticExtension Ft Fx] :
    ∃ (s : Fx) (d : Ftˣ), s ∉ Set.range (algebraMap Ft Fx) ∧ s ^ 2 = algebraMap Ft Fx (d : Ft) ∧
      Ft⟮s⟯ = ⊤ ∧ ∀ x : Fx, ∃ a b : Ft, x = algebraMap Ft Fx a + algebraMap Ft Fx b * s := by
  obtain ⟨s, d, hs_not, hs2⟩ := TauCeti.exists_sq_eq_algebraMap_units_of_finrank_eq_two
    (Algebra.IsQuadraticExtension.finrank_eq_two Ft Fx)
  have hFs : Ft⟮s⟯ = ⊤ := by
    refine IntermediateField.eq_of_le_of_finrank_eq le_top ?_
    have hd_not : ¬ IsSquare (d : Ft) := fun ⟨r, hr⟩ ↦
      (sq_eq_sq_iff_eq_or_eq_neg.mp
        (by rw [hs2, hr, ← sq, map_pow] : s ^ 2 = (algebraMap Ft Fx r) ^ 2)).elim
        (fun h ↦ hs_not ⟨r, h.symm⟩) (fun h ↦ hs_not ⟨-r, by rw [map_neg, h]⟩)
    rw [TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hs2 hd_not,
      IntermediateField.finrank_top', Algebra.IsQuadraticExtension.finrank_eq_two Ft Fx]
  refine ⟨s, d, hs_not, hs2, hFs, fun x ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hx⟩ := (TauCeti.IntermediateField.mem_sup_adjoin_sq
    (by rw [hs2]; exact IntermediateField.algebraMap_mem _ _)).mp
    (show x ∈ (⊥ : IntermediateField Ft Fx) ⊔ Ft⟮s⟯ by rw [bot_sup_eq, hFs]; exact mem_top)
  obtain ⟨a', rfl⟩ := IntermediateField.mem_bot.mp ha
  obtain ⟨b', rfl⟩ := IntermediateField.mem_bot.mp hb
  exact ⟨a', b', hx⟩

section TopMiddleStep

private theorem H_inv_not_pow {Fx : Type*} [Field Fx] {p : ℕ} {H : Fx} (hH0 : H ≠ 0)
    (hH_not_pow : ∀ q : ℕ, q.Prime → q ∣ (p - 1) / 2 → ∀ b : Fx, b ^ q ≠ H) :
    ∀ q : ℕ, q.Prime → q ∣ (p - 1) / 2 → ∀ b : Fx, b ^ q ≠ H⁻¹ := fun q hq hqd b hbq ↦ by
  have hb0 : b ≠ 0 := by
    rintro rfl; rw [zero_pow hq.ne_zero] at hbq; exact inv_ne_zero hH0 hbq.symm
  exact hH_not_pow q hq hqd b⁻¹ (by rw [inv_pow, hbq, inv_inv])

variable {Fx M : Type*} [Field Fx] [Field M] [Algebra Fx M] {p : ℕ} [Fact p.Prime]

/-- The Kummer generator `w` of `M / Fx` is nonzero. -/
theorem w_ne_zero (hp2 : p ≠ 2) {w : M} {H : Fx} (hH0 : H ≠ 0)
    (hw : w ^ ((p - 1) / 2) = algebraMap Fx M H⁻¹) : w ≠ 0 := fun hw0 ↦ by
  rw [hw0, zero_pow (odd_prime_div_two_pos hp2).ne', eq_comm, map_eq_zero] at hw
  exact inv_ne_zero hH0 hw

/-- `w ^ (p - 1) = algebraMap Fx M (H⁻¹ ^ 2)` in `M`. -/
theorem w_pow_sub_one_eq (hp2 : p ≠ 2) {w : M} {H : Fx}
    (hw : w ^ ((p - 1) / 2) = algebraMap Fx M H⁻¹) :
    w ^ (p - 1) = algebraMap Fx M (H⁻¹ ^ 2) := by
  rw [← odd_prime_two_mul_div_two hp2, mul_comm, pow_mul, hw, ← map_pow]

/-- `w ^ (p - 1)` lies in the image of `algebraMap Fx M`. -/
theorem w_pow_sub_one_mem (hp2 : p ≠ 2) {w : M} {H : Fx}
    (hw : w ^ ((p - 1) / 2) = algebraMap Fx M H⁻¹) :
    w ^ (p - 1) ∈ Set.range (algebraMap Fx M) :=
  ⟨H⁻¹ ^ 2, (w_pow_sub_one_eq hp2 hw).symm⟩

section TopMiddleAlgebra

variable [Algebra (ZMod p) Fx]

private theorem exists_primitiveRoot_div_two (hp2 : p ≠ 2) :
    ∃ ζ : Fx, IsPrimitiveRoot ζ ((p - 1) / 2) := by
  have : NeZero ((p - 1) / 2) := ⟨(odd_prime_div_two_pos hp2).ne'⟩
  have := hasEnoughRootsOfUnity_of_algebra_zmod (odd_prime_div_two_dvd hp2) Fx
  exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot Fx ((p - 1) / 2)

/-- `Fx` contains a primitive `((p - 1) / 2)`-th root of unity for every odd prime `p`. -/
theorem top_middle_primitiveRoots_nonempty (hp2 : p ≠ 2) :
    (primitiveRoots ((p - 1) / 2) Fx).Nonempty := by
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_div_two (Fx := Fx) hp2
  exact ⟨ζ, (mem_primitiveRoots (odd_prime_div_two_pos hp2)).mpr hζ⟩

/-- Irreducibility of the Kummer polynomial `X ^ ((p - 1) / 2) - C H⁻¹` over `Fx`. -/
theorem top_middle_irreducible (hp2 : p ≠ 2) {H : Fx} (hH0 : H ≠ 0)
    (hH_not_pow : ∀ q : ℕ, q.Prime → q ∣ (p - 1) / 2 → ∀ b : Fx, b ^ q ≠ H) :
    Irreducible (X ^ ((p - 1) / 2) - C H⁻¹) := by
  have : NeZero ((p - 1) / 2) := ⟨(odd_prime_div_two_pos hp2).ne'⟩
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_div_two (Fx := Fx) hp2
  exact TauCeti.X_pow_sub_C_irreducible_of_isPrimitiveRoot hζ (H_inv_not_pow hH0 hH_not_pow)

/-- `M = Fx⟮w⟯` is a splitting field of `X ^ ((p - 1) / 2) - C H⁻¹` over `Fx`. -/
theorem isSplittingField_top_middle (hp2 : p ≠ 2) {w : M} {H : Fx}
    (hw : w ^ ((p - 1) / 2) = algebraMap Fx M H⁻¹) (hgenM : Fx⟮w⟯ = ⊤) :
    IsSplittingField Fx M (X ^ ((p - 1) / 2) - C H⁻¹) := by
  have : NeZero ((p - 1) / 2) := ⟨(odd_prime_div_two_pos hp2).ne'⟩
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_div_two (Fx := Fx) hp2
  exact TauCeti.isSplittingField_X_pow_sub_C_of_adjoin_eq_top hζ hw hgenM

/-- `M / Fx` is a Galois extension. -/
theorem isGalois_top_middle (hp2 : p ≠ 2) {w : M} {H : Fx}
    (hw : w ^ ((p - 1) / 2) = algebraMap Fx M H⁻¹) (hgenM : Fx⟮w⟯ = ⊤) : IsGalois Fx M := by
  have : NeZero ((p - 1) / 2) := ⟨(odd_prime_div_two_pos hp2).ne'⟩
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_div_two (Fx := Fx) hp2
  exact TauCeti.isGalois_of_pow_eq_of_adjoin_eq_top hζ hw hgenM

/-- `Gal(M / Fx)` is cyclic. -/
theorem isCyclic_top_middle (hp2 : p ≠ 2) {w : M} {H : Fx}
    (hw : w ^ ((p - 1) / 2) = algebraMap Fx M H⁻¹) (hgenM : Fx⟮w⟯ = ⊤) :
    IsCyclic (M ≃ₐ[Fx] M) := by
  have : NeZero ((p - 1) / 2) := ⟨(odd_prime_div_two_pos hp2).ne'⟩
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_div_two (Fx := Fx) hp2
  exact TauCeti.isCyclic_of_pow_eq_of_adjoin_eq_top hζ hw hgenM

/-- `M / Fx` is finite-dimensional. -/
theorem finiteDimensional_top_middle (hp2 : p ≠ 2) {w : M} {H : Fx}
    (hw : w ^ ((p - 1) / 2) = algebraMap Fx M H⁻¹) (hgenM : Fx⟮w⟯ = ⊤) :
    FiniteDimensional Fx M := by
  have := isSplittingField_top_middle hp2 hw hgenM
  exact IsSplittingField.finiteDimensional M (X ^ ((p - 1) / 2) - C H⁻¹)

/-- `[M : Fx] = (p - 1) / 2`. -/
theorem finrank_top_middle (hp2 : p ≠ 2) {w : M} {H : Fx} (hH0 : H ≠ 0)
    (hw : w ^ ((p - 1) / 2) = algebraMap Fx M H⁻¹) (hgenM : Fx⟮w⟯ = ⊤)
    (hH_not_pow : ∀ q : ℕ, q.Prime → q ∣ (p - 1) / 2 → ∀ b : Fx, b ^ q ≠ H) :
    Module.finrank Fx M = (p - 1) / 2 := by
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_div_two (Fx := Fx) hp2
  exact TauCeti.finrank_eq_of_pow_eq_of_adjoin_eq_top hζ (H_inv_not_pow hH0 hH_not_pow) hw hgenM

/-- `Gal(M / Fx)` is isomorphic to `Multiplicative (ZMod ((p - 1) / 2))`. -/
theorem mulEquiv_gal_top_middle_zmod (hp2 : p ≠ 2) {w : M} {H : Fx} (hH0 : H ≠ 0)
    (hw : w ^ ((p - 1) / 2) = algebraMap Fx M H⁻¹) (hgenM : Fx⟮w⟯ = ⊤)
    (hH_not_pow : ∀ q : ℕ, q.Prime → q ∣ (p - 1) / 2 → ∀ b : Fx, b ^ q ≠ H) :
    Nonempty ((M ≃ₐ[Fx] M) ≃* Multiplicative (ZMod ((p - 1) / 2))) := by
  have : IsGalois Fx M := isGalois_top_middle hp2 hw hgenM
  have : IsCyclic (M ≃ₐ[Fx] M) := isCyclic_top_middle hp2 hw hgenM
  have : FiniteDimensional Fx M := finiteDimensional_top_middle hp2 hw hgenM
  have hcard : Nat.card (M ≃ₐ[Fx] M) = (p - 1) / 2 :=
    (IsGalois.card_aut_eq_finrank Fx M).trans (finrank_top_middle hp2 hH0 hw hgenM hH_not_pow)
  exact ⟨hcard ▸ (zmodCyclicMulEquiv (inferInstance : IsCyclic (M ≃ₐ[Fx] M))).symm⟩

section TopMiddleKummer

variable [Algebra (ZMod p) M] [IsScalarTower (ZMod p) Fx M]

/-- The Kummer ratio homomorphism on `Gal(M / Fx)` evaluated at `w` has image
`squaresSubgroup p`. -/
theorem kummerRatioHom_top_middle_range (hp2 : p ≠ 2) {w : M} {H : Fx} (hH0 : H ≠ 0)
    (hw : w ^ ((p - 1) / 2) = algebraMap Fx M H⁻¹) (hgenM : Fx⟮w⟯ = ⊤)
    (hH_not_pow : ∀ q : ℕ, q.Prime → q ∣ (p - 1) / 2 → ∀ b : Fx, b ^ q ≠ H) :
    (kummerRatioHom Fx M p w (w_ne_zero hp2 hH0 hw) (w_pow_sub_one_mem hp2 hw)).range =
      squaresSubgroup p := by
  have : IsGalois Fx M := isGalois_top_middle hp2 hw hgenM
  have : FiniteDimensional Fx M := finiteDimensional_top_middle hp2 hw hgenM
  exact kummerRatioHom_range_eq_squaresSubgroup Fx M p w (w_ne_zero hp2 hH0 hw)
    (w_pow_sub_one_mem hp2 hw) hp2 hgenM (finrank_top_middle hp2 hH0 hw hgenM hH_not_pow)

/-- `Gal(M / Fx)` is isomorphic to `squaresSubgroup p`. -/
theorem mulEquiv_gal_top_middle_squares (hp2 : p ≠ 2) {w : M} {H : Fx} (hH0 : H ≠ 0)
    (hw : w ^ ((p - 1) / 2) = algebraMap Fx M H⁻¹) (hgenM : Fx⟮w⟯ = ⊤)
    (hH_not_pow : ∀ q : ℕ, q.Prime → q ∣ (p - 1) / 2 → ∀ b : Fx, b ^ q ≠ H) :
    Nonempty ((M ≃ₐ[Fx] M) ≃* squaresSubgroup p) :=
  ⟨(MonoidHom.ofInjective (kummerRatioHom_injective Fx M p w (w_ne_zero hp2 hH0 hw)
    (w_pow_sub_one_mem hp2 hw) hgenM)).trans
    (MulEquiv.subgroupCongr (kummerRatioHom_top_middle_range hp2 hH0 hw hgenM hH_not_pow))⟩

end TopMiddleKummer

end TopMiddleAlgebra

end TopMiddleStep

section TowerFBasics

variable {Ft Fx M : Type*} [Field Ft] [Field Fx] [Field M] [Algebra Ft M] [Algebra Fx M]
  {p : ℕ} [Fact p.Prime]

/-- `f := algebraMap Fx M (ρ : Fx) * w` is nonzero for any `ρ : Fxˣ`. -/
theorem f_ne_zero (hp2 : p ≠ 2) {w : M} {H : Fx} (hH0 : H ≠ 0)
    (hw : w ^ ((p - 1) / 2) = algebraMap Fx M H⁻¹) {ρ : Fxˣ} {f : M}
    (hf : f = algebraMap Fx M (ρ : Fx) * w) : f ≠ 0 := by
  rw [hf]; exact mul_ne_zero (by simp) (w_ne_zero hp2 hH0 hw)

/-- `f ^ (p - 1) = algebraMap Fx M ((ρ : Fx) ^ (p - 1) * H⁻¹ ^ 2)`. -/
theorem f_pow_sub_one_eq (hp2 : p ≠ 2) {w : M} {H : Fx}
    (hw : w ^ ((p - 1) / 2) = algebraMap Fx M H⁻¹) {ρ : Fxˣ} {f : M}
    (hf : f = algebraMap Fx M (ρ : Fx) * w) :
    f ^ (p - 1) = algebraMap Fx M ((ρ : Fx) ^ (p - 1) * H⁻¹ ^ 2) := by
  rw [hf, mul_pow, ← map_pow, w_pow_sub_one_eq hp2 hw, ← map_mul]

/-- In `Ft⟮f⟯`, `AdjoinSimple.gen Ft f ≠ 0` and
`(AdjoinSimple.gen Ft f) ^ (p - 1) = algebraMap Ft (Ft⟮f⟯) A⁻¹`. -/
theorem adjoin_f_gen_pow_sub_one_eq_inv (hp2 : p ≠ 2) {w : M} {H : Fx} (hH0 : H ≠ 0)
    (hw : w ^ ((p - 1) / 2) = algebraMap Fx M H⁻¹) {ρ : Fxˣ} {f : M}
    (hf : f = algebraMap Fx M (ρ : Fx) * w) {A : Ft}
    (hA : algebraMap Ft M A = (f ^ (p - 1))⁻¹) :
    AdjoinSimple.gen Ft f ≠ 0 ∧
      (AdjoinSimple.gen Ft f) ^ (p - 1) = algebraMap Ft (Ft⟮f⟯) A⁻¹ := by
  have hf0 := f_ne_zero hp2 hH0 hw hf
  refine ⟨fun h0 ↦ hf0 (congrArg Subtype.val h0), Subtype.ext ?_⟩
  change f ^ (p - 1) = algebraMap Ft M A⁻¹; rw [map_inv₀, hA, inv_inv]

/-- `A ≠ 0` whenever `algebraMap Ft M A = (f ^ (p - 1))⁻¹`. -/
theorem A_ne_zero_of_hA (hp2 : p ≠ 2) {w : M} {H : Fx} (hH0 : H ≠ 0)
    (hw : w ^ ((p - 1) / 2) = algebraMap Fx M H⁻¹) {ρ : Fxˣ} {f : M}
    (hf : f = algebraMap Fx M (ρ : Fx) * w) {A : Ft}
    (hA : algebraMap Ft M A = (f ^ (p - 1))⁻¹) : A ≠ 0 := fun hA0 ↦ by
  rw [hA0, map_zero] at hA
  exact inv_ne_zero (pow_ne_zero _ (f_ne_zero hp2 hH0 hw hf)) hA.symm

section ScalarTowerFx

variable [Algebra Ft Fx] [IsScalarTower Ft Fx M]

/-- Derives `algebraMap Ft M A = (f ^ (p - 1))⁻¹` from
`algebraMap Ft Fx A = (ρ : Fx) ^ (1 - (p : ℤ)) * H ^ 2`. -/
theorem algebraMap_eq_inv_pow_sub_one_of_fx (hp2 : p ≠ 2) {w : M} {H : Fx}
    (hw : w ^ ((p - 1) / 2) = algebraMap Fx M H⁻¹) {ρ : Fxˣ} {f : M}
    (hf : f = algebraMap Fx M (ρ : Fx) * w) {A : Ft}
    (hA_fx : algebraMap Ft Fx A = (ρ : Fx) ^ (1 - (p : ℤ)) * H ^ 2) :
    algebraMap Ft M A = (f ^ (p - 1))⁻¹ := by
  rw [IsScalarTower.algebraMap_apply Ft Fx M, hA_fx, f_pow_sub_one_eq hp2 hw hf, ← map_inv₀]
  congr 1; rw [mul_inv, inv_pow, inv_inv, ← zpow_natCast (ρ : Fx), ← zpow_neg,
    Nat.cast_pred (Fact.out : p.Prime).pos, neg_sub]

/-- `algebraMap Ft Fx A` is a square in `Fx` when `algebraMap Ft M A = (f ^ (p - 1))⁻¹`. -/
theorem isSquare_algebraMap_fx_of_hA (hp2 : p ≠ 2) {w : M} {H : Fx}
    (hw : w ^ ((p - 1) / 2) = algebraMap Fx M H⁻¹) {ρ : Fxˣ} {f : M}
    (hf : f = algebraMap Fx M (ρ : Fx) * w) {A : Ft}
    (hA : algebraMap Ft M A = (f ^ (p - 1))⁻¹) : IsSquare (algebraMap Ft Fx A) := by
  have hsq_fx : ((ρ : Fx) ^ (p - 1) * H⁻¹ ^ 2)⁻¹ = ((ρ : Fx)⁻¹ ^ ((p - 1) / 2) * H) ^ 2 := by
    rw [mul_inv, mul_pow, ← pow_mul, mul_comm ((p - 1) / 2) 2, odd_prime_two_mul_div_two hp2,
      inv_pow, inv_pow, inv_inv]
  refine ⟨(ρ : Fx)⁻¹ ^ ((p - 1) / 2) * H, (algebraMap Fx M).injective ?_⟩
  rw [← IsScalarTower.algebraMap_apply Ft Fx M, hA, f_pow_sub_one_eq hp2 hw hf, ← map_inv₀,
    hsq_fx, sq, map_mul]

end ScalarTowerFx

section AdjoinFBasic

variable [Algebra (ZMod p) Ft]

private theorem exists_primitiveRoot_sub_one : ∃ ζ : Ft, IsPrimitiveRoot ζ (p - 1) := by
  have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt⟩
  have := hasEnoughRootsOfUnity_of_algebra_zmod (dvd_refl (p - 1)) Ft
  exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ft (p - 1)

/-- `Ft⟮f⟯ / Ft` is a Galois extension. -/
theorem isGalois_adjoin_f (hp2 : p ≠ 2) {w : M} {H : Fx} (hH0 : H ≠ 0)
    (hw : w ^ ((p - 1) / 2) = algebraMap Fx M H⁻¹) {ρ : Fxˣ} {f : M}
    (hf : f = algebraMap Fx M (ρ : Fx) * w) {A : Ft}
    (hA : algebraMap Ft M A = (f ^ (p - 1))⁻¹) : IsGalois Ft (Ft⟮f⟯) := by
  have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt⟩
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_sub_one (p := p) (Ft := Ft)
  exact TauCeti.isGalois_of_pow_eq_of_adjoin_eq_top hζ
    (adjoin_f_gen_pow_sub_one_eq_inv hp2 hH0 hw hf hA).2 (adjoin_adjoinSimple_gen_eq_top f)

/-- `Ft⟮f⟯ / Ft` is finite-dimensional. -/
theorem finiteDimensional_adjoin_f (hp2 : p ≠ 2) {w : M} {H : Fx} (hH0 : H ≠ 0)
    (hw : w ^ ((p - 1) / 2) = algebraMap Fx M H⁻¹) {ρ : Fxˣ} {f : M}
    (hf : f = algebraMap Fx M (ρ : Fx) * w) {A : Ft}
    (hA : algebraMap Ft M A = (f ^ (p - 1))⁻¹) : FiniteDimensional Ft (Ft⟮f⟯) := by
  have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt⟩
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_sub_one (p := p) (Ft := Ft)
  have := TauCeti.isSplittingField_X_pow_sub_C_of_adjoin_eq_top hζ
    (adjoin_f_gen_pow_sub_one_eq_inv hp2 hH0 hw hf hA).2 (adjoin_adjoinSimple_gen_eq_top f)
  exact IsSplittingField.finiteDimensional (Ft⟮f⟯) (X ^ (p - 1) - C A⁻¹)

/-- `Gal(Ft⟮f⟯ / Ft)` is cyclic. -/
theorem isCyclic_adjoin_f (hp2 : p ≠ 2) {w : M} {H : Fx} (hH0 : H ≠ 0)
    (hw : w ^ ((p - 1) / 2) = algebraMap Fx M H⁻¹) {ρ : Fxˣ} {f : M}
    (hf : f = algebraMap Fx M (ρ : Fx) * w) {A : Ft}
    (hA : algebraMap Ft M A = (f ^ (p - 1))⁻¹) : IsCyclic (Ft⟮f⟯ ≃ₐ[Ft] Ft⟮f⟯) := by
  have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt⟩
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_sub_one (p := p) (Ft := Ft)
  exact TauCeti.isCyclic_of_pow_eq_of_adjoin_eq_top hζ
    (adjoin_f_gen_pow_sub_one_eq_inv hp2 hH0 hw hf hA).2 (adjoin_adjoinSimple_gen_eq_top f)

end AdjoinFBasic

end TowerFBasics

section TowerDegreeAndAdjoinF

variable {Ft Fx M : Type*} [Field Ft] [Field Fx] [Field M]
  [Algebra Ft Fx] [Algebra Fx M] [Algebra Ft M] [IsScalarTower Ft Fx M]
  {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) Fx] (hp2 : p ≠ 2)
  [Algebra.IsQuadraticExtension Ft Fx]

include hp2 in
/-- `M / Ft` is finite-dimensional. -/
theorem finiteDimensional_top_bottom {w : M} {H : Fx}
    (hw : w ^ ((p - 1) / 2) = algebraMap Fx M H⁻¹) (hgenM : Fx⟮w⟯ = ⊤) :
    FiniteDimensional Ft M := by
  have : FiniteDimensional Fx M := finiteDimensional_top_middle hp2 hw hgenM
  exact Module.Finite.trans Fx M

include hp2 in
/-- `[M : Ft] = p - 1`. -/
theorem finrank_top_bottom {w : M} {H : Fx} (hH0 : H ≠ 0)
    (hw : w ^ ((p - 1) / 2) = algebraMap Fx M H⁻¹) (hgenM : Fx⟮w⟯ = ⊤)
    (hH_not_pow : ∀ q : ℕ, q.Prime → q ∣ (p - 1) / 2 → ∀ b : Fx, b ^ q ≠ H) :
    Module.finrank Ft M = p - 1 := by
  have : FiniteDimensional Fx M := finiteDimensional_top_middle hp2 hw hgenM
  rw [← Module.finrank_mul_finrank Ft Fx M, Algebra.IsQuadraticExtension.finrank_eq_two Ft Fx,
    finrank_top_middle hp2 hH0 hw hgenM hH_not_pow, odd_prime_two_mul_div_two hp2]

section AdjoinFDichotomy

variable [Algebra (ZMod p) Ft] {w : M} {H : Fx} (hH0 : H ≠ 0)
  (hw : w ^ ((p - 1) / 2) = algebraMap Fx M H⁻¹) (hgenM : Fx⟮w⟯ = ⊤)
  (hH_not_pow : ∀ q : ℕ, q.Prime → q ∣ (p - 1) / 2 → ∀ b : Fx, b ^ q ≠ H)

include hp2 hH0 hw hgenM hH_not_pow in
/-- The degree `[Ft⟮f⟯ : Ft]` is either `(p - 1) / 2` or `p - 1`. -/
theorem finrank_adjoin_f_cases {ρ : Fxˣ} {f : M} (hf : f = algebraMap Fx M (ρ : Fx) * w) :
    Module.finrank Ft (Ft⟮f⟯) = (p - 1) / 2 ∨ Module.finrank Ft (Ft⟮f⟯) = p - 1 := by
  have := neZero_two_of_algebra_zmod (F := Ft) hp2
  obtain ⟨s, d, _, hs2, _, hmem⟩ := exists_quadratic_basis Ft Fx
  let E : IntermediateField Ft M := Ft⟮f⟯; let s' : M := algebraMap Fx M s
  have hs'2 : s' ^ 2 ∈ E := by
    dsimp [s']; rw [← map_pow, hs2, ← IsScalarTower.algebraMap_apply Ft Fx M]
    exact E.algebraMap_mem (d : Ft)
  have hfx_sub : ∀ x : Fx, algebraMap Fx M x ∈ E⟮s'⟯ := fun x ↦ by
    obtain ⟨a, b, rfl⟩ := hmem x
    rw [map_add, map_mul, ← IsScalarTower.algebraMap_apply Ft Fx M,
      ← IsScalarTower.algebraMap_apply Ft Fx M]
    exact add_mem (E⟮s'⟯.algebraMap_mem a) (mul_mem (E⟮s'⟯.algebraMap_mem b)
      (mem_adjoin_simple_self E s'))
  have hE_top : E⟮s'⟯ = ⊤ := eq_top_iff.mpr fun m _ ↦ by
    have hw_mem : w ∈ E⟮s'⟯ := by
      rw [show w = algebraMap Fx M (ρ⁻¹ : Fxˣ) * f by rw [hf, ← mul_assoc, ← map_mul]; simp]
      exact mul_mem (hfx_sub _) (E⟮s'⟯.algebraMap_mem ⟨f, mem_adjoin_simple_self Ft f⟩)
    let E' : IntermediateField Fx M :=
      { carrier := E⟮s'⟯, mul_mem' := E⟮s'⟯.mul_mem', add_mem' := E⟮s'⟯.add_mem',
        inv_mem' := E⟮s'⟯.inv_mem', algebraMap_mem' := hfx_sub }
    exact (adjoin_simple_le_iff.mpr hw_mem : Fx⟮w⟯ ≤ E') (hgenM ▸ mem_top)
  have hfin_EM : Module.finrank E M ≤ 2 := by
    by_cases hs'E : s' ∈ E
    · have hbot : E⟮s'⟯ = ⊥ := adjoin_simple_eq_bot_iff.mpr (mem_bot.mpr ⟨⟨s', hs'E⟩, rfl⟩)
      have h1 : Module.finrank E (⊥ : IntermediateField E M) =
          Module.finrank E (⊤ : IntermediateField E M) := by rw [← hbot, hE_top]
      rw [IntermediateField.finrank_bot, IntermediateField.finrank_top'] at h1; omega
    · have h2 := E.finrank_adjoin_simple_eq_two_of_sq_mem_notMem hs'2 hs'E
      rw [hE_top, IntermediateField.finrank_top'] at h2; omega
  have : FiniteDimensional Ft M := finiteDimensional_top_bottom hp2 hw hgenM
  have hprod : Module.finrank Ft E * Module.finrank E M = p - 1 := by
    rw [Module.finrank_mul_finrank Ft E M, finrank_top_bottom hp2 hH0 hw hgenM hH_not_pow]
  have hEM_pos : 0 < Module.finrank E M := Module.finrank_pos
  have h2mul := odd_prime_two_mul_div_two hp2
  rcases (by omega : Module.finrank E M = 1 ∨ Module.finrank E M = 2) with h1 | h2
  · right; rwa [h1, mul_one] at hprod
  · left; rw [h2, ← h2mul, mul_comm 2] at hprod; exact mul_right_cancel₀ two_ne_zero hprod

include hp2 hH0 hw hgenM hH_not_pow in
/-- If `Gal(M / Ft)` is not cyclic, then `[Ft⟮f⟯ : Ft] = (p - 1) / 2`. -/
theorem finrank_adjoin_f_eq_div_two_of_not_isCyclic {ρ : Fxˣ} {f : M}
    (hf : f = algebraMap Fx M (ρ : Fx) * w) {A : Ft} (hA : algebraMap Ft M A = (f ^ (p - 1))⁻¹)
    (hnc : ¬ IsCyclic (M ≃ₐ[Ft] M)) : Module.finrank Ft (Ft⟮f⟯) = (p - 1) / 2 := by
  refine (finrank_adjoin_f_cases hp2 hH0 hw hgenM hH_not_pow hf).resolve_right fun h ↦ hnc ?_
  have : FiniteDimensional Ft M := finiteDimensional_top_bottom hp2 hw hgenM
  have htop : Ft⟮f⟯ = ⊤ := IntermediateField.eq_of_le_of_finrank_eq le_top (by
    rw [h, finrank_top', finrank_top_bottom hp2 hH0 hw hgenM hH_not_pow])
  exact (AlgEquiv.autCongr ((equivOfEq htop).trans topEquiv)).isCyclic.mp
    (isCyclic_adjoin_f hp2 hH0 hw hf hA)

section AdjoinFKummer

variable [Algebra (ZMod p) M] [IsScalarTower (ZMod p) Ft M]

include hp2 hH0 hw hgenM hH_not_pow in
/-- `(kummerRatioHom Ft (Ft⟮f⟯) p ...).range = squaresSubgroup p ↔ IsSquare A`. -/
theorem kummerRatioHom_adjoin_f_eq_squaresSubgroup_iff {ρ : Fxˣ} {f : M}
    (hf : f = algebraMap Fx M (ρ : Fx) * w) {A : Ft} (hA : algebraMap Ft M A = (f ^ (p - 1))⁻¹) :
    (kummerRatioHom Ft (Ft⟮f⟯) p (AdjoinSimple.gen Ft f)
      (adjoin_f_gen_pow_sub_one_eq_inv hp2 hH0 hw hf hA).1
      ⟨A⁻¹, (adjoin_f_gen_pow_sub_one_eq_inv hp2 hH0 hw hf hA).2.symm⟩).range =
      squaresSubgroup p ↔ IsSquare A := by
  have : IsGalois Ft (Ft⟮f⟯) := isGalois_adjoin_f hp2 hH0 hw hf hA
  have : FiniteDimensional Ft (Ft⟮f⟯) := finiteDimensional_adjoin_f hp2 hH0 hw hf hA
  exact kummerRatioHom_range_eq_squaresSubgroup_iff_isSquare_inv Ft (Ft⟮f⟯) p
    (AdjoinSimple.gen Ft f) (adjoin_f_gen_pow_sub_one_eq_inv hp2 hH0 hw hf hA).1
    ⟨A⁻¹, (adjoin_f_gen_pow_sub_one_eq_inv hp2 hH0 hw hf hA).2.symm⟩
    hp2 (adjoin_adjoinSimple_gen_eq_top f) (finrank_adjoin_f_cases hp2 hH0 hw hgenM hH_not_pow hf)
    (by rw [(adjoin_f_gen_pow_sub_one_eq_inv hp2 hH0 hw hf hA).2, ← map_inv₀, inv_inv])

include hp2 hH0 hw hgenM hH_not_pow in
/-- `(kummerRatioHom Ft (Ft⟮f⟯) p ...).range = ⊤ ↔ ¬ IsSquare A`. -/
theorem kummerRatioHom_adjoin_f_eq_top_iff {ρ : Fxˣ} {f : M}
    (hf : f = algebraMap Fx M (ρ : Fx) * w) {A : Ft} (hA : algebraMap Ft M A = (f ^ (p - 1))⁻¹) :
    (kummerRatioHom Ft (Ft⟮f⟯) p (AdjoinSimple.gen Ft f)
      (adjoin_f_gen_pow_sub_one_eq_inv hp2 hH0 hw hf hA).1
      ⟨A⁻¹, (adjoin_f_gen_pow_sub_one_eq_inv hp2 hH0 hw hf hA).2.symm⟩).range = ⊤ ↔
      ¬ IsSquare A := by
  have : IsGalois Ft (Ft⟮f⟯) := isGalois_adjoin_f hp2 hH0 hw hf hA
  have : FiniteDimensional Ft (Ft⟮f⟯) := finiteDimensional_adjoin_f hp2 hH0 hw hf hA
  exact kummerRatioHom_range_eq_top_iff_not_isSquare_inv Ft (Ft⟮f⟯) p
    (AdjoinSimple.gen Ft f) (adjoin_f_gen_pow_sub_one_eq_inv hp2 hH0 hw hf hA).1
    ⟨A⁻¹, (adjoin_f_gen_pow_sub_one_eq_inv hp2 hH0 hw hf hA).2.symm⟩
    hp2 (adjoin_adjoinSimple_gen_eq_top f) (finrank_adjoin_f_cases hp2 hH0 hw hgenM hH_not_pow hf)
    (by rw [(adjoin_f_gen_pow_sub_one_eq_inv hp2 hH0 hw hf hA).2, ← map_inv₀, inv_inv])

include hp2 hH0 hw hgenM hH_not_pow in
/-- `[Ft⟮f⟯ : Ft] = (p - 1) / 2` if and only if `IsSquare A`. -/
theorem finrank_adjoin_f_eq_div_two_iff_isSquare {ρ : Fxˣ} {f : M}
    (hf : f = algebraMap Fx M (ρ : Fx) * w) {A : Ft} (hA : algebraMap Ft M A = (f ^ (p - 1))⁻¹) :
    Module.finrank Ft (Ft⟮f⟯) = (p - 1) / 2 ↔ IsSquare A := by
  have : IsGalois Ft (Ft⟮f⟯) := isGalois_adjoin_f hp2 hH0 hw hf hA
  have : FiniteDimensional Ft (Ft⟮f⟯) := finiteDimensional_adjoin_f hp2 hH0 hw hf hA
  have hgen := adjoin_adjoinSimple_gen_eq_top (F := Ft) f
  have hpow := adjoin_f_gen_pow_sub_one_eq_inv hp2 hH0 hw hf hA
  rw [← kummerRatioHom_adjoin_f_eq_squaresSubgroup_iff hp2 hH0 hw hgenM hH_not_pow hf hA]
  refine ⟨fun hdeg ↦ kummerRatioHom_range_eq_squaresSubgroup Ft (Ft⟮f⟯) p
    (AdjoinSimple.gen Ft f) hpow.1 ⟨A⁻¹, hpow.2.symm⟩ hp2 hgen hdeg, fun hrange ↦ ?_⟩
  refine (finrank_adjoin_f_cases hp2 hH0 hw hgenM hH_not_pow hf).resolve_right fun h ↦ ?_
  have hidx := squaresSubgroup_index_eq_two hp2
  rw [kummerRatioHom_range_eq_top Ft (Ft⟮f⟯) p (AdjoinSimple.gen Ft f) hpow.1
    ⟨A⁻¹, hpow.2.symm⟩ hgen h] at hrange
  rw [← hrange, Subgroup.index_top] at hidx; omega

include hp2 hH0 hw hgenM hH_not_pow in
/-- `[Ft⟮f⟯ : Ft] = p - 1` if and only if `¬ IsSquare A`. -/
theorem finrank_adjoin_f_eq_sub_one_iff_not_isSquare {ρ : Fxˣ} {f : M}
    (hf : f = algebraMap Fx M (ρ : Fx) * w) {A : Ft} (hA : algebraMap Ft M A = (f ^ (p - 1))⁻¹) :
    Module.finrank Ft (Ft⟮f⟯) = p - 1 ↔ ¬ IsSquare A := by
  rw [← finrank_adjoin_f_eq_div_two_iff_isSquare hp2 hH0 hw hgenM hH_not_pow hf hA]
  have := odd_prime_div_two_pos hp2; have := odd_prime_two_mul_div_two hp2
  exact ⟨fun h1 h2 ↦ by omega,
    fun hne ↦ (finrank_adjoin_f_cases hp2 hH0 hw hgenM hH_not_pow hf).resolve_left hne⟩

end AdjoinFKummer

end AdjoinFDichotomy

end TowerDegreeAndAdjoinF

end KummerSubextensions

section QuadraticDiscriminantAndRatFuncDescent

section QuadraticDiscriminant

variable {Ft Fx : Type*} [Field Ft] [Field Fx] [Algebra Ft Fx] [NeZero (2 : Ft)]
  {Δ : Ft} {s : Fx} (hs : s ^ 2 = algebraMap Ft Fx Δ) [Algebra.IsQuadraticExtension Ft Fx]

include hs in
/-- In a quadratic extension `Fx / Ft` (`2 ≠ 0`) with `s ∉ Ft` and `s ^ 2 = algebraMap Ft Fx Δ`,
any `A : Ft` that is a square in `Fx` satisfies `IsSquare A` or `∃ v : Ft, A = Δ * v ^ 2`. -/
theorem isSquare_or_eq_disc_mul_sq
    (hs_not : s ∉ Set.range (algebraMap Ft Fx)) {A : Ft}
    (hsq : IsSquare (algebraMap Ft Fx A)) : IsSquare A ∨ ∃ v : Ft, A = Δ * v ^ 2 := by
  have hFs : Ft⟮s⟯ = ⊤ := by
    refine IntermediateField.eq_of_le_of_finrank_eq le_top ?_
    have hΔ_not : ¬ IsSquare Δ := fun ⟨r, hr⟩ ↦
      (sq_eq_sq_iff_eq_or_eq_neg.mp
        (by rw [hs, hr, ← sq, map_pow] : s ^ 2 = (algebraMap Ft Fx r) ^ 2)).elim
        (fun h ↦ hs_not ⟨r, h.symm⟩) (fun h ↦ hs_not ⟨-r, by rw [map_neg, h]⟩)
    rw [TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hs hΔ_not,
      IntermediateField.finrank_top', Algebra.IsQuadraticExtension.finrank_eq_two Ft Fx]
  obtain ⟨z, hz⟩ := hsq
  have hz_mem : z ∈ (⊥ : IntermediateField Ft Fx) ⊔ Ft⟮s⟯ := by
    rw [bot_sup_eq, hFs]; exact IntermediateField.mem_top
  obtain ⟨u', v', hu', hv', hz_eq⟩ := (TauCeti.IntermediateField.mem_sup_adjoin_sq
    (by rw [hs]; exact IntermediateField.algebraMap_mem _ _)).mp hz_mem
  obtain ⟨u, rfl⟩ := IntermediateField.mem_bot.mp hu'
  obtain ⟨v, rfl⟩ := IntermediateField.mem_bot.mp hv'
  have hA_eq : algebraMap Ft Fx A =
      algebraMap Ft Fx (u ^ 2 + v ^ 2 * Δ) + algebraMap Ft Fx (2 * u * v) * s := by
    rw [hz, ← sq, hz_eq]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    calc (algebraMap Ft Fx u + algebraMap Ft Fx v * s) ^ 2
        = (algebraMap Ft Fx u) ^ 2 + (algebraMap Ft Fx v) ^ 2 * s ^ 2 +
            2 * algebraMap Ft Fx u * algebraMap Ft Fx v * s := by ring
      _ = (algebraMap Ft Fx u) ^ 2 + (algebraMap Ft Fx v) ^ 2 * algebraMap Ft Fx Δ +
            2 * algebraMap Ft Fx u * algebraMap Ft Fx v * s := by rw [hs]
  have huv0 : 2 * u * v = 0 := by
    by_contra hne; apply hs_not
    refine ⟨(A - (u ^ 2 + v ^ 2 * Δ)) / (2 * u * v), ?_⟩
    have hne' : algebraMap Ft Fx (2 * u * v) ≠ 0 := by simpa [map_eq_zero] using hne
    rw [map_div₀, map_sub, div_eq_iff hne', sub_eq_iff_eq_add', mul_comm s]
    exact hA_eq
  rcases mul_eq_zero.mp huv0 with h2u | hv0
  · right; refine ⟨v, (algebraMap Ft Fx).injective ?_⟩
    rw [hA_eq, (mul_eq_zero.mp h2u).resolve_left (NeZero.ne 2)]; simp [mul_comm Δ]
  · left; refine ⟨u, (algebraMap Ft Fx).injective ?_⟩
    rw [hA_eq, hv0]; simp [sq]

include hs in
/-- Variant of `isSquare_or_eq_disc_mul_sq` giving `IsSquare A ∨ IsSquare (Δ * A)`. -/
theorem isSquare_or_isSquare_mul_disc
    (hs_not : s ∉ Set.range (algebraMap Ft Fx)) {A : Ft}
    (hsq : IsSquare (algebraMap Ft Fx A)) : IsSquare A ∨ IsSquare (Δ * A) := by
  rcases isSquare_or_eq_disc_mul_sq hs hs_not hsq with h | ⟨v, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨Δ * v, by ring⟩

include hs in
/-- If `algebraMap Ft Fx A` is a square in `Fx` and `¬ IsSquare A`, then `IsSquare (Δ * A)` and
`∃ v : Ft, A = Δ * v ^ 2`. -/
theorem isSquare_mul_disc_of_not_isSquare
    (hs_not : s ∉ Set.range (algebraMap Ft Fx)) {A : Ft}
    (hsq : IsSquare (algebraMap Ft Fx A)) (hA_not : ¬ IsSquare A) :
    IsSquare (Δ * A) ∧ ∃ v : Ft, A = Δ * v ^ 2 := by
  obtain ⟨v, hv⟩ := (isSquare_or_eq_disc_mul_sq hs hs_not hsq).resolve_left hA_not
  exact ⟨⟨Δ * v, by rw [hv]; ring⟩, v, hv⟩

include hs in
/-- When `algebraMap Ft Fx A` is a square in `Fx` (`A ≠ 0`) and `¬ IsSquare Δ`, `¬ IsSquare A`
is equivalent to `IsSquare (Δ * A)`. -/
theorem not_isSquare_iff_isSquare_mul_disc
    (hs_not : s ∉ Set.range (algebraMap Ft Fx)) {A : Ft} (hA0 : A ≠ 0)
    (hsq : IsSquare (algebraMap Ft Fx A)) : ¬ IsSquare A ↔ IsSquare (Δ * A) := by
  have hΔ_not : ¬ IsSquare Δ := fun ⟨r, hr⟩ ↦
    (sq_eq_sq_iff_eq_or_eq_neg.mp
      (by rw [hs, hr, ← sq, map_pow] : s ^ 2 = (algebraMap Ft Fx r) ^ 2)).elim
      (fun h ↦ hs_not ⟨r, h.symm⟩) (fun h ↦ hs_not ⟨-r, by rw [map_neg, h]⟩)
  constructor
  · exact fun hA_not ↦ (isSquare_mul_disc_of_not_isSquare hs hs_not hsq hA_not).1
  · rintro ⟨w, hw⟩ ⟨u, rfl⟩
    have hu0 : u ≠ 0 := fun h0 ↦ hA0 (by simp [h0])
    exact hΔ_not ⟨w / u, by field_simp [hu0]; linear_combination hw⟩

end QuadraticDiscriminant

/-- Square descent for polynomials over a field `K`: `P : K[X]` is a square in `RatFunc K` if and
only if `P` is a square in `K[X]`. -/
theorem isSquare_algebraMap_ratFunc_iff {K : Type*} [Field K] (P : K[X]) :
    IsSquare (algebraMap K[X] (RatFunc K) P) ↔ IsSquare P := by
  constructor
  · rintro ⟨f, hf⟩
    have hf2 : IsIntegral K[X] (f ^ 2) := by rw [sq, ← hf]; exact isIntegral_algebraMap
    obtain ⟨B, hB⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
      (R := K[X]) (K := RatFunc K) (by decide : 0 < 2) hf2
    exact ⟨B, IsFractionRing.injective K[X] (RatFunc K) (by rw [hf, ← hB, map_mul])⟩
  · rintro ⟨B, rfl⟩
    exact ⟨algebraMap K[X] (RatFunc K) B, by rw [map_mul]⟩

/-- Polynomial square factorization from `RatFunc K`: if `algebraMap K[X] (RatFunc K) P` is a
square, then `P = B ^ 2` for some `B : K[X]`. -/
theorem exists_eq_sq_of_isSquare_algebraMap_ratFunc {K : Type*} [Field K] {P : K[X]}
    (h : IsSquare (algebraMap K[X] (RatFunc K) P)) : ∃ B : K[X], P = B ^ 2 := by
  obtain ⟨B, hB⟩ := (isSquare_algebraMap_ratFunc_iff P).mp h
  exact ⟨B, by rw [hB, sq]⟩

/-- Squarefree-multiple polynomial factorization from `RatFunc K`: if `D : K[X]` is squarefree
and `algebraMap K[X] (RatFunc K) (D * P)` is a square, then `P = D * B ^ 2` for some
`B : K[X]`. -/
theorem exists_eq_mul_sq_of_isSquare_mul_algebraMap_ratFunc {K : Type*} [Field K] {D P : K[X]}
    (hD : Squarefree D) (h : IsSquare (algebraMap K[X] (RatFunc K) (D * P))) :
    ∃ B : K[X], P = D * B ^ 2 := by
  obtain ⟨C, hC⟩ := (isSquare_algebraMap_ratFunc_iff (D * P)).mp h
  obtain ⟨B, rfl⟩ := (hD.dvd_pow_iff_dvd two_ne_zero).mp ⟨P, by rw [sq, hC]⟩
  exact ⟨B, mul_right_injective₀ hD.ne_zero
    (by calc D * P = (D * B) * (D * B) := hC
      _ = D * (D * B ^ 2) := by ring)⟩

/-- Rational-function multiple factorization: if `D : K[X]` is squarefree and
`algebraMap K[X] (RatFunc K) P = algebraMap K[X] (RatFunc K) D * v ^ 2`, then `P = D * B ^ 2`
for some `B : K[X]`. -/
theorem exists_eq_mul_sq_of_eq_mul_sq_ratFunc {K : Type*} [Field K] {D P : K[X]}
    (hD : Squarefree D) {v : RatFunc K}
    (hv : algebraMap K[X] (RatFunc K) P = algebraMap K[X] (RatFunc K) D * v ^ 2) :
    ∃ B : K[X], P = D * B ^ 2 :=
  exists_eq_mul_sq_of_isSquare_mul_algebraMap_ratFunc hD
    ⟨algebraMap K[X] (RatFunc K) D * v, by rw [map_mul, hv]; ring⟩

end QuadraticDiscriminantAndRatFuncDescent

end Papers.arxiv_2510_23298
