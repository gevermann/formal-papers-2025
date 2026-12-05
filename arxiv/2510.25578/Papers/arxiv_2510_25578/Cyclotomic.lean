module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kanti Bose, Abhay Kumar Singh,
   "Weight distributions of two classes of linear codes with few weights derived from Weil
   sums", arXiv:2510.25578 (v2), https://arxiv.org/abs/2510.25578. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25578.Defs
public import PaperLib.NumberTheory.Cyclotomic.PrimeAutomorphism
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Cyclotomic Fields $\mathbb{Q}(\zeta_p)$ and Their Quadratic Subfields

This module formalizes the cyclotomic-field background (Lemma `Le1`) from arXiv:2510.25578v2
(*Weight distributions of two classes of linear codes with few weights derived from Weil sums*).

## Main declarations

* `cyclotomicField_isCyclotomicExtension`, `ringOfIntegers_adjoin_zeta_eq_top`,
  `isIntegralClosure_adjoin_zeta`, `cyclotomicIntBasis`, `cyclotomicIntBasis_apply`,
  `coe_cyclotomicIntBasis_apply`, `cyclotomicIntBasis_repr_one`,
  `cyclotomicIntBasis_repr_zeta_pow`: identification of $\mathcal{O}_{\mathbb{Q}(\zeta_p)} =
  \mathbb{Z}[\zeta_p]$ with the explicit integral basis $\{\zeta_p^i : 1 \le i \le p - 1\}$.
* `cyclotomic_isGalois`, `cyclotomic_finrank`, `cyclotomicGalEquiv`,
  `cyclotomicGalEquiv_symm_zeta`, `cyclotomicGalEquiv_symm_zeta_pow`,
  `cyclotomicComplexEmbedding`, `cyclotomicComplexEmbedding_zeta`,
  `cyclotomicComplexEmbedding_zeta_pow`, `galSigma`, `galSigma_def`, `galSigma_stdAddChar`,
  `galSigma_sum_stdAddChar`: Galois group
  $\mathrm{Gal}(\mathbb{Q}(\zeta_p)/\mathbb{Q}) \simeq (\mathbb{Z}/p\mathbb{Z})^\times$
  and its complex Galois action.
* `quadGaussElem`, `quadGaussElem_def`, `quadraticSubfield`, `quadraticSubfield_def`,
  `gaussSum_quadraticChar_zmod_eq_sqrtPStar`, `cyclotomicComplexEmbedding_quadGaussElem`,
  `quadGaussElem_sq`, `cyclotomicGalEquiv_symm_quadGaussElem`, `finrank_quadraticSubfield`,
  `eq_quadraticSubfield_of_finrank_eq_two`, `quadraticSubfield_isGalois`,
  `gal_quadraticSubfield_eq_pair`, `galSigma_sqrtPStar`, `galSigma_sqrtPStar_pow`,
  `galSigma_sqrtPStar_pow_of_even`: the unique quadratic subfield $\mathbb{Q}(\sqrt{p^*})$ and
  its Galois invariance properties.

## Source correspondence

* `main.tex`:
  * Section 2.2 (`Le1`):
    * `Le1(1)`: `ringOfIntegers_adjoin_zeta_eq_top`, `isIntegralClosure_adjoin_zeta`,
      `cyclotomicIntBasis`, `cyclotomicIntBasis_apply`.
    * `Le1(2)`: `cyclotomic_isGalois`, `cyclotomic_finrank`, `cyclotomicGalEquiv`, `galSigma`,
      `galSigma_stdAddChar`, `galSigma_sum_stdAddChar`.
    * `Le1(3)`: `quadGaussElem`, `quadraticSubfield`, `quadGaussElem_sq`,
      `finrank_quadraticSubfield`, `eq_quadraticSubfield_of_finrank_eq_two`,
      `gal_quadraticSubfield_eq_pair`, `gaussSum_quadraticChar_zmod_eq_sqrtPStar`,
      `galSigma_sqrtPStar`, `galSigma_sqrtPStar_pow`, `galSigma_sqrtPStar_pow_of_even`.
-/

public section

namespace Papers.arxiv_2510_25578

open Finset NumberField

/-! ### Cyclotomic Field $\mathbb{Q}(\zeta_p)$ -/

section CyclotomicFieldLe1

open IsCyclotomicExtension

/-- `CyclotomicField p ℚ` is a `{p}`-cyclotomic extension of `ℚ` for any prime `p`. -/
theorem cyclotomicField_isCyclotomicExtension (p : ℕ) [hp : Fact p.Prime] :
    IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) := by
  have : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr hp.out.ne_zero⟩
  exact CyclotomicField.isCyclotomicExtension p ℚ

scoped instance instCyclotomicFieldRat (p : ℕ) [Fact p.Prime] :
    IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
  cyclotomicField_isCyclotomicExtension p

/-- The ring of integers of $\mathbb{Q}(\zeta_p)$ equals $\mathbb{Z}[\zeta_p]$. -/
theorem ringOfIntegers_adjoin_zeta_eq_top (p : ℕ) [Fact p.Prime] :
    Algebra.adjoin ℤ
        ({(zeta_spec p ℚ (CyclotomicField p ℚ)).toInteger} :
          Set (𝓞 (CyclotomicField p ℚ))) =
      ⊤ :=
  IsCyclotomicExtension.Rat.adjoin_singleton_eq_top
    (zeta_spec p ℚ (CyclotomicField p ℚ))

/-- `ℤ[ζ_p]` inside $\mathbb{Q}(\zeta_p)$ is an integral closure of $\mathbb{Z}$. -/
theorem isIntegralClosure_adjoin_zeta (p : ℕ) [Fact p.Prime] :
    IsIntegralClosure
      (Algebra.adjoin ℤ
        ({zeta p ℚ (CyclotomicField p ℚ)} : Set (CyclotomicField p ℚ)))
      ℤ (CyclotomicField p ℚ) :=
  IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton
    (zeta_spec p ℚ (CyclotomicField p ℚ))

private noncomputable def zetaIntUnit (p : ℕ) [hp : Fact p.Prime] :
    (𝓞 (CyclotomicField p ℚ))ˣ :=
  let hζ := zeta_spec p ℚ (CyclotomicField p ℚ)
  ⟨hζ.toInteger, hζ.toInteger ^ (p - 1),
    by
      rw [← pow_succ', Nat.sub_add_cancel hp.out.pos]
      exact hζ.toInteger_isPrimitiveRoot.pow_eq_one,
    by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
      exact hζ.toInteger_isPrimitiveRoot.pow_eq_one⟩

private lemma zetaIntUnit_coe (p : ℕ) [Fact p.Prime] :
    (zetaIntUnit p : 𝓞 (CyclotomicField p ℚ)) =
      (zeta_spec p ℚ (CyclotomicField p ℚ)).toInteger :=
  rfl

private noncomputable def mulZetaIntEquiv (p : ℕ) [Fact p.Prime] :
    𝓞 (CyclotomicField p ℚ) ≃ₗ[ℤ] 𝓞 (CyclotomicField p ℚ) where
  toFun x := (zetaIntUnit p : 𝓞 (CyclotomicField p ℚ)) * x
  invFun x := ((zetaIntUnit p)⁻¹ : (𝓞 (CyclotomicField p ℚ))ˣ) * x
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]
  map_add' x y := mul_add _ x y
  map_smul' c x := by simp [mul_left_comm]

/-- Explicit $\mathbb{Z}$-basis $\{\zeta_p^i : 1 \le i \le p - 1\}$ of the ring of integers
$\mathcal{O}_{\mathbb{Q}(\zeta_p)} = \mathbb{Z}[\zeta_p]$. -/
noncomputable def cyclotomicIntBasis (p : ℕ) [hp : Fact p.Prime] :
    Module.Basis (Fin (p - 1)) ℤ (𝓞 (CyclotomicField p ℚ)) :=
  let hζ := zeta_spec p ℚ (CyclotomicField p ℚ)
  let hdim : hζ.integralPowerBasis.dim = p - 1 :=
    hζ.integralPowerBasis_dim.trans (Nat.totient_prime hp.out)
  (hζ.integralPowerBasis.basis.reindex (finCongr hdim)).map (mulZetaIntEquiv p)

/-- Evaluation of the integral basis `cyclotomicIntBasis p` at index `j : Fin (p - 1)`. -/
@[simp]
theorem cyclotomicIntBasis_apply (p : ℕ) [hp : Fact p.Prime] (j : Fin (p - 1)) :
    cyclotomicIntBasis p j =
      (zeta_spec p ℚ (CyclotomicField p ℚ)).toInteger ^ (j.1 + 1) := by
  let hζ := zeta_spec p ℚ (CyclotomicField p ℚ)
  let hdim : hζ.integralPowerBasis.dim = p - 1 :=
    hζ.integralPowerBasis_dim.trans (Nat.totient_prime hp.out)
  rw [cyclotomicIntBasis, Module.Basis.map_apply, Module.Basis.reindex_apply]
  change (zetaIntUnit p : 𝓞 (CyclotomicField p ℚ)) *
      hζ.integralPowerBasis.basis ((finCongr hdim).symm j) =
    hζ.toInteger ^ (j.1 + 1)
  rw [zetaIntUnit_coe, PowerBasis.basis_eq_pow, hζ.integralPowerBasis_gen]
  simp [pow_succ']

/-- Coercion of `cyclotomicIntBasis p j` to $\mathbb{Q}(\zeta_p)$ equals $\zeta_p^{j + 1}$. -/
theorem coe_cyclotomicIntBasis_apply (p : ℕ) [Fact p.Prime] (j : Fin (p - 1)) :
    ((cyclotomicIntBasis p j : 𝓞 (CyclotomicField p ℚ)) : CyclotomicField p ℚ) =
      zeta p ℚ (CyclotomicField p ℚ) ^ (j.1 + 1) := by
  rw [cyclotomicIntBasis_apply]
  simp only [map_pow]
  congr 1

/-- Every basis coordinate of `1` in `cyclotomicIntBasis p` equals `-1`. -/
theorem cyclotomicIntBasis_repr_one (p : ℕ) [hp : Fact p.Prime] (j : Fin (p - 1)) :
    (cyclotomicIntBasis p).repr 1 j = -1 := by
  let hζ := zeta_spec p ℚ (CyclotomicField p ℚ)
  let z0 : 𝓞 (CyclotomicField p ℚ) := hζ.toInteger
  have hz0_prim : IsPrimitiveRoot z0 p := hζ.toInteger_isPrimitiveRoot
  have hgeom : ∑ i ∈ Finset.range p, z0 ^ i = 0 :=
    hz0_prim.geom_sum_eq_zero hp.out.one_lt
  have hsplit : ∑ i ∈ Finset.range p, z0 ^ i =
      1 + ∑ k : Fin (p - 1), z0 ^ (k.1 + 1) := by
    have hp0 : 0 < p := hp.out.pos
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hp0), pow_zero]
    congr 1
    refine Finset.sum_bij (fun i hi ↦ ⟨i - 1, by
      have hi1 := Finset.mem_erase.mp hi
      have hi2 := Finset.mem_range.mp hi1.2
      omega⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro a ha b hb hab
      have ha1 := (Finset.mem_erase.mp ha).1
      have hb1 := (Finset.mem_erase.mp hb).1
      have hval : a - 1 = b - 1 := congrArg Fin.val hab
      omega
    · intro k _
      refine ⟨k.1 + 1, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩, ?_⟩
      ext; simp
    · intro i hi
      have hi1 := (Finset.mem_erase.mp hi).1
      simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi1)]
  have hsum_eq : (1 : 𝓞 (CyclotomicField p ℚ)) =
      ∑ k : Fin (p - 1), (-1 : ℤ) • cyclotomicIntBasis p k := by
    have h0 : (1 : 𝓞 (CyclotomicField p ℚ)) + ∑ k : Fin (p - 1), z0 ^ (k.1 + 1) = 0 := by
      rw [← hsplit, hgeom]
    have h1 : (1 : 𝓞 (CyclotomicField p ℚ)) = -∑ k : Fin (p - 1), z0 ^ (k.1 + 1) :=
      eq_neg_of_add_eq_zero_left h0
    rw [h1, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [cyclotomicIntBasis_apply, neg_one_smul]
  rw [hsum_eq, map_sum]
  simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply']
  simp

/-- Basis coordinate of `ζ_p^{a.val}` in `cyclotomicIntBasis p` for `a : ZMod p`. -/
theorem cyclotomicIntBasis_repr_zeta_pow (p : ℕ) [hp : Fact p.Prime] (a : ZMod p)
    (j : Fin (p - 1)) :
    (cyclotomicIntBasis p).repr
        ((zeta_spec p ℚ (CyclotomicField p ℚ)).toInteger ^ a.val) j =
      if a = 0 then -1 else if j.1 + 1 = a.val then 1 else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [cyclotomicIntBasis_repr_one]
  · have ha_pos : 0 < a.val := Nat.pos_of_ne_zero (fun h ↦ ha (by
      rw [← ZMod.natCast_zmod_val a, h, Nat.cast_zero]))
    have ha_lt : a.val < p := ZMod.val_lt a
    let k : Fin (p - 1) := ⟨a.val - 1, by omega⟩
    have hpow : (zeta_spec p ℚ (CyclotomicField p ℚ)).toInteger ^ a.val =
        cyclotomicIntBasis p k := by
      rw [cyclotomicIntBasis_apply]
      simp [k, Nat.sub_add_cancel ha_pos]
    rw [hpow, Module.Basis.repr_self, ite_eq_right_iff.mpr (fun h ↦ absurd h ha)]
    by_cases hj : j = k
    · subst hj
      have hj_eq : k.1 + 1 = a.val := by simp [k]; omega
      simp [hj_eq]
    · have hj_ne : j.1 + 1 ≠ a.val := by
        intro heq
        apply hj
        ext
        simp [k]
        omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj_ne), Finsupp.single_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hj)]

/-- The $p$-th cyclotomic extension $\mathbb{Q}(\zeta_p)/\mathbb{Q}$ is Galois. -/
theorem cyclotomic_isGalois (p : ℕ) [Fact p.Prime] : IsGalois ℚ (CyclotomicField p ℚ) :=
  IsCyclotomicExtension.isGalois {p} ℚ (CyclotomicField p ℚ)

/-- The degree $[\mathbb{Q}(\zeta_p) : \mathbb{Q}]$ equals $p - 1$. -/
theorem cyclotomic_finrank (p : ℕ) [hp : Fact p.Prime] :
    Module.finrank ℚ (CyclotomicField p ℚ) = p - 1 :=
  (IsCyclotomicExtension.Rat.finrank (k := p) (K := CyclotomicField p ℚ)).trans
    (Nat.totient_prime hp.out)

/-- The canonical Galois isomorphism
$\mathrm{Gal}(\mathbb{Q}(\zeta_p)/\mathbb{Q}) \simeq^* (\mathbb{Z}/p\mathbb{Z})^\times$. -/
noncomputable def cyclotomicGalEquiv (p : ℕ) [Fact p.Prime] :
    Gal(CyclotomicField p ℚ/ℚ) ≃* (ZMod p)ˣ :=
  IsCyclotomicExtension.Rat.galEquivZMod p (CyclotomicField p ℚ)

/-- On $\zeta_p$, the automorphism $\sigma_z$ acts by $\sigma_z(\zeta_p) = \zeta_p^z$. -/
@[simp]
theorem cyclotomicGalEquiv_symm_zeta (p : ℕ) [Fact p.Prime] (z : (ZMod p)ˣ) :
    (cyclotomicGalEquiv p).symm z (zeta p ℚ (CyclotomicField p ℚ)) =
      zeta p ℚ (CyclotomicField p ℚ) ^ z.val.val := by
  have hz := IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq p (CyclotomicField p ℚ)
    ((cyclotomicGalEquiv p).symm z) (zeta_pow p ℚ (CyclotomicField p ℚ))
  simpa [cyclotomicGalEquiv] using hz

/-- On $\zeta_p^y$, the automorphism $\sigma_z$ acts by $\sigma_z(\zeta_p^y) = \zeta_p^{zy}$. -/
theorem cyclotomicGalEquiv_symm_zeta_pow (p : ℕ) [Fact p.Prime] (z : (ZMod p)ˣ) (y : ZMod p) :
    (cyclotomicGalEquiv p).symm z (zeta p ℚ (CyclotomicField p ℚ) ^ y.val) =
      zeta p ℚ (CyclotomicField p ℚ) ^ ((z : ZMod p) * y).val := by
  rw [map_pow, cyclotomicGalEquiv_symm_zeta, ← pow_mul]
  have hζ : IsPrimitiveRoot (zeta p ℚ (CyclotomicField p ℚ)) p :=
    zeta_spec p ℚ (CyclotomicField p ℚ)
  refine pow_eq_pow_of_modEq ?_ hζ.pow_eq_one
  rw [← ZMod.natCast_eq_natCast_iff]
  simp

/-- The canonical embedding $\mathbb{Q}(\zeta_p) \hookrightarrow \mathbb{C}$ sending
$\zeta_p$ to $\exp(2\pi i / p) = \mathrm{stdAddChar}(1)$. -/
noncomputable def cyclotomicComplexEmbedding (p : ℕ) [hp : Fact p.Prime] :
    CyclotomicField p ℚ →ₐ[ℚ] ℂ :=
  ((zeta_spec p ℚ (CyclotomicField p ℚ)).embeddingsEquivPrimitiveRoots ℂ
    (Polynomial.cyclotomic.irreducible_rat hp.out.pos)).symm
    ⟨Complex.exp (2 * Real.pi * Complex.I / p),
      (mem_primitiveRoots hp.out.pos).mpr (Complex.isPrimitiveRoot_exp p hp.out.ne_zero)⟩

/-- `cyclotomicComplexEmbedding p` sends $\zeta_p$ to `ZMod.stdAddChar (1 : ZMod p)`. -/
@[simp]
theorem cyclotomicComplexEmbedding_zeta (p : ℕ) [hp : Fact p.Prime] :
    cyclotomicComplexEmbedding p (zeta p ℚ (CyclotomicField p ℚ)) =
      ZMod.stdAddChar (1 : ZMod p) := by
  let K := CyclotomicField p ℚ
  let hζ := zeta_spec p ℚ K
  have hirr := Polynomial.cyclotomic.irreducible_rat hp.out.pos
  have h1 := hζ.embeddingsEquivPrimitiveRoots_apply_coe ℂ hirr (cyclotomicComplexEmbedding p)
  rw [cyclotomicComplexEmbedding, Equiv.apply_symm_apply] at h1
  have hexp : ZMod.stdAddChar (1 : ZMod p) = Complex.exp (2 * Real.pi * Complex.I / p) := by
    have hcoe := ZMod.stdAddChar_coe (N := p) (1 : ℤ)
    simpa [mul_one] using hcoe
  exact h1.symm.trans hexp.symm

/-- `cyclotomicComplexEmbedding p` sends $\zeta_p^{c.\mathrm{val}}$ to `ZMod.stdAddChar c`. -/
@[simp]
theorem cyclotomicComplexEmbedding_zeta_pow (p : ℕ) [Fact p.Prime] (c : ZMod p) :
    cyclotomicComplexEmbedding p (zeta p ℚ (CyclotomicField p ℚ) ^ c.val) =
      ZMod.stdAddChar c := by
  rw [map_pow, cyclotomicComplexEmbedding_zeta, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
    ZMod.natCast_zmod_val, mul_one]

/-- Complex-valued Galois action $\sigma_z$ on $\mathbb{C}$ extending
$\zeta_p \mapsto \zeta_p^z$. -/
noncomputable def galSigma (p : ℕ) [NeZero p] (z : (ZMod p)ˣ) : ℂ →+* ℂ :=
  Complex.cyclotomicRingHom p z

/-- Unfolding lemma for `galSigma`. -/
theorem galSigma_def (p : ℕ) [NeZero p] (z : (ZMod p)ˣ) :
    galSigma p z = Complex.cyclotomicRingHom p z :=
  (rfl)

/-- `galSigma p z` acts on `ZMod.stdAddChar c` by multiplying `c` by `z`. -/
@[simp]
theorem galSigma_stdAddChar (p : ℕ) [NeZero p] (z : (ZMod p)ˣ) (c : ZMod p) :
    galSigma p z (ZMod.stdAddChar c) = ZMod.stdAddChar ((z : ZMod p) * c) := by
  have hpow : (ZMod.stdAddChar c) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul,
      AddChar.map_zero_eq_one]
  rw [galSigma_def, Complex.cyclotomicRingHom_apply_of_pow_eq_one z hpow,
    ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]

/-- `galSigma p z` acts on integer linear combinations of $p$-th roots of unity by permuting
exponents. -/
theorem galSigma_sum_stdAddChar (p : ℕ) [NeZero p] (z : (ZMod p)ˣ) (a : ZMod p → ℤ) :
    galSigma p z (∑ c : ZMod p, ((a c : ℤ) : ℂ) * ZMod.stdAddChar c) =
      ∑ c : ZMod p, ((a c : ℤ) : ℂ) * ZMod.stdAddChar ((z : ZMod p) * c) := by
  simp [map_sum, map_mul, map_intCast, galSigma_stdAddChar]

/-- The quadratic Gauss element $\sum_{z \in \mathbb{F}_p^*} \eta_1(z)\zeta_p^z$ inside
$\mathbb{Q}(\zeta_p)$. -/
noncomputable def quadGaussElem (p : ℕ) [Fact p.Prime] : CyclotomicField p ℚ :=
  ∑ z : (ZMod p)ˣ,
    (quadraticChar (ZMod p) (z : ZMod p) : CyclotomicField p ℚ) *
      zeta p ℚ (CyclotomicField p ℚ) ^ z.val.val

/-- Unfolding lemma for `quadGaussElem`. -/
theorem quadGaussElem_def (p : ℕ) [Fact p.Prime] :
    quadGaussElem p =
      ∑ z : (ZMod p)ˣ,
        (quadraticChar (ZMod p) (z : ZMod p) : CyclotomicField p ℚ) *
          zeta p ℚ (CyclotomicField p ℚ) ^ z.val.val :=
  (rfl)

/-- The canonical quadratic subfield $L = \mathbb{Q}(\sqrt{p^*})$ of $\mathbb{Q}(\zeta_p)$. -/
noncomputable def quadraticSubfield (p : ℕ) [Fact p.Prime] :
    IntermediateField ℚ (CyclotomicField p ℚ) :=
  IntermediateField.adjoin ℚ {quadGaussElem p}

/-- Unfolding lemma for `quadraticSubfield`. -/
theorem quadraticSubfield_def (p : ℕ) [Fact p.Prime] :
    quadraticSubfield p = IntermediateField.adjoin ℚ {quadGaussElem p} :=
  (rfl)

/-- The Gauss sum over $\mathbb{Z}/p\mathbb{Z}$ with `ZMod.stdAddChar` equals `sqrtPStar p`. -/
theorem gaussSum_quadraticChar_zmod_eq_sqrtPStar (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar =
      sqrtPStar p := by
  have hcard : Fintype.card (ZMod p) = p ^ 1 := by simp [ZMod.card]
  have hgs := gaussSum_quadraticChar_eq_paper (Fq := ZMod p) (p := p) (m := 1) hp2 hcard
  have hchar : AddChar.FiniteField.stdAddChar (ZMod p) = ZMod.stdAddChar := by
    ext x
    exact AddChar.FiniteField.stdAddChar_zmod_apply x
  rw [hchar] at hgs
  simpa using hgs

/-- `cyclotomicComplexEmbedding p` maps `quadGaussElem p` to `sqrtPStar p`. -/
theorem cyclotomicComplexEmbedding_quadGaussElem (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    cyclotomicComplexEmbedding p (quadGaussElem p) = sqrtPStar p := by
  rw [quadGaussElem_def, map_sum]
  simp only [map_mul, map_intCast]
  have hterms : ∀ z : (ZMod p)ˣ,
      cyclotomicComplexEmbedding p (zeta p ℚ (CyclotomicField p ℚ) ^ z.val.val) =
        ZMod.stdAddChar (z : ZMod p) := fun z ↦ cyclotomicComplexEmbedding_zeta_pow p (z : ZMod p)
  simp_rw [hterms]
  rw [← gaussSum_quadraticChar_zmod_eq_sqrtPStar p hp2, gaussSum]
  let s : Finset (ZMod p) := Finset.univ.filter fun x ↦ IsUnit x
  calc (∑ u : (ZMod p)ˣ, ((quadraticChar (ZMod p) (u : ZMod p) : ℤ) : ℂ) *
          ZMod.stdAddChar (u : ZMod p))
      = ∑ x ∈ s, (quadraticChar (ZMod p) x : ℂ) * ZMod.stdAddChar x := by
          refine Finset.sum_bij (fun u _ ↦ (u : ZMod p))
            (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩)
            (fun _ _ _ _ h ↦ Units.ext h) ?_ (fun _ _ ↦ rfl)
          intro x hx
          exact ⟨Units.mk0 x (isUnit_iff_ne_zero.mp (Finset.mem_filter.mp hx).2),
            Finset.mem_univ _, rfl⟩
    _ = ∑ x : ZMod p, (quadraticChar (ZMod p) x : ℂ) * ZMod.stdAddChar x := by
          refine Finset.sum_subset (Finset.subset_univ s) ?_
          intro x _ hx
          have hx0 : x = 0 := by
            by_contra hne
            exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, isUnit_iff_ne_zero.mpr hne⟩)
          subst hx0
          simp
    _ = ∑ a : ZMod p,
          ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) a) * ZMod.stdAddChar a := by
          simp

/-- The square of `quadGaussElem p` equals `pStar p` in $\mathbb{Q}(\zeta_p)$. -/
theorem quadGaussElem_sq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    quadGaussElem p ^ 2 = (pStar p : CyclotomicField p ℚ) := by
  apply (cyclotomicComplexEmbedding p).injective
  simp [cyclotomicComplexEmbedding_quadGaussElem p hp2, sqrtPStar_sq]

/-- Galois action on `quadGaussElem p`: $\sigma_z(\sqrt{p^*}) = \eta_1(z)\sqrt{p^*}$. -/
theorem cyclotomicGalEquiv_symm_quadGaussElem (p : ℕ) [Fact p.Prime] (z : (ZMod p)ˣ) :
    (cyclotomicGalEquiv p).symm z (quadGaussElem p) =
      (quadraticChar (ZMod p) (z : ZMod p) : CyclotomicField p ℚ) * quadGaussElem p := by
  rw [quadGaussElem_def, map_sum]
  simp only [map_mul, map_intCast]
  have hpow : ∀ u : (ZMod p)ˣ,
      (cyclotomicGalEquiv p).symm z (zeta p ℚ (CyclotomicField p ℚ) ^ u.val.val) =
        zeta p ℚ (CyclotomicField p ℚ) ^ ((z : ZMod p) * (u : ZMod p)).val :=
    fun u ↦ cyclotomicGalEquiv_symm_zeta_pow p z (u : ZMod p)
  simp_rw [hpow]
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft z) _ _ fun u ↦ ?_
  change (quadraticChar (ZMod p) (u : ZMod p) : CyclotomicField p ℚ) *
      zeta p ℚ (CyclotomicField p ℚ) ^ ((z : ZMod p) * (u : ZMod p)).val =
    (quadraticChar (ZMod p) (z : ZMod p) : CyclotomicField p ℚ) *
      ((quadraticChar (ZMod p) ((z * u : (ZMod p)ˣ) : ZMod p) : CyclotomicField p ℚ) *
        zeta p ℚ (CyclotomicField p ℚ) ^ (z * u).val.val)
  rw [Units.val_mul, ← mul_assoc]
  congr 1
  have hmul : quadraticChar (ZMod p) ((z : ZMod p) * (u : ZMod p)) =
      quadraticChar (ZMod p) (z : ZMod p) * quadraticChar (ZMod p) (u : ZMod p) :=
    map_mul (quadraticChar (ZMod p)) _ _
  have hsq : quadraticChar (ZMod p) (z : ZMod p) ^ 2 = 1 :=
    quadraticChar_sq_one z.ne_zero
  rw [hmul, ← Int.cast_mul, ← mul_assoc, ← sq, hsq, one_mul]

/-- The quadratic subfield $L = \mathbb{Q}(\sqrt{p^*})$ has degree $2$ over $\mathbb{Q}$. -/
theorem finrank_quadraticSubfield (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    Module.finrank ℚ (quadraticSubfield p) = 2 := by
  let F := CyclotomicField p ℚ
  have hint : IsIntegral ℚ (quadGaussElem p) :=
    IsIntegral.of_finite ℚ (quadGaussElem p)
  have hnot : quadGaussElem p ∉ Set.range (algebraMap ℚ F) := by
    rintro ⟨q, hq⟩
    have hsq : (algebraMap ℚ F q) ^ 2 = (pStar p : F) := by
      rw [hq, quadGaussElem_sq p hp2]
    have hsq_rat : q ^ 2 = (pStar p : ℚ) := by
      apply FaithfulSMul.algebraMap_injective ℚ F
      simpa [map_pow, map_intCast] using hsq
    have hp_sq_rat : ¬ IsSquare (pStar p : ℚ) := by
      rw [pStar_def]
      rcases Nat.mod_two_eq_zero_or_one ((p - 1) / 2) with hpar | hpar
      · have hev : Even ((p - 1) / 2) := Nat.even_iff.mpr hpar
        rw [hev.neg_one_pow, one_mul]
        intro ⟨r, hr⟩
        have hirr : Irrational (Real.sqrt p) := hp.out.irrational_sqrt
        apply hirr
        refine ⟨|r|, ?_⟩
        have hr2 : (r : ℝ) ^ 2 = p := by exact_mod_cast (by simpa [sq] using hr.symm)
        rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, hr2]
      · have hodd : Odd ((p - 1) / 2) := Nat.odd_iff.mpr hpar
        rw [hodd.neg_one_pow, neg_one_mul]
        intro ⟨r, hr⟩
        push_cast at hr
        have hpos : (0 : ℚ) < p := Nat.cast_pos.mpr hp.out.pos
        have hnn : 0 ≤ r * r := mul_self_nonneg r
        linarith
    exact hp_sq_rat ⟨q, by simpa [sq] using hsq_rat.symm⟩
  have hmin_dvd :
      minpoly ℚ (quadGaussElem p) ∣ (Polynomial.X ^ 2 - Polynomial.C (pStar p : ℚ)) :=
    minpoly.dvd ℚ (quadGaussElem p) (by simp [quadGaussElem_sq p hp2])
  have hmin_ne : Polynomial.X ^ 2 - Polynomial.C (pStar p : ℚ) ≠ 0 := by
    intro h0
    have hdeg : (Polynomial.X ^ 2 - Polynomial.C (pStar p : ℚ)).natDegree = 2 := by
      compute_degree!
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hdeg_le : (minpoly ℚ (quadGaussElem p)).natDegree ≤ 2 := by
    have h1 := Polynomial.natDegree_le_of_dvd hmin_dvd hmin_ne
    have h2 : (Polynomial.X ^ 2 - Polynomial.C (pStar p : ℚ)).natDegree = 2 := by
      compute_degree!
    omega
  have hdeg_gt : 1 < (minpoly ℚ (quadGaussElem p)).natDegree := by
    have h0 : 0 < (minpoly ℚ (quadGaussElem p)).natDegree := minpoly.natDegree_pos hint
    by_contra! hle
    have hdeg1 : (minpoly ℚ (quadGaussElem p)).natDegree = 1 := by omega
    have hmonic : (minpoly ℚ (quadGaussElem p)).Monic := minpoly.monic hint
    have heq : minpoly ℚ (quadGaussElem p) =
        Polynomial.X + Polynomial.C ((minpoly ℚ (quadGaussElem p)).coeff 0) := by
      have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (p := minpoly ℚ (quadGaussElem p))
        (by omega)
      rw [← hdeg1, Polynomial.coeff_natDegree, hmonic.leadingCoeff, Polynomial.C_1,
        one_mul] at hlin
      exact hlin
    have haev := minpoly.aeval ℚ (quadGaussElem p)
    rw [heq] at haev
    simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C] at haev
    exact hnot ⟨-((minpoly ℚ (quadGaussElem p)).coeff 0), by
      rw [map_neg]
      exact (eq_neg_of_add_eq_zero_left haev).symm⟩
  have hdeg_eq : (minpoly ℚ (quadGaussElem p)).natDegree = 2 := by omega
  rw [quadraticSubfield_def, IntermediateField.adjoin.finrank hint, hdeg_eq]

private noncomputable def quadCharUnitHom (p : ℕ) [Fact p.Prime] : (ZMod p)ˣ →* ℤˣ where
  toFun u := if quadraticChar (ZMod p) (u : ZMod p) = 1 then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    rcases quadraticChar_dichotomy a.ne_zero with ha | ha <;>
      rcases quadraticChar_dichotomy b.ne_zero with hb | hb <;>
      simp [map_mul, ha, hb]

private lemma mem_ker_quadCharUnitHom_iff {p : ℕ} [Fact p.Prime] (u : (ZMod p)ˣ) :
    u ∈ (quadCharUnitHom p).ker ↔ quadraticChar (ZMod p) (u : ZMod p) = 1 := by
  rw [MonoidHom.mem_ker]
  dsimp only [quadCharUnitHom, MonoidHom.coe_mk, OneHom.coe_mk]
  by_cases h : quadraticChar (ZMod p) (u : ZMod p) = 1 <;> simp [h]

private lemma quadCharUnitHom_surjective (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    Function.Surjective (quadCharUnitHom p) := by
  have hchar : ringChar (ZMod p) ≠ 2 := by simpa [ZMod.ringChar_zmod_n] using hp2
  obtain ⟨w, hw⟩ := quadraticChar_exists_neg_one' hchar
  intro y
  rcases Int.units_eq_one_or y with rfl | rfl
  · exact ⟨1, map_one _⟩
  · refine ⟨w, ?_⟩
    dsimp only [quadCharUnitHom, MonoidHom.coe_mk, OneHom.coe_mk]
    simp [hw]

private lemma fixingSubgroup_quadraticSubfield (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((quadraticSubfield p).fixingSubgroup).map (cyclotomicGalEquiv p).toMonoidHom =
      (quadCharUnitHom p).ker := by
  have hq_ne : quadGaussElem p ≠ 0 := by
    intro h0
    have hsq := quadGaussElem_sq p hp2
    rw [h0, zero_pow two_ne_zero] at hsq
    have hp_ne : (pStar p : CyclotomicField p ℚ) ≠ 0 := by
      rw [pStar_def]
      push_cast
      refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
      exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    exact hp_ne hsq.symm
  ext u
  rw [Subgroup.mem_map, mem_ker_quadCharUnitHom_iff]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    have hfix : σ (quadGaussElem p) = quadGaussElem p :=
      (IntermediateField.mem_fixingSubgroup_iff _ σ).mp hσ _
        (IntermediateField.subset_adjoin ℚ _ rfl)
    have hact := cyclotomicGalEquiv_symm_quadGaussElem p (cyclotomicGalEquiv p σ)
    rw [MulEquiv.symm_apply_apply] at hact
    rw [hact] at hfix
    have h1 : (quadraticChar (ZMod p) ((cyclotomicGalEquiv p σ : (ZMod p)ˣ) : ZMod p) :
        CyclotomicField p ℚ) = 1 :=
      mul_right_cancel₀ hq_ne (hfix.trans (one_mul _).symm)
    exact_mod_cast h1
  · intro hu
    refine ⟨(cyclotomicGalEquiv p).symm u, ?_, (cyclotomicGalEquiv p).apply_symm_apply u⟩
    rw [IntermediateField.mem_fixingSubgroup_iff]
    let σ := (cyclotomicGalEquiv p).symm u
    let L0 : IntermediateField ℚ (CyclotomicField p ℚ) :=
      (RingHom.eqLocusField (σ : CyclotomicField p ℚ →+* CyclotomicField p ℚ)
        (RingHom.id (CyclotomicField p ℚ))).toIntermediateField fun r ↦ by
        change σ (algebraMap ℚ _ r) = algebraMap ℚ _ r
        exact AlgEquiv.commutes σ r
    have hle : quadraticSubfield p ≤ L0 := by
      rw [quadraticSubfield_def, IntermediateField.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      change σ (quadGaussElem p) = quadGaussElem p
      simp [σ, cyclotomicGalEquiv_symm_quadGaussElem, hu]
    intro x hx
    exact hle hx

/-- Uniqueness of the quadratic subfield of $\mathbb{Q}(\zeta_p)$. -/
theorem eq_quadraticSubfield_of_finrank_eq_two (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (L : IntermediateField ℚ (CyclotomicField p ℚ)) (hL : Module.finrank ℚ L = 2) :
    L = quadraticSubfield p := by
  let F := CyclotomicField p ℚ
  have : IsGalois ℚ F := cyclotomic_isGalois p
  have hL_idx : L.fixingSubgroup.index = 2 := by
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index, hL]
  let H : Subgroup (ZMod p)ˣ := L.fixingSubgroup.map (cyclotomicGalEquiv p).toMonoidHom
  have hH_idx : H.index = 2 := by
    have h1 : H.comap (cyclotomicGalEquiv p).toMonoidHom = L.fixingSubgroup := by
      ext σ
      simp [H, Subgroup.mem_comap, Subgroup.mem_map]
    rw [← hL_idx, ← h1]
    exact (Subgroup.index_comap_of_surjective H (cyclotomicGalEquiv p).surjective).symm
  have hker_le : (quadCharUnitHom p).ker ≤ H := by
    intro u hu
    rw [mem_ker_quadCharUnitHom_iff] at hu
    have hsq : IsSquare (u : ZMod p) := (quadraticChar_one_iff_isSquare u.ne_zero).mp hu
    obtain ⟨a, ha⟩ := hsq
    have ha0 : a ≠ 0 := by
      intro h0; subst h0; simp only [mul_zero] at ha; exact u.ne_zero ha
    let v : (ZMod p)ˣ := Units.mk0 a ha0
    have hv : v ^ 2 = u := Units.ext (by simpa [sq, v] using ha.symm)
    have hq2 : ((QuotientGroup.mk v : (ZMod p)ˣ ⧸ H)) ^ 2 = 1 := by
      let _ := Fintype.ofFinite ((ZMod p)ˣ ⧸ H)
      have hcard : Fintype.card ((ZMod p)ˣ ⧸ H) = 2 := by
        rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hH_idx]
      rw [← hcard]
      exact pow_card_eq_one
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hq2
    rwa [← hv]
  have hker_idx : (quadCharUnitHom p).ker.index = 2 := by
    rw [Subgroup.index_ker,
      MonoidHom.range_eq_top.mpr (quadCharUnitHom_surjective p hp2),
      Subgroup.card_top, Nat.card_eq_fintype_card]
    simp
  have hH_eq : H = (quadCharUnitHom p).ker := by
    have hcard_eq : Nat.card (quadCharUnitHom p).ker = Nat.card H := by
      have h1 := Subgroup.index_mul_card (quadCharUnitHom p).ker
      have h2 := Subgroup.index_mul_card H
      rw [hker_idx] at h1
      rw [hH_idx] at h2
      omega
    exact (Subgroup.eq_of_le_of_card_ge hker_le hcard_eq.ge).symm
  rw [← fixingSubgroup_quadraticSubfield p hp2] at hH_eq
  have hfix_eq : L.fixingSubgroup = (quadraticSubfield p).fixingSubgroup := by
    ext σ
    have hmem : cyclotomicGalEquiv p σ ∈ H ↔
        cyclotomicGalEquiv p σ ∈
          (quadraticSubfield p).fixingSubgroup.map (cyclotomicGalEquiv p).toMonoidHom := by
      rw [hH_eq]
    simpa [H, Subgroup.mem_map] using hmem
  rw [← IsGalois.fixedField_fixingSubgroup L,
    ← IsGalois.fixedField_fixingSubgroup (quadraticSubfield p), hfix_eq]

/-- The quadratic subfield $L = \mathbb{Q}(\sqrt{p^*})$ is Galois over $\mathbb{Q}$. -/
theorem quadraticSubfield_isGalois (p : ℕ) [Fact p.Prime] :
    IsGalois ℚ (quadraticSubfield p) := by
  let F := CyclotomicField p ℚ
  have : IsGalois ℚ F := cyclotomic_isGalois p
  have hcomm : IsMulCommutative Gal(F/ℚ) := ⟨⟨fun a b ↦ by
    apply (cyclotomicGalEquiv p).injective
    simp [mul_comm]⟩⟩
  have hnorm : (quadraticSubfield p).fixingSubgroup.Normal :=
    Subgroup.normal_of_isMulCommutative _
  have : IsGalois ℚ (IntermediateField.fixedField (quadraticSubfield p).fixingSubgroup) :=
    IsGalois.of_fixedField_normal_subgroup _
  rwa [IsGalois.fixedField_fixingSubgroup] at this

/-- For any quadratic non-residue $w \in \mathbb{F}_p^*$, $\mathrm{Gal}(L/\mathbb{Q}) =
\{1, \sigma_w\}$. -/
theorem gal_quadraticSubfield_eq_pair (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {w : (ZMod p)ˣ}
    (hw : quadraticChar (ZMod p) (w : ZMod p) = -1) :
    let _ : Normal ℚ (quadraticSubfield p) := (quadraticSubfield_isGalois p).to_normal
    let σw : Gal(quadraticSubfield p/ℚ) :=
      ((cyclotomicGalEquiv p).symm w).restrictNormal (quadraticSubfield p)
    σw ≠ 1 ∧ ∀ τ : Gal(quadraticSubfield p/ℚ), τ = 1 ∨ τ = σw := by
  classical
  have hgal : IsGalois ℚ (quadraticSubfield p) := quadraticSubfield_isGalois p
  have : Normal ℚ (quadraticSubfield p) := hgal.to_normal
  intro _ σw
  have hσw_ne : σw ≠ 1 := by
    intro h1
    let g : quadraticSubfield p := ⟨quadGaussElem p, IntermediateField.subset_adjoin ℚ _ rfl⟩
    have hg := congrArg (fun φ : Gal(quadraticSubfield p/ℚ) ↦ (φ g : CyclotomicField p ℚ)) h1
    have hact : ((σw g : quadraticSubfield p) : CyclotomicField p ℚ) = -quadGaussElem p := by
      change algebraMap (quadraticSubfield p) (CyclotomicField p ℚ)
          ((((cyclotomicGalEquiv p).symm w).restrictNormal (quadraticSubfield p)) g) =
        -quadGaussElem p
      rw [AlgEquiv.restrictNormal_commutes]
      change ((cyclotomicGalEquiv p).symm w) (quadGaussElem p) = -quadGaussElem p
      rw [cyclotomicGalEquiv_symm_quadGaussElem, hw]
      norm_num
    rw [hact] at hg
    simp only [AlgEquiv.one_apply] at hg
    have h2 : (2 : CyclotomicField p ℚ) * quadGaussElem p = 0 := by linear_combination -hg
    have hq0 : quadGaussElem p = 0 := (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have hsq := quadGaussElem_sq p hp2
    rw [hq0, zero_pow two_ne_zero] at hsq
    have hp_ne : (pStar p : CyclotomicField p ℚ) ≠ 0 := by
      rw [pStar_def]; push_cast
      exact mul_ne_zero (pow_ne_zero _ (by norm_num))
        (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    exact hp_ne hsq.symm
  refine ⟨hσw_ne, fun τ ↦ ?_⟩
  have hcard : Nat.card Gal(quadraticSubfield p/ℚ) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, finrank_quadraticSubfield p hp2]
  have hfin : Finite Gal(quadraticSubfield p/ℚ) :=
    Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype Gal(quadraticSubfield p/ℚ) := Fintype.ofFinite _
  have hcard_fintype : Fintype.card Gal(quadraticSubfield p/ℚ) = 2 := by
    rw [← Nat.card_eq_fintype_card, hcard]
  let S : Finset Gal(quadraticSubfield p/ℚ) := {1, σw}
  have hScard : S.card = 2 := Finset.card_pair hσw_ne.symm
  have hS_univ : S = Finset.univ :=
    Finset.eq_univ_of_card S (by rw [hScard, hcard_fintype])
  have hmem : τ ∈ S := by rw [hS_univ]; exact Finset.mem_univ τ
  simpa [S] using hmem

/-- Complex Galois action on $\sqrt{p^*}$: $\sigma_z(\sqrt{p^*}) = \eta_1(z)\sqrt{p^*}$. -/
theorem galSigma_sqrtPStar (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (z : (ZMod p)ˣ) :
    galSigma p z (sqrtPStar p) =
      (quadraticChar (ZMod p) (z : ZMod p) : ℂ) * sqrtPStar p := by
  rw [← gaussSum_quadraticChar_zmod_eq_sqrtPStar p hp2, gaussSum, map_sum]
  simp only [map_mul, MulChar.ringHomComp_apply, eq_intCast, map_intCast,
    galSigma_stdAddChar]
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft₀ (z : ZMod p) z.ne_zero) _ _ fun u ↦ ?_
  change ((quadraticChar (ZMod p) u : ℤ) : ℂ) * ZMod.stdAddChar ((z : ZMod p) * u) =
    (quadraticChar (ZMod p) (z : ZMod p) : ℂ) *
      (((quadraticChar (ZMod p) ((z : ZMod p) * u) : ℤ) : ℂ) *
        ZMod.stdAddChar ((z : ZMod p) * u))
  have hchar : (quadraticChar (ZMod p) u : ℂ) =
      (quadraticChar (ZMod p) (z : ZMod p) : ℂ) *
        (quadraticChar (ZMod p) ((z : ZMod p) * u) : ℂ) := by
    rw [map_mul (quadraticChar (ZMod p)), Int.cast_mul, ← mul_assoc, ← Int.cast_mul, ← sq]
    have hsq : quadraticChar (ZMod p) (z : ZMod p) ^ 2 = 1 :=
      quadraticChar_sq_one z.ne_zero
    rw [hsq, Int.cast_one, one_mul]
  rw [hchar, mul_assoc]

/-- Complex Galois action on powers $\sqrt{p^*}^m$:
$\sigma_z(\sqrt{p^*}^m) = \eta_1(z)^m \sqrt{p^*}^m$. -/
theorem galSigma_sqrtPStar_pow (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (z : (ZMod p)ˣ) (m : ℕ) :
    galSigma p z (sqrtPStar p ^ m) =
      (quadraticChar (ZMod p) (z : ZMod p) : ℂ) ^ m * sqrtPStar p ^ m := by
  rw [map_pow, galSigma_sqrtPStar p hp2 z, mul_pow]

/-- For even $m$, $\sqrt{p^*}^m$ is fixed by every $\sigma_z$. -/
theorem galSigma_sqrtPStar_pow_of_even (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (z : (ZMod p)ˣ)
    {m : ℕ} (hm : Even m) :
    galSigma p z (sqrtPStar p ^ m) = sqrtPStar p ^ m := by
  rw [galSigma_sqrtPStar_pow p hp2 z m]
  have h1 : quadraticChar (ZMod p) (z : ZMod p) ^ m = 1 := by
    obtain ⟨r, rfl⟩ := hm
    rw [← two_mul, pow_mul, quadraticChar_sq_one z.ne_zero, one_pow]
  rw [← Int.cast_pow, h1, Int.cast_one, one_mul]

end CyclotomicFieldLe1

end Papers.arxiv_2510_25578
