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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

import PaperLib.NumberTheory.ArithmeticHyperbolic.MaximalRealCyclotomic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.NumberTheory.Cyclotomic.Adjoin
import TauCeti.NumberTheory.NumberField.Cyclotomic.MaximalRealSubfield

/-!
# Maximal Real Cyclotomic Subfield and Galois Conjugates of $2\cos(2\pi/p)$

Formalization of the maximal real cyclotomic Galois correspondence and conjugate root
factorization for $2\cos(2\pi/p)$ from Tarek Emmrich and Stefan Kunis, *Real and finite field
versions of Chebotarev's theorem* (`arXiv:2506.02947`, version dated `2025-09-30`, Section 3).

For an odd prime $p \ne 2$, let $\omega_p = e^{2\pi i/p}$ and $\rho_p = \omega_p + \omega_p^{-1} =
2\cos(2\pi/p)$ with minimal polynomial $P(X) \in \mathbb{Q}[X]$ of degree $(p - 1)/2$. Under the
Galois correspondence for $\mathbb{Q}(\omega_p)/\mathbb{Q}$, the conjugation subgroup $H = \{1, -1\}
\le (\mathbb{Z}/p\mathbb{Z})^\times$ fixes the maximal real subfield $\mathbb{Q}(\rho_p)$ of
degree $(p - 1)/2$ over $\mathbb{Q}$ and cyclic Galois group $(\mathbb{Z}/p\mathbb{Z})^\times / H
\cong \mathbb{Z}_{(p-1)/2}$, and $P(X)$ splits over $\mathbb{R}$ as
$\prod_{j=1}^{(p-1)/2} (X - 2\cos(2\pi j/p))$.

## Main declarations

- `Papers.arxiv_2506_02947.realCyclotomicGen`,
  `Papers.arxiv_2506_02947.realCyclotomicGen_def`,
  `Papers.arxiv_2506_02947.ofReal_realCyclotomicGen`,
  `Papers.arxiv_2506_02947.isIntegral_realCyclotomicGen`,
  `Papers.arxiv_2506_02947.isIntegral_rat_realCyclotomicGen`.
- `Papers.arxiv_2506_02947.realCyclotomicMinpoly`,
  `Papers.arxiv_2506_02947.realCyclotomicMinpoly_def`,
  `Papers.arxiv_2506_02947.monic_realCyclotomicMinpoly`,
  `Papers.arxiv_2506_02947.ne_zero_realCyclotomicMinpoly`,
  `Papers.arxiv_2506_02947.irreducible_realCyclotomicMinpoly`,
  `Papers.arxiv_2506_02947.aeval_realCyclotomicMinpoly`,
  `Papers.arxiv_2506_02947.map_minpoly_int_realCyclotomicGen`,
  `Papers.arxiv_2506_02947.natDegree_realCyclotomicMinpoly`,
  `Papers.arxiv_2506_02947.natDegree_minpoly_int_realCyclotomicGen`.
- `Papers.arxiv_2506_02947.isRoot_realCyclotomicMinpoly_two_mul_cos_of_not_dvd`,
  `Papers.arxiv_2506_02947.isRoot_realCyclotomicMinpoly_two_mul_cos`,
  `Papers.arxiv_2506_02947.strictAntiOn_two_mul_cos_Icc`,
  `Papers.arxiv_2506_02947.two_mul_cos_mem_Ioo`,
  `Papers.arxiv_2506_02947.two_mul_cos_ne_zero`,
  `Papers.arxiv_2506_02947.map_realCyclotomicMinpoly_eq_prod`.
- `Papers.arxiv_2506_02947.realCyclotomicConjSubgroup`,
  `Papers.arxiv_2506_02947.realCyclotomicSubfield`,
  `Papers.arxiv_2506_02947.coe_zpowers_neg_one_zmod`,
  `Papers.arxiv_2506_02947.toSubfield_realCyclotomicSubfield`,
  `Papers.arxiv_2506_02947.natCard_realCyclotomicConjSubgroup`,
  `Papers.arxiv_2506_02947.finrank_realCyclotomicSubfield_top`,
  `Papers.arxiv_2506_02947.realCyclotomicSubfield_eq_adjoin_add_inv`,
  `Papers.arxiv_2506_02947.finrank_realCyclotomicSubfield`,
  `Papers.arxiv_2506_02947.bot_lt_realCyclotomicSubfield`,
  `Papers.arxiv_2506_02947.realCyclotomicSubfield_lt_top`,
  `Papers.arxiv_2506_02947.realCyclotomicGalEquivQuot`,
  `Papers.arxiv_2506_02947.isCyclic_quot_zpowers_neg_one`,
  `Papers.arxiv_2506_02947.card_quot_zpowers_neg_one`,
  `Papers.arxiv_2506_02947.isCyclic_gal_realCyclotomicSubfield`,
  `Papers.arxiv_2506_02947.card_gal_realCyclotomicSubfield`,
  `Papers.arxiv_2506_02947.nonempty_mulEquiv_gal_realCyclotomicSubfield`.

## Source correspondence

Corresponds to `main.tex`, Section 3 (`\label{sect:real}`,
`lines 359–373`):
- Subfield tower $\mathbb{Q} \subsetneq \mathrm{Fix}(H) \subsetneq \mathbb{Q}(\omega_p)$, degree
  $(p - 1)/2$, and cyclic quotient Galois group $(\mathbb{Z}/p\mathbb{Z})^\times / H \cong
  \mathbb{Z}_{(p-1)/2}$ (`lines 359–366`):
  `Papers.arxiv_2506_02947.realCyclotomicConjSubgroup`,
  `Papers.arxiv_2506_02947.realCyclotomicSubfield`,
  `Papers.arxiv_2506_02947.realCyclotomicSubfield_eq_adjoin_add_inv`,
  `Papers.arxiv_2506_02947.finrank_realCyclotomicSubfield`,
  `Papers.arxiv_2506_02947.bot_lt_realCyclotomicSubfield`,
  `Papers.arxiv_2506_02947.realCyclotomicSubfield_lt_top`,
  `Papers.arxiv_2506_02947.realCyclotomicGalEquivQuot`,
  `Papers.arxiv_2506_02947.isCyclic_quot_zpowers_neg_one`,
  `Papers.arxiv_2506_02947.card_quot_zpowers_neg_one`,
  `Papers.arxiv_2506_02947.nonempty_mulEquiv_gal_realCyclotomicSubfield`.
- Conjugates $2\cos(2\pi j/p)$ ($1 \le j \le (p-1)/2$) and product factorization of $P(X)$
  (`lines 366–373`):
  `Papers.arxiv_2506_02947.isRoot_realCyclotomicMinpoly_two_mul_cos`,
  `Papers.arxiv_2506_02947.strictAntiOn_two_mul_cos_Icc`,
  `Papers.arxiv_2506_02947.map_realCyclotomicMinpoly_eq_prod`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_02947

open Polynomial IntermediateField IsCyclotomicExtension.Rat
open scoped NumberField

section RealCyclotomicGen

/-- The maximal real cyclotomic generator $\rho_p = 2\cos(2\pi/p) \in \mathbb{R}$. -/
noncomputable def realCyclotomicGen (p : ℕ) : ℝ :=
  2 * Real.cos (2 * Real.pi / p)

/-- Definitional unfolding of `Papers.arxiv_2506_02947.realCyclotomicGen`. -/
theorem realCyclotomicGen_def (p : ℕ) :
    realCyclotomicGen p = 2 * Real.cos (2 * Real.pi / p) :=
  (rfl)

/-- Viewing `realCyclotomicGen p` inside $\mathbb{C}$ gives $e^{2\pi i/p} + (e^{2\pi i/p})^{-1}$.
-/
theorem ofReal_realCyclotomicGen (p : ℕ) :
    (realCyclotomicGen p : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I / p) +
        (Complex.exp (2 * Real.pi * Complex.I / p))⁻¹ := by
  rw [realCyclotomicGen_def, ← IsCyclotomicExtension.two_cos_two_pi_div_eq_exp_add_inv p]
  push_cast
  simp

/-- `realCyclotomicGen p` is an algebraic integer for every $p \in \mathbb{N}$. -/
theorem isIntegral_realCyclotomicGen (p : ℕ) : IsIntegral ℤ (realCyclotomicGen p) := by
  by_cases hp0 : p = 0
  · subst hp0
    have h0 : realCyclotomicGen 0 = 2 := by
      simp [realCyclotomicGen_def]
    rw [h0]
    exact ⟨Polynomial.X - 2, by
      rw [show (2 : ℤ[X]) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm]
      exact Polynomial.monic_X_sub_C 2, by simp⟩
  · set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
    have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp0
    have hζ_int : IsIntegral ℤ ζ := hζ.isIntegral (Nat.pos_of_ne_zero hp0)
    have hζinv_eq : ζ⁻¹ = ζ ^ (p - 1) := by
      apply mul_left_cancel₀ (hζ.ne_zero hp0)
      rw [mul_inv_cancel₀ (hζ.ne_zero hp0), ← pow_succ',
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hp0), hζ.pow_eq_one]
    let incl : ℝ →ₐ[ℤ] ℂ :=
      { toFun := Complex.ofReal
        map_one' := Complex.ofReal_one
        map_mul' := Complex.ofReal_mul
        map_zero' := Complex.ofReal_zero
        map_add' := Complex.ofReal_add
        commutes' := fun n ↦ by simp }
    have hintC : IsIntegral ℤ (incl (realCyclotomicGen p)) := by
      change IsIntegral ℤ (realCyclotomicGen p : ℂ)
      rw [ofReal_realCyclotomicGen p, hζinv_eq]
      exact hζ_int.add (hζ_int.pow _)
    exact (isIntegral_algHom_iff incl Complex.ofReal_injective).mp hintC

/-- `realCyclotomicGen p` is integral over $\mathbb{Q}$. -/
theorem isIntegral_rat_realCyclotomicGen (p : ℕ) : IsIntegral ℚ (realCyclotomicGen p) :=
  (isIntegral_realCyclotomicGen p).tower_top

/-- The minimal polynomial $P(X) \in \mathbb{Q}[X]$ of $2\cos(2\pi/p)$ over $\mathbb{Q}$. -/
noncomputable def realCyclotomicMinpoly (p : ℕ) : ℚ[X] :=
  minpoly ℚ (realCyclotomicGen p)

/-- Definitional unfolding of `Papers.arxiv_2506_02947.realCyclotomicMinpoly`. -/
theorem realCyclotomicMinpoly_def (p : ℕ) :
    realCyclotomicMinpoly p = minpoly ℚ (realCyclotomicGen p) :=
  (rfl)

/-- `realCyclotomicMinpoly p` is monic. -/
theorem monic_realCyclotomicMinpoly (p : ℕ) : (realCyclotomicMinpoly p).Monic :=
  minpoly.monic (isIntegral_rat_realCyclotomicGen p)

/-- `realCyclotomicMinpoly p` is nonzero. -/
theorem ne_zero_realCyclotomicMinpoly (p : ℕ) : realCyclotomicMinpoly p ≠ 0 :=
  (monic_realCyclotomicMinpoly p).ne_zero

/-- `realCyclotomicMinpoly p` is irreducible over $\mathbb{Q}$. -/
theorem irreducible_realCyclotomicMinpoly (p : ℕ) : Irreducible (realCyclotomicMinpoly p) :=
  minpoly.irreducible (isIntegral_rat_realCyclotomicGen p)

/-- `realCyclotomicGen p` is a root of `realCyclotomicMinpoly p`. -/
theorem aeval_realCyclotomicMinpoly (p : ℕ) :
    Polynomial.aeval (realCyclotomicGen p) (realCyclotomicMinpoly p) = 0 :=
  minpoly.aeval ℚ (realCyclotomicGen p)

/-- The integral minimal polynomial of `realCyclotomicGen p` maps to `realCyclotomicMinpoly p`
over $\mathbb{Q}$. -/
theorem map_minpoly_int_realCyclotomicGen (p : ℕ) :
    (minpoly ℤ (realCyclotomicGen p)).map (algebraMap ℤ ℚ) = realCyclotomicMinpoly p := by
  rw [realCyclotomicMinpoly_def]
  exact (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (isIntegral_realCyclotomicGen p)).symm

/-- For an odd prime $p \ne 2$, the degree of `realCyclotomicMinpoly p` is $(p - 1)/2$. -/
theorem natDegree_realCyclotomicMinpoly {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (realCyclotomicMinpoly p).natDegree = (p - 1) / 2 := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  let K := ℚ⟮2 * Complex.cos (2 * Real.pi / p)⟯
  let g : K := ⟨2 * Complex.cos (2 * Real.pi / p),
    IntermediateField.mem_adjoin_simple_self ℚ _⟩
  have hcoe : (realCyclotomicGen p : ℂ) = 2 * Complex.cos (2 * Real.pi / p) := by
    rw [realCyclotomicGen_def]
    push_cast
    simp
  have hmin_eq_C :
      realCyclotomicMinpoly p = minpoly ℚ (2 * Complex.cos (2 * Real.pi / (p : ℂ))) := by
    rw [realCyclotomicMinpoly_def, ← hcoe]
    exact (minpoly.algHom_eq (IsScalarTower.toAlgHom ℚ ℝ ℂ)
      (algebraMap ℝ ℂ).injective (realCyclotomicGen p)).symm
  have hmin_eq_K : minpoly ℚ g = minpoly ℚ (2 * Complex.cos (2 * Real.pi / (p : ℂ))) :=
    (minpoly.algHom_eq K.val Subtype.val_injective g).symm
  have hg_int : IsIntegral ℚ g := by
    rw [← isIntegral_algHom_iff K.val Subtype.val_injective]
    change IsIntegral ℚ (2 * Complex.cos (2 * Real.pi / (p : ℂ)))
    rw [← hcoe]
    exact (isIntegral_rat_realCyclotomicGen p).map (IsScalarTower.toAlgHom ℚ ℝ ℂ)
  have htop : (⊤ : IntermediateField ℚ K) = ℚ⟮g⟯ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_top, IntermediateField.lift_adjoin_simple]
  have hfin_eq : Module.finrank ℚ K = (realCyclotomicMinpoly p).natDegree := by
    rw [← IntermediateField.finrank_top', htop, IntermediateField.adjoin.finrank hg_int,
      hmin_eq_K, ← hmin_eq_C]
  have hK_int : IsIntegral ℚ (2 * Complex.cos (2 * Real.pi / (p : ℂ))) := by
    rw [← hcoe]
    exact (isIntegral_rat_realCyclotomicGen p).map (IsScalarTower.toAlgHom ℚ ℝ ℂ)
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hK_int
  let : NumberField K := {}
  have hrank : Module.finrank ℤ (𝓞 K) = (p - 1) / 2 := by
    rw [Module.finrank_eq_card_basis
        (IsCyclotomicExtension.twoCosIntegralPowerBasis hp hp_odd).basis,
      IsCyclotomicExtension.twoCosIntegralPowerBasis_dim]
    exact Fintype.card_fin _
  rw [← hfin_eq, ← NumberField.RingOfIntegers.rank K, hrank]

/-- For an odd prime $p \ne 2$, the integral minimal polynomial of `realCyclotomicGen p` also has
degree $(p - 1)/2$. -/
theorem natDegree_minpoly_int_realCyclotomicGen {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (minpoly ℤ (realCyclotomicGen p)).natDegree = (p - 1) / 2 := by
  have hm : (minpoly ℤ (realCyclotomicGen p)).Monic :=
    minpoly.monic (isIntegral_realCyclotomicGen p)
  rw [← hm.natDegree_map (algebraMap ℤ ℚ), map_minpoly_int_realCyclotomicGen,
    natDegree_realCyclotomicMinpoly hp hp2]

end RealCyclotomicGen

section ConjugatesAndProduct

private lemma two_mul_cos_eq_exp_add_inv (p j : ℕ) :
    ((2 * Real.cos (2 * j * Real.pi / p) : ℝ) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I / p) ^ j +
        ((Complex.exp (2 * Real.pi * Complex.I / p))⁻¹) ^ j := by
  have hcos : ((2 * Real.cos (2 * j * Real.pi / p) : ℝ) : ℂ) =
      2 * Complex.cos (2 * j * Real.pi / p) := by
    push_cast
    simp
  rw [hcos, Complex.cos, ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have h1 : (j : ℂ) * (2 * Real.pi * Complex.I / p) = (2 * j * Real.pi / p : ℂ) * Complex.I := by
    ring
  have h2 : (j : ℂ) * -(2 * Real.pi * Complex.I / p) = -(2 * j * Real.pi / p : ℂ) * Complex.I := by
    ring
  rw [h1, h2]
  ring

/-- For any prime $p$ and any $j \in \mathbb{N}$ not divisible by $p$, $2\cos(2\pi j/p)$ is a root
of `realCyclotomicMinpoly p` over $\mathbb{R}$. -/
theorem isRoot_realCyclotomicMinpoly_two_mul_cos_of_not_dvd {p : ℕ} (hp : p.Prime) {j : ℕ}
    (hj : ¬ p ∣ j) :
    ((realCyclotomicMinpoly p).map (algebraMap ℚ ℝ)).IsRoot
      (2 * Real.cos (2 * j * Real.pi / p)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
  apply (algebraMap ℝ ℂ).injective
  rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
  change Polynomial.aeval ((2 * Real.cos (2 * j * Real.pi / p) : ℝ) : ℂ)
    (realCyclotomicMinpoly p) = 0
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  let K := ℚ⟮ζ⟯
  have : IsCyclotomicExtension {p} ℚ K := hζ.isCyclotomicExtension_adjoin_singleton
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {p} ℚ K
  let : NumberField K := {}
  let ζK : K := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
  have hζK_pow : ζK ^ p = 1 := Subtype.ext hζ.pow_eq_one
  let ρK : K := ζK + ζK⁻¹
  have hρK_coe : K.val ρK = (IsScalarTower.toAlgHom ℚ ℝ ℂ) (realCyclotomicGen p) := by
    change ζ + ζ⁻¹ = (realCyclotomicGen p : ℂ)
    exact (ofReal_realCyclotomicGen p).symm
  have haeval_ρK : Polynomial.aeval ρK (realCyclotomicMinpoly p) = 0 := by
    apply Subtype.ext
    change K.val (Polynomial.aeval ρK (realCyclotomicMinpoly p)) = 0
    have h1 := Polynomial.aeval_algHom_apply K.val ρK (realCyclotomicMinpoly p)
    have h2 := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ)
      (realCyclotomicGen p) (realCyclotomicMinpoly p)
    rw [← h1, hρK_coe, h2, aeval_realCyclotomicMinpoly, map_zero]
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime j (hp.coprime_iff_not_dvd.mpr hj).symm
  let σ : Gal(K/ℚ) := (galEquivZMod p K).symm u
  have hσζ : σ ζK = ζK ^ j := by
    rw [galEquivZMod_apply_of_pow_eq p K σ hζK_pow, MulEquiv.apply_symm_apply]
    have hval : (u : ZMod p).val = j % p := by
      simp [u, ZMod.coe_unitOfCoprime]
    rw [hval]
    conv_rhs => rw [← Nat.div_add_mod j p, pow_add, pow_mul, hζK_pow, one_pow, one_mul]
  have hσρ : K.val (σ ρK) = ((2 * Real.cos (2 * j * Real.pi / p) : ℝ) : ℂ) := by
    have h1 : σ ρK = ζK ^ j + (ζK⁻¹) ^ j := by
      change σ (ζK + ζK⁻¹) = ζK ^ j + (ζK⁻¹) ^ j
      rw [map_add, map_inv₀, hσζ, inv_pow]
    rw [h1, map_add, map_pow, map_pow, map_inv₀]
    exact (two_mul_cos_eq_exp_add_inv p j).symm
  have haeval_σ : Polynomial.aeval (σ ρK) (realCyclotomicMinpoly p) = 0 := by
    have h := Polynomial.aeval_algHom_apply σ.toAlgHom ρK (realCyclotomicMinpoly p)
    rw [AlgEquiv.coe_toAlgHom] at h
    rw [h, haeval_ρK, map_zero]
  rw [← hσρ, Polynomial.aeval_algHom_apply K.val (σ ρK), haeval_σ, map_zero]

/-- For a prime $p$ and $j \in \{1, \dots, (p - 1)/2\}$, $2\cos(2\pi j/p)$ is a root of
`realCyclotomicMinpoly p` over $\mathbb{R}$. -/
theorem isRoot_realCyclotomicMinpoly_two_mul_cos {p : ℕ} (hp : p.Prime) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 ((p - 1) / 2)) :
    ((realCyclotomicMinpoly p).map (algebraMap ℚ ℝ)).IsRoot
      (2 * Real.cos (2 * j * Real.pi / p)) := by
  rw [Finset.mem_Icc] at hj
  refine isRoot_realCyclotomicMinpoly_two_mul_cos_of_not_dvd hp fun hdvd ↦ ?_
  have hle : p ≤ j := Nat.le_of_dvd (by omega) hdvd
  omega

/-- On $\{1, \dots, (p - 1)/2\}$, the map $j \mapsto 2\cos(2\pi j/p)$ is strictly decreasing. -/
theorem strictAntiOn_two_mul_cos_Icc (p : ℕ) :
    StrictAntiOn (fun j : ℕ ↦ 2 * Real.cos (2 * j * Real.pi / p))
      (Finset.Icc 1 ((p - 1) / 2)) := by
  intro i hi j hj hij
  simp only [Finset.mem_coe, Finset.mem_Icc] at hi hj
  have hp3 : 3 ≤ p := by omega
  have hp_pos : (0 : ℝ) < p := by positivity
  have hi0 : 0 ≤ 2 * (i : ℝ) * Real.pi / p := by positivity
  have hjpi : 2 * (j : ℝ) * Real.pi / p ≤ Real.pi := by
    have h2j : (2 * j : ℝ) ≤ p := by exact_mod_cast (by omega : 2 * j ≤ p)
    calc 2 * (j : ℝ) * Real.pi / p = (2 * j : ℝ) / p * Real.pi := by ring
      _ ≤ 1 * Real.pi := by gcongr; exact div_le_one_of_le₀ h2j hp_pos.le
      _ = Real.pi := one_mul _
  have hlt : 2 * (i : ℝ) * Real.pi / p < 2 * (j : ℝ) * Real.pi / p := by
    have hij' : (i : ℝ) < j := Nat.cast_lt.mpr hij
    gcongr
  exact mul_lt_mul_of_pos_left
    (Real.strictAntiOn_cos ⟨hi0, le_trans hlt.le hjpi⟩ ⟨le_trans hi0 hlt.le, hjpi⟩ hlt)
    (by norm_num)

/-- For $j \in \{1, \dots, (p - 1)/2\}$, $2\cos(2\pi j/p) \in (-2, 2)$. -/
theorem two_mul_cos_mem_Ioo {p j : ℕ} (hj : j ∈ Finset.Icc 1 ((p - 1) / 2)) :
    2 * Real.cos (2 * j * Real.pi / p) ∈ Set.Ioo (-2) 2 := by
  rw [Finset.mem_Icc] at hj
  have hp3 : 3 ≤ p := by omega
  have hp_pos : (0 : ℝ) < p := by positivity
  have hpos : 0 < 2 * (j : ℝ) * Real.pi / p := by
    have hj1 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    positivity
  have hlt_pi : 2 * (j : ℝ) * Real.pi / p < Real.pi := by
    have h2j : (2 * j : ℝ) < p := by exact_mod_cast (by omega : 2 * j < p)
    calc 2 * (j : ℝ) * Real.pi / p = (2 * j : ℝ) / p * Real.pi := by ring
      _ < 1 * Real.pi := by gcongr; exact (div_lt_one hp_pos).mpr h2j
      _ = Real.pi := one_mul _
  have hcos_lt : Real.cos (2 * j * Real.pi / p) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, hlt_pi.le⟩ hpos
  have hcos_gt : -1 < Real.cos (2 * j * Real.pi / p) := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨hpos.le, hlt_pi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hlt_pi
  exact ⟨by linarith, by linarith⟩

/-- For a prime $p$ and $j \in \{1, \dots, (p - 1)/2\}$, $2\cos(2\pi j/p) \ne 0$. -/
theorem two_mul_cos_ne_zero {p : ℕ} (hp : p.Prime) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 ((p - 1) / 2)) :
    2 * Real.cos (2 * j * Real.pi / p) ≠ 0 := by
  intro h0
  rw [mul_eq_zero, or_iff_right (by norm_num)] at h0
  rw [Finset.mem_Icc] at hj
  have hp3 : 3 ≤ p := by omega
  have hp_pos : (0 : ℝ) < p := by positivity
  have hpos : 0 < 2 * (j : ℝ) * Real.pi / p := by
    have hj1 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    positivity
  have hlt_pi : 2 * (j : ℝ) * Real.pi / p < Real.pi := by
    have h2j : (2 * j : ℝ) < p := by exact_mod_cast (by omega : 2 * j < p)
    calc 2 * (j : ℝ) * Real.pi / p = (2 * j : ℝ) / p * Real.pi := by ring
      _ < 1 * Real.pi := by gcongr; exact (div_lt_one hp_pos).mpr h2j
      _ = Real.pi := one_mul _
  have hpi2 : 2 * (j : ℝ) * Real.pi / p = Real.pi / 2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Real.strictAntiOn_cos ⟨hpos.le, hlt_pi.le⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hlt
      rw [h0, Real.cos_pi_div_two] at this
      exact lt_irrefl 0 this
    · have := Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨hpos.le, hlt_pi.le⟩ hgt
      rw [h0, Real.cos_pi_div_two] at this
      exact lt_irrefl 0 this
  have h4j : (4 * j : ℝ) = p := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp at hpi2
    nlinarith
  have h4j_nat : 4 * j = p := by exact_mod_cast h4j
  have hdvd : 2 ∣ p := ⟨2 * j, by omega⟩
  rcases hp.eq_one_or_self_of_dvd 2 hdvd with h | h <;> omega

/-- Over $\mathbb{R}$, for an odd prime $p \ne 2$, `realCyclotomicMinpoly p` factors as
$\prod_{j=1}^{(p-1)/2} (X - 2\cos(2\pi j/p))$. -/
theorem map_realCyclotomicMinpoly_eq_prod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (realCyclotomicMinpoly p).map (algebraMap ℚ ℝ) =
      ∏ j ∈ Finset.Icc 1 ((p - 1) / 2),
        (Polynomial.X - Polynomial.C (2 * Real.cos (2 * j * Real.pi / p))) := by
  let f : ℕ → ℝ := fun j ↦ 2 * Real.cos (2 * j * Real.pi / p)
  let S : Finset ℕ := Finset.Icc 1 ((p - 1) / 2)
  let Pℝ : ℝ[X] := (realCyclotomicMinpoly p).map (algebraMap ℚ ℝ)
  have hP_monic : Pℝ.Monic := (monic_realCyclotomicMinpoly p).map _
  have hP_ne : Pℝ ≠ 0 := hP_monic.ne_zero
  have hP_deg : Pℝ.natDegree = (p - 1) / 2 := by
    dsimp only [Pℝ]
    rw [(monic_realCyclotomicMinpoly p).natDegree_map, natDegree_realCyclotomicMinpoly hp hp2]
  have hinj : Set.InjOn f S := (strictAntiOn_two_mul_cos_Icc p).injOn
  have hcard : (S.image f).card = (p - 1) / 2 := by
    rw [Finset.card_image_of_injOn hinj]
    simp [S]
  have hroots : Pℝ.roots = (S.image f).val := by
    refine Polynomial.roots_eq_of_degree_eq_card ?_ ?_
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      exact (isRoot_realCyclotomicMinpoly_two_mul_cos hp hj).eq_zero
    · rw [hcard, Polynomial.degree_eq_natDegree hP_ne, hP_deg]
  have hsplits : Pℝ.Splits := by
    rw [Polynomial.splits_iff_card_roots, hroots, Finset.card_val, hcard, hP_deg]
  have hprod := hsplits.eq_prod_roots_of_monic hP_monic
  rw [hroots, ← Finset.prod_eq_multiset_prod, Finset.prod_image (fun a ha b hb h ↦ hinj ha hb h)]
    at hprod
  exact hprod

end ConjugatesAndProduct

section GaloisCorrespondence

/-- The order-two conjugation subgroup $\{1, \sigma_{-1}\} \le \mathrm{Gal}(K/\mathbb{Q})$
generated by the cyclotomic automorphism corresponding to $-1 \in (\mathbb{Z}/p\mathbb{Z})^\times$.
-/
noncomputable def realCyclotomicConjSubgroup (p : ℕ) [NeZero p] (K : Type*) [Field K]
    [NumberField K] [IsCyclotomicExtension {p} ℚ K] : Subgroup Gal(K/ℚ) :=
  Subgroup.zpowers ((galEquivZMod p K).symm (-1 : (ZMod p)ˣ))

/-- Definitional unfolding of `Papers.arxiv_2506_02947.realCyclotomicConjSubgroup`. -/
theorem realCyclotomicConjSubgroup_def (p : ℕ) [NeZero p] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] :
    realCyclotomicConjSubgroup p K =
      Subgroup.zpowers ((galEquivZMod p K).symm (-1 : (ZMod p)ˣ)) :=
  (rfl)

/-- The fixed intermediate field of `realCyclotomicConjSubgroup p K` inside the $p$-th cyclotomic
field $K$. -/
noncomputable def realCyclotomicSubfield (p : ℕ) [NeZero p] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] : IntermediateField ℚ K :=
  IntermediateField.fixedField (realCyclotomicConjSubgroup p K)

/-- Definitional unfolding of `Papers.arxiv_2506_02947.realCyclotomicSubfield`. -/
theorem realCyclotomicSubfield_def (p : ℕ) [NeZero p] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] :
    realCyclotomicSubfield p K =
      IntermediateField.fixedField (realCyclotomicConjSubgroup p K) :=
  (rfl)

/-- As a subset of $(\mathbb{Z}/p\mathbb{Z})^\times$, the cyclic subgroup generated by $-1$ is
$\{1, -1\}$. -/
theorem coe_zpowers_neg_one_zmod (p : ℕ) :
    (Subgroup.zpowers (-1 : (ZMod p)ˣ) : Set (ZMod p)ˣ) = {1, -1} := by
  ext u
  simp only [SetLike.mem_coe, Subgroup.mem_zpowers_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, rfl⟩
    rcases Int.even_or_odd k with hk | hk
    · left; exact hk.neg_one_zpow
    · right; exact hk.neg_one_zpow
  · rintro (rfl | rfl)
    · exact ⟨0, zpow_zero _⟩
    · exact ⟨1, zpow_one _⟩

private theorem orderOf_neg_one_zmod_units {p : ℕ} (hp2 : 2 < p) :
    orderOf (-1 : (ZMod p)ˣ) = 2 := by
  refine orderOf_eq_prime (by simp) ?_
  intro h
  have h1 : (-1 : ZMod p) = 1 := congrArg Units.val h
  have h2 : (2 : ZMod p) = 0 := by linear_combination -h1
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  omega

/-- The underlying subfield of `realCyclotomicSubfield p K` equals
`NumberField.maximalRealSubfield K`. -/
theorem toSubfield_realCyclotomicSubfield (p : ℕ) [NeZero p] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] :
    (realCyclotomicSubfield p K).toSubfield = NumberField.maximalRealSubfield K := by
  rw [realCyclotomicSubfield_def, realCyclotomicConjSubgroup_def]
  exact TauCeti.IsCyclotomicExtension.Rat.toSubfield_fixedField_zpowers_galEquivZMod_symm_neg_one
    p K

/-- For $2 < p$, `realCyclotomicConjSubgroup p K` has order $2$. -/
theorem natCard_realCyclotomicConjSubgroup {p : ℕ} [NeZero p] (hp2 : 2 < p) (K : Type*)
    [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] :
    Nat.card (realCyclotomicConjSubgroup p K) = 2 := by
  rw [realCyclotomicConjSubgroup_def, Nat.card_zpowers, MulEquiv.orderOf_eq,
    orderOf_neg_one_zmod_units hp2]

/-- For $2 < p$, $[K : \mathrm{Fix}(H)] = 2$. -/
theorem finrank_realCyclotomicSubfield_top {p : ℕ} [NeZero p] (hp2 : 2 < p) (K : Type*)
    [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] :
    Module.finrank (realCyclotomicSubfield p K) K = 2 := by
  rw [realCyclotomicSubfield_def, IntermediateField.finrank_fixedField_eq_card]
  exact natCard_realCyclotomicConjSubgroup hp2 K

/-- For $2 < p$, `realCyclotomicSubfield p K` is generated over $\mathbb{Q}$ by
$\zeta + \zeta^{-1}$ for any primitive $p$-th root of unity $\zeta \in K$. -/
theorem realCyclotomicSubfield_eq_adjoin_add_inv {p : ℕ} [NeZero p] (hp2 : 2 < p) (K : Type*)
    [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) :
    realCyclotomicSubfield p K = ℚ⟮ζ + ζ⁻¹⟯ := by
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  let τ : Gal(K/ℚ) := (galEquivZMod p K).symm (-1 : (ZMod p)ˣ)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (NeZero.ne p)
  have hτζ : τ ζ = ζ⁻¹ := by
    rw [galEquivZMod_apply_of_pow_eq p K τ hζ.pow_eq_one, MulEquiv.apply_symm_apply]
    have hval : ((-1 : (ZMod p)ˣ) : ZMod p).val = p - 1 := by
      have : Fact (1 < p) := ⟨by omega⟩
      rw [Units.val_neg, Units.val_one, ZMod.neg_val, ZMod.val_one]
      simp
    rw [hval]
    apply mul_left_cancel₀ hζ0
    rw [mul_inv_cancel₀ hζ0, ← pow_succ', Nat.sub_add_cancel (by omega), hζ.pow_eq_one]
  have hfix : (ℚ⟮ζ + ζ⁻¹⟯).fixingSubgroup = realCyclotomicConjSubgroup p K := by
    apply le_antisymm
    · intro σ hσ
      rw [IntermediateField.fixingSubgroup_adjoin_simple, MulAction.mem_stabilizer_iff] at hσ
      change σ (ζ + ζ⁻¹) = ζ + ζ⁻¹ at hσ
      rw [map_add, map_inv₀] at hσ
      have hσ0 : σ ζ ≠ 0 := by
        intro h0
        apply hζ0
        exact σ.injective (h0.trans (map_zero σ).symm)
      have hmul : (σ ζ - ζ) * (σ ζ - ζ⁻¹) = 0 := by
        have h1 : σ ζ * (σ ζ)⁻¹ = 1 := mul_inv_cancel₀ hσ0
        have h2 : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ0
        calc (σ ζ - ζ) * (σ ζ - ζ⁻¹)
          _ = σ ζ * (σ ζ + (σ ζ)⁻¹) - σ ζ * (ζ + ζ⁻¹) - σ ζ * (σ ζ)⁻¹ + ζ * ζ⁻¹ := by ring
          _ = σ ζ * (ζ + ζ⁻¹) - σ ζ * (ζ + ζ⁻¹) - 1 + 1 := by rw [hσ, h1, h2]
          _ = 0 := by ring
      have hQtop : ℚ⟮ζ⟯ = (⊤ : IntermediateField ℚ K) :=
        IntermediateField.adjoin_eq_top_of_algebra ℚ _
          (IsCyclotomicExtension.adjoin_primitive_root_eq_top (A := ℚ) hζ)
      rcases mul_eq_zero.mp hmul with h1 | h2
      · have hσζ : σ ζ = ζ := sub_eq_zero.mp h1
        have hσ_eq_one : σ = 1 := by
          have hmem_fix : σ ∈ (ℚ⟮ζ⟯).fixingSubgroup := by
            rw [IntermediateField.fixingSubgroup_adjoin_simple, MulAction.mem_stabilizer_iff]
            exact hσζ
          rw [hQtop, IntermediateField.fixingSubgroup_top, Subgroup.mem_bot] at hmem_fix
          exact hmem_fix
        rw [hσ_eq_one]
        exact Subgroup.one_mem _
      · have hσζ : σ ζ = ζ⁻¹ := sub_eq_zero.mp h2
        have hσ_eq_τ : σ = τ := by
          have hmem_fix : τ⁻¹ * σ ∈ (ℚ⟮ζ⟯).fixingSubgroup := by
            rw [IntermediateField.fixingSubgroup_adjoin_simple, MulAction.mem_stabilizer_iff]
            change (τ⁻¹ * σ) ζ = ζ
            rw [AlgEquiv.mul_apply, hσζ, AlgEquiv.aut_inv, ← hτζ, AlgEquiv.symm_apply_apply]
          rw [hQtop, IntermediateField.fixingSubgroup_top, Subgroup.mem_bot] at hmem_fix
          exact (eq_of_inv_mul_eq_one hmem_fix).symm
        rw [hσ_eq_τ, realCyclotomicConjSubgroup_def]
        exact Subgroup.mem_zpowers τ
    · rw [realCyclotomicConjSubgroup_def, Subgroup.zpowers_le,
        IntermediateField.fixingSubgroup_adjoin_simple, MulAction.mem_stabilizer_iff]
      change τ (ζ + ζ⁻¹) = ζ + ζ⁻¹
      rw [map_add, map_inv₀, hτζ, inv_inv, add_comm]
  rw [realCyclotomicSubfield_def, ← hfix, IsGalois.fixedField_fixingSubgroup]

/-- For an odd prime $p \ne 2$, $[\mathrm{Fix}(H) : \mathbb{Q}] = (p - 1)/2$. -/
theorem finrank_realCyclotomicSubfield {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] :
    Module.finrank ℚ (realCyclotomicSubfield p K) = (p - 1) / 2 := by
  have hp2_lt : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
  have hmul := Module.finrank_mul_finrank ℚ (realCyclotomicSubfield p K) K
  have htot : Module.finrank ℚ K = p - 1 := by
    rw [IsCyclotomicExtension.Rat.finrank p K, Nat.totient_prime hp]
  rw [finrank_realCyclotomicSubfield_top hp2_lt K, htot] at hmul
  omega

/-- For a prime $p > 3$, $\mathbb{Q} \subsetneq \mathrm{Fix}(H)$. -/
theorem bot_lt_realCyclotomicSubfield {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 < p)
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] :
    (⊥ : IntermediateField ℚ K) < realCyclotomicSubfield p K := by
  refine lt_of_le_of_ne bot_le fun h ↦ ?_
  have hp2 : p ≠ 2 := by omega
  have h5 : 5 ≤ p := by
    by_contra hlt
    have hp4 : p = 4 := by omega
    subst hp4
    exact absurd hp (by decide)
  have hfin := finrank_realCyclotomicSubfield hp hp2 K
  rw [← h, IntermediateField.finrank_bot] at hfin
  omega

/-- For $2 < p$, $\mathrm{Fix}(H) \subsetneq K$. -/
theorem realCyclotomicSubfield_lt_top {p : ℕ} [NeZero p] (hp2 : 2 < p) (K : Type*) [Field K]
    [NumberField K] [IsCyclotomicExtension {p} ℚ K] :
    realCyclotomicSubfield p K < ⊤ := by
  refine lt_of_le_of_ne le_top fun h ↦ ?_
  have hmul := Module.finrank_mul_finrank ℚ (realCyclotomicSubfield p K) K
  rw [finrank_realCyclotomicSubfield_top hp2 K, h, IntermediateField.finrank_top'] at hmul
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  omega

/-- `realCyclotomicConjSubgroup p K` is a normal subgroup of $\mathrm{Gal}(K/\mathbb{Q})$. -/
scoped instance instNormalRealCyclotomicConjSubgroup (p : ℕ) [NeZero p] (K : Type*) [Field K]
    [NumberField K] [IsCyclotomicExtension {p} ℚ K] :
    (realCyclotomicConjSubgroup p K).Normal := by
  constructor
  intro σ hσ τ
  have hcomm : τ * σ * τ⁻¹ = σ := by
    apply (galEquivZMod p K).injective
    simp only [map_mul, map_inv]
    rw [mul_comm ((galEquivZMod p K) τ) ((galEquivZMod p K) σ), mul_assoc, mul_inv_cancel,
      mul_one]
  simpa [hcomm] using hσ

/-- The Galois group $\mathrm{Gal}(\mathrm{Fix}(H)/\mathbb{Q})$ is canonically isomorphic to the
quotient group $(\mathbb{Z}/p\mathbb{Z})^\times / \langle -1 \rangle$. -/
noncomputable def realCyclotomicGalEquivQuot (p : ℕ) [NeZero p] (K : Type*) [Field K]
    [NumberField K] [IsCyclotomicExtension {p} ℚ K] :
    Gal(realCyclotomicSubfield p K / ℚ) ≃*
      ((ZMod p)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod p)ˣ)) :=
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  (IsGalois.normalAutEquivQuotient (realCyclotomicConjSubgroup p K)).symm.trans
    (QuotientGroup.congr (realCyclotomicConjSubgroup p K)
      (Subgroup.zpowers (-1 : (ZMod p)ˣ)) (galEquivZMod p K) (by
        rw [realCyclotomicConjSubgroup_def, MonoidHom.map_zpowers]
        simp))

/-- For any prime $p$, $(\mathbb{Z}/p\mathbb{Z})^\times / \langle -1 \rangle$ is cyclic. -/
theorem isCyclic_quot_zpowers_neg_one {p : ℕ} (hp : p.Prime) :
    IsCyclic ((ZMod p)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod p)ˣ)) := by
  have : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
  exact isCyclic_of_surjective _ (QuotientGroup.mk'_surjective _)

/-- If $u$ generates $(\mathbb{Z}/p\mathbb{Z})^\times$, then its image generates
$(\mathbb{Z}/p\mathbb{Z})^\times / \langle -1 \rangle$. -/
theorem zpowers_mk_eq_top_of_zpowers_eq_top {p : ℕ} {u : (ZMod p)ˣ}
    (hu : Subgroup.zpowers u = ⊤) :
    Subgroup.zpowers
      (QuotientGroup.mk u : (ZMod p)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod p)ˣ)) = ⊤ := by
  have hmap := congrArg (Subgroup.map (QuotientGroup.mk' (Subgroup.zpowers (-1 : (ZMod p)ˣ)))) hu
  rw [MonoidHom.map_zpowers, ← MonoidHom.range_eq_map,
    MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)] at hmap
  exact hmap

/-- For an odd prime $p \ne 2$, $(\mathbb{Z}/p\mathbb{Z})^\times / \langle -1 \rangle$ has order
$(p - 1)/2$. -/
theorem card_quot_zpowers_neg_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card ((ZMod p)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod p)ˣ)) = (p - 1) / 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2_lt : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
  have hsub : Nat.card (Subgroup.zpowers (-1 : (ZMod p)ˣ)) = 2 := by
    rw [Nat.card_zpowers, orderOf_neg_one_zmod_units hp2_lt]
  have htot : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (Subgroup.zpowers (-1 : (ZMod p)ˣ))
  rw [htot, hsub] at hlag
  omega

/-- For an odd prime $p \ne 2$, $(\mathbb{Z}/p\mathbb{Z})^\times / \langle -1 \rangle$ is
isomorphic to the cyclic group of order $(p - 1)/2$. -/
theorem nonempty_mulEquiv_quot_zpowers_neg_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Nonempty (((ZMod p)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod p)ˣ)) ≃*
      Multiplicative (ZMod ((p - 1) / 2))) := by
  have : IsCyclic ((ZMod p)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod p)ˣ)) :=
    isCyclic_quot_zpowers_neg_one hp
  exact ⟨mulEquivOfCyclicCardEq (by
    rw [card_quot_zpowers_neg_one hp hp2, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])⟩

/-- For any prime $p$, $\mathrm{Gal}(\mathrm{Fix}(H)/\mathbb{Q})$ is cyclic. -/
theorem isCyclic_gal_realCyclotomicSubfield {p : ℕ} [NeZero p] (hp : p.Prime) (K : Type*)
    [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] :
    IsCyclic Gal(realCyclotomicSubfield p K / ℚ) := by
  have : IsCyclic ((ZMod p)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod p)ˣ)) :=
    isCyclic_quot_zpowers_neg_one hp
  exact (realCyclotomicGalEquivQuot p K).isCyclic.mpr inferInstance

/-- For an odd prime $p \ne 2$, $\mathrm{Gal}(\mathrm{Fix}(H)/\mathbb{Q})$ has order
$(p - 1)/2$. -/
theorem card_gal_realCyclotomicSubfield {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] :
    Nat.card Gal(realCyclotomicSubfield p K / ℚ) = (p - 1) / 2 := by
  rw [Nat.card_congr (realCyclotomicGalEquivQuot p K).toEquiv,
    card_quot_zpowers_neg_one hp hp2]

/-- For an odd prime $p \ne 2$, $\mathrm{Gal}(\mathrm{Fix}(H)/\mathbb{Q})$ is isomorphic to
$\mathbb{Z}_{(p-1)/2}$ (written multiplicatively). -/
theorem nonempty_mulEquiv_gal_realCyclotomicSubfield {p : ℕ} [NeZero p] (hp : p.Prime)
    (hp2 : p ≠ 2) (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] :
    Nonempty (Gal(realCyclotomicSubfield p K / ℚ) ≃* Multiplicative (ZMod ((p - 1) / 2))) := by
  obtain ⟨e⟩ := nonempty_mulEquiv_quot_zpowers_neg_one hp hp2
  exact ⟨(realCyclotomicGalEquivQuot p K).trans e⟩

end GaloisCorrespondence

end Papers.arxiv_2506_02947
