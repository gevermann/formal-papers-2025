module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Kettinger, "A Generalized Davenport
   Constant of the Second Kind", arXiv:2506.13532, https://arxiv.org/abs/2506.13532. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Papers.arxiv_2506_13532.GaloisInvariantOrders
public import TauCeti.NumberTheory.NumberField.Quadratic.Model

import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Gaussian and Sextic Examples of Galois-Invariant and Non-Invariant Orders

Formalization of Examples 2.9 and 2.10 of Jared Kettinger, *A Generalized Davenport Constant of
the Second Kind* (`arXiv:2506.13532v4`, Section 2):

1. Example 2.9: the maximal order `ℤ[i]` of `ℚ(i)` is Galois-invariant, yet `ℚ(i)` admits no
   normal integral basis (and `ℤ[i]` cannot be spanned over `ℤ` by `{z, star z}`).
2. Example 2.10: the sextic field $K = \mathbb{Q}[X] / (X^6 + 3)$ is Galois over `ℚ` of degree
   `6`, and its monogenic order $\mathbb{Z}[\alpha]$ is not Galois-invariant because the conjugate
   $(\alpha + \alpha^4) / 2$ does not lie in $\mathbb{Z}[\alpha]$.

## Main declarations

* `not_exists_span_pair_star_eq_top`, `isGaloisInvariant_maximalOrder_gaussianField`,
  `not_exists_normalIntegralBasis_gaussianField`.
* `irreducible_X_pow_six_add_three`, `finrank_adjoinRoot_X_pow_six_add_three`,
  `linear_factorization_X_pow_six_add_three`, `zAlphaOrder`,
  `zAlphaOrder_toSubalgebra_eq_adjoin_insert_two_mul`, `not_isGaloisInvariant_zAlphaOrder`.

## Source correspondence

* `arXiv:2506.13532v4`, Section 2, Example 2.9 (`main.tex` lines 687–689):
  `not_exists_span_pair_star_eq_top`, `isGaloisInvariant_maximalOrder_gaussianField`,
  `not_exists_normalIntegralBasis_gaussianField`.
* `arXiv:2506.13532v4`, Section 2, Example 2.10 (`main.tex` lines 693–696):
  `irreducible_X_pow_six_add_three`, `finrank_adjoinRoot_X_pow_six_add_three`,
  `linear_factorization_X_pow_six_add_three`, `zAlphaOrder`,
  `zAlphaOrder_toSubalgebra_eq_adjoin_insert_two_mul`, `not_isGaloisInvariant_zAlphaOrder`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2506_13532

open _root_.NumberField Polynomial
open TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder
open scoped _root_.NumberField

/-! ### 1. Gaussian field example (Example 2.9) -/

section GaussianExample

/-- The Gaussian integers $\mathbb{Z}[i]$ cannot be spanned over $\mathbb{Z}$ by any element $z$ and
its conjugate $\bar{z}$. -/
theorem not_exists_span_pair_star_eq_top :
    ¬ ∃ z : GaussianInt, Submodule.span ℤ ({z, star z} : Set GaussianInt) = ⊤ := by
  rintro ⟨z, hspan⟩
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp
    (hspan ▸ Submodule.mem_top : (1 : GaussianInt) ∈ _)
  obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.mp
    (hspan ▸ Submodule.mem_top : (Zsqrtd.sqrtd : GaussianInt) ∈ _)
  have h1_re : a * z.re + b * z.re = 1 := by simpa [zsmul_eq_mul] using congrArg Zsqrtd.re hab
  have hi_re : c * z.re + d * z.re = 0 := by simpa [zsmul_eq_mul] using congrArg Zsqrtd.re hcd
  have hi_im : c * z.im - d * z.im = 1 := by
    simpa [zsmul_eq_mul, sub_eq_add_neg] using congrArg Zsqrtd.im hcd
  have hzre : z.re ≠ 0 := fun h0 ↦ by rw [h0] at h1_re; omega
  have hcd0 : c + d = 0 :=
    (mul_eq_zero.mp (by linear_combination hi_re : (c + d) * z.re = 0)).resolve_right hzre
  have heven : 2 * (c * z.im) = 1 := by linear_combination hi_im + z.im * hcd0
  omega

/-- Local `Fact (¬ IsSquare (-1 : ℚ))` instance inside `GaussianExample`. -/
local instance instFactNotIsSquareNegOneRat : Fact (¬ IsSquare (-1 : ℚ)) :=
  ⟨fun ⟨r, hr⟩ ↦ by nlinarith⟩

/-- The maximal order of the Gaussian field $\mathbb{Q}(i)$ is Galois-invariant. -/
theorem isGaloisInvariant_maximalOrder_gaussianField :
    IsGaloisInvariant (maximalNumberFieldOrder (QuadraticAlgebra ℚ (-1 : ℚ) 0)) :=
  isGaloisInvariant_maximalNumberFieldOrder

/-- The Gaussian field $\mathbb{Q}(i)$ admits no normal integral basis. -/
theorem not_exists_normalIntegralBasis_gaussianField :
    ¬ ∃ α : 𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0),
      Submodule.span ℤ (Set.range fun σ : QuadraticAlgebra ℚ (-1 : ℚ) 0 ≃ₐ[ℚ]
          QuadraticAlgebra ℚ (-1 : ℚ) 0 ↦ RingOfIntegers.mapAlgEquiv σ α) = ⊤ := by
  rintro ⟨α, hspan⟩
  let K := QuadraticAlgebra ℚ (-1 : ℚ) 0
  let ι : K := _root_.QuadraticAlgebra.omega
  have hK : Module.finrank ℚ K = 2 := _root_.QuadraticAlgebra.finrank_eq_two _ _
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  obtain ⟨σ₀, hσ₀⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one ℚ K
  let β : 𝓞 K := RingOfIntegers.mapAlgEquiv σ₀ α
  have hpair : Submodule.span ℤ ({α, β} : Set (𝓞 K)) = ⊤ := top_unique <|
    hspan.symm.trans_le <| Submodule.span_mono <| by
      rintro _ ⟨σ, rfl⟩
      by_cases hσ : σ = 1
      · subst hσ
        exact (RingOfIntegers.ext rfl : RingOfIntegers.mapAlgEquiv (1 : K ≃ₐ[ℚ] K) α = α) ▸
          Set.mem_insert α _
      · rw [(Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq ℚ K hσ₀ σ).resolve_left hσ]
        exact Set.mem_insert_of_mem α (Set.mem_singleton β)
  have hι_sq : ι ^ 2 = -1 := by
    dsimp only [ι]
    rw [_root_.QuadraticAlgebra.omega_pow_two_eq_add, zero_smul, add_zero, neg_one_smul]
  let iK : 𝓞 K := ⟨ι, X ^ 2 + 1, monic_X_pow_add_C 1 two_ne_zero, by simp [hι_sq]⟩
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (hpair ▸ Submodule.mem_top : (1 : 𝓞 K) ∈ _)
  obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.mp (hpair ▸ Submodule.mem_top : iK ∈ _)
  set t : ℤ := Algebra.trace ℤ (𝓞 K) α
  set N : ℤ := Algebra.norm ℤ α
  have hσα : σ₀ (α : K) = (β : K) := rfl
  have hσβ : σ₀ (β : K) = (α : K) :=
    AlgEquiv.congr_fun (Algebra.IsQuadraticExtension.algEquiv_mul_self ℚ K σ₀) (α : K)
  have hsum : (α : K) + (β : K) = (t : K) := by
    rw [← hσα, ← Algebra.IsQuadraticExtension.algebraMap_trace_eq_add ℚ K hσ₀ (α : K),
      ← Algebra.coe_trace_int, map_intCast]
  have hprod : (α : K) * (β : K) = (N : K) := by
    rw [← hσα, ← Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul ℚ K hσ₀ (α : K),
      ← Algebra.coe_norm_int, map_intCast]
  have hσι : σ₀ ι = -ι := by
    have hsq : (σ₀ ι) ^ 2 = ι ^ 2 := by rw [← map_pow, hι_sq, map_neg, map_one]
    rcases mul_eq_zero.mp (show (σ₀ ι - ι) * (σ₀ ι + ι) = 0 by linear_combination hsq) with h | h
    · exfalso; apply hσ₀; apply AlgEquiv.ext; intro x
      have hx : x = algebraMap ℚ K x.re + algebraMap ℚ K x.im * ι := by
        conv_lhs => rw [← _root_.QuadraticAlgebra.re_smul_add_im_smul x]
        rw [Algebra.smul_def, Algebra.smul_def, mul_one]
      rw [AlgEquiv.one_apply]
      conv_lhs => rw [hx, map_add, map_mul, σ₀.commutes, σ₀.commutes, sub_eq_zero.mp h]
      exact hx.symm
    · exact eq_neg_of_add_eq_zero_left h
  have habK : (a : K) * (α : K) + (b : K) * (β : K) = 1 := by
    simpa [zsmul_eq_mul] using congrArg (fun z : 𝓞 K ↦ (z : K)) hab
  have habK' : (a : K) * (β : K) + (b : K) * (α : K) = 1 := by
    simpa [hσα, hσβ] using congrArg σ₀ habK
  have h2t : (a + b) * t = 2 := Int.cast_injective (α := K) <| by
    push_cast; rw [← hsum]; linear_combination habK + habK'
  have hcdK : (c : K) * (α : K) + (d : K) * (β : K) = ι := by
    have h : ((c • α + d • β : 𝓞 K) : K) = (iK : K) := congrArg (fun z : 𝓞 K ↦ (z : K)) hcd
    have hiK : (iK : K) = ι := rfl
    rw [hiK] at h; simpa [zsmul_eq_mul] using h
  have hcdK' : (c : K) * (β : K) + (d : K) * (α : K) = -ι := by
    simpa [hσα, hσβ, hσι] using congrArg σ₀ hcdK
  have h0t : (c + d) * t = 0 := Int.cast_injective (α := K) <| by
    push_cast; rw [← hsum]; linear_combination hcdK + hcdK'
  have hcd0 : c + d = 0 := (mul_eq_zero.mp h0t).resolve_right (fun ht ↦ by rw [ht] at h2t; omega)
  have hι_diff : ι = (c : K) * ((α : K) - (β : K)) := by
    rw [← hcdK, show (d : K) = -(c : K) by exact_mod_cast (by omega : d = -c)]; ring
  have hnormZ : c ^ 2 * (4 * N - t ^ 2) = 1 := Int.cast_injective (α := K) <| by
    push_cast; rw [← hsum, ← hprod]
    linear_combination -hι_sq + hι_diff * (ι + (c : K) * ((α : K) - (β : K)))
  have h4N : 4 * N - t ^ 2 = 1 :=
    (Int.eq_one_or_neg_one_of_mul_eq_one' hnormZ).elim And.right fun ⟨hc2, _⟩ ↦ by
      nlinarith [sq_nonneg c]
  rcases Int.even_or_odd t with ⟨k, ht⟩ | ⟨k, ht⟩
  · have : 4 * (N - k * k) = 1 := by rw [ht] at h4N; linear_combination h4N
    omega
  · have : 4 * (N - k * k - k) = 2 := by rw [ht] at h4N; linear_combination h4N
    omega

end GaussianExample

/-! ### 2. Sextic Galois field example (Example 2.10) -/

section SexticExample

/-- The sextic polynomial $X^6 + 3 \in \mathbb{Q}[X]$ is irreducible over $\mathbb{Q}$. -/
theorem irreducible_X_pow_six_add_three : Irreducible (X ^ 6 + 3 : ℚ[X]) := by
  set g : ℤ[X] := X ^ 6 + C 3
  have hg_monic : g.Monic := monic_X_pow_add_C 3 (by decide)
  have hg_deg : g.degree = 6 := degree_X_pow_add_C (by decide) 3
  have hP : (Ideal.span {(3 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by decide)).mpr Int.prime_three
  have hg_irr : Irreducible g := by
    refine irreducible_of_eisenstein_criterion hP ?_ ?_ (by rw [hg_deg]; decide) ?_
      hg_monic.isPrimitive
    · rw [hg_monic.leadingCoeff, Ideal.mem_span_singleton]; decide
    · intro n hn; rw [hg_deg] at hn
      have hn6 : n < 6 := WithBot.coe_lt_coe.mp hn
      rw [Ideal.mem_span_singleton, coeff_add, coeff_X_pow, ite_eq_right (by omega : n ≠ 6),
        zero_add, coeff_C]; split_ifs <;> decide
    · rw [sq, Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton, coeff_add,
        coeff_X_pow, ite_eq_right (by decide : (0 : ℕ) ≠ 6), zero_add, coeff_C_zero]; decide
  have hmap : Polynomial.map (algebraMap ℤ ℚ) g = (X ^ 6 + 3 : ℚ[X]) := by simp [g]
  exact hmap ▸ (hg_monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hg_irr

/-- Local `Fact (Irreducible (X ^ 6 + 3 : ℚ[X]))` instance inside `SexticExample`. -/
local instance instFactIrreducibleXPowSixAddThree :
    Fact (Irreducible (X ^ 6 + 3 : ℚ[X])) :=
  ⟨irreducible_X_pow_six_add_three⟩

/-- The sextic field $K = \mathbb{Q}[X] / (X^6 + 3)$ has degree $6$ over $\mathbb{Q}$. -/
theorem finrank_adjoinRoot_X_pow_six_add_three :
    Module.finrank ℚ (AdjoinRoot (X ^ 6 + 3 : ℚ[X])) = 6 := by
  have hne : (X ^ 6 + 3 : ℚ[X]) ≠ 0 := irreducible_X_pow_six_add_three.ne_zero
  exact (AdjoinRoot.powerBasis hne).finrank.trans
    ((AdjoinRoot.powerBasis_dim hne).trans (natDegree_X_pow_add_C (n := 6) (r := (3 : ℚ))))

/-- Local `NumberField` instance on `AdjoinRoot (X ^ 6 + 3 : ℚ[X])` inside `SexticExample`. -/
local instance instNumberFieldAdjoinRootXPowSixAddThree :
    NumberField (AdjoinRoot (X ^ 6 + 3 : ℚ[X])) := by
  have hne : (X ^ 6 + 3 : ℚ[X]) ≠ 0 := irreducible_X_pow_six_add_three.ne_zero
  have : FiniteDimensional ℚ (AdjoinRoot (X ^ 6 + 3 : ℚ[X])) := (AdjoinRoot.powerBasis hne).finite
  have : CharZero (AdjoinRoot (X ^ 6 + 3 : ℚ[X])) :=
    (RingHom.charZero_iff (algebraMap ℚ (AdjoinRoot (X ^ 6 + 3 : ℚ[X]))).injective).mp inferInstance
  exact NumberField.mk

private theorem sextic_alpha_omega_relations :
    let K := AdjoinRoot (X ^ 6 + 3 : ℚ[X])
    let α : K := AdjoinRoot.root (X ^ 6 + 3 : ℚ[X])
    let ζ₆ : K := (1 + α ^ 3) / 2
    α ^ 6 = -3 ∧ ζ₆ ^ 2 = ζ₆ - 1 ∧ ζ₆ ^ 2 = (α ^ 3 - 1) / 2 ∧ ζ₆ ^ 4 = -ζ₆ ∧ ζ₆ ^ 6 = 1 := by
  dsimp only
  set α : AdjoinRoot (X ^ 6 + 3 : ℚ[X]) := AdjoinRoot.root (X ^ 6 + 3 : ℚ[X])
  set ζ₆ := (1 + α ^ 3) / 2
  have hr := AdjoinRoot.eval₂_root (X ^ 6 + 3 : ℚ[X])
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_ofNat] at hr
  have hα6 : α ^ 6 = -3 := by linear_combination hr
  have hω2 : ζ₆ ^ 2 = ζ₆ - 1 := by
    dsimp only [ζ₆]
    rw [show ((1 + α ^ 3) / 2) ^ 2 = (1 + 2 * α ^ 3 + α ^ 6) / 4 by ring, hα6]; ring
  have hω2' : ζ₆ ^ 2 = (α ^ 3 - 1) / 2 := by rw [hω2]; dsimp only [ζ₆]; ring
  have hω4 : ζ₆ ^ 4 = -ζ₆ := by
    rw [show ζ₆ ^ 4 = (ζ₆ ^ 2) ^ 2 by ring, hω2,
      show (ζ₆ - 1) ^ 2 = ζ₆ ^ 2 - 2 * ζ₆ + 1 by ring, hω2]; ring
  have hω6 : ζ₆ ^ 6 = 1 := by
    rw [show ζ₆ ^ 6 = ζ₆ ^ 4 * ζ₆ ^ 2 by ring, hω4, hω2,
      show (-ζ₆) * (ζ₆ - 1) = -(ζ₆ ^ 2) + ζ₆ by ring, hω2]; ring
  exact ⟨hα6, hω2, hω2', hω4, hω6⟩

/-- Explicit linear factorization of $X^6 + 3$ over $K = \mathbb{Q}[X] / (X^6 + 3)$. -/
theorem linear_factorization_X_pow_six_add_three :
    let K := AdjoinRoot (X ^ 6 + 3 : ℚ[X])
    let α : K := AdjoinRoot.root (X ^ 6 + 3 : ℚ[X])
    let ζ₆ : K := (1 + α ^ 3) / 2
    (X - C α) * (X + C α) * (X - C (α * ζ₆)) * (X + C (α * ζ₆)) *
        (X - C (α * ζ₆ ^ 2)) * (X + C (α * ζ₆ ^ 2)) =
      Polynomial.map (algebraMap ℚ K) (X ^ 6 + 3 : ℚ[X]) := by
  dsimp only
  obtain ⟨hα6, hω2, -, hω4, hω6⟩ := sextic_alpha_omega_relations
  set K := AdjoinRoot (X ^ 6 + 3 : ℚ[X])
  set α : K := AdjoinRoot.root (X ^ 6 + 3 : ℚ[X])
  set ζ₆ : K := (1 + α ^ 3) / 2
  have hpair (r : K) : (X - C r) * (X + C r) = X ^ 2 - C (r ^ 2) := by rw [map_pow]; ring
  have hprod : (X - C α) * (X + C α) * (X - C (α * ζ₆)) * (X + C (α * ζ₆)) *
        (X - C (α * ζ₆ ^ 2)) * (X + C (α * ζ₆ ^ 2)) =
      (X ^ 2 - C (α ^ 2)) * (X ^ 2 - C ((α * ζ₆) ^ 2)) * (X ^ 2 - C ((α * ζ₆ ^ 2) ^ 2)) := by
    calc (X - C α) * (X + C α) * (X - C (α * ζ₆)) * (X + C (α * ζ₆)) *
          (X - C (α * ζ₆ ^ 2)) * (X + C (α * ζ₆ ^ 2))
        = ((X - C α) * (X + C α)) * ((X - C (α * ζ₆)) * (X + C (α * ζ₆))) *
            ((X - C (α * ζ₆ ^ 2)) * (X + C (α * ζ₆ ^ 2))) := by ring
      _ = _ := by rw [hpair, hpair, hpair]
  set a : K := α ^ 2; set b : K := (α * ζ₆) ^ 2; set c : K := (α * ζ₆ ^ 2) ^ 2
  have hcubic : (X ^ 2 - C a) * (X ^ 2 - C b) * (X ^ 2 - C c) =
      X ^ 6 - C (a + b + c) * X ^ 4 + C (a * b + a * c + b * c) * X ^ 2 - C (a * b * c) := by
    simp only [map_add, map_mul]; ring
  have hs1 : a + b + c = 0 := by
    dsimp only [a, b, c]; rw [mul_pow, mul_pow, ← pow_mul, hω2, hω4]; ring
  have hs2 : a * b + a * c + b * c = 0 := by
    dsimp only [a, b, c]
    rw [show α ^ 2 * (α * ζ₆) ^ 2 + α ^ 2 * (α * ζ₆ ^ 2) ^ 2 + (α * ζ₆) ^ 2 * (α * ζ₆ ^ 2) ^ 2 =
      α ^ 4 * (ζ₆ ^ 2 + ζ₆ ^ 4 + ζ₆ ^ 6) by ring, hω2, hω4, hω6]; ring
  have hs3 : a * b * c = -3 := by
    dsimp only [a, b, c]
    rw [show α ^ 2 * (α * ζ₆) ^ 2 * (α * ζ₆ ^ 2) ^ 2 = α ^ 6 * ζ₆ ^ 6 by ring, hα6, hω6, mul_one]
  rw [hprod, hcubic, hs1, hs2, hs3]; simp [map_ofNat]

/-- Local `IsGalois` instance on `AdjoinRoot (X ^ 6 + 3 : ℚ[X])` inside `SexticExample`. -/
local instance instIsGaloisAdjoinRootXPowSixAddThree :
    IsGalois ℚ (AdjoinRoot (X ^ 6 + 3 : ℚ[X])) := by
  let K := AdjoinRoot (X ^ 6 + 3 : ℚ[X]); let f : ℚ[X] := X ^ 6 + 3
  let α : K := AdjoinRoot.root f; let ζ₆ : K := (1 + α ^ 3) / 2
  have hsplits : (Polynomial.map (algebraMap ℚ K) f).Splits := by
    rw [← linear_factorization_X_pow_six_add_three]
    have hlin (r : K) : (X - C r).Splits ∧ (X + C r).Splits :=
      ⟨Splits.X_sub_C r, by
        rw [show X + C r = X - C (-r) by rw [map_neg, sub_neg_eq_add]]; exact Splits.X_sub_C _⟩
    exact (((((hlin α).1.mul (hlin α).2).mul (hlin (α * ζ₆)).1).mul (hlin (α * ζ₆)).2).mul
      (hlin (α * ζ₆ ^ 2)).1).mul (hlin (α * ζ₆ ^ 2)).2
  have hα_root : α ∈ f.rootSet K :=
    (mem_rootSet_of_ne irreducible_X_pow_six_add_three.ne_zero).mpr
      ((AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self)
  have hadj : Algebra.adjoin ℚ (f.rootSet K) = ⊤ :=
    top_unique <| (AdjoinRoot.adjoinRoot_eq_top (f := f)).symm.trans_le
      (Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hα_root))
  have : f.IsSplittingField ℚ K := ⟨hsplits, hadj⟩
  have : Normal ℚ K := Normal.of_isSplittingField f
  exact IsGalois.mk

/-- The sextic extension $K = \mathbb{Q}[X] / (X^6 + 3)$ is Galois over $\mathbb{Q}$. -/
theorem isGalois_adjoinRoot_X_pow_six_add_three :
    IsGalois ℚ (AdjoinRoot (X ^ 6 + 3 : ℚ[X])) :=
  inferInstance

private def sexticOrderOfLeIntegralClosure {L : Type*} [Field L] [NumberField L]
    (A : Subalgebra ℤ L) (hle : A ≤ integralClosure ℤ L)
    (hspan : Submodule.span ℚ (A : Set L) = ⊤) : NumberFieldOrder L where
  toSubalgebra := A
  finite :=
    have : Module.Finite ℤ (integralClosure ℤ L) := inferInstanceAs (Module.Finite ℤ (𝓞 L))
    Module.Finite.of_injective (Subalgebra.inclusion hle).toLinearMap
      (Subalgebra.inclusion_injective hle)
  spans := hspan

/-- The monogenic order $\mathbb{Z}[\alpha] \subseteq \mathbb{Q}[X] / (X^6 + 3)$. -/
def zAlphaOrder : NumberFieldOrder (AdjoinRoot (X ^ 6 + 3 : ℚ[X])) :=
  let K := AdjoinRoot (X ^ 6 + 3 : ℚ[X]); let f : ℚ[X] := X ^ 6 + 3
  let α : K := AdjoinRoot.root f
  have hne : f ≠ 0 := irreducible_X_pow_six_add_three.ne_zero
  have hα6 : α ^ 6 = -3 := sextic_alpha_omega_relations.1
  have hα_int : IsIntegral ℤ α :=
    ⟨X ^ 6 + 3, monic_X_pow_add_C 3 (by decide), by
      simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_ofNat]; linear_combination hα6⟩
  sexticOrderOfLeIntegralClosure (Algebra.adjoin ℤ ({α} : Set K))
    (Algebra.adjoin_le (Set.singleton_subset_iff.mpr
      ((mem_integralClosure_iff (R := ℤ) (A := K)).mpr hα_int)))
    (top_unique <| (AdjoinRoot.powerBasis hne).basis.span_eq.symm.trans_le <|
      Submodule.span_mono <| by
        rintro _ ⟨i, rfl⟩; rw [PowerBasis.coe_basis, AdjoinRoot.powerBasis_gen]
        exact pow_mem (Algebra.subset_adjoin (Set.mem_singleton α)) (i : ℕ))

/-- Definitional characterization of `zAlphaOrder`. -/
theorem zAlphaOrder_def :
    zAlphaOrder.toSubalgebra =
      Algebra.adjoin ℤ ({AdjoinRoot.root (X ^ 6 + 3 : ℚ[X])} :
        Set (AdjoinRoot (X ^ 6 + 3 : ℚ[X]))) := by rfl

@[simp, grind =]
theorem zAlphaOrder_toSubalgebra :
    zAlphaOrder.toSubalgebra =
      Algebra.adjoin ℤ ({AdjoinRoot.root (X ^ 6 + 3 : ℚ[X])} :
        Set (AdjoinRoot (X ^ 6 + 3 : ℚ[X]))) := by rfl

/-- In $K = \mathbb{Q}[X] / (X^6 + 3)$, $\mathbb{Z}[\alpha] =
\mathbb{Z}[\{\alpha\} \cup \{2\sigma(\alpha) \mid \sigma \in \mathrm{Gal}(K / \mathbb{Q})\}]$. -/
theorem zAlphaOrder_toSubalgebra_eq_adjoin_insert_two_mul :
    let K := AdjoinRoot (X ^ 6 + 3 : ℚ[X])
    let α : K := AdjoinRoot.root (X ^ 6 + 3 : ℚ[X])
    Algebra.adjoin ℤ ({α} : Set K) =
      Algebra.adjoin ℤ (insert α ((fun σ : K ≃ₐ[ℚ] K ↦ 2 * σ α) '' Set.univ)) := by
  dsimp only
  obtain ⟨hα6, -, hω2_eq, -, -⟩ := sextic_alpha_omega_relations
  let K := AdjoinRoot (X ^ 6 + 3 : ℚ[X])
  set α : K := AdjoinRoot.root (X ^ 6 + 3 : ℚ[X])
  set ζ₆ : K := (1 + α ^ 3) / 2
  refine le_antisymm
    (Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert α _)))
    (Algebra.adjoin_le ?_)
  rintro x (rfl | ⟨σ, -, rfl⟩)
  · exact Algebra.subset_adjoin (Set.mem_singleton α)
  · dsimp only
    have hα_mem : α ∈ Algebra.adjoin ℤ ({α} : Set K) := Algebra.subset_adjoin (Set.mem_singleton α)
    have hα4_mem : α ^ 4 ∈ Algebra.adjoin ℤ ({α} : Set K) := pow_mem hα_mem 4
    have hroot : Polynomial.eval (σ α)
        (Polynomial.map (algebraMap ℚ K) (X ^ 6 + 3 : ℚ[X])) = 0 := by
      have hσ6 : (σ α) ^ 6 = -3 := by simpa [map_ofNat] using congrArg σ hα6
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat,
        eval_add, eval_pow, eval_X, eval_ofNat]; linear_combination hσ6
    rw [← linear_factorization_X_pow_six_add_three] at hroot
    simp only [eval_mul, eval_sub, eval_add, eval_X, eval_C] at hroot
    change (σ α - α) * (σ α + α) * (σ α - α * ζ₆) * (σ α + α * ζ₆) *
      (σ α - α * ζ₆ ^ 2) * (σ α + α * ζ₆ ^ 2) = 0 at hroot
    simp only [mul_eq_zero, sub_eq_zero] at hroot
    rcases hroot with (((((h | h) | h) | h) | h) | h)
    · rw [h]; exact mul_mem (ofNat_mem _ 2) hα_mem
    · rw [eq_neg_of_add_eq_zero_left h, mul_neg]; exact neg_mem (mul_mem (ofNat_mem _ 2) hα_mem)
    · rw [h, show 2 * (α * ζ₆) = α + α ^ 4 by dsimp only [ζ₆]; ring]; exact add_mem hα_mem hα4_mem
    · rw [eq_neg_of_add_eq_zero_left h,
          show 2 * -(α * ζ₆) = -(α + α ^ 4) by dsimp only [ζ₆]; ring]
      exact neg_mem (add_mem hα_mem hα4_mem)
    · rw [h, show 2 * (α * ζ₆ ^ 2) = α ^ 4 - α by rw [hω2_eq]; ring]; exact sub_mem hα4_mem hα_mem
    · rw [eq_neg_of_add_eq_zero_left h,
          show 2 * -(α * ζ₆ ^ 2) = α - α ^ 4 by rw [hω2_eq]; ring]
      exact sub_mem hα_mem hα4_mem

/-- The monogenic order $\mathbb{Z}[\alpha]$ in $K = \mathbb{Q}[X] / (X^6 + 3)$ is not
Galois-invariant. -/
theorem not_isGaloisInvariant_zAlphaOrder : ¬ IsGaloisInvariant zAlphaOrder := by
  obtain ⟨hα6, -, -, -, hω6⟩ := sextic_alpha_omega_relations
  let K := AdjoinRoot (X ^ 6 + 3 : ℚ[X]); let f : ℚ[X] := X ^ 6 + 3
  have hne : f ≠ 0 := irreducible_X_pow_six_add_three.ne_zero
  set α : K := AdjoinRoot.root f; set ζ₆ : K := (1 + α ^ 3) / 2
  have hroot_β : f.eval₂ (↑(Algebra.ofId ℚ K)) (α * ζ₆) = 0 := by
    simp only [f, eval₂_add, eval₂_pow, eval₂_X, eval₂_ofNat, mul_pow]
    rw [hα6, hω6]; ring
  let φ : K →ₐ[ℚ] K := AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ K) (α * ζ₆) hroot_β
  have : FiniteDimensional ℚ K := (AdjoinRoot.powerBasis hne).finite
  have hsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective (f := φ.toLinearMap)).mp φ.injective
  let σ : K ≃ₐ[ℚ] K := AlgEquiv.ofBijective φ ⟨φ.injective, hsurj⟩
  have hσα : σ α = (α + α ^ 4) / 2 := by
    have h : φ α = α * ζ₆ := AdjoinRoot.liftAlgHom_root f (Algebra.ofId ℚ K) (α * ζ₆) hroot_β
    calc σ α = φ α := rfl
      _ = α * ζ₆ := h
      _ = (α + α ^ 4) / 2 := by dsimp only [ζ₆]; ring
  intro hinv
  have hα_mem : α ∈ zAlphaOrder.toSubalgebra := by
    rw [zAlphaOrder_toSubalgebra]; exact Algebra.subset_adjoin (Set.mem_singleton α)
  have hmem : (α + α ^ 4) / 2 ∈ (aeval α : ℤ[X] →ₐ[ℤ] K).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval, ← hσα]
    have h := (isGaloisInvariant_iff.mp hinv) σ hα_mem
    rwa [zAlphaOrder_toSubalgebra] at h
  obtain ⟨q, hq⟩ := hmem
  set g : ℤ[X] := X ^ 6 + 3
  have hg : g.Monic := monic_X_pow_add_C 3 (by decide)
  set r : ℤ[X] := q %ₘ g
  have hr_aeval : aeval α r = (α + α ^ 4) / 2 := by
    have hg0 : aeval α g = 0 := by
      simp only [g, map_add, map_pow, aeval_X, map_ofNat]; linear_combination hα6
    have hdiv := congrArg (aeval α : ℤ[X] →ₐ[ℤ] K) (modByMonic_add_div q g)
    rw [map_add, map_mul, hg0, zero_mul, add_zero] at hdiv
    exact hdiv.trans hq
  set p : ℚ[X] := r.map (algebraMap ℤ ℚ) - (C (1 / 2) * X + C (1 / 2) * X ^ 4)
  have hmk0 : AdjoinRoot.mk f p = 0 := by
    rw [← AdjoinRoot.aeval_eq]; change aeval α p = 0
    simp only [p, map_sub, map_add, map_mul, map_pow, aeval_map_algebraMap, hr_aeval,
      aeval_C, aeval_X, eq_ratCast]; push_cast; ring
  have hr_deg : r.degree < 6 :=
    (degree_modByMonic_lt q hg).trans_eq (degree_X_pow_add_C (by decide) 3)
  have hp_deg : p.degree < f.degree := by
    rw [show f = X ^ 6 + C (3 : ℚ) by simp [f, map_ofNat], degree_X_pow_add_C (by decide) 3,
      Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    have hr_m : r.coeff m = 0 :=
      coeff_eq_zero_of_degree_lt (hr_deg.trans_le (by exact_mod_cast hm))
    simp only [p, coeff_sub, coeff_map, hr_m, map_zero, coeff_add, coeff_C_mul, coeff_X,
      coeff_X_pow, ite_eq_right (by omega : 1 ≠ m), ite_eq_right (by omega : m ≠ 4), mul_zero,
      add_zero, sub_self]
  have hp0 : p = 0 := eq_zero_of_dvd_of_degree_lt (AdjoinRoot.mk_eq_zero.mp hmk0) hp_deg
  have hc1 : (r.coeff 1 : ℚ) - 1 / 2 = 0 := by
    simpa [p, coeff_C_mul, coeff_X, coeff_X_pow] using congrArg (fun u : ℚ[X] ↦ u.coeff 1) hp0
  have hcZ : 2 * r.coeff 1 = 1 := by exact_mod_cast (show (2 : ℚ) * r.coeff 1 = 1 by linarith)
  omega

end SexticExample

end Papers.arxiv_2506_13532
