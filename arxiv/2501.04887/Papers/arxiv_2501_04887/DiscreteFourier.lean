module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zi Li Lim, "Uniform nonlinear Szemer\'{e}di
   theorem for corners in finite fields", arXiv:2501.04887v1, https://arxiv.org/abs/2501.04887.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04887.Defs

/-!
# Discrete Fourier Transform Identities on `ZMod p` and `(ZMod p)²`

This module provides one-dimensional, two-dimensional, and three-dimensional discrete Fourier
inversion and Parseval identities for `ZMod.stdAddChar`, used in both the algebraic-geometry PET
induction (`FourierPET`) and the degree-lowering / two-term estimates (`DegreeLowering`).

## Main declarations

- `stdAddChar_add_mul`, `stdAddChar_neg_eq_conj`: additive character multiplication and conjugation.
- `fourier1`, `fourier1_def`, `fourier1_inversion`, `fourier1_parseval`: 1D Fourier transform.
- `fourier2_inversion`, `fourier2_parseval`, `fourier2_trigonometric`, `fourier2_swap`: 2D Fourier
  transform identities.
- `parseval3`: 3D Parseval identity on `ZMod p × (ZMod p × ZMod p)`.
-/

@[expose] public section

namespace Papers.arxiv_2501_04887

open Finset
open scoped BigOperators

/-- Additivity of `ZMod.stdAddChar` in `ℂ`. -/
theorem stdAddChar_add_mul (p : ℕ) [NeZero p] (a b : ZMod p) :
    (ZMod.stdAddChar (a + b) : ℂ) = (ZMod.stdAddChar a : ℂ) * (ZMod.stdAddChar b : ℂ) := by
  rw [AddChar.map_add_eq_mul]

/-- Negation in `ZMod.stdAddChar` equals complex conjugation in `ℂ`. -/
theorem stdAddChar_neg_eq_conj (p : ℕ) [NeZero p] (a : ZMod p) :
    (ZMod.stdAddChar (-a) : ℂ) = starRingEnd ℂ (ZMod.stdAddChar a : ℂ) := by
  rw [AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]

/-- One-dimensional discrete Fourier transform on `ZMod p`. -/
noncomputable def fourier1 {p : ℕ} [NeZero p] (f : ZMod p → ℂ) (ξ : ZMod p) : ℂ :=
  𝔼 x : ZMod p, f x * (ZMod.stdAddChar (-(ξ * x)) : ℂ)

/-- Definitional expansion of `fourier1`. -/
theorem fourier1_def {p : ℕ} [NeZero p] (f : ZMod p → ℂ) (ξ : ZMod p) :
    fourier1 f ξ = 𝔼 x : ZMod p, f x * (ZMod.stdAddChar (-(ξ * x)) : ℂ) := rfl

/-- One-dimensional Fourier inversion on `ZMod p`. -/
theorem fourier1_inversion {p : ℕ} [NeZero p] (f : ZMod p → ℂ) (x : ZMod p) :
    ∑ ξ : ZMod p, fourier1 f ξ * (ZMod.stdAddChar (ξ * x) : ℂ) = f x := by
  classical
  simp_rw [fourier1_def, expect_mul, ← expect_sum_comm]
  have hinner (z : ZMod p) :
      (∑ ξ : ZMod p, f z * (ZMod.stdAddChar (-(ξ * z)) : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ)) =
        if x - z = 0 then (p : ℂ) * f z else 0 := by
    have hterm (ξ : ZMod p) :
        f z * (ZMod.stdAddChar (-(ξ * z)) : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ) =
          f z * (ZMod.stdAddChar (ξ * (x - z)) : ℂ) := by
      rw [mul_assoc, ← stdAddChar_add_mul]; congr 2; ring
    simp_rw [hterm, ← Finset.mul_sum, ZMod.sum_stdAddChar_mul_right]
    split_ifs <;> ring
  simp_rw [hinner, sub_eq_zero]
  rw [expect_univ, Fintype.card_eq_nat_card, Nat.card_zmod, NNRat.smul_def, NNRat.cast_inv,
    NNRat.cast_natCast, Finset.sum_ite_eq]
  simp only [mem_univ, ite_true]
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  field_simp

/-- One-dimensional Parseval identity on `ZMod p`. -/
theorem fourier1_parseval {p : ℕ} [NeZero p] (f : ZMod p → ℂ) :
    ∑ ξ : ZMod p, ‖fourier1 f ξ‖ ^ 2 = 𝔼 x : ZMod p, ‖f x‖ ^ 2 := by
  refine Complex.ofReal_inj.mp ?_
  rw [Complex.ofReal_sum, Complex.ofReal_expect]
  have hterm (ξ : ZMod p) : ((‖fourier1 f ξ‖ ^ 2 : ℝ) : ℂ) =
      fourier1 f ξ * starRingEnd ℂ (fourier1 f ξ) := by
    rw [Complex.ofReal_pow, Complex.mul_conj']
  have hconj (ξ : ZMod p) : starRingEnd ℂ (fourier1 f ξ) =
      𝔼 x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * starRingEnd ℂ (f x) := by
    rw [fourier1_def, map_expect]
    refine Finset.expect_congr rfl fun x _ ↦ ?_
    rw [map_mul, ← stdAddChar_neg_eq_conj, neg_neg, mul_comm]
  simp_rw [hterm, hconj, mul_expect, ← Finset.expect_sum_comm, ← mul_assoc, ← Finset.sum_mul,
    fourier1_inversion, Complex.mul_conj', Complex.ofReal_pow]

/-- Two-dimensional Fourier inversion on `ZMod p × ZMod p`. -/
theorem fourier2_inversion {p : ℕ} [NeZero p] (f : ZMod p × ZMod p → ℂ) (x : ZMod p × ZMod p) :
    ∑ ξ : ZMod p × ZMod p, fourier2 f ξ * (ZMod.stdAddChar (ξ.1 * x.1 + ξ.2 * x.2) : ℂ) =
      f x := by
  classical
  simp_rw [fourier2_def, expect_mul, ← expect_sum_comm]
  have hinner (z : ZMod p × ZMod p) :
      (∑ ξ : ZMod p × ZMod p,
        f z * (ZMod.stdAddChar (-(ξ.1 * z.1 + ξ.2 * z.2)) : ℂ) *
          (ZMod.stdAddChar (ξ.1 * x.1 + ξ.2 * x.2) : ℂ)) =
        if z = x then ((p : ℂ) ^ 2) * f z else 0 := by
    have hprod :
        (∑ ξ : ZMod p × ZMod p,
          f z * (ZMod.stdAddChar (-(ξ.1 * z.1 + ξ.2 * z.2)) : ℂ) *
            (ZMod.stdAddChar (ξ.1 * x.1 + ξ.2 * x.2) : ℂ)) =
          f z * ((∑ ξ₁ : ZMod p, (ZMod.stdAddChar (ξ₁ * (x.1 - z.1)) : ℂ)) *
            (∑ ξ₂ : ZMod p, (ZMod.stdAddChar (ξ₂ * (x.2 - z.2)) : ℂ))) := by
      rw [Fintype.sum_prod_type (f := fun ξ : ZMod p × ZMod p ↦
        f z * (ZMod.stdAddChar (-(ξ.1 * z.1 + ξ.2 * z.2)) : ℂ) *
          (ZMod.stdAddChar (ξ.1 * x.1 + ξ.2 * x.2) : ℂ)), Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ₁ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ₂ _ ↦ ?_
      rw [mul_assoc, ← stdAddChar_add_mul, ← stdAddChar_add_mul]
      congr 2; ring
    rw [hprod, ZMod.sum_stdAddChar_mul_right, ZMod.sum_stdAddChar_mul_right]
    simp only [sub_eq_zero, Prod.ext_iff, eq_comm]
    split_ifs <;> simp_all [sq]; ring
  simp_rw [hinner]
  rw [expect_univ, Fintype.card_eq_nat_card, Nat.card_prod, Nat.card_zmod, NNRat.smul_def,
    NNRat.cast_inv, NNRat.cast_natCast, Finset.sum_ite_eq']
  simp only [mem_univ, ite_true]
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  push_cast
  field_simp

/-- Two-dimensional Parseval identity on `ZMod p × ZMod p`. -/
theorem fourier2_parseval {p : ℕ} [NeZero p] (f : ZMod p × ZMod p → ℂ) :
    ∑ ξ : ZMod p × ZMod p, ‖fourier2 f ξ‖ ^ 2 = 𝔼 x : ZMod p × ZMod p, ‖f x‖ ^ 2 := by
  refine Complex.ofReal_inj.mp ?_
  rw [Complex.ofReal_sum, Complex.ofReal_expect]
  have hterm (ξ : ZMod p × ZMod p) : ((‖fourier2 f ξ‖ ^ 2 : ℝ) : ℂ) =
      fourier2 f ξ * starRingEnd ℂ (fourier2 f ξ) := by
    rw [Complex.ofReal_pow, Complex.mul_conj']
  have hconj (ξ : ZMod p × ZMod p) : starRingEnd ℂ (fourier2 f ξ) =
      𝔼 x : ZMod p × ZMod p,
        (ZMod.stdAddChar (ξ.1 * x.1 + ξ.2 * x.2) : ℂ) * starRingEnd ℂ (f x) := by
    rw [fourier2_def, map_expect]
    refine Finset.expect_congr rfl fun x _ ↦ ?_
    rw [map_mul, ← stdAddChar_neg_eq_conj, neg_neg, mul_comm]
  simp_rw [hterm, hconj, mul_expect, ← Finset.expect_sum_comm, ← mul_assoc, ← Finset.sum_mul,
    fourier2_inversion, Complex.mul_conj', Complex.ofReal_pow]

/-- Orthogonality recovery of Fourier coefficients on `ZMod p × ZMod p`. -/
theorem fourier2_trigonometric {p : ℕ} [NeZero p] (c : ZMod p × ZMod p → ℂ)
    (ξ : ZMod p × ZMod p) :
    fourier2 (fun x ↦ ∑ η : ZMod p × ZMod p, c η * (ZMod.stdAddChar (η.1 * x.1 + η.2 * x.2) : ℂ))
      ξ = c ξ := by
  classical
  rw [fourier2_def]
  simp_rw [Finset.sum_mul, expect_sum_comm]
  have hterm (η : ZMod p × ZMod p) :
      (𝔼 x : ZMod p × ZMod p,
        c η * (ZMod.stdAddChar (η.1 * x.1 + η.2 * x.2) : ℂ) *
          (ZMod.stdAddChar (-(ξ.1 * x.1 + ξ.2 * x.2)) : ℂ)) =
        if η = ξ then c η else 0 := by
    have hmul :
        (𝔼 x : ZMod p × ZMod p,
          c η * (ZMod.stdAddChar (η.1 * x.1 + η.2 * x.2) : ℂ) *
            (ZMod.stdAddChar (-(ξ.1 * x.1 + ξ.2 * x.2)) : ℂ)) =
          c η * ((𝔼 x₁ : ZMod p, (ZMod.stdAddChar ((η.1 - ξ.1) * x₁) : ℂ)) *
            (𝔼 x₂ : ZMod p, (ZMod.stdAddChar ((η.2 - ξ.2) * x₂) : ℂ))) := by
      simp only [Finset.expect_univ, Fintype.sum_prod_type, Fintype.card_eq_nat_card, Nat.card_prod,
        Nat.card_zmod, NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [mul_assoc, ← stdAddChar_add_mul]
      have hexp :
          η.1 * x₁ + η.2 * x₂ + -(ξ.1 * x₁ + ξ.2 * x₂) =
            (η.1 - ξ.1) * x₁ + (η.2 - ξ.2) * x₂ := by ring
      rw [hexp, stdAddChar_add_mul]
      push_cast; ring
    rw [hmul]
    simp only [Finset.expect_univ, Fintype.card_eq_nat_card, Nat.card_zmod, NNRat.smul_def,
      NNRat.cast_inv, NNRat.cast_natCast, ZMod.sum_stdAddChar_mul, sub_eq_zero, Prod.ext_iff]
    have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    split_ifs <;> simp_all
  simp_rw [hterm]
  simp

/-- Coordinate-swap symmetry of `fourier2`. -/
theorem fourier2_swap {p : ℕ} [NeZero p] (f : ZMod p × ZMod p → ℂ) (ξ : ZMod p × ZMod p) :
    fourier2 (fun x ↦ f (x.2, x.1)) (ξ.2, ξ.1) = fourier2 f ξ := by
  rw [fourier2_def, fourier2_def]
  refine Fintype.expect_equiv (Equiv.prodComm (ZMod p) (ZMod p)) _ _ fun x ↦ ?_
  simp only [Equiv.prodComm_apply]
  congr 3
  simp [add_comm, mul_comm]

/-- Three-dimensional Parseval identity on `ZMod p × (ZMod p × ZMod p)`. -/
theorem parseval3 {p : ℕ} [NeZero p] (G : ZMod p × (ZMod p × ZMod p) → ℂ) :
    (∑ m₂ : ZMod p, ∑ h : ZMod p × ZMod p,
      ‖𝔼 x₂ : ZMod p, 𝔼 z : ZMod p × ZMod p,
        G (x₂, z) * (ZMod.stdAddChar (h.1 * z.1 + h.2 * z.2 - m₂ * x₂) : ℂ)‖ ^ 2) =
      𝔼 x₂ : ZMod p, 𝔼 z : ZMod p × ZMod p, ‖G (x₂, z)‖ ^ 2 := by
  classical
  refine Complex.ofReal_inj.mp ?_
  rw [Complex.ofReal_sum, Complex.ofReal_expect]
  simp_rw [Complex.ofReal_sum, Complex.ofReal_expect, Complex.ofReal_pow, ← Complex.mul_conj',
    map_expect, map_mul, expect_mul, mul_expect]
  simp_rw [← expect_sum_comm]
  have hinner (x₂ x₂' : ZMod p) (z z' : ZMod p × ZMod p) :
      (∑ m₂ : ZMod p, ∑ h : ZMod p × ZMod p,
        G (x₂, z) * (ZMod.stdAddChar (h.1 * z.1 + h.2 * z.2 - m₂ * x₂) : ℂ) *
          (starRingEnd ℂ (G (x₂', z')) *
            starRingEnd ℂ (ZMod.stdAddChar (h.1 * z'.1 + h.2 * z'.2 - m₂ * x₂') : ℂ))) =
        if x₂ = x₂' ∧ z = z' then ((p : ℂ) ^ 3) * (G (x₂, z) * starRingEnd ℂ (G (x₂', z')))
        else 0 := by
    rw [Finset.sum_comm]
    have hprod :
        (∑ h : ZMod p × ZMod p, ∑ m₂ : ZMod p,
          G (x₂, z) * (ZMod.stdAddChar (h.1 * z.1 + h.2 * z.2 - m₂ * x₂) : ℂ) *
            (starRingEnd ℂ (G (x₂', z')) *
              starRingEnd ℂ (ZMod.stdAddChar (h.1 * z'.1 + h.2 * z'.2 - m₂ * x₂') : ℂ))) =
          G (x₂, z) * starRingEnd ℂ (G (x₂', z')) *
            ((∑ h₁ : ZMod p, (ZMod.stdAddChar (h₁ * (z.1 - z'.1)) : ℂ)) *
              (∑ h₂ : ZMod p, (ZMod.stdAddChar (h₂ * (z.2 - z'.2)) : ℂ)) *
              (∑ m₂ : ZMod p, (ZMod.stdAddChar (m₂ * (x₂' - x₂)) : ℂ))) := by
      rw [← univ_product_univ, sum_product]
      have hrhs :
          G (x₂, z) * starRingEnd ℂ (G (x₂', z')) *
            ((∑ h₁ : ZMod p, (ZMod.stdAddChar (h₁ * (z.1 - z'.1)) : ℂ)) *
              (∑ h₂ : ZMod p, (ZMod.stdAddChar (h₂ * (z.2 - z'.2)) : ℂ)) *
              (∑ m₂ : ZMod p, (ZMod.stdAddChar (m₂ * (x₂' - x₂)) : ℂ))) =
            ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ m₂ : ZMod p,
              G (x₂, z) * starRingEnd ℂ (G (x₂', z')) *
                ((ZMod.stdAddChar (h₁ * (z.1 - z'.1)) : ℂ) *
                  ((ZMod.stdAddChar (h₂ * (z.2 - z'.2)) : ℂ) *
                    (ZMod.stdAddChar (m₂ * (x₂' - x₂)) : ℂ))) := by
        rw [mul_assoc (∑ h₁ : ZMod p, _)]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [hrhs]
      refine Finset.sum_congr rfl fun h₁ _ ↦ Finset.sum_congr rfl fun h₂ _ ↦
        Finset.sum_congr rfl fun m₂ _ ↦ ?_
      have hl :
          (G (x₂, z) * starRingEnd ℂ (G (x₂', z'))) *
            ((ZMod.stdAddChar (h₁ * (z.1 - z'.1)) : ℂ) *
              ((ZMod.stdAddChar (h₂ * (z.2 - z'.2)) : ℂ) *
                (ZMod.stdAddChar (m₂ * (x₂' - x₂)) : ℂ))) =
            G (x₂, z) * starRingEnd ℂ (G (x₂', z')) *
              (ZMod.stdAddChar (h₁ * (z.1 - z'.1) + h₂ * (z.2 - z'.2) + m₂ * (x₂' - x₂)) : ℂ) := by
        rw [← stdAddChar_add_mul, ← stdAddChar_add_mul, add_assoc]
      rw [← stdAddChar_neg_eq_conj, hl]
      have hexp :
          ((h₁, h₂).1 * z.1 + (h₁, h₂).2 * z.2 - m₂ * x₂) +
            -((h₁, h₂).1 * z'.1 + (h₁, h₂).2 * z'.2 - m₂ * x₂') =
            h₁ * (z.1 - z'.1) + h₂ * (z.2 - z'.2) + m₂ * (x₂' - x₂) := by
        simp; ring
      calc G (x₂, z) * (ZMod.stdAddChar ((h₁, h₂).1 * z.1 + (h₁, h₂).2 * z.2 - m₂ * x₂) : ℂ) *
            (starRingEnd ℂ (G (x₂', z')) *
              (ZMod.stdAddChar (-((h₁, h₂).1 * z'.1 + (h₁, h₂).2 * z'.2 - m₂ * x₂')) : ℂ))
          = (G (x₂, z) * starRingEnd ℂ (G (x₂', z'))) *
              ((ZMod.stdAddChar ((h₁, h₂).1 * z.1 + (h₁, h₂).2 * z.2 - m₂ * x₂) : ℂ) *
                (ZMod.stdAddChar (-((h₁, h₂).1 * z'.1 + (h₁, h₂).2 * z'.2 - m₂ * x₂')) : ℂ)) := by
            ring
        _ = _ := by rw [← stdAddChar_add_mul, hexp]
    rw [hprod]
    simp_rw [ZMod.sum_stdAddChar_mul_right, sub_eq_zero, Prod.ext_iff, eq_comm]
    split_ifs with h1 h2 h3 <;> simp_all [pow_succ]
    ring
  have hstep :
      (𝔼 x₂ : ZMod p, 𝔼 z : ZMod p × ZMod p, 𝔼 x₂' : ZMod p, 𝔼 z' : ZMod p × ZMod p,
        ∑ m₂ : ZMod p, ∑ h : ZMod p × ZMod p,
          G (x₂, z) * (ZMod.stdAddChar (h.1 * z.1 + h.2 * z.2 - m₂ * x₂) : ℂ) *
            (starRingEnd ℂ (G (x₂', z')) *
              starRingEnd ℂ (ZMod.stdAddChar (h.1 * z'.1 + h.2 * z'.2 - m₂ * x₂') : ℂ))) =
        𝔼 x₂ : ZMod p, 𝔼 z : ZMod p × ZMod p, 𝔼 x₂' : ZMod p, 𝔼 z' : ZMod p × ZMod p,
          if x₂ = x₂' ∧ z = z' then ((p : ℂ) ^ 3) * (G (x₂, z) * starRingEnd ℂ (G (x₂', z')))
          else 0 := by
    refine Finset.expect_congr rfl fun x₂ _ ↦ Finset.expect_congr rfl fun z _ ↦
      Finset.expect_congr rfl fun x₂' _ ↦ Finset.expect_congr rfl fun z' _ ↦ hinner x₂ x₂' z z'
  rw [hstep]
  refine Finset.expect_congr rfl fun x₂ _ ↦ Finset.expect_congr rfl fun z _ ↦ ?_
  simp_rw [expect_univ, Fintype.card_eq_nat_card, Nat.card_prod, Nat.card_zmod, NNRat.smul_def,
    NNRat.cast_inv, NNRat.cast_natCast, ← Finset.mul_sum]
  have hsum :
      (∑ x₂' : ZMod p, ∑ z' : ZMod p × ZMod p,
        if x₂ = x₂' ∧ z = z' then ((p : ℂ) ^ 3) * (G (x₂, z) * starRingEnd ℂ (G (x₂', z')))
        else 0) = ((p : ℂ) ^ 3) * (G (x₂, z) * starRingEnd ℂ (G (x₂, z))) := by
    rw [Finset.sum_eq_single x₂ (fun b _ hb ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun h ↦
        absurd h.1 hb.symm)
      (fun h ↦ absurd (mem_univ x₂) h)]
    rw [Finset.sum_eq_single z (fun b _ hb ↦ ite_eq_right fun h ↦ absurd h.2 hb.symm)
      (fun h ↦ absurd (mem_univ z) h)]
    simp
  rw [hsum]
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  push_cast
  field_simp

end Papers.arxiv_2501_04887
