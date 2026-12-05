module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vidya Sagar, Shikha Patel, and Shayan Srinivasa
Garani, "Decoding Algorithms for Two-dimensional Constacyclic Codes over $\mathbb{F}_q$",
arXiv:2505.06201 (v1), https://arxiv.org/abs/2505.06201. Original paper copyright (c) 2025 the
author(s), licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2505_06201/README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2505_06201.ConstacyclicStructure

import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# 2-D Finite Field Fourier Transform and Properties

This module formalizes Section 4.1 and Section 4.2 of `arXiv:2505.06201v1`,
including 2-D FFFT inversion, injectivity, non-surjectivity, shift properties, convolution
theorems (with the counterexample and sharp constacyclic repair for Theorem 6(2)), and 2-D
conjugate symmetry, using standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_06201.iffft2D_ffft2D`, `Papers.arxiv_2505_06201.ffft2D_iffft2D`,
  `Papers.arxiv_2505_06201.ffft2DLinearEquiv`, `Papers.arxiv_2505_06201.ffft2D_injective`,
  and `Papers.arxiv_2505_06201.not_surjective_ffft2D`: 2-D FFFT inversion, injectivity, and
  non-surjectivity (Lemma 3 and Remark 2).
* `Papers.arxiv_2505_06201.ffft2D_colConstacyclicShift` and
  `Papers.arxiv_2505_06201.ffft2D_rowConstacyclicShift`: 2-D constacyclic shift properties in the
  transform domain (Theorem 5).
* `Papers.arxiv_2505_06201.ffft2D_entrywiseMul_iff`,
  `Papers.arxiv_2505_06201.ffft2D_conv_to_mul_cyclic_counterexample`,
  `Papers.arxiv_2505_06201.ffft2D_constacyclicConv2D`, and
  `Papers.arxiv_2505_06201.ffft2D_mul_iff_constacyclicConv2D`: 2-D convolution theorems, the
  counterexample to the cyclic claim in Theorem 6(2), and its sharp constacyclic repair.
* `Papers.arxiv_2505_06201.ffft2D_eq_iff_pow_card_eq` and
  `Papers.arxiv_2505_06201.mem_range_algebraMap_iff_ffft2D_pow_card`: 2-D conjugate symmetry
  property (Theorem 7).

## Source correspondence

* Section 4.1, Remark 2 (lines 427–429) and Lemma 3 (`\label{lem1}`, lines 439–496).
* Section 4.2, Theorem 5 (lines 538–559), Theorem 6 (lines 560–589), and Theorem 7 (`\label{th3}`,
  lines 592–622).

## Formalization notes

* Theorem 6(2) (lines 569–574) states that $C_{\theta,\phi} = A_{\theta,\phi} B_{\theta,\phi}$
  iff $c$ is the cyclic 2-D convolution of $a$ and $b$; this fails for general
  $(\lambda_1, \lambda_2)$ (`ffft2D_conv_to_mul_cyclic_counterexample`), and holds for
  $(\lambda_1, \lambda_2)$-constacyclic convolution (`ffft2D_mul_iff_constacyclicConv2D`).
-/

public section

namespace Papers.arxiv_2505_06201

/-! ### Lemma 3 & Remark 2: Inversion, Equivalence, Injectivity, and Non-Surjectivity -/

section InversionAndEquiv

private lemma ortho_sum {E : Type*} [Field E] {L : ℕ} {ζ : E}
    (hζ : IsPrimitiveRoot ζ L) (hL : (L : E) ≠ 0) (a b : Fin L) :
    (∑ k : Fin L, (ζ ^ (a : ℕ)) ^ (k : ℕ) * ((ζ ^ (b : ℕ)) ^ (k : ℕ))⁻¹) =
      if a = b then (L : E) else 0 := by
  have hL0 : L ≠ 0 := by rintro rfl; exact hL (by simp)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hL0
  let r : E := ζ ^ (a : ℕ) * (ζ ^ (b : ℕ))⁻¹
  have hsum : (∑ k : Fin L, (ζ ^ (a : ℕ)) ^ (k : ℕ) * ((ζ ^ (b : ℕ)) ^ (k : ℕ))⁻¹) =
      ∑ k ∈ Finset.range L, r ^ k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [r, mul_pow, inv_pow]
  rw [hsum]
  split_ifs with hab
  · subst hab
    simp [r, mul_inv_cancel₀ (pow_ne_zero _ hζ0)]
  · have hr1 : r ≠ 1 := by
      intro hr
      apply hab
      apply Fin.ext
      refine hζ.pow_inj a.isLt b.isLt ?_
      rwa [mul_inv_eq_one₀ (pow_ne_zero _ hζ0)] at hr
    have hrL : r ^ L = 1 := by
      simp only [r, mul_pow, inv_pow]
      rw [← pow_mul, mul_comm (a : ℕ) L, pow_mul, hζ.pow_eq_one, one_pow, one_mul,
        ← pow_mul, mul_comm (b : ℕ) L, pow_mul, hζ.pow_eq_one, one_pow, inv_one]
    have hmul : (∑ k ∈ Finset.range L, r ^ k) * (r - 1) = 0 := by
      rw [geom_sum_mul, hrL, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hr1)

private lemma sum_swap_four {E : Type*} [AddCommMonoid E] {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    (f : α₁ → α₂ → β₁ → β₂ → E) :
    (∑ x : α₁, ∑ y : α₂, ∑ u : β₁, ∑ v : β₂, f x y u v) =
      ∑ u : β₁, ∑ v : β₂, ∑ x : α₁, ∑ y : α₂, f x y u v := by
  calc (∑ x : α₁, ∑ y : α₂, ∑ u : β₁, ∑ v : β₂, f x y u v)
      = ∑ x : α₁, ∑ u : β₁, ∑ y : α₂, ∑ v : β₂, f x y u v :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ u : β₁, ∑ x : α₁, ∑ y : α₂, ∑ v : β₂, f x y u v := Finset.sum_comm
    _ = ∑ u : β₁, ∑ x : α₁, ∑ v : β₂, ∑ y : α₂, f x y u v :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ u : β₁, ∑ v : β₂, ∑ x : α₁, ∑ y : α₂, f x y u v :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Lemma 3 (`\label{lem1}`, lines 439–496), entrywise inversion: applying `iffft2D` to
`ffft2D γ β ζ₁ ζ₂ c` recovers `algebraMap F E (c i j)`. -/
theorem iffft2D_ffft2D_apply {F E : Type*} [Field F] [Field E] [Algebra F E] {M N : ℕ}
    {γ β ζ₁ ζ₂ : E} (hγ : γ ≠ 0) (hβ : β ≠ 0)
    (hζ₁ : IsPrimitiveRoot ζ₁ M) (hζ₂ : IsPrimitiveRoot ζ₂ N)
    (hM : (M : E) ≠ 0) (hN : (N : E) ≠ 0)
    (c : Matrix (Fin M) (Fin N) F) (i : Fin M) (j : Fin N) :
    iffft2D γ β ζ₁ ζ₂ (ffft2D γ β ζ₁ ζ₂ c) i j = algebraMap F E (c i j) := by
  rw [iffft2D_apply]
  simp_rw [ffft2D_apply, Finset.sum_mul]
  have h1 : ∀ (θ : Fin M) (φ : Fin N) (k : Fin M) (k' : Fin N),
      algebraMap F E (c k k') * (γ * ζ₁ ^ (θ : ℕ)) ^ (k : ℕ) * (β * ζ₂ ^ (φ : ℕ)) ^ (k' : ℕ) *
          ((γ * ζ₁ ^ (θ : ℕ)) ^ (i : ℕ))⁻¹ * ((β * ζ₂ ^ (φ : ℕ)) ^ (j : ℕ))⁻¹ =
        algebraMap F E (c k k') * (γ ^ (k : ℕ) * (γ ^ (i : ℕ))⁻¹) *
          (β ^ (k' : ℕ) * (β ^ (j : ℕ))⁻¹) *
          ((ζ₁ ^ (k : ℕ)) ^ (θ : ℕ) * ((ζ₁ ^ (i : ℕ)) ^ (θ : ℕ))⁻¹) *
          ((ζ₂ ^ (k' : ℕ)) ^ (φ : ℕ) * ((ζ₂ ^ (j : ℕ)) ^ (φ : ℕ))⁻¹) := by
    intro θ φ k k'
    simp only [mul_pow, mul_inv, pow_right_comm _ _ (θ : ℕ), pow_right_comm _ _ (φ : ℕ)]
    ring
  simp_rw [h1]
  have hswap : (∑ θ : Fin M, ∑ φ : Fin N, ∑ k : Fin M, ∑ k' : Fin N,
        algebraMap F E (c k k') * (γ ^ (k : ℕ) * (γ ^ (i : ℕ))⁻¹) *
          (β ^ (k' : ℕ) * (β ^ (j : ℕ))⁻¹) *
          ((ζ₁ ^ (k : ℕ)) ^ (θ : ℕ) * ((ζ₁ ^ (i : ℕ)) ^ (θ : ℕ))⁻¹) *
          ((ζ₂ ^ (k' : ℕ)) ^ (φ : ℕ) * ((ζ₂ ^ (j : ℕ)) ^ (φ : ℕ))⁻¹)) =
      ∑ k : Fin M, ∑ k' : Fin N, algebraMap F E (c k k') * (γ ^ (k : ℕ) * (γ ^ (i : ℕ))⁻¹) *
        (β ^ (k' : ℕ) * (β ^ (j : ℕ))⁻¹) *
        (∑ θ : Fin M, (ζ₁ ^ (k : ℕ)) ^ (θ : ℕ) * ((ζ₁ ^ (i : ℕ)) ^ (θ : ℕ))⁻¹) *
        (∑ φ : Fin N, (ζ₂ ^ (k' : ℕ)) ^ (φ : ℕ) * ((ζ₂ ^ (j : ℕ)) ^ (φ : ℕ))⁻¹) := by
    calc _ = ∑ k : Fin M, ∑ k' : Fin N, ∑ θ : Fin M, ∑ φ : Fin N,
          algebraMap F E (c k k') * (γ ^ (k : ℕ) * (γ ^ (i : ℕ))⁻¹) *
            (β ^ (k' : ℕ) * (β ^ (j : ℕ))⁻¹) *
            ((ζ₁ ^ (k : ℕ)) ^ (θ : ℕ) * ((ζ₁ ^ (i : ℕ)) ^ (θ : ℕ))⁻¹) *
            ((ζ₂ ^ (k' : ℕ)) ^ (φ : ℕ) * ((ζ₂ ^ (j : ℕ)) ^ (φ : ℕ))⁻¹) :=
          sum_swap_four _
      _ = _ := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
          rw [Finset.sum_comm]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [hswap]
  simp_rw [ortho_sum hζ₁ hM, ortho_sum hζ₂ hN]
  simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [mul_inv_cancel₀ (pow_ne_zero _ hγ), mul_inv_cancel₀ (pow_ne_zero _ hβ), mul_one, mul_one]
  calc ((M : E) * (N : E))⁻¹ * (algebraMap F E (c i j) * (M : E) * (N : E))
      = algebraMap F E (c i j) * (((M : E) * (N : E)) * ((M : E) * (N : E))⁻¹) := by ring
    _ = algebraMap F E (c i j) := by rw [mul_inv_cancel₀ (mul_ne_zero hM hN), mul_one]

/-- Lemma 3, matrix inversion: `iffft2D γ β ζ₁ ζ₂ (ffft2D γ β ζ₁ ζ₂ c) =
c.map (algebraMap F E)`. -/
theorem iffft2D_ffft2D {F E : Type*} [Field F] [Field E] [Algebra F E] {M N : ℕ}
    {γ β ζ₁ ζ₂ : E} (hγ : γ ≠ 0) (hβ : β ≠ 0)
    (hζ₁ : IsPrimitiveRoot ζ₁ M) (hζ₂ : IsPrimitiveRoot ζ₂ N)
    (hM : (M : E) ≠ 0) (hN : (N : E) ≠ 0) (c : Matrix (Fin M) (Fin N) F) :
    iffft2D γ β ζ₁ ζ₂ (ffft2D γ β ζ₁ ζ₂ c) = c.map (algebraMap F E) := by
  ext i j
  exact iffft2D_ffft2D_apply hγ hβ hζ₁ hζ₂ hM hN c i j

/-- Lemma 3, right inverse over `E`:
`ffft2D γ β ζ₁ ζ₂ (iffft2D γ β ζ₁ ζ₂ C) = C`. -/
theorem ffft2D_iffft2D {E : Type*} [Field E] {M N : ℕ} {γ β ζ₁ ζ₂ : E}
    (hγ : γ ≠ 0) (hβ : β ≠ 0) (hζ₁ : IsPrimitiveRoot ζ₁ M) (hζ₂ : IsPrimitiveRoot ζ₂ N)
    (hM : (M : E) ≠ 0) (hN : (N : E) ≠ 0) (C : Matrix (Fin M) (Fin N) E) :
    ffft2D γ β ζ₁ ζ₂ (iffft2D γ β ζ₁ ζ₂ C) = C := by
  ext θ φ
  rw [ffft2D_apply]
  simp_rw [iffft2D_apply, Algebra.algebraMap_self, RingHom.id_apply]
  have h1 : ∀ (i : Fin M) (j : Fin N) (θ' : Fin M) (φ' : Fin N),
      ((M : E) * (N : E))⁻¹ * (C θ' φ' * ((γ * ζ₁ ^ (θ' : ℕ)) ^ (i : ℕ))⁻¹ *
          ((β * ζ₂ ^ (φ' : ℕ)) ^ (j : ℕ))⁻¹) *
          (γ * ζ₁ ^ (θ : ℕ)) ^ (i : ℕ) * (β * ζ₂ ^ (φ : ℕ)) ^ (j : ℕ) =
        ((M : E) * (N : E))⁻¹ * C θ' φ' * (γ ^ (i : ℕ) * (γ ^ (i : ℕ))⁻¹) *
          (β ^ (j : ℕ) * (β ^ (j : ℕ))⁻¹) *
          ((ζ₁ ^ (θ : ℕ)) ^ (i : ℕ) * ((ζ₁ ^ (θ' : ℕ)) ^ (i : ℕ))⁻¹) *
          ((ζ₂ ^ (φ : ℕ)) ^ (j : ℕ) * ((ζ₂ ^ (φ' : ℕ)) ^ (j : ℕ))⁻¹) := by
    intro i j θ' φ'
    simp only [mul_pow, mul_inv]
    ring
  simp_rw [Finset.mul_sum, Finset.sum_mul, h1]
  simp_rw [mul_inv_cancel₀ (pow_ne_zero _ hγ), mul_inv_cancel₀ (pow_ne_zero _ hβ), mul_one]
  have hswap : (∑ i : Fin M, ∑ j : Fin N, ∑ θ' : Fin M, ∑ φ' : Fin N,
        ((M : E) * (N : E))⁻¹ * C θ' φ' *
          ((ζ₁ ^ (θ : ℕ)) ^ (i : ℕ) * ((ζ₁ ^ (θ' : ℕ)) ^ (i : ℕ))⁻¹) *
          ((ζ₂ ^ (φ : ℕ)) ^ (j : ℕ) * ((ζ₂ ^ (φ' : ℕ)) ^ (j : ℕ))⁻¹)) =
      ∑ θ' : Fin M, ∑ φ' : Fin N, ((M : E) * (N : E))⁻¹ * C θ' φ' *
        (∑ i : Fin M, (ζ₁ ^ (θ : ℕ)) ^ (i : ℕ) * ((ζ₁ ^ (θ' : ℕ)) ^ (i : ℕ))⁻¹) *
        (∑ j : Fin N, (ζ₂ ^ (φ : ℕ)) ^ (j : ℕ) * ((ζ₂ ^ (φ' : ℕ)) ^ (j : ℕ))⁻¹) := by
    calc _ = ∑ θ' : Fin M, ∑ φ' : Fin N, ∑ i : Fin M, ∑ j : Fin N,
          ((M : E) * (N : E))⁻¹ * C θ' φ' *
            ((ζ₁ ^ (θ : ℕ)) ^ (i : ℕ) * ((ζ₁ ^ (θ' : ℕ)) ^ (i : ℕ))⁻¹) *
            ((ζ₂ ^ (φ : ℕ)) ^ (j : ℕ) * ((ζ₂ ^ (φ' : ℕ)) ^ (j : ℕ))⁻¹) :=
          sum_swap_four _
      _ = _ := by
          refine Finset.sum_congr rfl fun θ' _ ↦ Finset.sum_congr rfl fun φ' _ ↦ ?_
          rw [Finset.sum_comm]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [hswap]
  simp_rw [ortho_sum hζ₁ hM, ortho_sum hζ₂ hN]
  simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  calc ((M : E) * (N : E))⁻¹ * C θ φ * (M : E) * (N : E)
      = C θ φ * (((M : E) * (N : E)) * ((M : E) * (N : E))⁻¹) := by ring
    _ = C θ φ := by rw [mul_inv_cancel₀ (mul_ne_zero hM hN), mul_one]

/-- The 2-D FFFT as an `E`-linear equivalence on `Matrix (Fin M) (Fin N) E`. -/
def ffft2DLinearEquiv {E : Type*} [Field E] {M N : ℕ} (γ β ζ₁ ζ₂ : E)
    (hγ : γ ≠ 0) (hβ : β ≠ 0) (hζ₁ : IsPrimitiveRoot ζ₁ M) (hζ₂ : IsPrimitiveRoot ζ₂ N)
    (hM : (M : E) ≠ 0) (hN : (N : E) ≠ 0) :
    Matrix (Fin M) (Fin N) E ≃ₗ[E] Matrix (Fin M) (Fin N) E where
  toFun := ffft2D γ β ζ₁ ζ₂
  invFun := iffft2D γ β ζ₁ ζ₂
  map_add' := ffft2D_add γ β ζ₁ ζ₂
  map_smul' r C := by
    ext θ φ
    simp [ffft2D_apply, Finset.mul_sum, mul_assoc]
  left_inv C := by simpa using iffft2D_ffft2D hγ hβ hζ₁ hζ₂ hM hN C
  right_inv C := ffft2D_iffft2D hγ hβ hζ₁ hζ₂ hM hN C

@[simp, grind =]
theorem ffft2DLinearEquiv_apply {E : Type*} [Field E] {M N : ℕ} {γ β ζ₁ ζ₂ : E}
    {hγ : γ ≠ 0} {hβ : β ≠ 0} {hζ₁ : IsPrimitiveRoot ζ₁ M} {hζ₂ : IsPrimitiveRoot ζ₂ N}
    {hM : (M : E) ≠ 0} {hN : (N : E) ≠ 0} (C : Matrix (Fin M) (Fin N) E) :
    ffft2DLinearEquiv γ β ζ₁ ζ₂ hγ hβ hζ₁ hζ₂ hM hN C = ffft2D γ β ζ₁ ζ₂ C := by
  rfl

@[simp, grind =]
theorem ffft2DLinearEquiv_symm_apply {E : Type*} [Field E] {M N : ℕ} {γ β ζ₁ ζ₂ : E}
    {hγ : γ ≠ 0} {hβ : β ≠ 0} {hζ₁ : IsPrimitiveRoot ζ₁ M} {hζ₂ : IsPrimitiveRoot ζ₂ N}
    {hM : (M : E) ≠ 0} {hN : (N : E) ≠ 0} (C : Matrix (Fin M) (Fin N) E) :
    (ffft2DLinearEquiv γ β ζ₁ ζ₂ hγ hβ hζ₁ hζ₂ hM hN).symm C = iffft2D γ β ζ₁ ζ₂ C := by
  rfl

/-- Remark 2 (lines 427–429): `ffft2D γ β ζ₁ ζ₂` is injective on `Matrix (Fin M) (Fin N) F`. -/
theorem ffft2D_injective {F E : Type*} [Field F] [Field E] [Algebra F E] {M N : ℕ}
    {γ β ζ₁ ζ₂ : E} (hγ : γ ≠ 0) (hβ : β ≠ 0)
    (hζ₁ : IsPrimitiveRoot ζ₁ M) (hζ₂ : IsPrimitiveRoot ζ₂ N)
    (hM : (M : E) ≠ 0) (hN : (N : E) ≠ 0) :
    Function.Injective
      (ffft2D γ β ζ₁ ζ₂ : Matrix (Fin M) (Fin N) F → Matrix (Fin M) (Fin N) E) := by
  intro c₁ c₂ h
  ext i j
  apply (algebraMap F E).injective
  have h1 := congrArg (fun C ↦ iffft2D γ β ζ₁ ζ₂ C i j) h
  rwa [iffft2D_ffft2D_apply hγ hβ hζ₁ hζ₂ hM hN,
    iffft2D_ffft2D_apply hγ hβ hζ₁ hζ₂ hM hN] at h1

/-- Remark 2 (lines 427–429): when `|F| < |E|` and `M, N > 0`, `ffft2D` is not surjective from
`Matrix (Fin M) (Fin N) F` to `Matrix (Fin M) (Fin N) E`. -/
theorem not_surjective_ffft2D {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    [Fintype F] [Fintype E] {M N : ℕ} [NeZero M] [NeZero N] (γ β ζ₁ ζ₂ : E)
    (hcard : Fintype.card F < Fintype.card E) :
    ¬ Function.Surjective
        (ffft2D γ β ζ₁ ζ₂ : Matrix (Fin M) (Fin N) F → Matrix (Fin M) (Fin N) E) := by
  intro hsurj
  have hle := Fintype.card_le_of_surjective _ hsurj
  change Fintype.card (Fin M → Fin N → E) ≤ Fintype.card (Fin M → Fin N → F) at hle
  simp only [Fintype.card_fun, Fintype.card_fin] at hle
  have hlt : (Fintype.card F ^ N) ^ M < (Fintype.card E ^ N) ^ M :=
    Nat.pow_lt_pow_left (Nat.pow_lt_pow_left hcard (NeZero.ne N)) (NeZero.ne M)
  omega

end InversionAndEquiv

/-! ### Theorem 5: 2-D Constacyclic Shift Properties in the Transform Domain -/

section ShiftProperties

/-- Theorem 5(1) (lines 540–556): column `μ₁`-constacyclic shift multiplies frequency entry
`(θ, φ)` by `γ * ζ₁ ^ (θ : ℕ)`. -/
theorem ffft2D_colConstacyclicShift {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {M N : ℕ} [NeZero M] {μ₁ : Fˣ} {γ β ζ₁ ζ₂ : E}
    (hγ : γ ^ M = algebraMap F E (μ₁ : F)) (hζ₁ : ζ₁ ^ M = 1)
    (a : Matrix (Fin M) (Fin N) F) (θ : Fin M) (φ : Fin N) :
    ffft2D γ β ζ₁ ζ₂ (colConstacyclicShift F M N μ₁ a) θ φ =
      γ * ζ₁ ^ (θ : ℕ) * ffft2D γ β ζ₁ ζ₂ a θ φ := by
  cases M with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    rw [ffft2D_apply, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, colConstacyclicShift_apply,
      TauCeti.constacyclicShift_apply_zero, Fin.val_succ,
      TauCeti.constacyclicShift_apply_succ, map_mul]
    have hpow : algebraMap F E (μ₁ : F) = (γ * ζ₁ ^ (θ : ℕ)) ^ (m + 1) := by
      rw [mul_pow, ← pow_mul, mul_comm (θ : ℕ), pow_mul, hζ₁, one_pow, mul_one, hγ]
    have hzero : (∑ j : Fin N, algebraMap F E (a (Fin.last m) j) * algebraMap F E (μ₁ : F) *
          (β * ζ₂ ^ (φ : ℕ)) ^ (j : ℕ)) =
        ∑ j : Fin N, algebraMap F E (a (Fin.last m) j) *
          (γ * ζ₁ ^ (θ : ℕ)) ^ ((Fin.last m : Fin (m + 1)) : ℕ) *
          (γ * ζ₁ ^ (θ : ℕ)) * (β * ζ₂ ^ (φ : ℕ)) ^ (j : ℕ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hpow, Fin.val_last, pow_succ]
      ring
    have hsucc : (∑ i : Fin m, ∑ j : Fin N, algebraMap F E (a i.castSucc j) *
          (γ * ζ₁ ^ (θ : ℕ)) ^ ((i : ℕ) + 1) * (β * ζ₂ ^ (φ : ℕ)) ^ (j : ℕ)) =
        ∑ i : Fin m, ∑ j : Fin N, algebraMap F E (a i.castSucc j) *
          (γ * ζ₁ ^ (θ : ℕ)) ^ ((i.castSucc : Fin (m + 1)) : ℕ) *
          (γ * ζ₁ ^ (θ : ℕ)) * (β * ζ₂ ^ (φ : ℕ)) ^ (j : ℕ) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.val_castSucc, pow_succ]
      ring
    rw [hzero, hsucc, add_comm, ← Fin.sum_univ_castSucc (fun i : Fin (m + 1) ↦
      ∑ j : Fin N, algebraMap F E (a i j) * (γ * ζ₁ ^ (θ : ℕ)) ^ (i : ℕ) *
        (γ * ζ₁ ^ (θ : ℕ)) * (β * ζ₂ ^ (φ : ℕ)) ^ (j : ℕ))]
    rw [ffft2D_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- Theorem 5(2) (lines 542–558): row `μ₂`-constacyclic shift multiplies frequency entry `(θ, φ)`
by `β * ζ₂ ^ (φ : ℕ)`. -/
theorem ffft2D_rowConstacyclicShift {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {M N : ℕ} [NeZero N] {μ₂ : Fˣ} {γ β ζ₁ ζ₂ : E}
    (hβ : β ^ N = algebraMap F E (μ₂ : F)) (hζ₂ : ζ₂ ^ N = 1)
    (a : Matrix (Fin M) (Fin N) F) (θ : Fin M) (φ : Fin N) :
    ffft2D γ β ζ₁ ζ₂ (rowConstacyclicShift F M N μ₂ a) θ φ =
      β * ζ₂ ^ (φ : ℕ) * ffft2D γ β ζ₁ ζ₂ a θ φ := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ n =>
    rw [ffft2D_apply, ffft2D_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, rowConstacyclicShift_apply,
      TauCeti.constacyclicShift_apply_zero, Fin.val_succ,
      TauCeti.constacyclicShift_apply_succ, map_mul]
    have hpow : algebraMap F E (μ₂ : F) = (β * ζ₂ ^ (φ : ℕ)) ^ (n + 1) := by
      rw [mul_pow, ← pow_mul, mul_comm (φ : ℕ), pow_mul, hζ₂, one_pow, mul_one, hβ]
    have hzero : algebraMap F E (a i (Fin.last n)) * algebraMap F E (μ₂ : F) *
          (γ * ζ₁ ^ (θ : ℕ)) ^ (i : ℕ) =
        β * ζ₂ ^ (φ : ℕ) * (algebraMap F E (a i (Fin.last n)) *
          (γ * ζ₁ ^ (θ : ℕ)) ^ (i : ℕ) *
          (β * ζ₂ ^ (φ : ℕ)) ^ ((Fin.last n : Fin (n + 1)) : ℕ)) := by
      rw [hpow, Fin.val_last, pow_succ]
      ring
    have hsucc : (∑ j : Fin n, algebraMap F E (a i j.castSucc) *
          (γ * ζ₁ ^ (θ : ℕ)) ^ (i : ℕ) * (β * ζ₂ ^ (φ : ℕ)) ^ ((j : ℕ) + 1)) =
        ∑ j : Fin n, β * ζ₂ ^ (φ : ℕ) * (algebraMap F E (a i j.castSucc) *
          (γ * ζ₁ ^ (θ : ℕ)) ^ (i : ℕ) *
          (β * ζ₂ ^ (φ : ℕ)) ^ ((j.castSucc : Fin (n + 1)) : ℕ)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.val_castSucc, pow_succ]
      ring
    rw [hzero, hsucc, add_comm, ← Finset.mul_sum, ← mul_add, ← Finset.mul_sum]
    congr 1
    exact (Fin.sum_univ_castSucc (fun j : Fin (n + 1) ↦
      algebraMap F E (a i j) * (γ * ζ₁ ^ (θ : ℕ)) ^ (i : ℕ) * (β * ζ₂ ^ (φ : ℕ)) ^ (j : ℕ))).symm

end ShiftProperties

/-! ### Theorem 6: Convolutional Properties, Counterexample, and Sharp Repair -/

section ConvolutionalProperties

private lemma pow_sub_mod_eq {E : Type*} [Field E] {L : ℕ} {ζ : E}
    (hζ_pow : ζ ^ L = 1) (hζ_ne : ζ ≠ 0) (a b : Fin L) :
    ζ ^ (((a : ℕ) + L - (b : ℕ)) % L) = ζ ^ (a : ℕ) * (ζ ^ (b : ℕ))⁻¹ := by
  have hb : (b : ℕ) ≤ (a : ℕ) + L := by omega
  have hmod : ((a : ℕ) + L - (b : ℕ)) % L + L * (((a : ℕ) + L - (b : ℕ)) / L) =
      (a : ℕ) + L - (b : ℕ) := Nat.mod_add_div _ _
  have hpow : ζ ^ (((a : ℕ) + L - (b : ℕ)) % L) * ζ ^ (b : ℕ) = ζ ^ (a : ℕ) := by
    calc ζ ^ (((a : ℕ) + L - (b : ℕ)) % L) * ζ ^ (b : ℕ)
        = ζ ^ (((a : ℕ) + L - (b : ℕ)) % L) * (ζ ^ L) ^ (((a : ℕ) + L - (b : ℕ)) / L) *
            ζ ^ (b : ℕ) := by simp [hζ_pow]
      _ = ζ ^ (((a : ℕ) + L - (b : ℕ)) % L + L * (((a : ℕ) + L - (b : ℕ)) / L) + (b : ℕ)) := by
          simp only [← pow_mul, ← pow_add]
      _ = ζ ^ ((a : ℕ) + L) := by rw [hmod, Nat.sub_add_cancel hb]
      _ = ζ ^ (a : ℕ) := by rw [pow_add, hζ_pow, mul_one]
  exact (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hζ_ne)).mpr hpow

/-- Theorem 6(1) (lines 563–567): entrywise multiplication in the time domain corresponds to
cyclic convolution in the frequency domain mixed with the cyclic FFFT of `a`. -/
theorem ffft2D_entrywiseMul_iff {F E : Type*} [Field F] [Field E] [Algebra F E] {M N : ℕ}
    [NeZero M] [NeZero N] {γ β ζ₁ ζ₂ : E} (hγ : γ ≠ 0) (hβ : β ≠ 0)
    (hζ₁ : IsPrimitiveRoot ζ₁ M) (hζ₂ : IsPrimitiveRoot ζ₂ N)
    (hM : (M : E) ≠ 0) (hN : (N : E) ≠ 0) (a b c : Matrix (Fin M) (Fin N) F) :
    (∀ i j, c i j = a i j * b i j) ↔
      ∀ θ φ, ffft2D γ β ζ₁ ζ₂ c θ φ = ((M : E) * (N : E))⁻¹ *
        ∑ θ' : Fin M, ∑ φ' : Fin N,
          ffft2D 1 1 ζ₁ ζ₂ a
            ⟨((θ : ℕ) + M - (θ' : ℕ)) % M, Nat.mod_lt _ (NeZero.pos M)⟩
            ⟨((φ : ℕ) + N - (φ' : ℕ)) % N, Nat.mod_lt _ (NeZero.pos N)⟩ *
          ffft2D γ β ζ₁ ζ₂ b θ' φ' := by
  let d : Matrix (Fin M) (Fin N) F := Matrix.of fun i j ↦ a i j * b i j
  have hd : ∀ θ φ, ffft2D γ β ζ₁ ζ₂ d θ φ = ((M : E) * (N : E))⁻¹ *
      ∑ θ' : Fin M, ∑ φ' : Fin N,
        ffft2D 1 1 ζ₁ ζ₂ a
          ⟨((θ : ℕ) + M - (θ' : ℕ)) % M, Nat.mod_lt _ (NeZero.pos M)⟩
          ⟨((φ : ℕ) + N - (φ' : ℕ)) % N, Nat.mod_lt _ (NeZero.pos N)⟩ *
        ffft2D γ β ζ₁ ζ₂ b θ' φ' := by
    intro θ φ
    have hζ₁_ne : ζ₁ ≠ 0 := hζ₁.ne_zero (NeZero.ne M)
    have hζ₂_ne : ζ₂ ≠ 0 := hζ₂.ne_zero (NeZero.ne N)
    have hA : ∀ θ' : Fin M, ∀ φ' : Fin N,
        ffft2D 1 1 ζ₁ ζ₂ a
          ⟨((θ : ℕ) + M - (θ' : ℕ)) % M, Nat.mod_lt _ (NeZero.pos M)⟩
          ⟨((φ : ℕ) + N - (φ' : ℕ)) % N, Nat.mod_lt _ (NeZero.pos N)⟩ =
        ∑ i : Fin M, ∑ j : Fin N, algebraMap F E (a i j) *
          (γ * ζ₁ ^ (θ : ℕ)) ^ (i : ℕ) * (β * ζ₂ ^ (φ : ℕ)) ^ (j : ℕ) *
          ((γ * ζ₁ ^ (θ' : ℕ)) ^ (i : ℕ))⁻¹ * ((β * ζ₂ ^ (φ' : ℕ)) ^ (j : ℕ))⁻¹ := by
      intro θ' φ'
      rw [ffft2D_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [one_mul, pow_sub_mod_eq hζ₁.pow_eq_one hζ₁_ne θ θ',
        pow_sub_mod_eq hζ₂.pow_eq_one hζ₂_ne φ φ']
      have hγi : γ ^ (i : ℕ) * (γ ^ (i : ℕ))⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hγ)
      have hβj : β ^ (j : ℕ) * (β ^ (j : ℕ))⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hβ)
      calc algebraMap F E (a i j) * (ζ₁ ^ (θ : ℕ) * (ζ₁ ^ (θ' : ℕ))⁻¹) ^ (i : ℕ) *
            (ζ₂ ^ (φ : ℕ) * (ζ₂ ^ (φ' : ℕ))⁻¹) ^ (j : ℕ)
          = algebraMap F E (a i j) *
              ((γ ^ (i : ℕ) * (γ ^ (i : ℕ))⁻¹) * (ζ₁ ^ (θ : ℕ)) ^ (i : ℕ) *
                ((ζ₁ ^ (θ' : ℕ)) ^ (i : ℕ))⁻¹) *
              ((β ^ (j : ℕ) * (β ^ (j : ℕ))⁻¹) * (ζ₂ ^ (φ : ℕ)) ^ (j : ℕ) *
                ((ζ₂ ^ (φ' : ℕ)) ^ (j : ℕ))⁻¹) := by
            simp only [hγi, hβj, one_mul, mul_pow, inv_pow]
        _ = _ := by simp only [mul_pow, mul_inv]; ring
    simp_rw [hA, Finset.sum_mul, Finset.mul_sum]
    have hswap : ((M : E) * (N : E))⁻¹ *
        ∑ θ' : Fin M, ∑ φ' : Fin N, ∑ i : Fin M, ∑ j : Fin N,
          algebraMap F E (a i j) * (γ * ζ₁ ^ (θ : ℕ)) ^ (i : ℕ) *
            (β * ζ₂ ^ (φ : ℕ)) ^ (j : ℕ) * ((γ * ζ₁ ^ (θ' : ℕ)) ^ (i : ℕ))⁻¹ *
            ((β * ζ₂ ^ (φ' : ℕ)) ^ (j : ℕ))⁻¹ * ffft2D γ β ζ₁ ζ₂ b θ' φ' =
        ∑ i : Fin M, ∑ j : Fin N,
          algebraMap F E (a i j) *
            iffft2D γ β ζ₁ ζ₂ (ffft2D γ β ζ₁ ζ₂ b) i j *
            (γ * ζ₁ ^ (θ : ℕ)) ^ (i : ℕ) * (β * ζ₂ ^ (φ : ℕ)) ^ (j : ℕ) := by
      rw [Finset.mul_sum]
      calc _ = ∑ θ' : Fin M, ∑ φ' : Fin N, ∑ i : Fin M, ∑ j : Fin N,
            ((M : E) * (N : E))⁻¹ * (algebraMap F E (a i j) * (γ * ζ₁ ^ (θ : ℕ)) ^ (i : ℕ) *
              (β * ζ₂ ^ (φ : ℕ)) ^ (j : ℕ) * ((γ * ζ₁ ^ (θ' : ℕ)) ^ (i : ℕ))⁻¹ *
              ((β * ζ₂ ^ (φ' : ℕ)) ^ (j : ℕ))⁻¹ * ffft2D γ β ζ₁ ζ₂ b θ' φ') := by
            refine Finset.sum_congr rfl fun θ' _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun φ' _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact Finset.mul_sum _ _ _
        _ = ∑ i : Fin M, ∑ j : Fin N, ∑ θ' : Fin M, ∑ φ' : Fin N,
            ((M : E) * (N : E))⁻¹ * (algebraMap F E (a i j) * (γ * ζ₁ ^ (θ : ℕ)) ^ (i : ℕ) *
              (β * ζ₂ ^ (φ : ℕ)) ^ (j : ℕ) * ((γ * ζ₁ ^ (θ' : ℕ)) ^ (i : ℕ))⁻¹ *
              ((β * ζ₂ ^ (φ' : ℕ)) ^ (j : ℕ))⁻¹ * ffft2D γ β ζ₁ ζ₂ b θ' φ') :=
            sum_swap_four _
        _ = _ := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [iffft2D_apply]
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun θ' _ ↦ Finset.sum_congr rfl fun φ' _ ↦ ?_
            ring
    calc ffft2D γ β ζ₁ ζ₂ d θ φ
        = ∑ i : Fin M, ∑ j : Fin N, algebraMap F E (a i j) *
            iffft2D γ β ζ₁ ζ₂ (ffft2D γ β ζ₁ ζ₂ b) i j *
            (γ * ζ₁ ^ (θ : ℕ)) ^ (i : ℕ) * (β * ζ₂ ^ (φ : ℕ)) ^ (j : ℕ) := by
          rw [ffft2D_apply]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [iffft2D_ffft2D_apply hγ hβ hζ₁ hζ₂ hM hN]
          simp [d, map_mul]
      _ = _ := by
          rw [← hswap]
          simp_rw [Finset.mul_sum]
  constructor
  · intro hc θ φ
    have hcd : c = d := by ext i j; exact hc i j
    rw [hcd, hd]
  · intro h i j
    have hffft : ffft2D γ β ζ₁ ζ₂ c = ffft2D γ β ζ₁ ζ₂ d := by
      ext θ φ; exact (h θ φ).trans (hd θ φ).symm
    exact congrArg (fun m ↦ m i j) (ffft2D_injective hγ hβ hζ₁ hζ₂ hM hN hffft)

private lemma shiftAddModEquiv_left {L : ℕ} (i' i'' : Fin L) :
    (((i'' : ℕ) + (i' : ℕ)) % L + L - (i' : ℕ)) % L = (i'' : ℕ) := by
  by_cases h : (i'' : ℕ) + (i' : ℕ) < L
  · rw [Nat.mod_eq_of_lt h]
    have h1 : (i'' : ℕ) + (i' : ℕ) + L - (i' : ℕ) = (i'' : ℕ) + L := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i''.isLt]
  · have hlt : (i'' : ℕ) + (i' : ℕ) - L < L := by omega
    have hmod : ((i'' : ℕ) + (i' : ℕ)) % L = (i'' : ℕ) + (i' : ℕ) - L := by
      calc ((i'' : ℕ) + (i' : ℕ)) % L
          = (((i'' : ℕ) + (i' : ℕ) - L) + L) % L := congrArg (· % L) (by omega)
        _ = (i'' : ℕ) + (i' : ℕ) - L := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    rw [hmod]
    have h2 : (i'' : ℕ) + (i' : ℕ) - L + L - (i' : ℕ) = (i'' : ℕ) := by omega
    rw [h2, Nat.mod_eq_of_lt i''.isLt]

private lemma shiftAddModEquiv_right {L : ℕ} (i' i : Fin L) :
    (((i : ℕ) + L - (i' : ℕ)) % L + (i' : ℕ)) % L = (i : ℕ) := by
  by_cases h : (i : ℕ) < (i' : ℕ)
  · have hlt : (i : ℕ) + L - (i' : ℕ) < L := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have h1 : (i : ℕ) + L - (i' : ℕ) + (i' : ℕ) = (i : ℕ) + L := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · have hlt : (i : ℕ) - (i' : ℕ) < L := by omega
    have hmod : ((i : ℕ) + L - (i' : ℕ)) % L = (i : ℕ) - (i' : ℕ) := by
      have h1 : (i : ℕ) + L - (i' : ℕ) = ((i : ℕ) - (i' : ℕ)) + L := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    rw [hmod]
    have h2 : (i : ℕ) - (i' : ℕ) + (i' : ℕ) = (i : ℕ) := by omega
    rw [h2, Nat.mod_eq_of_lt i.isLt]

private def shiftAddModEquiv (L : ℕ) [NeZero L] (i' : Fin L) : Fin L ≃ Fin L where
  toFun i'' := ⟨((i'' : ℕ) + (i' : ℕ)) % L, Nat.mod_lt _ (NeZero.pos L)⟩
  invFun i := ⟨((i : ℕ) + L - (i' : ℕ)) % L, Nat.mod_lt _ (NeZero.pos L)⟩
  left_inv i'' := Fin.ext (shiftAddModEquiv_left i' i'')
  right_inv i := Fin.ext (shiftAddModEquiv_right i' i)

private lemma if_lt_mul_pow_shift {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {L : ℕ} [NeZero L] {μ : F} {x : E} (hx : x ^ L = algebraMap F E μ) (i' i'' : Fin L) :
    let i := shiftAddModEquiv L i' i''
    algebraMap F E (if (i : ℕ) < (i' : ℕ) then μ else 1) * x ^ (i : ℕ) =
      x ^ (i'' : ℕ) * x ^ (i' : ℕ) := by
  intro i
  by_cases hsum : (i'' : ℕ) + (i' : ℕ) < L
  · have hi : (i : ℕ) = (i'' : ℕ) + (i' : ℕ) := Nat.mod_eq_of_lt hsum
    have hnot : ¬ (i : ℕ) < (i' : ℕ) := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), map_one, one_mul, hi, pow_add]
  · have hlt : (i'' : ℕ) + (i' : ℕ) - L < L := by omega
    have hi : (i : ℕ) = (i'' : ℕ) + (i' : ℕ) - L := by
      calc ((i'' : ℕ) + (i' : ℕ)) % L
          = (((i'' : ℕ) + (i' : ℕ) - L) + L) % L := congrArg (· % L) (by omega)
        _ = (i'' : ℕ) + (i' : ℕ) - L := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    have hlt' : (i : ℕ) < (i' : ℕ) := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt' h), ← hx, ← pow_add, ← pow_add, hi]
    congr 1
    omega

/-- Theorem 6(2), constacyclic convolution identity: the 2-D FFFT turns `constacyclicConv2D`
into entrywise multiplication in the frequency domain. -/
theorem ffft2D_constacyclicConv2D {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {M N : ℕ} [NeZero M] [NeZero N] {μ₁ μ₂ : F} {γ β ζ₁ ζ₂ : E}
    (hγ : γ ^ M = algebraMap F E μ₁) (hβ : β ^ N = algebraMap F E μ₂)
    (hζ₁ : ζ₁ ^ M = 1) (hζ₂ : ζ₂ ^ N = 1)
    (a b : Matrix (Fin M) (Fin N) F) (θ : Fin M) (φ : Fin N) :
    ffft2D γ β ζ₁ ζ₂ (constacyclicConv2D μ₁ μ₂ a b) θ φ =
      ffft2D γ β ζ₁ ζ₂ a θ φ * ffft2D γ β ζ₁ ζ₂ b θ φ := by
  let x : E := γ * ζ₁ ^ (θ : ℕ)
  let y : E := β * ζ₂ ^ (φ : ℕ)
  have hx : x ^ M = algebraMap F E μ₁ := by
    rw [mul_pow, hγ, ← pow_mul, mul_comm (θ : ℕ), pow_mul, hζ₁, one_pow, mul_one]
  have hy : y ^ N = algebraMap F E μ₂ := by
    rw [mul_pow, hβ, ← pow_mul, mul_comm (φ : ℕ), pow_mul, hζ₂, one_pow, mul_one]
  rw [ffft2D_apply]
  simp_rw [constacyclicConv2D_apply, map_sum, Finset.sum_mul]
  have hre : ∀ (i' : Fin M) (j' : Fin N),
      (∑ i : Fin M, ∑ j : Fin N,
        algebraMap F E ((if (i : ℕ) < (i' : ℕ) then μ₁ else 1) *
          (if (j : ℕ) < (j' : ℕ) then μ₂ else 1) *
          a ⟨((i : ℕ) + M - (i' : ℕ)) % M, Nat.mod_lt _ (NeZero.pos M)⟩
            ⟨((j : ℕ) + N - (j' : ℕ)) % N, Nat.mod_lt _ (NeZero.pos N)⟩ *
          b i' j') * x ^ (i : ℕ) * y ^ (j : ℕ)) =
      ∑ i'' : Fin M, ∑ j'' : Fin N,
        (algebraMap F E (a i'' j'') * x ^ (i'' : ℕ) * y ^ (j'' : ℕ)) *
        (algebraMap F E (b i' j') * x ^ (i' : ℕ) * y ^ (j' : ℕ)) := by
    intro i' j'
    refine Fintype.sum_equiv (shiftAddModEquiv M i').symm _ _ fun i ↦ ?_
    refine Fintype.sum_equiv (shiftAddModEquiv N j').symm _ _ fun j ↦ ?_
    have hi_inv : ((shiftAddModEquiv M i').symm i : ℕ) = ((i : ℕ) + M - (i' : ℕ)) % M := rfl
    have hj_inv : ((shiftAddModEquiv N j').symm j : ℕ) = ((j : ℕ) + N - (j' : ℕ)) % N := rfl
    have hix := if_lt_mul_pow_shift hx i' ((shiftAddModEquiv M i').symm i)
    have hjy := if_lt_mul_pow_shift hy j' ((shiftAddModEquiv N j').symm j)
    simp only [Equiv.apply_symm_apply, hi_inv, hj_inv] at hix hjy
    simp only [map_mul]
    calc algebraMap F E (if (i : ℕ) < (i' : ℕ) then μ₁ else 1) *
          algebraMap F E (if (j : ℕ) < (j' : ℕ) then μ₂ else 1) *
          algebraMap F E (a ⟨((i : ℕ) + M - (i' : ℕ)) % M, _⟩
            ⟨((j : ℕ) + N - (j' : ℕ)) % N, _⟩) *
          algebraMap F E (b i' j') * x ^ (i : ℕ) * y ^ (j : ℕ)
        = (algebraMap F E (if (i : ℕ) < (i' : ℕ) then μ₁ else 1) * x ^ (i : ℕ)) *
          (algebraMap F E (if (j : ℕ) < (j' : ℕ) then μ₂ else 1) * y ^ (j : ℕ)) *
          algebraMap F E (a ⟨((i : ℕ) + M - (i' : ℕ)) % M, _⟩
            ⟨((j : ℕ) + N - (j' : ℕ)) % N, _⟩) *
          algebraMap F E (b i' j') := by ring
      _ = (x ^ (((i : ℕ) + M - (i' : ℕ)) % M) * x ^ (i' : ℕ)) *
          (y ^ (((j : ℕ) + N - (j' : ℕ)) % N) * y ^ (j' : ℕ)) *
          algebraMap F E (a ((shiftAddModEquiv M i').symm i)
            ((shiftAddModEquiv N j').symm j)) *
          algebraMap F E (b i' j') := by rw [hix, hjy]; rfl
      _ = x ^ (i' : ℕ) * x ^ ((shiftAddModEquiv M i').symm i : ℕ) *
          y ^ (j' : ℕ) * y ^ ((shiftAddModEquiv N j').symm j : ℕ) *
          algebraMap F E (a ((shiftAddModEquiv M i').symm i)
            ((shiftAddModEquiv N j').symm j)) *
          algebraMap F E (b i' j') := by rw [hi_inv, hj_inv]; ring
      _ = _ := by ring
  calc ∑ i : Fin M, ∑ j : Fin N, ∑ i' : Fin M, ∑ j' : Fin N,
        algebraMap F E ((if (i : ℕ) < (i' : ℕ) then μ₁ else 1) *
          (if (j : ℕ) < (j' : ℕ) then μ₂ else 1) *
          a ⟨((i : ℕ) + M - (i' : ℕ)) % M, Nat.mod_lt _ (NeZero.pos M)⟩
            ⟨((j : ℕ) + N - (j' : ℕ)) % N, Nat.mod_lt _ (NeZero.pos N)⟩ *
          b i' j') * x ^ (i : ℕ) * y ^ (j : ℕ)
      = ∑ i' : Fin M, ∑ j' : Fin N, ∑ i : Fin M, ∑ j : Fin N,
          algebraMap F E ((if (i : ℕ) < (i' : ℕ) then μ₁ else 1) *
            (if (j : ℕ) < (j' : ℕ) then μ₂ else 1) *
            a ⟨((i : ℕ) + M - (i' : ℕ)) % M, Nat.mod_lt _ (NeZero.pos M)⟩
              ⟨((j : ℕ) + N - (j' : ℕ)) % N, Nat.mod_lt _ (NeZero.pos N)⟩ *
            b i' j') * x ^ (i : ℕ) * y ^ (j : ℕ) :=
          sum_swap_four _
    _ = ∑ i' : Fin M, ∑ j' : Fin N, ∑ i'' : Fin M, ∑ j'' : Fin N,
          (algebraMap F E (a i'' j'') * x ^ (i'' : ℕ) * y ^ (j'' : ℕ)) *
          (algebraMap F E (b i' j') * x ^ (i' : ℕ) * y ^ (j' : ℕ)) := by
        refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ hre i' j'
    _ = ffft2D γ β ζ₁ ζ₂ a θ φ * ffft2D γ β ζ₁ ζ₂ b θ φ := by
        simp only [ffft2D_apply, x, y, Finset.sum_mul, Finset.mul_sum]

/-- Theorem 6(2), sharp constacyclic repair: pointwise multiplication in the FFFT domain holds
if and only if `c = constacyclicConv2D μ₁ μ₂ a b`. -/
theorem ffft2D_mul_iff_constacyclicConv2D {F E : Type*} [Field F] [Field E] [Algebra F E]
    {M N : ℕ} [NeZero M] [NeZero N] {μ₁ μ₂ : F} {γ β ζ₁ ζ₂ : E}
    (hγ_pow : γ ^ M = algebraMap F E μ₁) (hβ_pow : β ^ N = algebraMap F E μ₂)
    (hγ : γ ≠ 0) (hβ : β ≠ 0) (hζ₁ : IsPrimitiveRoot ζ₁ M) (hζ₂ : IsPrimitiveRoot ζ₂ N)
    (hM : (M : E) ≠ 0) (hN : (N : E) ≠ 0) (a b c : Matrix (Fin M) (Fin N) F) :
    (∀ θ φ, ffft2D γ β ζ₁ ζ₂ c θ φ =
        ffft2D γ β ζ₁ ζ₂ a θ φ * ffft2D γ β ζ₁ ζ₂ b θ φ) ↔
      c = constacyclicConv2D μ₁ μ₂ a b := by
  constructor
  · intro h
    apply ffft2D_injective hγ hβ hζ₁ hζ₂ hM hN
    ext θ φ
    exact (h θ φ).trans (ffft2D_constacyclicConv2D hγ_pow hβ_pow hζ₁.pow_eq_one hζ₂.pow_eq_one
      a b θ φ).symm
  · rintro rfl θ φ
    exact ffft2D_constacyclicConv2D hγ_pow hβ_pow hζ₁.pow_eq_one hζ₂.pow_eq_one a b θ φ

/-- Specialization of Theorem 6(2) to the cyclic (`μ₁ = 1`, `μ₂ = 1`) case. -/
theorem ffft2D_mul_iff_cyclicConv2D {F E : Type*} [Field F] [Field E] [Algebra F E]
    {M N : ℕ} [NeZero M] [NeZero N] {γ β ζ₁ ζ₂ : E}
    (hγ_pow : γ ^ M = 1) (hβ_pow : β ^ N = 1)
    (hγ : γ ≠ 0) (hβ : β ≠ 0) (hζ₁ : IsPrimitiveRoot ζ₁ M) (hζ₂ : IsPrimitiveRoot ζ₂ N)
    (hM : (M : E) ≠ 0) (hN : (N : E) ≠ 0) (a b c : Matrix (Fin M) (Fin N) F) :
    (∀ θ φ, ffft2D γ β ζ₁ ζ₂ c θ φ =
        ffft2D γ β ζ₁ ζ₂ a θ φ * ffft2D γ β ζ₁ ζ₂ b θ φ) ↔
      c = cyclicConv2D a b := by
  rw [← constacyclicConv2D_one_one]
  exact ffft2D_mul_iff_constacyclicConv2D (by simpa using hγ_pow) (by simpa using hβ_pow)
    hγ hβ hζ₁ hζ₂ hM hN a b c

private lemma zmod3_two_eq_neg_one : (2 : ZMod 3) = -1 := by decide
private lemma zmod3_two_ne_zero : (2 : ZMod 3) ≠ 0 := by decide
private lemma zmod3_two_ne_one : (2 : ZMod 3) ≠ 1 := by decide

/-- Counterexample to Theorem 6(2) (lines 569–574): over `F = ZMod 3` and `E = GaloisField 3 2`
with `M = N = 2`, `μ₁ = μ₂ = 2`, `γ = β` (`γ ^ 2 = 2`), and `ζ = -1`, pointwise FFFT
multiplication holds for `a = b = Matrix.single 1 0 1` and `c = Matrix.single 0 0 2`, yet
`c ≠ cyclicConv2D a b`. -/
theorem ffft2D_conv_to_mul_cyclic_counterexample :
    ∃ (γ ζ : GaloisField 3 2),
      γ ≠ 0 ∧ γ ^ 2 = algebraMap (ZMod 3) (GaloisField 3 2) 2 ∧ IsPrimitiveRoot ζ 2 ∧
      let a : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.single 1 0 1
      let b : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.single 1 0 1
      let c : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.single 0 0 2
      (∀ θ φ : Fin 2,
        ffft2D γ γ ζ ζ c θ φ = ffft2D γ γ ζ ζ a θ φ * ffft2D γ γ ζ ζ b θ φ) ∧
        c ≠ cyclicConv2D a b := by
  have h3p : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hdvd : (Polynomial.X ^ 2 - Polynomial.C (2 : ZMod 3)) ∣
      (Polynomial.X ^ 3 ^ 2 - Polynomial.X) := by
    refine ⟨Polynomial.X * (Polynomial.X ^ 2 - 1) * (Polynomial.X ^ 4 + 1), ?_⟩
    rw [zmod3_two_eq_neg_one, map_neg, map_one]
    ring
  have hsp : Polynomial.IsSplittingField (ZMod 3) (GaloisField 3 2)
      (Polynomial.X ^ 3 ^ 2 - Polynomial.X) :=
    FiniteField.isSplittingField_of_nat_card_eq 3 2 (GaloisField.card 3 2 (by decide))
  have hsplit : Polynomial.Splits
      (Polynomial.map (algebraMap (ZMod 3) (GaloisField 3 2))
        (Polynomial.X ^ 2 - Polynomial.C (2 : ZMod 3))) := by
    refine hsp.splits.of_dvd ?_ (Polynomial.map_dvd _ hdvd)
    exact Polynomial.map_ne_zero (Polynomial.X_pow_sub_X_ne_zero (R := ZMod 3) (by decide))
  have hdeg : (Polynomial.map (algebraMap (ZMod 3) (GaloisField 3 2))
      (Polynomial.X ^ 2 - Polynomial.C (2 : ZMod 3))).degree ≠ 0 := by
    have hne : (Polynomial.X ^ 2 - Polynomial.C (2 : ZMod 3)) ≠ 0 :=
      Polynomial.X_pow_sub_C_ne_zero (by norm_num : 0 < 2) (2 : ZMod 3)
    rw [Polynomial.degree_map_eq_of_injective (algebraMap (ZMod 3) (GaloisField 3 2)).injective,
      Polynomial.degree_X_pow_sub_C (by norm_num : 0 < 2)]
    norm_num
  obtain ⟨γ, hγ_root⟩ := hsplit.exists_eval_eq_zero hdeg
  have hγ_sq : γ ^ 2 = algebraMap (ZMod 3) (GaloisField 3 2) 2 := by
    simpa [sub_eq_zero] using hγ_root
  have h2ne : algebraMap (ZMod 3) (GaloisField 3 2) 2 ≠ 0 := by
    intro h
    exact zmod3_two_ne_zero
      ((algebraMap (ZMod 3) (GaloisField 3 2)).injective (h.trans (map_zero _).symm))
  have hγ_ne : γ ≠ 0 := fun h ↦ h2ne (by rw [← hγ_sq, h]; norm_num)
  have hζ : IsPrimitiveRoot (-1 : GaloisField 3 2) 2 := IsPrimitiveRoot.neg_one 3 (by decide)
  refine ⟨γ, -1, hγ_ne, hγ_sq, hζ, ?_, ?_⟩
  · intro θ φ
    have h10 : ∀ (x y : GaloisField 3 2),
        ffft2D γ γ (-1) (-1) (Matrix.single 1 0 (1 : ZMod 3)) θ φ =
          γ * (-1 : GaloisField 3 2) ^ (θ : ℕ) := by
      intro _ _
      rw [ffft2D_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp
    have h00 : ffft2D γ γ (-1) (-1) (Matrix.single 0 0 (2 : ZMod 3)) θ φ =
        algebraMap (ZMod 3) (GaloisField 3 2) 2 := by
      rw [ffft2D_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp
    rw [h00, h10 γ γ, mul_mul_mul_comm, ← sq, ← sq, ← pow_mul, mul_comm (θ : ℕ), pow_mul]
    simp [hγ_sq]
  · intro h
    have h00 := congrArg (fun m : Matrix (Fin 2) (Fin 2) (ZMod 3) ↦ m 0 0) h
    rw [Matrix.single_apply, cyclicConv2D_apply, Fin.sum_univ_two] at h00
    simp only [Fin.sum_univ_two, Matrix.single_apply, Fin.ext_iff, Fin.val_zero, Fin.val_one] at h00
    norm_num at h00
    exact zmod3_two_ne_one h00

end ConvolutionalProperties

/-! ### Theorem 7: 2-D Conjugate Symmetry Property -/

section ConjugateSymmetry

/-- Theorem 7(a) (`\label{th3}`, lines 592–610): `C = ffft2D γ β ζ₁ ζ₂ c` for `c` over `F`
if and only if every `(C θ φ) ^ q` equals the conjugate-symmetry sum. -/
theorem ffft2D_eq_iff_pow_card_eq {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {M N : ℕ} (γ β ζ₁ ζ₂ : E) (C : Matrix (Fin M) (Fin N) E) (c : Matrix (Fin M) (Fin N) F) :
    C = ffft2D γ β ζ₁ ζ₂ c ↔
      ∀ θ φ, (C θ φ) ^ Fintype.card F =
        ∑ i : Fin M, ∑ j : Fin N, algebraMap F E (c i j) *
          (γ * ζ₁ ^ (θ : ℕ)) ^ ((i : ℕ) * Fintype.card F) *
          (β * ζ₂ ^ (φ : ℕ)) ^ ((j : ℕ) * Fintype.card F) := by
  let f : E →ₐ[F] E := FiniteField.frobeniusAlgHom F E
  have hf : ∀ x : E, f x = x ^ Fintype.card F := fun _ ↦ rfl
  have hf_rhs : ∀ (θ : Fin M) (φ : Fin N),
      f (ffft2D γ β ζ₁ ζ₂ c θ φ) =
        ∑ i : Fin M, ∑ j : Fin N, algebraMap F E (c i j) *
          (γ * ζ₁ ^ (θ : ℕ)) ^ ((i : ℕ) * Fintype.card F) *
          (β * ζ₂ ^ (φ : ℕ)) ^ ((j : ℕ) * Fintype.card F) := by
    intro θ φ
    rw [ffft2D_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_mul, map_pow, map_pow, AlgHom.commutes, hf, hf, ← pow_mul, ← pow_mul,
      mul_comm (Fintype.card F) (i : ℕ), mul_comm (Fintype.card F) (j : ℕ)]
  constructor
  · rintro rfl θ φ
    exact (hf _).symm.trans (hf_rhs θ φ)
  · intro h
    ext θ φ
    apply f.toRingHom.injective
    exact (hf _).trans ((h θ φ).trans (hf_rhs θ φ).symm)

/-- Theorem 7(b) (`\label{th3}`, lines 611–621): for `C = ffft2D γ β ζ₁ ζ₂ c` with `c` over `E`,
the entries of `c` lie in `F` iff `C` satisfies the 2-D conjugate symmetry equations. -/
theorem mem_range_algebraMap_iff_ffft2D_pow_card {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {M N : ℕ} {γ β ζ₁ ζ₂ : E}
    (hγ : γ ≠ 0) (hβ : β ≠ 0) (hζ₁ : IsPrimitiveRoot ζ₁ M) (hζ₂ : IsPrimitiveRoot ζ₂ N)
    (hM : (M : E) ≠ 0) (hN : (N : E) ≠ 0) (c : Matrix (Fin M) (Fin N) E) :
    (∀ i j, c i j ∈ Set.range (algebraMap F E)) ↔
      ∀ θ φ, (ffft2D γ β ζ₁ ζ₂ c θ φ) ^ Fintype.card F =
        ∑ i : Fin M, ∑ j : Fin N, c i j *
          (γ * ζ₁ ^ (θ : ℕ)) ^ ((i : ℕ) * Fintype.card F) *
          (β * ζ₂ ^ (φ : ℕ)) ^ ((j : ℕ) * Fintype.card F) := by
  let q := Fintype.card F
  let f : E →ₐ[F] E := FiniteField.frobeniusAlgHom F E
  have hf : ∀ x : E, f x = x ^ q := fun _ ↦ rfl
  obtain ⟨p, hp_charF, k, hp_prime, hcard⟩ := FiniteField.card' F
  have hcharE : CharP E p := charP_of_injective_algebraMap' F p
  have hcopM : q.Coprime M := by
    have hnd : ¬ p ∣ M := mt (CharP.cast_eq_zero_iff E p M).mpr hM
    rw [show q = p ^ (k : ℕ) from hcard]
    exact (hp_prime.coprime_iff_not_dvd.mpr hnd).pow_left k
  have hcopN : q.Coprime N := by
    have hnd : ¬ p ∣ N := mt (CharP.cast_eq_zero_iff E p N).mpr hN
    rw [show q = p ^ (k : ℕ) from hcard]
    exact (hp_prime.coprime_iff_not_dvd.mpr hnd).pow_left k
  have hpow_lhs : ∀ (θ : Fin M) (φ : Fin N),
      (ffft2D γ β ζ₁ ζ₂ c θ φ) ^ q =
        ffft2D (γ ^ q) (β ^ q) (ζ₁ ^ q) (ζ₂ ^ q) (c.map (· ^ q)) θ φ := by
    intro θ φ
    rw [← hf, ffft2D_apply, ffft2D_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Matrix.map_apply]
    rw [map_mul, map_mul, map_pow, map_pow, hf, hf, hf]
    congr 1
    · congr 1
      rw [mul_pow, pow_right_comm ζ₁ (θ : ℕ) q]
    · rw [mul_pow, pow_right_comm ζ₂ (φ : ℕ) q]
  have hpow_rhs : ∀ (θ : Fin M) (φ : Fin N),
      (∑ i : Fin M, ∑ j : Fin N, c i j *
          (γ * ζ₁ ^ (θ : ℕ)) ^ ((i : ℕ) * q) * (β * ζ₂ ^ (φ : ℕ)) ^ ((j : ℕ) * q)) =
        ffft2D (γ ^ q) (β ^ q) (ζ₁ ^ q) (ζ₂ ^ q) c θ φ := by
    intro θ φ
    rw [ffft2D_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    congr 1
    · congr 1
      rw [mul_comm (i : ℕ) q, pow_mul, mul_pow, ← pow_mul, mul_comm (θ : ℕ) q, pow_mul]
    · rw [mul_comm (j : ℕ) q, pow_mul, mul_pow, ← pow_mul, mul_comm (φ : ℕ) q, pow_mul]
  have hrhs_iff :
      (∀ θ φ, (ffft2D γ β ζ₁ ζ₂ c θ φ) ^ Fintype.card F =
        ∑ i : Fin M, ∑ j : Fin N, c i j *
          (γ * ζ₁ ^ (θ : ℕ)) ^ ((i : ℕ) * Fintype.card F) *
          (β * ζ₂ ^ (φ : ℕ)) ^ ((j : ℕ) * Fintype.card F)) ↔
      (∀ θ φ, ffft2D (γ ^ q) (β ^ q) (ζ₁ ^ q) (ζ₂ ^ q) (c.map (· ^ q)) θ φ =
        ffft2D (γ ^ q) (β ^ q) (ζ₁ ^ q) (ζ₂ ^ q) c θ φ) :=
    forall₂_congr fun θ φ ↦ by
      change (ffft2D γ β ζ₁ ζ₂ c θ φ) ^ q = _ ↔ _
      rw [hpow_lhs θ φ, hpow_rhs θ φ]
  rw [hrhs_iff]
  constructor
  · intro h θ φ
    have hmap : c.map (· ^ q) = c := by
      ext i j
      exact (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (c i j)).mpr (h i j)
    rw [hmap]
  · intro h i j
    have hinj := ffft2D_injective (F := E) (E := E) (pow_ne_zero q hγ) (pow_ne_zero q hβ)
      (hζ₁.pow_of_coprime q hcopM) (hζ₂.pow_of_coprime q hcopN) hM hN
    have heq : c.map (· ^ q) = c := hinj (by ext θ φ; exact h θ φ)
    have hij := congrArg (fun m : Matrix (Fin M) (Fin N) E ↦ m i j) heq
    exact (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (c i j)).mp hij

end ConjugateSymmetry

end Papers.arxiv_2505_06201
end
