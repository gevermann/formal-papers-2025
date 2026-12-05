module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Graf, "Constructing Hall-Littlewood
   Functions via a Deformation of the Bernstein Operator", arXiv:2511.01114 (v1),
   https://arxiv.org/abs/2511.01114v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.LaurentSeries
public import Papers.arxiv_2511_01114.Orthogonality
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stability of Skew Hall-Littlewood Structure Coefficients and Hall Polynomials

Formalizes Section 5 of `main.tex` (`arXiv:2511.01114v1`,
lines 870–986) together with all four verified counterexamples under standard Lean
axioms.

## Main declarations
- `lemma_5_1_alphaAdjointZ`, `lemma_5_1_betaAdjointNegZ`: `α_z^⊥ F = F[X + z]`,
  `β_{-z}^⊥ F = F[X - z]`.
- `skew_partitionCons_sub_eq_qGen_mul`, `skewB_partitionCons_sub_eq_bGen_mul`: disconnected
  skew-partition separation `Q_{(n, λ)/(n - k)} = q_k Q_λ` and its `B`-dual.
- `laurentUpperDeg`, `laurent_div_one_sub`: upper `z`-degree and division by `(1 - z)`.
- `skewPairingQ`, `skewPairingPolyQ`, `skewPairingSeriesQ`, `skew_stability_Q`,
  `skew_stability_B`: `ℚ[t]` polynomiality and sharp stabilization `m > μ₁ + ν₁`.
- `partitionEps`, `skewHLQCoeff`, `hallPolynomial`, `hallPolynomial_stabilizes`: Hall
  polynomials `g_{μ,ν}^λ(t)` and stabilization of `g_{μ, (n, ν)}^{(m, λ)}(t)`.
- `erratum_skew_inner_c_factor`, `erratum_skewHLQCoeff_missing_c_nu`,
  `erratum_thm_5_4_neg_r_deg_bound`, `erratum_thm_5_5_partition_bound`: verified counterexamples.

## Source correspondence
- Lemma 5.1 (`arXiv:2511.01114v1`, lines 870–880): `lemma_5_1_alphaAdjointZ`,
  `alphaAdjointZ_apply`, `alphaAdjointZ_apply_hlQ`, `lemma_5_1_betaAdjointNegZ`,
  `betaAdjointNegZ_apply`, `betaAdjointNegZ_apply_hlQ`.
- Lemma 5.2 (lines 884–891): `skew_partitionCons_sub_eq_qGen_mul`,
  `skewB_partitionCons_sub_eq_bGen_mul`.
- Lemma 5.3 (lines 895–901): `laurentUpperDeg`, `laurent_div_one_sub`,
  `laurent_div_one_sub_poly`.
- Theorem 5.4 (lines 905–965): `skewPairingQ_mem_poly`, `skewPairingPolyQ`,
  `skew_stability_Q`, `skew_stability_B`.
- Theorem 5.5 (lines 969–985): `partitionEps_partitionCons`, `hallPolynomial`,
  `hallPolynomial_stabilizes`.

## Formalization Notes
See `Papers/arxiv_2511_01114/README.md` (`## Formalization Notes`) and Section 4 below.
-/

public section

namespace Papers.arxiv_2511_01114

open TauCeti TauCeti.SymmetricFunction Finset DirectSum MvPolynomial
open YoungDiagram (ofPartition card_ofPartition)

/-! ### 1. Section 5.1 Lemmas 5.1–5.3 -/

section StabilityLemmas

/-- **Lemma 5.1 (first identity)**: the adjoint series `α_z^⊥` acts by plethystic addition
`F ↦ F[X + z]`. -/
theorem lemma_5_1_alphaAdjointZ (F : Type*) [Field F] :
    alphaAdjointZ F = plethysticAddZ F :=
  alphaAdjointZ_eq_plethysticAddZ

/-- Pointwise evaluation of `α_z^⊥ F = F[X + z]` on every symmetric function `G`. -/
theorem alphaAdjointZ_apply (F : Type*) [Field F] (G : SymmetricFunction F) :
    alphaAdjointZ F G = plethysticAddZ F G :=
  DFunLike.congr_fun alphaAdjointZ_eq_plethysticAddZ G

/-- Pointwise evaluation of `α_z^⊥` on Hall-Littlewood functions `Q_λ`. -/
theorem alphaAdjointZ_apply_hlQ {F : Type*} [Field F] {n : ℕ} (t : F) (lam : n.Partition) :
    alphaAdjointZ F (hlQ F t lam) = plethysticAddZ F (hlQ F t lam) :=
  alphaAdjointZ_apply F (hlQ F t lam)

/-- **Lemma 5.1 (second identity)**: the adjoint series `β_{-z}^⊥` acts by plethystic subtraction
`F ↦ F[X - z]`. -/
theorem lemma_5_1_betaAdjointNegZ (F : Type*) [Field F] :
    betaAdjointNegZ F = plethysticSubZ F :=
  betaAdjointNegZ_eq_plethysticSubZ

/-- Pointwise evaluation of `β_{-z}^⊥ F = F[X - z]` on every symmetric function `G`. -/
theorem betaAdjointNegZ_apply (F : Type*) [Field F] (G : SymmetricFunction F) :
    betaAdjointNegZ F G = plethysticSubZ F G :=
  DFunLike.congr_fun betaAdjointNegZ_eq_plethysticSubZ G

/-- Pointwise evaluation of `β_{-z}^⊥` on Hall-Littlewood functions `Q_λ`. -/
theorem betaAdjointNegZ_apply_hlQ {F : Type*} [Field F] {n : ℕ} (t : F) (lam : n.Partition) :
    betaAdjointNegZ F (hlQ F t lam) = plethysticSubZ F (hlQ F t lam) :=
  betaAdjointNegZ_apply F (hlQ F t lam)

/-- **Lemma 5.2 (Q-version)**: `Q_{(n, λ)/(n - k)} = q_k Q_λ` for `k ≥ 0` and `n > λ₁ + k`. -/
theorem skew_partitionCons_sub_eq_qGen_mul {F : Type*} [Field F] [CharZero F] {t : F}
    (ht : ∀ m : ℕ, 1 ≤ m → 1 - t ^ m ≠ 0) {d : ℕ} (lam : d.Partition) {k n : ℤ}
    (hk : 0 ≤ k) (hn : (partitionFirstPart lam : ℤ) + k < n) :
    hlSkewQ F t ht (partitionCons n.toNat lam (by omega))
      (Nat.Partition.indiscrete (n - k).toNat) = qGen F t k * hlQ F t lam := by
  obtain ⟨k₀, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  have hsub : (n - (k₀ : ℤ)).toNat = n.toNat - k₀ := by omega
  generalize (n - (k₀ : ℤ)).toNat = m at hsub ⊢
  subst hsub
  exact hlSkewQ_partitionCons_sub ht lam k₀ hn

/-- **Lemma 5.2 (dual B-version)**: `B_{(n, λ)/(n - k)} = b_k B_λ` for `k ≥ 0` and
`n > λ₁ + k`. -/
theorem skewB_partitionCons_sub_eq_bGen_mul {F : Type*} [Field F] [CharZero F] {t : F}
    (ht : ∀ m : ℕ, 1 ≤ m → 1 - t ^ m ≠ 0) {d : ℕ} (lam : d.Partition) {k n : ℤ}
    (hk : 0 ≤ k) (hn : (partitionFirstPart lam : ℤ) + k < n) :
    hlSkewB F t ht (partitionCons n.toNat lam (by omega))
      (Nat.Partition.indiscrete (n - k).toNat) = bGen F t k * hlB F t lam := by
  obtain ⟨k₀, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  have hsub : (n - (k₀ : ℤ)).toNat = n.toNat - k₀ := by omega
  generalize (n - (k₀ : ℤ)).toNat = m at hsub ⊢
  subst hsub
  exact hlSkewB_partitionCons_sub ht lam k₀ hn

section LaurentLemma

/-- Upper `z`-exponent degree of a Laurent polynomial `H(z)` (`0` when `H = 0`). -/
noncomputable def laurentUpperDeg {A : Type*} [CommRing A] (H : LaurentPolynomial A) : ℤ := by
  classical
  exact if h : H.coeff.support.Nonempty then H.coeff.support.sup' h id else 0

theorem laurentUpperDeg_def {A : Type*} [CommRing A] (H : LaurentPolynomial A) :
    laurentUpperDeg H = by
      classical
      exact if h : H.coeff.support.Nonempty then H.coeff.support.sup' h id else 0 := (rfl)

@[simp] theorem laurentUpperDeg_zero {A : Type*} [CommRing A] :
    laurentUpperDeg (0 : LaurentPolynomial A) = 0 := by
  classical
  rw [laurentUpperDeg_def]; simp

/-- Coefficients of `H` strictly above `laurentUpperDeg H` vanish. -/
theorem laurentUpperDeg_coeff_eq_zero_of_gt {A : Type*} [CommRing A] (H : LaurentPolynomial A)
    {k : ℤ} (hk : laurentUpperDeg H < k) : H.coeff k = 0 := by
  classical
  by_contra hne
  have hmem : k ∈ H.coeff.support := Finsupp.mem_support_iff.mpr hne
  have hne_supp : H.coeff.support.Nonempty := ⟨k, hmem⟩
  have hle : k ≤ laurentUpperDeg H := by
    rw [laurentUpperDeg_def]; simp only [hne_supp, ↓reduceDIte]
    exact Finset.le_sup' id hmem
  omega

/-- Any nonzero coefficient index `k` of `H` satisfies `k ≤ laurentUpperDeg H`. -/
theorem le_laurentUpperDeg_of_coeff_ne_zero {A : Type*} [CommRing A] {H : LaurentPolynomial A}
    {k : ℤ} (hk : H.coeff k ≠ 0) : k ≤ laurentUpperDeg H :=
  not_lt.mp fun hlt ↦ hk (laurentUpperDeg_coeff_eq_zero_of_gt H hlt)

/-- Upper bound criterion for `laurentUpperDeg H` when `H ≠ 0`. -/
theorem laurentUpperDeg_le_of_forall {A : Type*} [CommRing A] {H : LaurentPolynomial A}
    (hH : H ≠ 0) {D : ℤ} (hD : ∀ k : ℤ, D < k → H.coeff k = 0) :
    laurentUpperDeg H ≤ D := by
  classical
  have hne_supp : H.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (AddMonoidAlgebra.coeff_injective.ne hH)
  rw [laurentUpperDeg_def]; simp only [hne_supp, ↓reduceDIte]
  exact Finset.sup'_le hne_supp id fun k hk ↦
    not_lt.mp fun hgt ↦ (Finsupp.mem_support_iff.mp hk) (hD k hgt)

/-- Nonnegative upper bound criterion for `laurentUpperDeg H` (without requiring `H ≠ 0`). -/
theorem laurentUpperDeg_le_of_forall_nonneg {A : Type*} [CommRing A] (H : LaurentPolynomial A)
    {D : ℤ} (hD0 : 0 ≤ D) (hD : ∀ k : ℤ, D < k → H.coeff k = 0) :
    laurentUpperDeg H ≤ D := by
  by_cases hH : H = 0
  · subst hH; simpa using hD0
  · exact laurentUpperDeg_le_of_forall hH hD

/-- Formal geometric series `∑_{n ≥ 0} z^n` inverting `1 - z` in `LaurentSeries A`. -/
noncomputable def oneSubSingleGeomInv (A : Type*) [Semiring A] : LaurentSeries A :=
  HahnSeries.ofPowerSeries ℤ A (PowerSeries.mk fun _ ↦ (1 : A))

theorem oneSubSingleGeomInv_def (A : Type*) [Semiring A] :
    oneSubSingleGeomInv A = HahnSeries.ofPowerSeries ℤ A (PowerSeries.mk fun _ ↦ (1 : A)) := (rfl)

@[simp] theorem coeff_oneSubSingleGeomInv {A : Type*} [Semiring A] (m : ℤ) :
    (oneSubSingleGeomInv A).coeff m = if 0 ≤ m then 1 else 0 := by
  rw [oneSubSingleGeomInv_def, coeff_ofPowerSeries_int]; split_ifs <;> simp

/-- Left inverse relation `(1 - z) * ∑_{n ≥ 0} z^n = 1` in `LaurentSeries A`. -/
theorem one_sub_single_mul_oneSubSingleGeomInv (A : Type*) [Ring A] :
    (1 - HahnSeries.single (1 : ℤ) (1 : A)) * oneSubSingleGeomInv A = 1 := by
  refine HahnSeries.ext (funext fun m ↦ ?_)
  rw [sub_mul, one_mul, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, one_mul,
    coeff_oneSubSingleGeomInv, coeff_oneSubSingleGeomInv, HahnSeries.coeff_one]
  split_ifs <;> first | omega | simp

/-- Right inverse relation `(∑_{n ≥ 0} z^n) * (1 - z) = 1` in `LaurentSeries A`. -/
theorem oneSubSingleGeomInv_mul_one_sub_single (A : Type*) [Ring A] :
    oneSubSingleGeomInv A * (1 - HahnSeries.single (1 : ℤ) (1 : A)) = 1 := by
  refine HahnSeries.ext (funext fun m ↦ ?_)
  rw [mul_sub, mul_one, HahnSeries.coeff_sub, HahnSeries.coeff_mul_single, mul_one,
    coeff_oneSubSingleGeomInv, coeff_oneSubSingleGeomInv, HahnSeries.coeff_one]
  split_ifs <;> first | omega | simp

/-- `1 - z` is a unit in `LaurentSeries A` for any commutative ring `A`. -/
theorem isUnit_one_sub_single (A : Type*) [CommRing A] :
    IsUnit (1 - HahnSeries.single (1 : ℤ) (1 : A)) :=
  ⟨⟨1 - HahnSeries.single 1 1, oneSubSingleGeomInv A,
    one_sub_single_mul_oneSubSingleGeomInv A, oneSubSingleGeomInv_mul_one_sub_single A⟩, rfl⟩

private noncomputable def laurentDivTerm (A : Type*) [CommRing A] (k : ℤ) :
    LaurentPolynomial A :=
  if 0 < k then -(∑ j ∈ Finset.range k.toNat, LaurentPolynomial.T (j : ℤ))
  else if k = 0 then 0
  else ∑ j ∈ Finset.Icc 1 (-k).toNat, LaurentPolynomial.T (-(j : ℤ))

private lemma coeff_laurentSum_eq {ι A : Type*} [Semiring A] (s : Finset ι)
    (f : ι → LaurentPolynomial A) (k : ℤ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg₂ _ rfl ih

private lemma one_sub_T_mul_laurentDivTerm (A : Type*) [CommRing A] (k : ℤ) :
    (1 - LaurentPolynomial.T (1 : ℤ)) * laurentDivTerm A k + 1 = LaurentPolynomial.T k := by
  rw [laurentDivTerm]
  split_ifs with hk_pos hk0
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk_pos.le
    rw [Int.toNat_natCast, mul_neg, sub_mul, one_mul, Finset.mul_sum]
    have hT : (∑ x ∈ Finset.range m,
        (LaurentPolynomial.T 1 : LaurentPolynomial A) * LaurentPolynomial.T (x : ℤ)) =
        ∑ x ∈ Finset.range m, LaurentPolynomial.T ((x + 1 : ℕ) : ℤ) :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [← LaurentPolynomial.T_add]; congr 1; push_cast; ring
    rw [hT, neg_sub, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun x : ℕ ↦ (LaurentPolynomial.T (x : ℤ) : LaurentPolynomial A)) m,
      Nat.cast_zero, LaurentPolynomial.T_zero, sub_add_cancel]
  · subst hk0; simp
  · have hk_neg : k < 0 := lt_of_le_of_ne (not_lt.mp hk_pos) hk0
    let m := (-k).toNat
    have hm0 : 0 < m := by omega
    have hkm : k = -(m : ℤ) := by omega
    rw [sub_mul, one_mul, Finset.mul_sum]
    have hT : (∑ x ∈ Finset.Icc 1 m,
        (LaurentPolynomial.T 1 : LaurentPolynomial A) * LaurentPolynomial.T (-(x : ℤ))) =
        ∑ x ∈ Finset.Icc 1 m, LaurentPolynomial.T (-((x - 1 : ℕ) : ℤ)) :=
      Finset.sum_congr rfl fun x hx ↦ by
        rw [← LaurentPolynomial.T_add, Nat.cast_sub (Finset.mem_Icc.mp hx).1]; congr 1; ring
    have hsplit1 : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit2 : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsum_shift :
        (∑ x ∈ Finset.Icc 2 m, (LaurentPolynomial.T (-((x - 1 : ℕ) : ℤ) : ℤ) :
          LaurentPolynomial A)) =
        ∑ x ∈ Finset.Icc 1 (m - 1), LaurentPolynomial.T (-(x : ℤ)) :=
      Finset.sum_bij (fun x _ ↦ x - 1)
        (fun x hx ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hx; omega))
        (fun x hx y hy h ↦ by
          have := Finset.mem_Icc.mp hx; have := Finset.mem_Icc.mp hy; omega)
        (fun y hy ↦ ⟨y + 1, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hy; omega),
          by omega⟩)
        (fun _ _ ↦ rfl)
    rw [hT]
    nth_rw 1 [hsplit1]
    rw [Finset.sum_insert (by simp; omega), hsplit2, Finset.sum_insert (by simp), hsum_shift,
      Nat.sub_self, Nat.cast_zero, neg_zero, LaurentPolynomial.T_zero, ← hkm]; ring

private lemma coeff_laurentDivTerm_eq_zero_of_lt (A : Type*) [CommRing A] {k D j : ℤ}
    (hk : k ≤ D) (hj : max (D - 1) 0 < j) : (laurentDivTerm A k).coeff j = 0 := by
  rw [laurentDivTerm]
  split_ifs with hk_pos hk0
  · rw [← Finset.sum_neg_distrib, coeff_laurentSum_eq]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx_ne : (x : ℤ) ≠ j := by have := Finset.mem_range.mp hx; omega
    change -(LaurentPolynomial.T (x : ℤ) : LaurentPolynomial A).coeff j = 0
    rw [LaurentPolynomial.T_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hx_ne), neg_zero]
  · rfl
  · rw [coeff_laurentSum_eq]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hne : -(x : ℤ) ≠ j := by have := Finset.mem_Icc.mp hx; omega
    rw [LaurentPolynomial.T_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]

/-- **Lemma 5.3** (bounded-exponent form): decomposes `H(z) = (1 - z) L(z) + c` over any
commutative ring `A`, preserving any upper exponent bound `D` as `max (D - 1) 0`. -/
theorem laurent_div_one_sub_bound {A : Type*} [CommRing A] (H : LaurentPolynomial A) {D : ℤ}
    (hD : ∀ k : ℤ, D < k → H.coeff k = 0) :
    ∃ (L : LaurentPolynomial A) (c : A),
      H = (1 - LaurentPolynomial.T 1) * L + LaurentPolynomial.C c ∧
      LaurentPolynomial.toLaurentSeries H * oneSubSingleGeomInv A =
        LaurentPolynomial.toLaurentSeries L + HahnSeries.C c * oneSubSingleGeomInv A ∧
      (∀ k : ℤ, max (D - 1) 0 < k → L.coeff k = 0) ∧
      laurentUpperDeg L ≤ max (D - 1) 0 := by
  let c : A := H.coeff.sum fun _ a ↦ a
  let L : LaurentPolynomial A := H.coeff.sum fun k a ↦ LaurentPolynomial.C a * laurentDivTerm A k
  have hL_coeff : ∀ j : ℤ, max (D - 1) 0 < j → L.coeff j = 0 := fun j hj ↦ by
    change (∑ k ∈ H.coeff.support, LaurentPolynomial.C (H.coeff k) * laurentDivTerm A k).coeff j
      = 0
    rw [coeff_laurentSum_eq]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_le : k ≤ D := not_lt.mp fun hgt ↦ (Finsupp.mem_support_iff.mp hk) (hD k hgt)
    rw [LaurentPolynomial.coeff_C_mul, coeff_laurentDivTerm_eq_zero_of_lt A hk_le hj, mul_zero]
  have hH_eq : H = (1 - LaurentPolynomial.T 1) * L + LaurentPolynomial.C c := by
    have hsum_H : H =
        ∑ k ∈ H.coeff.support, LaurentPolynomial.C (H.coeff k) * LaurentPolynomial.T k :=
      LaurentPolynomial.ext fun m ↦ by
        rw [coeff_laurentSum_eq]
        by_cases hm : H.coeff m = 0
        · rw [hm]
          refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
          rw [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply]
          split_ifs with hkm <;> simp [*]
        · rw [Finset.sum_eq_single m]
          · rw [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply,
              ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
          · intro k _ hkm
            rw [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply,
              ite_eq_right_iff.mpr (fun h ↦ absurd h hkm), mul_zero]
          · intro hmem; exact absurd (Finsupp.mem_support_iff.mpr hm) hmem
    conv_lhs => rw [hsum_H]
    change _ = (1 - LaurentPolynomial.T 1) *
        (∑ k ∈ H.coeff.support, LaurentPolynomial.C (H.coeff k) * laurentDivTerm A k) +
      LaurentPolynomial.C (∑ k ∈ H.coeff.support, H.coeff k)
    rw [Finset.mul_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← one_sub_T_mul_laurentDivTerm A k]; ring
  have hser : LaurentPolynomial.toLaurentSeries H * oneSubSingleGeomInv A =
      LaurentPolynomial.toLaurentSeries L + HahnSeries.C c * oneSubSingleGeomInv A := by
    have hmap := congrArg (LaurentPolynomial.toLaurentSeries (R := A)) hH_eq
    rw [map_add, map_mul, map_sub, map_one, LaurentPolynomial.toLaurentSeries_T,
      LaurentPolynomial.toLaurentSeries_C] at hmap
    rw [hmap, add_mul, mul_right_comm _ (LaurentPolynomial.toLaurentSeries L),
      one_sub_single_mul_oneSubSingleGeomInv, one_mul]
  exact ⟨L, c, hH_eq, hser, hL_coeff,
    laurentUpperDeg_le_of_forall_nonneg L (le_max_right _ _) hL_coeff⟩

/-- **Lemma 5.3**: for any Laurent polynomial `H(z)`, `H(z) = (1 - z) L(z) + c`, with
`laurentUpperDeg L ≤ max (laurentUpperDeg H - 1) 0` when `H ≠ 0`. -/
theorem laurent_div_one_sub {A : Type*} [CommRing A] (H : LaurentPolynomial A) :
    ∃ (L : LaurentPolynomial A) (c : A),
      H = (1 - LaurentPolynomial.T 1) * L + LaurentPolynomial.C c ∧
      LaurentPolynomial.toLaurentSeries H * oneSubSingleGeomInv A =
        LaurentPolynomial.toLaurentSeries L + HahnSeries.C c * oneSubSingleGeomInv A ∧
      (H ≠ 0 → laurentUpperDeg L ≤ max (laurentUpperDeg H - 1) 0) := by
  obtain ⟨L, c, hH, hser, _, hdeg⟩ :=
    laurent_div_one_sub_bound H (fun _ hk ↦ laurentUpperDeg_coeff_eq_zero_of_gt H hk)
  exact ⟨L, c, hH, hser, fun _ ↦ hdeg⟩

/-- **Lemma 5.3** specialized to `ℚ[t][z, z⁻¹]`. -/
theorem laurent_div_one_sub_poly (H : LaurentPolynomial (Polynomial ℚ)) :
    ∃ (L : LaurentPolynomial (Polynomial ℚ)) (c : Polynomial ℚ),
      H = (1 - LaurentPolynomial.T 1) * L + LaurentPolynomial.C c ∧
      LaurentPolynomial.toLaurentSeries H * oneSubSingleGeomInv (Polynomial ℚ) =
        LaurentPolynomial.toLaurentSeries L +
          HahnSeries.C c * oneSubSingleGeomInv (Polynomial ℚ) ∧
      (H ≠ 0 → laurentUpperDeg L ≤ max (laurentUpperDeg H - 1) 0) :=
  laurent_div_one_sub H

end LaurentLemma

end StabilityLemmas

/-! ### 2. Polynomiality and Theorem 5.4 (`skew_stability_Q`, `skew_stability_B`) -/

section SkewStability

/-- Canonical embedding `ℚ[t] →+* ℚ(t)`. -/
noncomputable def polyToRatFunc : Polynomial ℚ →+* HlRatFunc :=
  algebraMap (Polynomial ℚ) HlRatFunc

theorem polyToRatFunc_def :
    polyToRatFunc = algebraMap (Polynomial ℚ) HlRatFunc := (rfl)

theorem polyToRatFunc_injective : Function.Injective polyToRatFunc :=
  RatFunc.algebraMap_injective ℚ

@[simp] theorem polyToRatFunc_X : polyToRatFunc Polynomial.X = tVar := by
  rw [polyToRatFunc_def, RatFunc.algebraMap_X, tVar_def]

@[simp] theorem polyToRatFunc_C (q : ℚ) :
    polyToRatFunc (Polynomial.C q) = algebraMap ℚ HlRatFunc q := by
  rw [polyToRatFunc_def, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

/-- Structure coefficient pairing `(Q_{(m, λ)}, Q_μ Q_{(n, ν)})_t` in `ℚ(t)`. -/
noncomputable def skewPairingQ {a b c : ℕ} (lam : a.Partition) (μ : b.Partition)
    (ν : c.Partition) (m n : ℤ) : HlRatFunc :=
  hlDeformedInner (hlQComp HlRatFunc tVar (m :: partitionToIntList lam))
    (hlQ HlRatFunc tVar μ * hlQComp HlRatFunc tVar (n :: partitionToIntList ν))

theorem skewPairingQ_def {a b c : ℕ} (lam : a.Partition) (μ : b.Partition)
    (ν : c.Partition) (m n : ℤ) :
    skewPairingQ lam μ ν m n =
      hlDeformedInner (hlQComp HlRatFunc tVar (m :: partitionToIntList lam))
        (hlQ HlRatFunc tVar μ * hlQComp HlRatFunc tVar (n :: partitionToIntList ν)) :=
  (rfl)

/-- Dual structure coefficient pairing `(B_{(m, λ)}, B_μ B_{(n, ν)})_t` in `ℚ(t)`. -/
noncomputable def skewPairingB {a b c : ℕ} (lam : a.Partition) (μ : b.Partition)
    (ν : c.Partition) (m n : ℤ) : HlRatFunc :=
  hlDeformedInner (hlBComp HlRatFunc tVar (m :: partitionToIntList lam))
    (hlB HlRatFunc tVar μ * hlBComp HlRatFunc tVar (n :: partitionToIntList ν))

theorem skewPairingB_def {a b c : ℕ} (lam : a.Partition) (μ : b.Partition)
    (ν : c.Partition) (m n : ℤ) :
    skewPairingB lam μ ν m n =
      hlDeformedInner (hlBComp HlRatFunc tVar (m :: partitionToIntList lam))
        (hlB HlRatFunc tVar μ * hlBComp HlRatFunc tVar (n :: partitionToIntList ν)) :=
  (rfl)

/-- Dual `B`-pairings equal `Q`-pairings by `ω`-isometry. -/
theorem skewPairingB_eq_skewPairingQ {a b c : ℕ} (lam : a.Partition) (μ : b.Partition)
    (ν : c.Partition) (m n : ℤ) :
    skewPairingB lam μ ν m n = skewPairingQ lam μ ν m n := by
  rw [skewPairingB_def, skewPairingQ_def, ← omega_hlQComp, ← omega_hlQ, ← omega_hlQComp,
    ← map_mul, deformedInner_omega]

private lemma map_msymm {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (d n : ℕ)
    (μ : n.Partition) :
    MvPolynomial.map f (msymm (Fin d) R μ) = msymm (Fin d) S μ := by
  ext u
  rw [MvPolynomial.coeff_map]
  by_cases hu : u.degree = n
  · rw [coeff_msymm R μ hu, coeff_msymm S μ hu]
    split_ifs <;> simp
  · rw [coeff_msymm_eq_zero_of_degree_ne R μ hu, coeff_msymm_eq_zero_of_degree_ne S μ hu,
      map_zero]

private lemma symMap_of_stableMsymm {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {n : ℕ} (μ : n.Partition) :
    SchurQ.symMap f (DirectSum.of _ n (stableMsymm R μ)) =
      DirectSum.of _ n (stableMsymm S μ) := by
  refine SymmetricFunction.ext_specialization fun d ↦ ?_
  rw [SchurQ.specialization_symMap, SymmetricFunction.specialization_of,
    SymmetricFunction.specialization_of, coe_stableSymmetricProj_stableMsymm,
    coe_stableSymmetricProj_stableMsymm, map_msymm]

private lemma prod_qGen_of_nonneg {R : Type*} [CommRing R] (t : R) {m : ℕ} (w : Fin m → ℤ)
    (hw : ∀ s, 0 ≤ w s) :
    ∃ (d : ℕ) (κ : d.Partition), (∏ s : Fin m, qGen R t (w s)) = qPart R t κ := by
  let M₀ : Multiset ℕ := (Finset.univ : Finset (Fin m)).val.map fun s ↦ (w s).toNat
  let P : Multiset ℕ := M₀.filter (0 < ·)
  let κ : P.sum.Partition := ⟨P, fun hx ↦ (Multiset.mem_filter.mp hx).2, rfl⟩
  refine ⟨P.sum, κ, ?_⟩
  rw [qPart_eq_multiset_prod]
  have hsplit : (M₀.map fun r : ℕ ↦ qGen R t (r : ℤ)).prod =
      ((M₀.filter (0 < ·)).map fun r : ℕ ↦ qGen R t (r : ℤ)).prod *
      ((M₀.filter (fun r : ℕ ↦ ¬ 0 < r)).map fun r : ℕ ↦ qGen R t (r : ℤ)).prod := by
    rw [← Multiset.prod_add, ← Multiset.map_add, Multiset.filter_add_not]
  have hone : ((M₀.filter (fun r : ℕ ↦ ¬ 0 < r)).map fun r : ℕ ↦ qGen R t (r : ℤ)).prod = 1 :=
    Multiset.prod_eq_one fun y hy ↦ by
      rcases Multiset.mem_map.mp hy with ⟨r, hr, rfl⟩
      have hr0 : r = 0 := by have := (Multiset.mem_filter.mp hr).2; omega
      rw [hr0, Nat.cast_zero, qGen_zero]
  change (∏ s : Fin m, qGen R t (w s)) =
    ((M₀.filter (0 < ·)).map fun r : ℕ ↦ qGen R t (r : ℤ)).prod
  rw [← mul_one ((M₀.filter (0 < ·)).map fun r : ℕ ↦ qGen R t (r : ℤ)).prod, ← hone, ← hsplit]
  dsimp only [M₀]
  rw [Multiset.map_map]
  change (∏ s : Fin m, qGen R t (w s)) =
    ((Finset.univ : Finset (Fin m)).val.map fun s ↦ qGen R t ((w s).toNat : ℤ)).prod
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [Int.toNat_of_nonneg (hw s)]

/-- Every pairing `skewPairingQ lam μ ν m n` is a polynomial in `tVar` over `ℚ`. -/
theorem skewPairingQ_mem_poly {a b c : ℕ} (lam : a.Partition) (μ : b.Partition)
    (ν : c.Partition) (m n : ℤ) :
    ∃ p : Polynomial ℚ, polyToRatFunc p = skewPairingQ lam μ ν m n := by
  classical
  let F : SymmetricFunction (Polynomial ℚ) :=
    hlQComp (Polynomial ℚ) Polynomial.X (m :: partitionToIntList lam)
  let G : SymmetricFunction (Polynomial ℚ) :=
    hlQ (Polynomial ℚ) Polynomial.X μ *
      hlQComp (Polynomial ℚ) Polynomial.X (n :: partitionToIntList ν)
  have hF_map : SchurQ.symMap polyToRatFunc F =
      hlQComp HlRatFunc tVar (m :: partitionToIntList lam) := by simp [F]
  have hG_map : SchurQ.symMap polyToRatFunc G =
      hlQ HlRatFunc tVar μ * hlQComp HlRatFunc tVar (n :: partitionToIntList ν) := by simp [G]
  have hG_exp : G = ∑ d ∈ G.support, ∑ ρ : d.Partition,
      ((stableMsymmBasis (Polynomial ℚ) d).repr (G d) ρ) •
        DirectSum.of (fun i ↦ stableSymmetricSubmodule (Polynomial ℚ) i) d
          (stableMsymm (Polynomial ℚ) ρ) := by
    conv_lhs => rw [← DirectSum.sum_support_of G]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    conv_lhs => rw [← (stableMsymmBasis (Polynomial ℚ) d).sum_repr (G d)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [DirectSum.of_smul, stableMsymmBasis_apply]
  let u := m :: partitionToIntList lam
  have hmem_term : ∀ (f : RaiseCfg u.length (raiseBound u)) (d : ℕ) (ρ : d.Partition),
      hlDeformedInner
        (SchurQ.symMap polyToRatFunc
          ((∏ p : RaisePair u.length, raiseWeight (Polynomial.X : Polynomial ℚ) (f p)) •
            ∏ s : Fin u.length,
              qGen (Polynomial ℚ) Polynomial.X (raiseShift (fun s ↦ u.get s) f s)))
        (SchurQ.symMap polyToRatFunc
          (((stableMsymmBasis (Polynomial ℚ) d).repr (G d) ρ) •
            DirectSum.of (fun i ↦ stableSymmetricSubmodule (Polynomial ℚ) i) d
              (stableMsymm (Polynomial ℚ) ρ))) ∈ polyToRatFunc.range := by
    intro f d ρ
    simp only [SchurQ.symMap_smul, symMap_of_stableMsymm, map_smul, LinearMap.smul_apply,
      smul_eq_mul]
    by_cases hnonneg : ∀ s, 0 ≤ raiseShift (fun s ↦ u.get s) f s
    · obtain ⟨k, κ, hκ⟩ := prod_qGen_of_nonneg (Polynomial.X : Polynomial ℚ)
        (fun s ↦ raiseShift (fun s ↦ u.get s) f s) hnonneg
      rw [hκ, qPart_def, symMap_qComp, polyToRatFunc_X, ← qPart_def]
      obtain rfl | hkd := eq_or_ne k d
      · rw [deformedInner_qPart_stableMsymm (tVar_Icc_cond k) κ ρ]
        split_ifs
        · exact RingHom.mem_range.mpr ⟨(∏ p, raiseWeight (Polynomial.X : Polynomial ℚ) (f p)) *
            ((stableMsymmBasis (Polynomial ℚ) k).repr (G k) ρ),
            by rw [map_mul, mul_one, mul_comm]⟩
        · simp [zero_mem]
      · rw [deformedInner_qPart_stableMsymm_of_ne hkd tVar κ ρ]
        simp [zero_mem]
    · push Not at hnonneg
      rcases hnonneg with ⟨s, hs⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ s)
          (qGen_of_neg (Polynomial.X : Polynomial ℚ) hs),
        map_zero, map_zero, LinearMap.zero_apply, mul_zero, mul_zero]
      exact zero_mem _
  suffices skewPairingQ lam μ ν m n ∈ polyToRatFunc.range from RingHom.mem_range.mp this
  rw [skewPairingQ_def, ← hF_map, ← hG_map]
  change hlDeformedInner (SchurQ.symMap polyToRatFunc (hlQComp (Polynomial ℚ) Polynomial.X u))
    (SchurQ.symMap polyToRatFunc G) ∈ polyToRatFunc.range
  rw [hlQComp_def, map_sum, map_sum, LinearMap.sum_apply]
  refine sum_mem fun f _ ↦ ?_
  nth_rw 1 [hG_exp]; simp_rw [map_sum]
  exact sum_mem fun d _ ↦ sum_mem fun ρ _ ↦ hmem_term f d ρ

/-- Unique `ℚ[t]` polynomial representing `skewPairingQ lam μ ν m n`. -/
noncomputable def skewPairingPolyQ {a b c : ℕ} (lam : a.Partition) (μ : b.Partition)
    (ν : c.Partition) (m n : ℤ) : Polynomial ℚ :=
  Classical.choose (skewPairingQ_mem_poly lam μ ν m n)

@[simp] theorem map_skewPairingPolyQ {a b c : ℕ} (lam : a.Partition) (μ : b.Partition)
    (ν : c.Partition) (m n : ℤ) :
    polyToRatFunc (skewPairingPolyQ lam μ ν m n) = skewPairingQ lam μ ν m n :=
  Classical.choose_spec (skewPairingQ_mem_poly lam μ ν m n)

theorem skewPairingQ_eq_zero_of_lt_left {a b c : ℕ} (lam : a.Partition) (μ : b.Partition)
    (ν : c.Partition) {m n : ℤ} (hm : m < -(a : ℤ)) : skewPairingQ lam μ ν m n = 0 := by
  have hsum : (m :: partitionToIntList lam).sum < 0 := by
    rw [List.sum_cons, sum_partitionToIntList]; omega
  rw [skewPairingQ_def, hlQComp_eq_zero_of_sum_neg tVar hsum, map_zero, LinearMap.zero_apply]

theorem skewPairingQ_eq_zero_of_lt_right {a b c : ℕ} (lam : a.Partition) (μ : b.Partition)
    (ν : c.Partition) {m n : ℤ} (hn : n < -(c : ℤ)) : skewPairingQ lam μ ν m n = 0 := by
  have hsum : (n :: partitionToIntList ν).sum < 0 := by
    rw [List.sum_cons, sum_partitionToIntList]; omega
  rw [skewPairingQ_def, hlQComp_eq_zero_of_sum_neg tVar hsum, mul_zero, map_zero]

private lemma hlQComp_eq_of_component {d : ℕ} (lam : d.Partition) {m : ℤ} :
    hlQComp HlRatFunc tVar (m :: partitionToIntList lam) =
      DirectSum.of (fun i ↦ stableSymmetricSubmodule HlRatFunc i) (m + d).toNat
        (hlQComp HlRatFunc tVar (m :: partitionToIntList lam) (m + d).toNat) := by
  refine DirectSum.ext fun k ↦ ?_
  by_cases hk : k = (m + d).toNat
  · subst hk; simp
  · rw [DirectSum.of_eq_of_ne _ _ _ hk, hlQComp_component_eq_zero]
    right; simpa [sum_partitionToIntList] using hk

theorem skewPairingQ_eq_zero_of_ne {a b c : ℕ} (lam : a.Partition) (μ : b.Partition)
    (ν : c.Partition) {m n : ℤ} (hne : n ≠ m + ((a : ℤ) - b - c)) :
    skewPairingQ lam μ ν m n = 0 := by
  by_cases hm : m + a < 0
  · exact skewPairingQ_eq_zero_of_lt_left lam μ ν (by omega)
  · by_cases hn : n + c < 0
    · exact skewPairingQ_eq_zero_of_lt_right lam μ ν (by omega)
    · rw [skewPairingQ_def, hlQComp_eq_of_component lam, hlQComp_eq_of_component ν,
        hlQ_eq_of tVar μ, DirectSum.of_mul_of]
      exact deformedInner_of_ne tVar (by omega) _ _

theorem skewPairingPolyQ_eq_zero_of_lt_left {a b c : ℕ} (lam : a.Partition) (μ : b.Partition)
    (ν : c.Partition) {m n : ℤ} (hm : m < -(a : ℤ)) : skewPairingPolyQ lam μ ν m n = 0 :=
  polyToRatFunc_injective (by simp [skewPairingQ_eq_zero_of_lt_left lam μ ν hm])

theorem skewPairingPolyQ_eq_zero_of_lt_right {a b c : ℕ} (lam : a.Partition) (μ : b.Partition)
    (ν : c.Partition) {m n : ℤ} (hn : n < -(c : ℤ)) : skewPairingPolyQ lam μ ν m n = 0 :=
  polyToRatFunc_injective (by simp [skewPairingQ_eq_zero_of_lt_right lam μ ν hn])

theorem skewPairingPolyQ_eq_zero_of_ne {a b c : ℕ} (lam : a.Partition) (μ : b.Partition)
    (ν : c.Partition) {m n : ℤ} (hne : n ≠ m + ((a : ℤ) - b - c)) :
    skewPairingPolyQ lam μ ν m n = 0 :=
  polyToRatFunc_injective (by simp [skewPairingQ_eq_zero_of_ne lam μ ν hne])

/-- Combined vanishing bounds for `skewPairingPolyQ`. -/
theorem skewPairingPolyQ_eq_skewPairingQ_of_le {a b c : ℕ} (lam : a.Partition) (μ : b.Partition)
    (ν : c.Partition) (m n : ℤ) :
    (m < -(a : ℤ) → skewPairingPolyQ lam μ ν m n = 0) ∧
    (m + ((a : ℤ) - b - c) < -(c : ℤ) →
      skewPairingPolyQ lam μ ν m (m + ((a : ℤ) - b - c)) = 0) ∧
    (n ≠ m + ((a : ℤ) - b - c) → skewPairingPolyQ lam μ ν m n = 0) :=
  ⟨fun hm ↦ skewPairingPolyQ_eq_zero_of_lt_left lam μ ν hm,
   fun hr ↦ skewPairingPolyQ_eq_zero_of_lt_right lam μ ν hr,
   fun hne ↦ skewPairingPolyQ_eq_zero_of_ne lam μ ν hne⟩

private lemma hlQComp_cons_partitionToIntList_eq_sum {d : ℕ} (lam : d.Partition) (m : ℤ) :
    hlQComp HlRatFunc tVar (m :: partitionToIntList lam) =
      ∑ j ∈ Finset.range (d + 1),
        (-1 : HlRatFunc) ^ j • (qGen HlRatFunc tVar (m + j) *
          hlDeformedAdjoint (bGen HlRatFunc tVar j) (hlQ HlRatFunc tVar lam)) := by
  rw [← tBernsteinQ_hlQComp, ← hlQ_def tVar lam, tBernsteinQ_apply (ht := tVar_pow_cond),
    Finset.sum_congr rfl fun i _ ↦ by rw [deformedAdjoint_bGen],
    sum_symAdjoint_of_eq_of_le (hlQ HlRatFunc tVar lam) (stableEsymm HlRatFunc)
      (fun i x ↦ (-1 : HlRatFunc) ^ i • (qGen HlRatFunc tVar (m + i) * x))
      (fun _ ↦ by simp) (symDegBound_hlQ tVar lam)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← deformedAdjoint_bGen]

private noncomputable def skewLimitRat {a b c : ℕ} (lam : a.Partition) (μ : b.Partition)
    (ν : c.Partition) : HlRatFunc :=
  ∑ j ∈ Finset.range (a + 1), ∑ l ∈ Finset.range (c + 1),
    ∑ c₁ ∈ Finset.range (partitionFirstPart μ + 1),
      ∑ c₂ ∈ Finset.range (partitionFirstPart ν + 1),
        (-1 : HlRatFunc) ^ (j + l) *
          hlDeformedInner
            (hlDeformedAdjoint (qGen HlRatFunc tVar c₁) (hlQ HlRatFunc tVar μ) *
              (((1 - tVar) • qGen HlRatFunc tVar (((a : ℤ) - b - c) + l - j + c₁ + c₂)) *
                hlDeformedAdjoint (qGen HlRatFunc tVar c₂)
                  (hlDeformedAdjoint (bGen HlRatFunc tVar l) (hlQ HlRatFunc tVar ν))))
            (hlDeformedAdjoint (bGen HlRatFunc tVar j) (hlQ HlRatFunc tVar lam))

private lemma deformedAdjoint_qGen_bGen_adjoint_hlQ_eq_zero_of_gt {c l s : ℕ}
    (ν : c.Partition) (hs : partitionFirstPart ν < s) :
    hlDeformedAdjoint (qGen HlRatFunc tVar s)
      (hlDeformedAdjoint (bGen HlRatFunc tVar l) (hlQ HlRatFunc tVar ν)) = 0 := by
  rw [← LinearMap.comp_apply, deformedAdjoint_comm, LinearMap.comp_apply,
    hlQ_eq_of_stableHallLittlewoodQ,
    qGen_adjoint_stableHallLittlewoodQ_eq_zero_of_gt tVar_pow_cond hs, map_zero]

private lemma sum_antidiagonal_fst_eq_range {A : Type*} [AddCommMonoid A]
    (M' K : ℕ) (hKM : K ≤ M') (f : ℕ × ℕ → A) (hf : ∀ x y, K < x → f (x, y) = 0) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal M', f p) =
      ∑ c ∈ Finset.range (K + 1), f (c, M' - c) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hKM)) fun x _ hnx ↦ ?_).symm
  exact hf x (M' - x) (not_le.mp fun hle ↦ hnx (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))

private lemma sum_antidiagonal_snd_eq_range {A : Type*} [AddCommMonoid A]
    (M' K : ℕ) (hKM : K ≤ M') (f : ℕ × ℕ → A) (hf : ∀ x y, K < y → f (x, y) = 0) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal M', f p) =
      ∑ c ∈ Finset.range (K + 1), f (M' - c, c) := by
  rw [← Finset.Nat.sum_antidiagonal_swap,
    sum_antidiagonal_fst_eq_range M' K hKM (fun q ↦ f q.swap) fun x y hx ↦ hf y x hx]; rfl

private lemma skewPairingQ_limit_inner {b c : ℕ} (μ : b.Partition) (ν : c.Partition)
    (A_lam B_nu : SymmetricFunction HlRatFunc) {M' : ℕ}
    (hM : partitionFirstPart μ + partitionFirstPart ν < M') (n₂ : ℤ)
    (hB : ∀ s, partitionFirstPart ν < s → hlDeformedAdjoint (qGen HlRatFunc tVar s) B_nu = 0) :
    hlDeformedInner (qGen HlRatFunc tVar (M' : ℤ) * A_lam)
      (hlQ HlRatFunc tVar μ * (qGen HlRatFunc tVar n₂ * B_nu)) =
    ∑ c₁ ∈ Finset.range (partitionFirstPart μ + 1),
      ∑ c₂ ∈ Finset.range (partitionFirstPart ν + 1),
        hlDeformedInner
          (hlDeformedAdjoint (qGen HlRatFunc tVar c₁) (hlQ HlRatFunc tVar μ) *
            (((1 - tVar) • qGen HlRatFunc tVar (n₂ - ((M' - c₁ - c₂ : ℕ) : ℤ))) *
              hlDeformedAdjoint (qGen HlRatFunc tVar c₂) B_nu))
          A_lam := by
  rw [deformedInner_comm,
    ← deformedInner_deformedAdjoint (ht := tVar_pow_cond) (qGen HlRatFunc tVar M'),
    deformedAdjoint_qGen, symAdjoint_of_stableHsymm_mul]
  simp_rw [symAdjoint_of_stableHsymm_mul, Finset.mul_sum, map_sum, LinearMap.sum_apply]
  rw [sum_antidiagonal_fst_eq_range M' (partitionFirstPart μ) (by omega)]
  · dsimp only
    refine Finset.sum_congr rfl fun c₁ hc₁ ↦ ?_
    have hc₁_le : c₁ ≤ partitionFirstPart μ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc₁)
    rw [sum_antidiagonal_snd_eq_range (M' - c₁) (partitionFirstPart ν) (by omega)]
    · dsimp only
      refine Finset.sum_congr rfl fun c₂ hc₂ ↦ ?_
      have hc₂_le : c₂ ≤ partitionFirstPart ν := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc₂)
      have hpos : M' - c₁ - c₂ ≠ 0 := by omega
      rw [← deformedAdjoint_qGen (ht := tVar_pow_cond),
        ← deformedAdjoint_qGen (ht := tVar_pow_cond), qGen_adjoint_qGen tVar_pow_cond,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hpos),
        ← deformedAdjoint_qGen (ht := tVar_pow_cond)]
    · intro x y hy; dsimp only
      simp_rw [← deformedAdjoint_qGen (ht := tVar_pow_cond)]
      rw [hB y hy, mul_zero, mul_zero, map_zero, LinearMap.zero_apply]
  · intro x y hx; dsimp only
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [← deformedAdjoint_qGen (ht := tVar_pow_cond), hlQ_eq_of_stableHallLittlewoodQ,
      qGen_adjoint_stableHallLittlewoodQ_eq_zero_of_gt tVar_pow_cond hx, zero_mul, map_zero,
      LinearMap.zero_apply]

private lemma skewPairingQ_eq_skewLimitRat_of_gt {a b c : ℕ} (lam : a.Partition)
    (μ : b.Partition) (ν : c.Partition) {m : ℤ}
    (hm : (partitionFirstPart μ + partitionFirstPart ν : ℤ) < m) :
    skewPairingQ lam μ ν m (m + ((a : ℤ) - b - c)) = skewLimitRat lam μ ν := by
  let r : ℤ := (a : ℤ) - b - c
  rw [skewPairingQ_def, hlQComp_cons_partitionToIntList_eq_sum lam m,
    hlQComp_cons_partitionToIntList_eq_sum ν (m + r), map_sum, LinearMap.sum_apply]
  dsimp only [skewLimitRat]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, mul_smul_comm, map_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← pow_add]
  have hM' : (m + j).toNat = (m + j : ℤ) := by
    have : 0 ≤ m + j := by omega
    exact Int.toNat_of_nonneg this
  have hinner := skewPairingQ_limit_inner μ ν
    (hlDeformedAdjoint (bGen HlRatFunc tVar j) (hlQ HlRatFunc tVar lam))
    (hlDeformedAdjoint (bGen HlRatFunc tVar l) (hlQ HlRatFunc tVar ν))
    (M' := (m + j).toNat) (by omega) (m + r + l)
    (fun s hs ↦ deformedAdjoint_qGen_bGen_adjoint_hlQ_eq_zero_of_gt ν hs)
  rw [hM'] at hinner
  rw [hinner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c₁ hc₁ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c₂ hc₂ ↦ ?_
  have hc₁_le : c₁ ≤ partitionFirstPart μ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc₁)
  have hc₂_le : c₂ ≤ partitionFirstPart ν := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc₂)
  have hexp : m + r + l - (((m + j).toNat - c₁ - c₂ : ℕ) : ℤ) = r + l - j + c₁ + c₂ := by
    have : (((m + j).toNat - c₁ - c₂ : ℕ) : ℤ) = m + j - c₁ - c₂ := by omega
    rw [this]; ring
  rw [hexp]

/-- Sequence stabilization for `skewPairingQ`: constant for all `m > μ₁ + ν₁`. -/
theorem skewPairingQ_stabilizes {a b c : ℕ} (lam : a.Partition) (μ : b.Partition)
    (ν : c.Partition) {m : ℤ} (hm : (partitionFirstPart μ + partitionFirstPart ν : ℤ) < m) :
    skewPairingQ lam μ ν m (m + ((a : ℤ) - b - c)) =
      skewPairingQ lam μ ν ((partitionFirstPart μ + partitionFirstPart ν + 1 : ℕ) : ℤ)
        (((partitionFirstPart μ + partitionFirstPart ν + 1 : ℕ) : ℤ) +
          ((a : ℤ) - b - c)) := by
  have hm₀ : (partitionFirstPart μ + partitionFirstPart ν : ℤ) <
      ((partitionFirstPart μ + partitionFirstPart ν + 1 : ℕ) : ℤ) := by omega
  rw [skewPairingQ_eq_skewLimitRat_of_gt lam μ ν hm,
    skewPairingQ_eq_skewLimitRat_of_gt lam μ ν hm₀]

/-- Sequence stabilization for `skewPairingPolyQ`: constant for all `m > μ₁ + ν₁`. -/
theorem skewPairingPolyQ_stabilizes {a b c : ℕ} (lam : a.Partition) (μ : b.Partition)
    (ν : c.Partition) {m : ℤ} (hm : (partitionFirstPart μ + partitionFirstPart ν : ℤ) < m) :
    skewPairingPolyQ lam μ ν m (m + ((a : ℤ) - b - c)) =
      skewPairingPolyQ lam μ ν ((partitionFirstPart μ + partitionFirstPart ν + 1 : ℕ) : ℤ)
        (((partitionFirstPart μ + partitionFirstPart ν + 1 : ℕ) : ℤ) +
          ((a : ℤ) - b - c)) :=
  polyToRatFunc_injective (by
    rw [map_skewPairingPolyQ, map_skewPairingPolyQ, skewPairingQ_stabilizes lam μ ν hm])

/-- Generating Laurent series `∑_{m, n ∈ ℤ} (Q_{(m, λ)}, Q_μ Q_{(n, ν)}) z^m` in
`ℚ[t]⸨z⸩`. -/
noncomputable def skewPairingSeriesQ {a b c : ℕ} (lam : a.Partition) (μ : b.Partition)
    (ν : c.Partition) : LaurentSeries (Polynomial ℚ) :=
  HahnSeries.ofSuppBddBelow
    (fun m : ℤ ↦ skewPairingPolyQ lam μ ν m (m + ((a : ℤ) - b - c)))
    ⟨-(a : ℤ), fun m hm ↦ by
      rw [Function.mem_support] at hm
      by_contra hlt
      exact hm (skewPairingPolyQ_eq_zero_of_lt_left lam μ ν (not_le.mp hlt))⟩

@[simp] theorem coeff_skewPairingSeriesQ {a b c : ℕ} (lam : a.Partition) (μ : b.Partition)
    (ν : c.Partition) (m : ℤ) :
    (skewPairingSeriesQ lam μ ν).coeff m = skewPairingPolyQ lam μ ν m (m + ((a : ℤ) - b - c)) :=
  congrFun HahnSeries.coeff_ofSuppBddBelow m

/-- Helper connecting `hlQ R t (partitionCons m lam hm)` and `hlQComp R t (m :: lam)` for
all `m ≥ λ₁`. -/
theorem hlQ_partitionCons {R : Type*} [CommRing R] (t : R) {n : ℕ} {m : ℕ}
    (lam : n.Partition) (hm : partitionFirstPart lam ≤ m) :
    hlQ R t (partitionCons m lam hm) = hlQComp R t ((m : ℤ) :: partitionToIntList lam) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hlam0 : partitionFirstPart lam = 0 := Nat.le_zero.mp hm
    have hn0 : n = 0 := by
      have hp0 : lam.parts = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun x hx ↦ by
        have hpos := lam.parts_pos hx
        have hle := le_partitionFirstPart_of_mem hx
        omega
      rw [← lam.parts_sum, hp0, Multiset.sum_zero]
    subst hn0
    rw [hlQ_zero, partitionToIntList_zero, Nat.cast_zero, hlQComp_singleton, qGen_zero]
  · rw [hlQ_def, partitionToIntList_partitionCons hm_pos lam hm]

/-- Helper connecting `hlB R t (partitionCons m lam hm)` and `hlBComp R t (m :: lam)` for
all `m ≥ λ₁`. -/
theorem hlB_partitionCons {R : Type*} [CommRing R] (t : R) {n : ℕ} {m : ℕ}
    (lam : n.Partition) (hm : partitionFirstPart lam ≤ m) :
    hlB R t (partitionCons m lam hm) = hlBComp R t ((m : ℤ) :: partitionToIntList lam) := by
  have h := congrArg (SymmetricFunction.omega R) (hlQ_partitionCons t lam hm)
  simpa using h

private lemma sum_Icc_sub_pred {A : Type*} [AddCommGroup A] (g : ℤ → A) {lo hi : ℤ}
    (hle : lo ≤ hi) :
    (∑ k ∈ Finset.Icc lo hi, (g k - g (k - 1))) = g hi - g (lo - 1) := by
  let N := (hi - lo).toNat + 1
  have hIcc : (∑ k ∈ Finset.Icc lo hi, (g k - g (k - 1))) =
      ∑ i ∈ Finset.range N, (g (lo - 1 + ((i + 1 : ℕ) : ℤ)) - g (lo - 1 + (i : ℤ))) := by
    refine Finset.sum_bij (fun k _ ↦ (k - lo).toNat)
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
      (fun i hi' ↦ ⟨lo + i, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hi'; omega),
        by omega⟩)
      (fun k hk ↦ by
        have := Finset.mem_Icc.mp hk
        have hkl : lo - 1 + (((k - lo).toNat + 1 : ℕ) : ℤ) = k := by
          rw [Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg (by omega)]; ring
        have hkl' : lo - 1 + ((k - lo).toNat : ℤ) = k - 1 := by
          rw [Int.toNat_of_nonneg (by omega)]; ring
        rw [hkl, hkl'])
  rw [hIcc, Finset.sum_range_sub (fun i ↦ g (lo - 1 + (i : ℤ))) N]
  have htop : lo - 1 + (N : ℤ) = hi := by omega
  rw [htop, Nat.cast_zero, add_zero]

/-- **Theorem 5.4 (Q-version)**: sharp stabilization and Laurent-polynomial decomposition of
`∑_{m, n ∈ ℤ} (Q_{(m, λ)}, Q_μ Q_{(n, ν)}) z^m` in `ℚ[t]⸨z⸩`. -/
theorem skew_stability_Q {a b c : ℕ} (lam : a.Partition) (μ : b.Partition)
    (ν : c.Partition) :
    ∃ (L : LaurentPolynomial (Polynomial ℚ)) (c₀ : Polynomial ℚ),
      (1 - HahnSeries.single (1 : ℤ) (1 : Polynomial ℚ)) * skewPairingSeriesQ lam μ ν =
        (1 - HahnSeries.single (1 : ℤ) (1 : Polynomial ℚ)) *
          LaurentPolynomial.toLaurentSeries L + HahnSeries.C c₀ ∧
      skewPairingSeriesQ lam μ ν =
        LaurentPolynomial.toLaurentSeries L +
          HahnSeries.C c₀ * oneSubSingleGeomInv (Polynomial ℚ) ∧
      (∀ k : ℤ, (partitionFirstPart μ + partitionFirstPart ν : ℤ) < k → L.coeff k = 0) ∧
      laurentUpperDeg L ≤ (partitionFirstPart μ + partitionFirstPart ν : ℤ) ∧
      (0 ≤ (a : ℤ) - b - c →
        laurentUpperDeg L ≤ (partitionFirstPart μ + partitionFirstPart ν : ℤ) +
          ((a : ℤ) - b - c)) ∧
      (∀ m : ℤ, (partitionFirstPart μ + partitionFirstPart ν : ℤ) < m →
        skewPairingQ lam μ ν m (m + ((a : ℤ) - b - c)) = polyToRatFunc c₀) ∧
      (∀ m : ℤ, (partitionFirstPart μ + partitionFirstPart ν : ℤ) < m →
        (partitionFirstPart lam : ℤ) ≤ m →
        (partitionFirstPart ν : ℤ) ≤ m + ((a : ℤ) - b - c) →
        ∀ (hm : partitionFirstPart lam ≤ m.toNat)
          (hn : partitionFirstPart ν ≤ (m + ((a : ℤ) - b - c)).toNat),
          hlC tVar μ * hlDeformedInner
            (hlRatSkewQ (partitionCons m.toNat lam hm) μ)
            (hlQ HlRatFunc tVar (partitionCons (m + ((a : ℤ) - b - c)).toNat ν hn)) =
            polyToRatFunc c₀) := by
  let r : ℤ := (a : ℤ) - b - c
  let M₁ : ℤ := (partitionFirstPart μ + partitionFirstPart ν : ℤ)
  let F := (1 - HahnSeries.single (1 : ℤ) (1 : Polynomial ℚ)) * skewPairingSeriesQ lam μ ν
  let H : LaurentPolynomial (Polynomial ℚ) := LaurentSeries.trunc (M₁ + 2) F
  have hF_coeff (k : ℤ) : F.coeff k =
      skewPairingPolyQ lam μ ν k (k + r) - skewPairingPolyQ lam μ ν (k - 1) (k - 1 + r) := by
    change ((1 - HahnSeries.single (1 : ℤ) (1 : Polynomial ℚ)) *
      skewPairingSeriesQ lam μ ν).coeff k = _
    rw [sub_mul, one_mul, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, one_mul,
      coeff_skewPairingSeriesQ, coeff_skewPairingSeriesQ]
  have hF_gt (k : ℤ) (hk : M₁ + 1 < k) : F.coeff k = 0 := by
    rw [hF_coeff]; dsimp only [r]
    rw [skewPairingPolyQ_stabilizes lam μ ν (m := k) (by dsimp [M₁] at hk; omega),
      skewPairingPolyQ_stabilizes lam μ ν (m := k - 1) (by dsimp [M₁] at hk; omega), sub_self]
  have hH_toLaurent : LaurentPolynomial.toLaurentSeries H = F := HahnSeries.ext (funext fun k ↦ by
    rw [LaurentPolynomial.coeff_toLaurentSeries, LaurentSeries.coeff_trunc]
    split_ifs <;> first | rfl | exact (hF_gt k (by omega)).symm)
  have hH_gt (k : ℤ) (hk : M₁ + 1 < k) : H.coeff k = 0 := by
    rw [LaurentSeries.coeff_trunc]; split_ifs <;> first | exact hF_gt k hk | rfl
  obtain ⟨L, c₀, hH_eq, _, hL_coeff, hL_deg⟩ := laurent_div_one_sub_bound H hH_gt
  have hL_deg' : laurentUpperDeg L ≤ M₁ := by
    rwa [show max (M₁ + 1 - 1) 0 = M₁ by dsimp [M₁]; omega] at hL_deg
  have hL_coeff' : ∀ k : ℤ, M₁ < k → L.coeff k = 0 := fun k hk ↦
    hL_coeff k (by dsimp [M₁] at hk ⊢; omega)
  have hF_eq : F = (1 - HahnSeries.single (1 : ℤ) (1 : Polynomial ℚ)) *
      LaurentPolynomial.toLaurentSeries L + HahnSeries.C c₀ := by
    rw [← hH_toLaurent, hH_eq, map_add, map_mul, map_sub, map_one,
      LaurentPolynomial.toLaurentSeries_T, LaurentPolynomial.toLaurentSeries_C]
  have hS_eq : skewPairingSeriesQ lam μ ν =
      LaurentPolynomial.toLaurentSeries L +
        HahnSeries.C c₀ * oneSubSingleGeomInv (Polynomial ℚ) := by
    have h := congrArg (oneSubSingleGeomInv (Polynomial ℚ) * ·) hF_eq
    rw [← mul_assoc, oneSubSingleGeomInv_mul_one_sub_single, one_mul, mul_add, ← mul_assoc,
      oneSubSingleGeomInv_mul_one_sub_single, one_mul, mul_comm (oneSubSingleGeomInv _)] at h
    exact h
  have hc₀_eq : c₀ = skewPairingPolyQ lam μ ν (M₁ + 1) (M₁ + 1 + r) := by
    have hcoeff_sum := congrArg (fun p : LaurentPolynomial (Polynomial ℚ) ↦
      ∑ k ∈ Finset.Icc (-(a : ℤ)) (M₁ + 1), p.coeff k) hH_eq
    have hle_ab : -(a : ℤ) ≤ M₁ + 1 := by dsimp [M₁]; omega
    have hL_sum : (∑ k ∈ Finset.Icc (-(a : ℤ)) (M₁ + 1),
        ((1 - LaurentPolynomial.T (1 : ℤ)) * L).coeff k) = 0 := by
      have hsub_sum (k : ℤ) : ((1 - LaurentPolynomial.T (1 : ℤ)) * L).coeff k =
          L.coeff k - L.coeff (k - 1) := by
        rw [sub_mul, one_mul]
        exact congrArg (L.coeff k - ·) (LaurentPolynomial.coeff_T_mul 1 L k)
      have hbot0 : L.coeff (-(a : ℤ) - 1) = 0 := by
        have hC := congrArg (fun s : LaurentSeries (Polynomial ℚ) ↦ s.coeff (-(a : ℤ) - 1)) hS_eq
        rw [HahnSeries.coeff_add, LaurentPolynomial.coeff_toLaurentSeries,
          coeff_skewPairingSeriesQ, skewPairingPolyQ_eq_zero_of_lt_left lam μ ν (by omega),
          HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, coeff_oneSubSingleGeomInv,
          ite_eq_right_iff.mpr (by omega), smul_zero, add_zero] at hC
        exact hC.symm
      simp_rw [hsub_sum]
      rw [sum_Icc_sub_pred (fun k ↦ L.coeff k) hle_ab, hL_coeff' _ (by omega), hbot0, sub_zero]
    have hH_sum : (∑ k ∈ Finset.Icc (-(a : ℤ)) (M₁ + 1), H.coeff k) =
        skewPairingPolyQ lam μ ν (M₁ + 1) (M₁ + 1 + r) := by
      have hHC (k : ℤ) (hk : k ∈ Finset.Icc (-(a : ℤ)) (M₁ + 1)) : H.coeff k = F.coeff k := by
        rw [LaurentSeries.coeff_trunc]
        exact ite_eq_left_iff.mpr (fun h ↦ absurd (by have := Finset.mem_Icc.mp hk; omega) h)
      rw [Finset.sum_congr rfl hHC]; simp_rw [hF_coeff]
      rw [sum_Icc_sub_pred (fun k ↦ skewPairingPolyQ lam μ ν k (k + r)) hle_ab,
        skewPairingPolyQ_eq_zero_of_lt_left lam μ ν (m := -(a : ℤ) - 1) (by omega), sub_zero]
    have hC_sum :
        (∑ k ∈ Finset.Icc (-(a : ℤ)) (M₁ + 1), (LaurentPolynomial.C c₀).coeff k) = c₀ := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; rw [LaurentPolynomial.C_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
      · intro h0; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by dsimp [M₁]; omega⟩) h0
    rw [hH_sum] at hcoeff_sum
    change _ = ∑ k ∈ Finset.Icc (-(a : ℤ)) (M₁ + 1),
      (((1 - LaurentPolynomial.T 1) * L).coeff k + (LaurentPolynomial.C c₀).coeff k) at hcoeff_sum
    rw [Finset.sum_add_distrib, hL_sum, zero_add, hC_sum] at hcoeff_sum
    exact hcoeff_sum.symm
  have hstab : ∀ m : ℤ, M₁ < m →
      skewPairingQ lam μ ν m (m + r) = polyToRatFunc c₀ := fun m hm ↦ by
    rw [hc₀_eq, map_skewPairingPolyQ]
    exact skewPairingQ_stabilizes lam μ ν hm
  refine ⟨L, c₀, hF_eq, hS_eq, hL_coeff', hL_deg', fun hr ↦ by linarith, hstab, ?_⟩
  intro m hm _ _ hm' hn'
  have hm_eq : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hn_eq : ((m + r).toNat : ℤ) = m + r := Int.toNat_of_nonneg (by omega)
  rw [hlC_mul_deformedInner_hlSkewQ, hlQ_partitionCons tVar lam hm',
    hlQ_partitionCons tVar ν hn', hm_eq, hn_eq]
  exact hstab m hm

/-- **Theorem 5.4 (dual B-version)**: sharp stabilization and Laurent-polynomial decomposition
for `B`-functions. -/
theorem skew_stability_B {a b c : ℕ} (lam : a.Partition) (μ : b.Partition)
    (ν : c.Partition) :
    ∃ (L : LaurentPolynomial (Polynomial ℚ)) (c₀ : Polynomial ℚ),
      (1 - HahnSeries.single (1 : ℤ) (1 : Polynomial ℚ)) * skewPairingSeriesQ lam μ ν =
        (1 - HahnSeries.single (1 : ℤ) (1 : Polynomial ℚ)) *
          LaurentPolynomial.toLaurentSeries L + HahnSeries.C c₀ ∧
      skewPairingSeriesQ lam μ ν =
        LaurentPolynomial.toLaurentSeries L +
          HahnSeries.C c₀ * oneSubSingleGeomInv (Polynomial ℚ) ∧
      (∀ k : ℤ, (partitionFirstPart μ + partitionFirstPart ν : ℤ) < k → L.coeff k = 0) ∧
      laurentUpperDeg L ≤ (partitionFirstPart μ + partitionFirstPart ν : ℤ) ∧
      (0 ≤ (a : ℤ) - b - c →
        laurentUpperDeg L ≤ (partitionFirstPart μ + partitionFirstPart ν : ℤ) +
          ((a : ℤ) - b - c)) ∧
      (∀ m : ℤ, (partitionFirstPart μ + partitionFirstPart ν : ℤ) < m →
        skewPairingB lam μ ν m (m + ((a : ℤ) - b - c)) = polyToRatFunc c₀) ∧
      (∀ m : ℤ, (partitionFirstPart μ + partitionFirstPart ν : ℤ) < m →
        (partitionFirstPart lam : ℤ) ≤ m →
        (partitionFirstPart ν : ℤ) ≤ m + ((a : ℤ) - b - c) →
        ∀ (hm : partitionFirstPart lam ≤ m.toNat)
          (hn : partitionFirstPart ν ≤ (m + ((a : ℤ) - b - c)).toNat),
          hlC tVar μ * hlDeformedInner
            (hlRatSkewB (partitionCons m.toNat lam hm) μ)
            (hlB HlRatFunc tVar (partitionCons (m + ((a : ℤ) - b - c)).toNat ν hn)) =
            polyToRatFunc c₀) := by
  obtain ⟨L, c₀, h1, h2, h3, h4, h5, h6, h7⟩ := skew_stability_Q lam μ ν
  refine ⟨L, c₀, h1, h2, h3, h4, h5, fun m hm ↦ ?_, fun m hm hml hmn hm' hn' ↦ ?_⟩
  · rw [skewPairingB_eq_skewPairingQ]; exact h6 m hm
  · have h_om : SymmetricFunction.omega HlRatFunc
        (hlRatSkewQ (partitionCons m.toNat lam hm') μ) =
        hlRatSkewB (partitionCons m.toNat lam hm') μ := omega_hlSkewQ tVar_pow_cond _ _
    rw [← h_om, ← omega_hlQ, deformedInner_omega]
    exact h7 m hm hml hmn hm' hn'

end SkewStability

/-! ### 3. Section 5.2 Theorem 5.5 (`hallPolynomial_stabilizes`) -/

section HallPolynomialStability

/-- Macdonald exponent `ε(λ) = ∑_{i ≥ 1} C(λ'_i, 2)`. -/
def partitionEps {n : ℕ} (lam : n.Partition) : ℕ :=
  ∑ i ∈ Finset.range (partitionFirstPart lam), ((ofPartition lam).colLen i).choose 2

theorem partitionEps_def {n : ℕ} (lam : n.Partition) :
    partitionEps lam =
      ∑ i ∈ Finset.range (partitionFirstPart lam), ((ofPartition lam).colLen i).choose 2 := (rfl)

@[simp] theorem partitionEps_zero (lam : (0 : ℕ).Partition) : partitionEps lam = 0 := by
  simp [partitionEps_def]

/-- Adding a top row `m ≥ λ₁` increases `ε(λ)` by `|λ|`: `ε((m, λ)) = |λ| + ε(λ)`. -/
theorem partitionEps_partitionCons {n : ℕ} (m : ℕ) (lam : n.Partition)
    (hm : partitionFirstPart lam ≤ m) :
    partitionEps (partitionCons m lam hm) = n + partitionEps lam := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hlam0 : partitionFirstPart lam = 0 := Nat.le_zero.mp hm
    have hn0 : n = 0 := by
      have hp0 : lam.parts = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun x hx ↦ by
        have hpos := lam.parts_pos hx; have hle := le_partitionFirstPart_of_mem hx; omega
      rw [← lam.parts_sum, hp0, Multiset.sum_zero]
    subst hn0; simp
  · set D := ofPartition lam
    set D' := ofPartition (partitionCons m lam hm)
    have hfirst' : partitionFirstPart (partitionCons m lam hm) = m := by
      rw [partitionFirstPart_def]; simpa [D'] using rowLen_ofPartition_partitionCons m lam hm 0
    have hcol : ∀ i, D'.colLen i = (if i < m then 1 else 0) + D.colLen i := fun i ↦ by
      change (ofPartition (partitionCons m lam hm)).colLen i =
        (if i < m then 1 else 0) + (ofPartition lam).colLen i
      rw [YoungDiagram.colLen_ofPartition, YoungDiagram.colLen_ofPartition,
        partitionCons_parts_of_pos hm_pos lam hm, Multiset.filter_cons]
      split_ifs <;> simp [add_comm]
    have hD0 : ∀ i, partitionFirstPart lam ≤ i → D.colLen i = 0 := fun i hi ↦
      Nat.eq_zero_of_not_pos fun hpos ↦ by
        have hrow := D.mem_iff_lt_rowLen.mp (D.mem_iff_lt_colLen.mpr hpos)
        rw [← partitionFirstPart_def] at hrow; omega
    change ∑ i ∈ Finset.range (partitionFirstPart (partitionCons m lam hm)),
        (D'.colLen i).choose 2 = n + partitionEps lam
    rw [hfirst']
    conv_lhs => arg 1; rw [← Nat.add_sub_of_le hm]
    rw [Finset.sum_range_add]
    have htail : (∑ x ∈ Finset.range (m - partitionFirstPart lam),
        (D'.colLen (partitionFirstPart lam + x)).choose 2) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hx_lt : partitionFirstPart lam + x < m := by
          have := Finset.mem_range.mp hx; omega
        rw [hcol, ite_eq_left_iff.mpr (fun h ↦ absurd hx_lt h), hD0 _ (Nat.le_add_right _ _),
          add_zero]; decide
    have hhead : (∑ i ∈ Finset.range (partitionFirstPart lam), (D'.colLen i).choose 2) =
        (∑ i ∈ Finset.range (partitionFirstPart lam), D.colLen i) +
          ∑ i ∈ Finset.range (partitionFirstPart lam), (D.colLen i).choose 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i < m := (Finset.mem_range.mp hi).trans_le hm
      rw [hcol i, ite_eq_left_iff.mpr (fun h ↦ absurd him h), add_comm 1 (D.colLen i),
        Nat.choose_succ_succ, Nat.choose_one_right]
    have hcard : (∑ i ∈ Finset.range (partitionFirstPart lam), D.colLen i) = n := by
      have ht := D.transpose.sum_rowLens_eq_card
      have hmap : D.transpose.rowLen = D.colLen := funext (YoungDiagram.rowLen_transpose D)
      rw [YoungDiagram.rowLens, YoungDiagram.colLen_transpose, ← partitionFirstPart_def,
        YoungDiagram.card_transpose, hmap] at ht
      rw [Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range, Multiset.map_coe,
        Multiset.sum_coe, ht, card_ofPartition lam]
    rw [htail, add_zero, hhead, hcard, partitionEps_def]

/-- Expansion coefficient `f_{μ,ν}^λ(t) = c_ν(t)⁻¹ (Q_{λ/μ}, Q_ν)_t` of `Q_{λ/μ}` in `{Q_ν}`. -/
noncomputable def skewHLQCoeff {a b c : ℕ} (lam : a.Partition) (μ : b.Partition)
    (ν : c.Partition) : HlRatFunc :=
  (hlC tVar ν)⁻¹ * hlDeformedInner (hlRatSkewQ lam μ) (hlQ HlRatFunc tVar ν)

theorem skewHLQCoeff_def {a b c : ℕ} (lam : a.Partition) (μ : b.Partition)
    (ν : c.Partition) :
    skewHLQCoeff lam μ ν =
      (hlC tVar ν)⁻¹ * hlDeformedInner (hlRatSkewQ lam μ) (hlQ HlRatFunc tVar ν) := (rfl)

theorem skewHLQCoeff_eq_inv_hlC_mul_deformedInner {a b c : ℕ} (lam : a.Partition)
    (μ : b.Partition) (ν : c.Partition) :
    skewHLQCoeff lam μ ν =
      (hlC tVar μ * hlC tVar ν)⁻¹ *
        hlDeformedInner (hlQ HlRatFunc tVar lam)
          (hlQ HlRatFunc tVar μ * hlQ HlRatFunc tVar ν) := by
  rw [skewHLQCoeff_def, deformedInner_hlSkewQ tVar_pow_cond, ← mul_assoc, ← mul_inv,
    mul_comm (hlC tVar μ)]

/-- Expansion of `Q_{λ/μ}` in the `{Q_ν}` basis with coefficients `skewHLQCoeff lam μ ν`. -/
theorem hlRatSkewQ_eq_sum_skewHLQCoeff {a b : ℕ} (hba : b ≤ a) (lam : a.Partition)
    (μ : b.Partition) :
    hlRatSkewQ lam μ =
      ∑ ν : (a - b).Partition, skewHLQCoeff lam μ ν • hlQ HlRatFunc tVar ν := by
  refine (hlSkewQ_eq_sum_of_le tVar_pow_cond hba lam μ).trans ?_
  exact Finset.sum_congr rfl fun ν _ ↦ by rw [skewHLQCoeff_eq_inv_hlC_mul_deformedInner]

theorem aeval_inv_tVar_injective :
    Function.Injective
      (Polynomial.aeval (tVar⁻¹ : HlRatFunc) : Polynomial ℚ →ₐ[ℚ] HlRatFunc) := by
  have ht_ne : tVar ≠ 0 := by rw [tVar_def]; exact RatFunc.X_ne_zero
  have hinv_ne : tVar⁻¹ ≠ 0 := inv_ne_zero ht_ne
  let _ : Invertible (tVar⁻¹ : HlRatFunc) := invertibleOfNonzero hinv_ne
  rw [injective_iff_map_eq_zero]; intro p hp
  have h0 : Polynomial.eval₂ (algebraMap ℚ HlRatFunc) (tVar⁻¹ : HlRatFunc) p = 0 := hp
  rw [← Polynomial.eval₂_reverse_eq_zero_iff (algebraMap ℚ HlRatFunc) (tVar⁻¹ : HlRatFunc) p]
    at h0
  have hinv_of : (⅟(tVar⁻¹ : HlRatFunc)) = tVar :=
    mul_right_cancel₀ hinv_ne (by rw [invOf_mul_self, mul_inv_cancel₀ ht_ne])
  rw [hinv_of] at h0
  let φ : Polynomial ℚ →ₐ[ℚ] HlRatFunc :=
    { toRingHom := polyToRatFunc
      commutes' := fun q ↦ by
        rw [RingHom.toFun_eq_coe, Polynomial.algebraMap_eq, polyToRatFunc_C] }
  have hφ : Polynomial.aeval (tVar : HlRatFunc) = φ := Polynomial.algHom_ext (by simp [φ])
  have hpoly : polyToRatFunc p.reverse = 0 := by
    have h1 : Polynomial.aeval (tVar : HlRatFunc) p.reverse = 0 := h0; rwa [hφ] at h1
  exact Polynomial.reverse_eq_zero.mp (polyToRatFunc_injective (by simpa using hpoly))

/-- Unique `ℚ`-algebra endomorphism `ℚ(t) →ₐ[ℚ] ℚ(t)` substituting `t ↦ t⁻¹`. -/
noncomputable def invTSubst : HlRatFunc →ₐ[ℚ] HlRatFunc :=
  { toRingHom := RatFunc.liftRingHom (Polynomial.aeval (tVar⁻¹ : HlRatFunc)).toRingHom
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ aeval_inv_tVar_injective)
    commutes' := fun q ↦ by
      change RatFunc.liftRingHom _ _ (algebraMap ℚ HlRatFunc q) = algebraMap ℚ HlRatFunc q
      rw [IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ) HlRatFunc q, Polynomial.algebraMap_eq,
        RatFunc.liftRingHom_algebraMap]
      simp }

theorem invTSubst_apply (x : HlRatFunc) :
    invTSubst x = RatFunc.liftRingHom (Polynomial.aeval (tVar⁻¹ : HlRatFunc)).toRingHom
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ aeval_inv_tVar_injective) x :=
  (rfl)

@[simp] theorem invTSubst_tVar : invTSubst tVar = tVar⁻¹ := by
  rw [invTSubst_apply]
  conv_lhs => arg 2; rw [tVar_def, ← RatFunc.algebraMap_X]
  rw [RatFunc.liftRingHom_algebraMap]; simp

theorem invTSubst_injective : Function.Injective invTSubst :=
  RatFunc.liftRingHom_injective _ aeval_inv_tVar_injective

@[simp] theorem invTSubst_invTSubst (x : HlRatFunc) : invTSubst (invTSubst x) = x := by
  have hpoly : ∀ p : Polynomial ℚ, invTSubst (invTSubst (polyToRatFunc p)) = polyToRatFunc p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, polyToRatFunc_C,
        polyToRatFunc_X, map_mul, map_pow, invTSubst.commutes, invTSubst_tVar, map_mul,
        map_pow, invTSubst.commutes, map_inv₀, invTSubst_tVar, inv_inv]
  rw [← RatFunc.num_div_denom x, ← polyToRatFunc_def, map_div₀, map_div₀, hpoly x.num,
    hpoly x.denom]

/-- Hall polynomial `g_{μ, ν}^λ(t) = t^{ε(λ) - ε(μ) - ε(ν)} f_{μ, ν}^λ(t⁻¹)` (`main.tex` L971). -/
noncomputable def hallPolynomial {a b c : ℕ} (lam : a.Partition) (μ : b.Partition)
    (ν : c.Partition) : HlRatFunc :=
  tVar ^ ((partitionEps lam : ℤ) - partitionEps μ - partitionEps ν) *
    invTSubst (skewHLQCoeff lam μ ν)

theorem hallPolynomial_def {a b c : ℕ} (lam : a.Partition) (μ : b.Partition)
    (ν : c.Partition) :
    hallPolynomial lam μ ν =
      tVar ^ ((partitionEps lam : ℤ) - partitionEps μ - partitionEps ν) *
        invTSubst (skewHLQCoeff lam μ ν) := (rfl)

/-- Explicit stabilization threshold `M` for `g_{μ, (n, ν)}^{(m, λ)}(t)` (`Theorem 5.5`). -/
def hallStabilityThreshold {a b c : ℕ} (lam : a.Partition) (μ : b.Partition)
    (ν : c.Partition) : ℕ :=
  max (partitionFirstPart μ + partitionFirstPart ν + 1)
    (max (partitionFirstPart lam + 1)
      ((partitionFirstPart ν : ℤ) - ((a : ℤ) - b - c) + 1).toNat)

/-- Explicit threshold stability: for all `m ≥ hallStabilityThreshold lam μ ν`,
`g_{μ, (n, ν)}^{(m, λ)}(t)` equals its value at `M = hallStabilityThreshold lam μ ν`. -/
theorem hallPolynomial_eq_of_ge {a b c : ℕ} (lam : a.Partition) (μ : b.Partition)
    (ν : c.Partition) {m : ℕ} (hm_ge : hallStabilityThreshold lam μ ν ≤ m) :
    let r := (a : ℤ) - b - c
    let M := hallStabilityThreshold lam μ ν
    let n := (m : ℤ) + r
    let nM := (M : ℤ) + r
    0 ≤ n ∧ 0 ≤ nM ∧
    partitionFirstPart lam ≤ m ∧ partitionFirstPart ν ≤ n.toNat ∧
    partitionFirstPart lam ≤ M ∧ partitionFirstPart ν ≤ nM.toNat ∧
    ∀ (hm : partitionFirstPart lam ≤ m) (hn : partitionFirstPart ν ≤ n.toNat)
      (hM1 : partitionFirstPart lam ≤ M) (hM2 : partitionFirstPart ν ≤ nM.toNat),
      hallPolynomial (partitionCons m lam hm) μ (partitionCons n.toNat ν hn) =
        hallPolynomial (partitionCons M lam hM1) μ (partitionCons nM.toNat ν hM2) := by
  intro r M n nM
  have hM1_bd : partitionFirstPart lam + 1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM2_bd : ((partitionFirstPart ν : ℤ) - r + 1).toNat ≤ M :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hM_bd : partitionFirstPart μ + partitionFirstPart ν + 1 ≤ M := le_max_left _ _
  have hM1_lt : partitionFirstPart lam < M := by omega
  have hM2_lt : partitionFirstPart ν < nM.toNat := by dsimp [nM, r]; omega
  have hM_stab : (partitionFirstPart μ + partitionFirstPart ν : ℤ) < (M : ℤ) := by omega
  have hnM_nonneg : 0 ≤ nM := by dsimp [nM, r]; omega
  have hm1_lt : partitionFirstPart lam < m := lt_of_lt_of_le hM1_lt hm_ge
  have hn_nonneg : 0 ≤ n := by dsimp [n, nM] at *; omega
  have hm2_lt : partitionFirstPart ν < n.toNat := by dsimp [n, nM] at *; omega
  have hm_stab : (partitionFirstPart μ + partitionFirstPart ν : ℤ) < (m : ℤ) := by omega
  refine ⟨hn_nonneg, hnM_nonneg, hm1_lt.le, hm2_lt.le, hM1_lt.le, hM2_lt.le, ?_⟩
  intro hm hn hM1 hM2
  rw [hallPolynomial_def, hallPolynomial_def,
    partitionEps_partitionCons m lam hm, partitionEps_partitionCons n.toNat ν hn,
    partitionEps_partitionCons M lam hM1, partitionEps_partitionCons nM.toNat ν hM2]
  congr 2
  rw [skewHLQCoeff_eq_inv_hlC_mul_deformedInner, skewHLQCoeff_eq_inv_hlC_mul_deformedInner,
    hlC_partitionCons_gt tVar ν hm2_lt, hlC_partitionCons_gt tVar ν hM2_lt,
    hlQ_partitionCons tVar lam hm, hlQ_partitionCons tVar ν hn,
    hlQ_partitionCons tVar lam hM1, hlQ_partitionCons tVar ν hM2,
    Int.toNat_of_nonneg hn_nonneg, Int.toNat_of_nonneg hnM_nonneg]
  change (hlC tVar μ * ((1 - tVar) * hlC tVar ν))⁻¹ * skewPairingQ lam μ ν m n =
    (hlC tVar μ * ((1 - tVar) * hlC tVar ν))⁻¹ * skewPairingQ lam μ ν M nM
  rw [skewPairingQ_stabilizes lam μ ν hm_stab, skewPairingQ_stabilizes lam μ ν hM_stab]

/-- **Theorem 5.5**: the Hall polynomial sequence `g_{μ, (n, ν)}^{(m, λ)}(t)` (`n = m + |λ| -
|μ| - |ν|`) stabilizes for all sufficiently large `m`. -/
theorem hallPolynomial_stabilizes {a b c : ℕ} (lam : a.Partition) (μ : b.Partition)
    (ν : c.Partition) :
    ∃ M : ℕ,
      ∃ (hM1 : partitionFirstPart lam ≤ M)
        (hM2 : partitionFirstPart ν ≤ ((M : ℤ) + ((a : ℤ) - b - c)).toNat),
      ∀ m : ℕ, M ≤ m →
        0 ≤ (m : ℤ) + ((a : ℤ) - b - c) ∧
        partitionFirstPart lam ≤ m ∧
        partitionFirstPart ν ≤ ((m : ℤ) + ((a : ℤ) - b - c)).toNat ∧
        ∀ (hm : partitionFirstPart lam ≤ m)
          (hn : partitionFirstPart ν ≤ ((m : ℤ) + ((a : ℤ) - b - c)).toNat),
          hallPolynomial (partitionCons m lam hm) μ
            (partitionCons ((m : ℤ) + ((a : ℤ) - b - c)).toNat ν hn) =
          hallPolynomial (partitionCons M lam hM1) μ
            (partitionCons ((M : ℤ) + ((a : ℤ) - b - c)).toNat ν hM2) := by
  let M := hallStabilityThreshold lam μ ν
  have hM_self := hallPolynomial_eq_of_ge lam μ ν (le_rfl : M ≤ M)
  refine ⟨M, hM_self.2.2.2.2.1, hM_self.2.2.2.2.2.1, fun m hm_ge ↦ ?_⟩
  have h := hallPolynomial_eq_of_ge lam μ ν hm_ge
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, fun hm hn ↦
    h.2.2.2.2.2.2 hm hn hM_self.2.2.2.2.1 hM_self.2.2.2.2.2.1⟩

end HallPolynomialStability

/-! ### 4. Verified `README.md#formalization-notes` counterexamples -/

section ErrataCounterexamples

private lemma partitionToIntList_ones_two :
    partitionToIntList (TauCeti.Nat.Partition.ones 2) = [1, 1] := by
  rw [partitionToIntList_def, TauCeti.Nat.Partition.ones_parts]
  have hperm : ((Multiset.replicate 2 1 : Multiset ℕ).sort (· ≥ ·)).Perm [1, 1] :=
    Multiset.coe_eq_coe.mp (by rw [Multiset.sort_eq]; rfl)
  rw [List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ Nat.le_antisymm h2 h1)
    (Multiset.pairwise_sort _ _) (by decide) hperm]; rfl

private lemma partitionFirstPart_indiscrete {n : ℕ} (hn : n ≠ 0) :
    partitionFirstPart (Nat.Partition.indiscrete n) = n := by
  rw [partitionFirstPart_eq_getD, Nat.Partition.indiscrete_parts hn]; simp

private lemma deformedInner_qGen1_self :
    hlDeformedInner (qGen HlRatFunc tVar 1) (qGen HlRatFunc tVar 1) = 1 - tVar := by
  change hlDeformedInner (qGen HlRatFunc tVar ((1 : ℕ) : ℤ))
    (qGen HlRatFunc tVar ((1 : ℕ) : ℤ)) = 1 - tVar
  rw [← hlQ_indiscrete tVar one_ne_zero,
    deformedInner_hlQ_same (tVar_Icc_cond 1) (Nat.Partition.indiscrete 1)
      (Nat.Partition.indiscrete 1),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hlC_indiscrete tVar one_pos]

private lemma deformedInner_qGen2_qGen1_sq :
    hlDeformedInner (qGen HlRatFunc tVar 2) (qGen HlRatFunc tVar 1 ^ 2) = (1 - tVar) ^ 2 := by
  rw [sq, show (2 : ℤ) = (2 : ℕ) from rfl,
    deformedInner_qGen_mul tVar_pow_cond 2 (qGen HlRatFunc tVar 1) (qGen HlRatFunc tVar 1),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  dsimp only
  have h01 : hlDeformedInner (qGen HlRatFunc tVar ((0 : ℕ) : ℤ))
      (qGen HlRatFunc tVar ((1 : ℕ) : ℤ)) = 0 := by
    rw [qGen_eq_of tVar 0, qGen_eq_of tVar 1]; exact deformedInner_of_ne tVar (by decide) _ _
  have h21 : hlDeformedInner (qGen HlRatFunc tVar ((2 : ℕ) : ℤ))
      (qGen HlRatFunc tVar ((1 : ℕ) : ℤ)) = 0 := by
    rw [qGen_eq_of tVar 2, qGen_eq_of tVar 1]; exact deformedInner_of_ne tVar (by decide) _ _
  change hlDeformedInner (qGen HlRatFunc tVar ((0 : ℕ) : ℤ)) (qGen HlRatFunc tVar 1) *
      hlDeformedInner (qGen HlRatFunc tVar ((2 : ℕ) : ℤ)) (qGen HlRatFunc tVar 1) +
    hlDeformedInner (qGen HlRatFunc tVar ((1 : ℕ) : ℤ)) (qGen HlRatFunc tVar 1) *
      hlDeformedInner (qGen HlRatFunc tVar ((1 : ℕ) : ℤ)) (qGen HlRatFunc tVar 1) +
    hlDeformedInner (qGen HlRatFunc tVar ((2 : ℕ) : ℤ)) (qGen HlRatFunc tVar 1) *
      hlDeformedInner (qGen HlRatFunc tVar ((0 : ℕ) : ℤ)) (qGen HlRatFunc tVar 1) = _
  simp only [Nat.cast_one] at h01 h21 ⊢
  rw [h01, h21, deformedInner_qGen1_self]; ring

/-- **Erratum 1**: `(Q_{λ/μ}, Q_ν)_t ≠ (Q_λ, c_μ(t) Q_μ Q_ν)_t` in general; the corrected
identity is `c_μ(t) (Q_{λ/μ}, Q_ν)_t = (Q_λ, Q_μ Q_ν)_t`. -/
theorem erratum_skew_inner_c_factor :
    let lam := Nat.Partition.indiscrete 1
    let μ := Nat.Partition.indiscrete 1
    let ν : (0 : ℕ).Partition := default
    hlDeformedInner (hlRatSkewQ lam μ) (hlQ HlRatFunc tVar ν) = 1 ∧
      hlDeformedInner (hlQ HlRatFunc tVar lam)
        (hlC tVar μ • (hlQ HlRatFunc tVar μ * hlQ HlRatFunc tVar ν)) = (1 - tVar) ^ 2 ∧
      hlDeformedInner (hlRatSkewQ lam μ) (hlQ HlRatFunc tVar ν) ≠
        hlDeformedInner (hlQ HlRatFunc tVar lam)
          (hlC tVar μ • (hlQ HlRatFunc tVar μ * hlQ HlRatFunc tVar ν)) ∧
      hlC tVar μ * hlDeformedInner (hlRatSkewQ lam μ) (hlQ HlRatFunc tVar ν) =
        hlDeformedInner (hlQ HlRatFunc tVar lam)
          (hlQ HlRatFunc tVar μ * hlQ HlRatFunc tVar ν) ∧
      hlDeformedInner (hlQ HlRatFunc tVar lam)
        (hlQ HlRatFunc tVar μ * hlQ HlRatFunc tVar ν) = 1 - tVar := by
  intro lam μ ν
  have hQ_nu : hlQ HlRatFunc tVar ν = 1 := hlQ_zero tVar ν
  have hC_mu : hlC tVar μ = 1 - tVar := hlC_indiscrete tVar one_pos
  have hinner_prod : hlDeformedInner (hlQ HlRatFunc tVar lam)
      (hlQ HlRatFunc tVar μ * hlQ HlRatFunc tVar ν) = 1 - tVar := by
    rw [hQ_nu, mul_one, deformedInner_hlQ_same (tVar_Icc_cond 1) lam μ,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hC_mu]
  have hskew : hlDeformedInner (hlRatSkewQ lam μ) (hlQ HlRatFunc tVar ν) = 1 := by
    rw [deformedInner_hlSkewQ tVar_pow_cond, hinner_prod, hC_mu,
      inv_mul_cancel₀ (by simpa using tVar_pow_cond 1 le_rfl)]
  have hwrong : hlDeformedInner (hlQ HlRatFunc tVar lam)
      (hlC tVar μ • (hlQ HlRatFunc tVar μ * hlQ HlRatFunc tVar ν)) = (1 - tVar) ^ 2 := by
    rw [map_smul, smul_eq_mul, hinner_prod, hC_mu, sq]
  have hne : (1 : HlRatFunc) ≠ (1 - tVar) ^ 2 := fun h ↦ by
    have hpoly : (1 : Polynomial ℚ) = (1 - Polynomial.X) ^ 2 :=
      polyToRatFunc_injective (by simpa [map_sub, map_pow, map_one] using h)
    have hcoeff := congrArg (fun p : Polynomial ℚ ↦ p.coeff 1) hpoly
    simp [sub_sq, Polynomial.coeff_one] at hcoeff
  exact ⟨hskew, hwrong, by rw [hskew, hwrong]; exact hne,
    hlC_mul_deformedInner_hlSkewQ tVar_pow_cond lam μ ν, hinner_prod⟩

/-- **Erratum 2**: `(Q_{λ/μ}, Q_ν)_t` is NOT the `Q_ν`-expansion coefficient of `Q_{λ/μ}` when
`c_ν(t) ≠ 1`; one must divide by `c_ν(t)` to obtain `skewHLQCoeff lam μ ν`. -/
theorem erratum_skewHLQCoeff_missing_c_nu :
    let lam := TauCeti.Nat.Partition.ones 2
    let μ := Nat.Partition.indiscrete 1
    let ν := Nat.Partition.indiscrete 1
    hlDeformedInner (hlRatSkewQ lam μ) (hlQ HlRatFunc tVar ν) = 1 - tVar ^ 2 ∧
      skewHLQCoeff lam μ ν = 1 + tVar ∧
      hlRatSkewQ lam μ = (1 + tVar) • hlQ HlRatFunc tVar ν ∧
      hlDeformedInner (hlRatSkewQ lam μ) (hlQ HlRatFunc tVar ν) ≠ skewHLQCoeff lam μ ν := by
  intro lam μ ν
  have hQ_lam : hlQ HlRatFunc tVar lam =
      qGen HlRatFunc tVar 1 ^ 2 - (1 - tVar) • qGen HlRatFunc tVar 2 := by
    have hdeg1 : symDegBound (qGen HlRatFunc tVar 1) ≤ 1 :=
      symDegBound_le_of_forall fun _ hd ↦ qGen_component_eq_zero tVar 1 (Or.inr (by omega))
    rw [hlQ_def, partitionToIntList_ones_two, show [(1 : ℤ), 1] = 1 :: [1] from rfl,
      ← tBernsteinQ_hlQComp, tBernsteinQ_apply (ht := tVar_pow_cond), hlQComp_singleton,
      Finset.sum_congr rfl fun i _ ↦ by rw [deformedAdjoint_bGen],
      sum_symAdjoint_of_eq_of_le (qGen HlRatFunc tVar 1) (stableEsymm HlRatFunc)
        (fun i x ↦ (-1 : HlRatFunc) ^ i • (qGen HlRatFunc tVar (1 + i) * x))
        (fun _ ↦ by simp) hdeg1, Finset.sum_range_succ, Finset.sum_range_one,
      symAdjoint_of_stableEsymm_qGen, symAdjoint_of_stableEsymm_qGen]
    simp [qGen_zero, ← sq, sub_eq_add_neg]
  have h11_11 : hlDeformedInner (qGen HlRatFunc tVar 1 ^ 2) (qGen HlRatFunc tVar 1 ^ 2) =
      2 * (1 - tVar) ^ 2 := by
    rw [sq]; change hlDeformedInner (qGen HlRatFunc tVar (1 : ℕ) * qGen HlRatFunc tVar (1 : ℕ))
      (qGen HlRatFunc tVar (1 : ℕ) * qGen HlRatFunc tVar (1 : ℕ)) = 2 * (1 - tVar) ^ 2
    rw [← hlQ_indiscrete tVar one_ne_zero, deformedInner_comm,
      ← deformedInner_deformedAdjoint (ht := tVar_pow_cond), hlQ_indiscrete tVar one_ne_zero,
      deformedAdjoint_qGen, symAdjoint_of_stableHsymm_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_one]
    dsimp only
    simp_rw [← deformedAdjoint_qGen (ht := tVar_pow_cond), qGen_adjoint_qGen tVar_pow_cond]
    simp only [Nat.sub_zero, Nat.sub_self, Nat.cast_one, ↓reduceIte, one_ne_zero, sub_self,
      qGen_zero, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      deformedInner_qGen1_self]; ring
  have hinner_lam : hlDeformedInner (hlQ HlRatFunc tVar lam)
      (hlQ HlRatFunc tVar μ * hlQ HlRatFunc tVar ν) = (1 - tVar) ^ 2 * (1 + tVar) := by
    rw [hlQ_indiscrete tVar one_ne_zero]; simp only [Nat.cast_one]
    rw [← sq, hQ_lam, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      h11_11, deformedInner_qGen2_qGen1_sq]; ring
  have h1t : 1 - tVar ≠ 0 := by simpa using tVar_pow_cond 1 le_rfl
  have hskew_inner :
      hlDeformedInner (hlRatSkewQ lam μ) (hlQ HlRatFunc tVar ν) = 1 - tVar ^ 2 := by
    rw [deformedInner_hlSkewQ tVar_pow_cond, hinner_lam, hlC_indiscrete tVar one_pos]
    field_simp [h1t]; ring
  have hcoeff : skewHLQCoeff lam μ ν = 1 + tVar := by
    rw [skewHLQCoeff_def, hskew_inner, hlC_indiscrete tVar one_pos]; field_simp [h1t]; ring
  have hexp : hlRatSkewQ lam μ = (1 + tVar) • hlQ HlRatFunc tVar ν := by
    rw [hlRatSkewQ_eq_sum_skewHLQCoeff (by decide : 1 ≤ 2) lam μ, Finset.sum_eq_single ν]
    · rw [hcoeff]
    · intro ν' _ hne; exfalso; apply hne; refine Nat.Partition.ext ?_
      have hsum : ν'.parts.sum = 1 := ν'.parts_sum
      have hall : ∀ x ∈ ν'.parts, x = 1 := fun x hx ↦ by
        have hp := ν'.parts_pos hx
        have hle := Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) x hx; omega
      have hrep := Multiset.eq_replicate_card.mpr hall
      have hcard : ν'.parts.card = 1 := by
        have := congrArg Multiset.sum hrep
        rw [hsum, Multiset.sum_replicate, smul_eq_mul, mul_one] at this; exact this.symm
      rw [hrep, hcard, Nat.Partition.indiscrete_parts one_ne_zero]; rfl
    · intro hmem; exact absurd (Finset.mem_univ ν) hmem
  refine ⟨hskew_inner, hcoeff, hexp, ?_⟩
  rw [hskew_inner, hcoeff]; intro h
  have hpoly : (1 - Polynomial.X ^ 2 : Polynomial ℚ) = 1 + Polynomial.X :=
    polyToRatFunc_injective (by simpa [map_sub, map_add, map_pow, map_one] using h)
  have heval := congrArg (Polynomial.eval 1) hpoly; norm_num at heval

/-- **Erratum 3**: for `r = |λ| - |μ| - |ν| < 0`, `L(z)` in Theorem 5.4 can have degree strictly
exceeding `μ₁ + ν₁ + r` (`L(z)` has degree `≥ 2 > 0` for `λ = ∅`, `μ = ∅`, `ν = (2)`). -/
theorem erratum_thm_5_4_neg_r_deg_bound :
    let lam : (0 : ℕ).Partition := default
    let μ : (0 : ℕ).Partition := default
    let ν := Nat.Partition.indiscrete 2
    skewPairingQ lam μ ν 2 0 = tVar - tVar ^ 2 ∧
      skewPairingQ lam μ ν 2 0 ≠ 0 ∧
      ∀ (L : LaurentPolynomial (Polynomial ℚ)) (c : Polynomial ℚ),
        (1 - HahnSeries.single (1 : ℤ) (1 : Polynomial ℚ)) * skewPairingSeriesQ lam μ ν =
          (1 - HahnSeries.single (1 : ℤ) (1 : Polynomial ℚ)) *
            LaurentPolynomial.toLaurentSeries L + HahnSeries.C c →
        c = 0 ∧
          L.coeff 2 = Polynomial.X - Polynomial.X ^ 2 ∧
          L.coeff 2 ≠ 0 ∧
          (partitionFirstPart μ + partitionFirstPart ν : ℤ) + ((0 : ℤ) - 0 - 2) <
            laurentUpperDeg L := by
  intro lam μ ν
  have h02 : hlQComp HlRatFunc tVar (0 :: partitionToIntList ν) =
      qGen HlRatFunc tVar 2 - (1 - tVar) • qGen HlRatFunc tVar 1 ^ 2 -
        (tVar * (1 - tVar)) • qGen HlRatFunc tVar 2 := by
    have hdeg2 : symDegBound (hlQ HlRatFunc tVar ν) ≤ 2 := symDegBound_hlQ tVar ν
    rw [← tBernsteinQ_hlQComp, ← hlQ_def tVar ν, tBernsteinQ_apply (ht := tVar_pow_cond),
      Finset.sum_congr rfl fun i _ ↦ by rw [deformedAdjoint_bGen],
      sum_symAdjoint_of_eq_of_le (hlQ HlRatFunc tVar ν) (stableEsymm HlRatFunc)
        (fun i x ↦ (-1 : HlRatFunc) ^ i • (qGen HlRatFunc tVar (0 + i) * x))
        (fun _ ↦ by simp) hdeg2, hlQ_indiscrete tVar (by decide), Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, symAdjoint_of_stableEsymm_qGen,
      symAdjoint_of_stableEsymm_qGen, symAdjoint_of_stableEsymm_qGen]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add, add_zero, sub_zero,
      sub_self, show (2 : ℤ) - 1 = 1 by norm_num]
    simp [qGen_zero, ← sq, sub_eq_add_neg]
  have h22 : hlDeformedInner (qGen HlRatFunc tVar 2) (qGen HlRatFunc tVar 2) = 1 - tVar := by
    change hlDeformedInner (qGen HlRatFunc tVar (2 : ℕ)) (qGen HlRatFunc tVar (2 : ℕ)) = 1 - tVar
    rw [← hlQ_indiscrete tVar (by decide), deformedInner_hlQ_same (tVar_Icc_cond 2) ν ν,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hlC_indiscrete tVar (by decide)]
  have hval20 : skewPairingQ lam μ ν 2 0 = tVar - tVar ^ 2 := by
    rw [skewPairingQ_def, partitionToIntList_zero, hlQComp_singleton, hlQ_zero, one_mul, h02,
      map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h22,
      deformedInner_qGen2_qGen1_sq]; ring
  have hne20 : skewPairingQ lam μ ν 2 0 ≠ 0 := by
    rw [hval20]; intro h
    have hpoly : (Polynomial.X - Polynomial.X ^ 2 : Polynomial ℚ) = 0 :=
      polyToRatFunc_injective (by simpa [map_sub, map_pow] using h)
    have hcoeff := congrArg (fun p : Polynomial ℚ ↦ p.coeff 1) hpoly
    simp [Polynomial.coeff_X] at hcoeff
  let r0 : ℤ := ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)
  have hvanish_gt : ∀ m : ℤ, 2 < m → skewPairingQ lam μ ν m (m + r0) = 0 := by
    have h4 : skewPairingQ lam μ ν 4 (4 + r0) = 0 := by
      have hm1 : partitionFirstPart lam ≤ 4 := by simp
      have hm2 : partitionFirstPart ν ≤ 2 := by rw [partitionFirstPart_indiscrete (by decide)]
      rw [skewPairingQ_def, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl,
        ← hlQ_partitionCons tVar lam hm1, hlQ_zero, one_mul,
        show ((4 : ℕ) : ℤ) + r0 = ((2 : ℕ) : ℤ) by dsimp [r0],
        ← hlQ_partitionCons tVar ν hm2, deformedInner_hlQ_same (tVar_Icc_cond 4)]
      refine ite_eq_right_iff.mpr fun h ↦ ?_
      have h4in : (4 : ℕ) ∈ (partitionCons 4 lam hm1).parts := by
        rw [partitionCons_parts_of_pos (by decide : 0 < 4)]; exact Multiset.mem_cons_self _ _
      rw [h, partitionCons_parts_of_pos (by decide : 0 < 2),
        Nat.Partition.indiscrete_parts (by decide)] at h4in
      simp at h4in
    intro m hm
    have hfirst_sum : (partitionFirstPart μ + partitionFirstPart ν : ℤ) = 2 := by
      rw [partitionFirstPart_zero, partitionFirstPart_indiscrete (by decide)]; rfl
    dsimp only [r0] at h4 ⊢
    have hm_eq := skewPairingQ_stabilizes lam μ ν (m := m) (by omega)
    have h4_eq := skewPairingQ_stabilizes lam μ ν (m := 4) (by rw [hfirst_sum]; decide)
    rw [hm_eq, ← h4_eq, h4]
  refine ⟨hval20, hne20, fun L c hEq ↦ ?_⟩
  have hS : skewPairingSeriesQ lam μ ν =
      LaurentPolynomial.toLaurentSeries L +
        HahnSeries.C c * oneSubSingleGeomInv (Polynomial ℚ) := by
    have h := congrArg (oneSubSingleGeomInv (Polynomial ℚ) * ·) hEq
    rw [← mul_assoc, oneSubSingleGeomInv_mul_one_sub_single, one_mul, mul_add, ← mul_assoc,
      oneSubSingleGeomInv_mul_one_sub_single, one_mul, mul_comm (oneSubSingleGeomInv _)] at h
    exact h
  let k : ℤ := max (laurentUpperDeg L) 2 + 1
  have hk2 : (2 : ℤ) < k := by dsimp [k]; omega
  have hc0 : c = 0 := by
    have hCk := congrArg (fun s : LaurentSeries (Polynomial ℚ) ↦ s.coeff k) hS
    have hSk : (skewPairingSeriesQ lam μ ν).coeff k = 0 := by
      rw [coeff_skewPairingSeriesQ]
      exact polyToRatFunc_injective (by
        rw [map_skewPairingPolyQ]; exact (hvanish_gt k hk2).trans (map_zero _).symm)
    have hLk : L.coeff k = 0 := laurentUpperDeg_coeff_eq_zero_of_gt L (by dsimp [k]; omega)
    rw [HahnSeries.coeff_add, LaurentPolynomial.coeff_toLaurentSeries, HahnSeries.C_mul_eq_smul,
      HahnSeries.coeff_smul, coeff_oneSubSingleGeomInv,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 0 ≤ k) h), smul_eq_mul, mul_one,
      hSk, hLk, zero_add] at hCk
    exact hCk.symm
  have hL2 : L.coeff 2 = Polynomial.X - Polynomial.X ^ 2 := by
    have hC2 := congrArg (fun s : LaurentSeries (Polynomial ℚ) ↦ s.coeff 2) hS
    rw [hc0, map_zero, zero_mul, add_zero, coeff_skewPairingSeriesQ,
      LaurentPolynomial.coeff_toLaurentSeries] at hC2
    refine polyToRatFunc_injective ?_
    rw [← hC2, map_skewPairingPolyQ, show (2 : ℤ) + r0 = 0 by dsimp [r0], hval20,
      map_sub, map_pow, polyToRatFunc_X]
  have hL2_ne : L.coeff 2 ≠ 0 := by
    rw [hL2]; intro h
    have hcoeff := congrArg (fun p : Polynomial ℚ ↦ p.coeff 1) h
    simp [Polynomial.coeff_X] at hcoeff
  have hdeg : (partitionFirstPart μ + partitionFirstPart ν : ℤ) + ((0 : ℤ) - 0 - 2) <
      laurentUpperDeg L := by
    have hle : 2 ≤ laurentUpperDeg L := le_laurentUpperDeg_of_coeff_ne_zero hL2_ne
    rw [partitionFirstPart_zero, partitionFirstPart_indiscrete (by decide)]; omega
  exact ⟨hc0, hL2, hL2_ne, hdeg⟩

/-- **Erratum 4**: in Theorem 5.5, `m ≥ λ₁` alone does not guarantee
`n = m + |λ| - |μ| - |ν| ≥ ν₁` needed to form `(n, ν)`. -/
theorem erratum_thm_5_5_partition_bound :
    let lam := Nat.Partition.indiscrete 1
    let μ : (0 : ℕ).Partition := default
    let ν := Nat.Partition.indiscrete 3
    let m : ℕ := 2
    partitionFirstPart lam = 1 ∧
      partitionFirstPart μ = 0 ∧
      partitionFirstPart lam ≤ m ∧
      partitionFirstPart ν = 3 ∧
      (m : ℤ) + ((1 : ℤ) - 0 - 3) = 0 ∧
      ((m : ℤ) + ((1 : ℤ) - 0 - 3)).toNat < partitionFirstPart ν := by
  refine ⟨partitionFirstPart_indiscrete one_ne_zero, partitionFirstPart_zero _, ?_,
    partitionFirstPart_indiscrete (by decide), by decide, ?_⟩
  · rw [partitionFirstPart_indiscrete one_ne_zero]; decide
  · rw [partitionFirstPart_indiscrete (by decide)]; decide

end ErrataCounterexamples

end Papers.arxiv_2511_01114
