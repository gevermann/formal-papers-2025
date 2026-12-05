module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Gómez-Torrecillas, F. J. Lobillo,
   Gabriel Navarro, Paolo Santonastaso, "Adjoint and duality for rank-metric codes in a skew
   polynomial framework", arXiv:2511.05084 (v1), https://arxiv.org/abs/2511.05084. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05084.SheekeyNuclearHelpers

import Mathlib.Algebra.CharP.Algebra
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Idealisers, Centralisers, and Dual-Norm Helpers for Sheekey Codes

Extracts the idealiser, centraliser, fixed-point subring, and dual-norm lemmas for Sheekey's
skew-polynomial rank-metric codes (`arXiv:2511.05084v1`) for use in Theorems 5.16 and 5.18.

## Verification note

All proofs use standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_05084

open TauCeti.OreExtension
open scoped Matrix

/-! ### 1. Case `η = 0`: truncation, idealisers, and centraliser -/

section SheekeyZeroIdealisers

/-- When `η = 0`, `sheekeyCode σ F_poly k 0 ρ` does not depend on `ρ`. -/
theorem sheekeyCode_zero_eq {F L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (F_poly : Polynomial F) (k : ℕ) (ρ : L ≃+* L) :
    sheekeyCode σ F_poly k 0 ρ = sheekeyCode σ F_poly k 0 (RingEquiv.refl L) := by
  ext z; simp only [mem_sheekeyCode_def, zero_mul]

/-- Truncation of elements in `sheekeyCode σ F_poly k 0 ρ` to degrees `< s * k`. -/
theorem sheekeyCode_zero_trunc {F L : Type*} [Field F] [Field L] [Algebra F L] [Finite L]
    {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F}
    (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly) {k : ℕ} (hk0 : 0 < k)
    (hk_lt : k < Module.finrank F L) {ρ : L ≃+* L} {u : SkewQuotRing σ F_poly}
    (hu : u ∈ sheekeyCode σ F_poly k 0 ρ) :
    u = ∑ i ∈ Finset.range (F_poly.natDegree * k),
      baseHom (centralSkewPoly σ F_poly) (quotCoeff hσ hF_monic u i) *
        gen (centralSkewPoly σ F_poly) ^ i := by
  let f := centralSkewPoly σ F_poly; let s := F_poly.natDegree
  have hsk_le : s * k ≤ Module.finrank F L * s := by
    rw [mul_comm s k]; exact Nat.mul_le_mul_right s hk_lt.le
  rw [mem_sheekeyCode_iff hσ hF_monic hF_irred hk0 hk_lt] at hu
  have hzero : ∑ i ∈ Finset.Ico (s * k) (Module.finrank F L * s),
      baseHom f (quotCoeff hσ hF_monic u i) * gen f ^ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rcases eq_or_lt_of_le (Finset.mem_Ico.mp hi).1 with rfl | hgt
      · rw [hu.1, zero_mul, map_zero, zero_mul]
      · rw [hu.2 i hgt, map_zero, zero_mul]
  conv_lhs => rw [eq_sum_baseHom_mul_gen_pow hσ hF_monic hF_irred u,
    ← Finset.sum_range_add_sum_Ico _ hsk_le, hzero, add_zero]

private lemma sheekeyCode_zero_coeff_eq_zero_of_mul_gen_pow_mem {F L : Type*} [Field F] [Field L]
    [Algebra F L] [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly) {k : ℕ}
    (_hk0 : 0 < k) (hk_half : k ≤ Module.finrank F L / 2) (_ρ : L ≃+* L)
    {u : SkewQuotRing σ F_poly}
    (_hu_sum : u = ∑ i ∈ Finset.range (F_poly.natDegree * k),
      baseHom (centralSkewPoly σ F_poly) (quotCoeff hσ hF_monic u i) *
        gen (centralSkewPoly σ F_poly) ^ i)
    {j : ℕ} {w : SkewQuotRing σ F_poly} (hj : j + (F_poly.natDegree * k - 1) <
      Module.finrank F L * F_poly.natDegree)
    (hw_coeff : quotCoeff hσ hF_monic w (j + (F_poly.natDegree * k - 1)) = 0)
    (hw_prod : w = ∑ t ∈ Finset.range (F_poly.natDegree * k),
      baseHom (centralSkewPoly σ F_poly) (quotCoeff hσ hF_monic u t) *
        gen (centralSkewPoly σ F_poly) ^ (t + (F_poly.natDegree * k - 1)))
    (hj_lt : j < F_poly.natDegree * k) :
    quotCoeff hσ hF_monic u j = 0 := by
  let n := Module.finrank F L; let s := F_poly.natDegree
  have h2sk : 2 * (s * k) ≤ n * s := by
    calc 2 * (s * k) = s * (2 * k) := by ring
      _ ≤ s * n := Nat.mul_le_mul_left s (by omega)
      _ = n * s := mul_comm s n
  have heq := congrArg (fun x ↦ quotCoeff hσ hF_monic x (j + (s * k - 1))) hw_prod
  rw [hw_coeff, quotCoeff_sum_loc, Finset.sum_eq_single j (fun t ht htj ↦ by
      have htsum_lt : t + (s * k - 1) < n * s :=
        (Nat.add_lt_add_of_lt_of_le (Finset.mem_range.mp ht) (Nat.sub_le _ _)).trans_le
          ((two_mul _).symm.trans_le h2sk)
      rw [quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ htsum_lt,
        ite_eq_right_iff.mpr fun h ↦ absurd (by omega) htj])
      (fun hm ↦ absurd (Finset.mem_range.mpr hj_lt) hm),
    quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ hj,
    ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)] at heq
  exact heq.symm

private lemma two_mul_mul_le {s k n : ℕ} (hk : k ≤ n / 2) : 2 * (s * k) ≤ n * s := by
  calc 2 * (s * k) = s * (2 * k) := by ring
    _ ≤ s * n := Nat.mul_le_mul_left s (by omega)
    _ = n * s := mul_comm s n

/-- For `η = 0` and `1 ≤ k ≤ n / 2`, the left idealiser of `sheekeyCode σ F_poly k 0 ρ`
inside `SkewQuotRing σ F_poly` is the image of `L`. -/
theorem leftIdealiser_sheekeyCode_zero {F L : Type*} [Field F] [Field L] [Algebra F L] [Finite L]
    {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F}
    (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly) {k : ℕ} (hk0 : 0 < k)
    (hk_half : k ≤ Module.finrank F L / 2) (ρ : L ≃+* L) (u : SkewQuotRing σ F_poly) :
    (∀ a ∈ sheekeyCode σ F_poly k 0 ρ, u * a ∈ sheekeyCode σ F_poly k 0 ρ) ↔
      u ∈ Set.range (baseHom (centralSkewPoly σ F_poly)) := by
  let f := centralSkewPoly σ F_poly; let n := Module.finrank F L; let s := F_poly.natDegree
  have hs0 : 0 < s := pos_natDeg hF_monic hF_irred
  have hsk0 : 0 < s * k := Nat.mul_pos hs0 hk0; have hk_lt : k < n := by omega
  have h2sk : 2 * (s * k) ≤ n * s := two_mul_mul_le hk_half
  refine ⟨fun hu ↦ ?_, ?_⟩
  · have h1m : (1 : SkewQuotRing σ F_poly) ∈ sheekeyCode σ F_poly k 0 ρ := by
      simpa only [map_one] using baseHom_mem_sheekeyCode_zero (σ := σ) F_poly k ρ 1
    have hu_sum := sheekeyCode_zero_trunc hσ hF_monic hF_irred hk0 hk_lt (mul_one u ▸ hu 1 h1m)
    have hpow_mem : baseHom f 1 * gen f ^ (s * k - 1) ∈ sheekeyCode σ F_poly k 0 ρ := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hsk0) with h1 | h1
      · simpa only [← h1, Nat.sub_self, pow_zero, mul_one, map_one] using h1m
      · exact baseHom_mul_gen_pow_mem_sheekeyCode F_poly
          (Nat.le_sub_one_of_lt h1) (Nat.sub_lt hsk0 one_pos) 1 0 ρ
    have hup := (mem_sheekeyCode_iff hσ hF_monic hF_irred hk0 hk_lt 0 ρ
      (u * (baseHom f 1 * gen f ^ (s * k - 1)))).mp (hu _ hpow_mem)
    have hcoeff_zero : ∀ i, 1 ≤ i → i < s * k → quotCoeff hσ hF_monic u i = 0 := fun i hi1 hisk ↦ by
      have hprod : u * (baseHom f 1 * gen f ^ (s * k - 1)) = ∑ t ∈ Finset.range (s * k),
          baseHom f (quotCoeff hσ hF_monic u t) * gen f ^ (t + (s * k - 1)) := by
        conv_lhs => rw [hu_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [baseHom_mul_gen_pow_mul, map_one, mul_one]
      have hzero_r : quotCoeff hσ hF_monic (u * (baseHom f 1 * gen f ^ (s * k - 1)))
          (i + (s * k - 1)) = 0 := by
        rcases eq_or_lt_of_le (show s * k ≤ i + (s * k - 1) by omega) with he | hgt
        · rw [← he, hup.1, zero_mul]
        · exact hup.2 _ hgt
      have hisum_lt : i + (s * k - 1) < n * s :=
        (Nat.add_lt_add_of_lt_of_le hisk (Nat.sub_le _ _)).trans_le ((two_mul _).symm.trans_le h2sk)
      exact sheekeyCode_zero_coeff_eq_zero_of_mul_gen_pow_mem hσ hF_monic hF_irred hk0 hk_half ρ
        hu_sum hisum_lt hzero_r hprod hisk
    refine ⟨quotCoeff hσ hF_monic u 0, ?_⟩
    conv_rhs => rw [hu_sum, show Finset.range (s * k) = insert 0 (Finset.Ico 1 (s * k)) by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), pow_zero, mul_one, Finset.sum_eq_zero fun i hi ↦ by
        rw [hcoeff_zero i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2, map_zero, zero_mul],
      add_zero]
  · rintro ⟨c, rfl⟩ a ha; rw [mem_sheekeyCode_def] at ha ⊢; obtain ⟨v, rfl⟩ := ha
    refine ⟨fun i ↦ c * v i, ?_⟩; rw [← quotMk_C, ← map_mul]; congr 1
    simp only [mul_add, ← mul_assoc, ← C_mul, Finset.mul_sum, zero_mul, map_zero, mul_zero]

/-- For `η = 0` and `1 ≤ k ≤ n / 2`, the right idealiser of `sheekeyCode σ F_poly k 0 ρ`
inside `SkewQuotRing σ F_poly` is the image of `L`. -/
theorem rightIdealiser_sheekeyCode_zero {F L : Type*} [Field F] [Field L] [Algebra F L] [Finite L]
    {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F}
    (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly) {k : ℕ} (hk0 : 0 < k)
    (hk_half : k ≤ Module.finrank F L / 2) (ρ : L ≃+* L) (u : SkewQuotRing σ F_poly) :
    (∀ a ∈ sheekeyCode σ F_poly k 0 ρ, a * u ∈ sheekeyCode σ F_poly k 0 ρ) ↔
      u ∈ Set.range (baseHom (centralSkewPoly σ F_poly)) := by
  let f := centralSkewPoly σ F_poly; let n := Module.finrank F L; let s := F_poly.natDegree
  have hs0 : 0 < s := pos_natDeg hF_monic hF_irred
  have hsk0 : 0 < s * k := Nat.mul_pos hs0 hk0; have hk_lt : k < n := by omega
  have h2sk : 2 * (s * k) ≤ n * s := two_mul_mul_le hk_half
  refine ⟨fun hu ↦ ?_, ?_⟩
  · have h1m : (1 : SkewQuotRing σ F_poly) ∈ sheekeyCode σ F_poly k 0 ρ := by
      simpa only [map_one] using baseHom_mem_sheekeyCode_zero (σ := σ) F_poly k ρ 1
    have hu_sum := sheekeyCode_zero_trunc hσ hF_monic hF_irred hk0 hk_lt (one_mul u ▸ hu 1 h1m)
    have hpow_mem : baseHom f 1 * gen f ^ (s * k - 1) ∈ sheekeyCode σ F_poly k 0 ρ := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hsk0) with h1 | h1
      · simpa only [← h1, Nat.sub_self, pow_zero, mul_one, map_one] using h1m
      · exact baseHom_mul_gen_pow_mem_sheekeyCode F_poly
          (Nat.le_sub_one_of_lt h1) (Nat.sub_lt hsk0 one_pos) 1 0 ρ
    have hpu := (mem_sheekeyCode_iff hσ hF_monic hF_irred hk0 hk_lt 0 ρ
      ((baseHom f 1 * gen f ^ (s * k - 1)) * u)).mp (hu _ hpow_mem)
    have hcoeff_zero : ∀ i, 1 ≤ i → i < s * k → quotCoeff hσ hF_monic u i = 0 := fun i hi1 hisk ↦ by
      have hprod : (baseHom f 1 * gen f ^ (s * k - 1)) * u = ∑ t ∈ Finset.range (s * k),
          baseHom f ((σ ^ (s * k - 1)) (quotCoeff hσ hF_monic u t)) *
            gen f ^ ((s * k - 1) + t) := by
        conv_lhs => rw [hu_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [baseHom_mul_gen_pow_mul, one_mul]
      have heq_i := congrArg (fun x ↦ quotCoeff hσ hF_monic x ((s * k - 1) + i)) hprod
      have hzero_r : quotCoeff hσ hF_monic ((baseHom f 1 * gen f ^ (s * k - 1)) * u)
          ((s * k - 1) + i) = 0 := by
        rcases eq_or_lt_of_le (show s * k ≤ (s * k - 1) + i by omega) with he | hgt
        · rw [← he, hpu.1, zero_mul]
        · exact hpu.2 _ hgt
      have hisum_lt : (s * k - 1) + i < n * s :=
        (Nat.add_lt_add_of_le_of_lt (Nat.sub_le _ _) hisk).trans_le ((two_mul _).symm.trans_le h2sk)
      rw [hzero_r, quotCoeff_sum_loc, Finset.sum_eq_single i (fun t ht hti ↦ by
          have htsum_lt : (s * k - 1) + t < n * s :=
            (Nat.add_lt_add_of_le_of_lt (Nat.sub_le _ _) (Finset.mem_range.mp ht)).trans_le
              ((two_mul _).symm.trans_le h2sk)
          rw [quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ htsum_lt,
            ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hti])
          (fun hm ↦ absurd (Finset.mem_range.mpr hisk) hm),
        quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ hisum_lt,
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)] at heq_i
      exact (σ ^ (s * k - 1)).injective (heq_i.symm.trans (map_zero _).symm)
    refine ⟨quotCoeff hσ hF_monic u 0, ?_⟩
    conv_rhs => rw [hu_sum, show Finset.range (s * k) = insert 0 (Finset.Ico 1 (s * k)) by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), pow_zero, mul_one, Finset.sum_eq_zero fun i hi ↦ by
        rw [hcoeff_zero i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2, map_zero, zero_mul],
      add_zero]
  · rintro ⟨c, rfl⟩ a ha; rw [mem_sheekeyCode_def] at ha ⊢; obtain ⟨v, rfl⟩ := ha
    refine ⟨fun i ↦ v i * (σ ^ i) c, ?_⟩; rw [← quotMk_C, ← map_mul]; congr 1
    simp only [add_mul, Finset.sum_mul, mul_assoc, skewRing_X_pow_mul_C, zero_mul, map_zero]
    simp only [← mul_assoc, ← C_mul, pow_zero, AlgEquiv.one_apply]

/-- For `η = 0` and `1 < s * k`, the centraliser of `sheekeyCode σ F_poly k 0 ρ`
inside `SkewQuotRing σ F_poly` equals `CenterSubalgebra σ F_poly`. -/
theorem centraliser_sheekeyCode_zero {F L : Type*} [Field F] [Field L] [Algebra F L]
    {σ : L ≃ₐ[F] L} (F_poly : Polynomial F) {k : ℕ} (hsk : 1 < F_poly.natDegree * k)
    (ρ : L ≃+* L) (z : SkewQuotRing σ F_poly) :
    (∀ a ∈ sheekeyCode σ F_poly k 0 ρ, z * a = a * z) ↔ z ∈ CenterSubalgebra σ F_poly := by
  let f := centralSkewPoly σ F_poly
  refine ⟨fun hz ↦ ?_, fun hz a _ ↦ (Subalgebra.mem_center_iff.mp hz a).symm⟩
  have hL : ∀ α : L, baseHom f α * z = z * baseHom f α :=
    fun α ↦ (hz (baseHom f α) (baseHom_mem_sheekeyCode_zero F_poly k ρ α)).symm
  have hX : gen f * z = z * gen f := (hz (gen f) (gen_mem_sheekeyCode F_poly hsk 0 ρ)).symm
  rw [Subalgebra.mem_center_iff]; intro y; obtain ⟨p, rfl⟩ := quotMk_surjective f y
  induction p using induction_on_mul with
  | C α => exact quotMk_C f α ▸ hL α
  | X => exact quotMk_X f ▸ hX
  | add p q hp hq => rw [map_add, mul_add, add_mul, hp, hq]
  | mul p q hp hq => rw [map_mul, mul_assoc, hq, ← mul_assoc, hp, mul_assoc]

end SheekeyZeroIdealisers

/-! ### 2. Case `η ≠ 0`: fixed-point subring, left idealiser, centraliser, and dual norm -/

section SheekeyNeZeroIdealisers

/-- Fixed-point subring `{c : L | ρ c = c}` of a ring automorphism `ρ : L ≃+* L`. -/
@[expose] def fixPointsSubring {L : Type*} [Field L] (ρ : L ≃+* L) : Subring L where
  carrier := { c : L | ρ c = c }
  zero_mem' := map_zero ρ
  one_mem' := map_one ρ
  add_mem' ha hb := by simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢; rw [ha, hb]
  neg_mem' ha := by simp only [Set.mem_ofPred_eq, map_neg] at ha ⊢; rw [ha]
  mul_mem' ha hb := by simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢; rw [ha, hb]

@[simp]
theorem mem_fixPointsSubring_iff {L : Type*} [Field L] (ρ : L ≃+* L) (c : L) :
    c ∈ fixPointsSubring ρ ↔ ρ c = c := Iff.rfl

/-- `1 + baseHom _ η * gen _ ^ (s * k)` belongs to `sheekeyCode σ F_poly k η ρ`. -/
theorem one_add_eta_gen_pow_mem_sheekeyCode {F L : Type*} [Field F] [Field L] [Algebra F L]
    {σ : L ≃ₐ[F] L} (F_poly : Polynomial F) {k : ℕ} (_hsk : 0 < F_poly.natDegree * k)
    (η : L) (ρ : L ≃+* L) :
    (1 : SkewQuotRing σ F_poly) + baseHom (centralSkewPoly σ F_poly) η *
        gen (centralSkewPoly σ F_poly) ^ (F_poly.natDegree * k) ∈
      sheekeyCode σ F_poly k η ρ := by
  rw [mem_sheekeyCode_def]; refine ⟨fun i ↦ if i = 0 then 1 else 0, ?_⟩
  have hsum : ∑ i ∈ Finset.Ico 1 (F_poly.natDegree * k),
      C (if i = 0 then (1 : L) else 0) * (X : SkewRing σ) ^ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ by have := (Finset.mem_Ico.mp hi).1; omega,
        map_zero, zero_mul]
  simp only [↓reduceIte, hsum, map_one, mul_one, add_zero, map_add, map_mul, map_pow,
    quotMk_C, quotMk_X]

private lemma sheekeyCode_ne_zero_cancel_tail {F L : Type*} [Field F] [Field L] [Algebra F L]
    [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F}
    (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0)
    {k : ℕ} (hk0 : 0 < k) (hk_half : k ≤ Module.finrank F L / 2)
    (hsk : 1 < F_poly.natDegree * k) (η : L) (ρ : L ≃+* L) (u : SkewQuotRing σ F_poly)
    (hu : ∀ a ∈ sheekeyCode σ F_poly k η ρ, u * a ∈ sheekeyCode σ F_poly k η ρ) :
    let f := centralSkewPoly σ F_poly; let n := Module.finrank F L; let s := F_poly.natDegree
    let c_neg := -algebraMap F L (F_poly.coeff 0) * quotCoeff hσ hF_monic u (n * s - 1)
    let u_gen := (isUnit_gen_skewQuotRing σ hF0).unit
    let v := u - baseHom f c_neg * ↑u_gen⁻¹
    (∀ i, s * k ≤ i → quotCoeff hσ hF_monic v i = 0) ∧
      u = baseHom f c_neg * ↑u_gen⁻¹ +
        ∑ i ∈ Finset.range (s * k), baseHom f (quotCoeff hσ hF_monic v i) * gen f ^ i := by
  classical
  let f := centralSkewPoly σ F_poly; let n := Module.finrank F L; let s := F_poly.natDegree
  have hn : 0 < n := Module.finrank_pos; have hs0 : 0 < s := pos_natDeg hF_monic hF_irred
  have hns : 0 < n * s := Nat.mul_pos hn hs0; have hk_lt : k < n := by omega
  have hsk_le : s * k ≤ n * s := by rw [mul_comm s k]; exact Nat.mul_le_mul_right s hk_lt.le
  let c_neg := -algebraMap F L (F_poly.coeff 0) * quotCoeff hσ hF_monic u (n * s - 1)
  let u_gen := (isUnit_gen_skewQuotRing σ hF0).unit
  let v := u - baseHom f c_neg * ↑u_gen⁻¹
  have hu_gen := (mem_sheekeyCode_iff hσ hF_monic hF_irred hk0 hk_lt η ρ (u * gen f)).mp
    (hu (gen f) (gen_mem_sheekeyCode F_poly hsk η ρ))
  have htail : ∀ i, s * k ≤ i → quotCoeff hσ hF_monic v i = 0 := fun i hisk ↦ by
    by_cases hi_lt : i < n * s
    · rw [quotCoeff_sub_loc, quotCoeff_baseHom_mul_inv_gen hσ hF_monic hF_irred hF0 c_neg hi_lt]
      have hF0L : algebraMap F L (F_poly.coeff 0) ≠ 0 := (map_ne_zero _).mpr hF0
      rcases eq_or_lt_of_le (Nat.le_pred_of_lt hi_lt) with rfl | hi_lt1
      · have hns1 : (n * s).pred + 1 = n * s := Nat.succ_pred_eq_of_pos hns
        have hdiv : Module.finrank F L ∣ (n * s).pred + 1 := ⟨s, hns1⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdiv h),
          show ((n * s).pred + 1) / Module.finrank F L = F_poly.natDegree by
            rw [hns1]; exact Nat.mul_div_right s hn,
          hF_monic.coeff_natDegree, mul_one, map_neg, map_inv₀]
        change quotCoeff hσ hF_monic u (n * s - 1) - c_neg * -(algebraMap F L (F_poly.coeff 0))⁻¹ =
          0
        dsimp only [c_neg]; field_simp [hF0L]; ring
      · have hi_lt_pred : i < n * s - 1 := hi_lt1
        have hi1_lt : i + 1 < n * s := Nat.add_lt_of_lt_sub hi_lt_pred
        have hzero := hu_gen.2 (i + 1) (lt_of_le_of_lt hisk (Nat.lt_succ_self i))
        rw [quotCoeff_mul_gen_of_lt hσ hF_monic hF_irred u hi1_lt] at hzero
        rw [sub_eq_zero.mp hzero]; split_ifs with hdvd
        · simp only [c_neg, map_neg, map_mul, map_inv₀]; field_simp [hF0L]; ring
        · exact sub_self 0
    · exact quotCoeff_eq_zero_of_le hσ hF_monic hF_irred v (not_lt.mp hi_lt)
  refine ⟨htail, ?_⟩
  have hzero : ∑ i ∈ Finset.Ico (s * k) (n * s),
      baseHom f (quotCoeff hσ hF_monic v i) * gen f ^ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [htail i (Finset.mem_Ico.mp hi).1, map_zero, zero_mul]
  have hv_eq : v =
      ∑ i ∈ Finset.range (s * k), baseHom f (quotCoeff hσ hF_monic v i) * gen f ^ i := by
    conv_lhs => rw [eq_sum_baseHom_mul_gen_pow hσ hF_monic hF_irred v,
      ← Finset.sum_range_add_sum_Ico _ hsk_le, hzero, add_zero]
  exact eq_add_of_sub_eq' hv_eq

/-- `fixPointsSubring ρ` is a field. -/
theorem isField_fixPointsSubring {L : Type*} [Field L] (ρ : L ≃+* L) :
    IsField (fixPointsSubring ρ) where
  exists_pair_ne := ⟨1, 0, one_ne_zero⟩
  mul_comm a b := Subtype.ext (mul_comm a.1 b.1)
  mul_inv_cancel {a} ha := ⟨⟨a.1⁻¹, show ρ a.1⁻¹ = a.1⁻¹ by
    rw [map_inv₀, show ρ a.1 = a.1 from a.2]⟩,
    Subtype.ext (mul_inv_cancel₀ (Subtype.coe_ne_coe.mpr ha))⟩

private lemma norm_subfield_top {F L : Type*} [Field F] [Field L] [Algebra F L] [Finite L]
    (K : Subfield F) (hK : ∀ c : F, c ∈ K) (x : L) (y : F) :
    let _ : Algebra K L := Algebra.compHom L K.subtype
    (Algebra.norm K x).1 = Algebra.norm F x ∧ (Algebra.norm K y).1 = y := by
  let _ : Algebra K L := Algebra.compHom L K.subtype
  let _ := Fintype.ofFinite L
  have _ : Finite F := Finite.of_injective (algebraMap F L) (algebraMap F L).injective
  let _ := Fintype.ofFinite F
  have hfinK : Module.finrank K F = 1 := by
    let eKF : K ≃ₗ[K] F := LinearEquiv.ofBijective (Algebra.ofId K F).toLinearMap
      ⟨(algebraMap K F).injective, fun c ↦ ⟨⟨c, hK c⟩, rfl⟩⟩
    exact eKF.finrank_eq.symm.trans (Module.finrank_self K)
  have hx : (Algebra.norm K x).1 = Algebra.norm F x := by
    have h := @Algebra.norm_norm K F _ _ _ _ L _ _ _ ⟨fun c a b ↦ smul_assoc c.1 a b⟩ _ x
    have hy' : (Algebra.norm K (Algebra.norm F x)).1 = Algebra.norm F x := by
      conv_lhs =>
        rw [show Algebra.norm F x = algebraMap K F ⟨Algebra.norm F x, hK _⟩ from rfl,
          Algebra.norm_algebraMap, hfinK, pow_one]
    exact (congrArg Subtype.val h).symm.trans hy'
  have hy : (Algebra.norm K y).1 = y := by
    conv_lhs =>
      rw [show y = algebraMap K F ⟨y, hK y⟩ from rfl, Algebra.norm_algebraMap, hfinK, pow_one]
  exact ⟨hx, hy⟩

private lemma leftIdealiser_sheekeyCode_ne_zero_k2_aux {F L : Type*} [Field F] [Field L]
    [Algebra F L] [Finite L] {p : ℕ} [Fact p.Prime] [CharP F p] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0) {k : ℕ} (hk1 : 1 ≤ k)
    (hk_half : k ≤ Module.finrank F L / 2) (hsk2 : F_poly.natDegree * k = 2) {η : L}
    (hη : η ≠ 0) (ρ : L ≃+* L)
    (hnorm : let K := fixSubfield F ρ; let _ : Algebra K L := Algebra.compHom L K.subtype
      Algebra.norm K η * Algebra.norm K ((-1 : F) ^ (F_poly.natDegree * k *
        (Module.finrank F L - 1)) * F_poly.coeff 0 ^ k) ≠ 1)
    {u : SkewQuotRing σ F_poly}
    (hu : ∀ a ∈ sheekeyCode σ F_poly k η ρ, u * a ∈ sheekeyCode σ F_poly k η ρ)
    {c_neg v₀ v₁ : L}
    (hu_eq : u = baseHom (centralSkewPoly σ F_poly) c_neg *
        (↑(isUnit_gen_skewQuotRing σ hF0).unit⁻¹ : SkewQuotRing σ F_poly) +
      baseHom (centralSkewPoly σ F_poly) v₀ +
      baseHom (centralSkewPoly σ F_poly) v₁ * gen (centralSkewPoly σ F_poly)) :
    c_neg = 0 ∧ v₁ = 0 := by
  let _ := Fintype.ofFinite L
  have _ : Finite F := Finite.of_injective (algebraMap F L) (algebraMap F L).injective
  let _ := Fintype.ofFinite F
  let f := centralSkewPoly σ F_poly; let n := Module.finrank F L; let s := F_poly.natDegree
  let u_gen := (isUnit_gen_skewQuotRing σ hF0).unit
  have hu_spec : u_gen.1 = gen f := (isUnit_gen_skewQuotRing σ hF0).unit_spec
  have hinv_mul : (↑u_gen⁻¹ : SkewQuotRing σ F_poly) * gen f = 1 := by
    rw [← hu_spec, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hn : 0 < n := Module.finrank_pos; have hs0 : 0 < s := pos_natDeg hF_monic hF_irred
  have hk0 : 0 < k := hk1; have hk_lt : k < n := by omega
  have h4_le : 4 ≤ n * s := by
    calc 4 = 2 * 2 := by norm_num
      _ = s * (2 * k) := by rw [← hsk2]; ring
      _ ≤ s * n := Nat.mul_le_mul_left s (by omega)
      _ = n * s := mul_comm s n
  have hrel : ∀ α : L, v₁ * σ α = η * ρ (c_neg * σ.symm α) := fun α ↦ by
    have hmem : baseHom f α * gen f ^ 1 ∈ sheekeyCode σ F_poly k η ρ :=
      baseHom_mul_gen_pow_mem_sheekeyCode F_poly le_rfl (by omega) α η ρ
    rw [pow_one] at hmem
    have hup := (mem_sheekeyCode_iff hσ hF_monic hF_irred hk0 hk_lt η ρ
      (u * (baseHom f α * gen f))).mp (hu _ hmem)
    have hprod : u * (baseHom f α * gen f) = (baseHom f (c_neg * σ.symm α) * gen f ^ 0 +
        baseHom f (v₀ * α) * gen f ^ 1) + baseHom f (v₁ * σ α) * gen f ^ 2 := by
      rw [hu_eq, add_mul, add_mul, pow_zero, mul_one, pow_one]
      have h1 : (baseHom f c_neg * ↑u_gen⁻¹) * (baseHom f α * gen f) =
          baseHom f (c_neg * σ.symm α) := by
        rw [mul_assoc (baseHom f c_neg), ← mul_assoc (↑u_gen⁻¹ : SkewQuotRing σ F_poly),
          inv_gen_mul_baseHom hF0 α, mul_assoc (baseHom f (σ.symm α)), hinv_mul, mul_one,
          ← map_mul]
      have h2 : baseHom f v₀ * (baseHom f α * gen f) = baseHom f (v₀ * α) * gen f := by
        rw [← mul_assoc, ← map_mul]
      have h3 : (baseHom f v₁ * gen f) * (baseHom f α * gen f) =
          baseHom f (v₁ * σ α) * gen f ^ 2 := by
        simpa only [pow_one, one_add_one_eq_two] using baseHom_mul_gen_pow_mul σ f v₁ α 1 1
      rw [h1, h2, h3]
    have hcoeff_prod (i : ℕ) (hi : i < n * s) :
        quotCoeff hσ hF_monic (u * (baseHom f α * gen f)) i =
          (if i = 0 then c_neg * σ.symm α else 0) + (if i = 1 then v₀ * α else 0) +
            if i = 2 then v₁ * σ α else 0 := by
      rw [hprod, ← quotCoeff_hom_apply, map_add, map_add, quotCoeff_hom_apply,
        quotCoeff_hom_apply, quotCoeff_hom_apply,
        quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ (by change 0 < n * s; omega),
        quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ (by change 1 < n * s; omega),
        quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ (by change 2 < n * s; omega)]
    have hc0 : quotCoeff hσ hF_monic (u * (baseHom f α * gen f)) 0 = c_neg * σ.symm α := by
      rw [hcoeff_prod 0 (by omega)]; simp
    have hc2 : quotCoeff hσ hF_monic (u * (baseHom f α * gen f)) 2 = v₁ * σ α := by
      rw [hcoeff_prod 2 (by omega)]; simp
    have hup1 := hup.1
    change quotCoeff hσ hF_monic (u * (baseHom f α * gen f)) (s * k) =
      η * ρ (quotCoeff hσ hF_monic (u * (baseHom f α * gen f)) 0) at hup1
    rw [hsk2, hc0, hc2] at hup1
    exact hup1
  have hc_zero : c_neg = 0 := by
    by_contra hc_ne
    have _ : CharP L p :=
      (RingHom.charP_iff (algebraMap F L) (RingHom.injective _) p).mp inferInstance
    let _ : Algebra (ZMod p) L := _root_.ZMod.algebra L p
    let f₁ := zmodAlgEquivOfPow (p := p) σ.toRingEquiv
    let f₂ := zmodAlgEquivOfPow (p := p) (σ.symm.toRingEquiv.trans ρ)
    have hf12 : f₁ = f₂ := by
      by_contra hne
      have hli : LinearIndependent L ![f₁.toLinearMap, f₂.toLinearMap] := by
        have hcomp := (linearIndependent_algHom_toLinearMap (ZMod p) L L).comp
          ![(f₁ : L →ₐ[ZMod p] L), (f₂ : L →ₐ[ZMod p] L)]
          (fun i j hij ↦ by
            fin_cases i <;> fin_cases j
            · rfl
            · have hfn : (f₁ : L →ₐ[ZMod p] L) = (f₂ : L →ₐ[ZMod p] L) := by simpa using hij
              exact absurd (AlgEquiv.ext fun x ↦ AlgHom.congr_fun hfn x) hne
            · have hfn : (f₂ : L →ₐ[ZMod p] L) = (f₁ : L →ₐ[ZMod p] L) := by simpa using hij
              exact absurd (AlgEquiv.ext fun x ↦ AlgHom.congr_fun hfn x).symm hne
            · rfl)
        have hli_eq : (AlgHom.toLinearMap ∘ ![(f₁ : L →ₐ[ZMod p] L), (f₂ : L →ₐ[ZMod p] L)]) =
            ![f₁.toLinearMap, f₂.toLinearMap] := by
          ext i x; fin_cases i <;> rfl
        rw [← hli_eq]; exact hcomp
      have hzero : v₁ • f₁.toLinearMap + (-(η * ρ c_neg)) • f₂.toLinearMap = 0 := by
        ext α; simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
          smul_eq_mul]
        have := hrel α
        change v₁ * σ α + -(η * ρ c_neg) * ρ (σ.symm α) = 0; rw [this, map_mul]; ring
      have h2 := ((LinearIndependent.pair_iff).mp hli v₁ (-(η * ρ c_neg)) hzero).2
      exact absurd (neg_eq_zero.mp h2) (mul_ne_zero hη ((map_ne_zero ρ).mpr hc_ne))
    have hρ_sq : ∀ α : L, ρ α = σ (σ α) := fun α ↦ by
      have := congrArg (fun g : L ≃ₐ[ZMod p] L ↦ g (σ α)) hf12
      simpa [f₁, f₂] using this.symm
    have hv1_eq : v₁ = η * ρ c_neg := by
      simpa [map_one, mul_one] using hrel 1
    let a_elt := (1 : SkewQuotRing σ F_poly) + baseHom f η * gen f ^ (s * k)
    have ha_mem : a_elt ∈ sheekeyCode σ F_poly k η ρ :=
      one_add_eta_gen_pow_mem_sheekeyCode F_poly (by omega) η ρ
    have hw := (mem_sheekeyCode_iff hσ hF_monic hF_irred hk0 hk_lt η ρ (u * a_elt)).mp
      (hu a_elt ha_mem)
    have hw_last := hw.2 (n * s - 1) (by omega)
    have hprod_w : u * a_elt = (((baseHom f c_neg * ↑u_gen⁻¹ + baseHom f v₀) +
        baseHom f (c_neg * σ.symm η + v₁) * gen f) +
        baseHom f (v₀ * η) * gen f ^ 2) + baseHom f (v₁ * σ η) * gen f ^ 3 := by
      have ha_elt2 : a_elt = 1 + baseHom f η * gen f ^ 2 := by dsimp [a_elt]; rw [hsk2]
      have h1 : (baseHom f c_neg * ↑u_gen⁻¹) * (baseHom f η * gen f ^ 2) =
          baseHom f (c_neg * σ.symm η) * gen f := by
        rw [mul_assoc (baseHom f c_neg), ← mul_assoc (↑u_gen⁻¹ : SkewQuotRing σ F_poly),
          inv_gen_mul_baseHom hF0 η, mul_assoc (baseHom f (σ.symm η)),
          show (↑u_gen⁻¹ : SkewQuotRing σ F_poly) * gen f ^ 2 = gen f from by
            rw [sq, ← mul_assoc, hinv_mul, one_mul], ← mul_assoc, ← map_mul]
      have h2 : (baseHom f v₁ * gen f) * (baseHom f η * gen f ^ 2) =
          baseHom f (v₁ * σ η) * gen f ^ 3 := by
        simpa only [pow_one] using baseHom_mul_gen_pow_mul σ f v₁ η 1 2
      have h3 : baseHom f (c_neg * σ.symm η + v₁) * gen f =
          baseHom f (c_neg * σ.symm η) * gen f + baseHom f v₁ * gen f := by
        rw [map_add, add_mul]
      rw [h3, hu_eq, ha_elt2]; simp only [mul_add, mul_one, add_mul]; rw [h1, h2]
      rw [← mul_assoc (baseHom f v₀), ← map_mul]; abel
    have hv0_gen : baseHom f v₀ = baseHom f v₀ * gen f ^ 0 := by rw [pow_zero, mul_one]
    have hv1_gen : baseHom f (c_neg * σ.symm η + v₁) * gen f =
        baseHom f (c_neg * σ.symm η + v₁) * gen f ^ 1 := by rw [pow_one]
    rw [hprod_w, ← quotCoeff_hom_apply, map_add, map_add, map_add, map_add,
      quotCoeff_hom_apply, quotCoeff_hom_apply, quotCoeff_hom_apply, quotCoeff_hom_apply,
      quotCoeff_hom_apply,
      quotCoeff_baseHom_mul_inv_gen hσ hF_monic hF_irred hF0 c_neg
        (by change n * s - 1 < n * s; omega),
      hv0_gen, quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred v₀ (by change 0 < n * s; omega),
      hv1_gen, quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ (by change 1 < n * s; omega),
      quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ (by change 2 < n * s; omega),
      quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ (by change 3 < n * s; omega)] at hw_last
    have hns : 1 ≤ n * s := by omega
    have hdiv_ns : Module.finrank F L ∣ (n * s - 1 + 1) :=
      ⟨s, by rw [Nat.sub_add_cancel hns]⟩
    have hdiv_eq : (n * s - 1 + 1) / Module.finrank F L = s := by
      rw [Nat.sub_add_cancel hns]; exact Nat.mul_div_right s hn
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdiv_ns h), hdiv_eq, hF_monic.coeff_natDegree,
      mul_one, map_neg, map_inv₀] at hw_last
    simp only [show n * s - 1 ≠ 0 by omega, show n * s - 1 ≠ 1 by omega,
      show n * s - 1 ≠ 2 by omega, ↓reduceIte, add_zero] at hw_last
    by_cases hns4 : n * s = 4
    · rw [hns4, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)] at hw_last
      have hF0L : algebraMap F L (F_poly.coeff 0) ≠ 0 := (map_ne_zero _).mpr hF0
      have hc_rel : c_neg = algebraMap F L (F_poly.coeff 0) * (v₁ * σ η) := by
        have h := eq_neg_of_add_eq_zero_left hw_last
        have h' := congrArg (algebraMap F L (F_poly.coeff 0) * ·) h
        field_simp [hF0L] at h' ⊢; simpa [mul_neg] using h'
      rw [hv1_eq, hρ_sq] at hc_rel
      have hK_top : ∀ c : F, c ∈ fixSubfield F ρ := fun c ↦ by
        rw [mem_fixSubfield_iff, hρ_sq, σ.commutes, σ.commutes]
      have hord : orderOf σ = n := by
        have h1 := Nat.card_zpowers σ; rw [hσ] at h1
        have h2 : Nat.card (L ≃ₐ[F] L) = orderOf σ := by
          simpa [Nat.card_univ, Subgroup.coe_top] using h1
        rw [IsGalois.card_aut_eq_finrank F L] at h2; exact h2.symm
      have hpow_n : σ ^ n = 1 := hord ▸ pow_orderOf_eq_one σ
      have hσ_cyc : Function.Bijective (fun i : Fin n ↦ σ ^ (i : ℕ)) :=
        (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ hab ↦ by
          ext; exact pow_injOn_Iio_orderOf (hord.symm ▸ ha) (hord.symm ▸ hb) hab,
          by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank F L]⟩
      have hnorm_prod : algebraMap F L (Algebra.norm F η) = ∏ i : Fin n, (σ ^ (i : ℕ)) η := by
        rw [Algebra.norm_eq_prod_automorphisms]
        exact (Fintype.prod_equiv (Equiv.ofBijective _ hσ_cyc) _ _ fun _ ↦ rfl).symm
      have hnorm_eq1 : algebraMap F L (Algebra.norm F η * F_poly.coeff 0 ^ k) = 1 := by
        have hsk2' : s * k = 2 := hsk2
        by_cases hs1 : s = 1
        · have hn4 : n = 4 := by rw [hs1, mul_one] at hns4; exact hns4
          have hk2 : k = 2 := by rw [hs1, one_mul] at hsk2'; exact hsk2'
          subst hk2
          have hσ2 : σ (σ c_neg) = algebraMap F L (F_poly.coeff 0) *
              (σ (σ η) * σ (σ (σ η)) * c_neg) := by
            have h1 := congrArg (fun x ↦ σ (σ x)) hc_rel
            simp only [map_mul, AlgEquiv.commutes] at h1
            have h4c : σ (σ (σ (σ c_neg))) = c_neg := by
              have := congrArg (fun g : L ≃ₐ[F] L ↦ g c_neg) hpow_n
              simpa [hn4, pow_succ, AlgEquiv.mul_apply] using this
            rw [h4c] at h1; exact h1.trans (by ring)
          have hprod4 : algebraMap F L (Algebra.norm F η) =
              η * σ η * σ (σ η) * σ (σ (σ η)) := by
            rw [hnorm_prod, Fintype.prod_equiv (finCongr hn4)
              (fun i : Fin n ↦ (σ ^ (i : ℕ)) η) (fun i : Fin 4 ↦ (σ ^ (i : ℕ)) η)
              (fun i ↦ by simp)]
            have h4 := Fin.prod_univ_four (fun i : Fin 4 ↦ (σ ^ (i : ℕ)) η)
            simp only [Fin.val_zero, pow_zero, AlgEquiv.one_apply, Fin.val_one,
              Fin.val_two, AlgEquiv.mul_apply, show (3 : Fin 4).1 = 3 by rfl,
              show (3 : ℕ) = 2 + 1 by rfl, pow_succ] at h4
            simpa [mul_assoc] using h4
          have hc_eq : c_neg = algebraMap F L (Algebra.norm F η * F_poly.coeff 0 ^ 2) * c_neg := by
            conv_lhs => rw [hc_rel, hσ2]
            rw [map_mul, map_pow, hprod4]; ring
          exact mul_right_cancel₀ hc_ne (hc_eq.symm.trans (one_mul c_neg).symm)
        · have hs_le : s ≤ 2 := Nat.le_of_dvd (by decide) ⟨k, hsk2'.symm⟩
          have hs2 : s = 2 := by omega
          have hk1' : k = 1 := by rw [hs2] at hsk2'; omega
          have hn2 : n = 2 := by rw [hs2] at hns4; omega
          subst hk1'
          have h2c : σ (σ c_neg) = c_neg := by
            have := congrArg (fun g : L ≃ₐ[F] L ↦ g c_neg) hpow_n
            simpa [hn2, sq, AlgEquiv.mul_apply] using this
          have hprod2 : algebraMap F L (Algebra.norm F η) = η * σ η := by
            rw [hnorm_prod, Fintype.prod_equiv (finCongr hn2)
              (fun i : Fin n ↦ (σ ^ (i : ℕ)) η) (fun i : Fin 2 ↦ (σ ^ (i : ℕ)) η)
              (fun i ↦ by simp)]
            simp [Fin.prod_univ_two]
          have hc_eq : c_neg = algebraMap F L (Algebra.norm F η * F_poly.coeff 0 ^ 1) * c_neg := by
            conv_lhs => rw [hc_rel, h2c]
            rw [map_mul, pow_one, hprod2]; ring
          exact mul_right_cancel₀ hc_ne (hc_eq.symm.trans (one_mul c_neg).symm)
      let K := fixSubfield F ρ; let _ : Algebra K L := Algebra.compHom L K.subtype
      obtain ⟨hnorm_trans, hnorm_rhs_val⟩ :=
        norm_subfield_top K hK_top η (F_poly.coeff 0 ^ k)
      have heven : Even (s * k * (n - 1)) := by rw [hsk2]; exact ⟨n - 1, by ring⟩
      have hnorm_rhs : (Algebra.norm K ((-1 : F) ^ (s * k * (n - 1)) * F_poly.coeff 0 ^ k)).1 =
          F_poly.coeff 0 ^ k := by
        rw [heven.neg_one_pow, one_mul]; exact hnorm_rhs_val
      exact hnorm (Subtype.ext (by
        change (Algebra.norm K η).1 * (Algebra.norm K _).1 = (1 : F)
        rw [hnorm_trans, hnorm_rhs]
        exact (algebraMap F L).injective (hnorm_eq1.trans (map_one _).symm)))
    · rw [ite_eq_right_iff.mpr (by omega), add_zero] at hw_last
      have hF0L : algebraMap F L (F_poly.coeff 0) ≠ 0 := (map_ne_zero _).mpr hF0
      exact hc_ne (mul_right_cancel₀ (neg_ne_zero.mpr (inv_ne_zero hF0L)) (by simpa using hw_last))
  refine ⟨hc_zero, ?_⟩
  have h1 := hrel 1; rw [hc_zero, zero_mul, map_zero, mul_zero, map_one, mul_one] at h1
  exact h1

/-- For `η ≠ 0`, `1 ≤ k ≤ n / 2`, `1 < s * k`, and the MRD norm condition, the left idealiser
of `sheekeyCode σ F_poly k η ρ` inside `SkewQuotRing σ F_poly` is the image of
`fixPointsSubring ρ`. -/
theorem leftIdealiser_sheekeyCode_ne_zero {F L : Type*} [Field F] [Field L] [Algebra F L]
    [Finite L] {p : ℕ} [Fact p.Prime] [CharP F p] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0) {k : ℕ} (hk1 : 1 ≤ k)
    (hk_half : k ≤ Module.finrank F L / 2) (hsk : 1 < F_poly.natDegree * k) {η : L}
    (hη : η ≠ 0) (ρ : L ≃+* L)
    (hnorm : let K := fixSubfield F ρ; let _ : Algebra K L := Algebra.compHom L K.subtype
      Algebra.norm K η * Algebra.norm K ((-1 : F) ^ (F_poly.natDegree * k *
        (Module.finrank F L - 1)) * F_poly.coeff 0 ^ k) ≠ 1)
    (u : SkewQuotRing σ F_poly) :
    (∀ a ∈ sheekeyCode σ F_poly k η ρ, u * a ∈ sheekeyCode σ F_poly k η ρ) ↔
      ∃ c ∈ fixPointsSubring ρ, u = baseHom (centralSkewPoly σ F_poly) c := by
  let f := centralSkewPoly σ F_poly; let n := Module.finrank F L; let s := F_poly.natDegree
  have hs0 : 0 < s := pos_natDeg hF_monic hF_irred
  have hk0 : 0 < k := hk1; have hk_lt : k < n := by change k < Module.finrank F L; omega
  have hsk' : 1 < s * k := hsk
  have h2sk : 2 * (s * k) ≤ n * s := by
    calc 2 * (s * k) = s * (2 * k) := by ring
      _ ≤ s * n := Nat.mul_le_mul_left s (by omega)
      _ = n * s := mul_comm s n
  have hns_pos : 0 < Module.finrank F L * F_poly.natDegree := by change 0 < n * s; nlinarith
  have h1_lt_ns : 1 < Module.finrank F L * F_poly.natDegree := by change 1 < n * s; nlinarith
  have hsk_lt : F_poly.natDegree * k < Module.finrank F L * F_poly.natDegree := by
    change s * k < n * s; nlinarith
  refine ⟨fun hu ↦ ?_, ?_⟩
  · obtain ⟨_, hu_eq⟩ := sheekeyCode_ne_zero_cancel_tail hσ hF_monic hF_irred hF0 hk1 hk_half
      hsk η ρ u hu
    let c_neg := -algebraMap F L (F_poly.coeff 0) * quotCoeff hσ hF_monic u (n * s - 1)
    let u_gen := (isUnit_gen_skewQuotRing σ hF0).unit
    let v := u - baseHom f c_neg * ↑u_gen⁻¹
    have hu_spec : u_gen.1 = gen f := (isUnit_gen_skewQuotRing σ hF0).unit_spec
    have hinv_mul : (↑u_gen⁻¹ : SkewQuotRing σ F_poly) * gen f = 1 := by
      rw [← hu_spec, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hc_and_tail : c_neg = 0 ∧ ∀ i, 1 ≤ i → i < s * k → quotCoeff hσ hF_monic v i = 0 := by
      by_cases hsk3 : 3 ≤ s * k
      · have hvi : ∀ i, 1 ≤ i → i < s * k → quotCoeff hσ hF_monic v i = 0 := fun i hi1 hisk ↦ by
          have hmem : baseHom f 1 * gen f ^ (s * k - 1) ∈ sheekeyCode σ F_poly k η ρ :=
            baseHom_mul_gen_pow_mem_sheekeyCode F_poly (by omega) (Nat.sub_lt (by omega) one_pos)
              1 η ρ
          have hup := (mem_sheekeyCode_iff hσ hF_monic hF_irred hk0 hk_lt η ρ
            (u * (baseHom f 1 * gen f ^ (s * k - 1)))).mp (hu _ hmem)
          have hinv_pow : (baseHom f c_neg * ↑u_gen⁻¹) * (baseHom f 1 * gen f ^ (s * k - 1)) =
              baseHom f c_neg * gen f ^ (s * k - 2) := by
            rw [map_one, one_mul, show s * k - 1 = 1 + (s * k - 2) by omega, pow_add, pow_one,
              mul_assoc (baseHom f c_neg), ← mul_assoc (↑u_gen⁻¹ : SkewQuotRing σ F_poly),
              hinv_mul, one_mul]
          have hprod : u * (baseHom f 1 * gen f ^ (s * k - 1)) =
              baseHom f c_neg * gen f ^ (s * k - 2) + ∑ t ∈ Finset.range (s * k),
                baseHom f (quotCoeff hσ hF_monic v t) * gen f ^ (t + (s * k - 1)) := by
            conv_lhs => rw [hu_eq, add_mul, hinv_pow, Finset.sum_mul]
            congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by
              rw [baseHom_mul_gen_pow_mul, map_one, mul_one]
          have hzero_r : quotCoeff hσ hF_monic (u * (baseHom f 1 * gen f ^ (s * k - 1)))
              (i + (s * k - 1)) = 0 := by
            by_cases hi1_eq : i = 1
            · subst hi1_eq
              have h0_zero : quotCoeff hσ hF_monic (u * (baseHom f 1 * gen f ^ (s * k - 1))) 0 =
                  0 := by
                rw [hprod, ← quotCoeff_hom_apply, map_add, quotCoeff_hom_apply, quotCoeff_hom_apply,
                  quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _
                    (by change s * k - 2 < n * s; omega),
                  ite_eq_right_iff.mpr (by omega), zero_add, quotCoeff_sum_loc]
                exact Finset.sum_eq_zero fun t ht ↦ by
                  have htsum_lt : t + (s * k - 1) < n * s :=
                    (Nat.add_lt_add_of_lt_of_le (Finset.mem_range.mp ht) (Nat.sub_le _ _)).trans_le
                      ((two_mul _).symm.trans_le h2sk)
                  rw [quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ htsum_lt,
                    ite_eq_right_iff.mpr (by omega)]
              have hidx : 1 + (s * k - 1) = F_poly.natDegree * k := by
                change 1 + (s * k - 1) = s * k; omega
              rw [hidx, hup.1, h0_zero, map_zero, mul_zero]
            · have hlt_sk : F_poly.natDegree * k < i + (s * k - 1) := by
                change s * k < i + (s * k - 1); omega
              exact hup.2 _ hlt_sk
          have hisum_lt : i + (s * k - 1) < n * s :=
            (Nat.add_lt_add_of_lt_of_le hisk (Nat.sub_le _ _)).trans_le
              ((two_mul _).symm.trans_le h2sk)
          have heq := congrArg (fun x ↦ quotCoeff hσ hF_monic x (i + (s * k - 1))) hprod
          rw [hzero_r, ← quotCoeff_hom_apply, map_add, quotCoeff_hom_apply, quotCoeff_hom_apply,
            quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _
              (by change s * k - 2 < n * s; omega),
            ite_eq_right_iff.mpr (by omega), zero_add, quotCoeff_sum_loc,
            Finset.sum_eq_single i (fun t ht hti ↦ by
              have htsum_lt : t + (s * k - 1) < n * s :=
                (Nat.add_lt_add_of_lt_of_le (Finset.mem_range.mp ht) (Nat.sub_le _ _)).trans_le
                  ((two_mul _).symm.trans_le h2sk)
              rw [quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ htsum_lt,
                ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hti])
              (fun hm ↦ absurd (Finset.mem_range.mpr hisk) hm),
            quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ hisum_lt,
            ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)] at heq
          exact heq.symm
        have hu_short : u = baseHom f c_neg * ↑u_gen⁻¹ + baseHom f (quotCoeff hσ hF_monic v 0) := by
          conv_lhs => rw [hu_eq, show Finset.range (s * k) = insert 0 (Finset.Ico 1 (s * k)) by
              ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
            Finset.sum_insert (by simp), pow_zero, mul_one,
            Finset.sum_eq_zero fun i hi ↦ by
              rw [hvi i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2, map_zero, zero_mul],
            add_zero]
        have hup_gen := (mem_sheekeyCode_iff hσ hF_monic hF_irred hk0 hk_lt η ρ (u * gen f)).mp
          (hu (gen f) (gen_mem_sheekeyCode F_poly hsk η ρ))
        have hprod_gen : u * gen f = baseHom f c_neg * gen f ^ 0 +
            baseHom f (quotCoeff hσ hF_monic v 0) * gen f ^ 1 := by
          rw [hu_short, add_mul, mul_assoc (baseHom f c_neg), hinv_mul, mul_one, pow_zero, mul_one,
            pow_one]
        have hc0 : quotCoeff hσ hF_monic (u * gen f) 0 = c_neg := by
          rw [hprod_gen, ← quotCoeff_hom_apply, map_add, quotCoeff_hom_apply, quotCoeff_hom_apply,
            quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ hns_pos,
            quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ h1_lt_ns]; simp
        have hc_sk : quotCoeff hσ hF_monic (u * gen f) (s * k) = 0 := by
          rw [hprod_gen, ← quotCoeff_hom_apply, map_add, quotCoeff_hom_apply, quotCoeff_hom_apply,
            quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ hns_pos,
            quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ h1_lt_ns]
          simp [show s * k ≠ 0 by omega, show s * k ≠ 1 by omega]
        have hη0 := hup_gen.1; rw [hc0, hc_sk] at hη0
        have hc0_eq : c_neg = 0 :=
          (map_eq_zero_iff ρ ρ.injective).mp ((mul_eq_zero.mp hη0.symm).resolve_left hη)
        exact ⟨hc0_eq, hvi⟩
      · have hsk2 : s * k = 2 := by omega
        have hu2 : u = (baseHom f c_neg * ↑u_gen⁻¹ + baseHom f (quotCoeff hσ hF_monic v 0)) +
            baseHom f (quotCoeff hσ hF_monic v 1) * gen f := by
          conv_lhs => rw [hu_eq, hsk2, Finset.sum_range_succ, Finset.sum_range_one, pow_zero,
            mul_one, pow_one, ← add_assoc]
        obtain ⟨hc0, hv1⟩ := leftIdealiser_sheekeyCode_ne_zero_k2_aux hσ hF_monic hF_irred hF0 hk1
          hk_half hsk2 hη ρ hnorm hu hu2
        refine ⟨hc0, fun i hi1 hisk ↦ ?_⟩
        rw [hsk2] at hisk
        have hi_eq : i = 1 := by omega
        rw [hi_eq]; exact hv1
    have hu_v0 : u = baseHom f (quotCoeff hσ hF_monic v 0) := by
      have hcn_zero : baseHom f (-(algebraMap F L (F_poly.coeff 0)) *
          quotCoeff hσ hF_monic u (Module.finrank F L * F_poly.natDegree - 1)) * ↑u_gen⁻¹ = 0 := by
        change baseHom f c_neg * ↑u_gen⁻¹ = 0
        rw [hc_and_tail.1, map_zero, zero_mul]
      conv_lhs =>
        rw [hu_eq]
        lhs
        rw [hcn_zero]
      rw [zero_add,
        show Finset.range (F_poly.natDegree * k) = insert 0 (Finset.Ico 1 (F_poly.natDegree * k)) by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
        Finset.sum_insert (by simp), pow_zero, mul_one,
        Finset.sum_eq_zero fun i hi ↦ by
          have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
          have hisk : i < s * k := (Finset.mem_Ico.mp hi).2
          rw [hc_and_tail.2 i hi1 hisk, map_zero, zero_mul],
        add_zero]
    let a_elt := (1 : SkewQuotRing σ F_poly) + baseHom f η * gen f ^ (s * k)
    have ha_mem : a_elt ∈ sheekeyCode σ F_poly k η ρ :=
      one_add_eta_gen_pow_mem_sheekeyCode F_poly (by omega) η ρ
    have hua := (mem_sheekeyCode_iff hσ hF_monic hF_irred hk0 hk_lt η ρ (u * a_elt)).mp
      (hu a_elt ha_mem)
    have hprod_a : u * a_elt = baseHom f (quotCoeff hσ hF_monic v 0) * gen f ^ 0 +
        baseHom f (quotCoeff hσ hF_monic v 0 * η) * gen f ^ (s * k) := by
      rw [hu_v0]; simp only [a_elt, mul_add, mul_one, ← mul_assoc, ← map_mul, pow_zero]
    have h0a : quotCoeff hσ hF_monic (u * a_elt) 0 = quotCoeff hσ hF_monic v 0 := by
      rw [hprod_a, ← quotCoeff_hom_apply, map_add, quotCoeff_hom_apply, quotCoeff_hom_apply,
        quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ hns_pos,
        quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ hsk_lt,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by change (0 : ℕ) ≠ s * k; omega)), add_zero]
    have hska : quotCoeff hσ hF_monic (u * a_elt) (s * k) = quotCoeff hσ hF_monic v 0 * η := by
      rw [hprod_a, ← quotCoeff_hom_apply, map_add, quotCoeff_hom_apply, quotCoeff_hom_apply,
        quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ hns_pos,
        quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ hsk_lt,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by change s * k ≠ 0; omega)),
        ite_eq_left_iff.mpr (fun h ↦ absurd (rfl : s * k = F_poly.natDegree * k) h), zero_add]
    have hfix := hua.1; rw [h0a, hska] at hfix
    refine ⟨quotCoeff hσ hF_monic v 0, ?_, hu_v0⟩
    rw [mem_fixPointsSubring_iff]
    exact mul_left_cancel₀ hη (hfix.symm.trans (mul_comm _ η))
  · rintro ⟨c, hc, rfl⟩ a ha; rw [mem_sheekeyCode_def] at ha ⊢; obtain ⟨w, rfl⟩ := ha
    refine ⟨fun i ↦ c * w i, ?_⟩; rw [← quotMk_C, ← map_mul]; congr 1
    simp only [mul_add, ← mul_assoc, ← C_mul, Finset.mul_sum]
    rw [show ρ (c * w 0) = c * ρ (w 0) by
      rw [map_mul, (mem_fixPointsSubring_iff ρ c).mp hc]]; ring_nf

/-- For `k = 1`, `1 < F_poly.natDegree`, and an MRD shifted code `S * gen⁻¹`, any element
commuting with `S * gen⁻¹` lies in `CenterSubalgebra σ F_poly`. -/
theorem centraliser_sheekeyCode_shift_k_one {F L : Type*} [Field F] [Field L] [Algebra F L]
    [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (hF0 : F_poly.coeff 0 ≠ 0) (hs : 1 < F_poly.natDegree) (η : L) (ρ : L ≃+* L)
    (M_RF : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix (Fin (Module.finrank F L))
        (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))
    (hMRD : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      have _ := finite_skewQuotRing hσ hF_monic
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      have _ : Finite (CenterSubalgebra σ F_poly) := Subtype.finite
      let _ := Fintype.ofFinite (CenterSubalgebra σ F_poly)
      minRankDist (M_RF '' (sheekeyCode σ F_poly 1 η ρ : Set (SkewQuotRing σ F_poly))) =
        Module.finrank F L)
    (z : SkewQuotRing σ F_poly)
    (hz : ∀ b ∈ (sheekeyCode σ F_poly 1 η ρ).map
        (AddMonoidHom.mulRight (↑(isUnit_gen_skewQuotRing σ hF0).unit⁻¹ : SkewQuotRing σ F_poly)),
      z * b = b * z) :
    z ∈ CenterSubalgebra σ F_poly := by
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
  let f := centralSkewPoly σ F_poly; let n := Module.finrank F L; let s := F_poly.natDegree
  have hn : 0 < n := Module.finrank_pos
  let u_gen := (isUnit_gen_skewQuotRing σ hF0).unit
  have hu_spec : u_gen.1 = gen f := (isUnit_gen_skewQuotRing σ hF0).unit_spec
  have hmul_inv : gen f * (↑u_gen⁻¹ : SkewQuotRing σ F_poly) = 1 := by
    rw [← hu_spec, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hinv_mul : (↑u_gen⁻¹ : SkewQuotRing σ F_poly) * gen f = 1 := by
    rw [← hu_spec, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  let S := sheekeyCode σ F_poly 1 η ρ
  let S₁ := S.map (AddMonoidHom.mulRight (↑u_gen⁻¹ : SkewQuotRing σ F_poly))
  have hbase_mem : ∀ α : L, baseHom f α ∈ S₁ := fun α ↦ by
    have hm : baseHom f α * gen f ^ 1 ∈ S :=
      baseHom_mul_gen_pow_mem_sheekeyCode F_poly le_rfl (by omega) α η ρ
    rw [pow_one] at hm
    refine ⟨baseHom f α * gen f, hm, ?_⟩
    change (baseHom f α * gen f) * ↑u_gen⁻¹ = baseHom f α
    rw [mul_assoc, hmul_inv, mul_one]
  have hcommL : ∀ α : L, z * baseHom f α = baseHom f α * z :=
    fun α ↦ hz (baseHom f α) (hbase_mem α)
  have hndvd : ∀ i, ¬ n ∣ i → quotCoeff hσ hF_monic z i = 0 :=
    dvd_finrank_of_comm_baseHom hσ hF_monic hF_irred hcommL
  have hz_sum : z = ∑ r ∈ Finset.range s,
      baseHom f (quotCoeff hσ hF_monic z (n * r)) * gen f ^ (n * r) := by
    conv_lhs => rw [eq_sum_baseHom_mul_gen_pow hσ hF_monic hF_irred z]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n * s)) (fun i ↦ n ∣ i), add_comm,
      Finset.sum_eq_zero (fun i hi ↦ by
        rw [hndvd i (Finset.mem_filter.mp hi).2, map_zero, zero_mul]), zero_add]
    refine Finset.sum_nbij' (fun i ↦ i / n) (fun r ↦ n * r)
      (fun i hi ↦ Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (Finset.mem_range.mp
        (Finset.mem_filter.mp hi).1)))
      (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hr) hn), dvd_mul_right n r⟩)
      (fun i hi ↦ Nat.mul_div_cancel' (Finset.mem_filter.mp hi).2)
      (fun r _ ↦ Nat.mul_div_right r hn)
      (fun i hi ↦ by rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hi).2])
  let z' := ∑ r ∈ Finset.range s,
    baseHom f (σ.symm (quotCoeff hσ hF_monic z (n * r))) * gen f ^ (n * r)
  have hinv_z_gen : (↑u_gen⁻¹ : SkewQuotRing σ F_poly) * z * gen f = z' := by
    conv_lhs => rw [hz_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcen : gen f ^ (n * r) ∈ CenterSubalgebra σ F_poly :=
      gen_pow_mul_finrank_mem_center hσ F_poly r
    have hcomm_u : gen f ^ (n * r) * (↑u_gen⁻¹ : SkewQuotRing σ F_poly) =
        (↑u_gen⁻¹ : SkewQuotRing σ F_poly) * gen f ^ (n * r) :=
      (Subalgebra.mem_center_iff.mp hcen _).symm
    calc (↑u_gen⁻¹ : SkewQuotRing σ F_poly) * (baseHom f (quotCoeff hσ hF_monic z (n * r)) *
          gen f ^ (n * r)) * gen f
        = ((↑u_gen⁻¹ : SkewQuotRing σ F_poly) * baseHom f (quotCoeff hσ hF_monic z (n * r))) *
            gen f ^ (n * r) * gen f := by simp only [mul_assoc]
      _ = (baseHom f (σ.symm (quotCoeff hσ hF_monic z (n * r))) *
            (↑u_gen⁻¹ : SkewQuotRing σ F_poly)) * gen f ^ (n * r) * gen f := by
          rw [inv_gen_mul_baseHom hF0]
      _ = baseHom f (σ.symm (quotCoeff hσ hF_monic z (n * r))) *
            (gen f ^ (n * r) * (↑u_gen⁻¹ : SkewQuotRing σ F_poly)) * gen f := by
          rw [mul_assoc (baseHom f _), ← hcomm_u, ← mul_assoc]
      _ = baseHom f (σ.symm (quotCoeff hσ hF_monic z (n * r))) *
            gen f ^ (n * r) * ((↑u_gen⁻¹ : SkewQuotRing σ F_poly) * gen f) := by
          simp only [mul_assoc]
      _ = baseHom f (σ.symm (quotCoeff hσ hF_monic z (n * r))) * gen f ^ (n * r) := by
          rw [hinv_mul, mul_one]
  let w : SkewQuotRing σ F_poly := 1 + baseHom f η * gen f ^ (s * 1)
  have hw_mem : w ∈ S := one_add_eta_gen_pow_mem_sheekeyCode F_poly (by omega) η ρ
  have hw_eq : z * w = w * z' := by
    have hcomm_w := hz (w * ↑u_gen⁻¹) ⟨w, hw_mem, rfl⟩
    have hmul := congrArg (· * gen f) hcomm_w
    simpa only [mul_assoc, hinv_mul, mul_one] using hmul.trans (by
      rw [mul_assoc w, mul_assoc w (↑u_gen⁻¹ * z) (gen f), hinv_z_gen])
  have hz_eq : z = z' := by
    by_cases hn1 : n = 1
    · have hσ1 : σ = 1 := by
        have hp := galGen_pow_finrank hσ
        change σ ^ n = 1 at hp; rwa [hn1, pow_one] at hp
      have hσ_symm : ∀ x : L, σ.symm x = x := fun x ↦
        (σ.symm_apply_eq).mpr (by rw [hσ1]; rfl)
      dsimp only [z']; conv_lhs => rw [hz_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [hσ_symm]
    · have hn2 : 2 ≤ n := by omega
      by_cases hdvd_s : n ∣ s
      · rcases hdvd_s with ⟨m, hm_eq⟩
        have hcen_s : gen f ^ (n * m) ∈ CenterSubalgebra σ F_poly :=
          gen_pow_mul_finrank_mem_center hσ F_poly m
        have hzw : z * w = w * z := by
          simp only [w, mul_one, one_mul, mul_add, add_mul, hm_eq]
          congr 1; rw [← mul_assoc, hcommL η, mul_assoc, mul_assoc (baseHom f η),
            ← Subalgebra.mem_center_iff.mp hcen_s z, ← mul_assoc]
        have hw_diff : w * (z - z') = 0 := by rw [mul_sub, ← hzw, hw_eq, sub_self]
        have hw_ne0 : w ≠ 0 := fun h0 ↦ by
          have hq := congrArg (fun x ↦ quotCoeff hσ hF_monic x 0) h0
          have hs_lt : s * 1 < Module.finrank F L * F_poly.natDegree := by
            change s * 1 < n * s; nlinarith
          have hns_pos : 0 < Module.finrank F L * F_poly.natDegree := by
            change 0 < n * s; nlinarith
          have h1_rep : (1 : SkewQuotRing σ F_poly) = baseHom f 1 * gen f ^ 0 := by
            simp only [map_one, pow_zero, mul_one]
          rw [← quotCoeff_hom_apply, map_add, quotCoeff_hom_apply, quotCoeff_hom_apply] at hq
          conv_lhs at hq =>
            rw [h1_rep, quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ hns_pos,
              quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ hs_lt]
          simp only [↓reduceIte, show (0 : ℕ) ≠ s * 1 by omega, add_zero] at hq
          have hq0 : quotCoeff hσ hF_monic 0 0 = 0 := by
            rw [← quotCoeff_hom_apply, map_zero]
          exact one_ne_zero (hq.trans hq0)
        have _ := finite_skewQuotRing hσ hF_monic
        have _ : Finite (CenterSubalgebra σ F_poly) := Subtype.finite
        let _ := Fintype.ofFinite (CenterSubalgebra σ F_poly)
        have hMw_rank : (M_RF w).rank = n := by
          have hle := Matrix.rank_le_card_height (M_RF w); rw [Fintype.card_fin] at hle
          have hle_mrd : minRankDist (M_RF '' (sheekeyCode σ F_poly 1 η ρ :
              Set (SkewQuotRing σ F_poly))) ≤ (M_RF w).rank := by
            have hne : M_RF w ≠ 0 := by simpa [map_zero] using M_RF.injective.ne hw_ne0
            have hsub := minRankDist_le_rank_sub (C := M_RF '' (sheekeyCode σ F_poly 1 η ρ :
              Set (SkewQuotRing σ F_poly))) ⟨w, hw_mem, rfl⟩ ⟨0, S.zero_mem, map_zero M_RF⟩ hne
            simpa only [sub_zero] using hsub
          rw [hMRD] at hle_mrd
          exact le_antisymm hle hle_mrd
        have hMw_unit : IsUnit (M_RF w) := by
          rw [← Matrix.mulVec_injective_iff_isUnit,
            show Function.Injective (M_RF w).mulVec ↔ Function.Injective (M_RF w).mulVecLin
              from Iff.rfl,
            ← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
          have hfn := LinearMap.finrank_range_add_finrank_ker (M_RF w).mulVecLin
          rw [show Module.finrank _ (M_RF w).mulVecLin.range = (M_RF w).rank from rfl, hMw_rank,
            Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hfn
          omega
        rcases hMw_unit with ⟨U, hU⟩
        have hMw_zero := congrArg M_RF hw_diff
        rw [map_mul, map_zero, ← hU] at hMw_zero
        have hM_diff : M_RF (z - z') = 0 := by
          simpa [Matrix.mul_assoc] using congrArg (U⁻¹.1 * ·) hMw_zero
        exact sub_eq_zero.mp (M_RF.injective (hM_diff.trans (map_zero M_RF).symm))
      · have hw' : w = 1 + baseHom f η * gen f ^ s := by dsimp [w]; rw [mul_one]
        have hdiff : z - z' = (baseHom f η * gen f ^ s) * z' - z * (baseHom f η * gen f ^ s) := by
          have h : z + z * (baseHom f η * gen f ^ s) = (baseHom f η * gen f ^ s) * z' + z' := by
            calc z + z * (baseHom f η * gen f ^ s) = z * w := by rw [hw', mul_add, mul_one]
              _ = w * z' := hw_eq
              _ = (baseHom f η * gen f ^ s) * z' + z' := by rw [hw', add_mul, one_mul, add_comm]
          exact sub_eq_sub_iff_add_eq_add.mpr h
        have hcoeff_eq : ∀ r ∈ Finset.range s,
            quotCoeff hσ hF_monic z (n * r) = σ.symm (quotCoeff hσ hF_monic z (n * r)) :=
              fun r hr ↦ by
          have hnr_lt : n * r < n * s := Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hr) hn
          have hmod : (n * r) % n ≠ s % n := by
            rw [Nat.mul_mod_right]; exact fun h ↦ hdvd_s (Nat.dvd_of_mod_eq_zero h.symm)
          have hl : quotCoeff hσ hF_monic (z - z') (n * r) =
              quotCoeff hσ hF_monic z (n * r) - σ.symm (quotCoeff hσ hF_monic z (n * r)) := by
            rw [quotCoeff_sub_loc]; congr 1
            dsimp only [z']; rw [quotCoeff_sum_loc, Finset.sum_eq_single r (fun t ht htr ↦ by
                have hnt_lt : n * t < n * s :=
                  Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp ht) hn
                rw [quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ hnt_lt,
                  ite_eq_right_iff.mpr fun h ↦ absurd (Nat.eq_of_mul_eq_mul_left hn h.symm) htr])
                (fun hm ↦ absurd hr hm),
              quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ hnr_lt,
              ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
          have hr1 : quotCoeff hσ hF_monic ((baseHom f η * gen f ^ s) * z') (n * r) = 0 := by
            dsimp only [z']; rw [Finset.mul_sum, quotCoeff_sum_loc]
            exact Finset.sum_eq_zero fun t _ ↦ by
              rw [baseHom_mul_gen_pow_mul]
              exact quotCoeff_baseHom_mul_gen_pow_mod_ne hσ hF_monic hF_irred (s + n * t) _
                (fun h ↦ hmod (by
                  change (n * r) % n = (s + n * t) % n at h
                  rwa [Nat.add_mul_mod_self_left] at h))
          have hr2 : quotCoeff hσ hF_monic (z * (baseHom f η * gen f ^ s)) (n * r) = 0 := by
            conv_lhs => rw [hz_sum, Finset.sum_mul]
            rw [quotCoeff_sum_loc]; exact Finset.sum_eq_zero fun t _ ↦ by
              rw [baseHom_mul_gen_pow_mul]
              exact quotCoeff_baseHom_mul_gen_pow_mod_ne hσ hF_monic hF_irred (n * t + s) _
                (fun h ↦ hmod (by
                  change (n * r) % n = (n * t + s) % n at h
                  rwa [Nat.mul_add_mod_self_left] at h))
          have hc0 := congrArg (fun x ↦ quotCoeff hσ hF_monic x (n * r)) hdiff
          rw [hl, quotCoeff_sub_loc, hr1, hr2, sub_self] at hc0
          exact sub_eq_zero.mp hc0
        dsimp only [z']
        conv_lhs => rw [hz_sum]
        exact Finset.sum_congr rfl fun r hr ↦ by rw [← hcoeff_eq r hr]
  have hcommX : z * (↑u_gen⁻¹ : SkewQuotRing σ F_poly) =
      (↑u_gen⁻¹ : SkewQuotRing σ F_poly) * z := by
    have h1 := congrArg (· * (↑u_gen⁻¹ : SkewQuotRing σ F_poly)) (hinv_z_gen.trans hz_eq.symm)
    simpa only [mul_assoc, hmul_inv, mul_one] using h1.symm
  exact mem_centerSubalgebra_of_comm_baseHom_and_inv_gen hF0 hcommL hcommX

/-- Composing `ρ.symm` with an `F`-algebra power `σ ^ m` leaves `fixSubfield F ρ` unchanged. -/
theorem fixSubfield_eq_trans_sigma_pow {F L : Type*} [Field F] [Field L] [Algebra F L]
    (ρ : L ≃+* L) (σ : L ≃ₐ[F] L) (m : ℕ) :
    fixSubfield F (ρ.symm.trans (σ ^ m).toRingEquiv) = fixSubfield F ρ := by
  ext c; simp only [mem_fixSubfield_iff, RingEquiv.trans_apply]
  change (σ ^ m) (ρ.symm (algebraMap F L c)) = algebraMap F L c ↔ _
  conv_lhs => rhs; rw [← AlgEquiv.commutes (σ ^ m) c]
  rw [(σ ^ m).injective.eq_iff, ρ.symm_apply_eq, eq_comm]

/-- Transfers the MRD norm condition across the adjoint reciprocal polynomial. -/
theorem norm_inv_mul_reciprocal_ne_one {F L : Type*} [Field F] [Field L] [Algebra F L]
    [Finite L] (σ : L ≃ₐ[F] L) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF0 : F_poly.coeff 0 ≠ 0) {k : ℕ} (η : L) (ρ : L ≃+* L) (m : ℕ)
    (hnorm : let K := fixSubfield F ρ; let _ : Algebra K L := Algebra.compHom L K.subtype
      Algebra.norm K η * Algebra.norm K ((-1 : F) ^ (F_poly.natDegree * k *
        (Module.finrank F L - 1)) * F_poly.coeff 0 ^ k) ≠ 1) :
    let ρ' := ρ.symm.trans (σ ^ m).toRingEquiv
    let K' := fixSubfield F ρ'; let _ : Algebra K' L := Algebra.compHom L K'.subtype
    Algebra.norm K' (ρ.symm η⁻¹) * Algebra.norm K' ((-1 : F) ^
      ((reciprocalPoly F_poly).natDegree * k * (Module.finrank F L - 1)) *
        (reciprocalPoly F_poly).coeff 0 ^ k) ≠ 1 := by
  have hK : fixSubfield F (ρ.symm.trans (σ ^ m).toRingEquiv) = fixSubfield F ρ :=
    fixSubfield_eq_trans_sigma_pow ρ σ m
  let K' := fixSubfield F (ρ.symm.trans (σ ^ m).toRingEquiv)
  let K := fixSubfield F ρ
  suffices h : ∀ (K₀ : Subfield F), K₀ = K →
      let _ : Algebra K₀ L := Algebra.compHom L K₀.subtype
      Algebra.norm K₀ (ρ.symm η⁻¹) * Algebra.norm K₀ ((-1 : F) ^
        ((reciprocalPoly F_poly).natDegree * k * (Module.finrank F L - 1)) *
          (reciprocalPoly F_poly).coeff 0 ^ k) ≠ 1 from h K' hK
  rintro K₀ rfl
  let _ : Algebra K L := Algebra.compHom L K.subtype
  have _ : Finite F := Finite.of_injective (algebraMap F L) (algebraMap F L).injective
  let _ := Fintype.ofFinite F
  let ρ_alg : L ≃ₐ[K] L :=
    { __ := ρ.symm
      commutes' := fun x ↦ (ρ.symm_apply_eq).mpr ((mem_fixSubfield_iff ρ x.1).mp x.2).symm }
  have h1 : Algebra.norm K (ρ.symm η⁻¹) = (Algebra.norm K η)⁻¹ := by
    rw [show ρ.symm η⁻¹ = ρ_alg η⁻¹ from rfl, Algebra.norm_eq_of_algEquiv ρ_alg, Algebra.norm_inv]
  have h2 : (-1 : F) ^ ((reciprocalPoly F_poly).natDegree * k * (Module.finrank F L - 1)) *
      (reciprocalPoly F_poly).coeff 0 ^ k =
      ((-1 : F) ^ (F_poly.natDegree * k * (Module.finrank F L - 1)) * F_poly.coeff 0 ^ k)⁻¹ := by
    rw [reciprocalPoly_natDegree hF0, reciprocalPoly_coeff_zero_eq hF_monic,
      mul_inv_rev, ← inv_pow, ← inv_pow, inv_neg, inv_one, mul_comm]
  dsimp only
  rw [h1, h2, Algebra.norm_inv, ← mul_inv]
  intro hinv; exact hnorm (inv_eq_one.mp hinv)

/-- Transfers the MRD norm condition across the dual reciprocal code. -/
theorem norm_dual_sheekeyCode_ne_one {F L : Type*} [Field F] [Field L] [Algebra F L]
    [Finite L] {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF0 : F_poly.coeff 0 ≠ 0)
    {k : ℕ} (hk_le : k ≤ Module.finrank F L - 1) (η : L) (ρ : L ≃+* L)
    (hnorm : let K := fixSubfield F ρ; let _ : Algebra K L := Algebra.compHom L K.subtype
      Algebra.norm K η * Algebra.norm K ((-1 : F) ^ (F_poly.natDegree * k *
        (Module.finrank F L - 1)) * F_poly.coeff 0 ^ k) ≠ 1) :
    let K' := fixSubfield F ρ.symm
    let _ : Algebra K' L := Algebra.compHom L K'.subtype
    Algebra.norm K' (ρ.symm (η * algebraMap F L (F_poly.coeff 0))) *
      Algebra.norm K' ((-1 : F) ^ ((reciprocalPoly F_poly).natDegree * (Module.finrank F L - k) *
        (Module.finrank F L - 1)) * (reciprocalPoly F_poly).coeff 0 ^ (Module.finrank F L - k)) ≠
      1 := by
  have hK : fixSubfield F ρ.symm = fixSubfield F ρ := by
    ext c; simp only [mem_fixSubfield_iff]; exact ρ.symm_apply_eq.trans eq_comm
  let K' := fixSubfield F ρ.symm; let K := fixSubfield F ρ
  suffices h : ∀ (K₀ : Subfield F), K₀ = K →
      let _ : Algebra K₀ L := Algebra.compHom L K₀.subtype
      Algebra.norm K₀ (ρ.symm (η * algebraMap F L (F_poly.coeff 0))) *
        Algebra.norm K₀ ((-1 : F) ^ ((reciprocalPoly F_poly).natDegree *
          (Module.finrank F L - k) * (Module.finrank F L - 1)) *
          (reciprocalPoly F_poly).coeff 0 ^ (Module.finrank F L - k)) ≠ 1 from h K' hK
  rintro K₀ rfl
  let _ : Algebra K L := Algebra.compHom L K.subtype
  have _ : Finite F := Finite.of_injective (algebraMap F L) (algebraMap F L).injective
  let _ := Fintype.ofFinite F
  have _ : Finite K := Subtype.finite
  let ρ_alg : L ≃ₐ[K] L :=
    { __ := ρ.symm
      commutes' := fun x ↦ (ρ.symm_apply_eq).mpr ((mem_fixSubfield_iff ρ x.1).mp x.2).symm }
  have h1 : Algebra.norm K (ρ.symm (η * algebraMap F L (F_poly.coeff 0))) =
      Algebra.norm K η * Algebra.norm K (algebraMap F L (F_poly.coeff 0)) := by
    rw [show ρ.symm (η * algebraMap F L (F_poly.coeff 0)) =
      ρ_alg (η * algebraMap F L (F_poly.coeff 0)) from rfl,
      Algebra.norm_eq_of_algEquiv ρ_alg, map_mul]
  have hpar : (-1 : F) ^ ((Module.finrank F L - k) * (Module.finrank F L - 1)) =
      (-1 : F) ^ (k * (Module.finrank F L - 1)) := by
    rcases Nat.even_or_odd (Module.finrank F L) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have heq : (m + m - k) + k = m + m := Nat.sub_add_cancel (by omega)
      have hsq : (-1 : F) ^ (m + m) = 1 := by
        rw [show m + m = 2 * m by omega, pow_mul, show (-1 : F) ^ 2 = 1 by ring, one_pow]
      have hsum : (-1 : F) ^ (m + m - k) * (-1 : F) ^ k = 1 := by
        rw [← pow_add, heq]; exact hsq
      have hbase : (-1 : F) ^ (m + m - k) = (-1 : F) ^ k :=
        mul_right_cancel₀ (pow_ne_zero k (neg_ne_zero.mpr one_ne_zero))
          (hsum.trans (by
            rw [← pow_add, ← two_mul, pow_mul, show (-1 : F) ^ 2 = 1 by ring, one_pow]))
      rw [hm, pow_mul, pow_mul, hbase]
    · have hm1 : Module.finrank F L - 1 = 2 * m := by omega
      have hsq : (-1 : F) ^ (2 * m) = 1 := by
        rw [pow_mul, show (-1 : F) ^ 2 = 1 by ring, one_pow]
      rw [hm1, mul_comm _ (2 * m), pow_mul, hsq, one_pow, mul_comm k (2 * m), pow_mul, hsq,
        one_pow]
  have hpow_neg1 : (-1 : F) ^ ((reciprocalPoly F_poly).natDegree * (Module.finrank F L - k) *
      (Module.finrank F L - 1)) =
      (-1 : F) ^ (F_poly.natDegree * k * (Module.finrank F L - 1)) := by
    rw [reciprocalPoly_natDegree hF0,
      mul_assoc F_poly.natDegree (Module.finrank F L - k) (Module.finrank F L - 1),
      mul_comm F_poly.natDegree, pow_mul, hpar, ← pow_mul, mul_comm _ F_poly.natDegree, ← mul_assoc]
  have hF0_norm_eq : Algebra.norm K (F_poly.coeff 0 ^ Module.finrank F L) =
      Algebra.norm K (algebraMap F L (F_poly.coeff 0)) := by
    have h := @Algebra.norm_norm K F _ _ _ _ L _ _ _ ⟨fun c a b ↦ smul_assoc c.1 a b⟩ _
      (algebraMap F L (F_poly.coeff 0))
    rw [Algebra.norm_algebraMap] at h; exact h
  have hnorm_rhs : Algebra.norm K ((-1 : F) ^ (F_poly.natDegree * k * (Module.finrank F L - 1)) *
      (reciprocalPoly F_poly).coeff 0 ^ (Module.finrank F L - k)) =
      Algebra.norm K ((-1 : F) ^ (F_poly.natDegree * k * (Module.finrank F L - 1)) *
        F_poly.coeff 0 ^ k) * (Algebra.norm K (algebraMap F L (F_poly.coeff 0)))⁻¹ := by
    rw [reciprocalPoly_coeff_zero_eq hF_monic]
    have hle : k ≤ Module.finrank F L := by omega
    have hfac : (F_poly.coeff 0)⁻¹ ^ (Module.finrank F L - k) =
        F_poly.coeff 0 ^ k * (F_poly.coeff 0)⁻¹ ^ Module.finrank F L := by
      calc (F_poly.coeff 0)⁻¹ ^ (Module.finrank F L - k)
          = (F_poly.coeff 0 ^ (Module.finrank F L - k))⁻¹ := inv_pow _ _
        _ = F_poly.coeff 0 ^ k * (F_poly.coeff 0 ^ Module.finrank F L)⁻¹ := by
            field_simp [hF0]; rw [← pow_add, Nat.sub_add_cancel hle]
        _ = F_poly.coeff 0 ^ k * (F_poly.coeff 0)⁻¹ ^ Module.finrank F L := by rw [← inv_pow]
    have hsplit : (-1 : F) ^ (F_poly.natDegree * k * (Module.finrank F L - 1)) *
        (F_poly.coeff 0)⁻¹ ^ (Module.finrank F L - k) =
        ((-1 : F) ^ (F_poly.natDegree * k * (Module.finrank F L - 1)) * F_poly.coeff 0 ^ k) *
          (F_poly.coeff 0)⁻¹ ^ Module.finrank F L := by
      rw [hfac, ← mul_assoc]
    rw [hsplit, map_mul]; congr 1
    rw [inv_pow, Algebra.norm_inv, hF0_norm_eq]
  have hF0_norm_ne : Algebra.norm K (algebraMap F L (F_poly.coeff 0)) ≠ 0 :=
    (Algebra.norm_ne_zero_iff (R := K) (S := L)).mpr ((map_ne_zero _).mpr hF0)
  dsimp only; intro heq
  rw [h1, hpow_neg1, hnorm_rhs] at heq
  apply hnorm
  calc Algebra.norm K η * Algebra.norm K ((-1 : F) ^ (F_poly.natDegree * k *
        (Module.finrank F L - 1)) * F_poly.coeff 0 ^ k)
      = (Algebra.norm K η * Algebra.norm K (algebraMap F L (F_poly.coeff 0))) *
          (Algebra.norm K ((-1 : F) ^ (F_poly.natDegree * k * (Module.finrank F L - 1)) *
            F_poly.coeff 0 ^ k) * (Algebra.norm K (algebraMap F L (F_poly.coeff 0)))⁻¹) := by
        field_simp [hF0_norm_ne]
    _ = 1 := heq

end SheekeyNeZeroIdealisers

end Papers.arxiv_2511_05084
