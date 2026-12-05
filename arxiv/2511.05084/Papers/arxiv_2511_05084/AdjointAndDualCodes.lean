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

public import Papers.arxiv_2511_05084.SkewRankCodes
public import Papers.arxiv_2511_05084.AdjointAndFrobenius

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Trace.Basic

/-!
# Adjoint and Dual Codes of Skew-Polynomial Rank-Metric Code Families

Formalizes Propositions 5.8 (`prop:determinantionadjoint`) and 5.9 (`prop:determinantiondual`)
from Subsection 5.2 of `newmain.tex` (`arXiv:2511.05084v1`),
determining up to code equivalence the adjoint and dual codes of `sheekeyCode` and `lssCode`
(with a corrected orthogonal complement for `dualD`; see `## Formalization Notes` in
`Papers/arxiv-2511.05084/README.md`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_05084

open TauCeti.OreExtension
open scoped Matrix

/-! ### 1. Representation bridge for `M_RFhat` and code equivalence helpers -/

section ReciprocalBridge

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- Convert an `E_{\hat{F}}`-algebra isomorphism
`SkewQuotRing σ (reciprocalPoly F_poly) ≃ₐ[E_{\hat{F}}] M_n(E_{\hat{F}})` into an
`E_F`-algebra isomorphism into `M_n(E_F)` (under `adjointAlgebra`). -/
@[expose] def algEquivOfReciprocalAlgEquiv [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0)
    (M_RFhat' :
      have _ := nontrivial_skewQuotRing hσ (reciprocalPoly_monic hF0)
        (reciprocalPoly_irreducible hF_irred hF0)
      let _ := fieldCenterSubalgebra hσ (reciprocalPoly_monic hF0)
        (reciprocalPoly_irreducible hF_irred hF0)
      SkewQuotRing σ (reciprocalPoly F_poly) ≃ₐ[CenterSubalgebra σ (reciprocalPoly F_poly)]
      Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
        (CenterSubalgebra σ (reciprocalPoly F_poly))) :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
    let _ := adjointAlgebra hσ hF_monic hF_irred hF0
    SkewQuotRing σ (reciprocalPoly F_poly) ≃ₐ[CenterSubalgebra σ F_poly]
    Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly) :=
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
  let _ := adjointAlgebra hσ hF_monic hF_irred hF0
  { __ := M_RFhat'.toRingEquiv.trans
      (RingEquiv.mapMatrix (thetaCenterRingEquiv hσ hF_monic hF_irred hF0).symm)
    commutes' := fun e ↦ Matrix.ext fun i j ↦ by
      change (thetaCenterRingEquiv hσ hF_monic hF_irred hF0).symm ((M_RFhat' (algebraMap _ _
        (thetaCenterRingEquiv hσ hF_monic hF_irred hF0 e))) i j) = _
      rw [AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      by_cases hij : i = j <;> simp [hij] }

@[simp]
theorem algEquivOfReciprocalAlgEquiv_apply [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0)
    (M_RFhat' :
      have _ := nontrivial_skewQuotRing hσ (reciprocalPoly_monic hF0)
        (reciprocalPoly_irreducible hF_irred hF0)
      let _ := fieldCenterSubalgebra hσ (reciprocalPoly_monic hF0)
        (reciprocalPoly_irreducible hF_irred hF0)
      SkewQuotRing σ (reciprocalPoly F_poly) ≃ₐ[CenterSubalgebra σ (reciprocalPoly F_poly)]
      Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
        (CenterSubalgebra σ (reciprocalPoly F_poly)))
    (a : SkewQuotRing σ (reciprocalPoly F_poly)) :
    algEquivOfReciprocalAlgEquiv hσ hF_monic hF_irred hF0 M_RFhat' a =
      (M_RFhat' a).map (thetaCenterRingEquiv hσ hF_monic hF_irred hF0).symm := rfl

/-- Existence of a `CenterSubalgebra σ F_poly`-algebra isomorphism from
`SkewQuotRing σ (reciprocalPoly F_poly)` to `M_n(CenterSubalgebra σ F_poly)`. -/
theorem exists_algEquiv_reciprocal_over_center [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0) :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
    let _ := adjointAlgebra hσ hF_monic hF_irred hF0
    Nonempty (SkewQuotRing σ (reciprocalPoly F_poly) ≃ₐ[CenterSubalgebra σ F_poly]
    Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly)) :=
  let ⟨M⟩ := exists_algEquiv_matrix_skewQuot hσ (reciprocalPoly_monic hF0)
    (reciprocalPoly_irreducible hF_irred hF0) (reciprocalPoly_coeff_zero_ne_zero hF_monic hF0)
  ⟨algEquivOfReciprocalAlgEquiv hσ hF_monic hF_irred hF0 M⟩

/-- Code equivalence transfers across any two `CenterSubalgebra σ F_poly`-algebra representations
of `SkewQuotRing σ (reciprocalPoly F_poly)`. -/
theorem isCodeEquiv_image_reciprocal_algEquiv [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0)
    (M_RFhat₁ M_RFhat₂ : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      let _ := adjointAlgebra hσ hF_monic hF_irred hF0
      SkewQuotRing σ (reciprocalPoly F_poly) ≃ₐ[CenterSubalgebra σ F_poly]
      Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))
    (C : Set (SkewQuotRing σ (reciprocalPoly F_poly))) :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
    IsCodeEquiv (M_RFhat₁ '' C) (M_RFhat₂ '' C) :=
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
  let _ := adjointAlgebra hσ hF_monic hF_irred hF0
  isCodeEquiv_image_algEquiv M_RFhat₁ M_RFhat₂ C

/-- Left and right multiplication by units in `A ≃ₐ[K] M_n(K)` induces code equivalence. -/
theorem isCodeEquiv_image_mul_units {K A : Type*} [Field K] [Ring A] [Algebra K A] {n : ℕ}
    (M : A ≃ₐ[K] Matrix (Fin n) (Fin n) K) (U V : Aˣ) (S : Set A) :
    IsCodeEquiv (M '' S) (M '' ((fun b ↦ U.1 * b * V.1) '' S)) := by
  refine ⟨Units.map M.toMonoidHom U, Units.map M.toMonoidHom V, RingEquiv.refl K, ?_⟩
  ext X; simp only [Set.mem_image, Units.coe_map, RingEquiv.coe_refl, Matrix.map_id]
  exact ⟨by rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨M b, ⟨b, hb, rfl⟩, by simp [map_mul]⟩,
    by rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨U.1 * b * V.1, ⟨b, hb, rfl⟩, by simp [map_mul]⟩⟩

/-- The adjoint code of `M_RF '' S` is equivalent to `M_RFhat '' (adjointElem '' S)`. -/
theorem isCodeEquiv_adjointCode_image [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0)
    (M_RF : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly]
      Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))
    (M_RFhat : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      let _ := adjointAlgebra hσ hF_monic hF_irred hF0
      SkewQuotRing σ (reciprocalPoly F_poly) ≃ₐ[CenterSubalgebra σ F_poly]
      Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))
    (S : Set (SkewQuotRing σ F_poly)) :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
    IsCodeEquiv (adjointCode (M_RF '' S))
      (M_RFhat '' (adjointElem hσ hF_monic hF_irred hF0 '' S)) := by
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
  obtain ⟨N, hN⟩ := exists_conj_transpose_eq hσ hF_monic hF_irred hF0 M_RF M_RFhat
  refine ⟨N, N⁻¹, RingEquiv.refl _, ?_⟩
  ext Y; simp only [Set.mem_image, mem_adjointCode_iff, Matrix.map_id, RingEquiv.coe_refl]
  refine ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨(M_RF a)ᵀ, ⟨a, ha, by simp⟩, by
      simpa [Matrix.mul_assoc] using (congrArg (fun X ↦ N.1 * X * N⁻¹.1) (hN a)).symm⟩,
    fun ⟨X, ⟨a, ha, hX⟩, hY⟩ ↦ ⟨adjointElem hσ hF_monic hF_irred hF0 a, ⟨a, ha, rfl⟩, by
      rw [← hY, ← Matrix.transpose_transpose X, ← hX]
      simpa [Matrix.mul_assoc] using congrArg (fun Z ↦ N.1 * Z * N⁻¹.1) (hN a)⟩⟩

end ReciprocalBridge

/-! ### 2. Shared skew-polynomial coefficient helpers and Proposition 5.8 -/

section AdjointCodes

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

private lemma sigma_pow_finrank_mul [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    (m : ℕ) (x : L) : (σ ^ (Module.finrank F L * m)) x = x := by
  rw [pow_mul, galGen_pow_finrank hσ, one_pow, AlgEquiv.one_apply]

private lemma reciprocal_deg_props [Finite L] (σ : L ≃ₐ[F] L) {F_poly : Polynomial F}
    (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0) :
    (reciprocalPoly F_poly).Monic ∧ Irreducible (reciprocalPoly F_poly) ∧
      (reciprocalPoly F_poly).coeff 0 ≠ 0 ∧ (reciprocalPoly F_poly).natDegree = F_poly.natDegree ∧
      0 < F_poly.natDegree ∧ 0 < Module.finrank F L * F_poly.natDegree :=
  have h := centralSkewPoly_natDegree σ hF_monic ▸ centralSkewPoly_natDegree_pos σ hF_monic hF_irred
  ⟨reciprocalPoly_monic hF0, reciprocalPoly_irreducible hF_irred hF0,
    reciprocalPoly_coeff_zero_ne_zero hF_monic hF0, reciprocalPoly_natDegree hF0,
    Nat.pos_of_mul_pos_left h, h⟩

private def zmodAlgEquivOfRingEquiv {E : Type*} [Field E] (p : ℕ) [Algebra (ZMod p) E]
    (ρ : E ≃+* E) : E ≃ₐ[ZMod p] E where
  __ := ρ; commutes' c := by rcases ZMod.intCast_surjective c with ⟨k, rfl⟩; simp

private lemma algEquiv_ringEquiv_comm [Finite L] (σ : L ≃ₐ[F] L) (ρ : L ≃+* L) (x : L) :
    σ (ρ x) = ρ (σ x) := by
  let p := ringChar L; have _ : Fact p.Prime := ⟨CharP.char_is_prime L p⟩; let _ := zmodAlg L p
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := L ≃ₐ[ZMod p] L)
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp (hg (zmodAlgEquivOfRingEquiv p σ.toRingEquiv))
  obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.mp (hg (zmodAlgEquivOfRingEquiv p ρ))
  exact congrArg (fun f : L ≃ₐ[ZMod p] L ↦ f x) (show zmodAlgEquivOfRingEquiv p σ.toRingEquiv *
    zmodAlgEquivOfRingEquiv p ρ = zmodAlgEquivOfRingEquiv p ρ *
      zmodAlgEquivOfRingEquiv p σ.toRingEquiv by rw [← ha, ← hb, ← zpow_add, add_comm, zpow_add])

private def baseHomUnit {σ : L ≃ₐ[F] L} (f : SkewRing σ) {c : L} (hc : c ≠ 0) :
    (TwoSidedQuotient f)ˣ :=
  ⟨baseHom f c, baseHom f c⁻¹, by rw [← map_mul, mul_inv_cancel₀ hc, map_one],
    by rw [← map_mul, inv_mul_cancel₀ hc, map_one]⟩

private lemma gen_pow_mul_baseHom {σ : L ≃ₐ[F] L} (f : SkewRing σ) (r : ℕ) (α : L) :
    gen f ^ r * baseHom f α = baseHom f ((σ ^ r) α) * gen f ^ r := by
  rw [← quotMk_X]; simp only [← quotMk_C, ← map_pow, ← map_mul, skewRing_X_pow_mul_C]

private lemma quotCoeff_sum [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {G : Polynomial F} (hG_monic : G.Monic) {ι : Type*} (T : Finset ι)
    (g : ι → SkewQuotRing σ G) (i : ℕ) :
    quotCoeff hσ hG_monic (∑ j ∈ T, g j) i = ∑ j ∈ T, quotCoeff hσ hG_monic (g j) i :=
  map_sum ({
    toFun := (quotCoeff hσ hG_monic · i)
    map_zero' := by
      rw [quotCoeff_def, quotRep_def, finsetSum_coeff]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [map_zero, Pi.zero_apply, map_zero, zero_mul, coeff_zero]
    map_add' := fun _ _ ↦ by
      simp only [quotCoeff_def, quotRep_def, finsetSum_coeff, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [map_add, Pi.add_apply, map_add, add_mul, coeff_add] } : SkewQuotRing σ G →+ L) g T

private lemma quotCoeff_baseHom_mul_gen_pow [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {G : Polynomial F} (hG_monic : G.Monic)
    (hG_irred : Irreducible G) (α : L) {j : ℕ} (hj : j < Module.finrank F L * G.natDegree)
    (i : ℕ) : quotCoeff hσ hG_monic (baseHom (centralSkewPoly σ G) α *
      gen (centralSkewPoly σ G) ^ j) i = if i = j then α else 0 := by
  by_cases hi : i < Module.finrank F L * G.natDegree
  · suffices baseHom (centralSkewPoly σ G) α * gen (centralSkewPoly σ G) ^ j = ∑ t ∈ Finset.range
        (Module.finrank F L * G.natDegree), baseHom (centralSkewPoly σ G) (if t = j then α else 0)
          * gen (centralSkewPoly σ G) ^ t from
      this ▸ quotCoeff_sum_baseHom_mul_gen_pow hσ hG_monic _ hi
    rw [Finset.sum_eq_single j (fun t _ h ↦ by
      rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h, map_zero, zero_mul])
      (fun h ↦ absurd (Finset.mem_range.mpr hj) h)]; simp
  · rw [quotCoeff_eq_zero_of_le hσ hG_monic hG_irred _ (not_lt.mp hi), eq_comm, ite_eq_right_iff]
    rintro rfl; exact absurd hj hi

private lemma quotCoeff_quotMk_sum_C_mul_X_pow [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {G : Polynomial F} (hG_monic : G.Monic)
    (hG_irred : Irreducible G) {m : ℕ} (hm : m < Module.finrank F L * G.natDegree)
    (c : ℕ → L) (i : ℕ) :
    quotCoeff hσ hG_monic (quotMk (centralSkewPoly σ G) (∑ j ∈ Finset.range (m + 1),
      C (c j) * (X : SkewRing σ) ^ j)) i = if i ≤ m then c i else 0 := by
  rw [map_sum, quotCoeff_sum hσ hG_monic]; simp_rw [map_mul, map_pow, quotMk_C, quotMk_X]
  rw [Finset.sum_congr rfl fun j hj ↦ quotCoeff_baseHom_mul_gen_pow hσ hG_monic hG_irred (c j)
    (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hm) i]
  simp only [Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

private def revTwist [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (m : ℕ) (a : SkewQuotRing σ F_poly) :
    SkewQuotRing σ (reciprocalPoly F_poly) :=
  quotMk (centralSkewPoly σ (reciprocalPoly F_poly)) (∑ j ∈ Finset.range (m + 1),
    C ((σ ^ (Module.finrank F L * F_poly.natDegree - (m - j)))
      (quotCoeff hσ hF_monic a (m - j))) * (X : SkewRing σ) ^ j)

private lemma quotCoeff_revTwist_specs [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (hF0 : F_poly.coeff 0 ≠ 0) {m : ℕ} (hm : m < Module.finrank F L * F_poly.natDegree)
    (a : SkewQuotRing σ F_poly) :
    quotCoeff hσ (reciprocalPoly_monic hF0) (revTwist hσ hF_monic m a) 0 =
      (σ ^ (Module.finrank F L * F_poly.natDegree - m)) (quotCoeff hσ hF_monic a m) ∧
    quotCoeff hσ (reciprocalPoly_monic hF0) (revTwist hσ hF_monic m a) m =
      quotCoeff hσ hF_monic a 0 ∧
    ∀ i, m < i → quotCoeff hσ (reciprocalPoly_monic hF0) (revTwist hσ hF_monic m a) i = 0 :=
  have h (i : ℕ) : quotCoeff hσ (reciprocalPoly_monic hF0) (revTwist hσ hF_monic m a) i =
      if i ≤ m then (σ ^ (Module.finrank F L * F_poly.natDegree - (m - i)))
        (quotCoeff hσ hF_monic a (m - i)) else 0 :=
    quotCoeff_quotMk_sum_C_mul_X_pow hσ (reciprocalPoly_monic hF0)
      (reciprocalPoly_irreducible hF_irred hF0) ((reciprocalPoly_natDegree hF0).symm ▸ hm) _ i
  ⟨by simpa using h 0, by simpa [sigma_pow_finrank_mul hσ] using h m,
    fun i hi ↦ by simpa [not_le_of_gt hi] using h i⟩

private lemma isCodeEquiv_adjointImg_revTwist [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0) {K : Type*} [Field K]
    [Algebra K (SkewQuotRing σ (reciprocalPoly F_poly))]
    (M_RFhat : SkewQuotRing σ (reciprocalPoly F_poly) ≃ₐ[K]
      Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L)) K)
    {m : ℕ} (hm : m < Module.finrank F L * F_poly.natDegree)
    (uL uR : (SkewQuotRing σ (reciprocalPoly F_poly))ˣ) (A : AddSubgroup (SkewQuotRing σ F_poly))
    (B : AddSubgroup (SkewQuotRing σ (reciprocalPoly F_poly)))
    (htail : ∀ a ∈ A, ∀ i, m < i → quotCoeff hσ hF_monic a i = 0)
    (hmem : ∀ a ∈ A, uL.1 * revTwist hσ hF_monic m a * uR.1 ∈ B)
    (hcard : Nat.card A = Nat.card B) :
    IsCodeEquiv (M_RFhat '' (adjointElem hσ hF_monic hF_irred hF0 '' (A : Set _)))
      (M_RFhat '' (B : Set _)) := by
  have _ := finite_skewQuotRing hσ (reciprocalPoly_monic hF0)
  let f_hat := centralSkewPoly σ (reciprocalPoly F_poly)
  let N := Module.finrank F L * F_poly.natDegree
  obtain ⟨hF_hm, hF_hi, hF_h0, hdeg_hat, _, hpos⟩ := reciprocal_deg_props σ hF_monic hF_irred hF0
  obtain ⟨z, hz_comm, _, hz_inv⟩ := exists_central_inv_X_pow hσ hF_hm hF_hi hF_h0
  have hz1 : quotMk f_hat z * gen f_hat ^ N = 1 := by
    have h1 := hz_inv (Module.finrank F L * (reciprocalPoly F_poly).natDegree)
      (Finset.mem_Icc.mpr ⟨hdeg_hat ▸ hpos, le_rfl⟩)
    rwa [hdeg_hat, Nat.sub_self, pow_zero, mul_one, map_mul, map_pow, quotMk_X] at h1
  let U' : (SkewQuotRing σ (reciprocalPoly F_poly))ˣ := ⟨quotMk f_hat z, gen f_hat ^ N, hz1, by
    rwa [← quotMk_X, ← map_pow, ← map_mul, ← hz_comm, map_mul, map_pow, quotMk_X]⟩ * uL⁻¹
  let V' := uR⁻¹ * (isUnit_gen_skewQuotRing σ hF_h0).unit ^ (N - m)
  have hsub : adjointElem hσ hF_monic hF_irred hF0 '' (A : Set _) ⊆
      (fun b ↦ U'.1 * b * V'.1) '' (B : Set _) := by
    rintro _ ⟨a, ha, rfl⟩; refine ⟨uL.1 * revTwist hσ hF_monic m a * uR.1, hmem a ha, ?_⟩
    have hadj := adjointElem_eq_mul_z hσ hF_monic hF_irred hF0 hz_comm hz_inv a
    have hzsum : ∑ i ∈ Finset.Ico (m + 1) N, C ((σ ^ (N - i)) (quotCoeff hσ hF_monic a i)) *
        (X : SkewRing σ) ^ (N - i) = 0 := Finset.sum_eq_zero fun i hi ↦ by
      rw [htail a ha i (Nat.lt_of_succ_le (Finset.mem_Ico.mp hi).1), map_zero, map_zero, zero_mul]
    rw [← Finset.sum_range_add_sum_Ico _ (show m + 1 ≤ N from hm), hzsum, add_zero,
      show ∑ i ∈ Finset.range (m + 1), C ((σ ^ (N - i)) (quotCoeff hσ hF_monic a i)) *
          (X : SkewRing σ) ^ (N - i) = (∑ j ∈ Finset.range (m + 1), C ((σ ^ (N - (m - j)))
          (quotCoeff hσ hF_monic a (m - j))) * (X : SkewRing σ) ^ j) *
          (X : SkewRing σ) ^ (N - m) from by
        rw [Finset.sum_mul, ← Finset.sum_range_reflect _ (m + 1)]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have _ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [Nat.succ_sub_succ_eq_sub, tsub_zero, mul_assoc, ← pow_add,
          show i + (N - m) = N - (m - i) by omega], map_mul, map_mul, map_pow, quotMk_X] at hadj
    rw [hadj]; simp only [U', V', Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec,
      mul_assoc, ← mul_assoc uR.1, show uR.1 * uR⁻¹.1 = 1 by simp [← Units.val_mul], one_mul,
      ← mul_assoc uL⁻¹.1, show uL⁻¹.1 * uL.1 = 1 by simp [← Units.val_mul]]; rfl
  rw [Set.eq_of_subset_of_ncard_le hsub (by
    rw [Set.ncard_image_of_injective _ (adjointElem_bijective hσ hF_monic hF_irred hF0).1,
      Set.ncard_image_of_injective _ fun _ _ h ↦ by
        simpa [mul_assoc] using congrArg (U'⁻¹.1 * · * V'⁻¹.1) h,
      ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact hcard.symm.le) (Set.toFinite _)]
  exact isCodeEquiv_symm (isCodeEquiv_image_mul_units M_RFhat U' V' (B : Set _))

private lemma quotCoeff_conj_gen_pow_mul [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {G : Polynomial F} (hG_monic : G.Monic) (hG_irred : Irreducible G) (hG0 : G.coeff 0 ≠ 0)
    (r : ℕ) (α : L) (x : SkewQuotRing σ G) (i : ℕ) :
    quotCoeff hσ hG_monic ((isUnit_gen_skewQuotRing σ hG0).unit.1 ^ r *
        (baseHom (centralSkewPoly σ G) α * x) * (isUnit_gen_skewQuotRing σ hG0).unit⁻¹.1 ^ r) i =
      (σ ^ r) (α * quotCoeff hσ hG_monic x i) := by
  let f := centralSkewPoly σ G; let u := (isUnit_gen_skewQuotRing σ hG0).unit
  have hu : u.1 = gen f := (isUnit_gen_skewQuotRing σ hG0).unit_spec
  by_cases hi : i < Module.finrank F L * G.natDegree
  · suffices u.1 ^ r * (baseHom f α * x) * u⁻¹.1 ^ r = ∑ j ∈ Finset.range
        (Module.finrank F L * G.natDegree),
        baseHom f ((σ ^ r) (α * quotCoeff hσ hG_monic x j)) * gen f ^ j from
      this ▸ quotCoeff_sum_baseHom_mul_gen_pow hσ hG_monic _ hi
    conv_lhs => rw [eq_sum_baseHom_mul_gen_pow hσ hG_monic hG_irred x, Finset.mul_sum,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc (baseHom f α), ← map_mul, ← mul_assoc (u.1 ^ r), hu, gen_pow_mul_baseHom,
      mul_assoc (baseHom f _), ← pow_add, add_comm r j, pow_add, mul_assoc,
      mul_assoc (gen f ^ j), ← hu, show u.1 ^ r * u⁻¹.1 ^ r = 1 by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow, ← Units.val_mul,
          mul_inv_cancel, Units.val_one], mul_one]
  · rw [quotCoeff_eq_zero_of_le hσ hG_monic hG_irred _ (not_lt.mp hi),
      quotCoeff_eq_zero_of_le hσ hG_monic hG_irred _ (not_lt.mp hi), mul_zero, map_zero]

/-- **Proposition 5.8, Part I (`adjointS`, $\eta \ne 0$)**:
For $1 \le k < n$ and $\eta \ne 0$, the adjoint code of $S_{n,s,k}(\eta, \rho, F)$ is
equivalent to $S_{n,s,k}(\rho^{-1}(\eta^{-1}), \rho^{-1} \circ \sigma^{ks}, \hat{F})$. -/
theorem isCodeEquiv_adjointCode_sheekeyCode [Finite F] [Finite L]
    {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F}
    (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0)
    {k : ℕ} (hk0 : 0 < k) (hk : k < Module.finrank F L) {η : L} (hη : η ≠ 0) (ρ : L ≃+* L)
    (M_RF : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly]
      Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))
    (M_RFhat : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      let _ := adjointAlgebra hσ hF_monic hF_irred hF0
      SkewQuotRing σ (reciprocalPoly F_poly) ≃ₐ[CenterSubalgebra σ F_poly]
      Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly)) :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
    IsCodeEquiv
      (adjointCode (M_RF '' (sheekeyCode σ F_poly k η ρ : Set (SkewQuotRing σ F_poly))))
      (M_RFhat '' (sheekeyCode σ (reciprocalPoly F_poly) k (ρ.symm η⁻¹)
        (ρ.symm.trans (σ ^ (F_poly.natDegree * k)).toRingEquiv) :
          Set (SkewQuotRing σ (reciprocalPoly F_poly)))) := by
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred; let _ := Fintype.ofFinite F
  let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
  let _ := adjointAlgebra hσ hF_monic hF_irred hF0
  obtain ⟨hF_hm, hF_hi, _, hdeg_hat, hs0, _⟩ := reciprocal_deg_props σ hF_monic hF_irred hF0
  have hsk_lt : F_poly.natDegree * k < Module.finrank F L * F_poly.natDegree :=
    mul_comm F_poly.natDegree k ▸ Nat.mul_lt_mul_of_pos_right hk hs0
  refine isCodeEquiv_trans (isCodeEquiv_adjointCode_image hσ hF_monic hF_irred hF0 M_RF M_RFhat _)
    (isCodeEquiv_adjointImg_revTwist hσ hF_monic hF_irred hF0 M_RFhat hsk_lt 1 1 _ _
      (fun a ha ↦ ((mem_sheekeyCode_iff hσ hF_monic hF_irred hk0 hk η ρ a).mp ha).2) ?_
      (by rw [card_sheekeyCode hσ hF_monic hF_irred hk0 hk η ρ,
        card_sheekeyCode hσ hF_hm hF_hi hk0 hk, hdeg_hat]))
  intro a ha; obtain ⟨hsk_eq, _⟩ := (mem_sheekeyCode_iff hσ hF_monic hF_irred hk0 hk η ρ a).mp ha
  obtain ⟨hrt0, hrtm, hrtt⟩ := quotCoeff_revTwist_specs hσ hF_monic hF_irred hF0 hsk_lt a
  rw [Units.val_one, one_mul, mul_one, mem_sheekeyCode_iff hσ hF_hm hF_hi hk0 hk, hdeg_hat,
    hrtm, hrt0, hsk_eq]
  refine ⟨?_, hrtt⟩
  simp only [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
    algEquiv_ringEquiv_comm (σ ^ (F_poly.natDegree * k)) ρ.symm, ← AlgEquiv.mul_apply, ← pow_add,
    Nat.add_sub_cancel' hsk_lt.le, sigma_pow_finrank_mul hσ, map_mul, RingEquiv.symm_apply_apply,
    map_inv₀, inv_mul_cancel_left₀ ((map_ne_zero _).mpr hη)]

/-- **Proposition 5.8, Part I ($\eta = 0$)**:
For $1 \le k < n$, the adjoint code of $S_{n,s,k}(0, \rho, F)$ is equivalent to
$S_{n,s,k}(0, \rho^{-1} \circ \sigma^{ks}, \hat{F})$. -/
theorem isCodeEquiv_adjointCode_sheekeyCode_zero [Finite F] [Finite L]
    {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F}
    (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0)
    {k : ℕ} (hk0 : 0 < k) (hk : k < Module.finrank F L) (ρ : L ≃+* L)
    (M_RF : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly]
      Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))
    (M_RFhat : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      let _ := adjointAlgebra hσ hF_monic hF_irred hF0
      SkewQuotRing σ (reciprocalPoly F_poly) ≃ₐ[CenterSubalgebra σ F_poly]
      Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly)) :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
    IsCodeEquiv
      (adjointCode (M_RF '' (sheekeyCode σ F_poly k 0 ρ : Set (SkewQuotRing σ F_poly))))
      (M_RFhat '' (sheekeyCode σ (reciprocalPoly F_poly) k 0
        (ρ.symm.trans (σ ^ (F_poly.natDegree * k)).toRingEquiv) :
          Set (SkewQuotRing σ (reciprocalPoly F_poly)))) := by
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred; let _ := Fintype.ofFinite F
  let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
  let _ := adjointAlgebra hσ hF_monic hF_irred hF0
  obtain ⟨hF_hm, hF_hi, _, hdeg_hat, hs0, _⟩ := reciprocal_deg_props σ hF_monic hF_irred hF0
  have hsk_pos : 0 < F_poly.natDegree * k := Nat.mul_pos hs0 hk0
  have hm_lt : F_poly.natDegree * k - 1 < Module.finrank F L * F_poly.natDegree :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (mul_comm F_poly.natDegree k ▸ Nat.mul_lt_mul_of_pos_right hk hs0)
  refine isCodeEquiv_trans (isCodeEquiv_adjointCode_image hσ hF_monic hF_irred hF0 M_RF M_RFhat _)
    (isCodeEquiv_adjointImg_revTwist hσ hF_monic hF_irred hF0 M_RFhat hm_lt 1 1 _ _
      (fun a ha i hi ↦ by
        obtain ⟨hsk, htl⟩ := (mem_sheekeyCode_iff hσ hF_monic hF_irred hk0 hk 0 ρ a).mp ha
        rcases eq_or_lt_of_le (show F_poly.natDegree * k ≤ i by omega) with rfl | hgt
        · simpa using hsk
        · exact htl i hgt) ?_
      (by rw [card_sheekeyCode hσ hF_monic hF_irred hk0 hk 0 ρ,
        card_sheekeyCode hσ hF_hm hF_hi hk0 hk, hdeg_hat]))
  intro a _; obtain ⟨_, _, hrtt⟩ := quotCoeff_revTwist_specs hσ hF_monic hF_irred hF0 hm_lt a
  rw [Units.val_one, one_mul, mul_one, mem_sheekeyCode_iff hσ hF_hm hF_hi hk0 hk, hdeg_hat]
  exact ⟨by rw [hrtt _ (Nat.sub_lt hsk_pos one_pos), zero_mul],
    fun i hi ↦ hrtt i (lt_of_le_of_lt (Nat.sub_le _ _) hi)⟩

/-- **Proposition 5.8, Part II (`adjointD`)**:
For even $n = [L : F]$, $1 \le k < n$, and $\gamma \ne 0$, the adjoint code of
$D_{n,s,k}(\gamma, F)$ is equivalent to $D_{n,s,k}(\sigma^{s(n-k)}(\gamma^{-1}), \hat{F})$. -/
theorem isCodeEquiv_adjointCode_lssCode [Finite F] [Finite L]
    {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F}
    (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0)
    (hn_even : Even (Module.finrank F L)) {k : ℕ} (hk0 : 0 < k) (hk : k < Module.finrank F L)
    {γ : L} (hγ : γ ≠ 0)
    (M_RF : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly]
      Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))
    (M_RFhat : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      let _ := adjointAlgebra hσ hF_monic hF_irred hF0
      SkewQuotRing σ (reciprocalPoly F_poly) ≃ₐ[CenterSubalgebra σ F_poly]
      Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly)) :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
    IsCodeEquiv
      (adjointCode (M_RF '' (lssCode σ F_poly k γ : Set (SkewQuotRing σ F_poly))))
      (M_RFhat '' (lssCode σ (reciprocalPoly F_poly) k
        ((σ ^ (F_poly.natDegree * (Module.finrank F L - k))) γ⁻¹) :
          Set (SkewQuotRing σ (reciprocalPoly F_poly)))) := by
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred; let _ := Fintype.ofFinite F
  let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
  let _ := adjointAlgebra hσ hF_monic hF_irred hF0
  let f_hat := centralSkewPoly σ (reciprocalPoly F_poly)
  obtain ⟨hF_hm, hF_hi, hF_h0, hdeg_hat, hs0, _⟩ := reciprocal_deg_props σ hF_monic hF_irred hF0
  have hsk_lt : F_poly.natDegree * k < Module.finrank F L * F_poly.natDegree :=
    mul_comm F_poly.natDegree k ▸ Nat.mul_lt_mul_of_pos_right hk hs0
  let c : L := (σ ^ (F_poly.natDegree * (Module.finrank F L - k))) γ
  have hc_ne : c ≠ 0 := (map_ne_zero _).mpr hγ
  refine isCodeEquiv_trans (isCodeEquiv_adjointCode_image hσ hF_monic hF_irred hF0 M_RF M_RFhat _)
    (isCodeEquiv_adjointImg_revTwist hσ hF_monic hF_irred hF0 M_RFhat hsk_lt
      (baseHomUnit f_hat (inv_ne_zero hc_ne)) 1 _ _
      (fun a ha ↦ ((mem_lssCode_iff hσ hF_monic hF_irred hk0 hk a).mp ha).2.2) ?_
      (by rw [card_lssCode hσ hF_monic hF_irred hn_even hk0 hk hγ,
        card_lssCode hσ hF_hm hF_hi hn_even hk0 hk ((map_ne_zero _).mpr (inv_ne_zero hγ)),
        hdeg_hat]))
  intro a ha; obtain ⟨ha0', ⟨a0'', ha_sk⟩, _⟩ :=
    (mem_lssCode_iff hσ hF_monic hF_irred hk0 hk a).mp ha
  have hmul := quotCoeff_conj_gen_pow_mul hσ hF_hm hF_hi hF_h0 0 c⁻¹
  simp only [pow_zero, one_mul, mul_one, AlgEquiv.one_apply] at hmul
  obtain ⟨hrt0, hrtm, hrtt⟩ := quotCoeff_revTwist_specs hσ hF_monic hF_irred hF0 hsk_lt a
  change baseHom f_hat c⁻¹ * revTwist hσ hF_monic (F_poly.natDegree * k) a * 1 ∈ _
  rw [mul_one, mem_lssCode_iff hσ hF_hm hF_hi hk0 hk, hdeg_hat]
  refine ⟨?_, ⟨⟨quotCoeff hσ hF_monic a 0, ha0'⟩, ?_⟩,
    fun i hi ↦ by rw [hmul, hrtt i hi, mul_zero]⟩
  · rw [hmul, hrt0, show Module.finrank F L * F_poly.natDegree - F_poly.natDegree * k =
      F_poly.natDegree * (Module.finrank F L - k) by
      rw [mul_comm (Module.finrank F L), ← Nat.mul_sub_left_distrib], ha_sk, map_mul]
    change c⁻¹ * (c * (σ ^ (F_poly.natDegree * (Module.finrank F L - k))) (a0'' : L)) ∈
      midSubfield σ
    rw [inv_mul_cancel_left₀ hc_ne]; exact sigma_pow_mem_midSubfield σ _ a0''.2
  · rw [hmul, hrtm, show c⁻¹ = (σ ^ (F_poly.natDegree * (Module.finrank F L - k))) γ⁻¹ from
      (map_inv₀ _ _).symm]

end AdjointCodes

/-! ### 3. Frobenius-orthogonal bridge and Proposition 5.9 (`prop:determinantiondual`) -/

section DualCodes

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- Right orthogonal complement of `S : Set (SkewQuotRing σ F_poly)` under `skewQuotFrobBilin`. -/
def skewFrobOrthogonal [Finite F] [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) (S : Set (SkewQuotRing σ F_poly)) :
    AddSubgroup (SkewQuotRing σ F_poly) :=
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  have _ := charP_skewQuotRing hσ hF_monic hF_irred
  { carrier := { b | ∀ a ∈ S, skewQuotFrobBilin hσ hF_monic hF_irred a b = 0 }
    zero_mem' := fun a _ ↦ show skewQuotFrobFunc _ _ _ (a * 0) = 0 by rw [mul_zero, map_zero]
    add_mem' := fun hb₁ hb₂ a ha ↦ show skewQuotFrobFunc _ _ _ (a * (_ + _)) = 0 by
      rw [mul_add, map_add, show skewQuotFrobFunc _ _ _ (a * _) = 0 from hb₁ a ha,
        show skewQuotFrobFunc _ _ _ (a * _) = 0 from hb₂ a ha, add_zero]
    neg_mem' := fun hb a ha ↦ show skewQuotFrobFunc _ _ _ (a * (-_)) = 0 by
      rw [mul_neg, map_neg, show skewQuotFrobFunc _ _ _ (a * _) = 0 from hb a ha, neg_zero] }

@[simp]
theorem mem_skewFrobOrthogonal_iff [Finite F] [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) (S : Set (SkewQuotRing σ F_poly))
    (b : SkewQuotRing σ F_poly) :
    b ∈ skewFrobOrthogonal hσ hF_monic hF_irred S ↔
      ∀ a ∈ S, skewQuotFrobBilin hσ hF_monic hF_irred a b = 0 := Iff.rfl

private lemma rankMetricBilin_eq_trace_zmod {E : Type*} [Field E] {n p : ℕ}
    (hp : ringChar E = p) (inst : Algebra (ZMod p) E) (A B : Matrix (Fin n) (Fin n) E) :
    rankMetricBilin A B = 0 ↔ @Algebra.trace (ZMod p) E _ _ inst (Matrix.trace (A * Bᵀ)) = 0 := by
  subst hp; let _ := inst; rw [rankMetricBilin_eq_trace]

/-- Bridge between the matrix dual code `dualCode (M_RF '' S)` and the adjoint of the
Frobenius-orthogonal complement `skewFrobOrthogonal S` right-multiplied by `U`. -/
theorem dualCode_image_eq_adjoint_mul [Finite F] [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly)
    (M_RF : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly]
      Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))
    (U : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
        (CenterSubalgebra σ F_poly))ˣ)
    (hU : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      have _ : CharP (CenterSubalgebra σ F_poly) (ringChar F) :=
        (RingHom.charP_iff (algebraMap F (CenterSubalgebra σ F_poly)) (RingHom.injective _)
          (ringChar F)).mp (ringChar.charP F)
      let _ := zmodAlg (CenterSubalgebra σ F_poly) (ringChar F)
      ∀ a b : SkewQuotRing σ F_poly,
        Algebra.trace (ZMod (ringChar F)) (CenterSubalgebra σ F_poly)
            (Matrix.trace (M_RF a * (M_RF b * U.1))) =
          skewQuotFrobBilin hσ hF_monic hF_irred a b)
    (S : AddSubgroup (SkewQuotRing σ F_poly)) :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
    dualCode (M_RF '' (S : Set (SkewQuotRing σ F_poly))) =
      adjointCode ((fun X ↦ X * U.1) '' (M_RF '' { b : SkewQuotRing σ F_poly |
        ∀ a ∈ S, skewQuotFrobBilin hσ hF_monic hF_irred a b = 0 })) := by
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
  have _ : CharP (CenterSubalgebra σ F_poly) (ringChar F) :=
    (RingHom.charP_iff (algebraMap F (CenterSubalgebra σ F_poly)) (RingHom.injective _)
      (ringChar F)).mp (ringChar.charP F)
  have hchar := ringChar.eq (CenterSubalgebra σ F_poly) (ringChar F)
  let instZ := zmodAlg (CenterSubalgebra σ F_poly) (ringChar F)
  have hUinv (M) : M * U⁻¹.1 * U.1 = M := by
    rw [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
  ext Y; simp only [mem_dualCode_iff, Set.mem_image, SetLike.mem_coe, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, mem_adjointCode_iff]
  refine ⟨fun hY ↦ ⟨M_RF (M_RF.symm (Yᵀ * U⁻¹.1)), ⟨M_RF.symm (Yᵀ * U⁻¹.1), fun a ha ↦ by
      have h0 := (rankMetricBilin_eq_trace_zmod hchar instZ (M_RF a) Y).mp (hY a ha)
      rwa [← hU a (M_RF.symm (Yᵀ * U⁻¹.1)), AlgEquiv.apply_symm_apply, hUinv], rfl⟩,
      by rw [AlgEquiv.apply_symm_apply, hUinv]⟩, fun ⟨_, ⟨b, hb, rfl⟩, hYT⟩ a ha ↦ by
    rw [rankMetricBilin_eq_trace_zmod hchar instZ (M_RF a) Y, ← hYT]
    convert hb a ha using 1; rw [← hU a b]; rfl⟩

/-- `dualCode (M_RF '' S)` is code-equivalent to
`M_RFhat '' (adjointElem '' skewFrobOrthogonal S)`. -/
theorem isCodeEquiv_dualCode_image [Finite F] [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0)
    (M_RF : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly]
      Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))
    (M_RFhat : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      let _ := adjointAlgebra hσ hF_monic hF_irred hF0
      SkewQuotRing σ (reciprocalPoly F_poly) ≃ₐ[CenterSubalgebra σ F_poly]
      Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))
    (S : AddSubgroup (SkewQuotRing σ F_poly)) :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
    IsCodeEquiv (dualCode (M_RF '' (S : Set (SkewQuotRing σ F_poly))))
      (M_RFhat '' (adjointElem hσ hF_monic hF_irred hF0 ''
        (skewFrobOrthogonal hσ hF_monic hF_irred (S : Set (SkewQuotRing σ F_poly)) :
          Set (SkewQuotRing σ F_poly)))) := by
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
  obtain ⟨U, hU⟩ := exists_unit_frobBilin_eq hσ hF_monic hF_irred hF0 M_RF
  let UT : (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
      (CenterSubalgebra σ F_poly))ˣ :=
    ⟨U.1ᵀ, U⁻¹.1ᵀ, by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩
  refine isCodeEquiv_trans (isCodeEquiv_symm ⟨UT, 1, RingEquiv.refl _, ?_⟩)
    (isCodeEquiv_adjointCode_image hσ hF_monic hF_irred hF0 M_RF M_RFhat _)
  rw [dualCode_image_eq_adjoint_mul hσ hF_monic hF_irred M_RF U hU S]
  ext Y; simp only [Set.mem_image, mem_adjointCode_iff, RingEquiv.coe_refl, Units.val_one,
    mul_one, SetLike.mem_coe, mem_skewFrobOrthogonal_iff, Matrix.map_id]
  refine ⟨by rintro ⟨_, ⟨b, hb, rfl⟩, hYT⟩; exact ⟨(M_RF b)ᵀ, ⟨b, hb, by simp⟩, by
      change U.1ᵀ * (M_RF b)ᵀ = Y; rw [← Matrix.transpose_mul, hYT, Matrix.transpose_transpose]⟩,
    fun ⟨X, ⟨b, hb, hbX⟩, hY⟩ ↦ ⟨M_RF b, ⟨b, hb, rfl⟩, by
      rw [← hY, show X = (M_RF b)ᵀ by rw [← Matrix.transpose_transpose X, hbX]]
      change M_RF b * U.1 = (U.1ᵀ * (M_RF b)ᵀ)ᵀ; simp [Matrix.transpose_mul]⟩⟩

/-- Cardinality product formula for an additive subgroup `S ≤ SkewQuotRing σ F_poly` and its
Frobenius-orthogonal complement `skewFrobOrthogonal S`. -/
theorem card_mul_card_skewFrobOrthogonal [Fintype F] [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0)
    (S : AddSubgroup (SkewQuotRing σ F_poly)) :
    Nat.card S * Nat.card (skewFrobOrthogonal hσ hF_monic hF_irred (S : Set _)) =
      Fintype.card F ^ (Module.finrank F L * Module.finrank F L * F_poly.natDegree) := by
  classical
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ := fieldCenterSubalgebra hσ hF_monic hF_irred; have _ := finite_skewQuotRing hσ hF_monic
  have _ : Finite (CenterSubalgebra σ F_poly) := Subtype.finite
  let _ := Fintype.ofFinite (CenterSubalgebra σ F_poly)
  obtain ⟨M_RF⟩ := exists_algEquiv_matrix_skewQuot hσ hF_monic hF_irred hF0
  obtain ⟨U, hU⟩ := exists_unit_frobBilin_eq hσ hF_monic hF_irred hF0 M_RF
  let C_mat := S.map M_RF.toAddMonoidHom
  have hC_coe : (C_mat : Set _) = M_RF '' (S : Set _) := by ext X; simp [C_mat]
  let f : SkewQuotRing σ F_poly → _ := fun b ↦ (M_RF b * U.1)ᵀ
  have hf_inj : Function.Injective f := fun _ _ h ↦
    M_RF.injective (by simpa [f, Matrix.mul_assoc] using congrArg (fun X ↦ Xᵀ * U⁻¹.1) h)
  have himg_perp : f '' (skewFrobOrthogonal hσ hF_monic hF_irred (S : Set _) : Set _) =
      dualCode (C_mat : Set _) := by
    rw [hC_coe, dualCode_image_eq_adjoint_mul hσ hF_monic hF_irred M_RF U hU S]
    ext Y; simp only [f, Set.mem_image, SetLike.mem_coe, mem_skewFrobOrthogonal_iff,
      mem_adjointCode_iff]
    exact ⟨fun ⟨b, hb, e⟩ ↦ e ▸ ⟨M_RF b, ⟨b, hb, rfl⟩, (Matrix.transpose_transpose _).symm⟩,
      fun ⟨_, ⟨b, hb, rfl⟩, hYT⟩ ↦ ⟨b, hb, by rw [← Matrix.transpose_transpose Y, hYT]⟩⟩
  have hprod := ncard_mul_ncard_dualCode C_mat
  rw [← himg_perp, hC_coe, Set.ncard_image_of_injective _ M_RF.injective,
    Set.ncard_image_of_injective _ hf_inj, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    card_centerSubalgebra hσ hF_monic hF_irred, ← pow_mul] at hprod
  exact hprod.trans (by congr 1; ring)

private lemma quotCoeff_mul_zero_of_deg_le [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) {k : ℕ} (hk0 : 0 < k) (hk : k < Module.finrank F L)
    (a c : SkewQuotRing σ F_poly)
    (ha : ∀ i, F_poly.natDegree * k < i → quotCoeff hσ hF_monic a i = 0)
    (hc : ∀ j, F_poly.natDegree * (Module.finrank F L - k) < j → quotCoeff hσ hF_monic c j = 0) :
    quotCoeff hσ hF_monic (a * c) 0 = quotCoeff hσ hF_monic a 0 * quotCoeff hσ hF_monic c 0 -
      quotCoeff hσ hF_monic a (F_poly.natDegree * k) * (σ ^ (F_poly.natDegree * k))
        (quotCoeff hσ hF_monic c (F_poly.natDegree * (Module.finrank F L - k))) *
        algebraMap F L (F_poly.coeff 0) := by
  classical
  let f := centralSkewPoly σ F_poly; let n := Module.finrank F L; let s := F_poly.natDegree
  have hpos : 0 < n * s :=
    centralSkewPoly_natDegree σ hF_monic ▸ centralSkewPoly_natDegree_pos σ hF_monic hF_irred
  have hs0 : 0 < s := Nat.pos_of_mul_pos_left hpos
  have hsk_pos : 0 < s * k := Nat.mul_pos hs0 hk0
  have hsum_deg : s * k + s * (n - k) = n * s := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' hk.le, mul_comm s n]
  have hbase_top (α : L) : quotCoeff hσ hF_monic (baseHom f α * gen f ^ (n * s)) 0 =
      -α * algebraMap F L (F_poly.coeff 0) := by
    have h0 := congrArg (quotMk f) (centralSkewPoly_def σ F_poly)
    rw [quotMk_self, Finset.sum_range_succ, hF_monic.coeff_natDegree, map_one, C_one, one_mul,
      map_add, map_pow, quotMk_X, map_sum] at h0
    simp_rw [map_mul, map_pow, quotMk_C, quotMk_X] at h0
    rw [show baseHom f α * gen f ^ (n * s) = ∑ j ∈ Finset.range s,
        baseHom f (-(α * algebraMap F L (F_poly.coeff j))) * gen f ^ (n * j) from by
      rw [eq_neg_of_add_eq_zero_right h0.symm, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, ← map_mul, ← neg_mul, ← map_neg],
      quotCoeff_sum hσ hF_monic, Finset.sum_eq_single 0 (fun j hj hj0 ↦ by
        rw [quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _
          (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hj) Module.finrank_pos) 0,
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm (mul_ne_zero Module.finrank_pos.ne' hj0)])
        (fun h ↦ absurd (Finset.mem_range.mpr hs0) h),
      quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ (mul_zero n ▸ hpos) 0]; simp [neg_mul]
  have htrunc (m : ℕ) (x : SkewQuotRing σ F_poly) (hm : m < n * s)
      (hx : ∀ i, m < i → quotCoeff hσ hF_monic x i = 0) :
      x = ∑ i ∈ Finset.range (m + 1), baseHom f (quotCoeff hσ hF_monic x i) * gen f ^ i := by
    have hz : ∑ i ∈ Finset.Ico (m + 1) (n * s), baseHom f (quotCoeff hσ hF_monic x i) *
        gen f ^ i = 0 := Finset.sum_eq_zero fun i hi ↦ by
      rw [hx i (Nat.lt_of_succ_le (Finset.mem_Ico.mp hi).1), map_zero, zero_mul]
    conv_lhs => rw [eq_sum_baseHom_mul_gen_pow hσ hF_monic hF_irred x,
      ← Finset.sum_range_add_sum_Ico _ (show m + 1 ≤ n * s from hm), hz, add_zero]
  conv_lhs =>
    rw [htrunc (s * k) a (mul_comm s k ▸ Nat.mul_lt_mul_of_pos_right hk hs0) ha,
      htrunc (s * (n - k)) c (mul_comm s n ▸ Nat.mul_lt_mul_of_pos_left
        (Nat.sub_lt Module.finrank_pos hk0) hs0) hc, Finset.sum_mul]
  rw [quotCoeff_sum hσ hF_monic]; simp_rw [Finset.mul_sum, quotCoeff_sum hσ hF_monic]
  have hterm (i j : ℕ) (hi : i ≤ s * k) (hj : j ≤ s * (n - k)) :
      quotCoeff hσ hF_monic ((baseHom f (quotCoeff hσ hF_monic a i) * gen f ^ i) *
        (baseHom f (quotCoeff hσ hF_monic c j) * gen f ^ j)) 0 =
        (if i = 0 then if j = 0 then quotCoeff hσ hF_monic a 0 * quotCoeff hσ hF_monic c 0
          else 0 else 0) +
        (if i = s * k then if j = s * (n - k) then -(quotCoeff hσ hF_monic a (s * k) *
          (σ ^ (s * k)) (quotCoeff hσ hF_monic c (s * (n - k)))) *
            algebraMap F L (F_poly.coeff 0) else 0 else 0) := by
    rw [mul_assoc (baseHom f _), ← mul_assoc (gen f ^ i), gen_pow_mul_baseHom, ← mul_assoc,
      ← mul_assoc, ← map_mul, mul_assoc, ← pow_add]
    by_cases h0 : i = 0 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := h0
      rw [quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ hpos 0]; simp [hsk_pos.ne'.symm]
    · by_cases htop : i = s * k ∧ j = s * (n - k)
      · obtain ⟨rfl, rfl⟩ := htop; rw [hsum_deg, hbase_top]; simp [hsk_pos.ne']
      · rw [quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ (by rw [← hsum_deg]; omega) 0,
          ite_eq_right_iff.mpr (by omega),
          ite_eq_right_iff.mpr fun h1 ↦ ite_eq_right_iff.mpr fun h2 ↦ absurd ⟨h1, h2⟩ h0,
          ite_eq_right_iff.mpr fun h1 ↦ ite_eq_right_iff.mpr fun h2 ↦ absurd ⟨h1, h2⟩ htop,
          add_zero]
  rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hterm i j
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff, Nat.zero_le, le_refl, ↓reduceIte]
  dsimp only [n, s]; ring

private def bandElem {σ : L ≃ₐ[F] L} (f : SkewRing σ) (m : ℕ) (x₀ x₁ : L)
    (v : Fin (m - 1) → L) : TwoSidedQuotient f :=
  quotMk f (∑ j ∈ Finset.range (m + 1),
    C (if j = 0 then x₀ else if h : 1 ≤ j ∧ j < m then v ⟨j - 1, by omega⟩ else x₁) *
      (X : SkewRing σ) ^ j)

private lemma quotCoeff_bandElem [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    {m : ℕ} (hm : m < Module.finrank F L * F_poly.natDegree) (x₀ x₁ : L)
    (v : Fin (m - 1) → L) (i : ℕ) :
    quotCoeff hσ hF_monic (bandElem (centralSkewPoly σ F_poly) m x₀ x₁ v) i = if i ≤ m then
      if i = 0 then x₀ else if h : 1 ≤ i ∧ i < m then v ⟨i - 1, by omega⟩ else x₁ else 0 :=
  quotCoeff_quotMk_sum_C_mul_X_pow hσ hF_monic hF_irred hm _ i

private lemma quotCoeff_bandElem_specs [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    {m : ℕ} (hm0 : 0 < m) (hm : m < Module.finrank F L * F_poly.natDegree) (x₀ x₁ : L)
    (v : Fin (m - 1) → L) :
    quotCoeff hσ hF_monic (bandElem (centralSkewPoly σ F_poly) m x₀ x₁ v) 0 = x₀ ∧
    quotCoeff hσ hF_monic (bandElem (centralSkewPoly σ F_poly) m x₀ x₁ v) m = x₁ ∧
    ∀ i, m < i →
      quotCoeff hσ hF_monic (bandElem (centralSkewPoly σ F_poly) m x₀ x₁ v) i = 0 :=
  ⟨by simp [quotCoeff_bandElem hσ hF_monic hF_irred hm],
   by simp [quotCoeff_bandElem hσ hF_monic hF_irred hm, hm0.ne'],
   fun _ hi ↦ by simp [quotCoeff_bandElem hσ hF_monic hF_irred hm, not_le_of_gt hi]⟩

private lemma dual_deg_props [Finite L] (σ : L ≃ₐ[F] L) {F_poly : Polynomial F}
    (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    {k : ℕ} (hk0 : 0 < k) (hk : k < Module.finrank F L) :
    0 < Module.finrank F L - k ∧ Module.finrank F L - k < Module.finrank F L ∧
      0 < F_poly.natDegree * (Module.finrank F L - k) ∧
      F_poly.natDegree * (Module.finrank F L - k) < Module.finrank F L * F_poly.natDegree ∧
      Module.finrank F L * F_poly.natDegree -
        F_poly.natDegree * (Module.finrank F L - k) = F_poly.natDegree * k :=
  have hs0 := Nat.pos_of_mul_pos_left
    (centralSkewPoly_natDegree σ hF_monic ▸ centralSkewPoly_natDegree_pos σ hF_monic hF_irred)
  ⟨Nat.sub_pos_of_lt hk, Nat.sub_lt Module.finrank_pos hk0,
    Nat.mul_pos hs0 (Nat.sub_pos_of_lt hk), mul_comm F_poly.natDegree (Module.finrank F L) ▸
      Nat.mul_lt_mul_of_pos_left (Nat.sub_lt Module.finrank_pos hk0) hs0,
    by rw [mul_comm (Module.finrank F L), ← Nat.mul_sub_left_distrib, Nat.sub_sub_self hk.le]⟩

private lemma skewFrobOrthogonal_eq_band_equiv [Fintype F] [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0) {k : ℕ} (hk0 : 0 < k)
    (hk : k < Module.finrank F L) {K : Type*} [Field K]
    [Algebra K (SkewQuotRing σ (reciprocalPoly F_poly))]
    (M_RFhat : SkewQuotRing σ (reciprocalPoly F_poly) ≃ₐ[K]
      Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L)) K)
    (S : AddSubgroup (SkewQuotRing σ F_poly))
    (B : AddSubgroup (SkewQuotRing σ (reciprocalPoly F_poly)))
    (hcardS : Nat.card S = Fintype.card F ^ (Module.finrank F L * F_poly.natDegree * k))
    (hcardB : Nat.card B =
      Fintype.card F ^ (Module.finrank F L * F_poly.natDegree * (Module.finrank F L - k)))
    {β : Type*} [Fintype β] (f₀ f₁ : β → L) (hinj : Function.Injective fun p ↦ (f₀ p, f₁ p))
    (hcardβ : Fintype.card β = Fintype.card F ^ Module.finrank F L)
    (horth : ∀ p v, ∀ a ∈ S, skewQuotFrobBilin hσ hF_monic hF_irred a
      (bandElem (centralSkewPoly σ F_poly) (F_poly.natDegree * (Module.finrank F L - k))
        (f₀ p) (f₁ p) v) = 0)
    (uL uR : (SkewQuotRing σ (reciprocalPoly F_poly))ˣ)
    (hmem : ∀ p v, uL.1 * revTwist hσ hF_monic (F_poly.natDegree * (Module.finrank F L - k))
      (bandElem (centralSkewPoly σ F_poly) (F_poly.natDegree * (Module.finrank F L - k))
        (f₀ p) (f₁ p) v) * uR.1 ∈ B) :
    IsCodeEquiv (M_RFhat '' (adjointElem hσ hF_monic hF_irred hF0 ''
        (skewFrobOrthogonal hσ hF_monic hF_irred (S : Set _) : Set _)))
      (M_RFhat '' (B : Set _)) := by
  classical
  have _ := finite_skewQuotRing hσ hF_monic; let _ := Fintype.ofFinite L
  obtain ⟨_, _, hm_pos, hm_lt, _⟩ := dual_deg_props σ hF_monic hF_irred hk0 hk
  set m := F_poly.natDegree * (Module.finrank F L - k)
  let g : β × (Fin (m - 1) → L) → SkewQuotRing σ F_poly :=
    fun x ↦ bandElem (centralSkewPoly σ F_poly) m (f₀ x.1) (f₁ x.1) x.2
  have hband_inj : Function.Injective g := by
    rintro ⟨p, v⟩ ⟨q, w⟩ h
    have h0 := congrArg (quotCoeff hσ hF_monic · 0) h
    have hm_eq := congrArg (quotCoeff hσ hF_monic · m) h
    rw [(quotCoeff_bandElem_specs hσ hF_monic hF_irred hm_pos hm_lt (f₀ p) (f₁ p) v).1,
      (quotCoeff_bandElem_specs hσ hF_monic hF_irred hm_pos hm_lt (f₀ q) (f₁ q) w).1] at h0
    rw [(quotCoeff_bandElem_specs hσ hF_monic hF_irred hm_pos hm_lt (f₀ p) (f₁ p) v).2.1,
      (quotCoeff_bandElem_specs hσ hF_monic hF_irred hm_pos hm_lt (f₀ q) (f₁ q) w).2.1] at hm_eq
    rcases hinj (Prod.ext h0 hm_eq) with rfl
    refine congrArg (Prod.mk p) (funext fun ⟨j, hj⟩ ↦ ?_)
    have hj1 := congrArg (quotCoeff hσ hF_monic · (j + 1)) h
    simp only [g, quotCoeff_bandElem hσ hF_monic hF_irred hm_lt] at hj1
    have hj' : j + 1 < m := by omega
    split_ifs at hj1 <;> first | contradiction | omega | exact hj1
  have hprod := card_mul_card_skewFrobOrthogonal hσ hF_monic hF_irred hF0 S
  rw [hcardS, show Fintype.card F ^ (Module.finrank F L * Module.finrank F L * F_poly.natDegree) =
    Fintype.card F ^ (Module.finrank F L * F_poly.natDegree * k) * Fintype.card F ^
      (Module.finrank F L * F_poly.natDegree * (Module.finrank F L - k)) by
    rw [← pow_add, ← mul_add, Nat.add_sub_cancel' hk.le]; congr 1; ring] at hprod
  have hcard_perp := Nat.mul_left_cancel (Nat.pow_pos Fintype.card_pos) hprod
  have hS'_eq : Set.range g = (skewFrobOrthogonal hσ hF_monic hF_irred (S : Set _) : Set _) := by
    refine Set.eq_of_subset_of_ncard_le (by rintro _ ⟨⟨p, v⟩, rfl⟩; exact horth p v) ?_
      (Set.toFinite _)
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hband_inj, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_prod, hcardβ, Fintype.card_fun, Fintype.card_fin,
      Module.card_eq_pow_finrank (K := F) (V := L), ← pow_mul, ← pow_add, ← mul_one_add,
      show 1 + (m - 1) = m by omega, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe, hcard_perp]
    exact le_of_eq (by dsimp only [m]; congr 1; ring)
  exact isCodeEquiv_adjointImg_revTwist hσ hF_monic hF_irred hF0 M_RFhat hm_lt uL uR _ B
    (fun c hc i hi ↦ by
      obtain ⟨⟨p, v⟩, rfl⟩ := (hS'_eq.symm ▸ SetLike.mem_coe.mpr hc : _)
      exact (quotCoeff_bandElem_specs hσ hF_monic hF_irred hm_pos hm_lt _ _ _).2.2 i hi)
    (fun c hc ↦ by
      obtain ⟨⟨p, v⟩, rfl⟩ := (hS'_eq.symm ▸ SetLike.mem_coe.mpr hc : _); exact hmem p v)
    (hcard_perp.trans hcardB.symm)

/-- **Proposition 5.9, Part I (`dualS`)**:
For all $\eta \in L$ (including $\eta = 0$) and $1 \le k < n$, the dual code of
$S_{n,s,k}(\eta, \rho, F)$ is equivalent to
$S_{n,s,n-k}(\rho^{-1}(\eta F_0), \rho^{-1}, \hat{F})$. -/
theorem isCodeEquiv_dualCode_sheekeyCode [Finite F] [Finite L]
    {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F}
    (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0)
    {k : ℕ} (hk0 : 0 < k) (hk : k < Module.finrank F L) (η : L) (ρ : L ≃+* L)
    (M_RF : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly]
      Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))
    (M_RFhat : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      let _ := adjointAlgebra hσ hF_monic hF_irred hF0
      SkewQuotRing σ (reciprocalPoly F_poly) ≃ₐ[CenterSubalgebra σ F_poly]
      Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly)) :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
    IsCodeEquiv
      (dualCode (M_RF '' (sheekeyCode σ F_poly k η ρ : Set (SkewQuotRing σ F_poly))))
      (M_RFhat '' (sheekeyCode σ (reciprocalPoly F_poly) (Module.finrank F L - k)
        (ρ.symm (η * algebraMap F L (F_poly.coeff 0))) ρ.symm :
          Set (SkewQuotRing σ (reciprocalPoly F_poly)))) := by
  classical
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred; let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite L; let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
  let _ := adjointAlgebra hσ hF_monic hF_irred hF0
  have _ : CharP L (ringChar F) :=
    (RingHom.charP_iff (algebraMap F L) (RingHom.injective _) (ringChar F)).mp (ringChar.charP F)
  let _ := zmodAlg L (ringChar F)
  have : Fact (Nat.Prime (ringChar F)) := ⟨CharP.char_is_prime F _⟩
  obtain ⟨hF_hat_monic, hF_hat_irred, _, hdeg_hat, _, _⟩ :=
    reciprocal_deg_props σ hF_monic hF_irred hF0
  obtain ⟨hnk_pos, hnk_lt, hsnk_pos, hsnk_lt, hsk_sub⟩ :=
    dual_deg_props σ hF_monic hF_irred hk0 hk
  let F0L := algebraMap F L (F_poly.coeff 0)
  refine isCodeEquiv_trans (isCodeEquiv_dualCode_image hσ hF_monic hF_irred hF0 M_RF M_RFhat _)
    (skewFrobOrthogonal_eq_band_equiv hσ hF_monic hF_irred hF0 hk0 hk M_RFhat
      (sheekeyCode σ F_poly k η ρ) _ (card_sheekeyCode hσ hF_monic hF_irred hk0 hk η ρ)
      (by rw [card_sheekeyCode hσ hF_hat_monic hF_hat_irred hnk_pos hnk_lt, hdeg_hat])
      (fun α ↦ ρ.symm (η * F0L * (σ ^ (F_poly.natDegree * k)) α)) id
      (fun _ _ h ↦ (Prod.ext_iff.mp h).2) (Module.card_eq_pow_finrank (K := F) (V := L))
      ?_ 1 1 ?_)
  · intro α v a ha; dsimp only [id_eq]
    obtain ⟨hsk_eq, htail_a⟩ := (mem_sheekeyCode_iff hσ hF_monic hF_irred hk0 hk η ρ a).mp ha
    let b := bandElem (centralSkewPoly σ F_poly) (F_poly.natDegree * (Module.finrank F L - k))
      (ρ.symm (η * F0L * (σ ^ (F_poly.natDegree * k)) α)) α v
    obtain ⟨hb0, hbm, hbt⟩ := quotCoeff_bandElem_specs hσ hF_monic hF_irred hsnk_pos hsnk_lt
      (ρ.symm (η * F0L * (σ ^ (F_poly.natDegree * k)) α)) α v
    have hmul0 := quotCoeff_mul_zero_of_deg_le hσ hF_monic hF_irred hk0 hk a b htail_a hbt
    rw [hb0, hbm, hsk_eq] at hmul0
    let u := quotCoeff hσ hF_monic a 0 * ρ.symm (η * F0L * (σ ^ (F_poly.natDegree * k)) α)
    have htr := Algebra.trace_eq_of_algEquiv (zmodAlgEquivOfRingEquiv (ringChar F) ρ) u
    change Algebra.trace (ZMod (ringChar F)) L (ρ u) = _ at htr
    change Algebra.trace (ZMod (ringChar F)) L _ = 0
    rw [show quotCoeff hσ hF_monic (a * b) 0 = u - ρ u by
      rw [hmul0]; simp only [u, F0L, map_mul, RingEquiv.apply_symm_apply]; ring,
      map_sub, htr, sub_self]
  · intro α v; dsimp only [id_eq]; rw [Units.val_one, one_mul, mul_one,
      mem_sheekeyCode_iff hσ hF_hat_monic hF_hat_irred hnk_pos hnk_lt, hdeg_hat]
    let b := bandElem (centralSkewPoly σ F_poly) (F_poly.natDegree * (Module.finrank F L - k))
      (ρ.symm (η * F0L * (σ ^ (F_poly.natDegree * k)) α)) α v
    obtain ⟨hb0, hbm, _⟩ := quotCoeff_bandElem_specs hσ hF_monic hF_irred hsnk_pos hsnk_lt
      (ρ.symm (η * F0L * (σ ^ (F_poly.natDegree * k)) α)) α v
    obtain ⟨hrt0, hrtm, hrtt⟩ := quotCoeff_revTwist_specs hσ hF_monic hF_irred hF0 hsnk_lt b
    refine ⟨?_, hrtt⟩
    rw [hrtm, hrt0, hsk_sub, hb0, hbm]
    simp [F0L, map_mul]

/-- **Proposition 5.9, Part II (`dualD`)**:
For even $n = [L : F]$, $1 \le k < n$, and $\gamma \ne 0$, the dual code of
$D_{n,s,k}(\gamma, F)$ is equivalent to $D_{n,s,n-k}(\sigma^{sk}(\gamma), \hat{F})$. -/
theorem isCodeEquiv_dualCode_lssCode [Finite F] [Finite L]
    {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F}
    (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0)
    (hn_even : Even (Module.finrank F L)) {k : ℕ} (hk0 : 0 < k) (hk : k < Module.finrank F L)
    {γ : L} (hγ : γ ≠ 0)
    (M_RF : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly]
      Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))
    (M_RFhat : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      let _ := adjointAlgebra hσ hF_monic hF_irred hF0
      SkewQuotRing σ (reciprocalPoly F_poly) ≃ₐ[CenterSubalgebra σ F_poly]
      Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly)) :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
    IsCodeEquiv
      (dualCode (M_RF '' (lssCode σ F_poly k γ : Set (SkewQuotRing σ F_poly))))
      (M_RFhat '' (lssCode σ (reciprocalPoly F_poly) (Module.finrank F L - k)
        ((σ ^ (F_poly.natDegree * k)) γ) : Set (SkewQuotRing σ (reciprocalPoly F_poly)))) := by
  classical
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred; let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite L; let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
  let _ := adjointAlgebra hσ hF_monic hF_irred hF0
  have _ : CharP L (ringChar F) :=
    (RingHom.charP_iff (algebraMap F L) (RingHom.injective _) (ringChar F)).mp (ringChar.charP F)
  let _ := zmodAlg L (ringChar F); let _ := _root_.ZMod.algebra F (ringChar F)
  have : Fact (Nat.Prime (ringChar F)) := ⟨CharP.char_is_prime F (ringChar F)⟩
  have _ : IsScalarTower (ZMod (ringChar F)) F L := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rcases ZMod.intCast_surjective c with ⟨n, rfl⟩; simp
  obtain ⟨hF_hat_monic, hF_hat_irred, hF_hat0, hdeg_hat, _, _⟩ :=
    reciprocal_deg_props σ hF_monic hF_irred hF0
  obtain ⟨hnk_pos, hnk_lt, hsnk_pos, hsnk_lt, hsk_sub⟩ :=
    dual_deg_props σ hF_monic hF_irred hk0 hk
  let F0L := algebraMap F L (F_poly.coeff 0); have hF0L : F0L ≠ 0 := (map_ne_zero _).mpr hF0
  obtain ⟨ζ₀, hζ₀_ne, hζ₀_tr⟩ := exists_ne_zero_trace_midSubfield_eq_zero hσ hn_even
  let κ : L := (σ.symm ^ (F_poly.natDegree * k)) (ζ₀ / (F0L * γ))
  have hsig_κ (c₀'' : midSubfield σ) : (σ ^ (F_poly.natDegree * k)) (κ * c₀'') =
      (ζ₀ / (F0L * γ)) * (σ ^ (F_poly.natDegree * k)) (c₀'' : L) := by
    rw [map_mul]; change ((σ ^ _ * σ⁻¹ ^ _) _) * _ = _; rw [inv_pow, mul_inv_cancel]; simp
  let _ := Fintype.ofFinite (midSubfield σ)
  let u_hat := (isUnit_gen_skewQuotRing σ hF_hat0).unit; let w : L := F0L * γ * ζ₀⁻¹
  refine isCodeEquiv_trans (isCodeEquiv_dualCode_image hσ hF_monic hF_irred hF0 M_RF M_RFhat _)
    (skewFrobOrthogonal_eq_band_equiv hσ hF_monic hF_irred hF0 hk0 hk M_RFhat
      (lssCode σ F_poly k γ) _ (card_lssCode hσ hF_monic hF_irred hn_even hk0 hk hγ)
      (by rw [card_lssCode hσ hF_hat_monic hF_hat_irred hn_even hnk_pos hnk_lt
        ((map_ne_zero _).mpr hγ), hdeg_hat])
      (fun (p : midSubfield σ × midSubfield σ) ↦ ζ₀ * p.1) (fun p ↦ κ * p.2)
      (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext
        (Subtype.ext (mul_left_cancel₀ hζ₀_ne (Prod.ext_iff.mp h).1))
        (Subtype.ext (mul_left_cancel₀ ((map_ne_zero _).mpr
          (div_ne_zero hζ₀_ne (mul_ne_zero hF0L hγ))) (Prod.ext_iff.mp h).2)))
      (by rw [Fintype.card_prod, Module.card_eq_pow_finrank (K := F) (V := midSubfield σ),
          finrank_midSubfield_left hσ hn_even, ← pow_add, ← two_mul,
          Nat.mul_div_cancel' hn_even.two_dvd])
      ?_ (u_hat ^ (F_poly.natDegree * k) *
        baseHomUnit (centralSkewPoly σ (reciprocalPoly F_poly))
          (mul_ne_zero (mul_ne_zero hF0L hγ) (inv_ne_zero hζ₀_ne)))
      (u_hat⁻¹ ^ (F_poly.natDegree * k)) ?_)
  · rintro ⟨c₀', c₀''⟩ v a ha
    obtain ⟨ha0', ⟨a0'', ha_sk⟩, htail_a⟩ := (mem_lssCode_iff hσ hF_monic hF_irred hk0 hk a).mp ha
    let b := bandElem (centralSkewPoly σ F_poly) (F_poly.natDegree * (Module.finrank F L - k))
      (ζ₀ * c₀') (κ * c₀'') v
    obtain ⟨hb0, hbm, hbt⟩ := quotCoeff_bandElem_specs hσ hF_monic hF_irred hsnk_pos hsnk_lt
      (ζ₀ * c₀') (κ * c₀'') v
    have hmul0 := quotCoeff_mul_zero_of_deg_le hσ hF_monic hF_irred hk0 hk a b htail_a hbt
    rw [hb0, hbm, ha_sk, hsig_κ c₀''] at hmul0
    let u : midSubfield σ := ⟨quotCoeff hσ hF_monic a 0, ha0'⟩ * c₀' -
      a0'' * ⟨(σ ^ (F_poly.natDegree * k)) (c₀'' : L), sigma_pow_mem_midSubfield σ _ c₀''.2⟩
    change Algebra.trace (ZMod (ringChar F)) L _ = 0
    rw [show quotCoeff hσ hF_monic (a * b) 0 = u • ζ₀ by
        rw [hmul0, show algebraMap F L (F_poly.coeff 0) = F0L from rfl]
        change _ = (u : L) * ζ₀; simp only [u]; push_cast; field_simp [hF0L, hγ],
      ← Algebra.trace_trace (R := ZMod (ringChar F)) (S := F) (T := L),
      ← Algebra.trace_trace (R := F) (S := midSubfield σ) (T := L),
      LinearMap.map_smul, hζ₀_tr, smul_zero, map_zero, map_zero]
  · rintro ⟨c₀', c₀''⟩ v
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]; dsimp only [baseHomUnit]
    let b := bandElem (centralSkewPoly σ F_poly) (F_poly.natDegree * (Module.finrank F L - k))
      (ζ₀ * c₀') (κ * c₀'') v
    obtain ⟨hb0, hbm, _⟩ := quotCoeff_bandElem_specs hσ hF_monic hF_irred hsnk_pos hsnk_lt
      (ζ₀ * c₀') (κ * c₀'') v
    obtain ⟨hrt0, hrtm, hrtt⟩ := quotCoeff_revTwist_specs hσ hF_monic hF_irred hF0 hsnk_lt b
    rw [mul_assoc (u_hat.1 ^ (F_poly.natDegree * k)),
      mem_lssCode_iff hσ hF_hat_monic hF_hat_irred hnk_pos hnk_lt, hdeg_hat]
    have hdc (i : ℕ) := quotCoeff_conj_gen_pow_mul hσ hF_hat_monic hF_hat_irred hF_hat0
      (F_poly.natDegree * k) w (revTwist hσ hF_monic
        (F_poly.natDegree * (Module.finrank F L - k)) b) i
    refine ⟨?_, ⟨⟨F0L, IntermediateField.algebraMap_mem _ (F_poly.coeff 0)⟩ *
      ⟨(σ ^ (F_poly.natDegree * k)) c₀', sigma_pow_mem_midSubfield σ _ c₀'.2⟩, ?_⟩,
      fun i hi ↦ by rw [hdc i, hrtt i hi, mul_zero, map_zero]⟩
    · rw [hdc 0, hrt0, hsk_sub, hbm, hsig_κ c₀'',
        show w * (ζ₀ / (F0L * γ) * (σ ^ (F_poly.natDegree * k)) c₀'') =
          (σ ^ (F_poly.natDegree * k)) c₀'' by dsimp only [w]; field_simp [hF0L, hγ, hζ₀_ne],
        ← AlgEquiv.mul_apply, ← pow_add]; exact sigma_pow_mem_midSubfield σ _ c₀''.2
    · rw [hdc _, hrtm, hb0, show w * (ζ₀ * c₀') = γ * (F0L * c₀') by
        dsimp only [w]; field_simp [hζ₀_ne], map_mul]; dsimp only [F0L]
      rw [map_mul, (σ ^ (F_poly.natDegree * k)).commutes]; push_cast; rfl

end DualCodes

end Papers.arxiv_2511_05084
