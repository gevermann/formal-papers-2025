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

public import Papers.arxiv_2511_05084.SheekeyNuclearParams

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Norm.Basic

/-!
# Nuclear Parameters of Sheekey's Skew-Polynomial Rank-Metric Codes (`n / 2 < k ≤ n - 1`)

Formalizes Theorem 5.18 (`th:parconstrsheekey2`) and the combined Theorems 5.16 & 5.18 of
*Adjoint and duality for rank-metric codes in a skew polynomial framework*
(`arXiv:2511.05084v1`) under the exact sharp repair `1 < s * (n - k)` (together with an
unconditional joint non-vacuity witness `nonvacuity_sheekeyCode_nuclearParameters`).

## Verification note

All proofs use standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_05084

open TauCeti.OreExtension
open scoped Matrix

/-! ### 1. Case `n / 2 < k ≤ n - 1` and combined Theorems 5.16 & 5.18 -/

section SheekeyGtHalfAndCombined

private lemma gt_half_map_image {F L : Type*} [Field F] [Field L] [Algebra F L] [Finite L]
    {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F}
    (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (M_RF : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix (Fin (Module.finrank F L))
        (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))
    (S : AddSubgroup (SkewQuotRing σ F_poly))
    (C' : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      AddSubgroup (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
        (CenterSubalgebra σ F_poly)))
    (hEquiv : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      IsCodeEquiv (M_RF '' (S : Set (SkewQuotRing σ F_poly)))
        (C' : Set (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
          (CenterSubalgebra σ F_poly)))) :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
    (S.map M_RF.toAddMonoidHom : Set (Matrix (Fin (Module.finrank F L))
      (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))) = M_RF '' (S : Set _) ∧
    IsCodeEquiv (S.map M_RF.toAddMonoidHom : Set (Matrix (Fin (Module.finrank F L))
      (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly)))
      (C' : Set (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
        (CenterSubalgebra σ F_poly))) := by
  have hcoe : (S.map M_RF.toAddMonoidHom : Set (Matrix (Fin (Module.finrank F L))
      (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))) = M_RF '' (S : Set _) := by
    ext X; simp
  exact ⟨hcoe, hcoe.symm ▸ hEquiv⟩

private lemma gt_half_dual_equiv {F L : Type*} [Field F] [Field L] [Algebra F L] [Finite L]
    {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F}
    (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0)
    (M_RF : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix (Fin (Module.finrank F L))
        (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))
    (M_RFhat : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      let _ := adjointAlgebra hσ hF_monic hF_irred hF0
      SkewQuotRing σ (reciprocalPoly F_poly) ≃ₐ[CenterSubalgebra σ F_poly]
        Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
          (CenterSubalgebra σ F_poly))
    (S : AddSubgroup (SkewQuotRing σ F_poly))
    (S_dual : AddSubgroup (SkewQuotRing σ (reciprocalPoly F_poly)))
    (hdual_eq : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      have _ := finite_skewQuotRing hσ hF_monic
      have _ : Finite (CenterSubalgebra σ F_poly) := Subtype.finite
      let _ := Fintype.ofFinite (CenterSubalgebra σ F_poly)
      IsCodeEquiv (dualCode (M_RF '' (S : Set (SkewQuotRing σ F_poly))))
        (M_RFhat '' (S_dual : Set (SkewQuotRing σ (reciprocalPoly F_poly))))) :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
    have _ := finite_skewQuotRing hσ hF_monic
    have _ : Finite (CenterSubalgebra σ F_poly) := Subtype.finite
    let _ := Fintype.ofFinite (CenterSubalgebra σ F_poly)
    (S_dual.map M_RFhat.toAddMonoidHom : Set (Matrix (Fin (Module.finrank F L))
      (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))) = M_RFhat '' (S_dual : Set _) ∧
    IsCodeEquiv (M_RFhat '' (S_dual : Set (SkewQuotRing σ (reciprocalPoly F_poly))))
      (dualAddSubgroup (S.map M_RF.toAddMonoidHom) : Set (Matrix (Fin (Module.finrank F L))
        (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))) ∧
    IsCodeEquiv (S_dual.map M_RFhat.toAddMonoidHom : Set (Matrix (Fin (Module.finrank F L))
      (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly)))
      (dualAddSubgroup (S.map M_RF.toAddMonoidHom) : Set (Matrix (Fin (Module.finrank F L))
        (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))) := by
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
  have _ := finite_skewQuotRing hσ hF_monic
  have _ : Finite (CenterSubalgebra σ F_poly) := Subtype.finite
  let _ := Fintype.ofFinite (CenterSubalgebra σ F_poly)
  have hC_coe : (S.map M_RF.toAddMonoidHom : Set (Matrix (Fin (Module.finrank F L))
      (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))) = M_RF '' (S : Set _) := by
    ext X; simp
  have hC_dual_coe : (S_dual.map M_RFhat.toAddMonoidHom : Set (Matrix (Fin (Module.finrank F L))
      (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))) = M_RFhat '' (S_dual : Set _) := by
    ext X; simp
  have hdual_add : (dualAddSubgroup (S.map M_RF.toAddMonoidHom) : Set
      (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
        (CenterSubalgebra σ F_poly))) = dualCode (M_RF '' (S : Set _)) := by
    rw [coe_dualAddSubgroup, hC_coe]
  have hEq_dual : IsCodeEquiv (M_RFhat '' (S_dual : Set _))
      (dualAddSubgroup (S.map M_RF.toAddMonoidHom) : Set (Matrix (Fin (Module.finrank F L))
        (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))) := by
    rw [hdual_add]; exact isCodeEquiv_symm hdual_eq
  exact ⟨hC_dual_coe, hEq_dual, hC_dual_coe.symm ▸ hEq_dual⟩

private lemma zero_gt_half_L {F L : Type*} [Field F] [Fintype F]
    [Field L] [Finite L] [Algebra F L] {p e : ℕ} [Fact p.Prime] (he : 0 < e)
    (hF_card : Fintype.card F = p ^ e) {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (hF0 : F_poly.coeff 0 ≠ 0) {k : ℕ} (hk_gt : Module.finrank F L / 2 < k)
    (hk_le : k ≤ Module.finrank F L - 1) (ρ : L ≃+* L)
    (M_RF : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix (Fin (Module.finrank F L))
        (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))
    (C' : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      AddSubgroup (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
        (CenterSubalgebra σ F_poly)))
    (hEquiv : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      IsCodeEquiv (M_RF '' (sheekeyCode σ F_poly k 0 ρ : Set (SkewQuotRing σ F_poly)))
        (C' : Set (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
          (CenterSubalgebra σ F_poly)))) :
    let n := Module.finrank F L
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
    IsField (leftIdealiser C') ∧ Nat.card (leftIdealiser C') = p ^ (n * e) ∧
      Nonempty (leftIdealiser C' ≃+* GaloisField p (n * e)) := by
  classical
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
  let n := Module.finrank F L
  have hk0 : 0 < k := by omega
  have hk_lt : k < n := by omega
  have hnk1 : 1 ≤ n - k := by omega
  have hnk_half : n - k ≤ n / 2 := by omega
  let S := sheekeyCode σ F_poly k 0 ρ; let C_mat := S.map M_RF.toAddMonoidHom
  obtain ⟨_, hEq'⟩ := gt_half_map_image hσ hF_monic hF_irred M_RF S C' hEquiv
  have _ := finite_skewQuotRing hσ hF_monic
  have _ : Finite (CenterSubalgebra σ F_poly) := Subtype.finite
  let _ := Fintype.ofFinite (CenterSubalgebra σ F_poly); let _ := Fintype.ofFinite L
  have _ : Finite (leftIdealiser C') := Subtype.finite
  let _ := adjointAlgebra hσ hF_monic hF_irred hF0
  obtain ⟨M_RFhat⟩ := exists_algEquiv_reciprocal_over_center hσ hF_monic hF_irred hF0
  have hdual_eq := isCodeEquiv_dualCode_sheekeyCode hσ hF_monic hF_irred hF0 hk0 hk_lt 0 ρ
    M_RF M_RFhat
  rw [zero_mul, map_zero] at hdual_eq
  let S_dual := sheekeyCode σ (reciprocalPoly F_poly) (n - k) 0 ρ.symm
  obtain ⟨_, _, hEq_dual'⟩ :=
    gt_half_dual_equiv hσ hF_monic hF_irred hF0 M_RF M_RFhat S S_dual hdual_eq
  have hcardL : Nat.card L = p ^ (n * e) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), hF_card, ← pow_mul, mul_comm]
  have hL_dual_iff : ∀ u, (∀ a ∈ S_dual, u * a ∈ S_dual) ↔
      ∃ c ∈ (⊤ : Subring L), u = baseHom (centralSkewPoly σ (reciprocalPoly F_poly)) c := fun u ↦ by
    simpa only [Subring.mem_top, true_and, Set.mem_range, eq_comm] using
      leftIdealiser_sheekeyCode_zero hσ (reciprocalPoly_monic hF0)
        (reciprocalPoly_irreducible hF_irred hF0) hnk1 hnk_half ρ.symm u
  obtain ⟨eL_dual⟩ := leftIdealiser_map_ringEquiv hσ (reciprocalPoly_monic hF0)
    (reciprocalPoly_irreducible hF_irred hF0) M_RFhat.toRingEquiv S_dual ⊤ hL_dual_iff
  have hfL_dual : IsField (leftIdealiser (dualAddSubgroup C_mat)) :=
    @MulEquiv.isField _ _ _ _ (Field.toIsField L)
      ((leftIdealiserRingEquivOfIsCodeEquiv hEq_dual').symm.trans
        (eL_dual.trans Subring.topEquiv)).toMulEquiv
  obtain ⟨eOppL⟩ := opp_ringEquiv_of_isField hfL_dual
  have eL : leftIdealiser C' ≃+* L :=
    (leftIdealiserRingEquivOfIsCodeEquiv hEq').symm.trans
      ((leftIdealiserDualRingEquiv C_mat).trans
        (eOppL.trans ((leftIdealiserRingEquivOfIsCodeEquiv hEq_dual').symm.trans
          (eL_dual.trans Subring.topEquiv))))
  exact isField_card_galois_of_ringEquiv eL p (n * e) (Nat.mul_pos Module.finrank_pos he) hcardL

private lemma zero_gt_half_R {F L : Type*} [Field F] [Fintype F]
    [Field L] [Finite L] [Algebra F L] {p e : ℕ} [Fact p.Prime] (he : 0 < e)
    (hF_card : Fintype.card F = p ^ e) {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (hF0 : F_poly.coeff 0 ≠ 0) {k : ℕ} (hk_gt : Module.finrank F L / 2 < k)
    (hk_le : k ≤ Module.finrank F L - 1) (ρ : L ≃+* L)
    (M_RF : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix (Fin (Module.finrank F L))
        (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))
    (C' : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      AddSubgroup (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
        (CenterSubalgebra σ F_poly)))
    (hEquiv : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      IsCodeEquiv (M_RF '' (sheekeyCode σ F_poly k 0 ρ : Set (SkewQuotRing σ F_poly)))
        (C' : Set (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
          (CenterSubalgebra σ F_poly)))) :
    let n := Module.finrank F L
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
    IsField (rightIdealiser C') ∧ Nat.card (rightIdealiser C') = p ^ (n * e) ∧
      Nonempty (rightIdealiser C' ≃+* GaloisField p (n * e)) := by
  let n := Module.finrank F L
  obtain ⟨hk0, hk_lt, hnk1, hnk_half⟩ : 0 < k ∧ k < n ∧ 1 ≤ n - k ∧ n - k ≤ n / 2 := by omega
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
  let S := sheekeyCode σ F_poly k 0 ρ; let C_mat := S.map M_RF.toAddMonoidHom
  obtain ⟨_, hEq'⟩ := gt_half_map_image hσ hF_monic hF_irred M_RF S C' hEquiv
  have _ := finite_skewQuotRing hσ hF_monic
  have _ : Finite (CenterSubalgebra σ F_poly) := Subtype.finite
  let _ := Fintype.ofFinite (CenterSubalgebra σ F_poly); let _ := Fintype.ofFinite L
  have _ : Finite (rightIdealiser C') := Subtype.finite
  let _ := adjointAlgebra hσ hF_monic hF_irred hF0
  obtain ⟨M_RFhat⟩ := exists_algEquiv_reciprocal_over_center hσ hF_monic hF_irred hF0
  have hdual_eq := isCodeEquiv_dualCode_sheekeyCode hσ hF_monic hF_irred hF0 hk0 hk_lt 0 ρ
    M_RF M_RFhat
  rw [zero_mul, map_zero] at hdual_eq
  let S_dual := sheekeyCode σ (reciprocalPoly F_poly) (n - k) 0 ρ.symm
  obtain ⟨_, _, hEq_dual'⟩ :=
    gt_half_dual_equiv hσ hF_monic hF_irred hF0 M_RF M_RFhat S S_dual hdual_eq
  have hcardL : Nat.card L = p ^ (n * e) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), hF_card, ← pow_mul, mul_comm]
  have hR_dual_iff : ∀ u, (∀ a ∈ S_dual, a * u ∈ S_dual) ↔
      ∃ c ∈ (⊤ : Subring L), u = baseHom (centralSkewPoly σ (reciprocalPoly F_poly)) c := fun u ↦ by
    simpa only [Subring.mem_top, true_and, Set.mem_range, eq_comm] using
      rightIdealiser_sheekeyCode_zero hσ (reciprocalPoly_monic hF0)
        (reciprocalPoly_irreducible hF_irred hF0) hnk1 hnk_half ρ.symm u
  obtain ⟨eR_dual⟩ := rightIdealiser_map_ringEquiv hσ (reciprocalPoly_monic hF0)
    (reciprocalPoly_irreducible hF_irred hF0) M_RFhat.toRingEquiv S_dual ⊤ hR_dual_iff
  have hfR_dual : IsField (rightIdealiser (dualAddSubgroup C_mat)) :=
    @MulEquiv.isField _ _ _ _ (Field.toIsField L)
      ((rightIdealiserRingEquivOfIsCodeEquiv hEq_dual').symm.trans
        (eR_dual.trans Subring.topEquiv)).toMulEquiv
  obtain ⟨eOppR⟩ := opp_ringEquiv_of_isField hfR_dual
  have eR : rightIdealiser C' ≃+* L :=
    (rightIdealiserRingEquivOfIsCodeEquiv hEq').symm.trans
      ((rightIdealiserDualRingEquiv C_mat).trans
        (eOppR.trans ((rightIdealiserRingEquivOfIsCodeEquiv hEq_dual').symm.trans
          (eR_dual.trans Subring.topEquiv))))
  exact isField_card_galois_of_ringEquiv eR p (n * e) (Nat.mul_pos Module.finrank_pos he) hcardL

/-- **Theorem 5.18 (`th:parconstrsheekey2`), case `η = 0`**: nuclear parameters for
`n / 2 < k ≤ n - 1` under the sharp repair `1 < s * (n - k)`. -/
theorem sheekeyCode_zero_nuclearParameters_gt_half {F L : Type*} [Field F] [Fintype F]
    [Field L] [Finite L] [Algebra F L] {p e : ℕ} [Fact p.Prime] (he : 0 < e)
    (hF_card : Fintype.card F = p ^ e) {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (hF0 : F_poly.coeff 0 ≠ 0) {k : ℕ} (hk_gt : Module.finrank F L / 2 < k)
    (hk_le : k ≤ Module.finrank F L - 1) (_hsnk : 1 < F_poly.natDegree * (Module.finrank F L - k))
    (ρ : L ≃+* L)
    (M_RF : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix (Fin (Module.finrank F L))
        (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))
    (C' : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      AddSubgroup (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
        (CenterSubalgebra σ F_poly)))
    (hEquiv : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      IsCodeEquiv (M_RF '' (sheekeyCode σ F_poly k 0 ρ : Set (SkewQuotRing σ F_poly)))
        (C' : Set (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
          (CenterSubalgebra σ F_poly))))
    (h1 : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      (1 : Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
        (CenterSubalgebra σ F_poly)) ∈ C') :
    let n := Module.finrank F L; let s := F_poly.natDegree
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
    (IsField (leftIdealiser C') ∧ Nat.card (leftIdealiser C') = p ^ (n * e) ∧
      Nonempty (leftIdealiser C' ≃+* GaloisField p (n * e))) ∧
    (IsField (rightIdealiser C') ∧ Nat.card (rightIdealiser C') = p ^ (n * e) ∧
      Nonempty (rightIdealiser C' ≃+* GaloisField p (n * e))) ∧
    (IsField (centraliser C') ∧ Nat.card (centraliser C') = p ^ (s * e) ∧
      Nonempty (centraliser C' ≃+* GaloisField p (s * e))) ∧
    (IsField (codeCentre C') ∧ Nat.card (codeCentre C') = p ^ e ∧
      Nonempty (codeCentre C' ≃+* GaloisField p e)) := by
  classical
  have hL := zero_gt_half_L he hF_card hσ hF_monic hF_irred hF0 hk_gt hk_le ρ M_RF C' hEquiv
  have hR := zero_gt_half_R he hF_card hσ hF_monic hF_irred hF0 hk_gt hk_le ρ M_RF C' hEquiv
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
  let n := Module.finrank F L; let s := F_poly.natDegree
  have hk0 : 0 < k := by omega
  have hk_lt : k < n := by omega
  let S := sheekeyCode σ F_poly k 0 ρ; let C_mat := S.map M_RF.toAddMonoidHom
  obtain ⟨hC_coe, hEq'⟩ := gt_half_map_image hσ hF_monic hF_irred M_RF S C' hEquiv
  have h1_C : (1 : Matrix (Fin n) (Fin n) (CenterSubalgebra σ F_poly)) ∈ C_mat :=
    ⟨1, show (1 : SkewQuotRing σ F_poly) ∈ S from by
      simpa only [map_one] using baseHom_mem_sheekeyCode_zero (σ := σ) F_poly k ρ 1, map_one M_RF⟩
  let _ := Fintype.ofFinite L
  have hcardL : Nat.card L = p ^ (n * e) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), hF_card, ← pow_mul, mul_comm]
  have hnorm0 : let K := fixSubfield F ρ; let _ : Algebra K L := Algebra.compHom L K.subtype
      Algebra.norm K (0 : L) * Algebra.norm K ((-1 : F) ^ (F_poly.natDegree * k *
        (Module.finrank F L - 1)) * F_poly.coeff 0 ^ k) ≠ 1 := by
    intro K _; rw [Algebra.norm_zero, zero_mul]; exact zero_ne_one
  have _ := finite_skewQuotRing hσ hF_monic
  have _ : Finite (CenterSubalgebra σ F_poly) := Subtype.finite
  let _ := Fintype.ofFinite (CenterSubalgebra σ F_poly)
  have _ : Finite (centraliser C') := Subtype.finite
  have _ : Finite (codeCentre C') := Subtype.finite
  have hMRD_C : IsMRDCode (C_mat : Set (Matrix (Fin n) (Fin n) (CenterSubalgebra σ F_poly))) := by
    rw [hC_coe]; exact sheekeyCode_isMRDCode hσ hF_monic hF_irred M_RF hF0 hk0 hk_lt 0 ρ hnorm0
  have hd_lt : minRankDist (C_mat : Set (Matrix (Fin n) (Fin n) (CenterSubalgebra σ F_poly))) <
      n := by
    rw [hC_coe, sheekeyCode_minRankDist hσ hF_monic hF_irred M_RF hF0 hk0 hk_lt 0 ρ hnorm0]
    omega
  have hCen_C := centraliser_eq_range_of_isMRD_lt hσ hF_monic hF_irred M_RF C_mat hMRD_C hd_lt
  obtain ⟨eCen⟩ := centraliser_ringEquiv_center hσ hF_monic hF_irred M_RF C_mat hCen_C
  let φ_base : L → Matrix (Fin n) (Fin n) (CenterSubalgebra σ F_poly) :=
    fun c ↦ M_RF (baseHom (centralSkewPoly σ F_poly) c)
  have hφ_inj : Function.Injective φ_base :=
    M_RF.injective.comp (RingHom.injective (baseHom (centralSkewPoly σ F_poly)))
  let B_set : Set (Matrix (Fin n) (Fin n) (CenterSubalgebra σ F_poly)) := Set.range φ_base
  have hB_le : B_set ⊆ (leftIdealiser C_mat : Set _) := by
    rintro _ ⟨c, rfl⟩ X hX
    rw [← SetLike.mem_coe, hC_coe] at hX; obtain ⟨a, ha, rfl⟩ := hX
    rw [← map_mul]; refine ⟨baseHom (centralSkewPoly σ F_poly) c * a, ?_, rfl⟩
    change a ∈ sheekeyCode σ F_poly k 0 ρ at ha
    change baseHom (centralSkewPoly σ F_poly) c * a ∈ sheekeyCode σ F_poly k 0 ρ
    rw [mem_sheekeyCode_def] at ha ⊢; obtain ⟨w, rfl⟩ := ha
    refine ⟨fun i ↦ c * w i, ?_⟩; rw [← quotMk_C, ← map_mul]; congr 1
    simp only [mul_add, ← mul_assoc, ← C_mul, Finset.mul_sum, zero_mul, map_zero, mul_zero]
  have hcardB : Nat.card (leftIdealiser C_mat : Set (Matrix (Fin n) (Fin n)
      (CenterSubalgebra σ F_poly))) ≤ Nat.card B_set := by
    have heq_set : Nat.card (leftIdealiser C_mat : Set (Matrix (Fin n) (Fin n)
        (CenterSubalgebra σ F_poly))) = Nat.card (leftIdealiser C_mat) :=
      Nat.card_congr ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    dsimp only [B_set]
    rw [Nat.card_congr (Equiv.ofInjective φ_base hφ_inj).symm, hcardL, heq_set,
      Nat.card_congr (leftIdealiserRingEquivOfIsCodeEquiv hEq').toEquiv, hL.2.1]
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hcardB
  have hB_eq : B_set = (leftIdealiser C_mat : Set _) :=
    Set.eq_of_subset_of_ncard_le hB_le hcardB (Set.toFinite _)
  have hL_C : ∀ A : Matrix (Fin n) (Fin n) (CenterSubalgebra σ F_poly),
      A ∈ leftIdealiser C_mat ↔ ∀ a ∈ S, M_RF.symm A * a ∈ S := fun A ↦ by
    simp only [mem_leftIdealiser_iff, AddSubgroup.mem_map, C_mat]
    exact ⟨fun h a ha ↦ by
        obtain ⟨b, hb, hba⟩ := h (M_RF a) ⟨a, ha, rfl⟩
        have heq : M_RF.symm A * a = b :=
          M_RF.injective (by rw [map_mul, M_RF.apply_symm_apply]; exact hba.symm)
        exact heq ▸ hb,
      fun h _ ⟨a, ha, haX⟩ ↦ ⟨M_RF.symm A * a, h a ha, by
        rw [← haX]; change M_RF (M_RF.symm A * a) = A * M_RF a
        rw [map_mul, M_RF.apply_symm_apply]⟩⟩
  have hR_S : ∀ u : SkewQuotRing σ F_poly,
      (∀ a ∈ S, u * a ∈ S) ↔ ∃ c ∈ (⊤ : Subring L), u = baseHom (centralSkewPoly σ F_poly) c :=
    fun u ↦ by
      have hu1 : (∀ a ∈ S, u * a ∈ S) ↔ M_RF u ∈ (leftIdealiser C_mat : Set _) := by
        change _ ↔ M_RF u ∈ leftIdealiser C_mat
        rw [hL_C]; simp [M_RF.symm_apply_apply]
      rw [hu1, ← hB_eq]
      exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, trivial, (M_RF.injective hc).symm⟩,
        fun ⟨c, _, hc⟩ ↦ ⟨c, by rw [hc]⟩⟩
  obtain ⟨eZ⟩ := codeCentre_ringEquiv_of_subring hσ hF_monic hF_irred M_RF C_mat S ⊤
    hL_C hR_S hCen_C
  have hcardE : Nat.card (CenterSubalgebra σ F_poly) = p ^ (s * e) := by
    rw [Nat.card_eq_fintype_card, card_centerSubalgebra hσ hF_monic hF_irred, hF_card, ← pow_mul,
      mul_comm]
  have hcardF : Nat.card F = p ^ e := by rw [Nat.card_eq_fintype_card, hF_card]
  exact ⟨hL, hR,
    isField_card_galois_of_ringEquiv ((centraliserRingEquivOfIsCodeEquiv hEq' h1_C h1).symm.trans
      eCen) p (s * e) (Nat.mul_pos (pos_natDeg hF_monic hF_irred) he) hcardE,
    isField_card_galois_of_ringEquiv ((codeCentreRingEquivOfIsCodeEquiv hEq' h1_C h1).symm.trans
      (eZ.trans Subring.topEquiv)) p e he hcardF⟩

private lemma finrank_zmod_eq_mul {F L : Type*} [Field F] [Fintype F] [Field L] [Finite L]
    [Algebra F L] {p e : ℕ} [Fact p.Prime] (hF_card : Fintype.card F = p ^ e)
    [Algebra (ZMod p) L] :
    Module.finrank (ZMod p) L = Module.finrank F L * e :=
  let _ := Fintype.ofFinite L
  Nat.pow_right_injective (Fact.out : Nat.Prime p).one_lt (by
    calc p ^ Module.finrank (ZMod p) L
        = Fintype.card (ZMod p) ^ Module.finrank (ZMod p) L := by rw [ZMod.card p]
      _ = Fintype.card L := (Module.card_eq_pow_finrank (K := ZMod p) (V := L)).symm
      _ = Fintype.card F ^ Module.finrank F L := Module.card_eq_pow_finrank (K := F) (V := L)
      _ = p ^ (Module.finrank F L * e) := by rw [hF_card, ← pow_mul, mul_comm])

private lemma gt_half_L {F L : Type*} [Field F] [Fintype F]
    [Field L] [Finite L] [Algebra F L] {p e h : ℕ} [Fact p.Prime] (he : 0 < e)
    (hF_card : Fintype.card F = p ^ e) {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (hF0 : F_poly.coeff 0 ≠ 0) {k : ℕ} (hk_gt : Module.finrank F L / 2 < k)
    (hk_le : k ≤ Module.finrank F L - 1)
    (hsnk : 1 < F_poly.natDegree * (Module.finrank F L - k)) {η : L} (hη : η ≠ 0)
    (ρ : L ≃+* L) (hρ_pow : ∀ y : L, ρ y = y ^ (p ^ h))
    (hnorm : let K := fixSubfield F ρ; let _ : Algebra K L := Algebra.compHom L K.subtype
      Algebra.norm K η * Algebra.norm K ((-1 : F) ^ (F_poly.natDegree * k *
        (Module.finrank F L - 1)) * F_poly.coeff 0 ^ k) ≠ 1)
    (M_RF : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix (Fin (Module.finrank F L))
        (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))
    (C' : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      AddSubgroup (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
        (CenterSubalgebra σ F_poly)))
    (hEquiv : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      IsCodeEquiv (M_RF '' (sheekeyCode σ F_poly k η ρ : Set (SkewQuotRing σ F_poly)))
        (C' : Set (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
          (CenterSubalgebra σ F_poly)))) :
    let n := Module.finrank F L
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
    IsField (leftIdealiser C') ∧ Nat.card (leftIdealiser C') = p ^ (Nat.gcd (n * e) h) ∧
      Nonempty (leftIdealiser C' ≃+* GaloisField p (Nat.gcd (n * e) h)) := by
  classical
  let n := Module.finrank F L
  obtain ⟨hk0, hk_lt, hnk1, hnk_half⟩ : 0 < k ∧ k < n ∧ 1 ≤ n - k ∧ n - k ≤ n / 2 := by omega
  have _ : CharP F p := charP_of_card_eq_prime_pow hF_card
  have _ : CharP L p :=
    (RingHom.charP_iff (algebraMap F L) (RingHom.injective _) p).mp inferInstance
  let _ : Algebra (ZMod p) L := _root_.ZMod.algebra L p
  have hm_deg : Module.finrank (ZMod p) L = n * e := finrank_zmod_eq_mul hF_card
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
  have _ := finite_skewQuotRing hσ hF_monic
  have _ : Finite (CenterSubalgebra σ F_poly) := Subtype.finite
  let _ := Fintype.ofFinite (CenterSubalgebra σ F_poly); let _ := Fintype.ofFinite L
  have _ : Finite (leftIdealiser C') := Subtype.finite
  let S := sheekeyCode σ F_poly k η ρ; let C_mat := S.map M_RF.toAddMonoidHom
  obtain ⟨_, hEq'⟩ := gt_half_map_image hσ hF_monic hF_irred M_RF S C' hEquiv
  let _ := adjointAlgebra hσ hF_monic hF_irred hF0
  obtain ⟨M_RFhat⟩ := exists_algEquiv_reciprocal_over_center hσ hF_monic hF_irred hF0
  have hdual_eq := isCodeEquiv_dualCode_sheekeyCode hσ hF_monic hF_irred hF0 hk0 hk_lt η ρ
    M_RF M_RFhat
  let η_dual := ρ.symm (η * algebraMap F L (F_poly.coeff 0))
  have hη_dual : η_dual ≠ 0 :=
    (map_ne_zero ρ.symm).mpr (mul_ne_zero hη ((map_ne_zero _).mpr hF0))
  let S_dual := sheekeyCode σ (reciprocalPoly F_poly) (n - k) η_dual ρ.symm
  obtain ⟨_, _, hEq_dual'⟩ :=
    gt_half_dual_equiv hσ hF_monic hF_irred hF0 M_RF M_RFhat S S_dual hdual_eq
  obtain ⟨m_neg, hm_neg_gcd, _, hm_neg_eq⟩ :=
    exists_frobenius_pow_of_zpow (L := L) (p := p) (-(h : ℤ))
  have hm_neg_gcd' : Nat.gcd (n * e) m_neg = Nat.gcd (n * e) h := by
    rw [← hm_deg, hm_neg_gcd, Int.gcd_neg, Int.gcd_natCast_natCast]
  have hρ_symm_pow : ∀ y : L, ρ.symm y = y ^ (p ^ m_neg) := fun y ↦ by
    let τ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) L
    have hτ_pow (a : ℕ) (x : L) : (τ ^ a) x = x ^ (p ^ a) := by
      rw [frobeniusAlgEquiv_pow_apply, ZMod.card p]
    have hρ_alg : zmodAlgEquivOfPow (p := p) ρ = τ ^ h := by
      ext x; change ρ x = (τ ^ h) x; rw [hρ_pow x, hτ_pow]
    have hρ_symm : ρ.symm y = (τ ^ (-(h : ℤ))) y := by
      have h2 : ρ ((τ ^ (-(h : ℤ))) y) = y := by
        change (zmodAlgEquivOfPow (p := p) ρ) ((τ ^ (-(h : ℤ))) y) = y
        rw [hρ_alg, ← zpow_natCast, ← AlgEquiv.mul_apply, zpow_neg, mul_inv_cancel,
          AlgEquiv.one_apply]
      exact ρ.symm_apply_eq.mpr h2.symm
    change ρ.symm y = _
    rw [hρ_symm]
    change (τ ^ (-(h : ℤ))).toRingEquiv y = _
    rw [hm_neg_eq]; exact hτ_pow m_neg y
  have hnorm_dual := norm_dual_sheekeyCode_ne_one hF_monic hF0 hk_le η ρ hnorm
  obtain ⟨eL_dual⟩ := leftIdealiser_map_ringEquiv hσ (reciprocalPoly_monic hF0)
    (reciprocalPoly_irreducible hF_irred hF0) M_RFhat.toRingEquiv S_dual
    (fixPointsSubring ρ.symm)
    (leftIdealiser_sheekeyCode_ne_zero hσ (reciprocalPoly_monic hF0)
      (reciprocalPoly_irreducible hF_irred hF0) (reciprocalPoly_coeff_zero_ne_zero hF_monic hF0)
      hnk1 hnk_half (by rw [reciprocalPoly_natDegree hF0]; exact hsnk) hη_dual ρ.symm hnorm_dual)
  have eL_dual_mat : leftIdealiser (dualAddSubgroup C_mat) ≃+* fixPointsSubring ρ.symm :=
    (leftIdealiserRingEquivOfIsCodeEquiv hEq_dual').symm.trans eL_dual
  have hfL_dual : IsField (leftIdealiser (dualAddSubgroup C_mat)) :=
    @MulEquiv.isField _ _ _ _ (isField_fixPointsSubring ρ.symm) eL_dual_mat.toMulEquiv
  obtain ⟨eOppL⟩ := opp_ringEquiv_of_isField hfL_dual
  have eL : leftIdealiser C' ≃+* fixPointsSubring ρ.symm :=
    (leftIdealiserRingEquivOfIsCodeEquiv hEq').symm.trans
      ((leftIdealiserDualRingEquiv C_mat).trans (eOppL.trans eL_dual_mat))
  have hfL : IsField (leftIdealiser C') :=
    @MulEquiv.isField _ _ _ _ (isField_fixPointsSubring ρ.symm) eL.toMulEquiv
  have hcardL : Nat.card (leftIdealiser C') = p ^ Nat.gcd (n * e) h := by
    rw [Nat.card_congr eL.toEquiv]
    change Nat.card { x : L // ρ.symm x = x } = _
    rw [frobeniusZModPow_fixedField_card hm_deg ρ.symm hρ_symm_pow, hm_neg_gcd']
  have hgcdL_pos : 0 < Nat.gcd (n * e) h :=
    Nat.gcd_pos_of_pos_left h (Nat.mul_pos Module.finrank_pos he)
  exact ⟨hfL, hcardL, ringEquiv_galoisField_of_card hfL p hgcdL_pos hcardL⟩

private lemma gt_half_R {F L : Type*} [Field F] [Fintype F]
    [Field L] [Finite L] [Algebra F L] {p e j h : ℕ} [Fact p.Prime] (he : 0 < e)
    (hF_card : Fintype.card F = p ^ e) {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    (hσ_pow : ∀ y : L, σ y = y ^ (p ^ (e * j)))
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (hF0 : F_poly.coeff 0 ≠ 0) {k : ℕ} (hk_gt : Module.finrank F L / 2 < k)
    (hk_le : k ≤ Module.finrank F L - 1)
    (hsnk : 1 < F_poly.natDegree * (Module.finrank F L - k)) {η : L} (hη : η ≠ 0)
    (ρ : L ≃+* L) (hρ_pow : ∀ y : L, ρ y = y ^ (p ^ h))
    (hnorm : let K := fixSubfield F ρ; let _ : Algebra K L := Algebra.compHom L K.subtype
      Algebra.norm K η * Algebra.norm K ((-1 : F) ^ (F_poly.natDegree * k *
        (Module.finrank F L - 1)) * F_poly.coeff 0 ^ k) ≠ 1)
    (M_RF : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix (Fin (Module.finrank F L))
        (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))
    (C' : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      AddSubgroup (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
        (CenterSubalgebra σ F_poly)))
    (hEquiv : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      IsCodeEquiv (M_RF '' (sheekeyCode σ F_poly k η ρ : Set (SkewQuotRing σ F_poly)))
        (C' : Set (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
          (CenterSubalgebra σ F_poly)))) :
    let n := Module.finrank F L; let s := F_poly.natDegree
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
    IsField (rightIdealiser C') ∧
      Nat.card (rightIdealiser C') = p ^ (Int.gcd (n * e) (s * k * e * j - h)) ∧
      Nonempty (rightIdealiser C' ≃+* GaloisField p (Int.gcd (n * e) (s * k * e * j - h))) := by
  classical
  let n := Module.finrank F L; let s := F_poly.natDegree
  have hk0 : 0 < k := by omega
  have hk_lt : k < n := by omega
  have hnk1 : 1 ≤ n - k := by omega
  have hnk_half : n - k ≤ n / 2 := by omega
  have _ : CharP F p := charP_of_card_eq_prime_pow hF_card
  have _ : CharP L p :=
    (RingHom.charP_iff (algebraMap F L) (RingHom.injective _) p).mp inferInstance
  let _ : Algebra (ZMod p) L := _root_.ZMod.algebra L p
  have hm_deg : Module.finrank (ZMod p) L = n * e := finrank_zmod_eq_mul hF_card
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
  have _ := finite_skewQuotRing hσ hF_monic
  have _ : Finite (CenterSubalgebra σ F_poly) := Subtype.finite
  let _ := Fintype.ofFinite (CenterSubalgebra σ F_poly); let _ := Fintype.ofFinite L
  have _ : Finite (rightIdealiser C') := Subtype.finite
  let S := sheekeyCode σ F_poly k η ρ; let C_mat := S.map M_RF.toAddMonoidHom
  obtain ⟨_, hEq'⟩ := gt_half_map_image hσ hF_monic hF_irred M_RF S C' hEquiv
  let _ := adjointAlgebra hσ hF_monic hF_irred hF0
  obtain ⟨M_RFhat⟩ := exists_algEquiv_reciprocal_over_center hσ hF_monic hF_irred hF0
  have hdual_eq := isCodeEquiv_dualCode_sheekeyCode hσ hF_monic hF_irred hF0 hk0 hk_lt η ρ
    M_RF M_RFhat
  let η_dual := ρ.symm (η * algebraMap F L (F_poly.coeff 0))
  have hη_dual : η_dual ≠ 0 :=
    (map_ne_zero ρ.symm).mpr (mul_ne_zero hη ((map_ne_zero _).mpr hF0))
  let S_dual := sheekeyCode σ (reciprocalPoly F_poly) (n - k) η_dual ρ.symm
  let C_dual := S_dual.map M_RFhat.toAddMonoidHom
  obtain ⟨_, hEq_dual, hEq_dual'⟩ :=
    gt_half_dual_equiv hσ hF_monic hF_irred hF0 M_RF M_RFhat S S_dual hdual_eq
  obtain ⟨m_neg, _, hm_neg_dvd, hm_neg_eq⟩ :=
    exists_frobenius_pow_of_zpow (L := L) (p := p) (-(h : ℤ))
  have hρ_symm_pow : ∀ y : L, ρ.symm y = y ^ (p ^ m_neg) := fun y ↦ by
    let τ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) L
    have hτ_pow (a : ℕ) (x : L) : (τ ^ a) x = x ^ (p ^ a) := by
      rw [frobeniusAlgEquiv_pow_apply, ZMod.card p]
    have hρ_alg : zmodAlgEquivOfPow (p := p) ρ = τ ^ h := by
      ext x; change ρ x = (τ ^ h) x; rw [hρ_pow x, hτ_pow]
    have hρ_symm : ρ.symm y = (τ ^ (-(h : ℤ))) y := by
      have h2 : ρ ((τ ^ (-(h : ℤ))) y) = y := by
        change (zmodAlgEquivOfPow (p := p) ρ) ((τ ^ (-(h : ℤ))) y) = y
        rw [hρ_alg, ← zpow_natCast, ← AlgEquiv.mul_apply, zpow_neg, mul_inv_cancel,
          AlgEquiv.one_apply]
      exact ρ.symm_apply_eq.mpr h2.symm
    change ρ.symm y = _
    rw [hρ_symm]
    change (τ ^ (-(h : ℤ))).toRingEquiv y = _
    rw [hm_neg_eq]; exact hτ_pow m_neg y
  have hnorm_dual := norm_dual_sheekeyCode_ne_one hF_monic hF0 hk_le η ρ hnorm
  let _ := fieldCenterSubalgebra hσ (reciprocalPoly_monic hF0)
    (reciprocalPoly_irreducible hF_irred hF0)
  obtain ⟨M_RFhat'⟩ := exists_algEquiv_matrix_skewQuot hσ (reciprocalPoly_monic hF0)
    (reciprocalPoly_irreducible hF_irred hF0) (reciprocalPoly_coeff_zero_ne_zero hF_monic hF0)
  let C'_dual := S_dual.map M_RFhat'.toAddMonoidHom
  have hC'_dual_coe : (C'_dual : Set (Matrix (Fin n) (Fin n)
      (CenterSubalgebra σ (reciprocalPoly F_poly)))) = M_RFhat' '' (S_dual : Set _) := by
    ext X; simp [C'_dual]
  have hdual_LR := sheekeyCode_nuclearParameters_le_half_LR he hF_card hσ hσ_pow
    (reciprocalPoly_monic hF0) (reciprocalPoly_irreducible hF_irred hF0)
    (reciprocalPoly_coeff_zero_ne_zero hF_monic hF0) hnk1 hnk_half
    (by rw [reciprocalPoly_natDegree hF0]; exact hsnk) hη_dual ρ.symm hρ_symm_pow hnorm_dual
    M_RFhat' C'_dual (hC'_dual_coe ▸ isCodeEquiv_refl _)
  let Φ := M_RFhat.toRingEquiv.symm.trans M_RFhat'.toRingEquiv
  have hΦ_mem : ∀ X, X ∈ C_dual ↔ Φ X ∈ C'_dual := fun X ↦ by
    simp only [C_dual, C'_dual, AddSubgroup.mem_map]
    refine ⟨fun ⟨a, ha, haX⟩ ↦ ⟨a, ha, ?_⟩, fun ⟨a, ha, haX⟩ ↦ ⟨a, ha, ?_⟩⟩
    · change M_RFhat' a = Φ X
      have ha' : M_RFhat a = X := haX
      simp [Φ, ← ha']
    · change M_RFhat a = X
      have ha' : M_RFhat' a = Φ X := haX
      have h' := congrArg M_RFhat'.symm ha'
      simp only [Φ, RingEquiv.trans_apply] at h'
      change M_RFhat'.symm (M_RFhat' a) = M_RFhat'.symm (M_RFhat' (M_RFhat.symm X)) at h'
      rw [M_RFhat'.symm_apply_apply, M_RFhat'.symm_apply_apply] at h'
      have h'' := congrArg M_RFhat h'
      rwa [M_RFhat.apply_symm_apply] at h''
  have eΦ : rightIdealiser C_dual ≃+* rightIdealiser C'_dual :=
    { toFun := fun A ↦ ⟨Φ A.1, fun Y hY ↦ by
        have hX : Φ.symm Y ∈ C_dual := (hΦ_mem _).mpr (by simpa using hY)
        have hmul : Φ (Φ.symm Y * A.1) ∈ C'_dual := (hΦ_mem _).mp (A.2 _ hX)
        simpa [map_mul, Φ.apply_symm_apply] using hmul⟩
      invFun := fun B ↦ ⟨Φ.symm B.1, fun X hX ↦ by
        have hmul : Φ (X * Φ.symm B.1) ∈ C'_dual := by
          rw [map_mul, Φ.apply_symm_apply]; exact B.2 (Φ X) ((hΦ_mem X).mp hX)
        exact (hΦ_mem _).mpr hmul⟩
      left_inv := fun A ↦ Subtype.ext (Φ.symm_apply_apply A.1)
      right_inv := fun B ↦ Subtype.ext (Φ.apply_symm_apply B.1)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul Φ _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add Φ _ _) }
  have eR_dual_equiv : rightIdealiser (dualAddSubgroup C_mat) ≃+* rightIdealiser C'_dual :=
    (rightIdealiserRingEquivOfIsCodeEquiv hEq_dual').symm.trans eΦ
  have hfR_dual : IsField (rightIdealiser (dualAddSubgroup C_mat)) :=
    @MulEquiv.isField _ _ _ _ hdual_LR.2.1 eR_dual_equiv.toMulEquiv
  obtain ⟨eOppR⟩ := opp_ringEquiv_of_isField hfR_dual
  have eR : rightIdealiser C' ≃+* rightIdealiser C'_dual :=
    (rightIdealiserRingEquivOfIsCodeEquiv hEq').symm.trans
      ((rightIdealiserDualRingEquiv C_mat).trans (eOppR.trans eR_dual_equiv))
  have hfR : IsField (rightIdealiser C') := @MulEquiv.isField _ _ _ _ hdual_LR.2.1 eR.toMulEquiv
  have hgcd_eq : Int.gcd ((Module.finrank F L : ℤ) * e)
      (((reciprocalPoly F_poly).natDegree : ℤ) * ↑(n - k) * e * j - m_neg) =
      Int.gcd (n * e) (s * k * e * j - h) := by
    rw [reciprocalPoly_natDegree hF0]
    have hdiv : ((n * e : ℕ) : ℤ) ∣
        ((s * (n - k) * e * j : ℕ) - (m_neg : ℤ)) + ((s * k * e * j : ℕ) - (h : ℤ)) := by
      have hm_div : ((n * e : ℕ) : ℤ) ∣ (m_neg : ℤ) + (h : ℤ) := by
        rw [← hm_deg, ← sub_neg_eq_add]; exact hm_neg_dvd
      rcases hm_div with ⟨q, hq⟩
      refine ⟨(s * j : ℕ) - q, ?_⟩
      have hsub : ((s * (n - k) : ℕ) : ℤ) + ((s * k : ℕ) : ℤ) = ((s * n : ℕ) : ℤ) := by
        exact_mod_cast (show s * (n - k) + s * k = s * n by
          rw [← Nat.mul_add, Nat.sub_add_cancel hk_lt.le])
      have hmul : ((n * e : ℕ) : ℤ) * ((s * j : ℕ) : ℤ) =
          (((s * (n - k) : ℕ) : ℤ) + ((s * k : ℕ) : ℤ)) * ((e * j : ℕ) : ℤ) := by
        rw [hsub]; push_cast; ring
      have hcalc : ((s * (n - k) * e * j : ℕ) - (m_neg : ℤ)) + ((s * k * e * j : ℕ) - (h : ℤ)) =
          ((n * e : ℕ) : ℤ) * ((s * j : ℕ) : ℤ) - ((n * e : ℕ) : ℤ) * q := by
        rw [hmul, ← hq]; push_cast; ring
      exact hcalc.trans (mul_sub _ _ _).symm
    rcases hdiv with ⟨q, hq⟩
    have hcast : ((s * (n - k) * e * j : ℕ) : ℤ) =
        (F_poly.natDegree : ℤ) * ↑(n - k) * e * j := by
      change ((F_poly.natDegree * (n - k) * e * j : ℕ) : ℤ) = _; push_cast; rfl
    have h1 : ((F_poly.natDegree : ℤ) * ↑(n - k) * e * j - (m_neg : ℤ)) =
        -((s * k * e * j : ℕ) - (h : ℤ)) + ((n * e : ℕ) : ℤ) * q := by
      rw [← hcast]; linarith
    rw [h1, show ((Module.finrank F L : ℤ) * e) = ((n * e : ℕ) : ℤ) from by push_cast; rfl,
      mul_comm ((n * e : ℕ) : ℤ) q, Int.gcd_comm, Int.gcd_add_mul_right_left,
      Int.gcd_comm, Int.gcd_neg]
    push_cast; rfl
  have hcardR : Nat.card (rightIdealiser C') = p ^ Int.gcd (n * e) (s * k * e * j - h) := by
    rw [Nat.card_congr eR.toEquiv, hdual_LR.2.2.1, hgcd_eq]
  have hgcdR_pos : 0 < Int.gcd (n * e) (s * k * e * j - h) :=
    Int.gcd_pos_iff.mpr (Or.inl (by exact_mod_cast (Nat.mul_pos Module.finrank_pos he).ne'))
  exact ⟨hfR, hcardR, ringEquiv_galoisField_of_card hfR p hgcdR_pos hcardR⟩

private lemma sheekeyCode_nuclearParameters_gt_half_LR {F L : Type*} [Field F] [Fintype F]
    [Field L] [Finite L] [Algebra F L] {p e j h : ℕ} [Fact p.Prime] (he : 0 < e)
    (hF_card : Fintype.card F = p ^ e) {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    (hσ_pow : ∀ y : L, σ y = y ^ (p ^ (e * j)))
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (hF0 : F_poly.coeff 0 ≠ 0) {k : ℕ} (hk_gt : Module.finrank F L / 2 < k)
    (hk_le : k ≤ Module.finrank F L - 1)
    (hsnk : 1 < F_poly.natDegree * (Module.finrank F L - k)) {η : L} (hη : η ≠ 0)
    (ρ : L ≃+* L) (hρ_pow : ∀ y : L, ρ y = y ^ (p ^ h))
    (hnorm : let K := fixSubfield F ρ; let _ : Algebra K L := Algebra.compHom L K.subtype
      Algebra.norm K η * Algebra.norm K ((-1 : F) ^ (F_poly.natDegree * k *
        (Module.finrank F L - 1)) * F_poly.coeff 0 ^ k) ≠ 1)
    (M_RF : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix (Fin (Module.finrank F L))
        (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))
    (C' : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      AddSubgroup (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
        (CenterSubalgebra σ F_poly)))
    (hEquiv : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      IsCodeEquiv (M_RF '' (sheekeyCode σ F_poly k η ρ : Set (SkewQuotRing σ F_poly)))
        (C' : Set (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
          (CenterSubalgebra σ F_poly)))) :
    let n := Module.finrank F L; let s := F_poly.natDegree
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
    (IsField (leftIdealiser C') ∧ Nat.card (leftIdealiser C') = p ^ (Nat.gcd (n * e) h) ∧
      Nonempty (leftIdealiser C' ≃+* GaloisField p (Nat.gcd (n * e) h))) ∧
    (IsField (rightIdealiser C') ∧
      Nat.card (rightIdealiser C') = p ^ (Int.gcd (n * e) (s * k * e * j - h)) ∧
      Nonempty (rightIdealiser C' ≃+* GaloisField p (Int.gcd (n * e) (s * k * e * j - h)))) :=
  ⟨gt_half_L he hF_card hσ hF_monic hF_irred hF0 hk_gt hk_le hsnk hη ρ hρ_pow hnorm M_RF C' hEquiv,
    gt_half_R he hF_card hσ hσ_pow hF_monic hF_irred hF0 hk_gt hk_le hsnk hη ρ hρ_pow hnorm M_RF C'
      hEquiv⟩

/-- **Theorem 5.18 (`th:parconstrsheekey2`), case `η ≠ 0`**: nuclear parameters for
`n / 2 < k ≤ n - 1` under the sharp repair `1 < s * (n - k)`. -/
theorem sheekeyCode_nuclearParameters_gt_half {F L : Type*} [Field F] [Fintype F]
    [Field L] [Finite L] [Algebra F L] {p e j h : ℕ} [Fact p.Prime] (he : 0 < e)
    (hF_card : Fintype.card F = p ^ e) {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    (hσ_pow : ∀ y : L, σ y = y ^ (p ^ (e * j))) {F_poly : Polynomial F}
    (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0)
    {k : ℕ} (hk_gt : Module.finrank F L / 2 < k) (hk_le : k ≤ Module.finrank F L - 1)
    (hsnk : 1 < F_poly.natDegree * (Module.finrank F L - k)) {η : L} (hη : η ≠ 0)
    (ρ : L ≃+* L) (hρ_pow : ∀ y : L, ρ y = y ^ (p ^ h))
    (hnorm : let K := fixSubfield F ρ; let _ : Algebra K L := Algebra.compHom L K.subtype
      Algebra.norm K η * Algebra.norm K ((-1 : F) ^ (F_poly.natDegree * k *
        (Module.finrank F L - 1)) * F_poly.coeff 0 ^ k) ≠ 1)
    (M_RF : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix (Fin (Module.finrank F L))
        (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))
    (C' : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      AddSubgroup (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
        (CenterSubalgebra σ F_poly)))
    (hEquiv : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      IsCodeEquiv (M_RF '' (sheekeyCode σ F_poly k η ρ : Set (SkewQuotRing σ F_poly)))
        (C' : Set (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
          (CenterSubalgebra σ F_poly))))
    (h1 : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      (1 : Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
        (CenterSubalgebra σ F_poly)) ∈ C') :
    let n := Module.finrank F L; let s := F_poly.natDegree
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
    (IsField (leftIdealiser C') ∧ Nat.card (leftIdealiser C') = p ^ (Nat.gcd (n * e) h) ∧
      Nonempty (leftIdealiser C' ≃+* GaloisField p (Nat.gcd (n * e) h))) ∧
    (IsField (rightIdealiser C') ∧
      Nat.card (rightIdealiser C') = p ^ (Int.gcd (n * e) (s * k * e * j - h)) ∧
      Nonempty (rightIdealiser C' ≃+* GaloisField p (Int.gcd (n * e) (s * k * e * j - h)))) ∧
    (IsField (centraliser C') ∧ Nat.card (centraliser C') = p ^ (s * e) ∧
      Nonempty (centraliser C' ≃+* GaloisField p (s * e))) ∧
    (IsField (codeCentre C') ∧ Nat.card (codeCentre C') = p ^ (Nat.gcd e h) ∧
      Nonempty (codeCentre C' ≃+* GaloisField p (Nat.gcd e h))) := by
  classical
  have hLR := sheekeyCode_nuclearParameters_gt_half_LR he hF_card hσ hσ_pow hF_monic hF_irred hF0
    hk_gt hk_le hsnk hη ρ hρ_pow hnorm M_RF C' hEquiv
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
  let u_gen := (isUnit_gen_skewQuotRing σ hF0).unit
  let S := sheekeyCode σ F_poly k η ρ
  let S₁ := S.map (AddMonoidHom.mulRight (↑u_gen⁻¹ : SkewQuotRing σ F_poly))
  let C_mat := S.map M_RF.toAddMonoidHom
  let C₁ := S₁.map M_RF.toAddMonoidHom
  have hS_eq : (S : Set (SkewQuotRing σ F_poly)) =
      (fun x ↦ x * u_gen.1) '' (S₁ : Set (SkewQuotRing σ F_poly)) := by
    ext x; simp only [Set.mem_image, SetLike.mem_coe, AddSubgroup.mem_map,
      AddMonoidHom.mulRight_apply, S₁]
    refine ⟨fun hx ↦ ⟨x * ↑u_gen⁻¹, ⟨x, hx, rfl⟩, by
      rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]⟩,
      by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; rw [mul_assoc, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, mul_one]; exact ha⟩
  have hEq_S1 : IsCodeEquiv (M_RF '' (S : Set (SkewQuotRing σ F_poly)))
      (M_RF '' (S₁ : Set (SkewQuotRing σ F_poly))) := by
    rw [hS_eq]; refine isCodeEquiv_symm ⟨1, Units.map M_RF.toMonoidHom u_gen, RingEquiv.refl _, ?_⟩
    ext X; simp only [Set.mem_image, Units.val_one, one_mul, Units.coe_map, RingEquiv.coe_refl,
      Matrix.map_id]
    exact ⟨(by
        rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨M_RF a, ⟨a, ha, rfl⟩, (map_mul M_RF a u_gen.1).symm⟩),
      (by
        rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨a * u_gen.1, ⟨a, ha, rfl⟩, map_mul M_RF a u_gen.1⟩)⟩
  have hC1_coe : (C₁ : Set (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
      (CenterSubalgebra σ F_poly))) = M_RF '' (S₁ : Set _) := by
    ext X; simp only [SetLike.mem_coe, AddSubgroup.mem_map, Set.mem_image, C₁]; rfl
  have hC_coe : (C_mat : Set (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
      (CenterSubalgebra σ F_poly))) = M_RF '' (S : Set _) := by
    ext X; simp only [SetLike.mem_coe, AddSubgroup.mem_map, Set.mem_image, C_mat]; rfl
  have hEq' : IsCodeEquiv (C₁ : Set (Matrix (Fin (Module.finrank F L))
      (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))) (C' : Set (Matrix
      (Fin (Module.finrank F L)) (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))) := by
    rw [hC1_coe]; exact isCodeEquiv_trans (isCodeEquiv_symm hEq_S1) hEquiv
  have hk0 : 0 < k := by omega
  have hk_lt : k < Module.finrank F L := by omega
  have hsk_gt : 1 < F_poly.natDegree * k :=
    hsnk.trans_le (Nat.mul_le_mul_left _ (by omega))
  have h1_S1 : (1 : SkewQuotRing σ F_poly) ∈ S₁ :=
    ⟨gen (centralSkewPoly σ F_poly), gen_mem_sheekeyCode F_poly hsk_gt η ρ, by
      change gen (centralSkewPoly σ F_poly) * ↑u_gen⁻¹ = 1
      rw [← (isUnit_gen_skewQuotRing σ hF0).unit_spec, ← Units.val_mul, mul_inv_cancel,
        Units.val_one]⟩
  have h1_C1 : (1 : Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
      (CenterSubalgebra σ F_poly)) ∈ C₁ := ⟨1, h1_S1, map_one M_RF⟩
  have _ := finite_skewQuotRing hσ hF_monic
  have _ : Finite (CenterSubalgebra σ F_poly) := Subtype.finite
  let _ := Fintype.ofFinite (CenterSubalgebra σ F_poly); let _ := Fintype.ofFinite L
  have _ : Finite (centraliser C') := Subtype.finite
  have _ : Finite (codeCentre C') := Subtype.finite
  have _ : CharP F p := charP_of_card_eq_prime_pow hF_card
  have _ : CharP L p :=
    (RingHom.charP_iff (algebraMap F L) (RingHom.injective _) p).mp inferInstance
  have hMRD₁ : IsMRDCode (C₁ : Set (Matrix (Fin (Module.finrank F L))
      (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))) := by
    rw [hC1_coe]
    exact (isCodeEquiv_symm hEq_S1 |> isMRDCode_iff_of_isCodeEquiv).mpr
      (sheekeyCode_isMRDCode hσ hF_monic hF_irred M_RF hF0 hk0 hk_lt η ρ hnorm)
  have hd_lt : minRankDist (C₁ : Set (Matrix (Fin (Module.finrank F L))
      (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))) < Module.finrank F L := by
    have hdist_eq : minRankDist (M_RF '' (S : Set (SkewQuotRing σ F_poly))) =
        minRankDist (M_RF '' (S₁ : Set (SkewQuotRing σ F_poly))) :=
      minRankDist_eq_of_isCodeEquiv hEq_S1
    rw [hC1_coe, ← hdist_eq,
      sheekeyCode_minRankDist hσ hF_monic hF_irred M_RF hF0 hk0 hk_lt η ρ hnorm]
    omega
  have hCen_C1 := centraliser_eq_range_of_isMRD_lt hσ hF_monic hF_irred M_RF C₁ hMRD₁ hd_lt
  obtain ⟨eCen⟩ := centraliser_ringEquiv_center hσ hF_monic hF_irred M_RF C₁ hCen_C1
  let φ_base : fixPointsSubring ρ → Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
      (CenterSubalgebra σ F_poly) :=
    fun c ↦ M_RF (baseHom (centralSkewPoly σ F_poly) c.1)
  have hφ_inj : Function.Injective φ_base :=
    M_RF.injective.comp ((RingHom.injective (baseHom (centralSkewPoly σ F_poly))).comp
      Subtype.coe_injective)
  let B_set : Set (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
      (CenterSubalgebra σ F_poly)) := Set.range φ_base
  have hB_le_C : B_set ⊆ (leftIdealiser C_mat : Set _) := by
    rintro _ ⟨⟨c, hc⟩, rfl⟩ X hX
    rw [← SetLike.mem_coe, hC_coe] at hX; obtain ⟨a, ha, rfl⟩ := hX
    rw [← map_mul]; refine ⟨baseHom (centralSkewPoly σ F_poly) c * a, ?_, rfl⟩
    change a ∈ sheekeyCode σ F_poly k η ρ at ha
    change baseHom (centralSkewPoly σ F_poly) c * a ∈ sheekeyCode σ F_poly k η ρ
    rw [mem_sheekeyCode_def] at ha ⊢; obtain ⟨w, rfl⟩ := ha
    refine ⟨fun i ↦ c * w i, ?_⟩; rw [← quotMk_C, ← map_mul]; congr 1
    simp only [mul_add, ← mul_assoc, ← C_mul, Finset.mul_sum]
    rw [show ρ (c * w 0) = c * ρ (w 0) by rw [map_mul, show ρ c = c from hc]]; ring_nf
  have hB_le_C1 : B_set ⊆ (leftIdealiser C₁ : Set _) := by
    rintro A hA X hX
    rw [← SetLike.mem_coe, hC1_coe] at hX; obtain ⟨a, ha, rfl⟩ := hX
    obtain ⟨b, hb, rfl⟩ := ha
    have hmul : A * M_RF b ∈ C_mat := hB_le_C hA (M_RF b) ⟨b, hb, rfl⟩
    obtain ⟨d, hd, hd_eq⟩ := hmul
    change M_RF d = A * M_RF b at hd_eq
    refine ⟨d * ↑u_gen⁻¹, ⟨d, hd, rfl⟩, ?_⟩
    change M_RF (d * ↑u_gen⁻¹) = A * M_RF (b * ↑u_gen⁻¹)
    rw [map_mul, hd_eq, map_mul, Matrix.mul_assoc]
  have _ : Algebra (ZMod p) L := _root_.ZMod.algebra L p
  have hm_deg : Module.finrank (ZMod p) L = Module.finrank F L * e := finrank_zmod_eq_mul hF_card
  have hcard_fix : Nat.card (fixPointsSubring ρ) = p ^ Nat.gcd (Module.finrank F L * e) h :=
    frobeniusZModPow_fixedField_card hm_deg ρ hρ_pow
  have hcardB : Nat.card (leftIdealiser C₁ : Set (Matrix (Fin (Module.finrank F L))
      (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))) ≤ Nat.card B_set := by
    have heq_set : Nat.card (leftIdealiser C₁ : Set (Matrix (Fin (Module.finrank F L))
        (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))) = Nat.card (leftIdealiser C₁) :=
      Nat.card_congr ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    dsimp only [B_set]
    rw [Nat.card_congr (Equiv.ofInjective φ_base hφ_inj).symm, hcard_fix, heq_set,
      Nat.card_congr (leftIdealiserRingEquivOfIsCodeEquiv hEq').toEquiv, hLR.1.2.1]
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hcardB
  have hB_eq : B_set = (leftIdealiser C₁ : Set _) :=
    Set.eq_of_subset_of_ncard_le hB_le_C1 hcardB (Set.toFinite _)
  have hL_C1 : ∀ A : Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
      (CenterSubalgebra σ F_poly),
      A ∈ leftIdealiser C₁ ↔ ∀ a ∈ S₁, M_RF.symm A * a ∈ S₁ := fun A ↦ by
    simp only [mem_leftIdealiser_iff, AddSubgroup.mem_map, C₁]
    exact ⟨fun h a ha ↦ by
        obtain ⟨b, hb, hba⟩ := h (M_RF a) ⟨a, ha, rfl⟩
        change M_RF b = A * M_RF a at hba
        have heq : M_RF.symm A * a = b :=
          M_RF.injective (by rw [map_mul, M_RF.apply_symm_apply]; exact hba.symm)
        exact heq ▸ hb,
      fun h _ ⟨a, ha, haX⟩ ↦ ⟨M_RF.symm A * a, h a ha, by
        rw [← haX]; change M_RF (M_RF.symm A * a) = A * M_RF a
        rw [map_mul, M_RF.apply_symm_apply]⟩⟩
  have hR_S1 : ∀ u : SkewQuotRing σ F_poly,
      (∀ a ∈ S₁, u * a ∈ S₁) ↔ ∃ c ∈ fixPointsSubring ρ, u = baseHom (centralSkewPoly σ F_poly) c :=
    fun u ↦ by
      have hu1 : (∀ a ∈ S₁, u * a ∈ S₁) ↔ M_RF u ∈ (leftIdealiser C₁ : Set _) := by
        change _ ↔ M_RF u ∈ leftIdealiser C₁
        rw [hL_C1]; simp [M_RF.symm_apply_apply]
      rw [hu1, ← hB_eq]
      exact ⟨fun ⟨⟨c, hc⟩, heq⟩ ↦ ⟨c, hc, (M_RF.injective heq).symm⟩,
        fun ⟨c, hc, heq⟩ ↦ ⟨⟨c, hc⟩, by rw [heq]⟩⟩
  obtain ⟨eZ⟩ := codeCentre_ringEquiv_of_subring hσ hF_monic hF_irred M_RF C₁ S₁
    (fixPointsSubring ρ) hL_C1 hR_S1 hCen_C1
  have hcardE : Nat.card (CenterSubalgebra σ F_poly) = p ^ (F_poly.natDegree * e) := by
    rw [Nat.card_eq_fintype_card, card_centerSubalgebra hσ hF_monic hF_irred, hF_card, ← pow_mul,
      mul_comm]
  have eZ_field : codeCentre C' ≃+* fixSubfield F ρ :=
    (codeCentreRingEquivOfIsCodeEquiv hEq' h1_C1 h1).symm.trans (eZ.trans
      { toFun := fun x ↦ ⟨x.1, (mem_fixSubfield_iff ρ x.1).mpr x.2⟩
        invFun := fun x ↦ ⟨x.1, (mem_fixSubfield_iff ρ x.1).mp x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl })
  exact ⟨hLR.1, hLR.2,
    isField_card_galois_of_ringEquiv ((centraliserRingEquivOfIsCodeEquiv hEq' h1_C1 h1).symm.trans
      eCen) p (F_poly.natDegree * e) (Nat.mul_pos (pos_natDeg hF_monic hF_irred) he) hcardE,
    isField_card_galois_of_ringEquiv eZ_field p (Nat.gcd e h)
      (Nat.gcd_pos_of_pos_left h he) (card_fixSubfield_frobenius_pow hF_card ρ hρ_pow)⟩

/-- **Combined Theorems 5.16 and 5.18 (`th:parconstrsheekey`, `th:parconstrsheekey2`)**:
for all `1 ≤ k ≤ n - 1` with `1 < s * k` and `(n / 2 < k → 1 < s * (n - k))`. -/
theorem sheekeyCode_nuclearParameters {F L : Type*} [Field F] [Fintype F]
    [Field L] [Finite L] [DecidableEq L] [Algebra F L] {p e j h : ℕ} [Fact p.Prime] (he : 0 < e)
    (hF_card : Fintype.card F = p ^ e) {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    (hσ_pow : ∀ y : L, σ y = y ^ (p ^ (e * j))) {F_poly : Polynomial F}
    (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hk_le : k ≤ Module.finrank F L - 1)
    (hsk : 1 < F_poly.natDegree * k)
    (hsnk : Module.finrank F L / 2 < k → 1 < F_poly.natDegree * (Module.finrank F L - k))
    (η : L) (ρ : L ≃+* L) (hρ_pow : ∀ y : L, ρ y = y ^ (p ^ h))
    (hnorm : let K := fixSubfield F ρ; let _ : Algebra K L := Algebra.compHom L K.subtype
      Algebra.norm K η * Algebra.norm K ((-1 : F) ^ (F_poly.natDegree * k *
        (Module.finrank F L - 1)) * F_poly.coeff 0 ^ k) ≠ 1)
    (M_RF : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix (Fin (Module.finrank F L))
        (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))
    (C' : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      AddSubgroup (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
        (CenterSubalgebra σ F_poly)))
    (hEquiv : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      IsCodeEquiv (M_RF '' (sheekeyCode σ F_poly k η ρ : Set (SkewQuotRing σ F_poly)))
        (C' : Set (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
          (CenterSubalgebra σ F_poly))))
    (h1 : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      (1 : Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
        (CenterSubalgebra σ F_poly)) ∈ C') :
    let n := Module.finrank F L; let s := F_poly.natDegree
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
    (IsField (leftIdealiser C') ∧
      Nat.card (leftIdealiser C') = p ^ (if η = 0 then n * e else Nat.gcd (n * e) h) ∧
      Nonempty (leftIdealiser C' ≃+* GaloisField p (if η = 0 then n * e else Nat.gcd (n * e) h))) ∧
    (IsField (rightIdealiser C') ∧
      Nat.card (rightIdealiser C') =
        p ^ (if η = 0 then n * e else Int.gcd (n * e) (s * k * e * j - h)) ∧
      Nonempty (rightIdealiser C' ≃+*
        GaloisField p (if η = 0 then n * e else Int.gcd (n * e) (s * k * e * j - h)))) ∧
    (IsField (centraliser C') ∧ Nat.card (centraliser C') = p ^ (s * e) ∧
      Nonempty (centraliser C' ≃+* GaloisField p (s * e))) ∧
    (IsField (codeCentre C') ∧
      Nat.card (codeCentre C') = p ^ (if η = 0 then e else Nat.gcd e h) ∧
      Nonempty (codeCentre C' ≃+* GaloisField p (if η = 0 then e else Nat.gcd e h))) := by
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
  have _ := finite_skewQuotRing hσ hF_monic
  have _ : Finite (CenterSubalgebra σ F_poly) := Subtype.finite
  have _ : Finite (leftIdealiser C') := Subtype.finite
  have _ : Finite (rightIdealiser C') := Subtype.finite
  have _ : Finite (codeCentre C') := Subtype.finite
  by_cases hη : η = 0
  · subst hη
    rcases (if hk_half : k ≤ Module.finrank F L / 2 then
        sheekeyCode_zero_nuclearParameters_le_half he hF_card hσ hF_monic hF_irred hF0 hk1
          hk_half hsk ρ M_RF C' hEquiv h1
      else
        sheekeyCode_zero_nuclearParameters_gt_half he hF_card hσ hF_monic hF_irred hF0
          (not_le.mp hk_half) hk_le (hsnk (not_le.mp hk_half)) ρ M_RF C' hEquiv h1) with
      ⟨⟨hfL, hcardL, _⟩, ⟨hfR, hcardR, _⟩, hCen, ⟨hfZ, hcardZ, _⟩⟩
    have hifL : (if (0 : L) = 0 then Module.finrank F L * e else
        Nat.gcd (Module.finrank F L * e) h) = Module.finrank F L * e :=
      ite_eq_left_iff.mpr fun h0 ↦ absurd rfl h0
    have hifR : (if (0 : L) = 0 then Module.finrank F L * e else
        Int.gcd (Module.finrank F L * e) (F_poly.natDegree * k * e * j - h)) =
        Module.finrank F L * e :=
      ite_eq_left_iff.mpr fun h0 ↦ absurd rfl h0
    have hifZ : (if (0 : L) = 0 then e else Nat.gcd e h) = e :=
      ite_eq_left_iff.mpr fun h0 ↦ absurd rfl h0
    have hL_pos : 0 < if (0 : L) = 0 then Module.finrank F L * e else
        Nat.gcd (Module.finrank F L * e) h := by
      rw [hifL]; exact Nat.mul_pos Module.finrank_pos he
    have hR_pos : 0 < if (0 : L) = 0 then Module.finrank F L * e else
        Int.gcd (Module.finrank F L * e) (F_poly.natDegree * k * e * j - h) := by
      rw [hifR]; exact Nat.mul_pos Module.finrank_pos he
    have hZ_pos : 0 < if (0 : L) = 0 then e else Nat.gcd e h := by rw [hifZ]; exact he
    rw [← hifL] at hcardL; rw [← hifR] at hcardR; rw [← hifZ] at hcardZ
    exact ⟨⟨hfL, hcardL, ringEquiv_galoisField_of_card hfL p hL_pos hcardL⟩,
      ⟨hfR, hcardR, ringEquiv_galoisField_of_card hfR p hR_pos hcardR⟩, hCen,
      ⟨hfZ, hcardZ, ringEquiv_galoisField_of_card hfZ p hZ_pos hcardZ⟩⟩
  · rcases (if hk_half : k ≤ Module.finrank F L / 2 then
        sheekeyCode_nuclearParameters_le_half he hF_card hσ hσ_pow hF_monic hF_irred hF0 hk1
          hk_half hsk hη ρ hρ_pow hnorm M_RF C' hEquiv h1
      else
        sheekeyCode_nuclearParameters_gt_half he hF_card hσ hσ_pow hF_monic hF_irred hF0
          (not_le.mp hk_half) hk_le (hsnk (not_le.mp hk_half)) hη ρ hρ_pow hnorm M_RF C' hEquiv
          h1) with
      ⟨⟨hfL, hcardL, _⟩, ⟨hfR, hcardR, _⟩, hCen, ⟨hfZ, hcardZ, _⟩⟩
    have hifL : (if η = 0 then Module.finrank F L * e else
        Nat.gcd (Module.finrank F L * e) h) = Nat.gcd (Module.finrank F L * e) h :=
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hη
    have hifR : (if η = 0 then Module.finrank F L * e else
        Int.gcd (Module.finrank F L * e) (F_poly.natDegree * k * e * j - h)) =
        Int.gcd (Module.finrank F L * e) (F_poly.natDegree * k * e * j - h) :=
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hη
    have hifZ : (if η = 0 then e else Nat.gcd e h) = Nat.gcd e h :=
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hη
    have hL_pos : 0 < if η = 0 then Module.finrank F L * e else
        Nat.gcd (Module.finrank F L * e) h := by
      rw [hifL]; exact Nat.gcd_pos_of_pos_left h (Nat.mul_pos Module.finrank_pos he)
    have hR_pos : 0 < if η = 0 then Module.finrank F L * e else
        Int.gcd (Module.finrank F L * e) (F_poly.natDegree * k * e * j - h) := by
      rw [hifR]; exact Int.gcd_pos_iff.mpr (Or.inl
        (by exact_mod_cast (Nat.mul_pos Module.finrank_pos he).ne'))
    have hZ_pos : 0 < if η = 0 then e else Nat.gcd e h := by
      rw [hifZ]; exact Nat.gcd_pos_of_pos_left h he
    rw [← hifL] at hcardL; rw [← hifR] at hcardR; rw [← hifZ] at hcardZ
    exact ⟨⟨hfL, hcardL, ringEquiv_galoisField_of_card hfL p hL_pos hcardL⟩,
      ⟨hfR, hcardR, ringEquiv_galoisField_of_card hfR p hR_pos hcardR⟩, hCen,
      ⟨hfZ, hcardZ, ringEquiv_galoisField_of_card hfZ p hZ_pos hcardZ⟩⟩

private lemma zmod3_poly_ne_zero (y : ZMod 3) : y ^ 2 + y + 2 ≠ 0 := by decide +revert

private lemma zmod3_two_ne_zero : (2 : ZMod 3) ≠ 0 := by decide

private lemma zmod3_norm_val :
    ((-1 : ZMod 3) ^ (2 * 3 * (4 - 1)) * (2 : ZMod 3) ^ 3 : ZMod 3) = 2 := by decide

private lemma zmod3_two_ne_one : (2 : ZMod 3) ≠ 1 := by decide

/-- Non-vacuity witness: all hypotheses of `sheekeyCode_nuclearParameters` (with `η ≠ 0` and
`n / 2 < k`) hold simultaneously on `F = ZMod 3`, `L = GaloisField 3 4`, `n = 4`, `s = 2`,
`k = 3`, `η = 1`. -/
theorem nonvacuity_sheekeyCode_nuclearParameters :
    ∃ (F L : Type) (_ : Field F) (_ : Fintype F) (_ : Field L) (_ : Finite L) (_ : Algebra F L)
      (p e j h : ℕ) (_ : Fact p.Prime) (_he : 0 < e) (_hF_card : Fintype.card F = p ^ e)
      (σ : L ≃ₐ[F] L) (hσ : Subgroup.zpowers σ = ⊤) (_hσ_pow : ∀ y : L, σ y = y ^ (p ^ (e * j)))
      (F_poly : Polynomial F) (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
      (_hF0 : F_poly.coeff 0 ≠ 0) (k : ℕ) (_hk1 : 1 ≤ k) (_hk_le : k ≤ Module.finrank F L - 1)
      (_hsk : 1 < F_poly.natDegree * k)
      (_hsnk : Module.finrank F L / 2 < k → 1 < F_poly.natDegree * (Module.finrank F L - k))
      (η : L) (_hη : η ≠ 0) (ρ : L ≃+* L) (_hρ_pow : ∀ y : L, ρ y = y ^ (p ^ h)),
      (let K := fixSubfield F ρ; let _ : Algebra K L := Algebra.compHom L K.subtype
       Algebra.norm K η * Algebra.norm K ((-1 : F) ^ (F_poly.natDegree * k *
         (Module.finrank F L - 1)) * F_poly.coeff 0 ^ k) ≠ 1) ∧
      ∃ (M_RF : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
          let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
          SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix (Fin (Module.finrank F L))
            (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))
        (C' : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
          let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
          AddSubgroup (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
            (CenterSubalgebra σ F_poly))),
        have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
        let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
        IsCodeEquiv (M_RF '' (sheekeyCode σ F_poly k η ρ : Set (SkewQuotRing σ F_poly)))
          (C' : Set (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
            (CenterSubalgebra σ F_poly))) ∧
        (1 : Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
          (CenterSubalgebra σ F_poly)) ∈ C' := by
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  let F := ZMod 3; let L := GaloisField 3 4
  have _ : Finite L := inferInstance
  let _ := Fintype.ofFinite L
  have hF_card : Fintype.card F = 3 ^ 1 := by simp [F]
  have hL_card : Fintype.card L = 3 ^ 4 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 3 4 (by norm_num)
  have hn4 : Module.finrank F L = 4 := by
    have hcard_pow : Fintype.card F ^ Module.finrank F L = 3 ^ 4 := by
      rw [← Module.card_eq_pow_finrank (K := F), hL_card]
    rw [hF_card, pow_one] at hcard_pow
    exact Nat.pow_right_injective (a := 3) (by norm_num) hcard_pow
  let σ : L ≃ₐ[F] L := FiniteField.frobeniusAlgEquivOfAlgebraic F L
  have hσ_pow : ∀ y : L, σ y = y ^ (3 ^ (1 * 1)) := fun y ↦ by
    have h := frobeniusAlgEquiv_pow_apply (K := F) (L := L) 1 y
    rw [pow_one, hF_card, pow_one] at h
    rw [mul_one, pow_one]; exact h
  have hσ : Subgroup.zpowers σ = ⊤ :=
    zpowers_eq_top_of_frobenius_pow hF_card σ hσ_pow (by rw [hn4]; decide)
  let F_poly : Polynomial F := Polynomial.X ^ 2 + Polynomial.X + Polynomial.C 2
  have hdeg1 : (Polynomial.X ^ 2 + Polynomial.X : Polynomial F).degree = 2 := by compute_degree!
  have hlt1 : (Polynomial.X : Polynomial F).degree < (Polynomial.X ^ 2 : Polynomial F).degree := by
    compute_degree!
  have hlt2 : (Polynomial.C (2 : F)).degree <
      (Polynomial.X ^ 2 + Polynomial.X : Polynomial F).degree :=
    Polynomial.degree_C_le.trans_lt (by rw [hdeg1]; norm_num)
  have hF_monic : F_poly.Monic :=
    ((Polynomial.monic_X_pow 2).add_of_left hlt1).add_of_left hlt2
  have hnat1 : (Polynomial.X ^ 2 + Polynomial.X : Polynomial F).natDegree = 2 := by compute_degree!
  have hnat2 : (Polynomial.C (2 : F)).natDegree <
      (Polynomial.X ^ 2 + Polynomial.X : Polynomial F).natDegree := by
    rw [hnat1, Polynomial.natDegree_C (2 : F)]; norm_num
  have hF_deg : F_poly.natDegree = 2 := by
    rw [← hnat1]; exact Polynomial.natDegree_add_eq_left_of_natDegree_lt hnat2
  have hF_ne0 : F_poly ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by rw [hF_deg]; norm_num)
  have hF_no_root : ∀ x : F, F_poly.eval x ≠ 0 := fun x ↦ by
    simp only [F_poly, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C]
    exact zmod3_poly_ne_zero x
  have hF_irred : Irreducible F_poly := by
    refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
    have ha0 : a ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hab; exact hF_ne0 hab
    have hb0 : b ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hab; exact hF_ne0 hab
    have hdeg_ab : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hF_deg]
    by_cases ha_deg0 : a.natDegree = 0
    · exact Or.inl (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree ha0, ha_deg0]; rfl))
    · by_cases hb_deg0 : b.natDegree = 0
      · exact Or.inr (Polynomial.isUnit_iff_degree_eq_zero.mpr
          (by rw [Polynomial.degree_eq_natDegree hb0, hb_deg0]; rfl))
      · have ha1 : a.natDegree = 1 := by omega
        obtain ⟨r, hr⟩ := Polynomial.exists_root_of_natDegree_eq_one ha1
        have hroot : F_poly.eval r = 0 := by
          rw [hab, Polynomial.eval_mul, hr, zero_mul]
        exact absurd hroot (hF_no_root r)
  have hF0_val : F_poly.coeff 0 = (2 : F) := by simp [F_poly]
  have hF0 : F_poly.coeff 0 ≠ 0 := by rw [hF0_val]; exact zmod3_two_ne_zero
  have hnorm : let K := fixSubfield F σ.toRingEquiv
      let _ : Algebra K L := Algebra.compHom L K.subtype
      Algebra.norm K (1 : L) * Algebra.norm K ((-1 : F) ^ (F_poly.natDegree * 3 *
        (Module.finrank F L - 1)) * F_poly.coeff 0 ^ 3) ≠ 1 := by
    intro K _; rw [map_one, one_mul, hF_deg, hn4, hF0_val]
    have hK_top : ∀ c : F, c ∈ K := fun c ↦ by simp [K, σ.commutes]
    have _ : Finite K := Subtype.finite
    have hfinK : Module.finrank K F = 1 := by
      let eKF : K ≃ₗ[K] F := LinearEquiv.ofBijective (Algebra.ofId K F).toLinearMap
        ⟨(algebraMap K F).injective, fun c ↦ ⟨⟨c, hK_top c⟩, rfl⟩⟩
      exact eKF.finrank_eq.symm.trans (Module.finrank_self K)
    rw [show ((-1 : F) ^ (2 * 3 * (4 - 1)) * (2 : F) ^ 3 : F) = (2 : F) from zmod3_norm_val]
    change Algebra.norm K (algebraMap K F ⟨2, hK_top 2⟩) ≠ 1
    rw [Algebra.norm_algebraMap, hfinK, pow_one]
    intro h1
    have hval1 : (2 : F) = (1 : F) := Subtype.ext_iff.mp h1
    exact absurd hval1 zmod3_two_ne_one
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
  obtain ⟨M_RF⟩ := exists_algEquiv_matrix_skewQuot hσ hF_monic hF_irred hF0
  have _ := finite_skewQuotRing hσ hF_monic
  have _ : Finite (CenterSubalgebra σ F_poly) := Subtype.finite
  let _ := Fintype.ofFinite (CenterSubalgebra σ F_poly)
  have hMRD := sheekeyCode_isMRDCode hσ hF_monic hF_irred M_RF hF0 (k := 3) (by norm_num)
    (by rw [hn4]; norm_num) (1 : L) σ.toRingEquiv hnorm
  let C0 : AddSubgroup (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
      (CenterSubalgebra σ F_poly)) :=
    (sheekeyCode σ F_poly 3 1 σ.toRingEquiv).map M_RF.toAddMonoidHom
  have hC0_coe : (C0 : Set (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
      (CenterSubalgebra σ F_poly))) =
      M_RF '' (sheekeyCode σ F_poly 3 1 σ.toRingEquiv : Set (SkewQuotRing σ F_poly)) := by
    ext X; simp [C0]
  obtain ⟨C', hC'_equiv, h1_C'⟩ := exists_isCodeEquiv_one_mem_of_isMRD (hC0_coe ▸ hMRD)
  rw [hC0_coe] at hC'_equiv
  exact ⟨F, L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    3, 1, 1, 1, hp3, Nat.one_pos, hF_card, σ, hσ, hσ_pow, F_poly, hF_monic, hF_irred,
    hF0, 3, by norm_num, by rw [hn4], by rw [hF_deg]; norm_num,
    fun _ ↦ by rw [hF_deg, hn4]; norm_num, 1, one_ne_zero, σ.toRingEquiv,
    fun y ↦ by simpa using hσ_pow y, hnorm, M_RF, C', hC'_equiv, h1_C'⟩

end SheekeyGtHalfAndCombined

end Papers.arxiv_2511_05084
