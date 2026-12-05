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

public import Papers.arxiv_2511_05084.SheekeyIdealisers

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Norm.Basic

/-!
# Nuclear Parameters of Sheekey's Skew-Polynomial Rank-Metric Codes (`k ≤ n / 2`)

Formalizes Theorem 5.16 (`th:parconstrsheekey`) of
*Adjoint and duality for rank-metric codes in a skew polynomial framework*
(`arXiv:2511.05084v1`) with its exact sharp hypotheses (`1 ≤ k ≤ n / 2`, `1 < s * k`,
`σ(y) = y^(p^(ej))` with `gcd(j, n) = 1`, and Sheekey's MRD norm condition when `η ≠ 0`).

## Verification note

All proofs use standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_05084

open TauCeti.OreExtension
open scoped Matrix

/-! ### 1. Case `η = 0` and `1 ≤ k ≤ n / 2` (Theorem 5.16, exact without MRD assumption) -/

section SheekeyZeroLeHalf

private lemma isCodeEquiv_map_of_image {F L : Type*} [Field F] [Field L] [Algebra F L]
    [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F}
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

private lemma zero_le_half_left {F L : Type*} [Field F] [Fintype F] [Field L] [Finite L]
    [Algebra F L] {p e : ℕ} [Fact p.Prime] (he : 0 < e) (hF_card : Fintype.card F = p ^ e)
    {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F}
    (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly) {k : ℕ} (hk1 : 1 ≤ k)
    (hk_half : k ≤ Module.finrank F L / 2) (ρ : L ≃+* L)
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
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
    (IsField (leftIdealiser C') ∧ Nat.card (leftIdealiser C') = p ^ (Module.finrank F L * e) ∧
      Nonempty (leftIdealiser C' ≃+* GaloisField p (Module.finrank F L * e))) ∧
    (IsField (rightIdealiser C') ∧ Nat.card (rightIdealiser C') = p ^ (Module.finrank F L * e) ∧
      Nonempty (rightIdealiser C' ≃+* GaloisField p (Module.finrank F L * e))) := by
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
  have _ := finite_skewQuotRing hσ hF_monic
  have _ : Finite (CenterSubalgebra σ F_poly) := Subtype.finite
  let _ := Fintype.ofFinite L
  have _ : Finite (leftIdealiser C') := Subtype.finite
  have _ : Finite (rightIdealiser C') := Subtype.finite
  let S := sheekeyCode σ F_poly k 0 ρ
  obtain ⟨_, hEq'⟩ := isCodeEquiv_map_of_image hσ hF_monic hF_irred M_RF S C' hEquiv
  have hcardL : Nat.card L = p ^ (Module.finrank F L * e) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), hF_card, ← pow_mul, mul_comm]
  obtain ⟨eL⟩ := leftIdealiser_map_ringEquiv hσ hF_monic hF_irred M_RF.toRingEquiv S ⊤
    (fun u ↦ by simpa only [Subring.mem_top, true_and, Set.mem_range, eq_comm] using
      leftIdealiser_sheekeyCode_zero hσ hF_monic hF_irred hk1 hk_half ρ u)
  obtain ⟨eR⟩ := rightIdealiser_map_ringEquiv hσ hF_monic hF_irred M_RF.toRingEquiv S ⊤
    (fun u ↦ by simpa only [Subring.mem_top, true_and, Set.mem_range, eq_comm] using
      rightIdealiser_sheekeyCode_zero hσ hF_monic hF_irred hk1 hk_half ρ u)
  exact ⟨isField_card_galois_of_ringEquiv ((leftIdealiserRingEquivOfIsCodeEquiv hEq').symm.trans
      (eL.trans Subring.topEquiv)) p (Module.finrank F L * e)
      (Nat.mul_pos Module.finrank_pos he) hcardL,
    isField_card_galois_of_ringEquiv ((rightIdealiserRingEquivOfIsCodeEquiv hEq').symm.trans
      (eR.trans Subring.topEquiv)) p (Module.finrank F L * e)
      (Nat.mul_pos Module.finrank_pos he) hcardL⟩

/-- **Theorem 5.16 (`th:parconstrsheekey`), case `η = 0`**: nuclear parameters of any code
`C'` equivalent to `M_RF '' S_{n,s,k}(0, ρ, F)` containing the identity (`1 ≤ k ≤
  n/2`, `sk > 1`). -/
theorem sheekeyCode_zero_nuclearParameters_le_half {F L : Type*} [Field F] [Fintype F]
    [Field L] [Finite L] [Algebra F L] {p e : ℕ} [Fact p.Prime] (he : 0 < e)
    (hF_card : Fintype.card F = p ^ e) {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (_hF0 : F_poly.coeff 0 ≠ 0) {k : ℕ} (hk1 : 1 ≤ k) (hk_half : k ≤ Module.finrank F L / 2)
    (hsk : 1 < F_poly.natDegree * k) (ρ : L ≃+* L)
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
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
  have _ := finite_skewQuotRing hσ hF_monic
  have _ : Finite (CenterSubalgebra σ F_poly) := Subtype.finite
  let _ := Fintype.ofFinite (CenterSubalgebra σ F_poly)
  have _ : Finite (centraliser C') := Subtype.finite
  have _ : Finite (codeCentre C') := Subtype.finite
  have hLR := zero_le_half_left he hF_card hσ hF_monic hF_irred hk1 hk_half ρ M_RF C' hEquiv
  let S := sheekeyCode σ F_poly k 0 ρ; let C_mat := S.map M_RF.toAddMonoidHom
  obtain ⟨_, hEq'⟩ := isCodeEquiv_map_of_image hσ hF_monic hF_irred M_RF S C' hEquiv
  have h1_C : (1 : Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
      (CenterSubalgebra σ F_poly)) ∈ C_mat :=
    ⟨1, show (1 : SkewQuotRing σ F_poly) ∈ S from by
      simpa only [map_one] using baseHom_mem_sheekeyCode_zero (σ := σ) F_poly k ρ 1, map_one M_RF⟩
  have hcardE : Nat.card (CenterSubalgebra σ F_poly) = p ^ (F_poly.natDegree * e) := by
    rw [Nat.card_eq_fintype_card, card_centerSubalgebra hσ hF_monic hF_irred, hF_card, ← pow_mul,
      mul_comm]
  have hcardF : Nat.card F = p ^ e := by rw [Nat.card_eq_fintype_card, hF_card]
  have hCen_C : ∀ A : Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
      (CenterSubalgebra σ F_poly),
      A ∈ centraliser C_mat ↔ ∃ z : CenterSubalgebra σ F_poly, M_RF z.1 = A := fun A ↦
    ⟨fun hA ↦ ⟨⟨M_RF.symm A, (centraliser_sheekeyCode_zero F_poly hsk ρ (M_RF.symm A)).mp
      fun a ha ↦ M_RF.injective <| by
        simpa [map_mul, M_RF.apply_symm_apply] using hA (M_RF a) ⟨a, ha, rfl⟩⟩,
      M_RF.apply_symm_apply A⟩,
     fun ⟨z, hz⟩ X _ ↦ hz ▸ centerSubalgebra_comm hσ hF_monic hF_irred M_RF z X⟩
  obtain ⟨eCen⟩ := centraliser_ringEquiv_center hσ hF_monic hF_irred M_RF C_mat hCen_C
  obtain ⟨eZ⟩ := codeCentre_ringEquiv_of_subring hσ hF_monic hF_irred M_RF C_mat S ⊤
    (fun A ↦ by
      simp only [mem_leftIdealiser_iff, AddSubgroup.mem_map, C_mat]
      exact ⟨fun h a ha ↦ by
          obtain ⟨b, hb, hba⟩ := h (M_RF a) ⟨a, ha, rfl⟩
          have heq : M_RF.symm A * a = b :=
            M_RF.injective (by rw [map_mul, M_RF.apply_symm_apply]; exact hba.symm)
          exact heq ▸ hb,
        fun h _ ⟨a, ha, haX⟩ ↦ ⟨M_RF.symm A * a, h a ha, by
          rw [← haX]; change M_RF (M_RF.symm A * a) = A * M_RF a
          rw [map_mul, M_RF.apply_symm_apply]⟩⟩)
    (fun u ↦ by simpa only [Subring.mem_top, true_and, Set.mem_range, eq_comm] using
      leftIdealiser_sheekeyCode_zero hσ hF_monic hF_irred hk1 hk_half ρ u)
    hCen_C
  exact ⟨hLR.1, hLR.2,
    isField_card_galois_of_ringEquiv ((centraliserRingEquivOfIsCodeEquiv hEq' h1_C h1).symm.trans
      eCen) p (F_poly.natDegree * e) (Nat.mul_pos (pos_natDeg hF_monic hF_irred) he) hcardE,
    isField_card_galois_of_ringEquiv ((codeCentreRingEquivOfIsCodeEquiv hEq' h1_C h1).symm.trans
      (eZ.trans Subring.topEquiv)) p e he hcardF⟩

end SheekeyZeroLeHalf

/-! ### 2. Case `η ≠ 0` and `1 ≤ k ≤ n / 2` (Theorem 5.16, sharp MRD repair) -/

section SheekeyNeZeroLeHalf

/-- Left and right idealisers of any code `C'` equivalent to
`M_RF '' S_{n,s,k}(η, ρ, F)` (`η ≠ 0`, `1 ≤ k ≤ n/2`, `sk > 1`, MRD norm condition). -/
theorem sheekeyCode_nuclearParameters_le_half_LR {F L : Type*} [Field F] [Fintype F]
    [Field L] [Finite L] [Algebra F L] {p e j h : ℕ} [Fact p.Prime] (he : 0 < e)
    (hF_card : Fintype.card F = p ^ e) {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    (hσ_pow : ∀ y : L, σ y = y ^ (p ^ (e * j))) {F_poly : Polynomial F}
    (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hk_half : k ≤ Module.finrank F L / 2)
    (hsk : 1 < F_poly.natDegree * k) {η : L} (hη : η ≠ 0) (ρ : L ≃+* L)
    (hρ_pow : ∀ y : L, ρ y = y ^ (p ^ h))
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
      Nonempty (rightIdealiser C' ≃+* GaloisField p (Int.gcd (n * e) (s * k * e * j - h)))) := by
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
  have _ := finite_skewQuotRing hσ hF_monic
  have _ : Finite (CenterSubalgebra σ F_poly) := Subtype.finite
  let _ := Fintype.ofFinite (CenterSubalgebra σ F_poly); let _ := Fintype.ofFinite L
  have _ : CharP F p := charP_of_card_eq_prime_pow hF_card
  have _ : CharP L p :=
    (RingHom.charP_iff (algebraMap F L) (RingHom.injective _) p).mp inferInstance
  let _ : Algebra (ZMod p) L := _root_.ZMod.algebra L p
  have _ : Finite (leftIdealiser C') := Subtype.finite
  have _ : Finite (rightIdealiser C') := Subtype.finite
  have hm_deg : Module.finrank (ZMod p) L = Module.finrank F L * e :=
    Nat.pow_right_injective (Fact.out : Nat.Prime p).one_lt (by
      calc p ^ Module.finrank (ZMod p) L
          = Fintype.card (ZMod p) ^ Module.finrank (ZMod p) L := by rw [ZMod.card p]
        _ = Fintype.card L := (Module.card_eq_pow_finrank (K := ZMod p) (V := L)).symm
        _ = Fintype.card F ^ Module.finrank F L := Module.card_eq_pow_finrank (K := F) (V := L)
        _ = p ^ (Module.finrank F L * e) := by rw [hF_card, ← pow_mul, mul_comm])
  have hgcdL_pos : 0 < Nat.gcd (Module.finrank F L * e) h :=
    Nat.gcd_pos_of_pos_left h (Nat.mul_pos Module.finrank_pos he)
  let S := sheekeyCode σ F_poly k η ρ; let C_mat := S.map M_RF.toAddMonoidHom
  obtain ⟨hC_coe, hEq'⟩ := isCodeEquiv_map_of_image hσ hF_monic hF_irred M_RF S C' hEquiv
  obtain ⟨eL⟩ := leftIdealiser_map_ringEquiv hσ hF_monic hF_irred M_RF.toRingEquiv S
    (fixPointsSubring ρ) (leftIdealiser_sheekeyCode_ne_zero hσ hF_monic hF_irred hF0 hk1 hk_half
      hsk hη ρ hnorm)
  have eL' : leftIdealiser C' ≃+* fixPointsSubring ρ :=
    (leftIdealiserRingEquivOfIsCodeEquiv hEq').symm.trans eL
  have hfL : IsField (leftIdealiser C') :=
    @MulEquiv.isField _ _ _ _ (isField_fixPointsSubring ρ) eL'.toMulEquiv
  have hcard_fix : Nat.card (fixPointsSubring ρ) = p ^ Nat.gcd (Module.finrank F L * e) h :=
    frobeniusZModPow_fixedField_card hm_deg ρ hρ_pow
  have hcardL : Nat.card (leftIdealiser C') = p ^ Nat.gcd (Module.finrank F L * e) h :=
    (Nat.card_congr eL'.toEquiv).trans hcard_fix
  have hresL : IsField (leftIdealiser C') ∧
      Nat.card (leftIdealiser C') = p ^ (Nat.gcd (Module.finrank F L * e) h) ∧
      Nonempty (leftIdealiser C' ≃+* GaloisField p (Nat.gcd (Module.finrank F L * e) h)) :=
    ⟨hfL, hcardL, ringEquiv_galoisField_of_card hfL p hgcdL_pos hcardL⟩
  let _ := adjointAlgebra hσ hF_monic hF_irred hF0
  obtain ⟨M_RFhat⟩ := exists_algEquiv_reciprocal_over_center hσ hF_monic hF_irred hF0
  have hk_lt : k < Module.finrank F L := by omega
  have hadj_eq := isCodeEquiv_adjointCode_sheekeyCode hσ hF_monic hF_irred hF0 hk1 hk_lt hη ρ
    M_RF M_RFhat
  let ρ' := ρ.symm.trans (σ ^ (F_poly.natDegree * k)).toRingEquiv
  let S' := sheekeyCode σ (reciprocalPoly F_poly) k (ρ.symm η⁻¹) ρ'
  let C'_mat := S'.map M_RFhat.toAddMonoidHom
  have hC'_coe : (C'_mat : Set (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
      (CenterSubalgebra σ F_poly))) = M_RFhat '' (S' : Set _) := by ext X; simp [C'_mat]
  have hadj_mat : (adjointAddSubgroup C_mat : Set (Matrix (Fin (Module.finrank F L))
      (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))) =
      adjointCode (M_RF '' (S : Set _)) := by
    rw [coe_adjointAddSubgroup, hC_coe]
  have hEq_adj : IsCodeEquiv (adjointAddSubgroup C_mat : Set (Matrix (Fin (Module.finrank F L))
      (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))) (C'_mat : Set (Matrix
      (Fin (Module.finrank F L)) (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))) := by
    rw [hadj_mat, hC'_coe]; exact hadj_eq
  obtain ⟨m, hm_gcd, _, hm_eq⟩ := exists_frobenius_pow_of_zpow (L := L) (p := p)
    ((F_poly.natDegree * k * e * j : ℕ) - (h : ℤ))
  have hm_gcd' : Nat.gcd (Module.finrank F L * e) m =
      Int.gcd (Module.finrank F L * e) ((F_poly.natDegree * k * e * j : ℕ) - (h : ℤ)) := by
    rwa [hm_deg] at hm_gcd
  have hρ'_pow : ∀ y : L, ρ' y = y ^ (p ^ m) := fun y ↦ by
    let τ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) L
    have hτ_pow (a : ℕ) (x : L) : (τ ^ a) x = x ^ (p ^ a) := by
      rw [frobeniusAlgEquiv_pow_apply, ZMod.card p]
    have hρ_alg : zmodAlgEquivOfPow (p := p) ρ = τ ^ h := by
      ext x; change ρ x = (τ ^ h) x; rw [hρ_pow x, hτ_pow]
    have hσ_alg : zmodAlgEquivOfPow (p := p) σ.toRingEquiv = τ ^ (e * j) := by
      ext x; change σ x = (τ ^ (e * j)) x; rw [hσ_pow x, hτ_pow]
    have hρ_symm : ρ.symm y = (τ ^ (-(h : ℤ))) y := by
      have h2 : ρ ((τ ^ (-(h : ℤ))) y) = y := by
        change (zmodAlgEquivOfPow (p := p) ρ) ((τ ^ (-(h : ℤ))) y) = y
        rw [hρ_alg, ← zpow_natCast, ← AlgEquiv.mul_apply, zpow_neg, mul_inv_cancel,
          AlgEquiv.one_apply]
      exact ρ.symm_apply_eq.mpr h2.symm
    calc ρ' y = (σ ^ (F_poly.natDegree * k)) (ρ.symm y) := rfl
      _ = ((τ ^ (e * j)) ^ (F_poly.natDegree * k)) ((τ ^ (-(h : ℤ))) y) := by
          rw [hρ_symm]; clear hρ_symm
          induction (F_poly.natDegree * k) with
          | zero => simp
          | succ t ih =>
            rw [pow_succ', AlgEquiv.mul_apply, ih, pow_succ', AlgEquiv.mul_apply, ← hσ_alg]; rfl
      _ = (τ ^ ((F_poly.natDegree * k * e * j : ℕ) - (h : ℤ))) y := by
          rw [← pow_mul, ← zpow_natCast, ← AlgEquiv.mul_apply, ← zpow_add]
          congr 2; push_cast; ring
      _ = (τ ^ m) y := by
          change (τ ^ ((F_poly.natDegree * k * e * j : ℕ) - (h : ℤ))).toRingEquiv y =
            (τ ^ m).toRingEquiv y
          rw [hm_eq]
      _ = y ^ (p ^ m) := hτ_pow m y
  obtain ⟨eL_adj⟩ := leftIdealiser_map_ringEquiv hσ (reciprocalPoly_monic hF0)
    (reciprocalPoly_irreducible hF_irred hF0) M_RFhat.toRingEquiv S' (fixPointsSubring ρ')
    (leftIdealiser_sheekeyCode_ne_zero hσ (reciprocalPoly_monic hF0)
      (reciprocalPoly_irreducible hF_irred hF0) (reciprocalPoly_coeff_zero_ne_zero hF_monic hF0)
      hk1 hk_half (by rw [reciprocalPoly_natDegree hF0]; exact hsk)
      ((map_ne_zero ρ.symm).mpr (inv_ne_zero hη)) ρ'
      (norm_inv_mul_reciprocal_ne_one σ hF_monic hF0 η ρ (F_poly.natDegree * k) hnorm))
  have eR_adj : leftIdealiser (adjointAddSubgroup C_mat) ≃+* fixPointsSubring ρ' :=
    (leftIdealiserRingEquivOfIsCodeEquiv hEq_adj).trans eL_adj
  have hf_adj : IsField (leftIdealiser (adjointAddSubgroup C_mat)) :=
    @MulEquiv.isField _ _ _ _ (isField_fixPointsSubring ρ') eR_adj.toMulEquiv
  obtain ⟨eOpp⟩ := opp_ringEquiv_of_isField hf_adj
  have eR : rightIdealiser C' ≃+* fixPointsSubring ρ' :=
    (rightIdealiserRingEquivOfIsCodeEquiv hEq').symm.trans
      ((rightIdealiserEquivLeftIdealiserAdjoint C_mat).trans (eOpp.trans eR_adj))
  have hfR : IsField (rightIdealiser C') :=
    @MulEquiv.isField _ _ _ _ (isField_fixPointsSubring ρ') eR.toMulEquiv
  have hcardR : Nat.card (rightIdealiser C') =
      p ^ Int.gcd (Module.finrank F L * e) ((F_poly.natDegree * k * e * j : ℕ) - (h : ℤ)) := by
    rw [Nat.card_congr eR.toEquiv]
    change Nat.card { x : L // ρ' x = x } = _
    rw [frobeniusZModPow_fixedField_card hm_deg ρ' hρ'_pow, hm_gcd']
  have hgcdR_pos : 0 < Int.gcd (Module.finrank F L * e)
      ((F_poly.natDegree * k * e * j : ℕ) - (h : ℤ)) :=
    Int.gcd_pos_iff.mpr (Or.inl (by exact_mod_cast (Nat.mul_pos Module.finrank_pos he).ne'))
  exact ⟨hresL, ⟨hfR, hcardR, ringEquiv_galoisField_of_card hfR p hgcdR_pos hcardR⟩⟩

/-- **Theorem 5.16 (`th:parconstrsheekey`), case `η ≠ 0`**: nuclear parameters of any code `C'`
equivalent to `M_RF '' S_{n,s,k}(η, ρ, F)` containing `1` (`1 ≤ k ≤ n/2`, `sk > 1`, `η ≠ 0`,
and MRD norm condition). -/
theorem sheekeyCode_nuclearParameters_le_half {F L : Type*} [Field F] [Fintype F]
    [Field L] [Finite L] [Algebra F L] {p e j h : ℕ} [Fact p.Prime] (he : 0 < e)
    (hF_card : Fintype.card F = p ^ e) {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    (hσ_pow : ∀ y : L, σ y = y ^ (p ^ (e * j))) {F_poly : Polynomial F}
    (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hk_half : k ≤ Module.finrank F L / 2)
    (hsk : 1 < F_poly.natDegree * k) {η : L} (hη : η ≠ 0) (ρ : L ≃+* L)
    (hρ_pow : ∀ y : L, ρ y = y ^ (p ^ h))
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
  have hLR := sheekeyCode_nuclearParameters_le_half_LR he hF_card hσ hσ_pow hF_monic hF_irred hF0
    hk1 hk_half hsk hη ρ hρ_pow hnorm M_RF C' hEquiv
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
  have _ := finite_skewQuotRing hσ hF_monic
  have _ : Finite (CenterSubalgebra σ F_poly) := Subtype.finite
  let _ := Fintype.ofFinite (CenterSubalgebra σ F_poly)
  have _ : Finite (centraliser C') := Subtype.finite
  have _ : Finite (codeCentre C') := Subtype.finite
  let u_gen := (isUnit_gen_skewQuotRing σ hF0).unit
  let S := sheekeyCode σ F_poly k η ρ
  let S₁ := S.map (AddMonoidHom.mulRight (↑u_gen⁻¹ : SkewQuotRing σ F_poly))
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
    ext X; simp only [SetLike.mem_coe, AddSubgroup.mem_map, C₁]; rfl
  have hEq' : IsCodeEquiv (C₁ : Set (Matrix (Fin (Module.finrank F L))
      (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))) (C' : Set (Matrix
      (Fin (Module.finrank F L)) (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))) := by
    rw [hC1_coe]; exact isCodeEquiv_trans (isCodeEquiv_symm hEq_S1) hEquiv
  have hk_lt : k < Module.finrank F L := by omega
  have h1_S1 : (1 : SkewQuotRing σ F_poly) ∈ S₁ :=
    ⟨gen (centralSkewPoly σ F_poly), gen_mem_sheekeyCode F_poly hsk η ρ, by
      change gen (centralSkewPoly σ F_poly) * ↑u_gen⁻¹ = 1
      rw [← (isUnit_gen_skewQuotRing σ hF0).unit_spec, ← Units.val_mul, mul_inv_cancel,
        Units.val_one]⟩
  have h1_C1 : (1 : Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
      (CenterSubalgebra σ F_poly)) ∈ C₁ := ⟨1, h1_S1, map_one M_RF⟩
  have hCen_C1 : ∀ A : Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
      (CenterSubalgebra σ F_poly),
      A ∈ centraliser C₁ ↔ ∃ z : CenterSubalgebra σ F_poly, M_RF z.1 = A := by
    by_cases hk2 : 2 ≤ k
    · have hMRD₁ : IsMRDCode (C₁ : Set (Matrix (Fin (Module.finrank F L))
          (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))) := by
        rw [hC1_coe]
        exact (isCodeEquiv_symm hEq_S1 |> isMRDCode_iff_of_isCodeEquiv).mpr
          (sheekeyCode_isMRDCode hσ hF_monic hF_irred M_RF hF0 hk1 hk_lt η ρ hnorm)
      have hd_lt : minRankDist (C₁ : Set (Matrix (Fin (Module.finrank F L))
          (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))) < Module.finrank F L := by
        rw [hC1_coe, ← minRankDist_eq_of_isCodeEquiv hEq_S1,
          sheekeyCode_minRankDist hσ hF_monic hF_irred M_RF hF0 hk1 hk_lt η ρ hnorm]
        omega
      exact centraliser_eq_range_of_isMRD_lt hσ hF_monic hF_irred M_RF C₁ hMRD₁ hd_lt
    · have hk_eq1 : k = 1 := by omega
      subst hk_eq1
      have hs_gt1 : 1 < F_poly.natDegree := by simpa using hsk
      have hMRD := sheekeyCode_minRankDist hσ hF_monic hF_irred M_RF hF0 hk1 hk_lt η ρ hnorm
      rw [Nat.sub_add_cancel hk_lt.le] at hMRD
      intro A; refine ⟨fun hA ↦ ⟨⟨M_RF.symm A, centraliser_sheekeyCode_shift_k_one hσ hF_monic
        hF_irred hF0 hs_gt1 η ρ M_RF hMRD (M_RF.symm A) fun b hb ↦ M_RF.injective <| by
          rw [map_mul, map_mul, M_RF.apply_symm_apply]
          exact hA (M_RF b) ⟨b, hb, rfl⟩⟩,
        M_RF.apply_symm_apply A⟩,
        fun ⟨z, hz⟩ X _ ↦ hz ▸ centerSubalgebra_comm hσ hF_monic hF_irred M_RF z X⟩
  have _ : CharP F p := charP_of_card_eq_prime_pow hF_card
  have hL_S1 : ∀ u : SkewQuotRing σ F_poly,
      (∀ a ∈ S₁, u * a ∈ S₁) ↔
        ∃ c ∈ fixPointsSubring ρ, u = baseHom (centralSkewPoly σ F_poly) c := by
    intro u
    have hiff : (∀ a ∈ S₁, u * a ∈ S₁) ↔ ∀ b ∈ S, u * b ∈ S := by
      simp only [S₁, AddSubgroup.mem_map, AddMonoidHom.mulRight_apply]
      refine ⟨fun h b hb ↦ ?_, fun h _ ⟨b, hb, hbe⟩ ↦ ⟨u * b, h b hb, by rw [← hbe, mul_assoc]⟩⟩
      obtain ⟨c, hc, hce⟩ := h (b * ↑u_gen⁻¹) ⟨b, hb, rfl⟩
      have heq : u * b = c := by
        have hmul := congrArg (· * u_gen.1) hce
        have h1' : u * (b * ↑u_gen⁻¹) * u_gen.1 = u * b := by
          rw [mul_assoc u (b * ↑u_gen⁻¹), mul_assoc b, ← Units.val_mul, inv_mul_cancel,
            Units.val_one, mul_one]
        have h2' : c * ↑u_gen⁻¹ * u_gen.1 = c := by
          rw [mul_assoc c, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
        exact (h1'.symm.trans hmul.symm).trans h2'
      exact heq ▸ hc
    rw [hiff]
    exact leftIdealiser_sheekeyCode_ne_zero hσ hF_monic hF_irred hF0 hk1 hk_half hsk hη ρ hnorm u
  obtain ⟨eCen⟩ := centraliser_ringEquiv_center hσ hF_monic hF_irred M_RF C₁ hCen_C1
  obtain ⟨eZ⟩ := codeCentre_ringEquiv_of_subring hσ hF_monic hF_irred M_RF C₁ S₁
    (fixPointsSubring ρ) (fun A ↦ by
      simp only [mem_leftIdealiser_iff, AddSubgroup.mem_map, C₁]
      exact ⟨fun h a ha ↦ by
          obtain ⟨b, hb, hba⟩ := h (M_RF a) ⟨a, ha, rfl⟩
          have heq : M_RF.symm A * a = b :=
            M_RF.injective (by rw [map_mul, M_RF.apply_symm_apply]; exact hba.symm)
          exact heq ▸ hb,
        fun h _ ⟨a, ha, haX⟩ ↦ ⟨M_RF.symm A * a, h a ha, by
          rw [← haX]; change M_RF (M_RF.symm A * a) = A * M_RF a
          rw [map_mul, M_RF.apply_symm_apply]⟩⟩) hL_S1 hCen_C1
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

/-- **Theorem 5.16 (`th:parconstrsheekey`), `j = 1` specialization**: when `σ y = y ^ p^e` and
`h ≤ s * k * e`, `Int.gcd (n * e) (s * k * e - h)` simplifies to `Nat.gcd (n * e) (s * k * e -
  h)`. -/
theorem sheekeyCode_nuclearParameters_le_half_j_one {F L : Type*} [Field F] [Fintype F]
    [Field L] [Finite L] [Algebra F L] {p e h : ℕ} [Fact p.Prime] (he : 0 < e)
    (hF_card : Fintype.card F = p ^ e) {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    (hσ_pow : ∀ y : L, σ y = y ^ (p ^ e)) {F_poly : Polynomial F}
    (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hk_half : k ≤ Module.finrank F L / 2)
    (hsk : 1 < F_poly.natDegree * k) (hh : h ≤ F_poly.natDegree * k * e) {η : L} (hη : η ≠ 0)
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
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
    (IsField (leftIdealiser C') ∧
      Nat.card (leftIdealiser C') = p ^ (Nat.gcd (Module.finrank F L * e) h) ∧
      Nonempty (leftIdealiser C' ≃+* GaloisField p (Nat.gcd (Module.finrank F L * e) h))) ∧
    (IsField (rightIdealiser C') ∧
      Nat.card (rightIdealiser C') =
        p ^ (Nat.gcd (Module.finrank F L * e) (F_poly.natDegree * k * e - h)) ∧
      Nonempty (rightIdealiser C' ≃+*
        GaloisField p (Nat.gcd (Module.finrank F L * e) (F_poly.natDegree * k * e - h)))) ∧
    (IsField (centraliser C') ∧ Nat.card (centraliser C') = p ^ (F_poly.natDegree * e) ∧
      Nonempty (centraliser C' ≃+* GaloisField p (F_poly.natDegree * e))) ∧
    (IsField (codeCentre C') ∧ Nat.card (codeCentre C') = p ^ (Nat.gcd e h) ∧
      Nonempty (codeCentre C' ≃+* GaloisField p (Nat.gcd e h))) := by
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
  have _ := finite_skewQuotRing hσ hF_monic
  have _ : Finite (CenterSubalgebra σ F_poly) := Subtype.finite
  have _ : Finite (rightIdealiser C') := Subtype.finite
  rcases sheekeyCode_nuclearParameters_le_half (j := 1) he hF_card hσ
    (by simpa [mul_one] using hσ_pow) hF_monic hF_irred hF0 hk1 hk_half hsk hη ρ hρ_pow hnorm
    M_RF C' hEquiv h1 with ⟨hL, ⟨hfR, hcardR, _⟩, hCen, hZ⟩
  have hgcd : Int.gcd ((Module.finrank F L : ℤ) * e)
      ((F_poly.natDegree : ℤ) * k * e * (1 : ℕ) - h) =
      Nat.gcd (Module.finrank F L * e) (F_poly.natDegree * k * e - h) := by
    rw [← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_mul,
      mul_one, ← Int.natCast_sub hh, Int.gcd_natCast_natCast]
  rw [hgcd] at hcardR
  have hpos : 0 < Nat.gcd (Module.finrank F L * e) (F_poly.natDegree * k * e - h) :=
    Nat.gcd_pos_of_pos_left _ (Nat.mul_pos Module.finrank_pos he)
  exact ⟨hL, ⟨hfR, hcardR, ringEquiv_galoisField_of_card hfR p hpos hcardR⟩, hCen, hZ⟩

end SheekeyNeZeroLeHalf

end Papers.arxiv_2511_05084
