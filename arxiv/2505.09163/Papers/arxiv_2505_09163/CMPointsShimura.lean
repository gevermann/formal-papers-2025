module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ho Yun Jung, Ja Kyung Koo, Dong Hwa Shin,
   "Inverse limits of CM points on certain Shimura varieties", arXiv:2505.09163,
   https://arxiv.org/abs/2505.09163, DOI: https://doi.org/10.1016/j.exmath.2026.125754. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_09163/README.md.
-/

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Topology.Algebra.Group.Matrix
public import Papers.arxiv_2505_09163.Defs
import TauCeti.NumberTheory.BinaryQuadraticForm.Stabilizer
import TauCeti.NumberTheory.QuadraticOrder.NormOne

/-!
# CM Points, Half-Plane Stabilizers, and `p`-adic Congruence Limits

This module develops basic properties of CM points and their primitive quadratic forms under the
`SL(2, ℤ)` Möbius action, defines the CM-point-to-form-point map `τ_Q` (Lemma 3.3),
proves the `p`-adic congruence limit uniqueness criterion (Lemma 5.1), and
determines the `SL(2, ℤ)` isotropy group `{I₂, -I₂}` of CM points with `D ≠ -3, -4`
(Lemma 5.2) for Ho Yun Jung, Ja Kyung Koo, and Dong Hwa Shin, *Inverse limits
of CM points on certain Shimura varieties* (`arXiv:2505.09163`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2505_09163.signedFormPoint`: the CM point `τ_Q ∈ ℍ±` attached to `Q ∈ Q(D, N)±`
  (Lemma 3.3).
* `Papers.arxiv_2505_09163.quotCMDiscr`: well-defined discriminant `D_{[τ]}` on `Γ \ ℍ±`.
* `Papers.arxiv_2505_09163.SL2CongrMod`, `Papers.arxiv_2505_09163.SL2NegCongrMod`,
  `Papers.arxiv_2505_09163.sl2ZToPadic`,
  `Papers.arxiv_2505_09163.padic_limit_eq_of_congr_or_neg_congr`: matrix congruences modulo `M`,
  canonical embedding `SL(2, ℤ) →* SL(2, ℤ_[p])`, and Lemma 5.1.
* `Papers.arxiv_2505_09163.cm_stabilizer_eq_pair`: Lemma 5.2 identifying
  the `SL(2, ℤ)` stabilizer of a CM point of discriminant `D ≠ -3, -4` as `{1, -1}`.

## Source correspondence

* `CM-points_0514_.tex`, lines 426–496, and lines 674–715 (Lemma 5.1 `\label{plemma}`, Lemma 5.2
  `\label{isotropy}`).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2505_09163

open Complex Matrix Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti
open UpperHalfPlane hiding I
open scoped MatrixGroups ComplexConjugate

theorem IsNegDiscr.lt_zero {D : ℤ} (hD : IsNegDiscr D) : D < 0 :=
  (isNegDiscr_iff.mp hD).1

theorem cmDiscr_eq_posForm_discrim (τ : UpperLowerHalfPlane) (hτ : IsCMPoint τ) :
    cmDiscr τ hτ = (cmPosForm τ hτ).discrim := by
  obtain ⟨ha, hgcd, hroot⟩ := cmPosForm_spec τ hτ
  rw [cmDiscr_eq_of_primitive_poly hτ ha.ne' hgcd hroot, BinaryQuadraticForm.discrim_def, discrim]

private theorem formRoot_eq_root {D : ℤ} {N : ℕ} (hD : D < 0) (Q : ↥(definiteForms D N)) :
    let _ : NeZero (-D).natAbs := ⟨by omega⟩
    formRoot hD Q = BinaryQuadraticForm.root (D := (-D).natAbs)
      ⟨Q.1, BinaryQuadraticForm.mem_posDef.mpr
        ⟨by have := (mem_definiteForms_iff.mp Q.2).2.1; omega,
          (mem_definiteForms_iff.mp Q.2).2.2.1⟩⟩ := by
  let _ : NeZero (-D).natAbs := ⟨by omega⟩
  apply UpperHalfPlane.ext
  rw [coe_formRoot, BinaryQuadraticForm.coe_root]
  have hnR : (((-D).natAbs : ℕ) : ℝ) = -(D : ℝ) := by
    have hnZ : ((-D).natAbs : ℤ) = -D := Int.natAbs_of_nonneg (by omega)
    rw [← Int.cast_natCast, hnZ, Int.cast_neg]
  have hsqrt : sqrtDiscr D = (Real.sqrt (-D : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp
    · simp
  rw [hnR, hsqrt]

private theorem formRoot_poly_eq_zero {D : ℤ} {N : ℕ} (hD : D < 0)
    (Q : ↥(definiteForms D N)) :
    (Q.1.a : ℂ) * (ofUpper (formRoot hD Q) : ℂ) ^ 2 +
      (Q.1.b : ℂ) * (ofUpper (formRoot hD Q) : ℂ) + (Q.1.c : ℂ) = 0 := by
  let _ : NeZero (-D).natAbs := ⟨by omega⟩
  let f : BinaryQuadraticForm.posDef (-D).natAbs :=
    ⟨Q.1, BinaryQuadraticForm.mem_posDef.mpr
      ⟨by have := (mem_definiteForms_iff.mp Q.2).2.1; omega,
        (mem_definiteForms_iff.mp Q.2).2.2.1⟩⟩
  have h := (BinaryQuadraticForm.eq_root_iff f (BinaryQuadraticForm.root f)).mp rfl
  rw [← formRoot_eq_root hD Q] at h
  simpa [coe_ofUpper] using h

private theorem conj_poly_eq_zero {a b c : ℤ} {z : ℂ}
    (h : (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0) :
    (a : ℂ) * (conj z) ^ 2 + (b : ℂ) * (conj z) + (c : ℂ) = 0 := by
  have hc := congrArg star h
  simpa using hc

private theorem cmPosForm_eq_of_poly {τ : UpperLowerHalfPlane} (hτ : IsCMPoint τ)
    {Q : BinaryQuadraticForm ℤ} (hprim : Q.IsPrimitive) (ha : 0 < Q.a)
    (hroot : (Q.a : ℂ) * τ.1 ^ 2 + (Q.b : ℂ) * τ.1 + (Q.c : ℂ) = 0) :
    cmPosForm τ hτ = Q := by
  obtain ⟨ha₀, hgcd₀, hroot₀⟩ := cmPosForm_spec τ hτ
  have hgcd : Int.gcd Q.a (Int.gcd Q.b Q.c) = 1 := by
    simpa [BinaryQuadraticForm.isPrimitive_iff, BinaryQuadraticForm.content_def] using hprim
  obtain ⟨hea, heb, hec⟩ := cm_quad_coeff_unique ha₀ hgcd₀ hroot₀ ha hgcd hroot
  ext <;> assumption

/-- CM point `τ_Q ∈ ℍ±` attached to a signed definite quadratic form `Q ∈ Q(D, N)±`
(Lemma 3.3). -/
def signedFormPoint {D : ℤ} {N : ℕ} (hD : D < 0)
    (Q : ↥(signedDefiniteForms D N)) : UpperLowerHalfPlane := by
  classical
  exact if hpos : Q.1 ∈ definiteForms D N then
    ofUpper (formRoot hD ⟨Q.1, hpos⟩)
  else
    conjHalfPlane (ofUpper (formRoot hD
      ⟨-Q.1, (mem_signedDefiniteForms_iff.mp Q.2).resolve_left hpos⟩))

@[simp]
theorem signedFormPoint_of_mem_definiteForms {D : ℤ} {N : ℕ} (hD : D < 0)
    {Q : ↥(signedDefiniteForms D N)} (hpos : Q.1 ∈ definiteForms D N) :
    signedFormPoint hD Q = ofUpper (formRoot hD ⟨Q.1, hpos⟩) := by
  classical
  simp [signedFormPoint, hpos]

@[simp]
theorem signedFormPoint_of_mem_negDefiniteForms {D : ℤ} {N : ℕ} (hD : D < 0)
    {Q : ↥(signedDefiniteForms D N)} (hneg : Q.1 ∈ negDefiniteForms D N) :
    signedFormPoint hD Q =
      conjHalfPlane (ofUpper (formRoot hD ⟨-Q.1, mem_negDefiniteForms_iff.mp hneg⟩)) := by
  have hnpos : Q.1 ∉ definiteForms D N :=
    Set.disjoint_right.mp (disjoint_definiteForms_negDefiniteForms D N) hneg
  classical
  simp [signedFormPoint, hnpos]

theorem signedFormPoint_val_eq {D : ℤ} {N₁ N₂ : ℕ} (hD : D < 0)
    {Q₁ : ↥(signedDefiniteForms D N₁)} {Q₂ : ↥(signedDefiniteForms D N₂)}
    (hQ : Q₁.1 = Q₂.1) :
    signedFormPoint hD Q₁ = signedFormPoint hD Q₂ := by
  rcases mem_signedDefiniteForms_iff.mp Q₁.2 with hpos₁ | hneg₁ <;>
    rcases mem_signedDefiniteForms_iff.mp Q₂.2 with hpos₂ | hneg₂
  · rw [signedFormPoint_of_mem_definiteForms hD hpos₁,
      signedFormPoint_of_mem_definiteForms hD hpos₂]
    congr 1
    apply UpperHalfPlane.ext
    rw [coe_formRoot, coe_formRoot, hQ]
  · exfalso
    have h₁ := (mem_definiteForms_iff.mp hpos₁).2.2.1
    have h₂ := (mem_definiteForms_iff.mp hneg₂).2.2.1
    have h₂' : 0 < -Q₂.1.a := h₂
    rw [← hQ] at h₂'
    omega
  · exfalso
    have h₁ := (mem_definiteForms_iff.mp hneg₁).2.2.1
    have h₂ := (mem_definiteForms_iff.mp hpos₂).2.2.1
    have h₁' : 0 < -Q₁.1.a := h₁
    rw [hQ] at h₁'
    omega
  · rw [signedFormPoint_of_mem_negDefiniteForms hD (mem_negDefiniteForms_iff.mpr hneg₁),
      signedFormPoint_of_mem_negDefiniteForms hD (mem_negDefiniteForms_iff.mpr hneg₂)]
    congr 2
    apply UpperHalfPlane.ext
    rw [coe_formRoot, coe_formRoot]
    simp only [BinaryQuadraticForm.neg_a, BinaryQuadraticForm.neg_b, hQ]

theorem isCMPoint_signedFormPoint {D : ℤ} {N : ℕ} (hD : D < 0)
    (Q : ↥(signedDefiniteForms D N)) : IsCMPoint (signedFormPoint hD Q) := by
  rcases mem_signedDefiniteForms_iff.mp Q.2 with hpos | hneg
  · have hm := mem_definiteForms_iff.mp hpos
    rw [signedFormPoint_of_mem_definiteForms hD hpos]
    refine (isCMPoint_iff_pos_lead _).mpr
      ⟨Q.1.a, Q.1.b, Q.1.c, hm.2.2.1, ?_, formRoot_poly_eq_zero hD ⟨Q.1, hpos⟩⟩
    simpa [BinaryQuadraticForm.isPrimitive_iff, BinaryQuadraticForm.content_def] using hm.1
  · have hm := mem_definiteForms_iff.mp hneg
    rw [signedFormPoint_of_mem_negDefiniteForms hD (mem_negDefiniteForms_iff.mpr hneg)]
    refine (isCMPoint_iff_pos_lead _).mpr ⟨(-Q.1).a, (-Q.1).b, (-Q.1).c, hm.2.2.1, ?_, ?_⟩
    · simpa [BinaryQuadraticForm.isPrimitive_iff, BinaryQuadraticForm.content_def] using hm.1
    · simpa [coe_conjHalfPlane] using conj_poly_eq_zero (formRoot_poly_eq_zero hD ⟨-Q.1, hneg⟩)

theorem cmPosForm_signedFormPoint_of_mem_definiteForms {D : ℤ} {N : ℕ} (hD : D < 0)
    {Q : ↥(signedDefiniteForms D N)} (hpos : Q.1 ∈ definiteForms D N) :
    cmPosForm (signedFormPoint hD Q) (isCMPoint_signedFormPoint hD Q) = Q.1 := by
  have hm := mem_definiteForms_iff.mp hpos
  have hcm := isCMPoint_signedFormPoint hD Q
  have hroot : (Q.1.a : ℂ) * (signedFormPoint hD Q).1 ^ 2 +
      (Q.1.b : ℂ) * (signedFormPoint hD Q).1 + (Q.1.c : ℂ) = 0 := by
    rw [signedFormPoint_of_mem_definiteForms hD hpos]
    exact formRoot_poly_eq_zero hD ⟨Q.1, hpos⟩
  exact cmPosForm_eq_of_poly hcm hm.1 hm.2.2.1 hroot

theorem cmPosForm_signedFormPoint_of_mem_negDefiniteForms {D : ℤ} {N : ℕ} (hD : D < 0)
    {Q : ↥(signedDefiniteForms D N)} (hneg : Q.1 ∈ negDefiniteForms D N) :
    cmPosForm (signedFormPoint hD Q) (isCMPoint_signedFormPoint hD Q) = -Q.1 := by
  have hneg' := mem_negDefiniteForms_iff.mp hneg
  have hm := mem_definiteForms_iff.mp hneg'
  have hcm := isCMPoint_signedFormPoint hD Q
  have hroot : ((-Q.1).a : ℂ) * (signedFormPoint hD Q).1 ^ 2 +
      ((-Q.1).b : ℂ) * (signedFormPoint hD Q).1 + ((-Q.1).c : ℂ) = 0 := by
    rw [signedFormPoint_of_mem_negDefiniteForms hD hneg, coe_conjHalfPlane]
    exact conj_poly_eq_zero (formRoot_poly_eq_zero hD ⟨-Q.1, hneg'⟩)
  exact cmPosForm_eq_of_poly hcm hm.1 hm.2.2.1 hroot

theorem signedFormPoint_mem_cmHalfPlane {D : ℤ} {N : ℕ} (hD : D < 0)
    (Q : ↥(signedDefiniteForms D N)) : signedFormPoint hD Q ∈ cmHalfPlane D N := by
  refine mem_cmHalfPlane_iff.mpr ⟨isCMPoint_signedFormPoint hD Q, ?_, ?_⟩
  · rcases mem_signedDefiniteForms_iff.mp Q.2 with hpos | hneg
    · rw [cmDiscr_eq_posForm_discrim, cmPosForm_signedFormPoint_of_mem_definiteForms hD hpos]
      exact (mem_definiteForms_iff.mp hpos).2.1
    · rw [cmDiscr_eq_posForm_discrim, cmPosForm_signedFormPoint_of_mem_negDefiniteForms hD
        (mem_negDefiniteForms_iff.mpr hneg)]
      exact (mem_definiteForms_iff.mp hneg).2.1
  · rcases mem_signedDefiniteForms_iff.mp Q.2 with hpos | hneg
    · rw [cmPosForm_signedFormPoint_of_mem_definiteForms hD hpos]
      exact (mem_definiteForms_iff.mp hpos).2.2.2
    · rw [cmPosForm_signedFormPoint_of_mem_negDefiniteForms hD
        (mem_negDefiniteForms_iff.mpr hneg)]
      exact (mem_definiteForms_iff.mp hneg).2.2.2

theorem signedFormPoint_formRightAct {D : ℤ} {N : ℕ} (hD : D < 0)
    (Q : ↥(signedDefiniteForms D N)) {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma1 N) :
    signedFormPoint hD
        ⟨formRightAct Q.1 γ, formRightAct_mem_signedDefiniteForms_of_mem_gamma1 hD Q.2 hγ⟩ =
      γ⁻¹ • signedFormPoint hD Q := by
  let _ : NeZero (-D).natAbs := ⟨by omega⟩
  rcases mem_signedDefiniteForms_iff.mp Q.2 with hpos | hneg
  · have hpos' : formRightAct Q.1 γ ∈ definiteForms D N :=
      formRightAct_mem_definiteForms_of_mem_gamma1 hD hpos hγ
    rw [signedFormPoint_of_mem_definiteForms hD hpos,
      signedFormPoint_of_mem_definiteForms hD hpos', ← ofUpper_smul]
    congr 1
    rw [formRoot_eq_root hD ⟨formRightAct Q.1 γ, hpos'⟩, formRoot_eq_root hD ⟨Q.1, hpos⟩]
    have hsmul : (⟨formRightAct Q.1 γ, BinaryQuadraticForm.mem_posDef.mpr
          ⟨by have := (mem_definiteForms_iff.mp hpos').2.1; omega,
            (mem_definiteForms_iff.mp hpos').2.2.1⟩⟩ : BinaryQuadraticForm.posDef (-D).natAbs) =
        γ⁻¹ • ⟨Q.1, BinaryQuadraticForm.mem_posDef.mpr
          ⟨by have := (mem_definiteForms_iff.mp hpos).2.1; omega,
            (mem_definiteForms_iff.mp hpos).2.2.1⟩⟩ := by
      ext1
      exact formRightAct_def Q.1 γ
    rw [hsmul, BinaryQuadraticForm.root_smul]
  · have hneg' : formRightAct Q.1 γ ∈ negDefiniteForms D N := by
      rw [mem_negDefiniteForms_iff, ← formRightAct_neg]
      exact formRightAct_mem_definiteForms_of_mem_gamma1 hD hneg hγ
    rw [signedFormPoint_of_mem_negDefiniteForms hD (mem_negDefiniteForms_iff.mpr hneg),
      signedFormPoint_of_mem_negDefiniteForms hD hneg', ← conjHalfPlane_smul, ← ofUpper_smul]
    congr 2
    have hneg'' := mem_negDefiniteForms_iff.mp hneg'
    rw [formRoot_eq_root hD ⟨-formRightAct Q.1 γ, hneg''⟩, formRoot_eq_root hD ⟨-Q.1, hneg⟩]
    have hsmul : (⟨-formRightAct Q.1 γ, BinaryQuadraticForm.mem_posDef.mpr
          ⟨by have := (mem_definiteForms_iff.mp hneg'').2.1; omega,
            (mem_definiteForms_iff.mp hneg'').2.2.1⟩⟩ : BinaryQuadraticForm.posDef (-D).natAbs) =
        γ⁻¹ • ⟨-Q.1, BinaryQuadraticForm.mem_posDef.mpr
          ⟨by have := (mem_definiteForms_iff.mp hneg).2.1; omega,
            (mem_definiteForms_iff.mp hneg).2.2.1⟩⟩ := by
      ext1
      change -formRightAct Q.1 γ = γ⁻¹ • (-Q.1)
      rw [← formRightAct_neg, formRightAct_def]
    rw [hsmul, BinaryQuadraticForm.root_smul]

private theorem smul_cm_poly_eq_zero (γ : SL(2, ℤ)) {τ : UpperLowerHalfPlane}
    {Q : BinaryQuadraticForm ℤ}
    (hroot : (Q.a : ℂ) * τ.1 ^ 2 + (Q.b : ℂ) * τ.1 + (Q.c : ℂ) = 0) :
    ((γ • Q).a : ℂ) * (γ • τ).1 ^ 2 + ((γ • Q).b : ℂ) * (γ • τ).1 +
      ((γ • Q).c : ℂ) = 0 := by
  have hd : (γ 1 0 : ℂ) * τ.1 + (γ 1 1 : ℂ) ≠ 0 := sl2z_denom_ne_zero γ τ
  have hdet : (γ 0 0 : ℂ) * (γ 1 1 : ℂ) - (γ 0 1 : ℂ) * (γ 1 0 : ℂ) = 1 := by
    have h := γ.det_coe
    rw [Matrix.det_fin_two] at h
    exact_mod_cast h
  have hid : ((γ • Q).a : ℂ) * ((γ 0 0 : ℂ) * τ.1 + (γ 0 1 : ℂ)) ^ 2 +
      ((γ • Q).b : ℂ) * ((γ 0 0 : ℂ) * τ.1 + (γ 0 1 : ℂ)) *
        ((γ 1 0 : ℂ) * τ.1 + (γ 1 1 : ℂ)) +
      ((γ • Q).c : ℂ) * ((γ 1 0 : ℂ) * τ.1 + (γ 1 1 : ℂ)) ^ 2 =
      ((γ 0 0 : ℂ) * (γ 1 1 : ℂ) - (γ 0 1 : ℂ) * (γ 1 0 : ℂ)) ^ 2 *
        ((Q.a : ℂ) * τ.1 ^ 2 + (Q.b : ℂ) * τ.1 + (Q.c : ℂ)) := by
    rw [BinaryQuadraticForm.smul_a, BinaryQuadraticForm.smul_b, BinaryQuadraticForm.smul_c]
    push_cast
    ring
  rw [coe_sl2z_smul]
  rw [← mul_eq_zero_iff_right (pow_ne_zero 2 hd)]
  calc
    (((γ • Q).a : ℂ) * (((γ 0 0 : ℂ) * τ.1 + (γ 0 1 : ℂ)) /
        ((γ 1 0 : ℂ) * τ.1 + (γ 1 1 : ℂ))) ^ 2 +
      ((γ • Q).b : ℂ) * (((γ 0 0 : ℂ) * τ.1 + (γ 0 1 : ℂ)) /
        ((γ 1 0 : ℂ) * τ.1 + (γ 1 1 : ℂ))) + ((γ • Q).c : ℂ)) *
        ((γ 1 0 : ℂ) * τ.1 + (γ 1 1 : ℂ)) ^ 2
      = ((γ • Q).a : ℂ) * ((γ 0 0 : ℂ) * τ.1 + (γ 0 1 : ℂ)) ^ 2 +
          ((γ • Q).b : ℂ) * ((γ 0 0 : ℂ) * τ.1 + (γ 0 1 : ℂ)) *
            ((γ 1 0 : ℂ) * τ.1 + (γ 1 1 : ℂ)) +
          ((γ • Q).c : ℂ) * ((γ 1 0 : ℂ) * τ.1 + (γ 1 1 : ℂ)) ^ 2 := by
        have hd' : τ.1 * (γ 1 0 : ℂ) + (γ 1 1 : ℂ) ≠ 0 := by rwa [mul_comm]
        field_simp [hd']
    _ = ((γ 0 0 : ℂ) * (γ 1 1 : ℂ) - (γ 0 1 : ℂ) * (γ 1 0 : ℂ)) ^ 2 *
          ((Q.a : ℂ) * τ.1 ^ 2 + (Q.b : ℂ) * τ.1 + (Q.c : ℂ)) := hid
    _ = 0 := by rw [hdet, one_pow, one_mul, hroot]

theorem IsCMPoint.smul (γ : SL(2, ℤ)) {τ : UpperLowerHalfPlane} (hτ : IsCMPoint τ) :
    IsCMPoint (γ • τ) := by
  let Q := cmPosForm τ hτ
  have hspec := cmPosForm_spec τ hτ
  have hprim := (BinaryQuadraticForm.isPrimitive_smul_iff Q γ).mpr (cmPosForm_isPrimitive τ hτ)
  have hdisc := cmDiscr_isNegDiscr τ hτ
  have ha : 0 < (γ • Q).a := by
    let _ : NeZero (-cmDiscr τ hτ).natAbs := ⟨by have := hdisc.lt_zero; omega⟩
    have hmem : Q ∈ BinaryQuadraticForm.posDef (-cmDiscr τ hτ).natAbs :=
      BinaryQuadraticForm.mem_posDef.mpr
        ⟨by rw [← cmDiscr_eq_posForm_discrim τ hτ]; have := hdisc.lt_zero; omega, hspec.1⟩
    exact (BinaryQuadraticForm.mem_posDef.mp (SubMulAction.smul_mem _ γ hmem)).2
  have hgcd : Int.gcd (γ • Q).a (Int.gcd (γ • Q).b (γ • Q).c) = 1 := by
    simpa [BinaryQuadraticForm.isPrimitive_iff, BinaryQuadraticForm.content_def] using hprim
  exact (isCMPoint_iff_pos_lead _).mpr
    ⟨(γ • Q).a, (γ • Q).b, (γ • Q).c, ha, hgcd, smul_cm_poly_eq_zero γ hspec.2.2⟩

theorem cmPosForm_smul (γ : SL(2, ℤ)) {τ : UpperLowerHalfPlane} (hτ : IsCMPoint τ) :
    cmPosForm (γ • τ) (hτ.smul γ) = γ • cmPosForm τ hτ := by
  let Q := cmPosForm τ hτ
  have hspec := cmPosForm_spec τ hτ
  have hprim := (BinaryQuadraticForm.isPrimitive_smul_iff Q γ).mpr (cmPosForm_isPrimitive τ hτ)
  have hdisc := cmDiscr_isNegDiscr τ hτ
  have ha : 0 < (γ • Q).a := by
    let _ : NeZero (-cmDiscr τ hτ).natAbs := ⟨by have := hdisc.lt_zero; omega⟩
    have hmem : Q ∈ BinaryQuadraticForm.posDef (-cmDiscr τ hτ).natAbs :=
      BinaryQuadraticForm.mem_posDef.mpr
        ⟨by rw [← cmDiscr_eq_posForm_discrim τ hτ]; have := hdisc.lt_zero; omega, hspec.1⟩
    exact (BinaryQuadraticForm.mem_posDef.mp (SubMulAction.smul_mem _ γ hmem)).2
  exact cmPosForm_eq_of_poly (hτ.smul γ) hprim ha (smul_cm_poly_eq_zero γ hspec.2.2)

theorem cmDiscr_smul (γ : SL(2, ℤ)) {τ : UpperLowerHalfPlane} (hτ : IsCMPoint τ) :
    cmDiscr (γ • τ) (hτ.smul γ) = cmDiscr τ hτ := by
  rw [cmDiscr_eq_posForm_discrim, cmPosForm_smul, BinaryQuadraticForm.discrim_smul,
    ← cmDiscr_eq_posForm_discrim]

theorem cmDiscr_eq_of_halfPlaneMk_eq {Γ : Subgroup SL(2, ℤ)} {τ₁ τ₂ : UpperLowerHalfPlane}
    (h₁ : IsCMPoint τ₁) (h₂ : IsCMPoint τ₂) (heq : halfPlaneMk Γ τ₁ = halfPlaneMk Γ τ₂) :
    cmDiscr τ₁ h₁ = cmDiscr τ₂ h₂ := by
  obtain ⟨γ, -, rfl⟩ := (halfPlaneMk_eq_iff Γ).mp heq
  exact cmDiscr_smul γ h₂

/-- Well-defined discriminant `D_{[τ]}` of a CM orbit point `[τ] ∈ Γ \ ℍ±`. -/
def quotCMDiscr {Γ : Subgroup SL(2, ℤ)} (x : HalfPlaneQuot Γ)
    (hx : x ∈ halfPlaneMk Γ '' {τ | IsCMPoint τ}) : ℤ :=
  cmDiscr hx.choose hx.choose_spec.1

@[simp]
theorem quotCMDiscr_mk {Γ : Subgroup SL(2, ℤ)} {τ : UpperLowerHalfPlane} (hτ : IsCMPoint τ)
    (hx : halfPlaneMk Γ τ ∈ halfPlaneMk Γ '' {τ | IsCMPoint τ}) :
    quotCMDiscr (halfPlaneMk Γ τ) hx = cmDiscr τ hτ :=
  cmDiscr_eq_of_halfPlaneMk_eq hx.choose_spec.1 hτ hx.choose_spec.2

theorem quotCMDiscr_halfPlaneQuotMap {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} (hΓ : Γ₁ ≤ Γ₂)
    (x : HalfPlaneQuot Γ₁) (hx : x ∈ halfPlaneMk Γ₁ '' {τ | IsCMPoint τ})
    (hx' : halfPlaneQuotMap hΓ x ∈ halfPlaneMk Γ₂ '' {τ | IsCMPoint τ}) :
    quotCMDiscr (halfPlaneQuotMap hΓ x) hx' = quotCMDiscr x hx := by
  obtain ⟨τ, hτ, rfl⟩ := hx
  have hτ' : IsCMPoint τ := hτ
  have hxmk : halfPlaneMk Γ₁ τ ∈ halfPlaneMk Γ₁ '' {τ | IsCMPoint τ} := ⟨τ, hτ', rfl⟩
  have hx'mk : halfPlaneMk Γ₂ τ ∈ halfPlaneMk Γ₂ '' {τ | IsCMPoint τ} := ⟨τ, hτ', rfl⟩
  calc
    quotCMDiscr (halfPlaneQuotMap hΓ (halfPlaneMk Γ₁ τ)) hx' =
        quotCMDiscr (halfPlaneMk Γ₂ τ) hx'mk := by
      simp [halfPlaneQuotMap_mk, quotCMDiscr_mk hτ']
    _ = cmDiscr τ hτ' := quotCMDiscr_mk hτ' hx'mk
    _ = quotCMDiscr (halfPlaneMk Γ₁ τ) hxmk := (quotCMDiscr_mk hτ' hxmk).symm

/-- Entrywise congruence `γ₁ ≡ γ₂ (mod M M₂(ℤ))` on `SL(2, ℤ)`. -/
def SL2CongrMod (M : ℕ) (γ₁ γ₂ : SL(2, ℤ)) : Prop :=
  ∀ i j : Fin 2, (M : ℤ) ∣ γ₁ i j - γ₂ i j

theorem sl2CongrMod_def (M : ℕ) (γ₁ γ₂ : SL(2, ℤ)) :
    SL2CongrMod M γ₁ γ₂ = (∀ i j : Fin 2, (M : ℤ) ∣ γ₁ i j - γ₂ i j) := (rfl)

theorem sl2CongrMod_iff {M : ℕ} {γ₁ γ₂ : SL(2, ℤ)} :
    SL2CongrMod M γ₁ γ₂ ↔ ∀ i j : Fin 2, (M : ℤ) ∣ γ₁ i j - γ₂ i j := Iff.rfl

theorem sl2CongrMod_iff_map_zmod {M : ℕ} {γ₁ γ₂ : SL(2, ℤ)} :
    SL2CongrMod M γ₁ γ₂ ↔
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod M)) γ₁ =
        Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod M)) γ₂ := by
  rw [sl2CongrMod_iff, Matrix.SpecialLinearGroup.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  change (M : ℤ) ∣ γ₁ i j - γ₂ i j ↔ (γ₁ i j : ZMod M) = (γ₂ i j : ZMod M)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]

theorem sl2CongrMod_refl (M : ℕ) (γ : SL(2, ℤ)) : SL2CongrMod M γ γ :=
  fun _ _ ↦ by simp

theorem sl2CongrMod_symm {M : ℕ} {γ₁ γ₂ : SL(2, ℤ)} (h : SL2CongrMod M γ₁ γ₂) :
    SL2CongrMod M γ₂ γ₁ :=
  fun i j ↦ by simpa using dvd_neg.mpr (h i j)

theorem sl2CongrMod_trans {M : ℕ} {γ₁ γ₂ γ₃ : SL(2, ℤ)}
    (h₁₂ : SL2CongrMod M γ₁ γ₂) (h₂₃ : SL2CongrMod M γ₂ γ₃) :
    SL2CongrMod M γ₁ γ₃ :=
  fun i j ↦ by
    have h := dvd_add (h₁₂ i j) (h₂₃ i j)
    simpa [sub_add_sub_cancel] using h

theorem sl2CongrMod_of_dvd {M N : ℕ} (hMN : M ∣ N) {γ₁ γ₂ : SL(2, ℤ)}
    (h : SL2CongrMod N γ₁ γ₂) : SL2CongrMod M γ₁ γ₂ :=
  fun i j ↦ dvd_trans (Int.natCast_dvd_natCast.mpr hMN) (h i j)

theorem mem_gamma_iff_sl2CongrMod (N : ℕ) (γ : SL(2, ℤ)) :
    γ ∈ CongruenceSubgroup.Gamma N ↔ SL2CongrMod N γ 1 := by
  rw [CongruenceSubgroup.Gamma_mem]
  constructor
  · rintro ⟨h00, h01, h10, h11⟩ i j
    fin_cases i <;> fin_cases j
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa [sub_eq_zero] using h00
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using h01
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using h10
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa [sub_eq_zero] using h11
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h00 := h 0 0
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub] at h00
      simpa [sub_eq_zero] using h00
    · have h01 := h 0 1
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h01
      simpa using h01
    · have h10 := h 1 0
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h10
      simpa using h10
    · have h11 := h 1 1
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub] at h11
      simpa [sub_eq_zero] using h11

/-- Entrywise anti-congruence `γ₁ ≡ -γ₂ (mod M M₂(ℤ))` on `SL(2, ℤ)`. -/
def SL2NegCongrMod (M : ℕ) (γ₁ γ₂ : SL(2, ℤ)) : Prop :=
  ∀ i j : Fin 2, (M : ℤ) ∣ γ₁ i j + γ₂ i j

theorem sl2NegCongrMod_def (M : ℕ) (γ₁ γ₂ : SL(2, ℤ)) :
    SL2NegCongrMod M γ₁ γ₂ = (∀ i j : Fin 2, (M : ℤ) ∣ γ₁ i j + γ₂ i j) := (rfl)

theorem sl2NegCongrMod_iff {M : ℕ} {γ₁ γ₂ : SL(2, ℤ)} :
    SL2NegCongrMod M γ₁ γ₂ ↔ ∀ i j : Fin 2, (M : ℤ) ∣ γ₁ i j + γ₂ i j := Iff.rfl

theorem sl2NegCongrMod_iff_sl2CongrMod_neg {M : ℕ} {γ₁ γ₂ : SL(2, ℤ)} :
    SL2NegCongrMod M γ₁ γ₂ ↔ SL2CongrMod M γ₁ (-γ₂) := by
  simp only [sl2NegCongrMod_iff, sl2CongrMod_iff, Matrix.SpecialLinearGroup.coe_neg,
    Matrix.neg_apply, sub_neg_eq_add]

/-- Canonical embedding `SL(2, ℤ) →* SL(2, ℤ_[p])`. -/
def sl2ZToPadic (p : ℕ) [Fact p.Prime] : SL(2, ℤ) →* SL(2, ℤ_[p]) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p])

@[simp]
theorem sl2ZToPadic_apply (p : ℕ) [Fact p.Prime] (γ : SL(2, ℤ)) (i j : Fin 2) :
    sl2ZToPadic p γ i j = (γ i j : ℤ_[p]) := (rfl)

theorem tendsto_sl2ZToPadic_of_mod_pow {p : ℕ} [Fact p.Prime] {γ : ℕ+ → SL(2, ℤ)}
    {g : SL(2, ℤ_[p])}
    (hmod : ∀ n : ℕ+, ∀ i j : Fin 2, ((p : ℤ_[p]) ^ (n : ℕ)) ∣ ((γ n i j : ℤ_[p]) - g i j)) :
    Filter.Tendsto (fun n : ℕ ↦ sl2ZToPadic p (γ ⟨n + 1, Nat.succ_pos n⟩))
      Filter.atTop (nhds g) := by
  have hcoe : Filter.Tendsto
      (fun n : ℕ ↦ (sl2ZToPadic p (γ ⟨n + 1, Nat.succ_pos n⟩) : Matrix (Fin 2) (Fin 2) ℤ_[p]))
      Filter.atTop (nhds (g : Matrix (Fin 2) (Fin 2) ℤ_[p])) := by
    change Filter.Tendsto
        (fun n : ℕ ↦ fun i j : Fin 2 ↦ sl2ZToPadic p (γ ⟨n + 1, Nat.succ_pos n⟩) i j)
        Filter.atTop (nhds (fun i j : Fin 2 ↦ g i j))
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro j
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hp_one : (1 : ℝ) < (p : ℝ) := by
      exact_mod_cast (Fact.out : p.Prime).one_lt
    have hp_inv_nonneg : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
    have hp_inv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_one
    have hpow0 : Filter.Tendsto (fun n : ℕ ↦ ((p : ℝ)⁻¹) ^ (n + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hp_inv_nonneg hp_inv_lt).comp
        (Filter.tendsto_add_atTop_nat 1)
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hpow0
    obtain ⟨c, hc⟩ := hmod ⟨n + 1, Nat.succ_pos n⟩ i j
    change ‖((γ ⟨n + 1, Nat.succ_pos n⟩ i j : ℤ) : ℤ_[p]) - g i j‖ ≤ ((p : ℝ)⁻¹) ^ (n + 1)
    rw [hc, norm_mul, PadicInt.norm_p_pow]
    have hc1 : ‖c‖ ≤ 1 := PadicInt.norm_le_one c
    have hpow_eq : (p : ℝ) ^ (-(n + 1 : ℕ) : ℤ) = ((p : ℝ)⁻¹) ^ (n + 1) := by
      rw [_root_.zpow_neg, zpow_natCast, inv_pow]
    calc
      (p : ℝ) ^ (-(n + 1 : ℕ) : ℤ) * ‖c‖ ≤ (p : ℝ) ^ (-(n + 1 : ℕ) : ℤ) * 1 := by
        gcongr
      _ = ((p : ℝ)⁻¹) ^ (n + 1) := by rw [mul_one, hpow_eq]
  exact tendsto_subtype_rng.mpr hcoe

private theorem sl2CongrMod_one_of_steps {p : ℕ} {γ : ℕ+ → SL(2, ℤ)}
    (hstep : ∀ n : ℕ+, SL2CongrMod (p ^ (n : ℕ)) (γ (n + 1)) (γ n))
    (hone : SL2CongrMod p (γ 1) 1) (n : ℕ+) : SL2CongrMod p (γ n) 1 := by
  obtain ⟨m, hm⟩ := n
  induction m with
  | zero => exact False.elim (Nat.lt_irrefl 0 hm)
  | succ k ih =>
    cases k with
    | zero => exact hone
    | succ k' =>
      have hk : SL2CongrMod p (γ ⟨k' + 1, Nat.succ_pos k'⟩) 1 := ih (Nat.succ_pos k')
      have hs : SL2CongrMod (p ^ (k' + 1)) (γ (⟨k' + 1, Nat.succ_pos k'⟩ + 1))
          (γ ⟨k' + 1, Nat.succ_pos k'⟩) := hstep ⟨k' + 1, Nat.succ_pos k'⟩
      have hdvd : p ∣ p ^ (k' + 1) := dvd_pow_self p (Nat.succ_ne_zero k')
      have hs' : SL2CongrMod p (γ ⟨k' + 2, Nat.succ_pos (k' + 1)⟩)
          (γ ⟨k' + 1, Nat.succ_pos k'⟩) := sl2CongrMod_of_dvd hdvd hs
      exact sl2CongrMod_trans hs' hk

theorem padic_limit_eq_of_congr_or_neg_congr {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {γ γ' : ℕ+ → SL(2, ℤ)} {g g' : SL(2, ℤ_[p])}
    (hlim : Filter.Tendsto (fun n : ℕ ↦ sl2ZToPadic p (γ ⟨n + 1, Nat.succ_pos n⟩))
      Filter.atTop (nhds g))
    (hlim' : Filter.Tendsto (fun n : ℕ ↦ sl2ZToPadic p (γ' ⟨n + 1, Nat.succ_pos n⟩))
      Filter.atTop (nhds g'))
    (hstep : ∀ n : ℕ+, SL2CongrMod (p ^ (n : ℕ)) (γ (n + 1)) (γ n))
    (hstep' : ∀ n : ℕ+, SL2CongrMod (p ^ (n : ℕ)) (γ' (n + 1)) (γ' n))
    (hone : SL2CongrMod p (γ 1) 1) (hone' : SL2CongrMod p (γ' 1) 1)
    (hor : ∀ n : ℕ+, SL2CongrMod (p ^ (n : ℕ)) (γ n) (γ' n) ∨
      SL2NegCongrMod (p ^ (n : ℕ)) (γ n) (γ' n)) :
    (∀ n : ℕ+, SL2CongrMod (p ^ (n : ℕ)) (γ n) (γ' n)) ∧ g = g' := by
  have hall : ∀ n : ℕ+, SL2CongrMod (p ^ (n : ℕ)) (γ n) (γ' n) := by
    intro n
    rcases hor n with hcongr | hneg
    · exact hcongr
    · exfalso
      have h1 : SL2CongrMod p (γ n) 1 := sl2CongrMod_one_of_steps hstep hone n
      have h1' : SL2CongrMod p (γ' n) 1 := sl2CongrMod_one_of_steps hstep' hone' n
      have hp_dvd_pow : (p : ℤ) ∣ (p ^ (n : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (dvd_pow_self p n.2.ne')
      have hd_neg : (p : ℤ) ∣ γ n 0 0 + γ' n 0 0 := dvd_trans hp_dvd_pow (hneg 0 0)
      have hd_1 : (p : ℤ) ∣ γ n 0 0 - 1 := by simpa using h1 0 0
      have hd_1' : (p : ℤ) ∣ γ' n 0 0 - 1 := by simpa using h1' 0 0
      have hd_two : (p : ℤ) ∣ 2 := by
        have hcomb : (2 : ℤ) = (γ n 0 0 + γ' n 0 0) - (γ n 0 0 - 1) - (γ' n 0 0 - 1) := by ring
        rw [hcomb]
        exact dvd_sub (dvd_sub hd_neg hd_1) hd_1'
      have hp2 : p ∣ 2 := Int.natCast_dvd_natCast.mp hd_two
      rcases (Nat.dvd_prime Nat.prime_two).mp hp2 with h1p | h2p
      · exact (Fact.out : p.Prime).ne_one h1p
      · exact hp h2p
  refine ⟨hall, ?_⟩
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  have hlim_ij :
      Filter.Tendsto (fun n : ℕ ↦ ((γ ⟨n + 1, Nat.succ_pos n⟩ i j : ℤ) : ℤ_[p]))
        Filter.atTop (nhds (g i j)) := by
    have hcont : Continuous (fun A : SL(2, ℤ_[p]) ↦ A i j) :=
      (_root_.continuous_apply j).comp
        (Matrix.SpecialLinearGroup.continuous_apply _ continuous_id i)
    exact (hcont.tendsto g).comp hlim
  have hlim'_ij :
      Filter.Tendsto (fun n : ℕ ↦ ((γ' ⟨n + 1, Nat.succ_pos n⟩ i j : ℤ) : ℤ_[p]))
        Filter.atTop (nhds (g' i j)) := by
    have hcont : Continuous (fun A : SL(2, ℤ_[p]) ↦ A i j) :=
      (_root_.continuous_apply j).comp
        (Matrix.SpecialLinearGroup.continuous_apply _ continuous_id i)
    exact (hcont.tendsto g').comp hlim'
  have hdiff_lim : Filter.Tendsto
      (fun n : ℕ ↦ ((γ ⟨n + 1, Nat.succ_pos n⟩ i j -
        γ' ⟨n + 1, Nat.succ_pos n⟩ i j : ℤ) : ℤ_[p]))
      Filter.atTop (nhds (g i j - g' i j)) := by
    have hsub := hlim_ij.sub hlim'_ij
    simpa only [Int.cast_sub] using hsub
  have hp_one : (1 : ℝ) < (p : ℝ) := by
    exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpow0 : Filter.Tendsto (fun n : ℕ ↦ ((p : ℝ)⁻¹) ^ (n + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by positivity))
      (inv_lt_one_of_one_lt₀ hp_one)).comp (Filter.tendsto_add_atTop_nat 1)
  have hnorm0 : Filter.Tendsto
      (fun n : ℕ ↦ ‖((γ ⟨n + 1, Nat.succ_pos n⟩ i j -
        γ' ⟨n + 1, Nat.succ_pos n⟩ i j : ℤ) : ℤ_[p])‖)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hpow0
    have hd := hall ⟨n + 1, Nat.succ_pos n⟩ i j
    have hle := (PadicInt.norm_int_le_pow_iff_dvd).mpr (by simpa using hd)
    have hpow_eq : (p : ℝ) ^ (-(n + 1 : ℕ) : ℤ) = ((p : ℝ)⁻¹) ^ (n + 1) := by
      rw [_root_.zpow_neg, zpow_natCast, inv_pow]
    calc
      ‖((γ ⟨n + 1, Nat.succ_pos n⟩ i j -
          γ' ⟨n + 1, Nat.succ_pos n⟩ i j : ℤ) : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(n + 1 : ℕ) : ℤ) := hle
      _ = ((p : ℝ)⁻¹) ^ (n + 1) := hpow_eq
  have hdiff0 : Filter.Tendsto
      (fun n : ℕ ↦ ((γ ⟨n + 1, Nat.succ_pos n⟩ i j -
        γ' ⟨n + 1, Nat.succ_pos n⟩ i j : ℤ) : ℤ_[p]))
      Filter.atTop (nhds 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0
  exact sub_eq_zero.mp (tendsto_nhds_unique hdiff_lim hdiff0)

theorem neg_one_smul_upperLower (τ : UpperLowerHalfPlane) :
    (-1 : SL(2, ℤ)) • τ = τ := by
  apply Subtype.ext
  rw [coe_sl2z_smul]
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
    Matrix.neg_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), neg_zero, Int.cast_neg, Int.cast_one,
    Int.cast_zero, zero_mul, add_zero, zero_add]
  rw [neg_one_mul, div_neg_eq_neg_div, div_one, neg_neg]

private theorem isCMPoint_conjHalfPlane {τ : UpperLowerHalfPlane} (hτ : IsCMPoint τ) :
    IsCMPoint (conjHalfPlane τ) := by
  obtain ⟨a, b, c, ha, hgcd, hroot⟩ := (isCMPoint_iff_pos_lead τ).mp hτ
  exact (isCMPoint_iff_pos_lead _).mpr
    ⟨a, b, c, ha, hgcd, by simpa [coe_conjHalfPlane] using conj_poly_eq_zero hroot⟩

private theorem cmPosForm_conjHalfPlane {τ : UpperLowerHalfPlane} (hτ : IsCMPoint τ) :
    cmPosForm (conjHalfPlane τ) (isCMPoint_conjHalfPlane hτ) = cmPosForm τ hτ := by
  have hspec := cmPosForm_spec τ hτ
  exact cmPosForm_eq_of_poly (isCMPoint_conjHalfPlane hτ) (cmPosForm_isPrimitive τ hτ) hspec.1
    (by simpa [coe_conjHalfPlane] using conj_poly_eq_zero hspec.2.2)

private theorem cmDiscr_conjHalfPlane {τ : UpperLowerHalfPlane} (hτ : IsCMPoint τ) :
    cmDiscr (conjHalfPlane τ) (isCMPoint_conjHalfPlane hτ) = cmDiscr τ hτ := by
  rw [cmDiscr_eq_posForm_discrim, cmPosForm_conjHalfPlane, ← cmDiscr_eq_posForm_discrim]

private theorem stabilizer_pos_im_eq_pair {τ : UpperLowerHalfPlane} (hup : 0 < τ.1.im)
    (hτ : IsCMPoint τ) (h3 : cmDiscr τ hτ ≠ -3) (h4 : cmDiscr τ hτ ≠ -4) :
    {γ : SL(2, ℤ) | γ • τ = τ} = ({1, -1} : Set SL(2, ℤ)) := by
  ext γ
  constructor
  · intro hγ
    set D := cmDiscr τ hτ
    have hD : D < 0 := (cmDiscr_isNegDiscr τ hτ).lt_zero
    let _ : NeZero (-D).natAbs := ⟨by omega⟩
    let Q := cmPosForm τ hτ
    have hspec := cmPosForm_spec τ hτ
    have hprim := cmPosForm_isPrimitive τ hτ
    have hQD : Q.discrim = D := (cmDiscr_eq_posForm_discrim τ hτ).symm
    have hposDef : Q.discrim = -((-D).natAbs : ℤ) := by
      have : ((-D).natAbs : ℤ) = -D := Int.natAbs_of_nonneg (by omega)
      omega
    let f : BinaryQuadraticForm.posDef (-D).natAbs :=
      ⟨Q, BinaryQuadraticForm.mem_posDef.mpr ⟨hposDef, hspec.1⟩⟩
    let z : ℍ := ⟨τ.1, hup⟩
    have hz : z = BinaryQuadraticForm.root f :=
      (BinaryQuadraticForm.eq_root_iff f z).mpr hspec.2.2
    have hγz : γ • z = z := by
      apply ofUpper_injective
      have hzτ : ofUpper z = τ := Subtype.ext (coe_ofUpper z)
      rw [ofUpper_smul, hzτ]
      exact hγ
    have hstab_f : γ ∈ MulAction.stabilizer SL(2, ℤ) f := by
      rw [← BinaryQuadraticForm.stabilizer_root f, ← hz]
      exact hγz
    have hstab_Q : γ ∈ MulAction.stabilizer SL(2, ℤ) Q := by
      rw [MulAction.mem_stabilizer_iff] at hstab_f ⊢
      exact congrArg Subtype.val hstab_f
    let e := BinaryQuadraticForm.stabilizerEquivNormOneUnits hprim hQD
    let u := e ⟨γ, hstab_Q⟩
    have hmod : D % 4 = 0 ∨ D % 4 = 1 := hQD ▸ Q.discrim_emod_four_eq_zero_or_one
    rcases QuadraticOrder.units_eq_one_or_neg_one_of_neg D hmod hD h3 h4 u.1 with hu1 | hu_neg1
    · left
      have hu_eq : u = 1 := Subtype.ext hu1
      have hsymm : (⟨γ, hstab_Q⟩ : MulAction.stabilizer SL(2, ℤ) Q) = 1 := by
        simpa [u] using congrArg e.symm hu_eq
      exact congrArg Subtype.val hsymm
    · right
      let u_neg : QuadraticOrder.normOneUnits D hmod :=
        ⟨-1, QuadraticOrder.neg_one_mem_normOneUnits D hmod⟩
      have hu_eq : u = u_neg := Subtype.ext hu_neg1
      have hsymm : (⟨γ, hstab_Q⟩ : MulAction.stabilizer SL(2, ℤ) Q) = e.symm u_neg := by
        simpa [u] using congrArg e.symm hu_eq
      have hγ_eq : γ = (e.symm u_neg : SL(2, ℤ)) := congrArg Subtype.val hsymm
      have hmat := BinaryQuadraticForm.map_stabilizerEquivNormOneUnits_symm_apply hprim hQD u_neg
      rw [← hγ_eq] at hmat
      have hcoe_neg : (((u_neg : (QuadraticOrder.toSubalgebra D hmod)ˣ) :
          QuadraticAlgebra ℚ (D : ℚ) 0)) = -1 := by
        have h1 : (u_neg : (QuadraticOrder.toSubalgebra D hmod)ˣ) = -1 := rfl
        rw [h1]
        change ((-(1 : QuadraticOrder.toSubalgebra D hmod) :
          QuadraticOrder.toSubalgebra D hmod) : QuadraticAlgebra ℚ (D : ℚ) 0) = -1
        simp
      have hre : (((u_neg : (QuadraticOrder.toSubalgebra D hmod)ˣ) :
          QuadraticAlgebra ℚ (D : ℚ) 0)).re = -1 := by
        rw [hcoe_neg]
        rfl
      have him : (((u_neg : (QuadraticOrder.toSubalgebra D hmod)ˣ) :
          QuadraticAlgebra ℚ (D : ℚ) 0)).im = 0 := by
        rw [hcoe_neg]
        rfl
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M i j) hmat
      simp only [Matrix.map_apply] at hij
      change (γ i j : ℤ) = ((-1 : SL(2, ℤ)) i j : ℤ)
      apply Int.cast_injective (α := ℚ)
      fin_cases i <;> fin_cases j <;> simpa [hre, him] using hij
  · rintro (rfl | rfl)
    · exact one_smul SL(2, ℤ) τ
    · exact neg_one_smul_upperLower τ

theorem cm_stabilizer_eq_pair {τ : UpperLowerHalfPlane} (hτ : IsCMPoint τ)
    (h3 : cmDiscr τ hτ ≠ -3) (h4 : cmDiscr τ hτ ≠ -4) :
    {γ : SL(2, ℤ) | γ • τ = τ} = ({1, -1} : Set SL(2, ℤ)) := by
  rcases lt_or_gt_of_ne τ.2 with hlo | hup
  · have hup' : 0 < (conjHalfPlane τ).1.im := by
      simp [coe_conjHalfPlane, hlo]
    have hconj : {γ : SL(2, ℤ) | γ • conjHalfPlane τ = conjHalfPlane τ} =
        ({1, -1} : Set SL(2, ℤ)) :=
      stabilizer_pos_im_eq_pair hup' (isCMPoint_conjHalfPlane hτ)
        (by rw [cmDiscr_conjHalfPlane]; exact h3)
        (by rw [cmDiscr_conjHalfPlane]; exact h4)
    have heq : {γ : SL(2, ℤ) | γ • τ = τ} =
        {γ : SL(2, ℤ) | γ • conjHalfPlane τ = conjHalfPlane τ} := by
      ext γ
      simp only [Set.mem_ofPred_eq, ← conjHalfPlane_smul]
      exact conjHalfPlane.injective.eq_iff.symm
    exact heq.trans hconj
  · exact stabilizer_pos_im_eq_pair hup hτ h3 h4

theorem coe_stabilizer_cm_eq_pair {τ : UpperLowerHalfPlane} (hτ : IsCMPoint τ)
    (h3 : cmDiscr τ hτ ≠ -3) (h4 : cmDiscr τ hτ ≠ -4) :
    (MulAction.stabilizer SL(2, ℤ) τ : Set SL(2, ℤ)) = ({1, -1} : Set SL(2, ℤ)) :=
  cm_stabilizer_eq_pair hτ h3 h4

end Papers.arxiv_2505_09163
