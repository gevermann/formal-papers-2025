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

public import Papers.arxiv_2505_09163.FormIdealBridge
public import Papers.arxiv_2505_09163.RadicalTranscendental

import Mathlib.Algebra.Group.TransferInstance

/-!
# Full-Level Form Class Groups, Proposition 2.1(ii), Figure 1, and Corollary 2.2

This module establishes the congruence coordinate on definite binary quadratic forms, proves
Proposition 2.1(ii) and the commutativity of Figure 1, proves Corollary 2.2
(i)–(ii) equipping `Q(D, N)± / ~_{Γ₁(N)}` and `Q(D, N)± / ~_{Γ(N)}` with
group structures isomorphic to `Gal(K_{O, N} / ℚ)` and `Gal(K_{O, N}(t^{1/N}) / ℚ(t))`, and
establishes level-transition and forgetful compatibilities as well as level-transition surjectivity
(complementing Remark 2.3) for Ho Yun Jung, Ja Kyung Koo, and Dong Hwa
Shin, *Inverse limits of CM points on certain Shimura varieties* (`arXiv:2505.09163`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2505_09163.formModCoord`,
  `Papers.arxiv_2505_09163.signedFormModCoord`: the `ZMod N` congruence coordinate separating
  `Γ(N)`-classes inside each `Γ₁(N)`-class, together with its `Γ₁(N)` transformation law and
  level-cast compatibility.
* `Papers.arxiv_2505_09163.formClassGammaEquivProd`,
  `Papers.arxiv_2505_09163.formClassGammaEquivGalRadOverQuad`,
  `Papers.arxiv_2505_09163.diagram_prop21_commutes`: Proposition 2.1(ii) bijection
  `Q(D, N) / ~_{Γ(N)} ≃ Gal(K_{O, N}(t^{1/N}) / K(t))` and commutativity of Figure 1.
* `Papers.arxiv_2505_09163.signedFormClassY1EquivGalOverRat`,
  `Papers.arxiv_2505_09163.signedFormClassY1Group`,
  `Papers.arxiv_2505_09163.signedFormClassY1MulEquivGalOverRat`,
  `Papers.arxiv_2505_09163.signedFormClassY1LevelHom`: Corollary 2.2(i) identification
  `Q(D, N)± / ~_{Γ₁(N)} ≃* Gal(K_{O, N} / ℚ)` and level compatibility.
* `Papers.arxiv_2505_09163.signedFormClassYEquivGalRadOverRat`,
  `Papers.arxiv_2505_09163.signedFormClassYGroup`,
  `Papers.arxiv_2505_09163.signedFormClassYMulEquivGalRadOverRat`,
  `Papers.arxiv_2505_09163.signedFormClassYLevelHom`,
  `Papers.arxiv_2505_09163.signedFormClassForgetHom`: Corollary 2.2(ii) identification
  `Q(D, N)± / ~_{Γ(N)} ≃* Gal(K_{O, N}(t^{1/N}) / ℚ(t))`, level compatibility, and forgetful
  homomorphism.
* `Papers.arxiv_2505_09163.signedFormClassGamma1LevelMap_surjective`,
  `Papers.arxiv_2505_09163.signedFormClassGammaLevelMap_surjective`: surjectivity of level-change
  maps for `N ∣ M` (complementing Remark 2.3).

## Source correspondence

* `CM-points_0514_.tex`, lines 312–371: Proposition 2.1(ii),
  Figure 1, Corollary 2.2(i)–(ii), and Remark 2.3.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2505_09163

open Complex hiding Gamma
open IntermediateField Matrix Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti
open scoped MatrixGroups

/-! ### Congruence Coordinate on Definite Binary Quadratic Forms -/

section ModCoord

/-- The `ZMod N` congruence coordinate `((b - (D % 2)) / 2) * a⁻¹ mod N` separating `Γ(N)`-orbits
inside a `Γ₁(N)`-orbit of primitive positive definite forms of discriminant `D`. -/
def formModCoord (D : ℤ) (N : ℕ) (Q : BinaryQuadraticForm ℤ) : ZMod N :=
  (((Q.b - D % 2) / 2 : ℤ) : ZMod N) * (Q.a : ZMod N)⁻¹

theorem formModCoord_def (D : ℤ) (N : ℕ) (Q : BinaryQuadraticForm ℤ) :
    formModCoord D N Q = (((Q.b - D % 2) / 2 : ℤ) : ZMod N) * (Q.a : ZMod N)⁻¹ := (rfl)

/-- Signed extension of `formModCoord` to `Q(D, N)±`, matching `formModCoord` on `Q` and `-Q`. -/
def signedFormModCoord (D : ℤ) (N : ℕ) (Q : BinaryQuadraticForm ℤ) : ZMod N :=
  if 0 < Q.a then formModCoord D N Q else formModCoord D N (-Q)

theorem signedFormModCoord_of_mem_definiteForms (D : ℤ) (N : ℕ)
    {Q : BinaryQuadraticForm ℤ} (hQ : Q ∈ definiteForms D N) :
    signedFormModCoord D N Q = formModCoord D N Q := by
  simp [signedFormModCoord, (mem_definiteForms_iff.mp hQ).2.2.1]

theorem signedFormModCoord_of_mem_negDefiniteForms (D : ℤ) (N : ℕ)
    {Q : BinaryQuadraticForm ℤ} (hQ : Q ∈ negDefiniteForms D N) :
    signedFormModCoord D N Q = formModCoord D N (-Q) := by
  have ha : 0 < (-Q).a := (mem_definiteForms_iff.mp (mem_negDefiniteForms_iff.mp hQ)).2.2.1
  have hnot : ¬ 0 < Q.a := by change 0 < -Q.a at ha; omega
  simp [signedFormModCoord, hnot]

private theorem two_dvd_b_sub_mod_two {D : ℤ}
    {Q : BinaryQuadraticForm ℤ} (hdisc : Q.discrim = D) : (2 : ℤ) ∣ Q.b - D % 2 := by
  have hQ : Q.b ^ 2 - 4 * Q.a * Q.c = D := by
    simpa [BinaryQuadraticForm.discrim_def, discrim] using hdisc
  have hmod2 : Q.b % 2 = 0 ∨ Q.b % 2 = 1 := Int.emod_two_eq_zero_or_one Q.b
  obtain ⟨q, hq⟩ : ∃ q : ℤ, Q.b = 2 * q + Q.b % 2 := ⟨Q.b / 2, by omega⟩
  rcases hmod2 with h0 | h1
  · have hD2 : D = 2 * (2 * q ^ 2 - 2 * Q.a * Q.c) := by rw [← hQ, hq, h0]; ring
    have hDm : D % 2 = 0 := by omega
    rw [hq, h0, hDm]; exact ⟨q, by ring⟩
  · have hD2 : D = 2 * (2 * q ^ 2 + 2 * q - 2 * Q.a * Q.c) + 1 := by rw [← hQ, hq, h1]; ring
    have hDm : D % 2 = 1 := by omega
    rw [hq, h1, hDm]; exact ⟨q, by ring⟩

private theorem formRightAct_b_sub (Q : BinaryQuadraticForm ℤ) (γ : SL(2, ℤ)) :
    (formRightAct Q γ).b - Q.b =
      2 * (Q.a * γ 0 0 * γ 0 1 + γ 1 0 * (Q.b * γ 0 1 + Q.c * γ 1 1)) := by
  have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ
  rw [formRightAct_b]
  linear_combination Q.b * hdet

private theorem b_sub_div_two_formRightAct {D : ℤ}
    {Q : BinaryQuadraticForm ℤ} (hdisc : Q.discrim = D) (γ : SL(2, ℤ)) :
    ((formRightAct Q γ).b - D % 2) / 2 - (Q.b - D % 2) / 2 =
      Q.a * γ 0 0 * γ 0 1 + γ 1 0 * (Q.b * γ 0 1 + Q.c * γ 1 1) := by
  have hdvd₁ := two_dvd_b_sub_mod_two hdisc
  have hdisc' : (formRightAct Q γ).discrim = D := by
    rw [formRightAct_def, BinaryQuadraticForm.discrim_smul, hdisc]
  have hdvd₂ := two_dvd_b_sub_mod_two hdisc'
  apply Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0)
  rw [mul_sub, Int.mul_ediv_cancel' hdvd₂, Int.mul_ediv_cancel' hdvd₁]
  have hsub := formRightAct_b_sub Q γ
  linear_combination hsub

private theorem intCast_zmod_mul_inv {a : ℤ} {N : ℕ} (hcop : Int.gcd a N = 1) :
    (a : ZMod N) * (a : ZMod N)⁻¹ = 1 := by
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have h1 : (a : ZMod N) * (u : ZMod N) = 1 := by
    have hZ := congrArg (Int.cast : ℤ → ZMod N) huv
    simpa [mul_comm, ZMod.natCast_self] using hZ
  exact ZMod.mul_inv_of_unit (a : ZMod N)
    ⟨⟨(a : ZMod N), (u : ZMod N), h1, by rw [mul_comm]; exact h1⟩, rfl⟩

private theorem intCast_zmod_inv_castHom {a : ℤ} {N M : ℕ} (hNM : N ∣ M)
    (hcop : Int.gcd a M = 1) :
    ZMod.castHom hNM (ZMod N) (a : ZMod M)⁻¹ = (a : ZMod N)⁻¹ := by
  have hcopN : Int.gcd a N = 1 := Nat.Coprime.coprime_dvd_right hNM hcop
  have huM := intCast_zmod_mul_inv hcop
  have huN := intCast_zmod_mul_inv hcopN
  have hmap := congrArg (ZMod.castHom hNM (ZMod N)) huM
  rw [map_mul, map_one, map_intCast] at hmap
  calc
    ZMod.castHom hNM (ZMod N) (a : ZMod M)⁻¹
        = (a : ZMod N)⁻¹ * ((a : ZMod N) * ZMod.castHom hNM (ZMod N) (a : ZMod M)⁻¹) := by
          rw [← mul_assoc, mul_comm (a : ZMod N)⁻¹ (a : ZMod N), huN, one_mul]
    _ = (a : ZMod N)⁻¹ := by rw [hmap, mul_one]

theorem formModCoord_formRightAct {D : ℤ} (hD : IsNegDiscr D) {N : ℕ}
    (Q : ↥(definiteForms D N)) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) :
    formModCoord D N (formRightAct Q.1 γ) = formModCoord D N Q.1 + (γ 0 1 : ZMod N) := by
  obtain ⟨-, hdisc, -, hcop⟩ := mem_definiteForms_iff.mp Q.2
  have hQ' := formRightAct_mem_definiteForms_of_mem_gamma1 hD.lt_zero Q.2 hγ
  have hcop' := (mem_definiteForms_iff.mp hQ').2.2.2
  rw [Gamma1_mem] at hγ
  obtain ⟨h00, -, h10⟩ := hγ
  have ha_eq : ((formRightAct Q.1 γ).a : ZMod N) = (Q.1.a : ZMod N) := by
    rw [formRightAct_a]; push_cast; rw [h00, h10]; ring
  have hdiv_eq : (((((formRightAct Q.1 γ).b - D % 2) / 2 : ℤ) - (Q.1.b - D % 2) / 2 : ℤ) :
      ZMod N) = (Q.1.a : ZMod N) * (γ 0 1 : ZMod N) := by
    rw [b_sub_div_two_formRightAct hdisc γ]
    push_cast
    rw [h00, h10]
    ring
  have hmul : (Q.1.a : ZMod N) * (Q.1.a : ZMod N)⁻¹ = 1 := intCast_zmod_mul_inv hcop
  have hmul' : ((formRightAct Q.1 γ).a : ZMod N) *
      ((formRightAct Q.1 γ).a : ZMod N)⁻¹ = 1 := intCast_zmod_mul_inv hcop'
  have ha_inv : ((formRightAct Q.1 γ).a : ZMod N)⁻¹ = (Q.1.a : ZMod N)⁻¹ := by
    calc
      ((formRightAct Q.1 γ).a : ZMod N)⁻¹
          = (Q.1.a : ZMod N)⁻¹ *
              ((formRightAct Q.1 γ).a : ZMod N) * ((formRightAct Q.1 γ).a : ZMod N)⁻¹ := by
            rw [ha_eq, mul_comm (Q.1.a : ZMod N)⁻¹ (Q.1.a : ZMod N), hmul, one_mul]
      _ = (Q.1.a : ZMod N)⁻¹ := by rw [mul_assoc, hmul', mul_one]
  rw [formModCoord, formModCoord, ha_inv, ← sub_eq_iff_eq_add', ← sub_mul, ← Int.cast_sub,
    hdiv_eq, mul_right_comm, hmul, one_mul]

theorem formModCoord_formRightAct_gamma {D : ℤ} (hD : IsNegDiscr D) {N : ℕ}
    (Q : ↥(definiteForms D N)) {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma N) :
    formModCoord D N (formRightAct Q.1 γ) = formModCoord D N Q.1 := by
  have hγ1 : γ ∈ Gamma1 N := gamma_le_gamma1 N hγ
  rw [formModCoord_formRightAct hD Q hγ1]
  have h01 : (γ 0 1 : ZMod N) = 0 := by
    rw [Gamma_mem] at hγ
    exact hγ.2.1
  rw [h01, add_zero]

theorem formModCoord_cast (D : ℤ) {N M : ℕ} (hNM : N ∣ M) (Q : ↥(definiteForms D M)) :
    ZMod.castHom hNM (ZMod N) (formModCoord D M Q.1) = formModCoord D N Q.1 := by
  have hcop := (mem_definiteForms_iff.mp Q.2).2.2.2
  rw [formModCoord, formModCoord, map_mul, map_intCast, intCast_zmod_inv_castHom hNM hcop]

theorem signedFormModCoord_formRightAct {D : ℤ} (hD : IsNegDiscr D) {N : ℕ}
    (Q : ↥(signedDefiniteForms D N)) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) :
    signedFormModCoord D N (formRightAct Q.1 γ) =
      signedFormModCoord D N Q.1 + (γ 0 1 : ZMod N) := by
  rcases mem_signedDefiniteForms_iff.mp Q.2 with hpos | hneg
  · have hpos' := formRightAct_mem_definiteForms_of_mem_gamma1 hD.lt_zero hpos hγ
    rw [signedFormModCoord_of_mem_definiteForms D N hpos,
      signedFormModCoord_of_mem_definiteForms D N hpos']
    exact formModCoord_formRightAct hD ⟨Q.1, hpos⟩ hγ
  · have hneg' : formRightAct Q.1 γ ∈ negDefiniteForms D N := by
      rw [mem_negDefiniteForms_iff, ← formRightAct_neg]
      exact formRightAct_mem_definiteForms_of_mem_gamma1 hD.lt_zero hneg hγ
    rw [signedFormModCoord_of_mem_negDefiniteForms D N (mem_negDefiniteForms_iff.mpr hneg),
      signedFormModCoord_of_mem_negDefiniteForms D N hneg', ← formRightAct_neg Q.1 γ]
    exact formModCoord_formRightAct hD ⟨-Q.1, hneg⟩ hγ

theorem signedFormModCoord_formRightAct_gamma {D : ℤ} (hD : IsNegDiscr D) {N : ℕ}
    (Q : ↥(signedDefiniteForms D N)) {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma N) :
    signedFormModCoord D N (formRightAct Q.1 γ) = signedFormModCoord D N Q.1 := by
  rw [signedFormModCoord_formRightAct hD Q (gamma_le_gamma1 N hγ)]
  rw [Gamma_mem] at hγ
  rw [hγ.2.1, add_zero]

theorem signedFormModCoord_cast (D : ℤ) {N M : ℕ} (hNM : N ∣ M)
    (Q : ↥(signedDefiniteForms D M)) :
    ZMod.castHom hNM (ZMod N) (signedFormModCoord D M Q.1) = signedFormModCoord D N Q.1 := by
  rcases mem_signedDefiniteForms_iff.mp Q.2 with hpos | hneg
  · rw [signedFormModCoord_of_mem_definiteForms D M hpos,
      signedFormModCoord_of_mem_definiteForms D N (definiteForms_anti_of_dvd hNM hpos)]
    exact formModCoord_cast D hNM ⟨Q.1, hpos⟩
  · have hnegM : Q.1 ∈ negDefiniteForms D M := mem_negDefiniteForms_iff.mpr hneg
    have hnegN : Q.1 ∈ negDefiniteForms D N := negDefiniteForms_anti_of_dvd hNM hnegM
    rw [signedFormModCoord_of_mem_negDefiniteForms D M hnegM,
      signedFormModCoord_of_mem_negDefiniteForms D N hnegN]
    exact formModCoord_cast D hNM ⟨-Q.1, hneg⟩

end ModCoord

/-! ### Proposition 2.1(ii) and Figure 1 -/

section Proposition21ii

private def formClassGammaToProdFun (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) :
    FormClassQuot D N (CongruenceSubgroup.Gamma N) → FormClassQuot D N (Gamma1 N) × ZMod N :=
  formClassLift (CongruenceSubgroup.Gamma N)
    (fun Q ↦ (formClassMk (Gamma1 N) Q, formModCoord D N Q.1))
    fun Q₁ Q₂ ⟨γ, hγ, heq⟩ ↦ Prod.ext
      ((formClassMk_eq_iff (Gamma1 N)).mpr ⟨γ, gamma_le_gamma1 N hγ, heq⟩)
      (by
        have h := formModCoord_formRightAct_gamma hD Q₁ hγ
        rw [← heq] at h
        exact h.symm)

private theorem formClassGammaToProdFun_bijective (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    Function.Bijective (formClassGammaToProdFun D hD N) := by
  constructor
  · intro x₁ x₂ h
    obtain ⟨Q₁, rfl⟩ := formClassMk_surjective (CongruenceSubgroup.Gamma N) x₁
    obtain ⟨Q₂, rfl⟩ := formClassMk_surjective (CongruenceSubgroup.Gamma N) x₂
    simp only [formClassGammaToProdFun, formClassLift_mk, Prod.ext_iff] at h
    obtain ⟨γ, hγ1, heq⟩ := (formClassMk_eq_iff (Gamma1 N)).mp h.1
    have hcoord := formModCoord_formRightAct hD Q₁ hγ1
    rw [← heq, h.2] at hcoord
    have h01 : (γ 0 1 : ZMod N) = 0 := add_left_cancel (hcoord.symm.trans (add_zero _).symm)
    rw [Gamma1_mem] at hγ1
    have hγ : γ ∈ CongruenceSubgroup.Gamma N := Gamma_mem.mpr ⟨hγ1.1, h01, hγ1.2.2, hγ1.2.1⟩
    exact (formClassMk_eq_iff (CongruenceSubgroup.Gamma N)).mpr ⟨γ, hγ, heq⟩
  · rintro ⟨x, k⟩
    obtain ⟨Q, rfl⟩ := formClassMk_surjective (Gamma1 N) x
    let m : ℤ := ((k - formModCoord D N Q.1).val : ℤ)
    let γ : SL(2, ℤ) := ⟨!![1, m; 0, 1], by simp [Matrix.det_fin_two_of]⟩
    have hγ1 : γ ∈ Gamma1 N := by
      rw [Gamma1_mem]
      exact ⟨by simp [γ], by simp [γ], by simp [γ]⟩
    have hmem : formRightAct Q.1 γ ∈ definiteForms D N :=
      formRightAct_mem_definiteForms_of_mem_gamma1 hD.lt_zero Q.2 hγ1
    refine ⟨formClassMk (CongruenceSubgroup.Gamma N) ⟨formRightAct Q.1 γ, hmem⟩, ?_⟩
    simp only [formClassGammaToProdFun, formClassLift_mk, Prod.ext_iff]
    refine ⟨(formClassMk_eq_iff (Gamma1 N)).mpr ⟨γ⁻¹, (Gamma1 N).inv_mem hγ1, ?_⟩, ?_⟩
    · change Q.1 = formRightAct (formRightAct Q.1 γ) γ⁻¹
      rw [formRightAct_mul, mul_inv_cancel, formRightAct_one]
    · rw [formModCoord_formRightAct hD Q hγ1]
      have hm : (γ 0 1 : ZMod N) = k - formModCoord D N Q.1 := by
        change ((m : ℤ) : ZMod N) = k - formModCoord D N Q.1
        simp [m]
      rw [hm, add_sub_cancel]

/-- Explicit bijection `Q(D, N) / ~_{Γ(N)} ≃ (Q(D, N) / ~_{Γ₁(N)}) × ZMod N`. -/
def formClassGammaEquivProd (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    FormClassQuot D N (CongruenceSubgroup.Gamma N) ≃ FormClassQuot D N (Gamma1 N) × ZMod N :=
  Equiv.ofBijective (formClassGammaToProdFun D hD N)
    (formClassGammaToProdFun_bijective D hD N)

@[simp]
theorem formClassGammaEquivProd_mk (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    (Q : ↥(definiteForms D N)) :
    formClassGammaEquivProd D hD N (formClassMk (CongruenceSubgroup.Gamma N) Q) =
      (formClassMk (Gamma1 N) Q, formModCoord D N Q.1) := by
  rw [formClassGammaEquivProd, Equiv.ofBijective_apply, formClassGammaToProdFun, formClassLift_mk]

@[simp]
theorem fst_formClassGammaEquivProd (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    (x : FormClassQuot D N (CongruenceSubgroup.Gamma N)) :
    (formClassGammaEquivProd D hD N x).1 = formClassForgetMap D N x := by
  obtain ⟨Q, rfl⟩ := formClassMk_surjective (CongruenceSubgroup.Gamma N) x
  simp

theorem formClassGammaEquivProd_levelMap (D : ℤ) (hD : IsNegDiscr D) {N M : ℕ}
    [NeZero N] [NeZero M] (hNM : N ∣ M) (x : FormClassQuot D M (CongruenceSubgroup.Gamma M)) :
    formClassGammaEquivProd D hD N (formClassLevelMap hNM (gamma_anti_of_dvd hNM) x) =
      (formClassLevelMap hNM (gamma1_anti_of_dvd hNM) (formClassGammaEquivProd D hD M x).1,
        ZMod.castHom hNM (ZMod N) (formClassGammaEquivProd D hD M x).2) := by
  obtain ⟨Q, rfl⟩ := formClassMk_surjective (CongruenceSubgroup.Gamma M) x
  simp [formModCoord_cast D hNM Q]

private def orderRayExtendEquivOver (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    ↥(extendScalars (imagQuadField_le_orderRayClassField D hD N)) ≃ₐ[↥(imagQuadField D)]
      ↥(orderRayClassFieldOver D hD N) where
  toFun x := ⟨x.1, by
    have hx : x.1 ∈ orderRayClassField D hD N := (IntermediateField.mem_extendScalars _).mp x.2
    simpa only [orderRayClassField_def, IntermediateField.mem_restrictScalars] using hx⟩
  invFun y := ⟨y.1, (IntermediateField.mem_extendScalars _).mpr <| by
    have hy : y.1 ∈ (orderRayClassFieldOver D hD N).restrictScalars ℚ :=
      (IntermediateField.mem_restrictScalars ℚ).mpr y.2
    simpa only [← orderRayClassField_def D hD N] using hy⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp]
private theorem coe_orderRayExtendEquivOver (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    (x : ↥(extendScalars (imagQuadField_le_orderRayClassField D hD N))) :
    (orderRayExtendEquivOver D hD N x : ℂ) = (x : ℂ) := (rfl)

@[simp]
private theorem coe_orderRayExtendEquivOver_symm (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    (y : ↥(orderRayClassFieldOver D hD N)) :
    ((orderRayExtendEquivOver D hD N).symm y : ℂ) = (y : ℂ) := (rfl)

/-- Natural restriction `Gal(K_{O, N}(t^{1/N}) / K(t)) →* Gal(K_{O, N} / K)` in Figure 1. -/
def galOrderRayQuadRestrict (D : ℤ) (hD : IsNegDiscr D) (t : ℂ) (N : ℕ) [NeZero N] :
    Gal(↥(radFieldOverQuad (imagQuadField_le_orderRayClassField D hD N) t N) /
        ↥(quadTransField D t)) →*
      Gal(↥(orderRayClassFieldOver D hD N)/↥(imagQuadField D)) :=
  let _ : Normal ℚ ↥(orderRayClassField D hD N) :=
    (isGalois_orderRayClassField_over_rat D hD N).to_normal
  (AlgEquiv.autCongr (orderRayExtendEquivOver D hD N)).toMonoidHom.comp
    (galRadOverQuadRestrict (imagQuadField_le_orderRayClassField D hD N) t N)

theorem galOrderRayQuadRestrict_surjective (D : ℤ) (hD : IsNegDiscr D) {t : ℂ}
    (ht : Transcendental ℚ t) (N : ℕ) [NeZero N] :
    Function.Surjective (galOrderRayQuadRestrict D hD t N) := by
  let _ : Normal ℚ ↥(orderRayClassField D hD N) :=
    (isGalois_orderRayClassField_over_rat D hD N).to_normal
  exact (AlgEquiv.autCongr (orderRayExtendEquivOver D hD N)).surjective.comp
    (galRadOverQuadRestrict_surjective (imagQuadField_le_orderRayClassField D hD N)
      ht (NeZero.ne N))

/-- Proposition 2.1(ii): canonical bijection
`Q(D, N) / ~_{Γ(N)} ≃ Gal(K_{O, N}(t^{1/N}) / K(t))`. -/
def formClassGammaEquivGalRadOverQuad (D : ℤ) (hD : IsNegDiscr D) {t : ℂ}
    (ht : Transcendental ℚ t) (N : ℕ) [NeZero N] :
    FormClassQuot D N (CongruenceSubgroup.Gamma N) ≃
      Gal(↥(radFieldOverQuad (imagQuadField_le_orderRayClassField D hD N) t N)/
        ↥(quadTransField D t)) :=
  let _ : Normal ℚ ↥(orderRayClassField D hD N) :=
    (isGalois_orderRayClassField_over_rat D hD N).to_normal
  (formClassGammaEquivProd D hD N).trans
    ((Equiv.prodCongr
      ((formClassEquivGalOverQuad D hD N).trans
        (AlgEquiv.autCongr (orderRayExtendEquivOver D hD N).symm).toEquiv)
      (Equiv.refl (ZMod N))).trans
      (galRadOverQuadCoordEquiv (imagQuadField_le_orderRayClassField D hD N) ht
        (NeZero.ne N) (zetaN_mem_orderRayClassField D hD N)).symm)

/-- Commutativity of Figure 1 (`\label{diagram}`, Proposition 2.1(ii)): restricting the Galois
automorphism attached to `[Q]_{Γ(N)}` recovers the `K_{O, N}/K` automorphism attached to
`[Q]_{Γ₁(N)}`. -/
theorem diagram_prop21_commutes (D : ℤ) (hD : IsNegDiscr D) {t : ℂ}
    (ht : Transcendental ℚ t) (N : ℕ) [NeZero N]
    (x : FormClassQuot D N (CongruenceSubgroup.Gamma N)) :
    galOrderRayQuadRestrict D hD t N (formClassGammaEquivGalRadOverQuad D hD ht N x) =
      formClassEquivGalOverQuad D hD N (formClassForgetMap D N x) := by
  let _ : Normal ℚ ↥(orderRayClassField D hD N) :=
    (isGalois_orderRayClassField_over_rat D hD N).to_normal
  have hr := (galRadOverQuadCoordEquiv (imagQuadField_le_orderRayClassField D hD N) ht
    (NeZero.ne N) (zetaN_mem_orderRayClassField D hD N)).apply_symm_apply
    (AlgEquiv.autCongr (orderRayExtendEquivOver D hD N).symm
      (formClassEquivGalOverQuad D hD N (formClassGammaEquivProd D hD N x).1),
      (formClassGammaEquivProd D hD N x).2)
  have h1 := congrArg Prod.fst hr
  rw [galRadOverQuadCoordEquiv_apply] at h1
  dsimp only at h1
  dsimp only [galOrderRayQuadRestrict, formClassGammaEquivGalRadOverQuad]
  rw [MonoidHom.comp_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.coe_trans, Function.comp_apply, MulEquiv.toEquiv_eq_coe,
    MulEquiv.coe_toEquiv, Equiv.refl_apply, h1, MulEquiv.coe_toMonoidHom,
    ← MulEquiv.trans_apply, AlgEquiv.autCongr_trans, AlgEquiv.symm_trans_self,
    AlgEquiv.autCongr_refl, MulEquiv.refl_apply, fst_formClassGammaEquivProd]

/-- Level-restriction homomorphism `Gal(K_{O, M}(t^{1/M}) / K(t)) →* Gal(K_{O, N}(t^{1/N}) / K(t))`
for `N ∣ M`. -/
def galOrderRayQuadLevelRestrict (D : ℤ) (hD : IsNegDiscr D) {t : ℂ} (ht : Transcendental ℚ t)
    {N M : ℕ} [NeZero N] [NeZero M] (hNM : N ∣ M) :
    Gal(↥(radFieldOverQuad (imagQuadField_le_orderRayClassField D hD M) t M) /
        ↥(quadTransField D t)) →*
      Gal(↥(radFieldOverQuad (imagQuadField_le_orderRayClassField D hD N) t N) /
        ↥(quadTransField D t)) :=
  let _ : Normal ℚ ↥(orderRayClassField D hD N) :=
    (isGalois_orderRayClassField_over_rat D hD N).to_normal
  have _ : Normal ↥(quadTransField D t)
      ↥(radFieldOverQuad (imagQuadField_le_orderRayClassField D hD N) t N) :=
    normal_radFieldOverQuad (imagQuadField_le_orderRayClassField D hD N)
      (transcendental_ne_zero ht) (NeZero.ne N) (zetaN_mem_orderRayClassField D hD N)
  (IntermediateField.inclusion
    (radFieldOverQuad_mono (imagQuadField_le_orderRayClassField D hD N)
      (imagQuadField_le_orderRayClassField D hD M)
      (orderRayClassField_mono_level D hD hNM) t (NeZero.ne N) (NeZero.ne M) hNM)).restrictNormalHom

theorem coe_galOrderRayQuadLevelRestrict_apply (D : ℤ) (hD : IsNegDiscr D) {t : ℂ}
    (ht : Transcendental ℚ t) {N M : ℕ} [NeZero N] [NeZero M] (hNM : N ∣ M)
    (σ : Gal(↥(radFieldOverQuad
        (imagQuadField_le_orderRayClassField D hD M) t M)/↥(quadTransField D t)))
    (x : radFieldOverQuad (imagQuadField_le_orderRayClassField D hD N) t N) :
    (galOrderRayQuadLevelRestrict D hD ht hNM σ x : ℂ) =
      (σ ⟨x.1, radFieldOverQuad_mono (imagQuadField_le_orderRayClassField D hD N)
        (imagQuadField_le_orderRayClassField D hD M)
        (orderRayClassField_mono_level D hD hNM) t (NeZero.ne N) (NeZero.ne M) hNM x.2⟩ : ℂ) := by
  let _ : Normal ℚ ↥(orderRayClassField D hD N) :=
    (isGalois_orderRayClassField_over_rat D hD N).to_normal
  have _ : Normal ↥(quadTransField D t)
      ↥(radFieldOverQuad (imagQuadField_le_orderRayClassField D hD N) t N) :=
    normal_radFieldOverQuad (imagQuadField_le_orderRayClassField D hD N)
      (transcendental_ne_zero ht) (NeZero.ne N) (zetaN_mem_orderRayClassField D hD N)
  exact congrArg Subtype.val (AlgHom.restrictNormalHom_commutes
    (IntermediateField.inclusion
      (radFieldOverQuad_mono (imagQuadField_le_orderRayClassField D hD N)
        (imagQuadField_le_orderRayClassField D hD M)
        (orderRayClassField_mono_level D hD hNM) t (NeZero.ne N) (NeZero.ne M) hNM)) σ x)

private theorem coe_autCongr_orderRayExtendEquivOver_symm (D : ℤ) (hD : IsNegDiscr D) (N : ℕ)
    [NeZero N] (c : Gal(↥(orderRayClassFieldOver D hD N)/↥(imagQuadField D)))
    (y : ↥(extendScalars (imagQuadField_le_orderRayClassField D hD N))) :
    ((AlgEquiv.autCongr (orderRayExtendEquivOver D hD N).symm c y :
      ↥(extendScalars (imagQuadField_le_orderRayClassField D hD N))) : ℂ) =
      (c ⟨y.1, by
        have hy : y.1 ∈ orderRayClassField D hD N := (IntermediateField.mem_extendScalars _).mp y.2
        simpa only [orderRayClassField_def,
          IntermediateField.mem_restrictScalars] using hy⟩ : ℂ) := by
  rw [AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    AlgEquiv.symm_symm, coe_orderRayExtendEquivOver_symm]
  have hy_eq : orderRayExtendEquivOver D hD N y = ⟨y.1, by
      have hy : y.1 ∈ orderRayClassField D hD N := (IntermediateField.mem_extendScalars _).mp y.2
      simpa only [orderRayClassField_def,
        IntermediateField.mem_restrictScalars] using hy⟩ :=
    Subtype.ext (coe_orderRayExtendEquivOver D hD N y)
  rw [hy_eq]

theorem galOrderRayQuadLevelRestrict_formClassGammaEquivGalRadOverQuad (D : ℤ) (hD : IsNegDiscr D)
    {t : ℂ} (ht : Transcendental ℚ t) {N M : ℕ} [NeZero N] [NeZero M] (hNM : N ∣ M)
    (x : FormClassQuot D M (CongruenceSubgroup.Gamma M)) :
    galOrderRayQuadLevelRestrict D hD ht hNM
        (formClassGammaEquivGalRadOverQuad D hD ht M x) =
      formClassGammaEquivGalRadOverQuad D hD ht N
        (formClassLevelMap hNM (gamma_anti_of_dvd hNM) x) := by
  let _ : Normal ℚ ↥(orderRayClassField D hD N) :=
    (isGalois_orderRayClassField_over_rat D hD N).to_normal
  let _ : Normal ℚ ↥(orderRayClassField D hD M) :=
    (isGalois_orderRayClassField_over_rat D hD M).to_normal
  let eN := galRadOverQuadCoordEquiv (imagQuadField_le_orderRayClassField D hD N) ht
    (NeZero.ne N) (zetaN_mem_orderRayClassField D hD N)
  let eM := galRadOverQuadCoordEquiv (imagQuadField_le_orderRayClassField D hD M) ht
    (NeZero.ne M) (zetaN_mem_orderRayClassField D hD M)
  apply eN.injective
  let σM := formClassGammaEquivGalRadOverQuad D hD ht M x
  let σN := galOrderRayQuadLevelRestrict D hD ht hNM σM
  have hcompat := galRadOverQuadCoordEquiv_restrict_mono
    (imagQuadField_le_orderRayClassField D hD N)
    (imagQuadField_le_orderRayClassField D hD M)
    (orderRayClassField_mono_level D hD hNM) ht (NeZero.ne N) (NeZero.ne M) hNM
    (zetaN_mem_orderRayClassField D hD N) (zetaN_mem_orderRayClassField D hD M) σM σN
    (coe_galOrderRayQuadLevelRestrict_apply D hD ht hNM σM)
  have hRHS : eN (formClassGammaEquivGalRadOverQuad D hD ht N
      (formClassLevelMap hNM (gamma_anti_of_dvd hNM) x)) =
      (AlgEquiv.autCongr (orderRayExtendEquivOver D hD N).symm
        (formClassEquivGalOverQuad D hD N
          (formClassGammaEquivProd D hD N
            (formClassLevelMap hNM (gamma_anti_of_dvd hNM) x)).1),
        (formClassGammaEquivProd D hD N
          (formClassLevelMap hNM (gamma_anti_of_dvd hNM) x)).2) := by
    dsimp only [formClassGammaEquivGalRadOverQuad]
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
      Equiv.coe_trans, Function.comp_apply, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv,
      Equiv.refl_apply]
    exact eN.apply_symm_apply _
  have hM_coord : eM σM =
      (AlgEquiv.autCongr (orderRayExtendEquivOver D hD M).symm
        (formClassEquivGalOverQuad D hD M (formClassGammaEquivProd D hD M x).1),
        (formClassGammaEquivProd D hD M x).2) := by
    dsimp only [σM, formClassGammaEquivGalRadOverQuad]
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
      Equiv.coe_trans, Function.comp_apply, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv,
      Equiv.refl_apply]
    exact eM.apply_symm_apply _
  refine Prod.ext (AlgEquiv.ext fun y ↦ Subtype.ext ?_) ?_
  · rw [congrArg (fun p ↦ (p.1 y : ℂ)) hRHS]
    rw [hcompat.1 y]
    have hM1 := congrArg (fun p ↦ (p.1 ⟨y.1, orderRayClassField_mono_level D hD hNM y.2⟩ : ℂ))
      hM_coord
    rw [hM1, coe_autCongr_orderRayExtendEquivOver_symm, coe_autCongr_orderRayExtendEquivOver_symm]
    have hlevel_fst : (formClassGammaEquivProd D hD N
        (formClassLevelMap hNM (gamma_anti_of_dvd hNM) x)).1 =
        formClassLevelMap hNM (gamma1_anti_of_dvd hNM)
          (formClassGammaEquivProd D hD M x).1 := by
      rw [formClassGammaEquivProd_levelMap]
    have hres := restrictNormalHom_formClassEquivGalOverQuad D hD hNM
      (formClassGammaEquivProd D hD M x).1
    rw [hlevel_fst, ← hres]
    have hy_ov : y.1 ∈ orderRayClassFieldOver D hD N := by
      have hy : y.1 ∈ orderRayClassField D hD N := (IntermediateField.mem_extendScalars _).mp y.2
      simpa only [orderRayClassField_def, IntermediateField.mem_restrictScalars] using hy
    have hcomm := AlgHom.restrictNormalHom_commutes
      (IntermediateField.inclusion (orderRayClassFieldOver_mono_level D hD hNM))
      (formClassEquivGalOverQuad D hD M (formClassGammaEquivProd D hD M x).1) ⟨y.1, hy_ov⟩
    exact (congrArg (fun z : ↥(orderRayClassFieldOver D hD M) ↦ (z : ℂ)) hcomm).symm
  · rw [congrArg Prod.snd hRHS, hcompat.2, congrArg Prod.snd hM_coord,
      formClassGammaEquivProd_levelMap]

end Proposition21ii

/-! ### Corollary 2.2(i)–(ii) and Remark 2.3 -/

section Corollary22

private def orderRayGalQuadToRat (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    (c : Gal(↥(orderRayClassFieldOver D hD N)/↥(imagQuadField D))) :
    Gal(↥(orderRayClassField D hD N)/ℚ) :=
  AlgEquiv.autCongr (orderRayOverEquivRat D hD N) (c.restrictScalars ℚ)

@[simp]
private theorem coe_orderRayGalQuadToRat (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    (c : Gal(↥(orderRayClassFieldOver D hD N)/↥(imagQuadField D)))
    (x : orderRayClassField D hD N) :
    (orderRayGalQuadToRat D hD N c x : ℂ) = (c ((orderRayOverEquivRat D hD N).symm x) : ℂ) := by
  dsimp only [orderRayGalQuadToRat]
  rw [AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    coe_orderRayOverEquivRat]
  rfl

private theorem orderRayGalQuadToRat_injective (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    Function.Injective (orderRayGalQuadToRat D hD N) :=
  (AlgEquiv.autCongr (orderRayOverEquivRat D hD N)).injective.comp
    fun _ _ h ↦ AlgEquiv.ext fun x ↦ AlgEquiv.congr_fun h x

private theorem galOrderRayResQuad_orderRayGalQuadToRat (D : ℤ) (hD : IsNegDiscr D)
    (N : ℕ) [NeZero N] (c : Gal(↥(orderRayClassFieldOver D hD N)/↥(imagQuadField D))) :
    galOrderRayResQuad D hD N (orderRayGalQuadToRat D hD N c) = 1 := by
  ext k
  have hk := galOrderRayResQuad_commutes D hD N (orderRayGalQuadToRat D hD N c) k
  have hkC := congrArg (fun u : ↥(orderRayClassField D hD N) ↦ (u : ℂ)) hk
  rw [coe_orderRayGalQuadToRat] at hkC
  have hinv : (orderRayOverEquivRat D hD N).symm
      (IntermediateField.inclusion (imagQuadField_le_orderRayClassField D hD N) k) =
      algebraMap ↥(imagQuadField D) ↥(orderRayClassFieldOver D hD N) k :=
    Subtype.ext (coe_orderRayOverEquivRat_symm D hD N _)
  rw [hinv, c.commutes] at hkC
  exact hkC

private theorem exists_orderRayGalQuadToRat_of_resQuad_eq_one (D : ℤ) (hD : IsNegDiscr D)
    (N : ℕ) [NeZero N] {σ : Gal(↥(orderRayClassField D hD N)/ℚ)}
    (hσ : galOrderRayResQuad D hD N σ = 1) :
    ∃ c, orderRayGalQuadToRat D hD N c = σ := by
  let eOv := orderRayOverEquivRat D hD N
  refine ⟨{ (AlgEquiv.autCongr eOv.symm σ).toRingEquiv with
    commutes' := fun k ↦ Subtype.ext <| by
      have hk := galOrderRayResQuad_commutes D hD N σ k
      rw [hσ, AlgEquiv.one_apply] at hk
      change (eOv.symm (σ (eOv (algebraMap ↥(imagQuadField D)
        ↥(orderRayClassFieldOver D hD N) k))) : ℂ) = (k : ℂ)
      rw [coe_orderRayOverEquivRat_symm]
      have hek : eOv (algebraMap ↥(imagQuadField D) ↥(orderRayClassFieldOver D hD N) k) =
          IntermediateField.inclusion (imagQuadField_le_orderRayClassField D hD N) k :=
        Subtype.ext (coe_orderRayOverEquivRat D hD N _)
      rw [hek]
      exact (congrArg (fun u : ↥(orderRayClassField D hD N) ↦ (u : ℂ)) hk).symm }, ?_⟩
  ext x
  rw [coe_orderRayGalQuadToRat]
  change ((AlgEquiv.autCongr eOv.symm σ) (eOv.symm x) : ℂ) = (σ x : ℂ)
  rw [AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    AlgEquiv.symm_symm, coe_orderRayOverEquivRat_symm, eOv.apply_symm_apply]

private theorem galOrderRayLevelRestrict_orderRayGalQuadToRat (D : ℤ) (hD : IsNegDiscr D)
    {N M : ℕ} [NeZero N] [NeZero M] (hNM : N ∣ M)
    (c : Gal(↥(orderRayClassFieldOver D hD M)/↥(imagQuadField D))) :
    galOrderRayLevelRestrict D hD hNM (orderRayGalQuadToRat D hD M c) =
      orderRayGalQuadToRat D hD N
        ((IntermediateField.inclusion
          (orderRayClassFieldOver_mono_level D hD hNM)).restrictNormalHom c) := by
  ext x
  have h1 := galOrderRayLevelRestrict_commutes D hD hNM (orderRayGalQuadToRat D hD M c) x
  have h1C := congrArg (fun u : ↥(orderRayClassField D hD M) ↦ (u : ℂ)) h1
  have h2 := AlgHom.restrictNormalHom_commutes
    (IntermediateField.inclusion (orderRayClassFieldOver_mono_level D hD hNM)) c
    ((orderRayOverEquivRat D hD N).symm x)
  have h2C := congrArg (fun u : ↥(orderRayClassFieldOver D hD M) ↦ (u : ℂ)) h2
  have hcoe : (orderRayOverEquivRat D hD M).symm
      (IntermediateField.inclusion (orderRayClassField_mono_level D hD hNM) x) =
      IntermediateField.inclusion (orderRayClassFieldOver_mono_level D hD hNM)
        ((orderRayOverEquivRat D hD N).symm x) :=
    Subtype.ext ((coe_orderRayOverEquivRat_symm D hD M _).trans
      (coe_orderRayOverEquivRat_symm D hD N x).symm)
  calc
    ((galOrderRayLevelRestrict D hD hNM (orderRayGalQuadToRat D hD M c) x :
        ↥(orderRayClassField D hD N)) : ℂ)
        = (IntermediateField.inclusion (orderRayClassField_mono_level D hD hNM)
            (galOrderRayLevelRestrict D hD hNM (orderRayGalQuadToRat D hD M c) x) : ℂ) := rfl
    _ = (orderRayGalQuadToRat D hD M c
            (IntermediateField.inclusion (orderRayClassField_mono_level D hD hNM) x) : ℂ) := h1C
    _ = (c ((orderRayOverEquivRat D hD M).symm
            (IntermediateField.inclusion (orderRayClassField_mono_level D hD hNM) x)) : ℂ) :=
          coe_orderRayGalQuadToRat D hD M c _
    _ = (c (IntermediateField.inclusion (orderRayClassFieldOver_mono_level D hD hNM)
            ((orderRayOverEquivRat D hD N).symm x)) : ℂ) := by rw [hcoe]
    _ = (IntermediateField.inclusion (orderRayClassFieldOver_mono_level D hD hNM)
            ((IntermediateField.inclusion (orderRayClassFieldOver_mono_level D hD hNM)
              ).restrictNormalHom c ((orderRayOverEquivRat D hD N).symm x)) : ℂ) := h2C.symm
    _ = (orderRayGalQuadToRat D hD N
            ((IntermediateField.inclusion (orderRayClassFieldOver_mono_level D hD hNM)
              ).restrictNormalHom c) x : ℂ) :=
          (coe_orderRayGalQuadToRat D hD N _ x).symm

private def signedFormClassY1ToGalAux (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    (Q : ↥(signedDefiniteForms D N)) : Gal(↥(orderRayClassField D hD N)/ℚ) :=
  by
    classical
    exact if hpos : Q.1 ∈ definiteForms D N then
      orderRayGalQuadToRat D hD N
        (formClassEquivGalOverQuad D hD N (formClassMk (Gamma1 N) ⟨Q.1, hpos⟩))
    else
      orderRayGalQuadToRat D hD N
        (formClassEquivGalOverQuad D hD N
          (formClassMk (Gamma1 N) ⟨-Q.1, (mem_signedDefiniteForms_iff.mp Q.2).resolve_left hpos⟩)) *
        conjOrderRayAut D hD N

private theorem signedFormClassY1ToGalAux_of_pos (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    {Q : ↥(signedDefiniteForms D N)} (hpos : Q.1 ∈ definiteForms D N) :
    signedFormClassY1ToGalAux D hD N Q =
      orderRayGalQuadToRat D hD N
        (formClassEquivGalOverQuad D hD N (formClassMk (Gamma1 N) ⟨Q.1, hpos⟩)) := by
  classical
  simp [signedFormClassY1ToGalAux, hpos]

private theorem signedFormClassY1ToGalAux_of_neg (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    {Q : ↥(signedDefiniteForms D N)} (hneg : Q.1 ∈ negDefiniteForms D N) :
    signedFormClassY1ToGalAux D hD N Q =
      orderRayGalQuadToRat D hD N
        (formClassEquivGalOverQuad D hD N
          (formClassMk (Gamma1 N) ⟨-Q.1, mem_negDefiniteForms_iff.mp hneg⟩)) *
        conjOrderRayAut D hD N := by
  have hnpos : Q.1 ∉ definiteForms D N :=
    Set.disjoint_right.mp (disjoint_definiteForms_negDefiniteForms D N) hneg
  classical
  simp [signedFormClassY1ToGalAux, hnpos]

private def signedFormClassY1ToGalFun (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    SignedFormClassQuot D N (Gamma1 N) → Gal(↥(orderRayClassField D hD N)/ℚ) :=
  signedFormClassLift (Gamma1 N) (signedFormClassY1ToGalAux D hD N) fun Q₁ Q₂ ⟨γ, hγ, heq⟩ ↦ by
    rcases mem_signedDefiniteForms_iff.mp Q₁.2 with hpos₁ | hneg₁
    · have hpos₂' := formRightAct_mem_definiteForms_of_mem_gamma1 hD.lt_zero hpos₁ hγ
      have hpos₂ : Q₂.1 ∈ definiteForms D N := heq ▸ hpos₂'
      rw [signedFormClassY1ToGalAux_of_pos D hD N hpos₁,
        signedFormClassY1ToGalAux_of_pos D hD N hpos₂]
      congr 2
      exact (formClassMk_eq_iff (Gamma1 N)).mpr ⟨γ, hγ, heq⟩
    · have hneg₂' : formRightAct Q₁.1 γ ∈ negDefiniteForms D N := by
        rw [mem_negDefiniteForms_iff, ← formRightAct_neg]
        exact formRightAct_mem_definiteForms_of_mem_gamma1 hD.lt_zero hneg₁ hγ
      have hneg₂ : Q₂.1 ∈ negDefiniteForms D N := heq ▸ hneg₂'
      rw [signedFormClassY1ToGalAux_of_neg D hD N (mem_negDefiniteForms_iff.mpr hneg₁),
        signedFormClassY1ToGalAux_of_neg D hD N hneg₂]
      congr 3
      refine (formClassMk_eq_iff (Gamma1 N)).mpr ⟨γ, hγ, ?_⟩
      change -Q₂.1 = formRightAct (-Q₁.1) γ
      rw [heq, formRightAct_neg]

private theorem signedFormClassY1ToGalFun_bijective (D : ℤ) (hD : IsNegDiscr D) (N : ℕ)
    [NeZero N] : Function.Bijective (signedFormClassY1ToGalFun D hD N) := by
  constructor
  · intro x₁ x₂ h
    obtain ⟨Q₁, rfl⟩ := signedFormClassMk_surjective (Gamma1 N) x₁
    obtain ⟨Q₂, rfl⟩ := signedFormClassMk_surjective (Gamma1 N) x₂
    simp only [signedFormClassY1ToGalFun, signedFormClassLift_mk] at h
    rcases mem_signedDefiniteForms_iff.mp Q₁.2 with hpos₁ | hneg₁ <;>
      rcases mem_signedDefiniteForms_iff.mp Q₂.2 with hpos₂ | hneg₂
    · rw [signedFormClassY1ToGalAux_of_pos D hD N hpos₁,
        signedFormClassY1ToGalAux_of_pos D hD N hpos₂] at h
      have hinj := (formClassEquivGalOverQuad D hD N).injective
        (orderRayGalQuadToRat_injective D hD N h)
      obtain ⟨γ, hγ, heq⟩ := (formClassMk_eq_iff (Gamma1 N)).mp hinj
      exact (signedFormClassMk_eq_iff (Gamma1 N)).mpr ⟨γ, hγ, heq⟩
    · exfalso
      rw [signedFormClassY1ToGalAux_of_pos D hD N hpos₁,
        signedFormClassY1ToGalAux_of_neg D hD N (mem_negDefiniteForms_iff.mpr hneg₂)] at h
      have hr := congrArg (galOrderRayResQuad D hD N) h
      rw [galOrderRayResQuad_orderRayGalQuadToRat, map_mul,
        galOrderRayResQuad_orderRayGalQuadToRat, one_mul,
        restrictNormalHom_conjOrderRayAut] at hr
      exact imagQuadConjAut_ne_one hD hr.symm
    · exfalso
      rw [signedFormClassY1ToGalAux_of_neg D hD N (mem_negDefiniteForms_iff.mpr hneg₁),
        signedFormClassY1ToGalAux_of_pos D hD N hpos₂] at h
      have hr := congrArg (galOrderRayResQuad D hD N) h
      rw [map_mul, galOrderRayResQuad_orderRayGalQuadToRat, one_mul,
        restrictNormalHom_conjOrderRayAut, galOrderRayResQuad_orderRayGalQuadToRat] at hr
      exact imagQuadConjAut_ne_one hD hr
    · rw [signedFormClassY1ToGalAux_of_neg D hD N (mem_negDefiniteForms_iff.mpr hneg₁),
        signedFormClassY1ToGalAux_of_neg D hD N (mem_negDefiniteForms_iff.mpr hneg₂)] at h
      have hmul := mul_right_cancel h
      have hinj := (formClassEquivGalOverQuad D hD N).injective
        (orderRayGalQuadToRat_injective D hD N hmul)
      obtain ⟨γ, hγ, heq⟩ := (formClassMk_eq_iff (Gamma1 N)).mp hinj
      refine (signedFormClassMk_eq_iff (Gamma1 N)).mpr ⟨γ, hγ, ?_⟩
      change -Q₂.1 = formRightAct (-Q₁.1) γ at heq
      rw [formRightAct_neg] at heq
      exact neg_inj.mp heq
  · intro σ
    rcases algEquiv_imagQuadField_eq_one_or_conj hD (galOrderRayResQuad D hD N σ) with h1 | hconj
    · obtain ⟨c, rfl⟩ := exists_orderRayGalQuadToRat_of_resQuad_eq_one D hD N h1
      obtain ⟨x, rfl⟩ := (formClassEquivGalOverQuad D hD N).surjective c
      obtain ⟨Q, rfl⟩ := formClassMk_surjective (Gamma1 N) x
      refine ⟨signedFormClassMk (Gamma1 N) ⟨Q.1, mem_signedDefiniteForms_iff.mpr (Or.inl Q.2)⟩,
        ?_⟩
      simp only [signedFormClassY1ToGalFun, signedFormClassLift_mk]
      exact signedFormClassY1ToGalAux_of_pos D hD N Q.2
    · have h1 : galOrderRayResQuad D hD N (σ * conjOrderRayAut D hD N) = 1 := by
        rw [map_mul, hconj, restrictNormalHom_conjOrderRayAut, imagQuadConjAut_sq]
      obtain ⟨c, hc⟩ := exists_orderRayGalQuadToRat_of_resQuad_eq_one D hD N h1
      obtain ⟨x, rfl⟩ := (formClassEquivGalOverQuad D hD N).surjective c
      obtain ⟨Q, rfl⟩ := formClassMk_surjective (Gamma1 N) x
      have hnegQ2 : -(-Q.1) ∈ definiteForms D N := by simpa only [neg_neg] using Q.2
      have hnegQ : -Q.1 ∈ signedDefiniteForms D N :=
        mem_signedDefiniteForms_iff.mpr (Or.inr hnegQ2)
      refine ⟨signedFormClassMk (Gamma1 N) ⟨-Q.1, hnegQ⟩, ?_⟩
      simp only [signedFormClassY1ToGalFun, signedFormClassLift_mk]
      rw [signedFormClassY1ToGalAux_of_neg D hD N (mem_negDefiniteForms_iff.mpr hnegQ2)]
      have hQ : (⟨-(-Q.1), hnegQ2⟩ : ↥(definiteForms D N)) = Q := Subtype.ext (neg_neg Q.1)
      rw [hQ, hc, mul_assoc, conjOrderRayAut_sq, mul_one]

/-- Corollary 2.2(i): canonical bijection
`Q(D, N)± / ~_{Γ₁(N)} ≃ Gal(K_{O, N} / ℚ)`. -/
def signedFormClassY1EquivGalOverRat (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    SignedFormClassQuot D N (Gamma1 N) ≃ Gal(↥(orderRayClassField D hD N)/ℚ) :=
  Equiv.ofBijective (signedFormClassY1ToGalFun D hD N)
    (signedFormClassY1ToGalFun_bijective D hD N)

@[simp]
private theorem signedFormClassY1EquivGalOverRat_mk (D : ℤ) (hD : IsNegDiscr D) (N : ℕ)
    [NeZero N] (Q : ↥(signedDefiniteForms D N)) :
    signedFormClassY1EquivGalOverRat D hD N (signedFormClassMk (Gamma1 N) Q) =
      signedFormClassY1ToGalAux D hD N Q := by
  rw [signedFormClassY1EquivGalOverRat, Equiv.ofBijective_apply, signedFormClassY1ToGalFun,
    signedFormClassLift_mk]

theorem signedFormClassY1EquivGalOverRat_mk_pos (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    (Q : ↥(definiteForms D N)) :
    signedFormClassY1EquivGalOverRat D hD N
        (signedFormClassMk (Gamma1 N) ⟨Q.1, mem_signedDefiniteForms_iff.mpr (Or.inl Q.2)⟩) =
      AlgEquiv.autCongr (orderRayOverEquivRat D hD N)
        ((formClassEquivGalOverQuad D hD N (formClassMk (Gamma1 N) Q)).restrictScalars ℚ) := by
  rw [signedFormClassY1EquivGalOverRat_mk, signedFormClassY1ToGalAux_of_pos D hD N Q.2]
  rfl

theorem signedFormClassY1EquivGalOverRat_mk_neg (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    (Q : ↥(definiteForms D N)) :
    signedFormClassY1EquivGalOverRat D hD N
        (signedFormClassMk (Gamma1 N)
          ⟨-Q.1, mem_signedDefiniteForms_iff.mpr (Or.inr (by simpa only [neg_neg] using Q.2))⟩) =
      AlgEquiv.autCongr (orderRayOverEquivRat D hD N)
          ((formClassEquivGalOverQuad D hD N (formClassMk (Gamma1 N) Q)).restrictScalars ℚ) *
        conjOrderRayAut D hD N := by
  have hnegQ2 : -(-Q.1) ∈ definiteForms D N := by simpa only [neg_neg] using Q.2
  rw [signedFormClassY1EquivGalOverRat_mk,
    signedFormClassY1ToGalAux_of_neg D hD N (mem_negDefiniteForms_iff.mpr hnegQ2)]
  have hQ : (⟨-(-Q.1), hnegQ2⟩ : ↥(definiteForms D N)) = Q := Subtype.ext (neg_neg Q.1)
  rw [hQ]
  rfl

theorem galOrderRayLevelRestrict_signedFormClassY1EquivGalOverRat (D : ℤ) (hD : IsNegDiscr D)
    {N M : ℕ} [NeZero N] [NeZero M] (hNM : N ∣ M)
    (x : SignedFormClassQuot D M (Gamma1 M)) :
    galOrderRayLevelRestrict D hD hNM (signedFormClassY1EquivGalOverRat D hD M x) =
      signedFormClassY1EquivGalOverRat D hD N
        (signedFormClassLevelMap hNM (gamma1_anti_of_dvd hNM) x) := by
  obtain ⟨Q, rfl⟩ := signedFormClassMk_surjective (Gamma1 M) x
  rw [signedFormClassLevelMap_mk, signedFormClassY1EquivGalOverRat_mk,
    signedFormClassY1EquivGalOverRat_mk]
  rcases mem_signedDefiniteForms_iff.mp Q.2 with hpos | hneg
  · have hposN := definiteForms_anti_of_dvd hNM hpos
    rw [signedFormClassY1ToGalAux_of_pos D hD M hpos,
      signedFormClassY1ToGalAux_of_pos D hD N hposN,
      galOrderRayLevelRestrict_orderRayGalQuadToRat D hD hNM,
      restrictNormalHom_formClassEquivGalOverQuad_mk D hD hNM]
  · have hnegM : Q.1 ∈ negDefiniteForms D M := mem_negDefiniteForms_iff.mpr hneg
    have hnegN : Q.1 ∈ negDefiniteForms D N := negDefiniteForms_anti_of_dvd hNM hnegM
    rw [signedFormClassY1ToGalAux_of_neg D hD M hnegM,
      signedFormClassY1ToGalAux_of_neg D hD N hnegN, map_mul,
      galOrderRayLevelRestrict_orderRayGalQuadToRat D hD hNM,
      restrictNormalHom_formClassEquivGalOverQuad_mk D hD hNM,
      conjOrderRayAut_restrictNormal D hD hNM]

/-- Group structure on `Q(D, N)± / ~_{Γ₁(N)}` transported from `Gal(K_{O, N} / ℚ)` (Corollary
2.2(i)). -/
@[instance_reducible]
def signedFormClassY1Group (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    Group (SignedFormClassQuot D N (Gamma1 N)) :=
  (signedFormClassY1EquivGalOverRat D hD N).group

/-- Group isomorphism `Q(D, N)± / ~_{Γ₁(N)} ≃* Gal(K_{O, N} / ℚ)` (Corollary 2.2(i)). -/
def signedFormClassY1MulEquivGalOverRat (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    let _ := signedFormClassY1Group D hD N
    SignedFormClassQuot D N (Gamma1 N) ≃* Gal(↥(orderRayClassField D hD N)/ℚ) :=
  let _ := signedFormClassY1Group D hD N
  { signedFormClassY1EquivGalOverRat D hD N with
    map_mul' := fun x y ↦ by
      change signedFormClassY1EquivGalOverRat D hD N
          ((signedFormClassY1EquivGalOverRat D hD N).symm
            (signedFormClassY1EquivGalOverRat D hD N x *
              signedFormClassY1EquivGalOverRat D hD N y)) =
        signedFormClassY1EquivGalOverRat D hD N x *
          signedFormClassY1EquivGalOverRat D hD N y
      exact (signedFormClassY1EquivGalOverRat D hD N).apply_symm_apply _ }

@[simp]
theorem signedFormClassY1MulEquivGalOverRat_apply (D : ℤ) (hD : IsNegDiscr D) (N : ℕ)
    [NeZero N] (x : SignedFormClassQuot D N (Gamma1 N)) :
    (let _ := signedFormClassY1Group D hD N; signedFormClassY1MulEquivGalOverRat D hD N x) =
      signedFormClassY1EquivGalOverRat D hD N x := (rfl)

@[simp]
theorem signedFormClassY1MulEquivGalOverRat_symm_apply (D : ℤ) (hD : IsNegDiscr D) (N : ℕ)
    [NeZero N] (σ : Gal(↥(orderRayClassField D hD N)/ℚ)) :
    (let _ := signedFormClassY1Group D hD N;
      (signedFormClassY1MulEquivGalOverRat D hD N).symm σ) =
      (signedFormClassY1EquivGalOverRat D hD N).symm σ := (rfl)

/-- Level-transition homomorphism `Q(D, M)± / ~_{Γ₁(M)} →* Q(D, N)± / ~_{Γ₁(N)}` for `N ∣ M`. -/
def signedFormClassY1LevelHom (D : ℤ) (hD : IsNegDiscr D) {N M : ℕ} [NeZero N] [NeZero M]
    (hNM : N ∣ M) :
    let _ := signedFormClassY1Group D hD M
    let _ := signedFormClassY1Group D hD N
    SignedFormClassQuot D M (Gamma1 M) →* SignedFormClassQuot D N (Gamma1 N) :=
  let _ := signedFormClassY1Group D hD M
  let _ := signedFormClassY1Group D hD N
  { toFun := signedFormClassLevelMap hNM (gamma1_anti_of_dvd hNM)
    map_one' := by
      apply (signedFormClassY1EquivGalOverRat D hD N).injective
      rw [← galOrderRayLevelRestrict_signedFormClassY1EquivGalOverRat,
        ← signedFormClassY1MulEquivGalOverRat_apply,
        ← signedFormClassY1MulEquivGalOverRat_apply, map_one, map_one, map_one]
    map_mul' := fun x y ↦ by
      apply (signedFormClassY1EquivGalOverRat D hD N).injective
      rw [← galOrderRayLevelRestrict_signedFormClassY1EquivGalOverRat,
        ← signedFormClassY1MulEquivGalOverRat_apply,
        ← signedFormClassY1MulEquivGalOverRat_apply, map_mul, map_mul, map_mul]
      simp only [signedFormClassY1MulEquivGalOverRat_apply,
        galOrderRayLevelRestrict_signedFormClassY1EquivGalOverRat] }

@[simp]
theorem signedFormClassY1LevelHom_apply (D : ℤ) (hD : IsNegDiscr D) {N M : ℕ}
    [NeZero N] [NeZero M] (hNM : N ∣ M) (x : SignedFormClassQuot D M (Gamma1 M)) :
    (let _ := signedFormClassY1Group D hD M; let _ := signedFormClassY1Group D hD N;
      signedFormClassY1LevelHom D hD hNM x) =
      signedFormClassLevelMap hNM (gamma1_anti_of_dvd hNM) x := (rfl)

theorem galOrderRayLevelRestrict_signedFormClassY1MulEquivGalOverRat (D : ℤ) (hD : IsNegDiscr D)
    {N M : ℕ} [NeZero N] [NeZero M] (hNM : N ∣ M)
    (x : SignedFormClassQuot D M (Gamma1 M)) :
    let _ := signedFormClassY1Group D hD M
    let _ := signedFormClassY1Group D hD N
    galOrderRayLevelRestrict D hD hNM (signedFormClassY1MulEquivGalOverRat D hD M x) =
      signedFormClassY1MulEquivGalOverRat D hD N (signedFormClassY1LevelHom D hD hNM x) :=
  galOrderRayLevelRestrict_signedFormClassY1EquivGalOverRat D hD hNM x

private def signedFormClassGammaToProdFun (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) :
    SignedFormClassQuot D N (CongruenceSubgroup.Gamma N) →
      SignedFormClassQuot D N (Gamma1 N) × ZMod N :=
  signedFormClassLift (CongruenceSubgroup.Gamma N)
    (fun Q ↦ (signedFormClassMk (Gamma1 N) Q, signedFormModCoord D N Q.1))
    fun Q₁ Q₂ ⟨γ, hγ, heq⟩ ↦ Prod.ext
      ((signedFormClassMk_eq_iff (Gamma1 N)).mpr ⟨γ, gamma_le_gamma1 N hγ, heq⟩)
      (by
        have h := signedFormModCoord_formRightAct_gamma hD Q₁ hγ
        rw [← heq] at h
        exact h.symm)

private theorem signedFormClassGammaToProdFun_bijective (D : ℤ) (hD : IsNegDiscr D) (N : ℕ)
    [NeZero N] : Function.Bijective (signedFormClassGammaToProdFun D hD N) := by
  constructor
  · intro x₁ x₂ h
    obtain ⟨Q₁, rfl⟩ := signedFormClassMk_surjective (CongruenceSubgroup.Gamma N) x₁
    obtain ⟨Q₂, rfl⟩ := signedFormClassMk_surjective (CongruenceSubgroup.Gamma N) x₂
    simp only [signedFormClassGammaToProdFun, signedFormClassLift_mk, Prod.ext_iff] at h
    obtain ⟨γ, hγ1, heq⟩ := (signedFormClassMk_eq_iff (Gamma1 N)).mp h.1
    have hcoord := signedFormModCoord_formRightAct hD Q₁ hγ1
    rw [← heq, h.2] at hcoord
    have h01 : (γ 0 1 : ZMod N) = 0 := add_left_cancel (hcoord.symm.trans (add_zero _).symm)
    rw [Gamma1_mem] at hγ1
    have hγ : γ ∈ CongruenceSubgroup.Gamma N := Gamma_mem.mpr ⟨hγ1.1, h01, hγ1.2.2, hγ1.2.1⟩
    exact (signedFormClassMk_eq_iff (CongruenceSubgroup.Gamma N)).mpr ⟨γ, hγ, heq⟩
  · rintro ⟨x, k⟩
    obtain ⟨Q, rfl⟩ := signedFormClassMk_surjective (Gamma1 N) x
    let m : ℤ := ((k - signedFormModCoord D N Q.1).val : ℤ)
    let γ : SL(2, ℤ) := ⟨!![1, m; 0, 1], by simp [Matrix.det_fin_two_of]⟩
    have hγ1 : γ ∈ Gamma1 N := by
      rw [Gamma1_mem]
      exact ⟨by simp [γ], by simp [γ], by simp [γ]⟩
    have hmem : formRightAct Q.1 γ ∈ signedDefiniteForms D N :=
      formRightAct_mem_signedDefiniteForms_of_mem_gamma1 hD.lt_zero Q.2 hγ1
    refine ⟨signedFormClassMk (CongruenceSubgroup.Gamma N) ⟨formRightAct Q.1 γ, hmem⟩, ?_⟩
    simp only [signedFormClassGammaToProdFun, signedFormClassLift_mk, Prod.ext_iff]
    refine ⟨(signedFormClassMk_eq_iff (Gamma1 N)).mpr ⟨γ⁻¹, (Gamma1 N).inv_mem hγ1, ?_⟩, ?_⟩
    · change Q.1 = formRightAct (formRightAct Q.1 γ) γ⁻¹
      rw [formRightAct_mul, mul_inv_cancel, formRightAct_one]
    · rw [signedFormModCoord_formRightAct hD Q hγ1]
      have hm : (γ 0 1 : ZMod N) = k - signedFormModCoord D N Q.1 := by
        change ((m : ℤ) : ZMod N) = k - signedFormModCoord D N Q.1
        simp [m]
      rw [hm, add_sub_cancel]

/-- Explicit bijection `Q(D, N)± / ~_{Γ(N)} ≃ (Q(D, N)± / ~_{Γ₁(N)}) × ZMod N`. -/
def signedFormClassGammaEquivProd (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    SignedFormClassQuot D N (CongruenceSubgroup.Gamma N) ≃
      SignedFormClassQuot D N (Gamma1 N) × ZMod N :=
  Equiv.ofBijective (signedFormClassGammaToProdFun D hD N)
    (signedFormClassGammaToProdFun_bijective D hD N)

@[simp]
theorem signedFormClassGammaEquivProd_mk (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    (Q : ↥(signedDefiniteForms D N)) :
    signedFormClassGammaEquivProd D hD N (signedFormClassMk (CongruenceSubgroup.Gamma N) Q) =
      (signedFormClassMk (Gamma1 N) Q, signedFormModCoord D N Q.1) := by
  rw [signedFormClassGammaEquivProd, Equiv.ofBijective_apply, signedFormClassGammaToProdFun,
    signedFormClassLift_mk]

@[simp]
theorem fst_signedFormClassGammaEquivProd (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    (x : SignedFormClassQuot D N (CongruenceSubgroup.Gamma N)) :
    (signedFormClassGammaEquivProd D hD N x).1 = signedFormClassForgetMap D N x := by
  obtain ⟨Q, rfl⟩ := signedFormClassMk_surjective (CongruenceSubgroup.Gamma N) x
  simp

theorem signedFormClassGammaEquivProd_levelMap (D : ℤ) (hD : IsNegDiscr D) {N M : ℕ}
    [NeZero N] [NeZero M] (hNM : N ∣ M)
    (x : SignedFormClassQuot D M (CongruenceSubgroup.Gamma M)) :
    signedFormClassGammaEquivProd D hD N
        (signedFormClassLevelMap hNM (gamma_anti_of_dvd hNM) x) =
      (signedFormClassLevelMap hNM (gamma1_anti_of_dvd hNM)
          (signedFormClassGammaEquivProd D hD M x).1,
        ZMod.castHom hNM (ZMod N) (signedFormClassGammaEquivProd D hD M x).2) := by
  obtain ⟨Q, rfl⟩ := signedFormClassMk_surjective (CongruenceSubgroup.Gamma M) x
  simp [signedFormModCoord_cast D hNM Q]

/-- Restriction homomorphism `Gal(K_{O, N}(t^{1/N}) / ℚ(t)) →* Gal(K_{O, N} / ℚ)`. -/
def galOrderRayRadRestrict (D : ℤ) (hD : IsNegDiscr D) (t : ℂ) (N : ℕ) [NeZero N] :
    Gal(↥(radFieldOverRat (orderRayClassField D hD N) t N)/↥(ratTransField t)) →*
      Gal(↥(orderRayClassField D hD N)/ℚ) :=
  let _ : Normal ℚ ↥(orderRayClassField D hD N) :=
    (isGalois_orderRayClassField_over_rat D hD N).to_normal
  galRadOverRatRestrict (orderRayClassField D hD N) t N

@[simp]
theorem coe_galOrderRayRadRestrict_apply (D : ℤ) (hD : IsNegDiscr D) (t : ℂ) (N : ℕ) [NeZero N]
    (σ : Gal(↥(radFieldOverRat (orderRayClassField D hD N) t N)/↥(ratTransField t)))
    (x : orderRayClassField D hD N) :
    (galOrderRayRadRestrict D hD t N σ x : ℂ) =
      (σ ⟨x.1, mem_radFieldOverRat_of_mem x.2⟩ : ℂ) := by
  let _ : Normal ℚ ↥(orderRayClassField D hD N) :=
    (isGalois_orderRayClassField_over_rat D hD N).to_normal
  exact coe_galRadOverRatRestrict_apply (orderRayClassField D hD N) t N σ x

/-- Level-restriction homomorphism `Gal(K_{O, M}(t^{1/M}) / ℚ(t)) →* Gal(K_{O, N}(t^{1/N}) / ℚ(t))`
for `N ∣ M`. -/
def galOrderRayRadLevelRestrict (D : ℤ) (hD : IsNegDiscr D) {t : ℂ} (ht : Transcendental ℚ t)
    {N M : ℕ} [NeZero N] [NeZero M] (hNM : N ∣ M) :
    Gal(↥(radFieldOverRat (orderRayClassField D hD M) t M)/↥(ratTransField t)) →*
      Gal(↥(radFieldOverRat (orderRayClassField D hD N) t N)/↥(ratTransField t)) :=
  let _ : Normal ℚ ↥(orderRayClassField D hD N) :=
    (isGalois_orderRayClassField_over_rat D hD N).to_normal
  have _ : Normal ↥(ratTransField t) ↥(radFieldOverRat (orderRayClassField D hD N) t N) :=
    normal_radFieldOverRat (transcendental_ne_zero ht) (NeZero.ne N)
      (zetaN_mem_orderRayClassField D hD N)
  have hmono : radFieldOverRat (orderRayClassField D hD N) t N ≤
      radFieldOverRat (orderRayClassField D hD M) t M :=
    radFieldOverRat_mono (orderRayClassField_mono_level D hD hNM) t
      (NeZero.ne N) (NeZero.ne M) hNM
  let : Algebra ↥(radFieldOverRat (orderRayClassField D hD N) t N)
      ↥(radFieldOverRat (orderRayClassField D hD M) t M) :=
    (IntermediateField.inclusion hmono).toRingHom.toAlgebra
  have : IsScalarTower ↥(ratTransField t)
      ↥(radFieldOverRat (orderRayClassField D hD N) t N)
      ↥(radFieldOverRat (orderRayClassField D hD M) t M) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  AlgEquiv.restrictNormalHom ↥(radFieldOverRat (orderRayClassField D hD N) t N)

theorem coe_galOrderRayRadLevelRestrict_apply (D : ℤ) (hD : IsNegDiscr D) {t : ℂ}
    (ht : Transcendental ℚ t) {N M : ℕ} [NeZero N] [NeZero M] (hNM : N ∣ M)
    (σ : Gal(↥(radFieldOverRat (orderRayClassField D hD M) t M)/↥(ratTransField t)))
    (x : radFieldOverRat (orderRayClassField D hD N) t N) :
    (galOrderRayRadLevelRestrict D hD ht hNM σ x : ℂ) =
      (σ ⟨x.1, radFieldOverRat_mono (orderRayClassField_mono_level D hD hNM) t
        (NeZero.ne N) (NeZero.ne M) hNM x.2⟩ : ℂ) := by
  let _ : Normal ℚ ↥(orderRayClassField D hD N) :=
    (isGalois_orderRayClassField_over_rat D hD N).to_normal
  have _ : Normal ↥(ratTransField t) ↥(radFieldOverRat (orderRayClassField D hD N) t N) :=
    normal_radFieldOverRat (transcendental_ne_zero ht) (NeZero.ne N)
      (zetaN_mem_orderRayClassField D hD N)
  have hmono : radFieldOverRat (orderRayClassField D hD N) t N ≤
      radFieldOverRat (orderRayClassField D hD M) t M :=
    radFieldOverRat_mono (orderRayClassField_mono_level D hD hNM) t
      (NeZero.ne N) (NeZero.ne M) hNM
  let : Algebra ↥(radFieldOverRat (orderRayClassField D hD N) t N)
      ↥(radFieldOverRat (orderRayClassField D hD M) t M) :=
    (IntermediateField.inclusion hmono).toRingHom.toAlgebra
  have : IsScalarTower ↥(ratTransField t)
      ↥(radFieldOverRat (orderRayClassField D hD N) t N)
      ↥(radFieldOverRat (orderRayClassField D hD M) t M) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have halg : algebraMap ↥(radFieldOverRat (orderRayClassField D hD N) t N)
      ↥(radFieldOverRat (orderRayClassField D hD M) t M) x = ⟨x.1, hmono x.2⟩ :=
    Subtype.ext rfl
  rw [← halg]
  exact congrArg Subtype.val (AlgEquiv.restrictNormal_commutes σ
    ↥(radFieldOverRat (orderRayClassField D hD N) t N) x)

theorem galOrderRayRadLevelRestrict_surjective (D : ℤ) (hD : IsNegDiscr D) {t : ℂ}
    (ht : Transcendental ℚ t) {N M : ℕ} [NeZero N] [NeZero M] (hNM : N ∣ M) :
    Function.Surjective (galOrderRayRadLevelRestrict D hD ht hNM) := by
  let _ : Normal ℚ ↥(orderRayClassField D hD N) :=
    (isGalois_orderRayClassField_over_rat D hD N).to_normal
  let _ : Normal ℚ ↥(orderRayClassField D hD M) :=
    (isGalois_orderRayClassField_over_rat D hD M).to_normal
  have _ : Normal ↥(ratTransField t) ↥(radFieldOverRat (orderRayClassField D hD N) t N) :=
    normal_radFieldOverRat (transcendental_ne_zero ht) (NeZero.ne N)
      (zetaN_mem_orderRayClassField D hD N)
  have _ : Normal ↥(ratTransField t) ↥(radFieldOverRat (orderRayClassField D hD M) t M) :=
    normal_radFieldOverRat (transcendental_ne_zero ht) (NeZero.ne M)
      (zetaN_mem_orderRayClassField D hD M)
  have hmono : radFieldOverRat (orderRayClassField D hD N) t N ≤
      radFieldOverRat (orderRayClassField D hD M) t M :=
    radFieldOverRat_mono (orderRayClassField_mono_level D hD hNM) t
      (NeZero.ne N) (NeZero.ne M) hNM
  let : Algebra ↥(radFieldOverRat (orderRayClassField D hD N) t N)
      ↥(radFieldOverRat (orderRayClassField D hD M) t M) :=
    (IntermediateField.inclusion hmono).toRingHom.toAlgebra
  have : IsScalarTower ↥(ratTransField t)
      ↥(radFieldOverRat (orderRayClassField D hD N) t N)
      ↥(radFieldOverRat (orderRayClassField D hD M) t M) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact AlgEquiv.restrictNormalHom_surjective
    ↥(radFieldOverRat (orderRayClassField D hD M) t M)

/-- Corollary 2.2(ii): canonical bijection
`Q(D, N)± / ~_{Γ(N)} ≃ Gal(K_{O, N}(t^{1/N}) / ℚ(t))`. -/
def signedFormClassYEquivGalRadOverRat (D : ℤ) (hD : IsNegDiscr D) {t : ℂ}
    (ht : Transcendental ℚ t) (N : ℕ) [NeZero N] :
    SignedFormClassQuot D N (CongruenceSubgroup.Gamma N) ≃
      Gal(↥(radFieldOverRat (orderRayClassField D hD N) t N)/↥(ratTransField t)) :=
  let _ : Normal ℚ ↥(orderRayClassField D hD N) :=
    (isGalois_orderRayClassField_over_rat D hD N).to_normal
  (signedFormClassGammaEquivProd D hD N).trans
    ((Equiv.prodCongr (signedFormClassY1EquivGalOverRat D hD N) (Equiv.refl (ZMod N))).trans
      (galRadOverRatCoordEquiv (E := orderRayClassField D hD N) ht (NeZero.ne N)
        (zetaN_mem_orderRayClassField D hD N)).symm)

theorem galOrderRayRadRestrict_signedFormClassYEquivGalRadOverRat (D : ℤ) (hD : IsNegDiscr D)
    {t : ℂ} (ht : Transcendental ℚ t) (N : ℕ) [NeZero N]
    (x : SignedFormClassQuot D N (CongruenceSubgroup.Gamma N)) :
    galOrderRayRadRestrict D hD t N (signedFormClassYEquivGalRadOverRat D hD ht N x) =
      signedFormClassY1EquivGalOverRat D hD N (signedFormClassForgetMap D N x) := by
  let _ : Normal ℚ ↥(orderRayClassField D hD N) :=
    (isGalois_orderRayClassField_over_rat D hD N).to_normal
  let e := galRadOverRatCoordEquiv (E := orderRayClassField D hD N) ht (NeZero.ne N)
    (zetaN_mem_orderRayClassField D hD N)
  have happly := e.apply_symm_apply
    (signedFormClassY1EquivGalOverRat D hD N (signedFormClassGammaEquivProd D hD N x).1,
      (signedFormClassGammaEquivProd D hD N x).2)
  have hfst := congrArg Prod.fst happly
  rw [galRadOverRatCoordEquiv_apply] at hfst
  dsimp only at hfst
  dsimp only [galOrderRayRadRestrict, signedFormClassYEquivGalRadOverRat]
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply]
  change galRadOverRatRestrict (orderRayClassField D hD N) t N
      (e.symm (signedFormClassY1EquivGalOverRat D hD N
        (signedFormClassGammaEquivProd D hD N x).1,
        (signedFormClassGammaEquivProd D hD N x).2)) = _
  rw [hfst, fst_signedFormClassGammaEquivProd]

private theorem algEquiv_restrictNormalHom_eq_galOrderRayLevelRestrict (D : ℤ) (hD : IsNegDiscr D)
    {N M : ℕ} [NeZero N] [NeZero M] (hNM : N ∣ M)
    (c : Gal(↥(orderRayClassField D hD M)/ℚ)) :
    (let _ : Algebra ↥(orderRayClassField D hD N) ↥(orderRayClassField D hD M) :=
       (IntermediateField.inclusion (orderRayClassField_mono_level D hD hNM)).toRingHom.toAlgebra
     let _ : IsScalarTower ℚ ↥(orderRayClassField D hD N) ↥(orderRayClassField D hD M) :=
       IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
     let _ : Normal ℚ ↥(orderRayClassField D hD N) :=
       (isGalois_orderRayClassField_over_rat D hD N).to_normal
     AlgEquiv.restrictNormalHom ↥(orderRayClassField D hD N) c) =
      galOrderRayLevelRestrict D hD hNM c := by
  let _ : Normal ℚ ↥(orderRayClassField D hD N) :=
    (isGalois_orderRayClassField_over_rat D hD N).to_normal
  let _ : Algebra ↥(orderRayClassField D hD N) ↥(orderRayClassField D hD M) :=
    (IntermediateField.inclusion (orderRayClassField_mono_level D hD hNM)).toRingHom.toAlgebra
  let _ : IsScalarTower ℚ ↥(orderRayClassField D hD N) ↥(orderRayClassField D hD M) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  ext x
  have h1 := AlgEquiv.restrictNormal_commutes c ↥(orderRayClassField D hD N) x
  have h2 := galOrderRayLevelRestrict_commutes D hD hNM c x
  exact (congrArg (fun u : ↥(orderRayClassField D hD M) ↦ (u : ℂ)) h1).trans
    (congrArg (fun u : ↥(orderRayClassField D hD M) ↦ (u : ℂ)) h2).symm

theorem galOrderRayRadLevelRestrict_signedFormClassYEquivGalRadOverRat (D : ℤ) (hD : IsNegDiscr D)
    {t : ℂ} (ht : Transcendental ℚ t) {N M : ℕ} [NeZero N] [NeZero M] (hNM : N ∣ M)
    (x : SignedFormClassQuot D M (CongruenceSubgroup.Gamma M)) :
    galOrderRayRadLevelRestrict D hD ht hNM (signedFormClassYEquivGalRadOverRat D hD ht M x) =
      signedFormClassYEquivGalRadOverRat D hD ht N
        (signedFormClassLevelMap hNM (gamma_anti_of_dvd hNM) x) := by
  let _ : Normal ℚ ↥(orderRayClassField D hD N) :=
    (isGalois_orderRayClassField_over_rat D hD N).to_normal
  let _ : Normal ℚ ↥(orderRayClassField D hD M) :=
    (isGalois_orderRayClassField_over_rat D hD M).to_normal
  let eN := galRadOverRatCoordEquiv (E := orderRayClassField D hD N) ht (NeZero.ne N)
    (zetaN_mem_orderRayClassField D hD N)
  let eM := galRadOverRatCoordEquiv (E := orderRayClassField D hD M) ht (NeZero.ne M)
    (zetaN_mem_orderRayClassField D hD M)
  apply eN.injective
  let σM := signedFormClassYEquivGalRadOverRat D hD ht M x
  let σN := galOrderRayRadLevelRestrict D hD ht hNM σM
  have hcompat := galRadOverRatCoordEquiv_restrict_mono
    (orderRayClassField_mono_level D hD hNM) ht (NeZero.ne N) (NeZero.ne M) hNM
    (zetaN_mem_orderRayClassField D hD N) (zetaN_mem_orderRayClassField D hD M) σM σN
    (coe_galOrderRayRadLevelRestrict_apply D hD ht hNM σM)
  have hM_coord : eM σM =
      (signedFormClassY1EquivGalOverRat D hD M (signedFormClassGammaEquivProd D hD M x).1,
        (signedFormClassGammaEquivProd D hD M x).2) := by
    dsimp only [σM, signedFormClassYEquivGalRadOverRat]
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
      Equiv.refl_apply]
    exact eM.apply_symm_apply _
  have hN_coord : eN (signedFormClassYEquivGalRadOverRat D hD ht N
      (signedFormClassLevelMap hNM (gamma_anti_of_dvd hNM) x)) =
      (signedFormClassY1EquivGalOverRat D hD N
        (signedFormClassGammaEquivProd D hD N
          (signedFormClassLevelMap hNM (gamma_anti_of_dvd hNM) x)).1,
        (signedFormClassGammaEquivProd D hD N
          (signedFormClassLevelMap hNM (gamma_anti_of_dvd hNM) x)).2) := by
    dsimp only [signedFormClassYEquivGalRadOverRat]
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
      Equiv.refl_apply]
    exact eN.apply_symm_apply _
  rw [hcompat, hM_coord, hN_coord, signedFormClassGammaEquivProd_levelMap]
  dsimp only
  congr 1
  rw [algEquiv_restrictNormalHom_eq_galOrderRayLevelRestrict]
  exact galOrderRayLevelRestrict_signedFormClassY1EquivGalOverRat D hD hNM
    (signedFormClassGammaEquivProd D hD M x).1

/-- Group structure on `Q(D, N)± / ~_{Γ(N)}` transported from `Gal(K_{O, N}(t^{1/N}) / ℚ(t))`
(Corollary 2.2(ii)). -/
@[instance_reducible]
def signedFormClassYGroup (D : ℤ) (hD : IsNegDiscr D) {t : ℂ} (ht : Transcendental ℚ t)
    (N : ℕ) [NeZero N] :
    Group (SignedFormClassQuot D N (CongruenceSubgroup.Gamma N)) :=
  (signedFormClassYEquivGalRadOverRat D hD ht N).group

/-- Group isomorphism `Q(D, N)± / ~_{Γ(N)} ≃* Gal(K_{O, N}(t^{1/N}) / ℚ(t))` (Corollary
2.2(ii)). -/
def signedFormClassYMulEquivGalRadOverRat (D : ℤ) (hD : IsNegDiscr D) {t : ℂ}
    (ht : Transcendental ℚ t) (N : ℕ) [NeZero N] :
    let _ := signedFormClassYGroup D hD ht N
    SignedFormClassQuot D N (CongruenceSubgroup.Gamma N) ≃*
      Gal(↥(radFieldOverRat (orderRayClassField D hD N) t N)/↥(ratTransField t)) :=
  let _ := signedFormClassYGroup D hD ht N
  { signedFormClassYEquivGalRadOverRat D hD ht N with
    map_mul' := fun x y ↦ by
      change signedFormClassYEquivGalRadOverRat D hD ht N
          ((signedFormClassYEquivGalRadOverRat D hD ht N).symm
            (signedFormClassYEquivGalRadOverRat D hD ht N x *
              signedFormClassYEquivGalRadOverRat D hD ht N y)) =
        signedFormClassYEquivGalRadOverRat D hD ht N x *
          signedFormClassYEquivGalRadOverRat D hD ht N y
      exact (signedFormClassYEquivGalRadOverRat D hD ht N).apply_symm_apply _ }

@[simp]
theorem signedFormClassYMulEquivGalRadOverRat_apply (D : ℤ) (hD : IsNegDiscr D) {t : ℂ}
    (ht : Transcendental ℚ t) (N : ℕ) [NeZero N]
    (x : SignedFormClassQuot D N (CongruenceSubgroup.Gamma N)) :
    (let _ := signedFormClassYGroup D hD ht N;
      signedFormClassYMulEquivGalRadOverRat D hD ht N x) =
      signedFormClassYEquivGalRadOverRat D hD ht N x := (rfl)

@[simp]
theorem signedFormClassYMulEquivGalRadOverRat_symm_apply (D : ℤ) (hD : IsNegDiscr D) {t : ℂ}
    (ht : Transcendental ℚ t) (N : ℕ) [NeZero N]
    (σ : Gal(↥(radFieldOverRat (orderRayClassField D hD N) t N)/↥(ratTransField t))) :
    (let _ := signedFormClassYGroup D hD ht N;
      (signedFormClassYMulEquivGalRadOverRat D hD ht N).symm σ) =
      (signedFormClassYEquivGalRadOverRat D hD ht N).symm σ := (rfl)

/-- Level-transition homomorphism `Q(D, M)± / ~_{Γ(M)} →* Q(D, N)± / ~_{Γ(N)}` for `N ∣ M`. -/
def signedFormClassYLevelHom (D : ℤ) (hD : IsNegDiscr D) {t : ℂ} (ht : Transcendental ℚ t)
    {N M : ℕ} [NeZero N] [NeZero M] (hNM : N ∣ M) :
    let _ := signedFormClassYGroup D hD ht M
    let _ := signedFormClassYGroup D hD ht N
    SignedFormClassQuot D M (CongruenceSubgroup.Gamma M) →*
      SignedFormClassQuot D N (CongruenceSubgroup.Gamma N) :=
  let _ := signedFormClassYGroup D hD ht M
  let _ := signedFormClassYGroup D hD ht N
  { toFun := signedFormClassLevelMap hNM (gamma_anti_of_dvd hNM)
    map_one' := by
      apply (signedFormClassYEquivGalRadOverRat D hD ht N).injective
      rw [← galOrderRayRadLevelRestrict_signedFormClassYEquivGalRadOverRat D hD ht hNM,
        ← signedFormClassYMulEquivGalRadOverRat_apply,
        ← signedFormClassYMulEquivGalRadOverRat_apply, map_one, map_one, map_one]
    map_mul' := fun x y ↦ by
      apply (signedFormClassYEquivGalRadOverRat D hD ht N).injective
      rw [← galOrderRayRadLevelRestrict_signedFormClassYEquivGalRadOverRat D hD ht hNM,
        ← signedFormClassYMulEquivGalRadOverRat_apply,
        ← signedFormClassYMulEquivGalRadOverRat_apply, map_mul, map_mul, map_mul]
      simp only [signedFormClassYMulEquivGalRadOverRat_apply,
        galOrderRayRadLevelRestrict_signedFormClassYEquivGalRadOverRat] }

@[simp]
theorem signedFormClassYLevelHom_apply (D : ℤ) (hD : IsNegDiscr D) {t : ℂ}
    (ht : Transcendental ℚ t) {N M : ℕ} [NeZero N] [NeZero M] (hNM : N ∣ M)
    (x : SignedFormClassQuot D M (CongruenceSubgroup.Gamma M)) :
    (let _ := signedFormClassYGroup D hD ht M; let _ := signedFormClassYGroup D hD ht N;
      signedFormClassYLevelHom D hD ht hNM x) =
      signedFormClassLevelMap hNM (gamma_anti_of_dvd hNM) x := (rfl)

theorem galOrderRayRadLevelRestrict_signedFormClassYMulEquivGalRadOverRat (D : ℤ)
    (hD : IsNegDiscr D) {t : ℂ} (ht : Transcendental ℚ t) {N M : ℕ} [NeZero N] [NeZero M]
    (hNM : N ∣ M) (x : SignedFormClassQuot D M (CongruenceSubgroup.Gamma M)) :
    let _ := signedFormClassYGroup D hD ht M
    let _ := signedFormClassYGroup D hD ht N
    galOrderRayRadLevelRestrict D hD ht hNM (signedFormClassYMulEquivGalRadOverRat D hD ht M x) =
      signedFormClassYMulEquivGalRadOverRat D hD ht N
        (signedFormClassYLevelHom D hD ht hNM x) :=
  galOrderRayRadLevelRestrict_signedFormClassYEquivGalRadOverRat D hD ht hNM x

/-- Forgetful homomorphism `Q(D, N)± / ~_{Γ(N)} →* Q(D, N)± / ~_{Γ₁(N)}`. -/
def signedFormClassForgetHom (D : ℤ) (hD : IsNegDiscr D) {t : ℂ} (ht : Transcendental ℚ t)
    (N : ℕ) [NeZero N] :
    let _ := signedFormClassYGroup D hD ht N
    let _ := signedFormClassY1Group D hD N
    SignedFormClassQuot D N (CongruenceSubgroup.Gamma N) →*
      SignedFormClassQuot D N (Gamma1 N) :=
  let _ := signedFormClassYGroup D hD ht N
  let _ := signedFormClassY1Group D hD N
  { toFun := signedFormClassForgetMap D N
    map_one' := by
      apply (signedFormClassY1EquivGalOverRat D hD N).injective
      rw [← galOrderRayRadRestrict_signedFormClassYEquivGalRadOverRat D hD ht N,
        ← signedFormClassYMulEquivGalRadOverRat_apply,
        ← signedFormClassY1MulEquivGalOverRat_apply, map_one, map_one, map_one]
    map_mul' := fun x y ↦ by
      apply (signedFormClassY1EquivGalOverRat D hD N).injective
      rw [← galOrderRayRadRestrict_signedFormClassYEquivGalRadOverRat D hD ht N,
        ← signedFormClassYMulEquivGalRadOverRat_apply,
        ← signedFormClassY1MulEquivGalOverRat_apply, map_mul, map_mul, map_mul]
      simp only [signedFormClassYMulEquivGalRadOverRat_apply,
        signedFormClassY1MulEquivGalOverRat_apply,
        galOrderRayRadRestrict_signedFormClassYEquivGalRadOverRat] }

@[simp]
theorem signedFormClassForgetHom_apply (D : ℤ) (hD : IsNegDiscr D) {t : ℂ}
    (ht : Transcendental ℚ t) (N : ℕ) [NeZero N]
    (x : SignedFormClassQuot D N (CongruenceSubgroup.Gamma N)) :
    (let _ := signedFormClassYGroup D hD ht N; let _ := signedFormClassY1Group D hD N;
      signedFormClassForgetHom D hD ht N x) = signedFormClassForgetMap D N x := (rfl)

/-- Surjectivity of the level-transition map `Q(D, M)± / ~_{Γ₁(M)} → Q(D, N)± / ~_{Γ₁(N)}` for
`N ∣ M` (complementing Remark 2.3). -/
theorem signedFormClassGamma1LevelMap_surjective (D : ℤ) (hD : IsNegDiscr D) {N M : ℕ}
    [NeZero N] [NeZero M] (hNM : N ∣ M) :
    Function.Surjective
      (signedFormClassLevelMap (D := D) hNM (gamma1_anti_of_dvd hNM)) := by
  intro y
  let _ : Normal ℚ ↥(orderRayClassField D hD N) :=
    (isGalois_orderRayClassField_over_rat D hD N).to_normal
  let _ : Normal ℚ ↥(orderRayClassField D hD M) :=
    (isGalois_orderRayClassField_over_rat D hD M).to_normal
  let _ : Algebra ↥(orderRayClassField D hD N) ↥(orderRayClassField D hD M) :=
    (IntermediateField.inclusion (orderRayClassField_mono_level D hD hNM)).toRingHom.toAlgebra
  have : IsScalarTower ℚ ↥(orderRayClassField D hD N) ↥(orderRayClassField D hD M) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective ↥(orderRayClassField D hD M)
    (signedFormClassY1EquivGalOverRat D hD N y)
  refine ⟨(signedFormClassY1EquivGalOverRat D hD M).symm σ, ?_⟩
  apply (signedFormClassY1EquivGalOverRat D hD N).injective
  rw [← galOrderRayLevelRestrict_signedFormClassY1EquivGalOverRat,
    (signedFormClassY1EquivGalOverRat D hD M).apply_symm_apply,
    ← algEquiv_restrictNormalHom_eq_galOrderRayLevelRestrict D hD hNM, hσ]

/-- Surjectivity of the level-transition map `Q(D, M)± / ~_{Γ(M)} → Q(D, N)± / ~_{Γ(N)}` for
`N ∣ M` (complementing Remark 2.3). -/
theorem signedFormClassGammaLevelMap_surjective (D : ℤ) (hD : IsNegDiscr D) {N M : ℕ}
    [NeZero N] [NeZero M] (hNM : N ∣ M) :
    Function.Surjective
      (signedFormClassLevelMap (D := D) hNM (gamma_anti_of_dvd hNM)) := by
  intro y
  obtain ⟨t, ht⟩ := exists_transcendental_complex
  obtain ⟨σ, hσ⟩ := galOrderRayRadLevelRestrict_surjective D hD ht hNM
    (signedFormClassYEquivGalRadOverRat D hD ht N y)
  refine ⟨(signedFormClassYEquivGalRadOverRat D hD ht M).symm σ, ?_⟩
  apply (signedFormClassYEquivGalRadOverRat D hD ht N).injective
  rw [← galOrderRayRadLevelRestrict_signedFormClassYEquivGalRadOverRat,
    (signedFormClassYEquivGalRadOverRat D hD ht M).apply_symm_apply, hσ]

end Corollary22

end Papers.arxiv_2505_09163
