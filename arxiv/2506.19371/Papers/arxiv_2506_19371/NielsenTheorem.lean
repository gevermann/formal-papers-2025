module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Marin, "$SL(2, \mathbb{Z})$, les
   tresses à trois brins, le tore modulaire et $Aut^{+}(F_{2})$", arXiv:2506.19371 (v1),
   https://arxiv.org/abs/2506.19371v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19371.NielsenMainLemma

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.FreeGroup.ResiduallyP
import TauCeti.GroupTheory.ResiduallyFinite

/-!
# Appendix B (Part 3) & Introduction Theorem: Nielsen's Theorems on `Aut⁺(F₂)`

This module formalizes *Théorème (de Nielsen, 1917)* (parts (i)–(iv)), Appendix B *Remarques* (1)
and (4), and the Introduction *Théorème* of Alexis Marin, *"$SL(2, \mathbb{Z})$, les tresses à
trois brins, le tore modulaire et $Aut^{+}(F_{2})$"* (`arXiv:2506.19371v1`, French original):

1. **Nielsen's Theorem (i) and Remark (1)** (lines 1125–1130, 1175–1200, & 1435–1515): proves via
   `appendixB_main_lemma` following Nielsen that every surjective endomorphism of `F₂` is bijective
   (`surjective_end_freeGroup2_bijective`, `surjective_end_freeGroup2_exists_mulAut`), and proves
   *Remarque* (1) for general finitely generated free groups `FreeGroup α` (`[Finite α]`) via
   residual finiteness (`surjective_end_freeGroup_bijective`,
   `surjective_end_freeGroup_fin_exists_autAbelianHom`).
2. **Nielsen's Theorem (ii)** (lines 1133–1145 & 1508–1514): proves `AutPlusF2 = nielsenSubgroupH`
   (`autPlusF2_eq_nielsenSubgroupH`) and constructs the amalgamated semidirect product isomorphism
   `amalgamatedSemidirectEquivAutPlusF2 : Int(F₂) ⋊_{ψ, Y} B₃ ≃* Aut⁺(F₂)`.
3. **Nielsen's Theorem (iii)** (lines 1147–1154 & 1422–1433): proves
   `ker(ρ : Aut(F₂) →* GL(2, ℤ)) = Int(F₂)` (`ker_autAbelianHom_fin2_eq_innerAut`) and defines the
   surjective restriction `autPlusToSL2Z : Aut⁺(F₂) →* SL(2, ℤ)` with kernel `Int(F₂)`.
4. **Nielsen's Theorem (iv), Remark (4), and Introduction Theorem** (lines 262–276, 1155–1171,
   1268–1296, & 1517–1644): characterizes `Aut⁺(F₂)` inside `End(F₂)` by condition `(Cw)`
   (`mem_autPlusF2_range_iff_preservesCommConj`), characterizes `Ψ(B₃)` inside `End(F₂)` by
   condition `(C₁)` (`mem_braid3Range_iff_fixesComm`), and assembles
   `introduction_nielsen_theorem`.

## Main declarations

- `surjective_end_freeGroup2_bijective`, `surjective_end_freeGroup2_exists_mulAut`: Nielsen's
  Theorem (1917), part (i) (*Théorème (de Nielsen, 1917) (i)*), proved via the Appendix B *Lemme*.
- `surjective_end_freeGroup_bijective`, `surjective_end_freeGroup_fin_exists_autAbelianHom`:
  Appendix B *Remarque* (1) for general finitely generated free groups.
- `autPlusF2_eq_nielsenSubgroupH`, `amalgamatedSemidirectEquivAutPlusF2`: Nielsen's Theorem (1917),
  part (ii) (*Théorème (de Nielsen, 1917) (ii)*).
- `ker_autAbelianHom_fin2_eq_innerAut`, `autPlusToSL2Z`, `autPlusToSL2Z_surjective`,
  `ker_autPlusToSL2Z_eq_innerAut`: Nielsen's Theorem (1917), part (iii), and restricted `SL(2, ℤ)`
  quotient.
- `mem_autPlusF2_range_iff_preservesCommConj`, `mem_braid3Range_iff_fixesComm`,
  `introduction_nielsen_theorem`: Nielsen's Theorem (1917), part (iv), *Remarque* (4), and the
  Introduction *Théorème*.

## Source correspondence

- `Artin-Cerf-Nielsen_pour_92_de_Po-latex.tex`
  (`arXiv:2506.19371v1`, French original):
  - Lines 262–276 (Introduction *Théorème*): `autPlusToSL2Z`, `autPlusToSL2Z_surjective`,
    `ker_autPlusToSL2Z_eq_innerAut`, `introduction_nielsen_theorem`.
  - Lines 1125–1130 & 1435–1515 (*Théorème (de Nielsen, 1917) (i)*):
    `surjective_end_freeGroup2_bijective`, `surjective_end_freeGroup2_exists_mulAut`.
  - Lines 1133–1145 & 1508–1514 (*Théorème (de Nielsen, 1917) (ii)*):
    `autPlusF2_eq_nielsenSubgroupH`, `amalgamatedSemidirectEquivAutPlusF2`.
  - Lines 1147–1154 & 1422–1433 (*Théorème (de Nielsen, 1917) (iii)*):
    `ker_autAbelianHom_fin2_eq_innerAut`.
  - Lines 1155–1164 & 1517–1644 (*Théorème (de Nielsen, 1917) (iv)*):
    `mem_autPlusF2_range_iff_preservesCommConj`.
  - Lines 1165–1171 & 1268–1296 (*Théorème (de Nielsen, 1917) (iv)* & *Remarque* (4)):
    `mem_braid3Range_iff_fixesComm`.
  - Lines 1175–1200 (*Remarque* (1)): `surjective_end_freeGroup_bijective`,
    `surjective_end_freeGroup_fin_exists_autAbelianHom`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_19371

open TauCeti TauCeti.BraidGroup
open scoped MatrixGroups

private abbrev F2 := FreeGroup (Fin 2)
private abbrev EndF2 := FreeGroup (Fin 2) →* FreeGroup (Fin 2)
private abbrev AutF2 := MulAut (FreeGroup (Fin 2))

/-! ### Nielsen's Theorem (1917) (i)–(iv), Remarks (1) & (4), and the Introduction Theorem -/

section NielsensTheorem

private lemma inner_mem_H (w : F2) : MulAut.conj w ∈ nielsenSubgroupH :=
  Subgroup.mem_sup_left ⟨w, rfl⟩

private lemma dca_comp (k' h' k h : AutF2) (f : EndF2) :
    k'.toMonoidHom.comp ((k.toMonoidHom.comp (f.comp h.toMonoidHom)).comp h'.toMonoidHom) =
      (k' * k).toMonoidHom.comp (f.comp (h * h').toMonoidHom) :=
  MonoidHom.ext fun _ ↦ rfl

private lemma comm_genUV_eq (g : EndF2) :
    (g genU)⁻¹ * (g genV)⁻¹ * g genU * g genV = g commUV := by
  rw [commUV_def, map_mul, map_mul, map_mul, map_inv, map_inv]

private def swapAut : AutF2 :=
  let f := FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then genV else genU
  have hf : f.comp f = MonoidHom.id _ :=
    freeGroup2_hom_ext (by simp [f, genU_def, genV_def]) (by simp [f, genU_def, genV_def])
  MonoidHom.toMulEquiv f f hf hf

@[simp] private lemma swapAut_genU : swapAut genU = genV := by simp [swapAut, genU_def]
@[simp] private lemma swapAut_genV : swapAut genV = genU := by simp [swapAut, genV_def]

private lemma ab_swapAut_det : (endAbelianMat swapAut.toMonoidHom).det = -1 := by
  rw [Matrix.det_fin_two]
  simp only [endAbelianMat_def, Matrix.of_apply, ← genU_def, ← genV_def,
    MulEquiv.coe_toMonoidHom, swapAut_genU, swapAut_genV]
  simp [genU_def, genV_def, abelianizationFreeGroupEquiv_of]

private lemma det_ab_ne_zero_surj {f : EndF2} (hsurj : Function.Surjective f) :
    (endAbelianMat f).det ≠ 0 := by
  obtain ⟨Y0, hY0⟩ := hsurj genU
  obtain ⟨Y1, hY1⟩ := hsurj genV
  let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j : Fin 2 ↦
    abelianizationFreeGroupEquiv (Additive.ofMul (Group.Abelianization.of (if j =
      0 then Y0 else Y1))) i
  have hmul : endAbelianMat f * M = 1 := by
    ext i j
    have hm := congrFun (abelianizationFreeGroupEquiv_map f (if j = 0 then Y0 else Y1)) i
    fin_cases j <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, hY0, hY1, genU_def, genV_def, abelianizationFreeGroupEquiv_of,
        M, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply_eq] at hm ⊢ <;> exact hm.symm
  exact left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hmul, Matrix.det_one])

private lemma mem_H_surj_dir {f₀ : EndF2} (hdir : IsDirectEnd f₀)
    (hsurj : Function.Surjective f₀) : ∃ e ∈ nielsenSubgroupH, e.toMonoidHom = f₀ := by
  obtain ⟨k, hk, h, hh, hmin⟩ := exists_minimalInDoubleCoset f₀
  let x := k.toMonoidHom.comp (f₀.comp h.toMonoidHom)
  have hadm_x : IsAdmissibleEnd x :=
    (isAdmissibleEnd_doubleCoset hk hh).mpr ((isAdmissibleEnd_def f₀).mpr ⟨hdir, Or.inl hsurj⟩)
  obtain ⟨Y0, hY0⟩ := ((surjective_doubleCoset k h).mpr hsurj) genU
  obtain ⟨Y1, hY1⟩ := ((surjective_doubleCoset k h).mpr hsurj) genV
  have hlen_one : ∀ Y : F2, wordLen (x Y) = 1 → wordLen Y = 1 := fun Y hxY ↦ by
    have hY_ne : Y ≠ 1 := fun h1 ↦ by simp [h1] at hxY
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (wordLen_pos_iff.mpr hY_ne).ne'
    obtain ⟨idx, sgn, hred, rfl⟩ := exists_wordOfSeq_of_wordLen Y hm
    obtain ⟨sd⟩ := exists_substDecomp x idx sgn
    obtain ⟨hne, _, hsum⟩ := appendixB_main_lemma hadm_x hmin hred sd
    have hge : m + 1 ≤ ∑ j : Fin (m + 1), wordLen (sd.C j) := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
        Nat.succ_le_of_lt (wordLen_pos_iff.mpr (hne j))
    rw [wordLen_wordOfSeq hred]; omega
  obtain ⟨idx0, sgn0, _, rfl⟩ := exists_wordOfSeq_of_wordLen Y0
    (hlen_one Y0 (by rw [hY0]; exact wordLen_genU))
  obtain ⟨idx1, sgn1, _, rfl⟩ := exists_wordOfSeq_of_wordLen Y1
    (hlen_one Y1 (by rw [hY1]; exact wordLen_genV))
  rw [wordOfSeq_zero] at hY0 hY1
  have hidx_ne : idx0 0 ≠ idx1 0 := fun hi_eq ↦ by
    have hcomm : Commute (x (signedGen (idx0 0) (sgn0 0))) (x (signedGen (idx1 0) (sgn1 0))) := by
      rw [hi_eq]
      cases sgn0 0 <;> cases sgn1 0 <;> simp [signedGen_def, Commute.refl, Commute.inv_left_iff]
    rw [hY0, hY1] at hcomm
    have hw : FreeGroup.toWord (genU * genV) = FreeGroup.toWord (genV * genU) :=
      congrArg FreeGroup.toWord hcomm.eq
    rw [genU_def, genV_def] at hw; revert hw; decide
  have hdet_pos : 0 < (endAbelianMat x).det := ((isAdmissibleEnd_def x).mp hadm_x).1
  rw [Matrix.det_fin_two] at hdet_pos
  simp only [endAbelianMat_def, Matrix.of_apply, ← genU_def, ← genV_def] at hdet_pos
  obtain ⟨e', he', he'_eq⟩ : ∃ e' ∈ nielsenSubgroupH, e'.toMonoidHom = x := by
    change x (signedGen (idx0 0) (sgn0 0)) = genU at hY0
    change x (signedGen (idx1 0) (sgn1 0)) = genV at hY1
    match hi0 : idx0 0, hi1 : idx1 0, hs0 : sgn0 0, hs1 : sgn1 0 with
    | 0, 0, _, _ | 1, 1, _, _ => exact absurd (hi0.trans hi1.symm) hidx_ne
    | 0, 1, false, false =>
      rw [hi0, hs0, signedGen_zero_false, map_inv, inv_eq_iff_eq_inv] at hY0
      rw [hi1, hs1, signedGen_one_false, map_inv, inv_eq_iff_eq_inv] at hY1
      exact ⟨rotAut2, rotAut2_mem_nielsenSubgroupH,
        freeGroup2_hom_ext (by simp [hY0]) (by simp [hY1])⟩
    | 0, 1, true, true =>
      rw [hi0, hs0, signedGen_zero_true] at hY0; rw [hi1, hs1, signedGen_one_true] at hY1
      exact ⟨1, nielsenSubgroupH.one_mem, freeGroup2_hom_ext (by simp [hY0]) (by simp [hY1])⟩
    | 1, 0, false, true =>
      rw [hi0, hs0, signedGen_one_false, map_inv, inv_eq_iff_eq_inv] at hY0
      rw [hi1, hs1, signedGen_zero_true] at hY1
      exact ⟨rotAut1, rotAut1_mem_nielsenSubgroupH,
        freeGroup2_hom_ext (by simp [hY1]) (by simp [hY0])⟩
    | 1, 0, true, false =>
      rw [hi0, hs0, signedGen_one_true] at hY0
      rw [hi1, hs1, signedGen_zero_false, map_inv, inv_eq_iff_eq_inv] at hY1
      exact ⟨rotAut3, rotAut3_mem_nielsenSubgroupH,
        freeGroup2_hom_ext (by simp [hY1]) (by simp [hY0])⟩
    | 0, 1, false, true | 0, 1, true, false | 1, 0, false, false | 1, 0, true, true =>
      rw [hi0, hs0] at hY0; rw [hi1, hs1] at hY1
      simp only [signedGen_zero_false, signedGen_zero_true, signedGen_one_false,
        signedGen_one_true, map_inv, inv_eq_iff_eq_inv] at hY0 hY1
      rw [hY0, hY1] at hdet_pos
      simp [genU_def, genV_def, abelianizationFreeGroupEquiv_of] at hdet_pos
  have hinv_dc {x' f' : EndF2} {k' h' : AutF2}
      (hx' : x' = k'.toMonoidHom.comp (f'.comp h'.toMonoidHom)) :
      (k'⁻¹).toMonoidHom.comp (x'.comp (h'⁻¹).toMonoidHom) = f' := by
    rw [hx', dca_comp, inv_mul_cancel, mul_inv_cancel]; ext; simp
  exact ⟨k⁻¹ * e' * h⁻¹, nielsenSubgroupH.mul_mem
    (nielsenSubgroupH.mul_mem (nielsenSubgroupH.inv_mem hk) he') (nielsenSubgroupH.inv_mem hh),
    hinv_dc he'_eq⟩

/-- **Nielsen's Theorem (1917), part (i)** (Appendix B): every surjective endomorphism of `F₂` is
bijective (an automorphism), proved via Nielsen's double-coset reduction. -/
theorem surjective_end_freeGroup2_bijective
    {f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)} (hsurj : Function.Surjective f) :
    Function.Bijective f := by
  by_cases hdir : IsDirectEnd f
  · obtain ⟨e, _, rfl⟩ := mem_H_surj_dir hdir hsurj; exact e.bijective
  · have hdet_ne := det_ab_ne_zero_surj hsurj; rw [isDirectEnd_def, not_lt] at hdir
    obtain ⟨e, _, he⟩ := mem_H_surj_dir (f₀ := f.comp swapAut.toMonoidHom)
      (by rw [isDirectEnd_def, endAbelianMat_comp, Matrix.det_mul, ab_swapAut_det]; omega)
      (fun y ↦ ⟨swapAut.symm (hsurj y).choose, by
        change f (swapAut (swapAut.symm (hsurj y).choose)) = y
        rw [MulEquiv.apply_symm_apply]; exact (hsurj y).choose_spec⟩)
    have hswap : ∀ z : F2, swapAut (swapAut z) = z := fun z ↦
      DFunLike.congr_fun (freeGroup2_hom_ext (f := swapAut.toMonoidHom.comp
        swapAut.toMonoidHom) (g := MonoidHom.id _) (by simp) (by simp)) z
    rw [show f = (e * swapAut).toMonoidHom from MonoidHom.ext fun z ↦ by
      have hz := DFunLike.congr_fun he (swapAut z)
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hz
      rw [hswap] at hz; exact hz.symm]
    exact (e * swapAut).bijective

/-- Equivalently, every surjective endomorphism of `F₂` comes from an element of `Aut(F₂)`. -/
theorem surjective_end_freeGroup2_exists_mulAut
    {f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)} (hsurj : Function.Surjective f) :
    ∃ e : MulAut (FreeGroup (Fin 2)), e.toMonoidHom = f :=
  ⟨MulEquiv.ofBijective f (surjective_end_freeGroup2_bijective hsurj), rfl⟩

/-- **Appendix B Remark (1)**: every surjective endomorphism of a finitely generated free group
`FreeGroup α` (`[Finite α]`) is bijective (Hopficity of finite-rank free groups). -/
theorem surjective_end_freeGroup_bijective {α : Type*} [Finite α]
    {f : FreeGroup α →* FreeGroup α} (hsurj : Function.Surjective f) :
    Function.Bijective f :=
  ⟨Group.ResiduallyFinite.injective_of_surjective hsurj, hsurj⟩

/-- **Appendix B Remark (1) (abelianization corollary)**: every surjective endomorphism
`f : FreeGroup (Fin n) →* FreeGroup (Fin n)` is bijective and induces an invertible integer matrix
`endAbelianMat f` in `GL(n, ℤ)` via `autAbelianHom`. -/
theorem surjective_end_freeGroup_fin_exists_autAbelianHom {n : ℕ}
    {f : FreeGroup (Fin n) →* FreeGroup (Fin n)} (hsurj : Function.Surjective f) :
    Function.Bijective f ∧
      ∃ g : GL (Fin n) ℤ, (g : Matrix (Fin n) (Fin n) ℤ) = endAbelianMat f := by
  have hbij := surjective_end_freeGroup_bijective hsurj
  exact ⟨hbij, autAbelianHom (MulEquiv.ofBijective f hbij), rfl⟩

/-- **Nielsen's Theorem (1917), part (ii) (subgroup equality)** (Appendix B):
`Aut⁺(F₂) = Int(F₂) · Ψ(B₃) = nielsenSubgroupH`. -/
theorem autPlusF2_eq_nielsenSubgroupH : AutPlusF2 = nielsenSubgroupH := by
  refine le_antisymm ?_ nielsenSubgroupH_le_autPlusF2
  intro φ hφ
  obtain ⟨e, he, he_eq⟩ := mem_H_surj_dir
    (by rw [isDirectEnd_def, ← coe_autAbelianHom, (mem_autPlusF2_iff φ).mp hφ]; exact zero_lt_one)
    φ.surjective
  rwa [MulEquiv.toMonoidHom_injective he_eq.symm]

/-- **Nielsen's Theorem (1917), part (ii) (amalgamated semidirect product)** (Appendix B):
`Int(F₂) ⋊_{ψ, Y} B₃ ≃* Aut⁺(F₂)`. -/
noncomputable def amalgamatedSemidirectEquivAutPlusF2 :
    AmalgamatedSemidirectProduct braid3ConjInnerAutHom amalgCenterHomInnerAut
      amalgCenterHomBraid3 braid3ConjInnerAutHom_inner ≃* AutPlusF2 :=
  amalgamatedSemidirectEquivNielsenH.trans (MulEquiv.subgroupCongr
    autPlusF2_eq_nielsenSubgroupH.symm)

/-- Definitional unfolding of `amalgamatedSemidirectEquivAutPlusF2`. -/
theorem amalgamatedSemidirectEquivAutPlusF2_def :
    amalgamatedSemidirectEquivAutPlusF2 =
      amalgamatedSemidirectEquivNielsenH.trans
        (MulEquiv.subgroupCongr autPlusF2_eq_nielsenSubgroupH.symm) := by rfl

/-- **Nielsen's Theorem (1917), part (iii)** (Appendix B):
`ker(ρ : Aut(F₂) →* GL(2, ℤ)) = Int(F₂)`. -/
theorem ker_autAbelianHom_fin2_eq_innerAut :
    (autAbelianHom (n := 2)).ker = MulAut.innerAut (FreeGroup (Fin 2)) := by
  refine le_antisymm ?_ (innerAut_le_ker_autAbelianHom 2)
  intro φ hφ; rw [MonoidHom.mem_ker] at hφ
  have hφ_H : φ ∈ nielsenSubgroupH := by
    rw [← autPlusF2_eq_nielsenSubgroupH, mem_autPlusF2_iff, hφ, Units.val_one, Matrix.det_one]
  obtain ⟨k, hk, ψ, ⟨b, rfl⟩, rfl⟩ :=
    (mem_sup_iff_exists_mul braid3ToAutF2_range_le_normalizer_innerAut φ).mp hφ_H
  rw [map_mul, innerAut_le_ker_autAbelianHom 2 hk, one_mul, autAbelianHom_braid3ToAutF2] at hφ
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (by
    rw [← ker_braid3ToSL2Z_eq_zpowers_fullTwist_sq, MonoidHom.mem_ker]
    exact Subtype.ext (congrArg Units.val hφ))
  rw [map_zpow, braid3ToAutF2_fullTwist_sq, ← map_zpow]
  exact Subgroup.mul_mem _ hk ⟨commUV ^ m, rfl⟩

/-- The restricted abelianization homomorphism `ρ⁺ : Aut⁺(F₂) →* SL(2, ℤ)`
(Introduction Theorem). -/
def autPlusToSL2Z : AutPlusF2 →* SL(2, ℤ) where
  toFun φ := ⟨(autAbelianHom φ.1 : Matrix (Fin 2) (Fin 2) ℤ), (mem_autPlusF2_iff φ.1).mp φ.2⟩
  map_one' := by ext i j; simp
  map_mul' φ ψ := by
    ext i j; exact congrFun (congrFun (endAbelianMat_comp φ.1.toMonoidHom ψ.1.toMonoidHom) i) j

/-- Definitional unfolding of `autPlusToSL2Z`. -/
theorem autPlusToSL2Z_def (φ : AutPlusF2) :
    autPlusToSL2Z φ =
      ⟨(autAbelianHom φ.1 : Matrix (Fin 2) (Fin 2) ℤ), (mem_autPlusF2_iff φ.1).mp φ.2⟩ := by rfl

/-- Underlying `2 × 2` integer matrix of `autPlusToSL2Z φ`. -/
@[simp, grind =]
theorem coe_autPlusToSL2Z (φ : AutPlusF2) :
    (autPlusToSL2Z φ : Matrix (Fin 2) (Fin 2) ℤ) = endAbelianMat φ.1.toMonoidHom := by rfl

/-- Surjectivity of `ρ⁺ : Aut⁺(F₂) →* SL(2, ℤ)` (Introduction Theorem). -/
theorem autPlusToSL2Z_surjective : Function.Surjective autPlusToSL2Z := by
  intro g; obtain ⟨b, rfl⟩ := braid3ToSL2Z_surjective g
  exact ⟨⟨braid3ToAutF2 b, braid3ToAutF2_range_le_autPlusF2 ⟨b, rfl⟩⟩,
    Subtype.ext (congrArg Units.val (autAbelianHom_braid3ToAutF2 b))⟩

/-- The kernel of `ρ⁺ : Aut⁺(F₂) →* SL(2, ℤ)` is `Int(F₂)` viewed as a subgroup of `Aut⁺(F₂)`. -/
theorem ker_autPlusToSL2Z_eq_innerAut :
    autPlusToSL2Z.ker = (MulAut.innerAut (FreeGroup (Fin 2))).subgroupOf AutPlusF2 := by
  ext φ
  simp only [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, ← ker_autAbelianHom_fin2_eq_innerAut]
  exact ⟨fun h ↦ Units.ext (congrArg Subtype.val h), fun h ↦ Subtype.ext (congrArg Units.val h)⟩

private def commIdx : Fin 4 → Fin 2 := ![0, 1, 0, 1]
private def commSgn : Fin 4 → Bool := ![false, false, true, true]

private lemma comm_isReducedWordSeq : IsReducedWordSeq commIdx commSgn := by
  rw [isReducedWordSeq_def]; intro k; fin_cases k <;> decide

private lemma comm_wordOfSeq : wordOfSeq commIdx commSgn = commUV := by
  simp [wordOfSeq_def, commIdx, commSgn, signedGen_def, commUV_def, genU_def, genV_def, mul_assoc]

private lemma cwCancelStep_commUV (i : Fin 2) :
    (if i = 0 then rotAut3 else rotAut1) (FreeGroup.of i * commUV * (FreeGroup.of i)⁻¹) =
      commUV := by
  fin_cases i <;>
    simp [commUV_def, ← genU_def, ← genV_def, rotAut3_genU, rotAut3_genV,
      rotAut1_genU, rotAut1_genV] <;> group

private lemma wordOfSeq_map_eq {n : ℕ} (φ : EndF2) (idx idx' : Fin (n + 1) → Fin 2)
    (sgn sgn' : Fin (n + 1) → Bool)
    (hstep : ∀ k : Fin (n + 1), φ (signedGen (idx k) (sgn k)) = signedGen (idx' k) (sgn' k)) :
    φ (wordOfSeq idx sgn) = wordOfSeq idx' sgn' := by
  induction n with
  | zero => simp [wordOfSeq_zero, hstep 0]
  | succ m ih =>
    rw [wordOfSeq_succ, map_mul, ih _ _ _ _ (fun k ↦ hstep k.castSucc),
      hstep (Fin.last (m + 1)), ← wordOfSeq_succ]

private lemma cwCancelStep_wordLen (i : Fin 2) (z : F2) :
    wordLen ((if i = 0 then rotAut3 else rotAut1) z) = wordLen z := by
  by_cases hz : z = 1; · subst hz; simp
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (wordLen_pos_iff.mpr hz).ne'
  obtain ⟨idx, sgn, hred, rfl⟩ := exists_wordOfSeq_of_wordLen z hm
  let idx' : Fin (m + 1) → Fin 2 := fun k ↦ if idx k = 0 then 1 else 0
  let sgn' : Fin (m + 1) → Bool := fun k ↦
    if i = 0 then (if idx k = 0 then !sgn k else sgn k) else (if idx k = 0 then sgn k else !sgn k)
  have hred' : IsReducedWordSeq idx' sgn' := by
    rw [isReducedWordSeq_def]
    intro k ⟨hi, hs⟩
    have h0 := (isReducedWordSeq_def idx sgn).mp hred k
    dsimp only [idx', sgn'] at hi hs
    generalize h1 : idx k.castSucc = a1, h2 : idx k.succ = a2 at h0 hi hs
    fin_cases i <;> fin_cases a1 <;> fin_cases a2 <;>
      cases b1 : sgn k.castSucc <;> cases b2 : sgn k.succ <;> simp_all
  have hmap : ((if i = 0 then rotAut3 else rotAut1) : AutF2).toMonoidHom
      (wordOfSeq idx sgn) = wordOfSeq idx' sgn' :=
    wordOfSeq_map_eq _ idx idx' sgn sgn' fun k ↦ by
      dsimp only [idx', sgn']; generalize hk : idx k = a
      fin_cases i <;> fin_cases a <;>
        cases sb : sgn k <;> simp [signedGen_def, ← genU_def, ← genV_def]
  exact (congrArg wordLen hmap).trans ((wordLen_wordOfSeq hred').trans (wordLen_wordOfSeq
      hred).symm)

private lemma cw_head_neg {x : EndF2} {w : F2} (hw_conj : x commUV = w⁻¹ * commUV * w)
    {i : Fin 2} {tl : List (Fin 2 × Bool)} (hhead : FreeGroup.toWord w = (i, false) :: tl) :
    ∃ (ki : AutF2) (w' : F2), ki ∈ nielsenSubgroupH ∧ endSize (ki.toMonoidHom.comp x) = endSize x ∧
      (ki.toMonoidHom.comp x) commUV = w'⁻¹ * commUV * w' ∧ wordLen w' < wordLen w := by
  have hred_tl : FreeGroup.IsReduced tl :=
    (hhead ▸ FreeGroup.isReduced_toWord).infix ⟨[(i, false)], [], by simp⟩
  let w' := FreeGroup.mk tl; let ki := if i = 0 then rotAut3 else rotAut1
  have hw_split : w = (FreeGroup.of i)⁻¹ * w' := by
    rw [← FreeGroup.mk_toWord (x := w), hhead]
    change FreeGroup.mk ([(i, false)] ++ tl) = (FreeGroup.of i)⁻¹ * w'
    rw [← FreeGroup.mul_mk]; rfl
  refine ⟨ki, ki w',
    by fin_cases i <;> [exact rotAut3_mem_nielsenSubgroupH; exact rotAut1_mem_nielsenSubgroupH],
    by simp [endSize_def, ki, cwCancelStep_wordLen], ?_,
    by rw [cwCancelStep_wordLen]; simp [w', wordLen_def, hhead, FreeGroup.toWord_mk,
      hred_tl.reduce_eq]⟩
  change ki (x commUV) = (ki w')⁻¹ * commUV * ki w'
  rw [hw_conj, hw_split]; have hstep := cwCancelStep_commUV i
  simp only [mul_inv_rev, inv_inv, map_mul, map_inv] at hstep ⊢; dsimp only [ki] at hstep ⊢
  calc ((if i = 0 then rotAut3 else rotAut1) w')⁻¹ *
          (if i = 0 then rotAut3 else rotAut1) (FreeGroup.of i) *
          (if i = 0 then rotAut3 else rotAut1) commUV *
          (((if i = 0 then rotAut3 else rotAut1) (FreeGroup.of i))⁻¹ *
            (if i = 0 then rotAut3 else rotAut1) w') = ((if i = 0 then rotAut3 else rotAut1) w')⁻¹ *
          (((if i = 0 then rotAut3 else rotAut1) (FreeGroup.of i) *
            (if i = 0 then rotAut3 else rotAut1) commUV *
            ((if i = 0 then rotAut3 else rotAut1) (FreeGroup.of i))⁻¹) *
            (if i = 0 then rotAut3 else rotAut1) w') := by group
    _ = _ := by rw [hstep, ← mul_assoc]

private lemma tw_conj_head_pos {w : F2} {i₀ j₀ j₁ : Fin 2} {tl mid : List (Fin 2 × Bool)}
    (hhead_w : FreeGroup.toWord w = (i₀, true) :: tl) (hred_mid : FreeGroup.IsReduced mid)
    (hhead_m : mid.head? = some (j₀, false)) (hlast_m : mid.getLast? = some (j₁, true)) :
    FreeGroup.toWord (w⁻¹ * FreeGroup.mk mid * w) =
      FreeGroup.toWord w⁻¹ ++ mid ++ FreeGroup.toWord w := by
  have hwinv_w : FreeGroup.toWord w⁻¹ = FreeGroup.invRev tl ++ [(i₀, false)] := by
    rw [FreeGroup.toWord_inv, hhead_w]; simp [FreeGroup.invRev]
  have h1 : FreeGroup.IsReduced (FreeGroup.toWord w⁻¹ ++ mid) :=
    hwinv_w ▸ isReduced_append_of_head_ne (hwinv_w ▸ FreeGroup.isReduced_toWord) hred_mid
      fun b hb hc ↦ by rw [hhead_m, Option.mem_some_iff] at hb; subst hb; simp at hc
  obtain ⟨mid', pLast, hpLast⟩ :=
    (List.eq_nil_or_concat mid).resolve_left fun hnil ↦ by simp [hnil] at hhead_m
  rw [List.concat_eq_append] at hpLast
  rw [hpLast, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
    Option.some.injEq] at hlast_m
  subst hlast_m
  have h2 : FreeGroup.IsReduced ((FreeGroup.toWord w⁻¹ ++ mid) ++ FreeGroup.toWord w) := by
    rw [hpLast, ← List.append_assoc]
    refine isReduced_append_of_head_ne ?_ FreeGroup.isReduced_toWord fun b hb hc ↦ by
      rw [hhead_w, List.head?_cons, Option.mem_some_iff] at hb; subst hb; simp at hc
    simpa [hpLast, List.append_assoc] using h1
  have hmk : w⁻¹ * FreeGroup.mk mid * w =
      FreeGroup.mk (FreeGroup.toWord w⁻¹ ++ mid ++ FreeGroup.toWord w) := by
    have hw1 := FreeGroup.mk_toWord (x := w⁻¹); have hw2 := FreeGroup.mk_toWord (x := w)
    nth_rw 1 [← hw1]; nth_rw 2 [← hw2]; rw [FreeGroup.mul_mk, FreeGroup.mul_mk]
  rw [hmk, FreeGroup.toWord_mk, h2.reduce_eq]

private lemma cw_tail_pos {x : EndF2} (hadm_x : IsAdmissibleEnd x)
    (hmin_x : IsMinimalInDoubleCoset x) {w : F2} (hw_conj : x commUV = w⁻¹ * commUV * w)
    {i₀ : Fin 2} {tl lw : List (Fin 2 × Bool)} {a : Fin 2 × Bool}
    (hhead_w : FreeGroup.toWord w = (i₀, true) :: tl) (ha : FreeGroup.toWord w = lw ++ [a]) :
    ∃ (ka : AutF2) (w' : F2), ka ∈ nielsenSubgroupH ∧ endSize (ka.toMonoidHom.comp x) = endSize x ∧
      (ka.toMonoidHom.comp x) commUV = w'⁻¹ * commUV * w' ∧ wordLen w' < wordLen w := by
  let commInvIdx : Fin 4 → Fin 2 := ![1, 0, 1, 0]
  let commInvSgn : Fin 4 → Bool := ![false, false, true, true]
  have hred_inv : IsReducedWordSeq commInvIdx commInvSgn := by
    rw [isReducedWordSeq_def]; intro k; fin_cases k <;> decide
  have hword_inv : wordOfSeq commInvIdx commInvSgn = commUV⁻¹ := by
    simp [wordOfSeq_def, commInvIdx, commInvSgn, signedGen_def, commUV_def, genU_def, genV_def,
      mul_inv_rev, mul_assoc]
  have hlast (j₀ j₁ : Fin 2) {idx' : Fin 4 → Fin 2} {sgn' : Fin 4 → Bool}
      (hred_s : IsReducedWordSeq idx' sgn')
      (hwor : wordOfSeq idx' sgn' = commUV ∨ wordOfSeq idx' sgn' = commUV⁻¹)
      (hh_m : (FreeGroup.toWord (wordOfSeq idx' sgn')).head? = some (j₀, false))
      (hl_m : (FreeGroup.toWord (wordOfSeq idx' sgn')).getLast? = some (j₁, true)) :
      ∃ lX, FreeGroup.toWord (x (signedGen (idx' 3) (sgn' 3))) = lX ++ [a] := by
    obtain ⟨sd⟩ := exists_substDecomp x idx' sgn'
    obtain ⟨hne_C, hprod_eq, _⟩ := appendixB_main_lemma hadm_x hmin_x hred_s sd
    have hx_w : FreeGroup.toWord (x (wordOfSeq idx' sgn')) =
        FreeGroup.toWord w⁻¹ ++ FreeGroup.toWord (wordOfSeq idx' sgn') ++ FreeGroup.toWord w := by
      rw [show x (wordOfSeq idx' sgn') = w⁻¹ * wordOfSeq idx' sgn' * w by
        rcases hwor with h1 | h2
        · rw [h1]; exact hw_conj
        · rw [h2, map_inv, hw_conj, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]]
      simpa [FreeGroup.mk_toWord] using
        tw_conj_head_pos hhead_w FreeGroup.isReduced_toWord hh_m hl_m
    obtain ⟨lC3, cLast, hcLast⟩ := exists_toWord_eq_append_singleton (hne_C 3)
    have hrev := congrArg List.reverse (hx_w.symm.trans (hprod_eq ▸ toWord_ofFn_C_prod sd hne_C))
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl, List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil, ha, hcLast, List.reverse_append,
      List.reverse_singleton, List.cons_append, List.cons.injEq] at hrev
    obtain rfl : cLast = a := hrev.1.symm
    have h3_eq := sd.eq_spec 3; have h3_red := sd.red_spec 3
    simp only [leftD_def, rightD_def, show (3 : Fin 4).1 = 3 from rfl, Nat.zero_lt_succ,
      lt_self_iff_false, Nat.reduceSub, ↓reduceDIte, mul_one, wordLen_one, add_zero]
      at h3_eq h3_red
    have hr_3 : IsReducedProduct (sd.D ⟨2, by omega⟩)⁻¹ (sd.C 3) := by
      rw [isReducedProduct_iff_wordLen, ← h3_eq, wordLen_inv]; exact h3_red
    exact ⟨FreeGroup.toWord (sd.D ⟨2, by omega⟩)⁻¹ ++ lC3,
      by rw [isReducedProduct_def] at hr_3; rw [h3_eq, hr_3, hcLast, List.append_assoc]⟩
  have hU_suff := hlast 1 0 hred_inv (Or.inr hword_inv)
    (by rw [hword_inv, FreeGroup.toWord_inv, toWord_commUV]; decide)
    (by rw [hword_inv, FreeGroup.toWord_inv, toWord_commUV]; decide)
  have hV_suff := hlast 0 1 comm_isReducedWordSeq (Or.inl comm_wordOfSeq)
    (by rw [comm_wordOfSeq, toWord_commUV]; decide)
    (by rw [comm_wordOfSeq, toWord_commUV]; decide)
  simp only [commInvIdx, commInvSgn, commIdx, commSgn, Matrix.cons_val_three, Matrix.tail_cons,
    Matrix.head_cons, signedGen_zero_true, signedGen_one_true] at hU_suff hV_suff
  have := wordLen_conj_mk_singleton_le hU_suff
  have := wordLen_conj_mk_singleton_le hV_suff
  have hle2 :=
    (isMinimalInDoubleCoset_def x).mp hmin_x (MulAut.conj (FreeGroup.mk [a])) (inner_mem_H _)
      1 nielsenSubgroupH.one_mem
  have hred_lw : FreeGroup.IsReduced lw :=
    (ha ▸ FreeGroup.isReduced_toWord).infix ⟨[], [a], by simp⟩
  refine ⟨MulAut.conj (FreeGroup.mk [a]), FreeGroup.mk lw, inner_mem_H _,
    by simp only [endSize_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulAut.one_apply, MulAut.conj_apply] at hle2 ⊢; omega, ?_,
    by simp [wordLen_def, ha, FreeGroup.toWord_mk, hred_lw.reduce_eq]⟩
  change FreeGroup.mk [a] * (x commUV) * (FreeGroup.mk [a])⁻¹ = (FreeGroup.mk lw)⁻¹ * commUV * _
  rw [hw_conj, show w = FreeGroup.mk lw * FreeGroup.mk [a] by
    rw [← FreeGroup.mk_toWord (x := w), ha, FreeGroup.mul_mk]]; group

private lemma cw_commUV_id {x : EndF2} (hadm_x : IsAdmissibleEnd x)
    (hmin_x : IsMinimalInDoubleCoset x) (hx_comm : x commUV = commUV) :
    x = MonoidHom.id _ := by
  obtain ⟨sd⟩ := exists_substDecomp x commIdx commSgn
  obtain ⟨hne_C, hprod_eq, hlen_eq⟩ := appendixB_main_lemma hadm_x hmin_x comm_isReducedWordSeq sd
  rw [comm_wordOfSeq, hx_comm] at hprod_eq hlen_eq
  rw [wordLen_commUV, Fin.sum_univ_four] at hlen_eq
  have hlen_q : ∀ q : Fin 4, (FreeGroup.toWord (sd.C q)).length = 1 := fun q ↦ by
    rw [← wordLen_def]
    have := wordLen_pos_iff.mpr (hne_C 0); have := wordLen_pos_iff.mpr (hne_C 1)
    have := wordLen_pos_iff.mpr (hne_C 2); have := wordLen_pos_iff.mpr (hne_C 3)
    fin_cases q <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  let hL := fun q ↦ List.length_eq_one_iff.mp (hlen_q q)
  obtain ⟨c0, hc0⟩ := hL 0; obtain ⟨c1, hc1⟩ := hL 1
  obtain ⟨c2, hc2⟩ := hL 2; obtain ⟨c3, hc3⟩ := hL 3
  have hprod_w : [(0, false), (1, false), (0, true), (1, true)] = [c0, c1, c2, c3] := by
    have hp := toWord_commUV.symm.trans (hprod_eq ▸ toWord_ofFn_C_prod sd hne_C)
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl, hc0, hc1, hc2, hc3, List.map_cons,
      List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.singleton_append] at hp
    exact hp
  simp only [List.cons.injEq] at hprod_w; obtain ⟨rfl, rfl, rfl, rfl, _⟩ := hprod_w
  have hC_eq (q : Fin 4) (y : F2) (h : FreeGroup.toWord (sd.C q) = FreeGroup.toWord y) :=
      (@FreeGroup.toWord_inj (Fin 2) _).mp h
  have heq0 := sd.eq_spec 0; have heq1 := sd.eq_spec 1
  have heq2 := sd.eq_spec 2; have heq3 := sd.eq_spec 3
  have hred0 := sd.red_spec 0; have hred1 := sd.red_spec 1
  have hred2 := sd.red_spec 2; have hred3 := sd.red_spec 3
  simp only [leftD_def, rightD_def, commIdx, commSgn, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
    signedGen_zero_false, signedGen_one_false, signedGen_zero_true, signedGen_one_true,
    hC_eq 0 genU⁻¹ (by rw [hc0, genU_def]; decide),
    hC_eq 1 genV⁻¹ (by rw [hc1, genV_def]; decide),
    hC_eq 2 genU (by rw [hc2, genU_def]; decide),
    hC_eq 3 genV (by rw [hc3, genV_def]; decide),
    map_inv, wordLen_inv, wordLen_genU, wordLen_genV, wordLen_one, Fin.val_zero, Fin.val_one,
    Fin.val_two, show (3 : Fin 4).1 = 3 from rfl, lt_self_iff_false, Nat.zero_lt_succ,
    Nat.reduceLT, ↓reduceDIte, inv_one, one_mul, mul_one, zero_add, add_zero, Nat.sub_self,
    Nat.reduceSub] at heq0 heq1 heq2 heq3 hred0 hred1 hred2 hred3
  have hD1 : sd.D ⟨1, by omega⟩ = 1 := wordLen_eq_zero_iff.mp (by omega)
  rw [hD1, wordLen_one] at hred1 hred2
  rw [hD1, mul_one] at heq1; rw [hD1, inv_one, one_mul] at heq2
  have hD0 : sd.D ⟨0, by omega⟩ = 1 := by
    by_contra hne
    obtain ⟨lw0, last0, hlast0⟩ := exists_toWord_eq_append_singleton hne
    have hxU1 : x genU = (sd.D ⟨0, by omega⟩)⁻¹ * genU := by
      have h := congrArg Inv.inv heq0; simpa [mul_inv_rev] using h
    have hrU1 : IsReducedProduct (sd.D ⟨0, by omega⟩)⁻¹ genU := by
      rw [isReducedProduct_iff_wordLen, ← hxU1, wordLen_inv, wordLen_genU]; omega
    have hrU2 : IsReducedProduct genU (sd.D ⟨2, by omega⟩) := by
      rw [isReducedProduct_iff_wordLen, ← heq2, wordLen_genU]; omega
    have htwU : (FreeGroup.toWord (sd.D ⟨0, by omega⟩)⁻¹ ++ FreeGroup.toWord genU).head? =
        (FreeGroup.toWord genU ++ FreeGroup.toWord (sd.D ⟨2, by omega⟩)).head? := by
      rw [← (isReducedProduct_def _ _).mp hrU1, ← hxU1, heq2, (isReducedProduct_def _ _).mp hrU2]
    rw [FreeGroup.toWord_inv, hlast0, FreeGroup.invRev_append,
      show FreeGroup.invRev [last0] = [(last0.1, !last0.2)] from rfl,
      List.singleton_append, List.cons_append, List.head?_cons, genU_def, FreeGroup.toWord_of,
      List.singleton_append, List.head?_cons, Option.some.injEq] at htwU
    have hlast0_eq : last0 = (0, false) := by
      rcases last0 with ⟨i, b⟩; cases b <;> simp_all
    have hxV1 : x genV = genV * sd.D ⟨0, by omega⟩ := by
      have h := congrArg Inv.inv heq1; simpa [mul_inv_rev] using h
    have hrV1 : IsReducedProduct genV (sd.D ⟨0, by omega⟩) := by
      rw [isReducedProduct_iff_wordLen, ← hxV1, wordLen_genV]; omega
    have hrV2 : IsReducedProduct (sd.D ⟨2, by omega⟩)⁻¹ genV := by
      rw [isReducedProduct_iff_wordLen, ← heq3, wordLen_inv, wordLen_genV]; omega
    have htwV := congrArg List.reverse
      (((isReducedProduct_def _ _).mp hrV1).symm.trans
        ((congrArg FreeGroup.toWord (hxV1.symm.trans heq3)).trans
          ((isReducedProduct_def _ _).mp hrV2)))
    rw [Fin.zero_eta] at hlast0
    simp [hlast0, hlast0_eq, genV_def] at htwV
  rw [hD0] at heq0 heq1; simp only [inv_one, one_mul, mul_one] at heq0 heq1
  exact freeGroup2_hom_ext (inv_injective (by simpa using heq0))
    (inv_injective (by simpa using heq1))

/-- **Nielsen's Theorem (1917), part (iv)** (Appendix B): an endomorphism `f : F₂ →* F₂` belongs to
`Aut⁺(F₂)` if and only if it preserves `[u, v]` up to conjugacy (`PreservesCommConj f`). -/
theorem mem_autPlusF2_range_iff_preservesCommConj (f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) :
    (∃ φ ∈ AutPlusF2, φ.toMonoidHom = f) ↔ PreservesCommConj f := by
  refine ⟨fun ⟨φ, hφ, h⟩ ↦ h ▸ preservesCommConj_of_mem_nielsenSubgroupH
    (autPlusF2_eq_nielsenSubgroupH ▸ hφ), fun hcw ↦ ?_⟩
  obtain ⟨k0, hk0, h0, hh0, hmin⟩ := exists_minimalInDoubleCoset f
  obtain ⟨w0, hw0⟩ := (preservesCommConj_doubleCoset hk0 hh0).mpr hcw
  obtain ⟨m, ⟨k, hk, h, hh, hsize_eq, w, hw_conj, _⟩, hm_min⟩ := wellFounded_lt.has_min
    { m | ∃ k ∈ nielsenSubgroupH, ∃ h ∈ nielsenSubgroupH,
      endSize (k.toMonoidHom.comp (f.comp h.toMonoidHom)) =
        endSize (k0.toMonoidHom.comp (f.comp h0.toMonoidHom)) ∧
      ∃ w : F2,
        (k.toMonoidHom.comp (f.comp h.toMonoidHom)) commUV = w⁻¹ * commUV * w ∧ wordLen w = m }
    ⟨wordLen w0, k0, hk0, h0, hh0, rfl, w0,
      by rw [commUV_def] at *; simpa only [map_mul, map_inv] using hw0, rfl⟩
  let x := k.toMonoidHom.comp (f.comp h.toMonoidHom)
  have hmin_x : IsMinimalInDoubleCoset x := isMinimalInDoubleCoset_of_eq_endSize hmin
    (nielsenSubgroupH.mul_mem hk (nielsenSubgroupH.inv_mem hk0))
    (nielsenSubgroupH.mul_mem (nielsenSubgroupH.inv_mem hh0) hh)
    (MonoidHom.ext fun z ↦ by simp [x]) hsize_eq
  have hadm_x := (isAdmissibleEnd_doubleCoset hk hh).mpr
    ((isAdmissibleEnd_def f).mpr ⟨isDirectEnd_of_preservesCommConj hcw, Or.inr hcw⟩)
  have hw_one : w = 1 := by
    cases hw_l : FreeGroup.toWord w with
    | nil => exact FreeGroup.toWord_eq_nil_iff.mp hw_l
    | cons hd tl =>
      obtain ⟨lw, a, ha⟩ := exists_toWord_eq_append_singleton (w := w) fun h1 ↦ by
        rw [h1, FreeGroup.toWord_one] at hw_l; cases hw_l
      rcases hd with ⟨_, _ | _⟩
      · obtain ⟨ki, w', hki, hs, hc, _⟩ := cw_head_neg hw_conj hw_l
        exact absurd (hm_min _ ⟨ki * k, nielsenSubgroupH.mul_mem hki hk, h, hh,
          hs.trans hsize_eq, w', hc, rfl⟩) (by omega)
      · obtain ⟨ka, w', hka, hs, hc, _⟩ := cw_tail_pos hadm_x hmin_x hw_conj hw_l ha
        exact absurd (hm_min _ ⟨ka * k, nielsenSubgroupH.mul_mem hka hk, h, hh,
          hs.trans hsize_eq, w', hc, rfl⟩) (by omega)
  rw [hw_one, inv_one, one_mul, mul_one] at hw_conj
  have hx_id := cw_commUV_id hadm_x hmin_x hw_conj
  exact ⟨k⁻¹ * h⁻¹, autPlusF2_eq_nielsenSubgroupH ▸
    nielsenSubgroupH.mul_mem (nielsenSubgroupH.inv_mem hk) (nielsenSubgroupH.inv_mem hh),
    MonoidHom.ext fun z ↦ by
      have hz := DFunLike.congr_fun hx_id (h⁻¹ z)
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.inv_apply,
        MulEquiv.apply_symm_apply, MonoidHom.id_apply] at hz
      simpa [MulAut.mul_apply, MulAut.inv_apply] using congrArg k.symm hz.symm⟩

/-- **Appendix B Remark (4)**: an endomorphism `f : F₂ →* F₂` belongs to `Ψ(B₃)` if and only if
`[f(u), f(v)] = [u, v]` (`FixesComm f`). -/
theorem mem_braid3Range_iff_fixesComm (f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) :
    (∃ φ ∈ braid3ToAutF2.range, φ.toMonoidHom = f) ↔ FixesComm f := by
  refine ⟨fun ⟨φ, hφ, h⟩ ↦ h ▸ fixesComm_of_mem_braid3Range hφ, fun hc1 ↦ ?_⟩
  obtain ⟨φ, hφ_plus, rfl⟩ :=
    (mem_autPlusF2_range_iff_preservesCommConj f).mpr hc1.preservesCommConj
  obtain ⟨k, ⟨w, rfl⟩, ψ, hψ, rfl⟩ :=
    (mem_sup_iff_exists_mul braid3ToAutF2_range_le_normalizer_innerAut φ).mp
      (show φ ∈ nielsenSubgroupH by rwa [← autPlusF2_eq_nielsenSubgroupH])
  have hψ_comm : ψ commUV = commUV := by
    have h := fixesComm_of_mem_braid3Range hψ; rwa [fixesComm_def, comm_genUV_eq] at h
  have hcomm_w : Commute w commUV := by
    rw [fixesComm_def, comm_genUV_eq, MulEquiv.coe_toMonoidHom, MulAut.mul_apply,
      hψ_comm, MulAut.conj_apply] at hc1
    rw [commute_iff_eq]; nth_rw 2 [← hc1]; group
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp ((commute_commUV_iff_mem_zpowers w).mp hcomm_w)
  exact ⟨MulAut.conj w * ψ, braid3ToAutF2.range.mul_mem
    ⟨(fullTwist 3 ^ 2) ^ n, by rw [map_zpow, braid3ToAutF2_fullTwist_sq, ← map_zpow, hn]⟩ hψ, rfl⟩

/-- **Introduction Theorem**: `Int(F₂) ⊓ Ψ(B₃) = ⟨Ψ(s⁴)⟩ = ⟨φ_{[u, v]}⟩`,
`ker(ρ⁺ : Aut⁺(F₂) →* SL(2, ℤ)) = Int(F₂)`, `Aut⁺(F₂) = Int(F₂) ⊔ Ψ(B₃)`, and `ρ⁺` is
surjective. -/
theorem introduction_nielsen_theorem :
    MulAut.innerAut (FreeGroup (Fin 2)) ⊓ braid3ToAutF2.range =
        Subgroup.zpowers (MulAut.conj commUV) ∧
      MulAut.conj commUV = braid3ToAutF2 (fullTwist 3 ^ 2) ∧
      autPlusToSL2Z.ker = (MulAut.innerAut (FreeGroup (Fin 2))).subgroupOf AutPlusF2 ∧
      AutPlusF2 = MulAut.innerAut (FreeGroup (Fin 2)) ⊔ braid3ToAutF2.range ∧
      Function.Surjective autPlusToSL2Z :=
  ⟨innerAut_inf_braid3ToAutF2_range, braid3ToAutF2_fullTwist_sq.symm, ker_autPlusToSL2Z_eq_innerAut,
   autPlusF2_eq_nielsenSubgroupH, autPlusToSL2Z_surjective⟩

end NielsensTheorem

end Papers.arxiv_2506_19371
