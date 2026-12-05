module

/- Source paper attribution (adapted work):
   Adapted from: Mustafa Topkara and A. Muhammed Uludağ,
   "Equivariant Modular Functions and Quantizations of Continued Fractions",
   arXiv:2509.06036 (v1), https://arxiv.org/abs/2509.06036.
   Copyright (c) 2025 Mustafa Topkara and A. Muhammed Uludağ, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the preprint; no endorsement by the original
   authors is implied.
-/

public import Papers.arxiv_2509_06036.QuantizationRepresentations
public import Papers.arxiv_2509_06036.QuantizationSpecializations
public import Papers.arxiv_2509_06036.RepresentationClassification

import Mathlib.Algebra.Polynomial.Roots
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CenterFinTwo

/-!
# Specializations of Quantization Representations

Formalization of the Section 2 remark on `PGL(2, ℤ)` extension obstructions at `q = ω^{±1}`,
Proposition 2.2 (`q = 1` conjugacies), and Section 4 (`arXiv:2509.06036v1`, lines 646–649,
869–885, 1157–1204): specialized image subgroups, surjective specialization homomorphisms,
`r = 1` identifications and conjugacies, and injectivity for transcendental parameters
(Proposition 4.1).

## Main declarations

* `ModularGroup.sq_sub_add_one_ne_zero_iff`,
  `ModularGroup.neg_sixthRootOmega_sq_sub_add_one_ne_zero`,
  `ModularGroup.not_exists_pgl2z_involutions_mgoSpec`,
  `ModularGroup.not_exists_pgl2z_involutions_conjSpecPlus`,
  `ModularGroup.not_exists_pgl2z_involutions_conjSpecMinus`: sharp `PGL(2, ℤ)` extension criterion
  and obstruction at `q = ω` and `q = ω⁻¹` (Section 2 Remark, lines 646–649).
* `ModularGroup.mgoSpecPSLImage`, `ModularGroup.mgoSpecPGLImage`,
  `ModularGroup.conjSpecPSLPlusImage`, `ModularGroup.conjSpecPSLMinusImage`,
  `ModularGroup.conjSpecPGLPlusImage`, `ModularGroup.conjSpecPGLMinusImage`,
  `ModularGroup.mgoPSLSpecHom`, `ModularGroup.mgoPGLSpecHom`,
  `ModularGroup.conjPSLPlusSpecHom`, `ModularGroup.conjPSLMinusSpecHom`,
  `ModularGroup.conjPGLPlusSpecHom`, `ModularGroup.conjPGLMinusSpecHom`, and `r = 1` `MulEquiv`
  identifications (`lines 1158–1190`).
* `ModularGroup.mgoSpecPGLRep_injective_of_transcendental`,
  `ModularGroup.conjSpecPGLRepPlus_injective_of_transcendental`,
  `ModularGroup.conjSpecPGLRepMinus_injective_of_transcendental`, and specialization `MulEquiv`s
  for transcendental `r` (Proposition 4.1, lines 1191–1204).

## Source correspondence

* `arXiv:2509.06036v1`, Section 2 (Remark, lines 646–649) and Proposition 2.2 (lines 869–885).
* `arXiv:2509.06036v1`, Section 4 (lines 1157–1204) and Proposition 4.1.
-/

public section

open OnePoint
open Matrix.ProjectiveSpecialLinearGroup (toPGL toPGL_injective)
open scoped MatrixGroups

namespace Papers.arxiv_2509_06036

open Papers.arxiv_2509_06036.Matrix.ProjGenLinGroup (mkFinTwo mkFinTwo_def mkFinTwo_mul
  mkFinTwo_inv mkFinTwo_eq_mkFinTwo_iff mkFinTwo_smul_coe mkFinTwo_smul_infty mk_sq_eq_one_iff)
open ModularGroup.QuantAux

namespace ModularGroup

private noncomputable def mulEquivRange {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Injective f) : G ≃* f.range :=
  MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩

/-! ### 1. Sharp `PGL(2, ℤ)` extension criterion at `q = r` (Section 2 Remark) -/

/-- The non-degeneracy condition `r ^ 2 - r + 1 ≠ 0` holds iff `r ≠ ω` and `r ≠ ω⁻¹`
(`arXiv:2509.06036v1`, Section 2 Remark, lines 647–648). -/
theorem sq_sub_add_one_ne_zero_iff {r : ℂ} :
    r ^ 2 - r + 1 ≠ 0 ↔ r ≠ Complex.sixthRootOmega ∧ r ≠ Complex.sixthRootOmega⁻¹ := by
  rw [ne_eq, Complex.sq_sub_add_one_eq_zero_iff, not_or]

/-- At `r = -ω`, the cyclotomic polynomial `r ^ 2 - r + 1` evaluates to `2 ω ≠ 0` (clarifying
`q = ±ω` vs `q = ω^{±1}` in `arXiv:2509.06036v1`, line 648). -/
theorem neg_sixthRootOmega_sq_sub_add_one_ne_zero :
    (-Complex.sixthRootOmega) ^ 2 - (-Complex.sixthRootOmega) + 1 ≠ 0 := by
  have h : (-Complex.sixthRootOmega) ^ 2 - (-Complex.sixthRootOmega) + 1 =
      2 * Complex.sixthRootOmega := by
    linear_combination Complex.sixthRootOmega_sq_sub_add_one
  rw [h]
  exact mul_ne_zero (by norm_num) Complex.sixthRootOmega_ne_zero

/-- At `r = -ω⁻¹`, the cyclotomic polynomial `r ^ 2 - r + 1` evaluates to `2 ω⁻¹ ≠ 0`. -/
theorem neg_sixthRootOmega_inv_sq_sub_add_one_ne_zero :
    (-Complex.sixthRootOmega⁻¹) ^ 2 - (-Complex.sixthRootOmega⁻¹) + 1 ≠ 0 := by
  have h : (-Complex.sixthRootOmega⁻¹) ^ 2 - (-Complex.sixthRootOmega⁻¹) + 1 =
      2 * Complex.sixthRootOmega⁻¹ := by
    linear_combination Complex.sixthRootOmega_inv_sq_sub_add_one
  rw [h]
  exact mul_ne_zero (by norm_num) (inv_ne_zero Complex.sixthRootOmega_ne_zero)

private lemma mkFinTwo_sq_eq_one_iff {F : Type*} [Field F] {a b c d : F}
    (h : IsUnit (a * d - b * c)) :
    mkFinTwo a b c d h ^ 2 = 1 ↔ mkFinTwo a b c d h = 1 ∨ a + d = 0 := by
  rw [mkFinTwo_def, mk_sq_eq_one_iff]
  simp [Matrix.trace_fin_two]

private lemma specT_sq_ne_one_of_cyc {r : ℂ} (hr : r ≠ 0) (h0 : r ^ 2 - r + 1 = 0) :
    specT r hr ^ 2 ≠ 1 := by
  intro h1
  rw [specT_def, sq, mkFinTwo_mul, mkFinTwo_def,
    _root_.Matrix.ProjGenLinGroup.mk_eq_one,
    _root_.Matrix.GeneralLinearGroup.mem_center_iff_entries] at h1
  have hr1 : r = -1 := eq_neg_of_add_eq_zero_left (by simpa using h1.1)
  rw [hr1] at h0
  norm_num at h0

private lemma specT_mul_inv_ne_one_of_trace_zero {r a b c d : ℂ} (hr : r ≠ 0)
    (h0 : r ^ 2 - r + 1 = 0) (had : a + d = 0) (hdet : IsUnit (a * d - b * c)) :
    specT r hr * mkFinTwo a b c d hdet ≠ 1 := by
  intro heq
  have hv : mkFinTwo a b c d hdet = (specT r hr)⁻¹ := eq_inv_of_mul_eq_one_right heq
  rw [specT_def, mkFinTwo_inv, mkFinTwo_eq_mkFinTwo_iff] at hv
  obtain ⟨u, ha, _, _, hd⟩ := hv
  have hr1_sum : 1 + r = 0 := by
    calc
      1 + r = a * (u : ℂ) + d * (u : ℂ) := by rw [ha, hd]
      _ = (a + d) * (u : ℂ) := (add_mul a d (u : ℂ)).symm
      _ = 0 := by rw [had, zero_mul]
  have hr1 : r = -1 := eq_neg_of_add_eq_zero_right hr1_sum
  rw [hr1] at h0
  norm_num at h0

/-- Sharp `PGL(2, ℤ)` extension obstruction for `Ψ_r` when `r ^ 2 - r + 1 = 0` (`r = ω` or
`r = ω⁻¹`): no involution `v : PGL(2, ℂ)` satisfies `(T_r v)^2 = (S_r v)^2 = 1`. -/
theorem not_exists_pgl2z_involutions_mgoSpec {r : ℂ} (hr : r ≠ 0) (h0 : r ^ 2 - r + 1 = 0) :
    ¬ ∃ v : PGL(2, ℂ), v ^ 2 = 1 ∧ (specT r hr * v) ^ 2 = 1 ∧ (specS r hr * v) ^ 2 = 1 := by
  rintro ⟨v, hv, htv, hsv⟩
  induction v using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  rw [Matrix.ProjGenLinGroup.mk_eq_mkFinTwo A] at hv htv hsv
  set a : ℂ := A 0 0
  set b : ℂ := A 0 1
  set c : ℂ := A 1 0
  set d : ℂ := A 1 1
  have hdet : IsUnit (a * d - b * c) := by
    simpa [a, b, c, d, Matrix.det_fin_two] using A.det.isUnit
  have had : a + d = 0 := by
    rcases (mkFinTwo_sq_eq_one_iff hdet).mp hv with hv1 | htr
    · rw [hv1, mul_one] at htv
      exact absurd htv (specT_sq_ne_one_of_cyc hr h0)
    · exact htr
  have htv_tr : (r * a + c) + d = 0 := by
    have htv' := htv
    rw [specT_def, mkFinTwo_mul] at htv'
    rcases (mkFinTwo_sq_eq_one_iff (h := _)).mp htv' with h1 | htr
    · have h1' : specT r hr * mkFinTwo a b c d hdet = 1 := by
        rw [specT_def, mkFinTwo_mul]; exact h1
      exact absurd h1' (specT_mul_inv_ne_one_of_trace_zero hr h0 had hdet)
    · simpa using htr
  have hc : c = (1 - r) * a := by linear_combination htv_tr - had
  have hsv_tr : (-c) + (r * b) = 0 := by
    have hsv' := hsv
    rw [specS_def, mkFinTwo_mul] at hsv'
    rcases (mkFinTwo_sq_eq_one_iff (h := _)).mp hsv' with h1 | htr
    · have h1' : specS r hr * mkFinTwo a b c d hdet = 1 := by
        rw [specS_def, mkFinTwo_mul]; exact h1
      have hvS : mkFinTwo a b c d hdet = specS r hr := by
        have hSinv : (specS r hr)⁻¹ = specS r hr :=
          inv_eq_of_mul_eq_one_right (by rw [← sq, specS_sq])
        rw [eq_inv_of_mul_eq_one_right h1', hSinv]
      rw [specS_def, mkFinTwo_eq_mkFinTwo_iff] at hvS
      obtain ⟨u, ha0, _, hc0, _⟩ := hvS
      have ha_zero : a = 0 := mul_right_cancel₀ u.ne_zero (by simpa using ha0)
      have hc_zero : c = 0 := by rw [hc, ha_zero, mul_zero]
      rw [hc_zero] at hc0
      simp only [zero_mul] at hc0
      exact absurd hc0.symm hr
    · simpa using htr
  have hsv_tr' : r * b - c = 0 := by linear_combination hsv_tr
  have hc_sub : c - (1 - r) * a = 0 := sub_eq_zero.mpr hc
  have hdet0 : a * d - b * c = 0 := by
    have hmul : r * (a * d - b * c) = 0 := by
      calc
        r * (a * d - b * c) = r * a * (a + d) - (r * b - c) * c - a ^ 2 * (r ^ 2 - r + 1) +
            (r * a - a - c) * (c - (1 - r) * a) := by ring
        _ = 0 := by rw [had, hsv_tr', h0, hc_sub]; ring
    exact (mul_eq_zero.mp hmul).resolve_left hr
  exact hdet.ne_zero hdet0

private lemma not_exists_pgl2z_involutions_conjSpecAux {r : ℂ} (hr : r ≠ 0)
    (h0 : r ^ 2 - r + 1 = 0) :
    ¬ ∃ v : PGL(2, ℂ), v ^ 2 = 1 ∧ (specT r hr * v) ^ 2 = 1 ∧
      (conjSAux r r hr h0 * v) ^ 2 = 1 := by
  rintro ⟨v, hv, htv, hsv⟩
  induction v using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  rw [Matrix.ProjGenLinGroup.mk_eq_mkFinTwo A] at hv htv hsv
  set a : ℂ := A 0 0
  set b : ℂ := A 0 1
  set c : ℂ := A 1 0
  set d : ℂ := A 1 1
  have hdet : IsUnit (a * d - b * c) := by
    simpa [a, b, c, d, Matrix.det_fin_two] using A.det.isUnit
  have had : a + d = 0 := by
    rcases (mkFinTwo_sq_eq_one_iff hdet).mp hv with hv1 | htr
    · rw [hv1, mul_one] at htv
      exact absurd htv (specT_sq_ne_one_of_cyc hr h0)
    · exact htr
  have htv_tr : (r * a + c) + d = 0 := by
    have htv' := htv
    rw [specT_def, mkFinTwo_mul] at htv'
    rcases (mkFinTwo_sq_eq_one_iff (h := _)).mp htv' with h1 | htr
    · have h1' : specT r hr * mkFinTwo a b c d hdet = 1 := by
        rw [specT_def, mkFinTwo_mul]; exact h1
      exact absurd h1' (specT_mul_inv_ne_one_of_trace_zero hr h0 had hdet)
    · simpa using htr
  have hc : c = (1 - r) * a := by linear_combination htv_tr - had
  have hsv_tr : (1 * a + r⁻¹ * c) + ((-r + r) * b + (-1) * d) = 0 := by
    have hsv' := hsv
    rw [conjSAux_def, mkFinTwo_mul] at hsv'
    rcases (mkFinTwo_sq_eq_one_iff (h := _)).mp hsv' with h1 | htr
    · have h1' : conjSAux r r hr h0 * mkFinTwo a b c d hdet = 1 := by
        rw [conjSAux_def, mkFinTwo_mul]; exact h1
      have hvS : mkFinTwo a b c d hdet = conjSAux r r hr h0 := by
        have hSinv : (conjSAux r r hr h0)⁻¹ = conjSAux r r hr h0 :=
          inv_eq_of_mul_eq_one_right (by rw [← sq, conjSAux_sq])
        rw [eq_inv_of_mul_eq_one_right h1', hSinv]
      rw [conjSAux_def, mkFinTwo_eq_mkFinTwo_iff] at hvS
      obtain ⟨u, ha1, _, hc1, _⟩ := hvS
      have hc0 : c = 0 := (mul_eq_zero.mp (by simpa using hc1)).resolve_right u.ne_zero
      have ha0 : a ≠ 0 := fun h ↦ by
        rw [h, zero_mul] at ha1
        exact zero_ne_one ha1
      have hr1 : r = 1 := by
        have hdiff : (1 - r) * a = 0 := by rw [← hc, hc0]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right ha0) |>.symm
      rw [hr1] at h0
      norm_num at h0
    · exact htr
  have hr1_ne : r + 1 ≠ 0 := fun h ↦ by
    have hr1 : r = -1 := eq_neg_of_add_eq_zero_left h
    rw [hr1] at h0
    norm_num at h0
  have ha0 : a = 0 := by
    have hscaled : r * ((1 * a + r⁻¹ * c) + ((-r + r) * b + (-1) * d)) = 0 := by
      rw [hsv_tr, mul_zero]
    have hrinv : r * r⁻¹ = 1 := mul_inv_cancel₀ hr
    have hmul_a : (r + 1) * a = 0 := by
      calc
        (r + 1) * a = r * ((1 * a + r⁻¹ * c) + ((-r + r) * b + (-1) * d)) +
            r * (a + d) - (c - (1 - r) * a) - (r * r⁻¹ - 1) * c := by ring
        _ = 0 := by rw [hscaled, had, hc, hrinv]; ring
    exact (mul_eq_zero.mp hmul_a).resolve_left hr1_ne
  have hc0 : c = 0 := by rw [hc, ha0, mul_zero]
  have hd0 : d = 0 := by linear_combination had - ha0
  have hdet0 : a * d - b * c = 0 := by rw [ha0, hc0, hd0]; ring
  exact hdet.ne_zero hdet0

/-- Sharp `PGL(2, ℤ)` extension obstruction for `Ψ_r^+` at `r = ω` or `r = ω⁻¹`
(`arXiv:2509.06036v1`, Section 2 Remark, line 648). -/
theorem not_exists_pgl2z_involutions_conjSpecPlus {r : ℂ} (hr : r ≠ 0)
    (h0 : r ^ 2 - r + 1 = 0) :
    ¬ ∃ v : PGL(2, ℂ), v ^ 2 = 1 ∧ (specT r hr * v) ^ 2 = 1 ∧
      (specSPlus r hr * v) ^ 2 = 1 := by
  by_cases hrω : r = Complex.sixthRootOmega
  · subst hrω
    rw [specSPlus_def]
    exact not_exists_pgl2z_involutions_conjSpecAux hr Complex.sixthRootOmega_sq_sub_add_one
  · rintro ⟨v, hv, htv, hsv⟩
    have hT : MulAut.conj (specNPlus r hrω) (specT r hr) = specT r hr := by
      have h := DFunLike.congr_fun (conj_specNPlus_comp_conjSpecPSLRepPlus hr hrω) pslT
      simp only [MonoidHom.comp_apply, conjSpecPSLRepPlus_pslT, mgoSpecPSLRep_pslT] at h
      exact h
    have hS : MulAut.conj (specNPlus r hrω) (specSPlus r hr) = specS r hr := by
      have h := DFunLike.congr_fun (conj_specNPlus_comp_conjSpecPSLRepPlus hr hrω) pslS
      simp only [MonoidHom.comp_apply, conjSpecPSLRepPlus_pslS, mgoSpecPSLRep_pslS] at h
      exact h
    refine not_exists_pgl2z_involutions_mgoSpec hr h0 ⟨MulAut.conj (specNPlus r hrω) v, ?_, ?_, ?_⟩
    · rw [← map_pow, hv, map_one]
    · rw [← hT, ← map_mul, ← map_pow, htv, map_one]
    · rw [← hS, ← map_mul, ← map_pow, hsv, map_one]

/-- Sharp `PGL(2, ℤ)` extension obstruction for `Ψ_r^-` at `r = ω` or `r = ω⁻¹`
(`arXiv:2509.06036v1`, Section 2 Remark, line 648). -/
theorem not_exists_pgl2z_involutions_conjSpecMinus {r : ℂ} (hr : r ≠ 0)
    (h0 : r ^ 2 - r + 1 = 0) :
    ¬ ∃ v : PGL(2, ℂ), v ^ 2 = 1 ∧ (specT r hr * v) ^ 2 = 1 ∧
      (specSMinus r hr * v) ^ 2 = 1 := by
  by_cases hrωi : r = Complex.sixthRootOmega⁻¹
  · subst hrωi
    rw [specSMinus_def]
    exact not_exists_pgl2z_involutions_conjSpecAux hr Complex.sixthRootOmega_inv_sq_sub_add_one
  · rintro ⟨v, hv, htv, hsv⟩
    have hT : MulAut.conj (specNMinus r hrωi) (specT r hr) = specT r hr := by
      have h := DFunLike.congr_fun (conj_specNMinus_comp_conjSpecPSLRepMinus hr hrωi) pslT
      simp only [MonoidHom.comp_apply, conjSpecPSLRepMinus_pslT, mgoSpecPSLRep_pslT] at h
      exact h
    have hS : MulAut.conj (specNMinus r hrωi) (specSMinus r hr) = specS r hr := by
      have h := DFunLike.congr_fun (conj_specNMinus_comp_conjSpecPSLRepMinus hr hrωi) pslS
      simp only [MonoidHom.comp_apply, conjSpecPSLRepMinus_pslS, mgoSpecPSLRep_pslS] at h
      exact h
    refine not_exists_pgl2z_involutions_mgoSpec hr h0
      ⟨MulAut.conj (specNMinus r hrωi) v, ?_, ?_, ?_⟩
    · rw [← map_pow, hv, map_one]
    · rw [← hT, ← map_mul, ← map_pow, htv, map_one]
    · rw [← hS, ← map_mul, ← map_pow, hsv, map_one]

/-- `mgoSpecPSLRep r hr` does not extend to `PGL(2, ℤ)` when `r ^ 2 - r + 1 = 0`. -/
theorem not_exists_pgl2z_extension_mgoSpecPSLRep {r : ℂ} (hr : r ≠ 0) (h0 : r ^ 2 - r + 1 = 0) :
    ¬ ∃ φ : PGL(2, ℤ) →* PGL(2, ℂ), φ.comp toPGL = mgoSpecPSLRep r hr := by
  rintro ⟨φ, hφ⟩
  refine not_exists_pgl2z_involutions_mgoSpec hr h0 ⟨φ pglV, ?_⟩
  have hcond := (existsUnique_monoidHom_pgl2z_extending (mgoSpecPSLRep r hr) (φ pglV)).1.mp
    ⟨φ, hφ, rfl⟩
  simpa using hcond

/-- `conjSpecPSLRepPlus r hr` does not extend to `PGL(2, ℤ)` when `r = ω` or `r = ω⁻¹`. -/
theorem not_exists_pgl2z_extension_conjSpecPSLRepPlus {r : ℂ} (hr : r ≠ 0)
    (h0 : r ^ 2 - r + 1 = 0) :
    ¬ ∃ φ : PGL(2, ℤ) →* PGL(2, ℂ), φ.comp toPGL = conjSpecPSLRepPlus r hr := by
  rintro ⟨φ, hφ⟩
  refine not_exists_pgl2z_involutions_conjSpecPlus hr h0 ⟨φ pglV, ?_⟩
  have hcond := (existsUnique_monoidHom_pgl2z_extending (conjSpecPSLRepPlus r hr) (φ pglV)).1.mp
    ⟨φ, hφ, rfl⟩
  simpa using hcond

/-- `conjSpecPSLRepMinus r hr` does not extend to `PGL(2, ℤ)` when `r = ω` or `r = ω⁻¹`. -/
theorem not_exists_pgl2z_extension_conjSpecPSLRepMinus {r : ℂ} (hr : r ≠ 0)
    (h0 : r ^ 2 - r + 1 = 0) :
    ¬ ∃ φ : PGL(2, ℤ) →* PGL(2, ℂ), φ.comp toPGL = conjSpecPSLRepMinus r hr := by
  rintro ⟨φ, hφ⟩
  refine not_exists_pgl2z_involutions_conjSpecMinus hr h0 ⟨φ pglV, ?_⟩
  have hcond := (existsUnique_monoidHom_pgl2z_extending (conjSpecPSLRepMinus r hr) (φ pglV)).1.mp
    ⟨φ, hφ, rfl⟩
  simpa using hcond

/-! ### 2. Specialized image subgroups, specialization maps, and `r = 1` (Section 4) -/

/-- Specialized image subgroup `PSL₂(ℤ, q = r) := Ψ_r(PSL(2, ℤ)) ≤ PGL(2, ℂ)` (`r ≠ 0`). -/
noncomputable def mgoSpecPSLImage (r : ℂ) (hr : r ≠ 0) : Subgroup PGL(2, ℂ) :=
  (mgoSpecPSLRep r hr).range
/-- Explicit definition of `ModularGroup.mgoSpecPSLImage`. -/
theorem mgoSpecPSLImage_def (r : ℂ) (hr : r ≠ 0) :
    mgoSpecPSLImage r hr = (mgoSpecPSLRep r hr).range := by rfl

/-- Specialized image subgroup `PGL₂(ℤ, q = r) := Ψ_r(PGL(2, ℤ)) ≤ PGL(2, ℂ)`
(`r ≠ 0`, `r ^ 2 - r + 1 ≠ 0`). -/
noncomputable def mgoSpecPGLImage (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    Subgroup PGL(2, ℂ) :=
  (mgoSpecPGLRep r hr hcyc).range
/-- Explicit definition of `ModularGroup.mgoSpecPGLImage`. -/
theorem mgoSpecPGLImage_def (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    mgoSpecPGLImage r hr hcyc = (mgoSpecPGLRep r hr hcyc).range := by rfl

/-- Specialized image subgroup `PSL₂^+(ℤ, q = r) := Ψ_r^+(PSL(2, ℤ)) ≤ PGL(2, ℂ)` (`r ≠ 0`). -/
noncomputable def conjSpecPSLPlusImage (r : ℂ) (hr : r ≠ 0) : Subgroup PGL(2, ℂ) :=
  (conjSpecPSLRepPlus r hr).range
/-- Explicit definition of `ModularGroup.conjSpecPSLPlusImage`. -/
theorem conjSpecPSLPlusImage_def (r : ℂ) (hr : r ≠ 0) :
    conjSpecPSLPlusImage r hr = (conjSpecPSLRepPlus r hr).range := by rfl

/-- Specialized image subgroup `PSL₂^-(ℤ, q = r) := Ψ_r^-(PSL(2, ℤ)) ≤ PGL(2, ℂ)` (`r ≠ 0`). -/
noncomputable def conjSpecPSLMinusImage (r : ℂ) (hr : r ≠ 0) : Subgroup PGL(2, ℂ) :=
  (conjSpecPSLRepMinus r hr).range
/-- Explicit definition of `ModularGroup.conjSpecPSLMinusImage`. -/
theorem conjSpecPSLMinusImage_def (r : ℂ) (hr : r ≠ 0) :
    conjSpecPSLMinusImage r hr = (conjSpecPSLRepMinus r hr).range := by rfl

/-- Specialized image subgroup `PGL₂^+(ℤ, q = r) := Ψ_r^+(PGL(2, ℤ)) ≤ PGL(2, ℂ)`
(`r ≠ 0`, `r ^ 2 - r + 1 ≠ 0`). -/
noncomputable def conjSpecPGLPlusImage (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    Subgroup PGL(2, ℂ) :=
  (conjSpecPGLRepPlus r hr hcyc).range
/-- Explicit definition of `ModularGroup.conjSpecPGLPlusImage`. -/
theorem conjSpecPGLPlusImage_def (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    conjSpecPGLPlusImage r hr hcyc = (conjSpecPGLRepPlus r hr hcyc).range := by rfl

/-- Specialized image subgroup `PGL₂^-(ℤ, q = r) := Ψ_r^-(PGL(2, ℤ)) ≤ PGL(2, ℂ)`
(`r ≠ 0`, `r ^ 2 - r + 1 ≠ 0`). -/
noncomputable def conjSpecPGLMinusImage (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    Subgroup PGL(2, ℂ) :=
  (conjSpecPGLRepMinus r hr hcyc).range
/-- Explicit definition of `ModularGroup.conjSpecPGLMinusImage`. -/
theorem conjSpecPGLMinusImage_def (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    conjSpecPGLMinusImage r hr hcyc = (conjSpecPGLRepMinus r hr hcyc).range := by rfl

/-- `mgoSpecPSLImage r hr` is generated by `{specS r hr, specT r hr}`. -/
theorem mgoSpecPSLImage_eq_closure (r : ℂ) (hr : r ≠ 0) :
    mgoSpecPSLImage r hr = Subgroup.closure ({specS r hr, specT r hr} : Set PGL(2, ℂ)) := by
  rw [mgoSpecPSLImage_def, MonoidHom.range_eq_map, ← TauCeti.ModularGroup.closure_coe_S_coe_T,
    MonoidHom.map_closure, Set.image_pair, ← pslS_def, ← pslT_def, mgoSpecPSLRep_pslS,
    mgoSpecPSLRep_pslT]

/-- Surjective specialization homomorphism `Ψ_r : PSL₂(ℤ, q) →* PSL₂(ℤ, q = r)` sending
`mgoPSLRep g ↦ mgoSpecPSLRep r hr g`. -/
noncomputable def mgoPSLSpecHom (r : ℂ) (hr : r ≠ 0) :
    mgoPSLImage →* mgoSpecPSLImage r hr :=
  (mgoSpecPSLRep r hr).rangeRestrict.comp
    ((MulEquiv.subgroupCongr mgoPSLImage_def).trans
      (mulEquivRange mgoPSLRep mgoPSLRep_injective).symm).toMonoidHom

@[simp] theorem mgoPSLSpecHom_apply (r : ℂ) (hr : r ≠ 0) (g : PSL(2, ℤ)) :
    (mgoPSLSpecHom r hr ⟨mgoPSLRep g, mgoPSLImage_def ▸ ⟨g, rfl⟩⟩ : PGL(2, ℂ)) =
      mgoSpecPSLRep r hr g := by
  change mgoSpecPSLRep r hr
      ((mulEquivRange mgoPSLRep mgoPSLRep_injective).symm
        (mulEquivRange mgoPSLRep mgoPSLRep_injective g)) =
    mgoSpecPSLRep r hr g
  rw [MulEquiv.symm_apply_apply]

/-- `mgoPSLSpecHom r hr` is surjective (`arXiv:2509.06036v1`, line 1169). -/
theorem mgoPSLSpecHom_surjective (r : ℂ) (hr : r ≠ 0) :
    Function.Surjective (mgoPSLSpecHom r hr) := by
  rintro ⟨_, g, rfl⟩
  exact ⟨⟨mgoPSLRep g, mgoPSLImage_def ▸ ⟨g, rfl⟩⟩,
    Subtype.ext (mgoPSLSpecHom_apply r hr g)⟩

/-- Surjective specialization homomorphism `Ψ_r : PGL₂(ℤ, q) →* PGL₂(ℤ, q = r)` sending
`mgoPGLRep g ↦ mgoSpecPGLRep r hr hcyc g`. -/
noncomputable def mgoPGLSpecHom (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    mgoPGLImage →* mgoSpecPGLImage r hr hcyc :=
  (mgoSpecPGLRep r hr hcyc).rangeRestrict.comp
    ((MulEquiv.subgroupCongr mgoPGLImage_def).trans
      (mulEquivRange mgoPGLRep mgoPGLRep_injective).symm).toMonoidHom

@[simp] theorem mgoPGLSpecHom_apply (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0)
    (g : PGL(2, ℤ)) :
    (mgoPGLSpecHom r hr hcyc ⟨mgoPGLRep g, mgoPGLImage_def ▸ ⟨g, rfl⟩⟩ : PGL(2, ℂ)) =
      mgoSpecPGLRep r hr hcyc g := by
  change mgoSpecPGLRep r hr hcyc
      ((mulEquivRange mgoPGLRep mgoPGLRep_injective).symm
        (mulEquivRange mgoPGLRep mgoPGLRep_injective g)) =
    mgoSpecPGLRep r hr hcyc g
  rw [MulEquiv.symm_apply_apply]

/-- `mgoPGLSpecHom r hr hcyc` is surjective. -/
theorem mgoPGLSpecHom_surjective (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    Function.Surjective (mgoPGLSpecHom r hr hcyc) := by
  rintro ⟨_, g, rfl⟩
  exact ⟨⟨mgoPGLRep g, mgoPGLImage_def ▸ ⟨g, rfl⟩⟩,
    Subtype.ext (mgoPGLSpecHom_apply r hr hcyc g)⟩

/-- Surjective specialization homomorphism `Ψ_r^+ : PSL₂^+(ℤ, q) →* PSL₂^+(ℤ, q = r)`. -/
noncomputable def conjPSLPlusSpecHom (r : ℂ) (hr : r ≠ 0) :
    conjPSLPlusImage →* conjSpecPSLPlusImage r hr :=
  (conjSpecPSLRepPlus r hr).rangeRestrict.comp
    ((MulEquiv.subgroupCongr conjPSLPlusImage_def).trans
      (mulEquivRange conjPSLRepPlus conjPSLRepPlus_injective).symm).toMonoidHom

@[simp] theorem conjPSLPlusSpecHom_apply (r : ℂ) (hr : r ≠ 0) (g : PSL(2, ℤ)) :
    (conjPSLPlusSpecHom r hr ⟨conjPSLRepPlus g, conjPSLPlusImage_def ▸ ⟨g, rfl⟩⟩ : PGL(2, ℂ)) =
      conjSpecPSLRepPlus r hr g := by
  change conjSpecPSLRepPlus r hr
      ((mulEquivRange conjPSLRepPlus conjPSLRepPlus_injective).symm
        (mulEquivRange conjPSLRepPlus conjPSLRepPlus_injective g)) =
    conjSpecPSLRepPlus r hr g
  rw [MulEquiv.symm_apply_apply]

/-- `conjPSLPlusSpecHom r hr` is surjective. -/
theorem conjPSLPlusSpecHom_surjective (r : ℂ) (hr : r ≠ 0) :
    Function.Surjective (conjPSLPlusSpecHom r hr) := by
  rintro ⟨_, g, rfl⟩
  exact ⟨⟨conjPSLRepPlus g, conjPSLPlusImage_def ▸ ⟨g, rfl⟩⟩,
    Subtype.ext (conjPSLPlusSpecHom_apply r hr g)⟩

/-- Surjective specialization homomorphism `Ψ_r^- : PSL₂^-(ℤ, q) →* PSL₂^-(ℤ, q = r)`. -/
noncomputable def conjPSLMinusSpecHom (r : ℂ) (hr : r ≠ 0) :
    conjPSLMinusImage →* conjSpecPSLMinusImage r hr :=
  (conjSpecPSLRepMinus r hr).rangeRestrict.comp
    ((MulEquiv.subgroupCongr conjPSLMinusImage_def).trans
      (mulEquivRange conjPSLRepMinus conjPSLRepMinus_injective).symm).toMonoidHom

@[simp] theorem conjPSLMinusSpecHom_apply (r : ℂ) (hr : r ≠ 0) (g : PSL(2, ℤ)) :
    (conjPSLMinusSpecHom r hr ⟨conjPSLRepMinus g, conjPSLMinusImage_def ▸ ⟨g, rfl⟩⟩ : PGL(2, ℂ)) =
      conjSpecPSLRepMinus r hr g := by
  change conjSpecPSLRepMinus r hr
      ((mulEquivRange conjPSLRepMinus conjPSLRepMinus_injective).symm
        (mulEquivRange conjPSLRepMinus conjPSLRepMinus_injective g)) =
    conjSpecPSLRepMinus r hr g
  rw [MulEquiv.symm_apply_apply]

/-- `conjPSLMinusSpecHom r hr` is surjective. -/
theorem conjPSLMinusSpecHom_surjective (r : ℂ) (hr : r ≠ 0) :
    Function.Surjective (conjPSLMinusSpecHom r hr) := by
  rintro ⟨_, g, rfl⟩
  exact ⟨⟨conjPSLRepMinus g, conjPSLMinusImage_def ▸ ⟨g, rfl⟩⟩,
    Subtype.ext (conjPSLMinusSpecHom_apply r hr g)⟩

/-- Surjective specialization homomorphism `Ψ_r^+ : PGL₂^+(ℤ, q) →* PGL₂^+(ℤ, q = r)`. -/
noncomputable def conjPGLPlusSpecHom (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    conjPGLPlusImage →* conjSpecPGLPlusImage r hr hcyc :=
  (conjSpecPGLRepPlus r hr hcyc).rangeRestrict.comp
    ((MulEquiv.subgroupCongr conjPGLPlusImage_def).trans
      (mulEquivRange conjPGLRepPlus conjPGLRepPlus_injective).symm).toMonoidHom

@[simp] theorem conjPGLPlusSpecHom_apply (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0)
    (g : PGL(2, ℤ)) :
    (conjPGLPlusSpecHom r hr hcyc ⟨conjPGLRepPlus g, conjPGLPlusImage_def ▸ ⟨g, rfl⟩⟩ :
        PGL(2, ℂ)) =
      conjSpecPGLRepPlus r hr hcyc g := by
  change conjSpecPGLRepPlus r hr hcyc
      ((mulEquivRange conjPGLRepPlus conjPGLRepPlus_injective).symm
        (mulEquivRange conjPGLRepPlus conjPGLRepPlus_injective g)) =
    conjSpecPGLRepPlus r hr hcyc g
  rw [MulEquiv.symm_apply_apply]

/-- `conjPGLPlusSpecHom r hr hcyc` is surjective. -/
theorem conjPGLPlusSpecHom_surjective (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    Function.Surjective (conjPGLPlusSpecHom r hr hcyc) := by
  rintro ⟨_, g, rfl⟩
  exact ⟨⟨conjPGLRepPlus g, conjPGLPlusImage_def ▸ ⟨g, rfl⟩⟩,
    Subtype.ext (conjPGLPlusSpecHom_apply r hr hcyc g)⟩

/-- Surjective specialization homomorphism `Ψ_r^- : PGL₂^-(ℤ, q) →* PGL₂^-(ℤ, q = r)`. -/
noncomputable def conjPGLMinusSpecHom (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    conjPGLMinusImage →* conjSpecPGLMinusImage r hr hcyc :=
  (conjSpecPGLRepMinus r hr hcyc).rangeRestrict.comp
    ((MulEquiv.subgroupCongr conjPGLMinusImage_def).trans
      (mulEquivRange conjPGLRepMinus conjPGLRepMinus_injective).symm).toMonoidHom

@[simp] theorem conjPGLMinusSpecHom_apply (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0)
    (g : PGL(2, ℤ)) :
    (conjPGLMinusSpecHom r hr hcyc ⟨conjPGLRepMinus g, conjPGLMinusImage_def ▸ ⟨g, rfl⟩⟩ :
        PGL(2, ℂ)) =
      conjSpecPGLRepMinus r hr hcyc g := by
  change conjSpecPGLRepMinus r hr hcyc
      ((mulEquivRange conjPGLRepMinus conjPGLRepMinus_injective).symm
        (mulEquivRange conjPGLRepMinus conjPGLRepMinus_injective g)) =
    conjSpecPGLRepMinus r hr hcyc g
  rw [MulEquiv.symm_apply_apply]

/-- `conjPGLMinusSpecHom r hr hcyc` is surjective. -/
theorem conjPGLMinusSpecHom_surjective (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    Function.Surjective (conjPGLMinusSpecHom r hr hcyc) := by
  rintro ⟨_, g, rfl⟩
  exact ⟨⟨conjPGLRepMinus g, conjPGLMinusImage_def ▸ ⟨g, rfl⟩⟩,
    Subtype.ext (conjPGLMinusSpecHom_apply r hr hcyc g)⟩

/-- Specializing `mgoPSLRep` at `q = 1` recovers `(pgl2zToPGL2 ℂ).comp toPGL`
(`arXiv:2509.06036v1`, line 1183). -/
theorem mgoSpecPSLRep_one_eq_comp_toPGL :
    mgoSpecPSLRep 1 one_ne_zero = (pgl2zToPGL2 ℂ).comp toPGL := by
  rw [← mgoSpecPGLRep_comp_toPGL one_ne_zero (by norm_num), mgoSpecPGLRep_one_eq_pgl2zToPGL2]

/-- At `q = 1`, `mgoSpecPSLImage 1 one_ne_zero` is isomorphic to `PSL(2, ℤ)`. -/
noncomputable def mgoSpecPSLImageOneEquiv : mgoSpecPSLImage 1 one_ne_zero ≃* PSL(2, ℤ) :=
  (mulEquivRange (mgoSpecPSLRep 1 one_ne_zero) (by
    rw [mgoSpecPSLRep_one_eq_comp_toPGL, MonoidHom.coe_comp]
    exact (pgl2zToPGL2_injective ℂ).comp toPGL_injective)).symm

/-- At `q = 1`, `mgoSpecPGLImage 1 one_ne_zero (by norm_num)` is isomorphic to `PGL(2, ℤ)`. -/
noncomputable def mgoSpecPGLImageOneEquiv :
    mgoSpecPGLImage 1 one_ne_zero (by norm_num) ≃* PGL(2, ℤ) :=
  (mulEquivRange (mgoSpecPGLRep 1 one_ne_zero (by norm_num)) (by
    rw [mgoSpecPGLRep_one_eq_pgl2zToPGL2]
    exact pgl2zToPGL2_injective ℂ)).symm

/-- Proposition 2.2 (`q = 1` conjugation for `Ψ^+` on `PSL(2, ℤ)`): conjugating
`conjSpecPSLRepPlus 1` by `H^+ = [[1, ω], [0, 1]]` yields `(pgl2zToPGL2 ℂ).comp toPGL`. -/
theorem conj_conjShiftPlus_comp_conjSpecPSLRepPlus_one :
    (MulAut.conj conjShiftPlus : PGL(2, ℂ) →* PGL(2, ℂ)).comp
      (conjSpecPSLRepPlus 1 one_ne_zero) = (pgl2zToPGL2 ℂ).comp toPGL := by
  rw [← conjSpecPGLRepPlus_comp_toPGL one_ne_zero (by norm_num), ← MonoidHom.comp_assoc,
    conj_conjShiftPlus_comp_conjSpecPGLRepPlus_one]

/-- Proposition 2.2 (`q = 1` conjugation for `Ψ^-` on `PSL(2, ℤ)`): conjugating
`conjSpecPSLRepMinus 1` by `H^- = [[1, ω⁻¹], [0, 1]]` yields `(pgl2zToPGL2 ℂ).comp toPGL`. -/
theorem conj_conjShiftMinus_comp_conjSpecPSLRepMinus_one :
    (MulAut.conj conjShiftMinus : PGL(2, ℂ) →* PGL(2, ℂ)).comp
      (conjSpecPSLRepMinus 1 one_ne_zero) = (pgl2zToPGL2 ℂ).comp toPGL := by
  rw [← conjSpecPGLRepMinus_comp_toPGL one_ne_zero (by norm_num), ← MonoidHom.comp_assoc,
    conj_conjShiftMinus_comp_conjSpecPGLRepMinus_one]

/-- At `q = 1`, `conjSpecPSLPlusImage 1 one_ne_zero` is isomorphic to `PSL(2, ℤ)`
(`arXiv:2509.06036v1`, line 1188). -/
noncomputable def conjSpecPSLPlusImageOneEquiv :
    conjSpecPSLPlusImage 1 one_ne_zero ≃* PSL(2, ℤ) :=
  (mulEquivRange (conjSpecPSLRepPlus 1 one_ne_zero) (by
    have hcomp : Function.Injective
        ((MulAut.conj conjShiftPlus : PGL(2, ℂ) →* PGL(2, ℂ)) ∘
          (conjSpecPSLRepPlus 1 one_ne_zero)) := by
      change Function.Injective
        ((MulAut.conj conjShiftPlus : PGL(2, ℂ) →* PGL(2, ℂ)).comp
          (conjSpecPSLRepPlus 1 one_ne_zero))
      rw [conj_conjShiftPlus_comp_conjSpecPSLRepPlus_one, MonoidHom.coe_comp]
      exact (pgl2zToPGL2_injective ℂ).comp toPGL_injective
    exact Function.Injective.of_comp hcomp)).symm

/-- At `q = 1`, `conjSpecPGLPlusImage 1 one_ne_zero (by norm_num)` is isomorphic to `PGL(2, ℤ)`
(`arXiv:2509.06036v1`, line 1189). -/
noncomputable def conjSpecPGLPlusImageOneEquiv :
    conjSpecPGLPlusImage 1 one_ne_zero (by norm_num) ≃* PGL(2, ℤ) :=
  (mulEquivRange (conjSpecPGLRepPlus 1 one_ne_zero (by norm_num)) (by
    have hcomp : Function.Injective
        ((MulAut.conj conjShiftPlus : PGL(2, ℂ) →* PGL(2, ℂ)) ∘
          (conjSpecPGLRepPlus 1 one_ne_zero (by norm_num))) := by
      change Function.Injective
        ((MulAut.conj conjShiftPlus : PGL(2, ℂ) →* PGL(2, ℂ)).comp
          (conjSpecPGLRepPlus 1 one_ne_zero (by norm_num)))
      rw [conj_conjShiftPlus_comp_conjSpecPGLRepPlus_one]
      exact pgl2zToPGL2_injective ℂ
    exact Function.Injective.of_comp hcomp)).symm

/-- At `q = 1`, `conjSpecPSLMinusImage 1 one_ne_zero` is isomorphic to `PSL(2, ℤ)`
(`arXiv:2509.06036v1`, line 1188). -/
noncomputable def conjSpecPSLMinusImageOneEquiv :
    conjSpecPSLMinusImage 1 one_ne_zero ≃* PSL(2, ℤ) :=
  (mulEquivRange (conjSpecPSLRepMinus 1 one_ne_zero) (by
    have hcomp : Function.Injective
        ((MulAut.conj conjShiftMinus : PGL(2, ℂ) →* PGL(2, ℂ)) ∘
          (conjSpecPSLRepMinus 1 one_ne_zero)) := by
      change Function.Injective
        ((MulAut.conj conjShiftMinus : PGL(2, ℂ) →* PGL(2, ℂ)).comp
          (conjSpecPSLRepMinus 1 one_ne_zero))
      rw [conj_conjShiftMinus_comp_conjSpecPSLRepMinus_one, MonoidHom.coe_comp]
      exact (pgl2zToPGL2_injective ℂ).comp toPGL_injective
    exact Function.Injective.of_comp hcomp)).symm

/-- At `q = 1`, `conjSpecPGLMinusImage 1 one_ne_zero (by norm_num)` is isomorphic to `PGL(2, ℤ)`
(`arXiv:2509.06036v1`, line 1189). -/
noncomputable def conjSpecPGLMinusImageOneEquiv :
    conjSpecPGLMinusImage 1 one_ne_zero (by norm_num) ≃* PGL(2, ℤ) :=
  (mulEquivRange (conjSpecPGLRepMinus 1 one_ne_zero (by norm_num)) (by
    have hcomp : Function.Injective
        ((MulAut.conj conjShiftMinus : PGL(2, ℂ) →* PGL(2, ℂ)) ∘
          (conjSpecPGLRepMinus 1 one_ne_zero (by norm_num))) := by
      change Function.Injective
        ((MulAut.conj conjShiftMinus : PGL(2, ℂ) →* PGL(2, ℂ)).comp
          (conjSpecPGLRepMinus 1 one_ne_zero (by norm_num)))
      rw [conj_conjShiftMinus_comp_conjSpecPGLRepMinus_one]
      exact pgl2zToPGL2_injective ℂ
    exact Function.Injective.of_comp hcomp)).symm

/-! ### 3. Transcendental parameters (Proposition 4.1, lines 1191–1204) -/

/-- Any complex number transcendental over `ℚ` is nonzero. -/
theorem ne_zero_of_not_isAlgebraic_rat {r : ℂ} (hr : ¬ IsAlgebraic ℚ r) : r ≠ 0 := by
  rintro rfl
  exact hr isAlgebraic_zero

/-- Any complex number transcendental over `ℚ` satisfies `r ^ 2 - r + 1 ≠ 0`. -/
theorem sq_sub_add_one_ne_zero_of_not_isAlgebraic_rat {r : ℂ} (hr : ¬ IsAlgebraic ℚ r) :
    r ^ 2 - r + 1 ≠ 0 := by
  intro h0
  exact hr ⟨Polynomial.X ^ 2 - Polynomial.X + 1,
    fun hp ↦ by have hc := congrArg (Polynomial.eval 0) hp; norm_num at hc,
    by simp [h0]⟩

private noncomputable def ratFuncRegularAt (r : ℂ) : Subring (RatFunc ℂ) where
  carrier := {f | Polynomial.eval r f.denom ≠ 0}
  mul_mem' {a b} ha hb := fun h0 ↦ by
    have hmul0 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd a b) h0
    rw [Polynomial.eval_mul, mul_eq_zero] at hmul0
    exact hmul0.elim ha hb
  one_mem' := by simp
  add_mem' {a b} ha hb := fun h0 ↦ by
    have hmul0 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_add_dvd a b) h0
    rw [Polynomial.eval_mul, mul_eq_zero] at hmul0
    exact hmul0.elim ha hb
  zero_mem' := by simp
  neg_mem' {a} ha := fun h0 ↦ by
    have hneg : -a = algebraMap (Polynomial ℂ) (RatFunc ℂ) (-a.num) /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) a.denom := by
      conv_lhs => rw [← RatFunc.num_div_denom a]
      rw [← neg_div, ← map_neg]
    rw [hneg] at h0
    exact ha (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd _ _) h0)

private noncomputable def ratFuncEvalAt (r : ℂ) : ratFuncRegularAt r →+* ℂ where
  toFun f := RatFunc.eval (RingHom.id ℂ) r f.1
  map_one' := RatFunc.eval_one _ _
  map_mul' a b := RatFunc.eval_mul (RingHom.id ℂ) r a.2 b.2
  map_zero' := RatFunc.eval_zero _ _
  map_add' a b := RatFunc.eval_add (RingHom.id ℂ) r a.2 b.2

private lemma isUnit_regAt_of_poly {r : ℂ} {p : Polynomial ℂ} (hpr : Polynomial.eval r p ≠ 0)
    (hp0 : algebraMap (Polynomial ℂ) (RatFunc ℂ) p ≠ 0) :
    IsUnit (⟨algebraMap (Polynomial ℂ) (RatFunc ℂ) p, by
      change Polynomial.eval r (algebraMap (Polynomial ℂ) (RatFunc ℂ) p).denom ≠ 0
      rw [RatFunc.denom_algebraMap]; simp⟩ : ratFuncRegularAt r) := by
  have hinv_mem : (algebraMap (Polynomial ℂ) (RatFunc ℂ) p)⁻¹ ∈ ratFuncRegularAt r := by
    have hdiv : (algebraMap (Polynomial ℂ) (RatFunc ℂ) p)⁻¹ =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) 1 / algebraMap (Polynomial ℂ) (RatFunc ℂ) p := by
      rw [map_one, one_div]
    change Polynomial.eval r ((algebraMap (Polynomial ℂ) (RatFunc ℂ) p)⁻¹).denom ≠ 0
    rw [hdiv]
    exact fun h0 ↦ hpr (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
      (RatFunc.denom_div_dvd (1 : Polynomial ℂ) p) h0)
  exact ⟨⟨⟨algebraMap (Polynomial ℂ) (RatFunc ℂ) p, by
      change Polynomial.eval r (algebraMap (Polynomial ℂ) (RatFunc ℂ) p).denom ≠ 0
      rw [RatFunc.denom_algebraMap]; simp⟩,
    ⟨(algebraMap (Polynomial ℂ) (RatFunc ℂ) p)⁻¹, hinv_mem⟩,
    Subtype.ext (mul_inv_cancel₀ hp0), Subtype.ext (inv_mul_cancel₀ hp0)⟩, rfl⟩

private lemma ratFuncEvalAt_regX (r : ℂ) :
    ratFuncEvalAt r ⟨RatFunc.X, by
      change Polynomial.eval r (RatFunc.X : RatFunc ℂ).denom ≠ 0; simp⟩ = r :=
  RatFunc.eval_X _ _

private lemma ratFunc_mul_denom_eq_num (x : RatFunc ℂ) :
    x * algebraMap (Polynomial ℂ) (RatFunc ℂ) x.denom =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) x.num := by
  calc
    x * algebraMap (Polynomial ℂ) (RatFunc ℂ) x.denom =
        (algebraMap (Polynomial ℂ) (RatFunc ℂ) x.num /
          algebraMap (Polynomial ℂ) (RatFunc ℂ) x.denom) *
          algebraMap (Polynomial ℂ) (RatFunc ℂ) x.denom := by
        rw [RatFunc.num_div_denom]
    _ = algebraMap (Polynomial ℂ) (RatFunc ℂ) x.num :=
        div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero x.denom_ne_zero)

private noncomputable def mgoPGLRepRegAt (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    PGL(2, ℤ) →* PGL(2, ratFuncRegularAt r) :=
  let regXr : ratFuncRegularAt r := ⟨RatFunc.X, by
    change Polynomial.eval r (RatFunc.X : RatFunc ℂ).denom ≠ 0; simp⟩
  have huX : IsUnit regXr := by
    have h := isUnit_regAt_of_poly (r := r) (p := Polynomial.X) (by simpa using hr)
      (by simpa [RatFunc.algebraMap_X] using RatFunc.X_ne_zero)
    convert h using 1
    exact Subtype.ext RatFunc.algebraMap_X.symm
  have huCyc : IsUnit (-(regXr ^ 2 - regXr + 1)) := by
    have h := isUnit_regAt_of_poly (r := r) (p := -(Polynomial.X ^ 2 - Polynomial.X + 1))
      (by simpa using neg_ne_zero.mpr hcyc)
      (by simpa [RatFunc.algebraMap_X] using
        neg_ne_zero.mpr (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ))
    convert h using 1
    apply Subtype.ext
    simp [regXr, RatFunc.algebraMap_X]
  have huVCyc : IsUnit (-regXr * (regXr ^ 2 - regXr + 1)) := by
    have hneg : IsUnit (-regXr ^ 2 + regXr - 1) := by convert huCyc using 1; ring
    convert huX.mul hneg using 1
    ring
  let qU : PGL(2, ratFuncRegularAt r) :=
    mkFinTwo (regXr - 1) 1 regXr (1 - regXr) (by convert huCyc using 1; ring)
  let qV : PGL(2, ratFuncRegularAt r) :=
    mkFinTwo regXr (1 - regXr) (regXr - regXr ^ 2) (-regXr) (by convert huVCyc using 1; ring)
  let qK : PGL(2, ratFuncRegularAt r) :=
    mkFinTwo 1 (-regXr) (1 - regXr) (-1) (by convert huCyc using 1; ring)
  have hinj : Function.Injective
      (Matrix.ProjGenLinGroup.map (n := Fin 2) (ratFuncRegularAt r).subtype) := by
    rw [injective_iff_map_eq_one]
    intro x hx
    induction x using Matrix.ProjGenLinGroup.induction_on with | mk g =>
    rw [Matrix.ProjGenLinGroup.map_mk, Matrix.ProjGenLinGroup.mk_eq_one,
      Matrix.GeneralLinearGroup.mem_center_iff_entries] at hx
    rcases hx with ⟨h01, h10, hdiag⟩
    rw [Matrix.ProjGenLinGroup.mk_eq_one, Matrix.GeneralLinearGroup.mem_center_iff_entries]
    exact ⟨Subtype.ext (by simpa using h01), Subtype.ext (by simpa using h10),
      Subtype.ext (by simpa using hdiag)⟩
  have hU : Matrix.ProjGenLinGroup.map (ratFuncRegularAt r).subtype qU = quantU := by
    rw [quantU_def, Matrix.ProjGenLinGroup.map_mkFinTwo]; rfl
  have hV : Matrix.ProjGenLinGroup.map (ratFuncRegularAt r).subtype qV = quantV := by
    rw [quantV_def, Matrix.ProjGenLinGroup.map_mkFinTwo]; rfl
  have hK : Matrix.ProjGenLinGroup.map (ratFuncRegularAt r).subtype qK = quantK := by
    rw [quantK_def, Matrix.ProjGenLinGroup.map_mkFinTwo]; rfl
  pgl2zLiftUVK qU qV qK
    (hinj (by rw [map_pow, map_one, hU, quantU_sq]))
    (hinj (by rw [map_pow, map_one, hV, quantV_sq]))
    (hinj (by rw [map_pow, map_one, hK, quantK_sq]))
    (hinj (by rw [map_pow, map_mul, map_one, hU, hV,
      ← quantS_mul_quantV, mul_assoc quantS quantV quantV, ← sq, quantV_sq, mul_one, quantS_sq]))
    (hinj (by rw [map_pow, map_mul, map_one, hK, hU, quantK_mul_quantU, quantL_pow_three]))

private lemma map_subtype_comp_mgoPGLRepRegAt (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    (Matrix.ProjGenLinGroup.map (n := Fin 2) (ratFuncRegularAt r).subtype).comp
      (mgoPGLRepRegAt r hr hcyc) = mgoPGLRep := by
  refine MonoidHom.eq_of_eqOn_dense closure_pglU_pglV_pglK ?_
  rintro _ (rfl | rfl | rfl)
  · simp only [MonoidHom.comp_apply, mgoPGLRepRegAt, pgl2zLiftUVK_pglU, mgoPGLRep_pglU,
      quantU_def, Matrix.ProjGenLinGroup.map_mkFinTwo]; rfl
  · simp only [MonoidHom.comp_apply, mgoPGLRepRegAt, pgl2zLiftUVK_pglV, mgoPGLRep_pglV,
      quantV_def, Matrix.ProjGenLinGroup.map_mkFinTwo]; rfl
  · simp only [MonoidHom.comp_apply, mgoPGLRepRegAt, pgl2zLiftUVK_pglK, mgoPGLRep_pglK,
      quantK_def, Matrix.ProjGenLinGroup.map_mkFinTwo]; rfl

private lemma map_evalAt_comp_mgoPGLRepRegAt (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    (Matrix.ProjGenLinGroup.map (n := Fin 2) (ratFuncEvalAt r)).comp
      (mgoPGLRepRegAt r hr hcyc) = mgoSpecPGLRep r hr hcyc := by
  refine MonoidHom.eq_of_eqOn_dense closure_pglU_pglV_pglK ?_
  rintro _ (rfl | rfl | rfl)
  · simp only [MonoidHom.comp_apply, mgoPGLRepRegAt, pgl2zLiftUVK_pglU,
      Matrix.ProjGenLinGroup.map_mkFinTwo, mgoSpecPGLRep_pglU, specU_def]
    congr 1
    · simp only [map_sub, map_one, ratFuncEvalAt_regX]
    · simp only [map_one]
    · exact ratFuncEvalAt_regX r
    · simp only [map_sub, map_one, ratFuncEvalAt_regX]
  · simp only [MonoidHom.comp_apply, mgoPGLRepRegAt, pgl2zLiftUVK_pglV,
      Matrix.ProjGenLinGroup.map_mkFinTwo, mgoSpecPGLRep_pglV, specV_def]
    congr 1
    · exact ratFuncEvalAt_regX r
    · simp only [map_sub, map_one, ratFuncEvalAt_regX]
    · simp only [map_sub, map_pow, ratFuncEvalAt_regX]
    · simp only [map_neg, ratFuncEvalAt_regX]
  · simp only [MonoidHom.comp_apply, mgoPGLRepRegAt, pgl2zLiftUVK_pglK,
      Matrix.ProjGenLinGroup.map_mkFinTwo, mgoSpecPGLRep_pglK, specK_def]
    congr 1
    · simp only [map_one]
    · simp only [map_neg, ratFuncEvalAt_regX]
    · simp only [map_sub, map_one, ratFuncEvalAt_regX]
    · simp only [map_neg, map_one]

private lemma ratFunc_eval_eq_zero_iff_num_eval_eq_zero {r : ℂ} (f : ratFuncRegularAt r) :
    ratFuncEvalAt r f = 0 ↔ Polynomial.eval r f.1.num = 0 := by
  have hden : Polynomial.eval r f.1.denom ≠ 0 := f.2
  have heval : ratFuncEvalAt r f =
      Polynomial.eval r f.1.num / Polynomial.eval r f.1.denom := by
    have hmul : ratFuncEvalAt r f * Polynomial.eval r f.1.denom =
        Polynomial.eval r f.1.num := by
      have hreg : f * ⟨algebraMap (Polynomial ℂ) (RatFunc ℂ) f.1.denom, by
          change Polynomial.eval r (algebraMap (Polynomial ℂ) (RatFunc ℂ) f.1.denom).denom ≠ 0
          rw [RatFunc.denom_algebraMap]; simp⟩ =
          ⟨algebraMap (Polynomial ℂ) (RatFunc ℂ) f.1.num, by
            change Polynomial.eval r (algebraMap (Polynomial ℂ) (RatFunc ℂ) f.1.num).denom ≠ 0
            rw [RatFunc.denom_algebraMap]; simp⟩ :=
        Subtype.ext (ratFunc_mul_denom_eq_num f.1)
      have hap := congrArg (ratFuncEvalAt r) hreg
      rw [map_mul] at hap
      simpa [ratFuncEvalAt, RatFunc.eval_algebraMap] using hap
    exact eq_div_of_mul_eq hden hmul
  rw [heval, div_eq_zero_iff]
  exact ⟨fun h ↦ h.resolve_right hden, Or.inl⟩

private lemma exists_poly_mat_mgoPGLRep (g : PGL(2, ℤ)) :
    ∃ M : GL (Fin 2) (RatFunc ℂ), Matrix.ProjGenLinGroup.mk M = mgoPGLRep g ∧
      ∀ i j, ∃ p : Polynomial ℤ,
        (M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j =
          algebraMap (Polynomial ℂ) (RatFunc ℂ) (p.map (Int.castRingHom ℂ)) := by
  let H : Subgroup PGL(2, ℤ) :=
    { carrier := {x | ∃ M : GL (Fin 2) (RatFunc ℂ), Matrix.ProjGenLinGroup.mk M = mgoPGLRep x ∧
        ∀ i j, ∃ p : Polynomial ℤ,
          (M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j =
            algebraMap (Polynomial ℂ) (RatFunc ℂ) (p.map (Int.castRingHom ℂ))}
      one_mem' := by
        refine ⟨1, by simp, fun i j ↦ ?_⟩
        by_cases hij : i = j
        · subst hij; exact ⟨1, by simp⟩
        · exact ⟨0, by simp [hij]⟩
      mul_mem' := by
        rintro _ _ ⟨M₁, hM₁, hp₁⟩ ⟨M₂, hM₂, hp₂⟩
        refine ⟨M₁ * M₂, by rw [map_mul, hM₁, hM₂, map_mul], fun i j ↦ ?_⟩
        choose p₁ hp₁' using hp₁
        choose p₂ hp₂' using hp₂
        refine ⟨p₁ i 0 * p₂ 0 j + p₁ i 1 * p₂ 1 j, ?_⟩
        simp [Matrix.mul_apply, Fin.sum_univ_two, hp₁', hp₂']
      inv_mem' := by
        rintro x ⟨M, hM, hp⟩
        choose p hp' using hp
        set a := (M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 0
        set b := (M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 1
        set c := (M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 1 0
        set d := (M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 1 1
        have hdet : IsUnit (d * a - (-b) * (-c)) := by
          have hm : d * a - (-b) * (-c) = (M.det : RatFunc ℂ) := by
            rw [show (M.det : RatFunc ℂ) = (M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det by simp,
              Matrix.det_fin_two]
            dsimp [a, b, c, d]; ring
          rw [hm]; exact M.det.isUnit
        refine ⟨Matrix.GeneralLinearGroup.mkFinTwo d (-b) (-c) a hdet, ?_, fun i j ↦ ?_⟩
        · rw [map_inv, ← hM, Matrix.ProjGenLinGroup.mk_eq_mkFinTwo M, ← mkFinTwo_def, mkFinTwo_inv]
        · fin_cases i <;> fin_cases j
          · exact ⟨p 1 1, by simp [d, hp']⟩
          · exact ⟨-p 0 1, by simp [b, hp']⟩
          · exact ⟨-p 1 0, by simp [c, hp']⟩
          · exact ⟨p 0 0, by simp [a, hp']⟩ }
  have hmem : g ∈ H := by
    have hcl : Subgroup.closure ({pglU, pglV, pglK} : Set PGL(2, ℤ)) ≤ H := by
      rw [Subgroup.closure_le]
      rintro _ (rfl | rfl | rfl)
      · refine ⟨Matrix.GeneralLinearGroup.mkFinTwo ((RatFunc.X : RatFunc ℂ) - 1) 1 RatFunc.X
            (1 - RatFunc.X) (isUnit_det_mgoU (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)),
          by rw [mgoPGLRep_pglU, quantU_def, mkFinTwo_def], fun i j ↦ ?_⟩
        fin_cases i <;> fin_cases j
        · exact ⟨Polynomial.X - 1, by simp [RatFunc.algebraMap_X]⟩
        · exact ⟨1, by simp⟩
        · exact ⟨Polynomial.X, by simp [RatFunc.algebraMap_X]⟩
        · exact ⟨1 - Polynomial.X, by simp [RatFunc.algebraMap_X]⟩
      · refine ⟨Matrix.GeneralLinearGroup.mkFinTwo (RatFunc.X : RatFunc ℂ) (1 - RatFunc.X)
            (RatFunc.X - RatFunc.X ^ 2) (-RatFunc.X)
            (isUnit_det_mgoV RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)),
          by rw [mgoPGLRep_pglV, quantV_def, mkFinTwo_def], fun i j ↦ ?_⟩
        fin_cases i <;> fin_cases j
        · exact ⟨Polynomial.X, by simp [RatFunc.algebraMap_X]⟩
        · exact ⟨1 - Polynomial.X, by simp [RatFunc.algebraMap_X]⟩
        · exact ⟨Polynomial.X - Polynomial.X ^ 2, by simp [RatFunc.algebraMap_X]⟩
        · exact ⟨-Polynomial.X, by simp [RatFunc.algebraMap_X]⟩
      · refine ⟨Matrix.GeneralLinearGroup.mkFinTwo 1 (-(RatFunc.X : RatFunc ℂ))
            (1 - RatFunc.X) (-1) (isUnit_det_mgoK (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)),
          by rw [mgoPGLRep_pglK, quantK_def, mkFinTwo_def], fun i j ↦ ?_⟩
        fin_cases i <;> fin_cases j
        · exact ⟨1, by simp⟩
        · exact ⟨-Polynomial.X, by simp [RatFunc.algebraMap_X]⟩
        · exact ⟨1 - Polynomial.X, by simp [RatFunc.algebraMap_X]⟩
        · exact ⟨-1, by simp⟩
    exact hcl (closure_pglU_pglV_pglK ▸ Subgroup.mem_top g)
  exact hmem

/-- Proposition 4.1 (`arXiv:2509.06036v1`, lines 1191–1204): for `r : ℂ` transcendental over `ℚ`,
`mgoSpecPGLRep r hr hcyc : PGL(2, ℤ) →* PGL(2, ℂ)` is injective. -/
theorem mgoSpecPGLRep_injective_of_transcendental {r : ℂ} (hr_tr : ¬ IsAlgebraic ℚ r)
    (hr : r ≠ 0 := ne_zero_of_not_isAlgebraic_rat hr_tr)
    (hcyc : r ^ 2 - r + 1 ≠ 0 := sq_sub_add_one_ne_zero_of_not_isAlgebraic_rat hr_tr) :
    Function.Injective (mgoSpecPGLRep r hr hcyc) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨M, hM_eq, hp_int⟩ := exists_poly_mat_mgoPGLRep g
  choose pz hp_entry using hp_int
  let p (i j : Fin 2) : Polynomial ℂ := (pz i j).map (Int.castRingHom ℂ)
  obtain ⟨Mreg, hMreg_eq⟩ := QuotientGroup.mk_surjective (mgoPGLRepRegAt r hr hcyc g)
  have hsub : Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map
      (ratFuncRegularAt r).subtype Mreg) = Matrix.ProjGenLinGroup.mk M := by
    have hmap : Matrix.ProjGenLinGroup.map (n := Fin 2) (ratFuncRegularAt r).subtype
        (QuotientGroup.mk Mreg) = Matrix.ProjGenLinGroup.mk
          (Matrix.GeneralLinearGroup.map (ratFuncRegularAt r).subtype Mreg) :=
      Matrix.ProjGenLinGroup.map_mk _ _
    rw [← hmap, hMreg_eq, ← MonoidHom.comp_apply, map_subtype_comp_mgoPGLRepRegAt, hM_eq]
  obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hsub
  have hu_entry (i j : Fin 2) :
      (u : RatFunc ℂ) * ((Mreg : Matrix (Fin 2) (Fin 2) (ratFuncRegularAt r)) i j).1 =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (p i j) := by
    have h1 := congrArg (fun X : GL (Fin 2) (RatFunc ℂ) ↦
      (X : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) hu
    rw [mul_comm]
    simpa [Matrix.scalar_apply, p, hp_entry] using h1
  have heval1 : Matrix.ProjGenLinGroup.mk
      (Matrix.GeneralLinearGroup.map (ratFuncEvalAt r) Mreg) = 1 := by
    have hmap : Matrix.ProjGenLinGroup.map (n := Fin 2) (ratFuncEvalAt r)
        (QuotientGroup.mk Mreg) =
        Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (ratFuncEvalAt r) Mreg) :=
      Matrix.ProjGenLinGroup.map_mk _ _
    rw [← hmap, hMreg_eq, ← MonoidHom.comp_apply, map_evalAt_comp_mgoPGLRepRegAt, hg]
  rw [Matrix.ProjGenLinGroup.mk_eq_one, Matrix.GeneralLinearGroup.mem_center_iff_entries] at heval1
  rcases heval1 with ⟨he01, he10, hediag⟩
  have h01_zero : ratFuncEvalAt r (Mreg 0 1) = 0 := by simpa using he01
  have h10_zero : ratFuncEvalAt r (Mreg 1 0) = 0 := by simpa using he10
  have hdiag_eq : ratFuncEvalAt r (Mreg 0 0) = ratFuncEvalAt r (Mreg 1 1) := by simpa using hediag
  have hpoly_rel (i j : Fin 2) :
      (u : RatFunc ℂ).num * (Mreg i j).1.num =
        (u : RatFunc ℂ).denom * (Mreg i j).1.denom * p i j := by
    apply IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
    rw [map_mul, map_mul, map_mul]
    have h1 := ratFunc_mul_denom_eq_num (Mreg i j).1
    have h2 := ratFunc_mul_denom_eq_num (u : RatFunc ℂ)
    calc
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (u : RatFunc ℂ).num *
          algebraMap (Polynomial ℂ) (RatFunc ℂ) (Mreg i j).1.num =
          ((u : RatFunc ℂ) * algebraMap (Polynomial ℂ) (RatFunc ℂ) (u : RatFunc ℂ).denom) *
            ((Mreg i j).1 * algebraMap (Polynomial ℂ) (RatFunc ℂ) (Mreg i j).1.denom) := by
          rw [h1, h2]
      _ = algebraMap (Polynomial ℂ) (RatFunc ℂ) (u : RatFunc ℂ).denom *
            algebraMap (Polynomial ℂ) (RatFunc ℂ) (Mreg i j).1.denom *
            ((u : RatFunc ℂ) * (Mreg i j).1) := by ring
      _ = algebraMap (Polynomial ℂ) (RatFunc ℂ) (u : RatFunc ℂ).denom *
            algebraMap (Polynomial ℂ) (RatFunc ℂ) (Mreg i j).1.denom *
            algebraMap (Polynomial ℂ) (RatFunc ℂ) (p i j) := by
          rw [hu_entry i j]
  have huden_ne : Polynomial.eval r (u : RatFunc ℂ).denom ≠ 0 := by
    intro hden0
    obtain ⟨a, b, hab⟩ := RatFunc.isCoprime_num_denom (u : RatFunc ℂ)
    have hab_r := congrArg (Polynomial.eval r) hab
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hden0, mul_zero,
      add_zero] at hab_r
    have hunum_ne : Polynomial.eval r (u : RatFunc ℂ).num ≠ 0 := right_ne_zero_of_mul_eq_one hab_r
    have hentry_zero (i j : Fin 2) : ratFuncEvalAt r (Mreg i j) = 0 := by
      rw [ratFunc_eval_eq_zero_iff_num_eval_eq_zero]
      have hr_ij := congrArg (Polynomial.eval r) (hpoly_rel i j)
      simp only [Polynomial.eval_mul, hden0, zero_mul, mul_eq_zero] at hr_ij
      exact hr_ij.resolve_left hunum_ne
    have hdet_zero : ratFuncEvalAt r Mreg.det = 0 := by
      rw [show (Mreg.det : ratFuncRegularAt r) = Mreg 0 0 * Mreg 1 1 - Mreg 0 1 * Mreg 1 0 by
        rw [show (Mreg.det : ratFuncRegularAt r) =
          (Mreg : Matrix (Fin 2) (Fin 2) (ratFuncRegularAt r)).det by simp, Matrix.det_fin_two]]
      simp [hentry_zero]
    exact (Mreg.det.isUnit.map (ratFuncEvalAt r)).ne_zero hdet_zero
  have hp_eis (i j : Fin 2) (n : ℕ) : (p i j).coeff n ∈ Complex.eisensteinSubring := by
    simp only [p, Polynomial.coeff_map, eq_intCast]
    exact intCast_mem Complex.eisensteinSubring ((pz i j).coeff n)
  have hp01_zero : p 0 1 = 0 := by
    refine Complex.eq_zero_of_eval_eq_zero_of_coeff_mem_eisensteinSubring hr_tr (hp_eis 0 1) ?_
    have hnum0 : Polynomial.eval r (Mreg 0 1).1.num = 0 :=
      (ratFunc_eval_eq_zero_iff_num_eval_eq_zero _).mp h01_zero
    have hr01 := congrArg (Polynomial.eval r) (hpoly_rel 0 1)
    simp only [Polynomial.eval_mul, hnum0, mul_zero, zero_eq_mul] at hr01
    exact hr01.resolve_left (mul_ne_zero huden_ne (Mreg 0 1).2)
  have hp10_zero : p 1 0 = 0 := by
    refine Complex.eq_zero_of_eval_eq_zero_of_coeff_mem_eisensteinSubring hr_tr (hp_eis 1 0) ?_
    have hnum0 : Polynomial.eval r (Mreg 1 0).1.num = 0 :=
      (ratFunc_eval_eq_zero_iff_num_eval_eq_zero _).mp h10_zero
    have hr10 := congrArg (Polynomial.eval r) (hpoly_rel 1 0)
    simp only [Polynomial.eval_mul, hnum0, mul_zero, zero_eq_mul] at hr10
    exact hr10.resolve_left (mul_ne_zero huden_ne (Mreg 1 0).2)
  have hp_diag : p 0 0 = p 1 1 := by
    rw [← sub_eq_zero]
    refine Complex.eq_zero_of_eval_eq_zero_of_coeff_mem_eisensteinSubring hr_tr (fun n ↦ ?_) ?_
    · rw [Polynomial.coeff_sub]
      exact Complex.eisensteinSubring.sub_mem (hp_eis 0 0 n) (hp_eis 1 1 n)
    · rw [Polynomial.eval_sub, sub_eq_zero]
      have h00_eval : ratFuncEvalAt r (Mreg 0 0) =
          Polynomial.eval r (Mreg 0 0).1.num / Polynomial.eval r (Mreg 0 0).1.denom := by
        have hreg : Mreg 0 0 * ⟨algebraMap (Polynomial ℂ) (RatFunc ℂ) (Mreg 0 0).1.denom, by
            change Polynomial.eval r (algebraMap (Polynomial ℂ) (RatFunc ℂ) _).denom ≠ 0
            rw [RatFunc.denom_algebraMap]; simp⟩ =
            ⟨algebraMap (Polynomial ℂ) (RatFunc ℂ) (Mreg 0 0).1.num, by
              change Polynomial.eval r (algebraMap (Polynomial ℂ) (RatFunc ℂ) _).denom ≠ 0
              rw [RatFunc.denom_algebraMap]; simp⟩ :=
          Subtype.ext (ratFunc_mul_denom_eq_num (Mreg 0 0).1)
        have hap := congrArg (ratFuncEvalAt r) hreg
        rw [map_mul] at hap
        exact eq_div_of_mul_eq (Mreg 0 0).2 (by simpa [ratFuncEvalAt, RatFunc.eval_algebraMap]
          using hap)
      have h11_eval : ratFuncEvalAt r (Mreg 1 1) =
          Polynomial.eval r (Mreg 1 1).1.num / Polynomial.eval r (Mreg 1 1).1.denom := by
        have hreg : Mreg 1 1 * ⟨algebraMap (Polynomial ℂ) (RatFunc ℂ) (Mreg 1 1).1.denom, by
            change Polynomial.eval r (algebraMap (Polynomial ℂ) (RatFunc ℂ) _).denom ≠ 0
            rw [RatFunc.denom_algebraMap]; simp⟩ =
            ⟨algebraMap (Polynomial ℂ) (RatFunc ℂ) (Mreg 1 1).1.num, by
              change Polynomial.eval r (algebraMap (Polynomial ℂ) (RatFunc ℂ) _).denom ≠ 0
              rw [RatFunc.denom_algebraMap]; simp⟩ :=
          Subtype.ext (ratFunc_mul_denom_eq_num (Mreg 1 1).1)
        have hap := congrArg (ratFuncEvalAt r) hreg
        rw [map_mul] at hap
        exact eq_div_of_mul_eq (Mreg 1 1).2 (by simpa [ratFuncEvalAt, RatFunc.eval_algebraMap]
          using hap)
      rw [h00_eval, h11_eval, div_eq_div_iff (Mreg 0 0).2 (Mreg 1 1).2] at hdiag_eq
      have hr00 := congrArg (Polynomial.eval r) (hpoly_rel 0 0)
      have hr11 := congrArg (Polynomial.eval r) (hpoly_rel 1 1)
      simp only [Polynomial.eval_mul] at hr00 hr11
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (Mreg 0 0).2 (Mreg 1 1).2) huden_ne)
      calc
        Polynomial.eval r (Mreg 0 0).1.denom * Polynomial.eval r (Mreg 1 1).1.denom *
            Polynomial.eval r (u : RatFunc ℂ).denom * Polynomial.eval r (p 0 0) =
            Polynomial.eval r (Mreg 1 1).1.denom *
              (Polynomial.eval r (u : RatFunc ℂ).denom * Polynomial.eval r (Mreg 0 0).1.denom *
                Polynomial.eval r (p 0 0)) := by ring
        _ = Polynomial.eval r (Mreg 1 1).1.denom *
              (Polynomial.eval r (u : RatFunc ℂ).num * Polynomial.eval r (Mreg 0 0).1.num) := by
            rw [hr00]
        _ = Polynomial.eval r (Mreg 0 0).1.denom *
              (Polynomial.eval r (u : RatFunc ℂ).num * Polynomial.eval r (Mreg 1 1).1.num) := by
            linear_combination Polynomial.eval r (u : RatFunc ℂ).num * hdiag_eq
        _ = Polynomial.eval r (Mreg 0 0).1.denom *
              (Polynomial.eval r (u : RatFunc ℂ).denom * Polynomial.eval r (Mreg 1 1).1.denom *
                Polynomial.eval r (p 1 1)) := by
            rw [hr11]
        _ = Polynomial.eval r (Mreg 0 0).1.denom * Polynomial.eval r (Mreg 1 1).1.denom *
              Polynomial.eval r (u : RatFunc ℂ).denom * Polynomial.eval r (p 1 1) := by ring
  have hmgo1 : mgoPGLRep g = 1 := by
    rw [← hM_eq, Matrix.ProjGenLinGroup.mk_eq_one,
      Matrix.GeneralLinearGroup.mem_center_iff_entries]
    exact ⟨by simp [p, hp_entry, hp01_zero], by simp [p, hp_entry, hp10_zero],
      by simp [p, hp_entry, hp_diag]⟩
  exact mgoPGLRep_injective (hmgo1.trans (map_one mgoPGLRep).symm)

/-- Proposition 4.1 (`PSL(2, ℤ)` restriction): `mgoSpecPSLRep r hr` is injective for
`ℚ`-transcendental `r`. -/
theorem mgoSpecPSLRep_injective_of_transcendental {r : ℂ} (hr_tr : ¬ IsAlgebraic ℚ r)
    (hr : r ≠ 0 := ne_zero_of_not_isAlgebraic_rat hr_tr) :
    Function.Injective (mgoSpecPSLRep r hr) := by
  have hcyc := sq_sub_add_one_ne_zero_of_not_isAlgebraic_rat hr_tr
  rw [← mgoSpecPGLRep_comp_toPGL hr hcyc, MonoidHom.coe_comp]
  exact (mgoSpecPGLRep_injective_of_transcendental hr_tr hr hcyc).comp toPGL_injective

/-- Proposition 4.1 (`Ψ_r^+`): `conjSpecPGLRepPlus r hr hcyc` is injective for `ℚ`-transcendental
`r` (`arXiv:2509.06036v1`, line 1195). -/
theorem conjSpecPGLRepPlus_injective_of_transcendental {r : ℂ} (hr_tr : ¬ IsAlgebraic ℚ r)
    (hr : r ≠ 0 := ne_zero_of_not_isAlgebraic_rat hr_tr)
    (hcyc : r ^ 2 - r + 1 ≠ 0 := sq_sub_add_one_ne_zero_of_not_isAlgebraic_rat hr_tr) :
    Function.Injective (conjSpecPGLRepPlus r hr hcyc) := by
  have hrω : r ≠ Complex.sixthRootOmega := (sq_sub_add_one_ne_zero_iff.mp hcyc).1
  have hcomp : Function.Injective
      ((MulAut.conj (specNPlus r hrω) : PGL(2, ℂ) →* PGL(2, ℂ)) ∘
        conjSpecPGLRepPlus r hr hcyc) := by
    change Function.Injective
      ((MulAut.conj (specNPlus r hrω) : PGL(2, ℂ) →* PGL(2, ℂ)).comp
        (conjSpecPGLRepPlus r hr hcyc))
    rw [conj_specNPlus_comp_conjSpecPGLRepPlus hr hcyc hrω]
    exact mgoSpecPGLRep_injective_of_transcendental hr_tr hr hcyc
  exact Function.Injective.of_comp hcomp

/-- Proposition 4.1 (`Ψ_r^-`): `conjSpecPGLRepMinus r hr hcyc` is injective for `ℚ`-transcendental
`r` (`arXiv:2509.06036v1`, line 1195). -/
theorem conjSpecPGLRepMinus_injective_of_transcendental {r : ℂ} (hr_tr : ¬ IsAlgebraic ℚ r)
    (hr : r ≠ 0 := ne_zero_of_not_isAlgebraic_rat hr_tr)
    (hcyc : r ^ 2 - r + 1 ≠ 0 := sq_sub_add_one_ne_zero_of_not_isAlgebraic_rat hr_tr) :
    Function.Injective (conjSpecPGLRepMinus r hr hcyc) := by
  have hrωi : r ≠ Complex.sixthRootOmega⁻¹ := (sq_sub_add_one_ne_zero_iff.mp hcyc).2
  have hcomp : Function.Injective
      ((MulAut.conj (specNMinus r hrωi) : PGL(2, ℂ) →* PGL(2, ℂ)) ∘
        conjSpecPGLRepMinus r hr hcyc) := by
    change Function.Injective
      ((MulAut.conj (specNMinus r hrωi) : PGL(2, ℂ) →* PGL(2, ℂ)).comp
        (conjSpecPGLRepMinus r hr hcyc))
    rw [conj_specNMinus_comp_conjSpecPGLRepMinus hr hcyc hrωi]
    exact mgoSpecPGLRep_injective_of_transcendental hr_tr hr hcyc
  exact Function.Injective.of_comp hcomp

/-- Proposition 4.1 (`Ψ_r^+` on `PSL(2, ℤ)`): `conjSpecPSLRepPlus r hr` is injective for
`ℚ`-transcendental `r`. -/
theorem conjSpecPSLRepPlus_injective_of_transcendental {r : ℂ} (hr_tr : ¬ IsAlgebraic ℚ r)
    (hr : r ≠ 0 := ne_zero_of_not_isAlgebraic_rat hr_tr) :
    Function.Injective (conjSpecPSLRepPlus r hr) := by
  have hcyc := sq_sub_add_one_ne_zero_of_not_isAlgebraic_rat hr_tr
  rw [← conjSpecPGLRepPlus_comp_toPGL hr hcyc, MonoidHom.coe_comp]
  exact (conjSpecPGLRepPlus_injective_of_transcendental hr_tr hr hcyc).comp toPGL_injective

/-- Proposition 4.1 (`Ψ_r^-` on `PSL(2, ℤ)`): `conjSpecPSLRepMinus r hr` is injective for
`ℚ`-transcendental `r`. -/
theorem conjSpecPSLRepMinus_injective_of_transcendental {r : ℂ} (hr_tr : ¬ IsAlgebraic ℚ r)
    (hr : r ≠ 0 := ne_zero_of_not_isAlgebraic_rat hr_tr) :
    Function.Injective (conjSpecPSLRepMinus r hr) := by
  have hcyc := sq_sub_add_one_ne_zero_of_not_isAlgebraic_rat hr_tr
  rw [← conjSpecPGLRepMinus_comp_toPGL hr hcyc, MonoidHom.coe_comp]
  exact (conjSpecPGLRepMinus_injective_of_transcendental hr_tr hr hcyc).comp toPGL_injective

/-- Group isomorphism `PGL₂(ℤ, q) ≃* PGL₂(ℤ, q = r)` for `ℚ`-transcendental `r`
(Proposition 4.1, line 1194). -/
noncomputable def mgoPGLSpecMulEquivOfTranscendental {r : ℂ} (hr_tr : ¬ IsAlgebraic ℚ r)
    (hr : r ≠ 0 := ne_zero_of_not_isAlgebraic_rat hr_tr)
    (hcyc : r ^ 2 - r + 1 ≠ 0 := sq_sub_add_one_ne_zero_of_not_isAlgebraic_rat hr_tr) :
    mgoPGLImage ≃* mgoSpecPGLImage r hr hcyc :=
  MulEquiv.ofBijective (mgoPGLSpecHom r hr hcyc) ⟨fun a b hab ↦ by
    have ha : a.1 ∈ (mgoPGLRep).range := mgoPGLImage_def ▸ a.2
    have hb : b.1 ∈ (mgoPGLRep).range := mgoPGLImage_def ▸ b.2
    obtain ⟨ga, hga⟩ := ha
    obtain ⟨gb, hgb⟩ := hb
    have ha' : a = ⟨mgoPGLRep ga, mgoPGLImage_def ▸ ⟨ga, rfl⟩⟩ := Subtype.ext hga.symm
    have hb' : b = ⟨mgoPGLRep gb, mgoPGLImage_def ▸ ⟨gb, rfl⟩⟩ := Subtype.ext hgb.symm
    rw [ha', hb'] at hab
    have hab' := congrArg Subtype.val hab
    rw [mgoPGLSpecHom_apply, mgoPGLSpecHom_apply] at hab'
    rw [ha', hb', Subtype.mk.injEq,
      (mgoSpecPGLRep_injective_of_transcendental hr_tr hr hcyc) hab'],
    mgoPGLSpecHom_surjective r hr hcyc⟩

/-- Group isomorphism `PGL₂^+(ℤ, q) ≃* PGL₂^+(ℤ, q = r)` for `ℚ`-transcendental `r`
(Proposition 4.1, line 1195). -/
noncomputable def conjPGLPlusSpecMulEquivOfTranscendental {r : ℂ} (hr_tr : ¬ IsAlgebraic ℚ r)
    (hr : r ≠ 0 := ne_zero_of_not_isAlgebraic_rat hr_tr)
    (hcyc : r ^ 2 - r + 1 ≠ 0 := sq_sub_add_one_ne_zero_of_not_isAlgebraic_rat hr_tr) :
    conjPGLPlusImage ≃* conjSpecPGLPlusImage r hr hcyc :=
  MulEquiv.ofBijective (conjPGLPlusSpecHom r hr hcyc) ⟨fun a b hab ↦ by
    have ha : a.1 ∈ (conjPGLRepPlus).range := conjPGLPlusImage_def ▸ a.2
    have hb : b.1 ∈ (conjPGLRepPlus).range := conjPGLPlusImage_def ▸ b.2
    obtain ⟨ga, hga⟩ := ha
    obtain ⟨gb, hgb⟩ := hb
    have ha' : a = ⟨conjPGLRepPlus ga, conjPGLPlusImage_def ▸ ⟨ga, rfl⟩⟩ := Subtype.ext hga.symm
    have hb' : b = ⟨conjPGLRepPlus gb, conjPGLPlusImage_def ▸ ⟨gb, rfl⟩⟩ := Subtype.ext hgb.symm
    rw [ha', hb'] at hab
    have hab' := congrArg Subtype.val hab
    rw [conjPGLPlusSpecHom_apply, conjPGLPlusSpecHom_apply] at hab'
    rw [ha', hb', Subtype.mk.injEq,
      (conjSpecPGLRepPlus_injective_of_transcendental hr_tr hr hcyc) hab'],
    conjPGLPlusSpecHom_surjective r hr hcyc⟩

/-- Group isomorphism `PGL₂^-(ℤ, q) ≃* PGL₂^-(ℤ, q = r)` for `ℚ`-transcendental `r`
(Proposition 4.1, line 1195). -/
noncomputable def conjPGLMinusSpecMulEquivOfTranscendental {r : ℂ} (hr_tr : ¬ IsAlgebraic ℚ r)
    (hr : r ≠ 0 := ne_zero_of_not_isAlgebraic_rat hr_tr)
    (hcyc : r ^ 2 - r + 1 ≠ 0 := sq_sub_add_one_ne_zero_of_not_isAlgebraic_rat hr_tr) :
    conjPGLMinusImage ≃* conjSpecPGLMinusImage r hr hcyc :=
  MulEquiv.ofBijective (conjPGLMinusSpecHom r hr hcyc) ⟨fun a b hab ↦ by
    have ha : a.1 ∈ (conjPGLRepMinus).range := conjPGLMinusImage_def ▸ a.2
    have hb : b.1 ∈ (conjPGLRepMinus).range := conjPGLMinusImage_def ▸ b.2
    obtain ⟨ga, hga⟩ := ha
    obtain ⟨gb, hgb⟩ := hb
    have ha' : a = ⟨conjPGLRepMinus ga, conjPGLMinusImage_def ▸ ⟨ga, rfl⟩⟩ := Subtype.ext hga.symm
    have hb' : b = ⟨conjPGLRepMinus gb, conjPGLMinusImage_def ▸ ⟨gb, rfl⟩⟩ := Subtype.ext hgb.symm
    rw [ha', hb'] at hab
    have hab' := congrArg Subtype.val hab
    rw [conjPGLMinusSpecHom_apply, conjPGLMinusSpecHom_apply] at hab'
    rw [ha', hb', Subtype.mk.injEq,
      (conjSpecPGLRepMinus_injective_of_transcendental hr_tr hr hcyc) hab'],
    conjPGLMinusSpecHom_surjective r hr hcyc⟩

end ModularGroup

end Papers.arxiv_2509_06036
