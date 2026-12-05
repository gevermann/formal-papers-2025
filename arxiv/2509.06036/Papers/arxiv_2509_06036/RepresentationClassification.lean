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

public import Papers.arxiv_2509_06036.DyerJimm
public import Papers.arxiv_2509_06036.EquivariantPair
public import Papers.arxiv_2509_06036.QuantizationRepresentations
public import Papers.arxiv_2509_06036.QuantizationSpecializations

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CenterFinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Classification, Projective Determinants, Image Subgroups, and Faithfulness

Classification of quantization representations `Ψ : PSL(2, ℤ) →* PGL(2, RatFunc ℂ)` satisfying
`Ψ(T) = [[q, 1], [0, 1]]`, unique extensions to `PGL(2, ℤ)`, Table 1 projective determinants,
determinant-power inclusions for the image subgroups `PSL₂(ℤ, q)`, `PGL₂(ℤ, q)`, `PSL₂^±(ℤ, q)`,
and `PGL₂^±(ℤ, q)`, and faithfulness via specialization at `q = 1` (`arXiv:2509.06036v1`,
Section 2, Theorem 2.1, Table 1, and Proposition 2.2).

## Main declarations

* `ModularGroup.eq_quantT_of_isEquivariantPair_rec`: deduction of `Ψ pslT = quantT` from an
  equivariant pair `(Ψ, ψ)` obeying `ψ(m + 1) = 1 + q ψ(m)` with two distinct finite values.
* `ModularGroup.pslT_eq_quantT_iff`, `ModularGroup.mgoConjTPSLRep`,
  `ModularGroup.eq_mgoPSLRep_or_conjPSLRep_of_pslT_eq_quantT_of_upperRight_eq_inv`: complete
  parameterized classification of `Ψ : PSL(2, ℤ) →* PGL(2, RatFunc ℂ)` with `Ψ pslT = quantT`,
  explicit non-standard representation `mgoConjTPSLRep` (`v = -(q^2 + q + 1) ≠ 0`), and the
  sharp three-representation characterization under `v = 0` (`q * B - 1 = 0`).
* `ModularGroup.existsUnique_pgl2z_extending_mgoPSLRep`,
  `ModularGroup.existsUnique_pgl2z_extending_conjPSLRepPlus`,
  `ModularGroup.existsUnique_pgl2z_extending_conjPSLRepMinus`: unique extensions of `mgoPSLRep`,
  `conjPSLRepPlus`, and `conjPSLRepMinus` to `PGL(2, ℤ)`.
* `ModularGroup.detClass_quantT`, `ModularGroup.detClass_quantS`, `ModularGroup.detClass_quantL`,
  `ModularGroup.detClass_quantU`, `ModularGroup.detClass_quantV`, `ModularGroup.detClass_quantK`,
  `ModularGroup.detClass_quantSPlus`, `ModularGroup.detClass_quantSMinus`,
  `ModularGroup.detClass_quantLPlus`, `ModularGroup.detClass_quantLMinus`,
  `ModularGroup.detClass_quantUPlus`, `ModularGroup.detClass_quantUMinus`,
  `ModularGroup.detClass_quantVPlus`, `ModularGroup.detClass_quantVMinus`,
  `ModularGroup.detClass_quantKPlus`, `ModularGroup.detClass_quantKMinus`: Table 1 projective
  determinant classes in `(RatFunc ℂ)ˣ ⧸ ((RatFunc ℂ)ˣ)²`.
* `ModularGroup.mgoPSLImage`, `ModularGroup.mgoPGLImage`, `ModularGroup.conjPSLPlusImage`,
  `ModularGroup.conjPSLMinusImage`, `ModularGroup.conjPGLPlusImage`,
  `ModularGroup.conjPGLMinusImage` and their polynomial-entry determinant-power inclusions.
* `ModularGroup.mgoPSLRep_injective`, `ModularGroup.mgoPGLRep_injective`,
  `ModularGroup.conjPSLRepPlus_injective`, `ModularGroup.conjPSLRepMinus_injective`,
  `ModularGroup.conjPGLRepPlus_injective`, `ModularGroup.conjPGLRepMinus_injective`: faithfulness
  of all six quantization representations (Proposition 2.2).

## Source correspondence

* `arXiv:2509.06036v1`, Section 2 (lines 205–211):
  `ModularGroup.eq_quantT_of_isEquivariantPair_rec`.
* `arXiv:2509.06036v1`, Section 2, Theorem 2.1 (lines 230–642): `ModularGroup.pslT_eq_quantT_iff`,
  `ModularGroup.mgoConjTPSLRep`,
  `ModularGroup.eq_mgoPSLRep_or_conjPSLRep_of_pslT_eq_quantT_of_upperRight_eq_inv`, and unique
  `PGL(2, ℤ)` extensions.
* `arXiv:2509.06036v1`, Section 2, Table 1 and lines 769–862: projective determinants and
  determinant-power subgroup inclusions.
* `arXiv:2509.06036v1`, Section 2, Proposition 2.2 (`\label{pmfaithful}`, lines 869–885):
  conjugation at `q = 1` by `H^± = [[1, ω^{±1}], [0, 1]]` and faithfulness.
-/

public section

open OnePoint MulAction
open scoped OnePoint
open Matrix.ProjGenLinGroup (detClass detClass_mk)
open Matrix.ProjectiveSpecialLinearGroup (toPGL toPGL_injective)
open scoped LinearAlgebra.Projectivization MatrixGroups

namespace Papers.arxiv_2509_06036

open Papers.arxiv_2509_06036.MulAction
open Papers.arxiv_2509_06036.Matrix.ProjGenLinGroup (mkFinTwo mkFinTwo_def mkFinTwo_mul
  mkFinTwo_inv mkFinTwo_eq_mkFinTwo_iff mkFinTwo_smul_coe mk_sq_eq_one_iff mk_cube_eq_one_iff)
open ModularGroup.QuantAux
open scoped Papers.arxiv_2509_06036.OnePoint Papers.arxiv_2509_06036.ModularGroup

namespace ModularGroup

/-! ### 1. Möbius three-fixed-point rigidity and deduction of `Ψ pslT = quantT` -/

private lemma eq_one_of_mkFinTwo_smul_three_coe {F : Type*} [Field F] [DecidableEq F]
    {a b c d : F} (hdet : IsUnit (a * d - b * c)) {x₁ x₂ x₃ : F}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hx₁ : mkFinTwo a b c d hdet • (x₁ : OnePoint F) = (x₁ : OnePoint F))
    (hx₂ : mkFinTwo a b c d hdet • (x₂ : OnePoint F) = (x₂ : OnePoint F))
    (hx₃ : mkFinTwo a b c d hdet • (x₃ : OnePoint F) = (x₃ : OnePoint F)) :
    mkFinTwo a b c d hdet = 1 := by
  have quad (x : F) (hx : mkFinTwo a b c d hdet • (x : OnePoint F) = (x : OnePoint F)) :
      c * x ^ 2 + (d - a) * x - b = 0 := by
    rw [mkFinTwo_smul_coe] at hx; split_ifs at hx with hden
    · exact absurd hx (OnePoint.coe_ne_infty x).symm
    · have hval : (a * x + b) / (c * x + d) = x := OnePoint.coe_injective hx
      rw [div_eq_iff hden] at hval; linear_combination -hval
  have hq₁ := quad x₁ hx₁; have hq₂ := quad x₂ hx₂; have hq₃ := quad x₃ hx₃
  have hl₁₂ : c * (x₁ + x₂) + (d - a) = 0 :=
    (mul_eq_zero.mp (by linear_combination hq₁ - hq₂ :
      (x₁ - x₂) * (c * (x₁ + x₂) + (d - a)) = 0)).resolve_left (sub_ne_zero.mpr h12)
  have hl₁₃ : c * (x₁ + x₃) + (d - a) = 0 :=
    (mul_eq_zero.mp (by linear_combination hq₁ - hq₃ :
      (x₁ - x₃) * (c * (x₁ + x₃) + (d - a)) = 0)).resolve_left (sub_ne_zero.mpr h13)
  have hc : c = 0 := (mul_eq_zero.mp (by linear_combination hl₁₂ - hl₁₃ :
    c * (x₂ - x₃) = 0)).resolve_right (sub_ne_zero.mpr h23)
  have had : a = d := by linear_combination -hl₁₂ + (x₁ + x₂) * hc
  exact mkFinTwo_eq_one_of_diag hdet (by linear_combination -hq₁ + x₁ ^ 2 * hc - x₁ * had) hc had

private lemma exists_three_distinct_rec {y₁ y₂ : RatFunc ℂ} (hne : y₁ ≠ y₂) :
    ∃ z₁ z₂ z₃ : RatFunc ℂ, z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃ ∧
      z₁ ∈ ({y₁, y₂, 1 + RatFunc.X * y₁, 1 + RatFunc.X * y₂} : Set (RatFunc ℂ)) ∧
      z₂ ∈ ({y₁, y₂, 1 + RatFunc.X * y₁, 1 + RatFunc.X * y₂} : Set (RatFunc ℂ)) ∧
      z₃ ∈ ({y₁, y₂, 1 + RatFunc.X * y₁, 1 + RatFunc.X * y₂} : Set (RatFunc ℂ)) := by
  let q : RatFunc ℂ := RatFunc.X
  have h1subq : 1 - q ≠ 0 := fun h ↦
    ratFunc_X_ne_C ℂ 1 (by simpa [q] using (sub_eq_zero.mp h).symm)
  have hqadd1 : q + 1 ≠ 0 := fun h ↦
    ratFunc_X_ne_C ℂ (-1) (by simpa [q] using eq_neg_of_add_eq_zero_left h)
  by_cases h3a : 1 + q * y₁ = y₁
  · have h3b : 1 + q * y₂ ≠ y₂ := fun h3b ↦ hne (sub_eq_zero.mp
      ((mul_eq_zero.mp (by linear_combination -h3a + h3b : (1 - q) * (y₁ - y₂) = 0)).resolve_left
        h1subq))
    refine ⟨y₁, y₂, 1 + q * y₂, hne, ?_, h3b.symm, by simp, by simp, by simp [q]⟩
    exact fun h ↦ hne (sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h3a + h :
      q * (y₁ - y₂) = 0)).resolve_left RatFunc.X_ne_zero))
  · by_cases h3b : 1 + q * y₁ = y₂
    · by_cases h4a : 1 + q * y₂ = y₁
      · exact (hne (sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h3b - h4a :
          (q + 1) * (y₁ - y₂) = 0)).resolve_left hqadd1))).elim
      · by_cases h4b : 1 + q * y₂ = y₂
        · exact (hne (sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h3b - h4b :
            q * (y₁ - y₂) = 0)).resolve_left RatFunc.X_ne_zero))).elim
        · exact ⟨y₁, y₂, 1 + q * y₂, hne, Ne.symm h4a, Ne.symm h4b, by simp, by simp, by simp [q]⟩
    · exact ⟨y₁, y₂, 1 + q * y₁, hne, Ne.symm h3a, Ne.symm h3b, by simp, by simp, by simp [q]⟩

/-- Any representation `Ψ : PSL(2, ℤ) →* PGL(2, RatFunc ℂ)` forming an equivariant pair with a
function `ψ : OnePoint ℚ → OnePoint (RatFunc ℂ)` that satisfies the `q`-difference recurrence
`ψ(m + 1) = 1 + q ψ(m)` for all `m : ℤ` and takes at least two distinct finite values must map
`pslT` to `quantT`. -/
theorem eq_quantT_of_isEquivariantPair_rec [DecidableEq (RatFunc ℂ)]
    {Ψ : PSL(2, ℤ) →* PGL(2, RatFunc ℂ)} {ψ : OnePoint ℚ → OnePoint (RatFunc ℂ)}
    (hpair : IsEquivariantPair Ψ ψ)
    (hrec : ∀ m : ℤ, ∃ y : RatFunc ℂ,
      ψ ((m : ℚ) : OnePoint ℚ) = (y : OnePoint (RatFunc ℂ)) ∧
      ψ (((m + 1 : ℤ) : ℚ) : OnePoint ℚ) =
        ((1 + RatFunc.X * y : RatFunc ℂ) : OnePoint (RatFunc ℂ)))
    {m₁ m₂ : ℤ} (hne : ψ ((m₁ : ℚ) : OnePoint ℚ) ≠ ψ ((m₂ : ℚ) : OnePoint ℚ)) :
    Ψ pslT = quantT := by
  let y : ℤ → RatFunc ℂ := fun m ↦ (hrec m).choose
  have hy (m : ℤ) : ψ ((m : ℚ) : OnePoint ℚ) = (y m : OnePoint (RatFunc ℂ)) :=
    (hrec m).choose_spec.1
  have hy_succ (m : ℤ) :
      ψ (((m + 1 : ℤ) : ℚ) : OnePoint ℚ) =
        ((1 + RatFunc.X * y m : RatFunc ℂ) : OnePoint (RatFunc ℂ)) :=
    (hrec m).choose_spec.2
  have hfix (m : ℤ) :
      (quantT⁻¹ * Ψ pslT) • (y m : OnePoint (RatFunc ℂ)) = (y m : OnePoint (RatFunc ℂ)) := by
    have hT : pslT • ((m : ℚ) : OnePoint ℚ) = (((m + 1 : ℤ) : ℚ) : OnePoint ℚ) := by
      rw [pslT_smul_coe]; push_cast; ring_nf
    have hsmul : Ψ pslT • (y m : OnePoint (RatFunc ℂ)) =
        quantT • (y m : OnePoint (RatFunc ℂ)) := by
      calc Ψ pslT • (y m : OnePoint (RatFunc ℂ))
          = Ψ pslT • ψ ((m : ℚ) : OnePoint ℚ) := by rw [hy m]
        _ = ψ (pslT • ((m : ℚ) : OnePoint ℚ)) := (hpair.map_smul pslT _).symm
        _ = ψ (((m + 1 : ℤ) : ℚ) : OnePoint ℚ) := by rw [hT]
        _ = ((1 + RatFunc.X * y m : RatFunc ℂ) : OnePoint (RatFunc ℂ)) := hy_succ m
        _ = quantT • (y m : OnePoint (RatFunc ℂ)) := (quantT_smul_coe (y m)).symm
    rw [mul_smul, hsmul, inv_smul_smul]
  have hy12 : y m₁ ≠ y m₂ := fun h ↦ hne ((hy m₁).trans ((congrArg _ h).trans (hy m₂).symm))
  have hfix_mem :
      ∀ z ∈ ({y m₁, y m₂, 1 + RatFunc.X * y m₁, 1 + RatFunc.X * y m₂} : Set (RatFunc ℂ)),
        (quantT⁻¹ * Ψ pslT) • (z : OnePoint (RatFunc ℂ)) = (z : OnePoint (RatFunc ℂ)) := by
    rintro z (rfl | rfl | rfl | rfl)
    · exact hfix m₁
    · exact hfix m₂
    · have hz : 1 + RatFunc.X * y m₁ = y (m₁ + 1) :=
        OnePoint.coe_injective ((hy_succ m₁).symm.trans (hy (m₁ + 1)))
      rw [hz]; exact hfix (m₁ + 1)
    · have hz : 1 + RatFunc.X * y m₂ = y (m₂ + 1) :=
        OnePoint.coe_injective ((hy_succ m₂).symm.trans (hy (m₂ + 1)))
      rw [hz]; exact hfix (m₂ + 1)
  obtain ⟨z₁, z₂, z₃, h12, h13, h23, hz₁, hz₂, hz₃⟩ := exists_three_distinct_rec hy12
  suffices h1 : quantT⁻¹ * Ψ pslT = 1 from (inv_mul_eq_one.mp h1).symm
  induction hM : quantT⁻¹ * Ψ pslT using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  rw [Matrix.ProjGenLinGroup.mk_eq_mkFinTwo] at hM ⊢
  rw [hM] at hfix_mem
  exact eq_one_of_mkFinTwo_smul_three_coe _ h12 h13 h23
    (hfix_mem z₁ hz₁) (hfix_mem z₂ hz₂) (hfix_mem z₃ hz₃)

/-! ### 2. Theorem 2.1: Complete parameterized classification and `PGL(2, ℤ)` extensions -/

private lemma trace_mkFinTwo {F : Type*} [Field F] (a b c d : F)
    (hdet : IsUnit (a * d - b * c)) :
    (Matrix.GeneralLinearGroup.mkFinTwo a b c d hdet : Matrix (Fin 2) (Fin 2) F).trace =
      a + d := by
  simp [Matrix.trace_fin_two]

private lemma det_mkFinTwo {F : Type*} [Field F] (a b c d : F)
    (hdet : IsUnit (a * d - b * c)) :
    (Matrix.GeneralLinearGroup.mkFinTwo a b c d hdet : Matrix (Fin 2) (Fin 2) F).det =
      a * d - b * c := by
  simp [Matrix.det_fin_two]

private lemma mkFinTwo_ne_one_of_c_ne_zero {F : Type*} [Field F] {a b c d : F}
    (hdet : IsUnit (a * d - b * c)) (hc : c ≠ 0) : mkFinTwo a b c d hdet ≠ 1 := by
  rw [mkFinTwo_def, ne_eq, Matrix.ProjGenLinGroup.mk_eq_one,
    Matrix.GeneralLinearGroup.mem_center_iff_entries]
  rintro ⟨_, hc', _⟩; exact hc (by simpa using hc')

private lemma mkFinTwo_ne_one_of_b_ne_zero {F : Type*} [Field F] {a b c d : F}
    (hdet : IsUnit (a * d - b * c)) (hb : b ≠ 0) : mkFinTwo a b c d hdet ≠ 1 := by
  rw [mkFinTwo_def, ne_eq, Matrix.ProjGenLinGroup.mk_eq_one,
    Matrix.GeneralLinearGroup.mem_center_iff_entries]
  rintro ⟨hb', _, _⟩; exact hb (by simpa using hb')

private lemma quantT_sq_ne_one : quantT ^ 2 ≠ 1 := by
  rw [quantT_def, sq, mkFinTwo_mul]
  refine mkFinTwo_ne_one_of_b_ne_zero _ fun hb ↦ ratFunc_X_ne_C ℂ (-1) ?_
  simpa using eq_neg_of_add_eq_zero_left
    (by linear_combination hb : (RatFunc.X : RatFunc ℂ) + 1 = 0)

private lemma quantT_pow_three_ne_one : quantT ^ 3 ≠ 1 := by
  rw [quantT_def, show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, sq, mkFinTwo_mul]
  rw [mkFinTwo_mul]
  refine mkFinTwo_ne_one_of_b_ne_zero _ fun hb ↦ ?_
  have hcyc : (RatFunc.X : RatFunc ℂ) ^ 2 + RatFunc.X + 1 = 0 := by linear_combination hb
  have hpoly : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℂ) = 0 :=
    RatFunc.algebraMap_injective ℂ (by simpa [RatFunc.algebraMap_X] using hcyc)
  exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrArg (Polynomial.eval (0 : ℂ)) hpoly)

private lemma quantT_mul_caseTwo_ne_one {B C : RatFunc ℂ}
    (hdet : IsUnit ((RatFunc.X + C) * (-1) - (RatFunc.X * B - 1) * C)) :
    mkFinTwo (RatFunc.X + C) (RatFunc.X * B - 1) C (-1) hdet ≠ 1 := by
  rw [mkFinTwo_def, ne_eq, Matrix.ProjGenLinGroup.mk_eq_one,
    Matrix.GeneralLinearGroup.mem_center_iff_entries]
  rintro ⟨_, hc', had'⟩
  have hc0 : C = 0 := by simpa using hc'
  have hq : (RatFunc.X : RatFunc ℂ) = -1 := by
    have hdiag : (RatFunc.X : RatFunc ℂ) + C = -1 := by simpa using had'
    linear_combination hdiag - hc0
  exact ratFunc_X_ne_C ℂ (-1) (by simpa using hq)

/-- Complete parameterized classification of representations `Ψ : PSL(2, ℤ) →* PGL(2, RatFunc ℂ)`
satisfying `Ψ pslT = quantT` (Theorem 2.1, Cases I and II). -/
theorem pslT_eq_quantT_iff (Ψ : PSL(2, ℤ) →* PGL(2, RatFunc ℂ)) :
    Ψ pslT = quantT ↔
      Ψ = mgoPSLRep ∨
        (Ψ pslT = quantT ∧
          ∃ (B C : RatFunc ℂ) (hdet : IsUnit ((1 : RatFunc ℂ) * (-1) - B * C)),
            (RatFunc.X + C) ^ 2 - (RatFunc.X + C) + 1 + C * (RatFunc.X * B - 1) = 0 ∧
            Ψ pslS = mkFinTwo 1 B C (-1) hdet) := by
  constructor
  · intro hT
    have hS_sq : (Ψ pslS) ^ 2 = 1 := by rw [← map_pow, pslS_sq, map_one]
    have hTS_cube : (quantT * Ψ pslS) ^ 3 = 1 := by
      rw [← hT, ← map_mul, ← map_pow, pslT_mul_pslS_pow_three, map_one]
    induction hS : Ψ pslS using Matrix.ProjGenLinGroup.induction_on with | mk g =>
    rw [Matrix.ProjGenLinGroup.mk_eq_mkFinTwo] at hS ⊢
    set a : RatFunc ℂ := g 0 0; set b₀ : RatFunc ℂ := g 0 1
    set c₀ : RatFunc ℂ := g 1 0; set d : RatFunc ℂ := g 1 1
    have hdet₀ : IsUnit (a * d - b₀ * c₀) := by simpa [Matrix.det_fin_two] using g.det.isUnit
    have hS' : Ψ pslS = mkFinTwo a b₀ c₀ d hdet₀ := hS
    rw [hS', mkFinTwo_def, mk_sq_eq_one_iff] at hS_sq
    rcases hS_sq with hone | htr
    · rw [← mkFinTwo_def] at hone; rw [hS', hone, mul_one] at hTS_cube
      exact (quantT_pow_three_ne_one hTS_cube).elim
    · simp only [trace_mkFinTwo] at htr
      have hd : d = -a := eq_neg_of_add_eq_zero_right htr
      by_cases ha : a = 0
      · left
        have hd0 : d = 0 := by simp [hd, ha]
        have hbc : b₀ * c₀ ≠ 0 := by
          have hne := hdet₀.ne_zero; rwa [ha, hd0, zero_mul, zero_sub, neg_ne_zero] at hne
        have hb0 : b₀ ≠ 0 := (mul_ne_zero_iff.mp hbc).1
        have hc0 : c₀ ≠ 0 := (mul_ne_zero_iff.mp hbc).2
        set C : RatFunc ℂ := -c₀ / b₀
        have hC0 : C ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc0) hb0
        have hdetC : IsUnit ((0 : RatFunc ℂ) * 0 - (-1) * C) := by
          rw [zero_mul, zero_sub, neg_mul, neg_neg, one_mul]; exact hC0.isUnit
        have hSC : Ψ pslS = mkFinTwo 0 (-1) C 0 hdetC := by
          rw [hS']
          exact mkFinTwo_eq_of_scale hdet₀ hdetC (neg_ne_zero.mpr (inv_ne_zero hb0))
            (by rw [ha]; ring) (by field_simp [hb0])
            (by dsimp [C]; field_simp [hb0]) (by rw [hd0]; ring)
        have hTS_eq : quantT * Ψ pslS = mkFinTwo C (-RatFunc.X) C 0 (by
            rw [mul_zero, zero_sub, neg_mul, neg_neg]
            exact (mul_ne_zero RatFunc.X_ne_zero hC0).isUnit) := by
          rw [quantT_def, hSC, mkFinTwo_mul]
          exact mkFinTwo_eq_of_scale _ _ one_ne_zero (by ring) (by ring) (by ring) (by ring)
        rw [hTS_eq, mkFinTwo_def, mk_cube_eq_one_iff (by
          rw [← mkFinTwo_def]; exact mkFinTwo_ne_one_of_c_ne_zero _ hC0)] at hTS_cube
        simp only [trace_mkFinTwo, det_mkFinTwo] at hTS_cube
        have hCq : C = RatFunc.X := sub_eq_zero.mp ((mul_eq_zero.mp
          (by linear_combination hTS_cube : C * (C - RatFunc.X) = 0)).resolve_left hC0)
        refine MonoidHom.eq_of_eqOn_dense TauCeti.ModularGroup.closure_coe_S_coe_T ?_
        rintro _ (rfl | rfl)
        · rw [← pslS_def, mgoPSLRep_pslS, hSC, quantS_def]
          exact mkFinTwo_eq_of_scale _ _ one_ne_zero (by ring) (by ring) (by rw [hCq, mul_one])
            (by ring)
        · rw [← pslT_def, hT, mgoPSLRep_pslT]
      · right
        set B : RatFunc ℂ := b₀ / a; set C : RatFunc ℂ := c₀ / a
        have hdetBC : IsUnit ((1 : RatFunc ℂ) * (-1) - B * C) := by
          have hne := hdet₀.ne_zero; rw [hd] at hne
          have hdiv : (1 : RatFunc ℂ) * (-1) - B * C = (a * (-a) - b₀ * c₀) / a ^ 2 := by
            dsimp [B, C]; field_simp [ha]
          rw [hdiv]; exact (div_ne_zero hne (pow_ne_zero 2 ha)).isUnit
        have hSBC : Ψ pslS = mkFinTwo 1 B C (-1) hdetBC := by
          rw [hS']
          exact mkFinTwo_eq_of_scale hdet₀ hdetBC (inv_ne_zero ha)
            (by field_simp [ha]) (by dsimp [B]; field_simp [ha])
            (by dsimp [C]; field_simp [ha]) (by rw [hd]; field_simp [ha])
        have hTS_eq : quantT * Ψ pslS =
            mkFinTwo (RatFunc.X + C) (RatFunc.X * B - 1) C (-1) (by
              convert (show IsUnit (RatFunc.X : RatFunc ℂ) by
                simpa using RatFunc.X_ne_zero.isUnit).mul hdetBC using 1; ring) := by
          rw [quantT_def, hSBC, mkFinTwo_mul]
          exact mkFinTwo_eq_of_scale _ _ one_ne_zero (by ring) (by ring) (by ring) (by ring)
        rw [hTS_eq, mkFinTwo_def, mk_cube_eq_one_iff (by
          rw [← mkFinTwo_def]; exact quantT_mul_caseTwo_ne_one _)] at hTS_cube
        simp only [trace_mkFinTwo, det_mkFinTwo] at hTS_cube
        exact ⟨hT, B, C, hdetBC, by linear_combination hTS_cube, hS.symm.trans hSBC⟩
  · rintro (rfl | ⟨hT, _⟩); exacts [mgoPSLRep_pslT, hT]

/-- Non-standard Case-II involution `[[1, -(q + 1)], [1, -1]]` in `PGL(2, RatFunc ℂ)` with
`v = C(q B - 1) = -(q^2 + q + 1) ≠ 0`. -/
noncomputable def quantConjTS : PGL(2, RatFunc ℂ) :=
  mkFinTwo 1 (-((RatFunc.X : RatFunc ℂ) + 1)) 1 (-1) (by
    rw [show (1 : RatFunc ℂ) * (-1) - (-(RatFunc.X + 1)) * 1 = RatFunc.X by ring]
    simpa using RatFunc.X_ne_zero.isUnit)

/-- Explicit definition of `ModularGroup.quantConjTS`. -/
theorem quantConjTS_def :
    quantConjTS = mkFinTwo 1 (-((RatFunc.X : RatFunc ℂ) + 1)) 1 (-1) (by
      rw [show (1 : RatFunc ℂ) * (-1) - (-(RatFunc.X + 1)) * 1 = RatFunc.X by ring]
      simpa using RatFunc.X_ne_zero.isUnit) := by rfl

@[simp, grind =] theorem quantConjTS_sq : quantConjTS ^ 2 = 1 := by
  rw [quantConjTS_def, mkFinTwo_def, mk_sq_eq_one_iff]; right; simp

@[simp, grind =] theorem quantT_mul_quantConjTS_pow_three : (quantT * quantConjTS) ^ 3 = 1 := by
  have hprod : quantT * quantConjTS =
      mkFinTwo ((RatFunc.X : RatFunc ℂ) + 1) (-((RatFunc.X : RatFunc ℂ) ^ 2 + RatFunc.X + 1))
        1 (-1) (by
          rw [show ((RatFunc.X : RatFunc ℂ) + 1) * (-1) -
            (-((RatFunc.X : RatFunc ℂ) ^ 2 + RatFunc.X + 1)) * 1 = RatFunc.X ^ 2 by ring]
          exact (pow_ne_zero 2 RatFunc.X_ne_zero).isUnit) := by
    rw [quantT_def, quantConjTS_def, mkFinTwo_mul]
    exact mkFinTwo_eq_of_scale _ _ one_ne_zero (by ring) (by ring) (by ring) (by ring)
  rw [hprod, mkFinTwo_def, mk_cube_eq_one_iff (by
    rw [← mkFinTwo_def]; exact mkFinTwo_ne_one_of_c_ne_zero _ one_ne_zero)]
  simp only [trace_mkFinTwo, det_mkFinTwo]; ring

/-- Explicit Case-II representation `PSL(2, ℤ) →* PGL(2, RatFunc ℂ)` with `pslT ↦ quantT` and
`pslS ↦ [[1, -(q + 1)], [1, -1]]` (`v = -(q^2 + q + 1) ≠ 0`). -/
noncomputable def mgoConjTPSLRep : PSL(2, ℤ) →* PGL(2, RatFunc ℂ) :=
  psl2zLiftST quantConjTS quantT quantConjTS_sq quantT_mul_quantConjTS_pow_three

/-- Explicit definition of `ModularGroup.mgoConjTPSLRep`. -/
theorem mgoConjTPSLRep_def :
    mgoConjTPSLRep =
      psl2zLiftST quantConjTS quantT quantConjTS_sq quantT_mul_quantConjTS_pow_three := by rfl

@[simp, grind =] theorem mgoConjTPSLRep_pslS : mgoConjTPSLRep pslS = quantConjTS := by
  rw [mgoConjTPSLRep_def, psl2zLiftST_pslS]

@[simp, grind =] theorem mgoConjTPSLRep_pslT : mgoConjTPSLRep pslT = quantT := by
  rw [mgoConjTPSLRep_def, psl2zLiftST_pslT]

/-- `mgoConjTPSLRep` is distinct from `mgoPSLRep`, `conjPSLRepPlus`, and `conjPSLRepMinus`. -/
theorem mgoConjTPSLRep_ne_three :
    mgoConjTPSLRep ≠ mgoPSLRep ∧ mgoConjTPSLRep ≠ conjPSLRepPlus ∧
      mgoConjTPSLRep ≠ conjPSLRepMinus := by
  have hneg : -((RatFunc.X : RatFunc ℂ) + 1) ≠ (RatFunc.X : RatFunc ℂ)⁻¹ := by
    intro h
    have hmul : (RatFunc.X : RatFunc ℂ) ^ 2 + RatFunc.X + 1 = 0 := by
      have h' := congrArg (fun z : RatFunc ℂ ↦ RatFunc.X * z) h
      rw [mul_inv_cancel₀ RatFunc.X_ne_zero] at h'; linear_combination -h'
    have hpoly : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℂ) = 0 :=
      RatFunc.algebraMap_injective ℂ (by simpa [RatFunc.algebraMap_X] using hmul)
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrArg (Polynomial.eval (0 : ℂ)) hpoly)
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hs := congrArg (fun φ : PSL(2, ℤ) →* PGL(2, RatFunc ℂ) ↦ φ pslS) h
    rw [mgoConjTPSLRep_pslS, mgoPSLRep_pslS, quantConjTS_def, quantS_def,
      mkFinTwo_eq_mkFinTwo_iff] at hs
    rcases hs with ⟨u, ha, _, _, _⟩; exact u.ne_zero (by linear_combination ha)
  · intro h
    have hs := congrArg (fun φ : PSL(2, ℤ) →* PGL(2, RatFunc ℂ) ↦ φ pslS) h
    rw [mgoConjTPSLRep_pslS, conjPSLRepPlus_pslS, quantConjTS_def, quantSPlus_def,
      mkFinTwo_eq_mkFinTwo_iff] at hs
    rcases hs with ⟨u, ha, hb, _, _⟩
    have hu : (u : RatFunc ℂ) = 1 := by linear_combination ha
    rw [hu, mul_one] at hb; exact hneg hb
  · intro h
    have hs := congrArg (fun φ : PSL(2, ℤ) →* PGL(2, RatFunc ℂ) ↦ φ pslS) h
    rw [mgoConjTPSLRep_pslS, conjPSLRepMinus_pslS, quantConjTS_def, quantSMinus_def,
      mkFinTwo_eq_mkFinTwo_iff] at hs
    rcases hs with ⟨u, ha, hb, _, _⟩
    have hu : (u : RatFunc ℂ) = 1 := by linear_combination ha
    rw [hu, mul_one] at hb; exact hneg hb

/-- Sharp three-representation characterization (Theorem 2.1): among representations
`Ψ : PSL(2, ℤ) →* PGL(2, RatFunc ℂ)` with `Ψ pslT = quantT` whose Case-II generator
`[[1, B], [C, -1]]` satisfies `RatFunc.X * B - 1 = 0` (`v = 0`), `Ψ` is one of `mgoPSLRep`,
`conjPSLRepPlus`, or `conjPSLRepMinus`. -/
theorem eq_mgoPSLRep_or_conjPSLRep_of_pslT_eq_quantT_of_upperRight_eq_inv
    {Ψ : PSL(2, ℤ) →* PGL(2, RatFunc ℂ)} (hT : Ψ pslT = quantT)
    (hcase : Ψ = mgoPSLRep ∨
      ∃ (B C : RatFunc ℂ) (hdet : IsUnit ((1 : RatFunc ℂ) * (-1) - B * C)),
        RatFunc.X * B - 1 = 0 ∧ Ψ pslS = mkFinTwo 1 B C (-1) hdet) :
    Ψ = mgoPSLRep ∨ Ψ = conjPSLRepPlus ∨ Ψ = conjPSLRepMinus := by
  rcases hcase with rfl | ⟨B, C, hdet, hB1, hS⟩
  · exact Or.inl rfl
  · right
    have hBinv : B = (RatFunc.X : RatFunc ℂ)⁻¹ :=
      (inv_eq_of_mul_eq_one_right (sub_eq_zero.mp hB1)).symm
    have hTS_cube : (quantT * Ψ pslS) ^ 3 = 1 := by
      rw [← hT, ← map_mul, ← map_pow, pslT_mul_pslS_pow_three, map_one]
    have hTS_eq : quantT * Ψ pslS =
        mkFinTwo (RatFunc.X + C) (RatFunc.X * B - 1) C (-1) (by
          convert (show IsUnit (RatFunc.X : RatFunc ℂ) by
            simpa using RatFunc.X_ne_zero.isUnit).mul hdet using 1; ring) := by
      rw [quantT_def, hS, mkFinTwo_mul]
      exact mkFinTwo_eq_of_scale _ _ one_ne_zero (by ring) (by ring) (by ring) (by ring)
    rw [hTS_eq, mkFinTwo_def, mk_cube_eq_one_iff (by
      rw [← mkFinTwo_def]; exact quantT_mul_caseTwo_ne_one _)] at hTS_cube
    simp only [trace_mkFinTwo, det_mkFinTwo] at hTS_cube
    have hquad : (RatFunc.X + C) ^ 2 - (RatFunc.X + C) + 1 = 0 := by
      linear_combination hTS_cube - C * hB1
    rcases RatFunc.sq_sub_add_one_eq_zero_iff.mp hquad with hplus | hminus
    · left
      have hC : C = -RatFunc.X + RatFunc.C Complex.sixthRootOmega := by linear_combination hplus
      refine MonoidHom.eq_of_eqOn_dense TauCeti.ModularGroup.closure_coe_S_coe_T ?_
      rintro _ (rfl | rfl)
      · rw [← pslS_def, hS, conjPSLRepPlus_pslS, quantSPlus_def]
        exact mkFinTwo_eq_of_scale _ _ one_ne_zero (by ring) (by rw [hBinv, mul_one])
          (by rw [hC, mul_one]) (by ring)
      · rw [← pslT_def, hT, conjPSLRepPlus_pslT]
    · right
      have hC : C = -RatFunc.X + RatFunc.C Complex.sixthRootOmega⁻¹ := by
        linear_combination hminus
      refine MonoidHom.eq_of_eqOn_dense TauCeti.ModularGroup.closure_coe_S_coe_T ?_
      rintro _ (rfl | rfl)
      · rw [← pslS_def, hS, conjPSLRepMinus_pslS, quantSMinus_def]
        exact mkFinTwo_eq_of_scale _ _ one_ne_zero (by ring) (by rw [hBinv, mul_one])
          (by rw [hC, mul_one]) (by ring)
      · rw [← pslT_def, hT, conjPSLRepMinus_pslT]

private lemma eq_quantV_of_relations {v : PGL(2, RatFunc ℂ)}
    (hv : v ^ 2 = 1) (htv : (quantT * v) ^ 2 = 1) (hsv : (quantS * v) ^ 2 = 1) :
    v = quantV := by
  induction v using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  rw [Matrix.ProjGenLinGroup.mk_eq_mkFinTwo] at hv htv hsv ⊢
  set a : RatFunc ℂ := g 0 0; set b₀ : RatFunc ℂ := g 0 1
  set c₀ : RatFunc ℂ := g 1 0; set d : RatFunc ℂ := g 1 1
  have hdet₀ : IsUnit (a * d - b₀ * c₀) := by simpa [Matrix.det_fin_two] using g.det.isUnit
  rw [mkFinTwo_def, mk_sq_eq_one_iff] at hv
  rcases hv with hone | htr
  · rw [← mkFinTwo_def] at hone; rw [hone, mul_one] at htv; exact (quantT_sq_ne_one htv).elim
  · simp only [trace_mkFinTwo] at htr
    have hd : d = -a := eq_neg_of_add_eq_zero_right htr
    have ha : a ≠ 0 := by
      intro ha0
      have hd0 : d = 0 := by simp [hd, ha0]
      have hbc : b₀ * c₀ ≠ 0 := by
        have hne := hdet₀.ne_zero; rwa [ha0, hd0, zero_mul, zero_sub, neg_ne_zero] at hne
      have hb0 : b₀ ≠ 0 := (mul_ne_zero_iff.mp hbc).1
      have hc0 : c₀ ≠ 0 := (mul_ne_zero_iff.mp hbc).2
      set C : RatFunc ℂ := c₀ / b₀
      have hC0 : C ≠ 0 := div_ne_zero hc0 hb0
      have hscale : mkFinTwo a b₀ c₀ d hdet₀ = mkFinTwo 0 1 C 0 (by
          rw [zero_mul, zero_sub, one_mul]; exact (neg_ne_zero.mpr hC0).isUnit) :=
        mkFinTwo_eq_of_scale hdet₀ _ (inv_ne_zero hb0)
          (by rw [ha0]; ring) (by field_simp [hb0])
          (by dsimp [C]; field_simp [hb0]) (by rw [hd0]; ring)
      have htv_prod : quantT * mkFinTwo a b₀ c₀ d hdet₀ =
          mkFinTwo C RatFunc.X C 0 (by
            rw [mul_zero, zero_sub]
            exact (neg_ne_zero.mpr (mul_ne_zero RatFunc.X_ne_zero hC0)).isUnit) := by
        rw [hscale, quantT_def, mkFinTwo_mul]
        exact mkFinTwo_eq_of_scale _ _ one_ne_zero (by ring) (by ring) (by ring) (by ring)
      rw [htv_prod, mkFinTwo_def, mk_sq_eq_one_iff] at htv
      rcases htv with h1 | htr'
      · rw [← mkFinTwo_def] at h1; exact (mkFinTwo_ne_one_of_c_ne_zero _ hC0 h1).elim
      · simp only [trace_mkFinTwo] at htr'; exact hC0 (by simpa using htr')
    set B : RatFunc ℂ := b₀ / a; set C : RatFunc ℂ := c₀ / a
    have hdetBC : IsUnit ((1 : RatFunc ℂ) * (-1) - B * C) := by
      have hne := hdet₀.ne_zero; rw [hd] at hne
      have hdiv : (1 : RatFunc ℂ) * (-1) - B * C = (a * (-a) - b₀ * c₀) / a ^ 2 := by
        dsimp [B, C]; field_simp [ha]
      rw [hdiv]; exact (div_ne_zero hne (pow_ne_zero 2 ha)).isUnit
    have hscale : mkFinTwo a b₀ c₀ d hdet₀ = mkFinTwo 1 B C (-1) hdetBC :=
      mkFinTwo_eq_of_scale hdet₀ hdetBC (inv_ne_zero ha)
        (by field_simp [ha]) (by dsimp [B]; field_simp [ha])
        (by dsimp [C]; field_simp [ha]) (by rw [hd]; field_simp [ha])
    have htv_prod : quantT * mkFinTwo a b₀ c₀ d hdet₀ =
        mkFinTwo (RatFunc.X + C) (RatFunc.X * B - 1) C (-1) (by
          convert (show IsUnit (RatFunc.X : RatFunc ℂ) by
            simpa using RatFunc.X_ne_zero.isUnit).mul hdetBC using 1; ring) := by
      rw [hscale, quantT_def, mkFinTwo_mul]
      exact mkFinTwo_eq_of_scale _ _ one_ne_zero (by ring) (by ring) (by ring) (by ring)
    rw [htv_prod, mkFinTwo_def, mk_sq_eq_one_iff] at htv
    have hC : C = 1 - RatFunc.X := by
      rcases htv with h1 | htr'
      · rw [← mkFinTwo_def] at h1; exact (quantT_mul_caseTwo_ne_one _ h1).elim
      · simp only [trace_mkFinTwo] at htr'; linear_combination htr'
    have hsv_prod : quantS * mkFinTwo a b₀ c₀ d hdet₀ =
        mkFinTwo (-C) 1 RatFunc.X (RatFunc.X * B) (by
          convert (show IsUnit (RatFunc.X : RatFunc ℂ) by
            simpa using RatFunc.X_ne_zero.isUnit).mul hdetBC using 1; ring) := by
      rw [hscale, quantS_def, mkFinTwo_mul]
      exact mkFinTwo_eq_of_scale _ _ one_ne_zero (by ring) (by ring) (by ring) (by ring)
    rw [hsv_prod, mkFinTwo_def, mk_sq_eq_one_iff] at hsv
    have hB : B = (1 - RatFunc.X) / RatFunc.X := by
      rcases hsv with h1 | htr'
      · rw [← mkFinTwo_def] at h1; exact (mkFinTwo_ne_one_of_b_ne_zero _ one_ne_zero h1).elim
      · simp only [trace_mkFinTwo] at htr'
        rw [eq_div_iff RatFunc.X_ne_zero, mul_comm]; linear_combination htr' + hC
    rw [hscale, quantV_eq_mkFinTwo_div]
    exact mkFinTwo_eq_of_scale hdetBC _ one_ne_zero (by ring) (by rw [hB, mul_one])
      (by rw [hC, mul_one]) (by ring)

/-- `mgoPGLRep` is the unique homomorphism `PGL(2, ℤ) →* PGL(2, RatFunc ℂ)` extending
`mgoPSLRep` along `toPGL` (Theorem 2.1). -/
theorem existsUnique_pgl2z_extending_mgoPSLRep :
    ∃! Φ : PGL(2, ℤ) →* PGL(2, RatFunc ℂ), Φ.comp toPGL = mgoPSLRep := by
  refine ⟨mgoPGLRep, mgoPGLRep_comp_toPGL, fun Φ hΦ ↦ ?_⟩
  obtain ⟨hcond, huniq⟩ := existsUnique_monoidHom_pgl2z_extending mgoPSLRep (Φ pglV)
  obtain ⟨hv, htv, hsv⟩ := hcond.mp ⟨Φ, hΦ, rfl⟩
  rw [mgoPSLRep_pslT] at htv; rw [mgoPSLRep_pslS] at hsv
  have hV : Φ pglV = quantV := eq_quantV_of_relations hv htv hsv
  exact (huniq hv (by rwa [mgoPSLRep_pslT]) (by rwa [mgoPSLRep_pslS])).unique
    ⟨hΦ, rfl⟩ ⟨mgoPGLRep_comp_toPGL, by rw [mgoPGLRep_pglV, hV]⟩

/-- `conjPGLRepPlus` is the unique homomorphism `PGL(2, ℤ) →* PGL(2, RatFunc ℂ)` extending
`conjPSLRepPlus` along `toPGL` (Theorem 2.1). -/
theorem existsUnique_pgl2z_extending_conjPSLRepPlus :
    ∃! Φ : PGL(2, ℤ) →* PGL(2, RatFunc ℂ), Φ.comp toPGL = conjPSLRepPlus := by
  refine ⟨conjPGLRepPlus, conjPGLRepPlus_comp_toPGL, fun Φ hΦ ↦ ?_⟩
  have hconj : ((MulAut.conj conjNPlus : PGL(2, RatFunc ℂ) →* PGL(2, RatFunc ℂ)).comp Φ).comp
      toPGL = mgoPSLRep := by
    rw [MonoidHom.comp_assoc, hΦ, conj_conjNPlus_comp_conjPSLRepPlus]
  have heq : (MulAut.conj conjNPlus : PGL(2, RatFunc ℂ) →* PGL(2, RatFunc ℂ)).comp Φ =
      mgoPGLRep := existsUnique_pgl2z_extending_mgoPSLRep.unique hconj mgoPGLRep_comp_toPGL
  ext g
  exact (MulAut.conj conjNPlus).injective
    ((DFunLike.congr_fun heq g).trans (conj_conjNPlus_conjPGLRepPlus g).symm)

/-- `conjPGLRepMinus` is the unique homomorphism `PGL(2, ℤ) →* PGL(2, RatFunc ℂ)` extending
`conjPSLRepMinus` along `toPGL` (Theorem 2.1). -/
theorem existsUnique_pgl2z_extending_conjPSLRepMinus :
    ∃! Φ : PGL(2, ℤ) →* PGL(2, RatFunc ℂ), Φ.comp toPGL = conjPSLRepMinus := by
  refine ⟨conjPGLRepMinus, conjPGLRepMinus_comp_toPGL, fun Φ hΦ ↦ ?_⟩
  have hconj : ((MulAut.conj conjNMinus : PGL(2, RatFunc ℂ) →* PGL(2, RatFunc ℂ)).comp Φ).comp
      toPGL = mgoPSLRep := by
    rw [MonoidHom.comp_assoc, hΦ, conj_conjNMinus_comp_conjPSLRepMinus]
  have heq : (MulAut.conj conjNMinus : PGL(2, RatFunc ℂ) →* PGL(2, RatFunc ℂ)).comp Φ =
      mgoPGLRep := existsUnique_pgl2z_extending_mgoPSLRep.unique hconj mgoPGLRep_comp_toPGL
  ext g
  exact (MulAut.conj conjNMinus).injective
    ((DFunLike.congr_fun heq g).trans (conj_conjNMinus_conjPGLRepMinus g).symm)

/-! ### 3. Table 1 projective determinants and image subgroups -/

/-- The indeterminate `q = RatFunc.X` as a unit in `(RatFunc ℂ)ˣ`. -/
noncomputable def ratFuncXUnit : (RatFunc ℂ)ˣ :=
  Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero

/-- The polynomial `-q^2 + q - 1` as a unit in `(RatFunc ℂ)ˣ`. -/
noncomputable def ratFuncNegCycUnit : (RatFunc ℂ)ˣ :=
  Units.mk0 (-((RatFunc.X : RatFunc ℂ) ^ 2 - RatFunc.X + 1))
    (neg_ne_zero.mpr (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ))

/-- The polynomial `q^2 - q + 1` as a unit in `(RatFunc ℂ)ˣ`. -/
noncomputable def ratFuncCycUnit : (RatFunc ℂ)ˣ :=
  Units.mk0 ((RatFunc.X : RatFunc ℂ) ^ 2 - RatFunc.X + 1) (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)

/-- The primitive sixth root of unity `ω` as a unit in `(RatFunc ℂ)ˣ`. -/
noncomputable def ratFuncOmegaUnit : (RatFunc ℂ)ˣ :=
  Units.mk0 (RatFunc.C Complex.sixthRootOmega)
    (by simp [Complex.sixthRootOmega_ne_zero])

private lemma detClass_mk_eq_of_sq {u₁ u₂ w : (RatFunc ℂ)ˣ} (hw : u₂ = u₁ * w ^ 2) :
    (QuotientGroup.mk u₁ :
        (RatFunc ℂ)ˣ ⧸ (powMonoidHom (α := (RatFunc ℂ)ˣ) (Fintype.card (Fin 2))).range) =
      QuotientGroup.mk u₂ := by
  rw [hw, QuotientGroup.mk_mul, eq_comm, mul_eq_left, QuotientGroup.eq_one_iff]; exact ⟨w, rfl⟩

/-- Since `-1 = I^2` in `ℂ`, `-q^2 + q - 1` and `q^2 - q + 1` define the same square class in
`(RatFunc ℂ)ˣ ⧸ ((RatFunc ℂ)ˣ)²`. -/
theorem detClass_mk_ratFuncNegCycUnit :
    (QuotientGroup.mk ratFuncNegCycUnit :
        (RatFunc ℂ)ˣ ⧸ (powMonoidHom (α := (RatFunc ℂ)ˣ) (Fintype.card (Fin 2))).range) =
      QuotientGroup.mk ratFuncCycUnit := by
  refine detClass_mk_eq_of_sq (w := Units.mk0 (RatFunc.C Complex.I)
    (by simp [Complex.I_ne_zero])) (Units.ext ?_)
  simp only [ratFuncCycUnit, ratFuncNegCycUnit, Units.val_mul, Units.val_mk0, sq, ← map_mul,
    Complex.I_mul_I, map_neg, map_one]; ring

private lemma detClass_mkFinTwo_eq {a b c d : RatFunc ℂ} (hdet : IsUnit (a * d - b * c))
    {u : (RatFunc ℂ)ˣ} (hu : a * d - b * c = u) :
    detClass (mkFinTwo a b c d hdet) = QuotientGroup.mk u := by
  rw [mkFinTwo_def, detClass_mk]; congr 1; exact Units.ext (by simp [Matrix.det_fin_two, hu])

/-- Table 1 projective determinant of `quantT`: `detClass quantT = [q]`. -/
theorem detClass_quantT : detClass quantT = QuotientGroup.mk ratFuncXUnit := by
  rw [quantT_def]; exact detClass_mkFinTwo_eq _ (by simp [ratFuncXUnit])

/-- Table 1 projective determinant of `quantS`: `detClass quantS = [q]`. -/
theorem detClass_quantS : detClass quantS = QuotientGroup.mk ratFuncXUnit := by
  rw [quantS_def]; exact detClass_mkFinTwo_eq _ (by simp [ratFuncXUnit])

/-- Table 1 projective determinant of `quantL`: `detClass quantL = 1`. -/
theorem detClass_quantL : detClass quantL = 1 := by
  rw [quantL_def, detClass_mkFinTwo_eq _ (u := 1) (by simp), QuotientGroup.mk_one]

/-- Table 1 projective determinant of `quantU`: `detClass quantU = [-q^2 + q - 1]`. -/
theorem detClass_quantU : detClass quantU = QuotientGroup.mk ratFuncNegCycUnit := by
  rw [quantU_def]; exact detClass_mkFinTwo_eq _ (by simp [ratFuncNegCycUnit]; ring)

/-- Projective determinant of `quantV = quantS * quantU`:
`detClass quantV = [q] * [-q^2 + q - 1]`. -/
theorem detClass_quantV :
    detClass quantV = QuotientGroup.mk ratFuncXUnit * QuotientGroup.mk ratFuncNegCycUnit := by
  have hV : quantV = quantS * quantU := by
    rw [← quantS_mul_quantV, ← mul_assoc, ← sq, quantS_sq, one_mul]
  rw [hV, map_mul, detClass_quantS, detClass_quantU]

/-- `detClass quantV` differs from `detClass quantU` because `q` is not a square in
`RatFunc ℂ`. -/
theorem detClass_quantV_ne_detClass_quantU : detClass quantV ≠ detClass quantU := by
  rw [detClass_quantV, detClass_quantU, ne_eq, mul_eq_right, QuotientGroup.eq_one_iff]
  rintro ⟨w, hw⟩
  have hsq : IsSquare (RatFunc.X : RatFunc ℂ) := ⟨(w : RatFunc ℂ), by
    have hval := congrArg Units.val hw
    simp only [powMonoidHom_apply, Fintype.card_fin, Units.val_pow_eq_pow_val, ratFuncXUnit,
      Units.val_mk0] at hval
    rw [← sq, ← hval]⟩
  rcases hsq with ⟨f, hf⟩
  have hclear : (RatFunc.X : RatFunc ℂ) *
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) f.denom *
        algebraMap (Polynomial ℂ) (RatFunc ℂ) f.denom) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) f.num *
        algebraMap (Polynomial ℂ) (RatFunc ℂ) f.num := by
    have hf' : (RatFunc.X : RatFunc ℂ) =
        (algebraMap (Polynomial ℂ) (RatFunc ℂ) f.num /
          algebraMap (Polynomial ℂ) (RatFunc ℂ) f.denom) *
        (algebraMap (Polynomial ℂ) (RatFunc ℂ) f.num /
          algebraMap (Polynomial ℂ) (RatFunc ℂ) f.denom) := by
      simpa only [RatFunc.num_div_denom] using hf
    rw [hf']; field_simp [f.denom_ne_zero]
  have hpoly : Polynomial.X * (f.denom * f.denom) = f.num * f.num :=
    RatFunc.algebraMap_injective ℂ (by simpa [RatFunc.algebraMap_X] using hclear)
  have hdeg := congrArg Polynomial.natDegree hpoly
  have hd0 : f.denom * f.denom ≠ 0 := mul_ne_zero f.denom_ne_zero f.denom_ne_zero
  rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hd0, Polynomial.natDegree_X,
    Polynomial.natDegree_mul f.denom_ne_zero f.denom_ne_zero] at hdeg
  by_cases hn0 : f.num = 0
  · simp [hn0, hd0] at hpoly
  · rw [Polynomial.natDegree_mul hn0 hn0] at hdeg; omega

/-- Table 1 projective determinant of `quantK`: `detClass quantK = [-q^2 + q - 1]`. -/
theorem detClass_quantK : detClass quantK = QuotientGroup.mk ratFuncNegCycUnit := by
  rw [quantK_def]; exact detClass_mkFinTwo_eq _ (by simp [ratFuncNegCycUnit]; ring)

/-- Table 1 projective determinant of `quantSPlus`: `detClass quantSPlus = [q]`. -/
theorem detClass_quantSPlus : detClass quantSPlus = QuotientGroup.mk ratFuncXUnit := by
  rw [quantSPlus_def]
  have hdet : (1 : RatFunc ℂ) * (-1) -
      (RatFunc.X : RatFunc ℂ)⁻¹ * (-RatFunc.X + RatFunc.C Complex.sixthRootOmega) =
      -RatFunc.C Complex.sixthRootOmega * (RatFunc.X : RatFunc ℂ)⁻¹ := by
    field_simp [RatFunc.X_ne_zero]; ring
  rw [detClass_mkFinTwo_eq _ (u := Units.mk0 (-RatFunc.C Complex.sixthRootOmega *
      (RatFunc.X : RatFunc ℂ)⁻¹) (by rw [← hdet]; exact (isUnit_det_conjS RatFunc.X_ne_zero
        ratFunc_C_sixthRootOmega_sq_sub_add_one).ne_zero)) hdet]
  refine (detClass_mk_eq_of_sq (w := Units.mk0
    (RatFunc.C (Complex.sixthRootOmega ^ 2) * (RatFunc.X : RatFunc ℂ)⁻¹)
    (mul_ne_zero (by simp [Complex.sixthRootOmega_ne_zero])
      (inv_ne_zero RatFunc.X_ne_zero))) (Units.ext ?_)).symm
  have hz : (Complex.sixthRootOmega ^ 2) ^ 2 = -Complex.sixthRootOmega := by
    rw [← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_add, pow_one, Complex.sixthRootOmega_cube]; ring
  rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_mk0, mul_pow,
    ← map_pow, hz, map_neg]
  dsimp [ratFuncXUnit]; field_simp [RatFunc.X_ne_zero]

/-- Table 1 projective determinant of `quantSMinus`: `detClass quantSMinus = [q]`. -/
theorem detClass_quantSMinus : detClass quantSMinus = QuotientGroup.mk ratFuncXUnit := by
  rw [quantSMinus_def]
  have hdet : (1 : RatFunc ℂ) * (-1) -
      (RatFunc.X : RatFunc ℂ)⁻¹ * (-RatFunc.X + RatFunc.C Complex.sixthRootOmega⁻¹) =
      -RatFunc.C Complex.sixthRootOmega⁻¹ * (RatFunc.X : RatFunc ℂ)⁻¹ := by
    field_simp [RatFunc.X_ne_zero]; ring
  rw [detClass_mkFinTwo_eq _ (u := Units.mk0 (-RatFunc.C Complex.sixthRootOmega⁻¹ *
      (RatFunc.X : RatFunc ℂ)⁻¹) (by rw [← hdet]; exact (isUnit_det_conjS RatFunc.X_ne_zero
        ratFunc_C_sixthRootOmega_inv_sq_sub_add_one).ne_zero)) hdet]
  refine (detClass_mk_eq_of_sq (w := Units.mk0
    (RatFunc.C ((Complex.sixthRootOmega⁻¹) ^ 2) * (RatFunc.X : RatFunc ℂ)⁻¹)
    (mul_ne_zero (by simp [Complex.sixthRootOmega_ne_zero])
      (inv_ne_zero RatFunc.X_ne_zero))) (Units.ext ?_)).symm
  have hcube : (Complex.sixthRootOmega⁻¹) ^ 3 = -1 := by
    rw [inv_pow, Complex.sixthRootOmega_cube]; norm_num
  have hz : ((Complex.sixthRootOmega⁻¹) ^ 2) ^ 2 = -Complex.sixthRootOmega⁻¹ := by
    rw [← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_add, pow_one, hcube]; ring
  rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_mk0, mul_pow,
    ← map_pow, hz, map_neg]
  dsimp [ratFuncXUnit]; field_simp [RatFunc.X_ne_zero]

/-- Table 1 projective determinant of `quantLPlus`: `detClass quantLPlus = 1`. -/
theorem detClass_quantLPlus : detClass quantLPlus = 1 := by
  rw [← quantT_mul_quantSPlus, map_mul, detClass_quantT, detClass_quantSPlus, ← sq,
    ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact ⟨ratFuncXUnit, rfl⟩

/-- Table 1 projective determinant of `quantLMinus`: `detClass quantLMinus = 1`. -/
theorem detClass_quantLMinus : detClass quantLMinus = 1 := by
  rw [← quantT_mul_quantSMinus, map_mul, detClass_quantT, detClass_quantSMinus, ← sq,
    ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact ⟨ratFuncXUnit, rfl⟩

/-- Table 1 projective determinant of `quantUPlus`: `detClass quantUPlus = [q^2 - q + 1]`. -/
theorem detClass_quantUPlus : detClass quantUPlus = QuotientGroup.mk ratFuncCycUnit := by
  rw [quantUPlus_def]
  have hcyc := ratFunc_C_sixthRootOmega_sq_sub_add_one
  have hdet : ((RatFunc.X : RatFunc ℂ) - RatFunc.C Complex.sixthRootOmega) *
      (-RatFunc.X + RatFunc.C Complex.sixthRootOmega) -
      (RatFunc.C Complex.sixthRootOmega + 1) *
        (RatFunc.X ^ 2 * RatFunc.C (Complex.sixthRootOmega ^ 2) + RatFunc.X) =
      (RatFunc.C Complex.sixthRootOmega⁻¹) * ((RatFunc.X : RatFunc ℂ) ^ 2 - RatFunc.X + 1) := by
    rw [map_pow, Complex.sixthRootOmega_inv, map_sub, map_one]
    linear_combination ((-RatFunc.C Complex.sixthRootOmega - 2) *
      (RatFunc.X : RatFunc ℂ) ^ 2 - 1) * hcyc
  rw [detClass_mkFinTwo_eq _ (u := Units.mk0 ((RatFunc.C Complex.sixthRootOmega⁻¹) *
      ((RatFunc.X : RatFunc ℂ) ^ 2 - RatFunc.X + 1)) (by
        rw [← hdet, map_pow]
        exact (isUnit_det_conjU (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ) hcyc).ne_zero)) hdet]
  refine (detClass_mk_eq_of_sq (w := Units.mk0 (RatFunc.C (Complex.I * Complex.sixthRootOmega))
    (by simp [Complex.I_ne_zero, Complex.sixthRootOmega_ne_zero])) (Units.ext ?_)).symm
  have hw2 : (Complex.I * Complex.sixthRootOmega) ^ 2 = Complex.sixthRootOmega⁻¹ := by
    rw [mul_pow, Complex.I_sq, Complex.sixthRootOmega_inv]
    linear_combination -Complex.sixthRootOmega_sq_sub_add_one
  rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_mk0, ← map_pow, hw2]
  dsimp [ratFuncCycUnit]; ring

/-- Table 1 projective determinant of `quantUMinus`: `detClass quantUMinus = [q^2 - q + 1]`. -/
theorem detClass_quantUMinus : detClass quantUMinus = QuotientGroup.mk ratFuncCycUnit := by
  rw [quantUMinus_def]
  have hcyc := ratFunc_C_sixthRootOmega_inv_sq_sub_add_one
  have hdet : ((RatFunc.X : RatFunc ℂ) - RatFunc.C Complex.sixthRootOmega⁻¹) *
      (-RatFunc.X + RatFunc.C Complex.sixthRootOmega⁻¹) -
      (RatFunc.C Complex.sixthRootOmega⁻¹ + 1) *
        (RatFunc.X ^ 2 * RatFunc.C ((Complex.sixthRootOmega⁻¹) ^ 2) + RatFunc.X) =
      (RatFunc.C Complex.sixthRootOmega) * ((RatFunc.X : RatFunc ℂ) ^ 2 - RatFunc.X + 1) := by
    rw [map_pow]
    rw [Complex.sixthRootOmega_inv, map_sub, map_one] at hcyc ⊢
    linear_combination ((-(1 - RatFunc.C Complex.sixthRootOmega) - 2) *
      (RatFunc.X : RatFunc ℂ) ^ 2 - 1) * hcyc
  rw [detClass_mkFinTwo_eq _ (u := Units.mk0 ((RatFunc.C Complex.sixthRootOmega) *
      ((RatFunc.X : RatFunc ℂ) ^ 2 - RatFunc.X + 1)) (by
        rw [← hdet, map_pow]
        exact (isUnit_det_conjU (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ) hcyc).ne_zero)) hdet]
  refine (detClass_mk_eq_of_sq (w := Units.mk0 (RatFunc.C (Complex.I * Complex.sixthRootOmega⁻¹))
    (by simp [Complex.I_ne_zero, Complex.sixthRootOmega_ne_zero])) (Units.ext ?_)).symm
  have hw2 : (Complex.I * Complex.sixthRootOmega⁻¹) ^ 2 = Complex.sixthRootOmega := by
    rw [mul_pow, Complex.I_sq, Complex.sixthRootOmega_inv]
    linear_combination -Complex.sixthRootOmega_sq_sub_add_one
  rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_mk0, ← map_pow, hw2]
  dsimp [ratFuncCycUnit]; ring

/-- Projective determinant of `quantVPlus = quantSPlus * quantUPlus`:
`detClass quantVPlus = [q] * [q^2 - q + 1]`. -/
theorem detClass_quantVPlus :
    detClass quantVPlus = QuotientGroup.mk ratFuncXUnit * QuotientGroup.mk ratFuncCycUnit := by
  have hV : quantVPlus = quantSPlus * quantUPlus := by
    rw [← quantSPlus_mul_quantVPlus, ← mul_assoc, ← sq, quantSPlus_sq, one_mul]
  rw [hV, map_mul, detClass_quantSPlus, detClass_quantUPlus]

/-- Projective determinant of `quantVMinus = quantSMinus * quantUMinus`:
`detClass quantVMinus = [q] * [q^2 - q + 1]`. -/
theorem detClass_quantVMinus :
    detClass quantVMinus = QuotientGroup.mk ratFuncXUnit * QuotientGroup.mk ratFuncCycUnit := by
  have hV : quantVMinus = quantSMinus * quantUMinus := by
    rw [← quantSMinus_mul_quantVMinus, ← mul_assoc, ← sq, quantSMinus_sq, one_mul]
  rw [hV, map_mul, detClass_quantSMinus, detClass_quantUMinus]

/-- Table 1 projective determinant of `quantKPlus`: `detClass quantKPlus = [q^2 - q + 1]`. -/
theorem detClass_quantKPlus : detClass quantKPlus = QuotientGroup.mk ratFuncCycUnit := by
  rw [← quantT_mul_quantVPlus, map_mul, detClass_quantT, detClass_quantVPlus, ← mul_assoc,
    ← sq, ← QuotientGroup.mk_pow, mul_eq_right, QuotientGroup.eq_one_iff]
  exact ⟨ratFuncXUnit, rfl⟩

/-- Table 1 projective determinant of `quantKMinus`: `detClass quantKMinus = [q^2 - q + 1]`. -/
theorem detClass_quantKMinus : detClass quantKMinus = QuotientGroup.mk ratFuncCycUnit := by
  rw [← quantT_mul_quantVMinus, map_mul, detClass_quantT, detClass_quantVMinus, ← mul_assoc,
    ← sq, ← QuotientGroup.mk_pow, mul_eq_right, QuotientGroup.eq_one_iff]
  exact ⟨ratFuncXUnit, rfl⟩

/-- Image subgroup `PSL₂(ℤ, q) := Ψ(PSL(2, ℤ)) ≤ PGL(2, RatFunc ℂ)`. -/
noncomputable def mgoPSLImage : Subgroup PGL(2, RatFunc ℂ) := mgoPSLRep.range
/-- Explicit definition of `ModularGroup.mgoPSLImage`. -/
theorem mgoPSLImage_def : mgoPSLImage = mgoPSLRep.range := by rfl

/-- Image subgroup `PGL₂(ℤ, q) := Ψ(PGL(2, ℤ)) ≤ PGL(2, RatFunc ℂ)`. -/
noncomputable def mgoPGLImage : Subgroup PGL(2, RatFunc ℂ) := mgoPGLRep.range
/-- Explicit definition of `ModularGroup.mgoPGLImage`. -/
theorem mgoPGLImage_def : mgoPGLImage = mgoPGLRep.range := by rfl

/-- Image subgroup `PSL₂^+(ℤ, q) := Ψ^+(PSL(2, ℤ)) ≤ PGL(2, RatFunc ℂ)`. -/
noncomputable def conjPSLPlusImage : Subgroup PGL(2, RatFunc ℂ) := conjPSLRepPlus.range
/-- Explicit definition of `ModularGroup.conjPSLPlusImage`. -/
theorem conjPSLPlusImage_def : conjPSLPlusImage = conjPSLRepPlus.range := by rfl

/-- Image subgroup `PSL₂^-(ℤ, q) := Ψ^-(PSL(2, ℤ)) ≤ PGL(2, RatFunc ℂ)`. -/
noncomputable def conjPSLMinusImage : Subgroup PGL(2, RatFunc ℂ) := conjPSLRepMinus.range
/-- Explicit definition of `ModularGroup.conjPSLMinusImage`. -/
theorem conjPSLMinusImage_def : conjPSLMinusImage = conjPSLRepMinus.range := by rfl

/-- Image subgroup `PGL₂^+(ℤ, q) := Ψ^+(PGL(2, ℤ)) ≤ PGL(2, RatFunc ℂ)`. -/
noncomputable def conjPGLPlusImage : Subgroup PGL(2, RatFunc ℂ) := conjPGLRepPlus.range
/-- Explicit definition of `ModularGroup.conjPGLPlusImage`. -/
theorem conjPGLPlusImage_def : conjPGLPlusImage = conjPGLRepPlus.range := by rfl

/-- Image subgroup `PGL₂^-(ℤ, q) := Ψ^-(PGL(2, ℤ)) ≤ PGL(2, RatFunc ℂ)`. -/
noncomputable def conjPGLMinusImage : Subgroup PGL(2, RatFunc ℂ) := conjPGLRepMinus.range
/-- Explicit definition of `ModularGroup.conjPGLMinusImage`. -/
theorem conjPGLMinusImage_def : conjPGLMinusImage = conjPGLRepMinus.range := by rfl

/-- Multiplicative subgroup `q^ℤ ≤ (RatFunc ℂ)ˣ`. -/
noncomputable def detSubgroupMgoPSL : Subgroup (RatFunc ℂ)ˣ := Subgroup.zpowers ratFuncXUnit

/-- Multiplicative subgroup `(-q^2 + q - 1)^ℤ q^ℤ ≤ (RatFunc ℂ)ˣ`. -/
noncomputable def detSubgroupMgoPGL : Subgroup (RatFunc ℂ)ˣ :=
  Subgroup.closure ({ratFuncNegCycUnit, ratFuncXUnit} : Set (RatFunc ℂ)ˣ)

/-- Multiplicative subgroup `ω^ℤ q^ℤ ≤ (RatFunc ℂ)ˣ`. -/
noncomputable def detSubgroupConjPSL : Subgroup (RatFunc ℂ)ˣ :=
  Subgroup.closure ({ratFuncOmegaUnit, ratFuncXUnit} : Set (RatFunc ℂ)ˣ)

/-- Multiplicative subgroup `ω^ℤ (-q^2 + q - 1)^ℤ q^ℤ ≤ (RatFunc ℂ)ˣ`. -/
noncomputable def detSubgroupConjPGL : Subgroup (RatFunc ℂ)ˣ :=
  Subgroup.closure ({ratFuncOmegaUnit, ratFuncNegCycUnit, ratFuncXUnit} : Set (RatFunc ℂ)ˣ)

/-- Subgroup of `PGL(2, RatFunc ℂ)` consisting of elements represented by an invertible `2 × 2`
matrix with polynomial entries in `R[q]` (`R : Subring ℂ`) and determinant in `D`. -/
noncomputable def polyDetSubgroup (R : Subring ℂ) (D : Subgroup (RatFunc ℂ)ˣ) :
    Subgroup PGL(2, RatFunc ℂ) where
  carrier := {g | ∃ M : GL (Fin 2) (RatFunc ℂ),
    Matrix.ProjGenLinGroup.mk M = g ∧
    (∀ i j, ∃ p : Polynomial ℂ, (∀ n, p.coeff n ∈ R) ∧
      (M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) p) ∧
    M.det ∈ D}
  one_mem' := by
    refine ⟨1, map_one _, fun i j ↦ ?_, by rw [map_one]; exact one_mem D⟩
    by_cases hij : i = j
    · subst hij
      refine ⟨1, fun n ↦ ?_, by simp⟩
      rcases eq_or_ne n 0 with rfl | hn
      · simp [R.one_mem]
      · simp [Polynomial.coeff_one, hn, R.zero_mem]
    · exact ⟨0, fun _ ↦ by simp [R.zero_mem], by simp [hij]⟩
  mul_mem' := by
    rintro _ _ ⟨M₁, rfl, hpoly₁, hdet₁⟩ ⟨M₂, rfl, hpoly₂, hdet₂⟩
    refine ⟨M₁ * M₂, map_mul _ _ _, fun i j ↦ ?_, by rw [map_mul]; exact mul_mem hdet₁ hdet₂⟩
    choose p₁ hp₁ hM₁ using hpoly₁; choose p₂ hp₂ hM₂ using hpoly₂
    refine ⟨p₁ i 0 * p₂ 0 j + p₁ i 1 * p₂ 1 j, fun n ↦ ?_, ?_⟩
    · rw [Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul]
      exact R.add_mem (Subring.sum_mem R fun k _ ↦ R.mul_mem (hp₁ i 0 k.1) (hp₂ 0 j k.2))
        (Subring.sum_mem R fun k _ ↦ R.mul_mem (hp₁ i 1 k.1) (hp₂ 1 j k.2))
    · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hM₁, hM₂, map_add, map_mul]
  inv_mem' := by
    rintro _ ⟨M, rfl, hpoly, hdet⟩
    set a := (M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 0
    set b := (M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 1
    set c := (M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 1 0
    set d := (M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 1 1
    have hdetM : IsUnit (d * a - (-b) * (-c)) := by
      have hm : d * a - (-b) * (-c) = (M.det : RatFunc ℂ) := by
        rw [show (M.det : RatFunc ℂ) = (M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det by simp,
          Matrix.det_fin_two]; dsimp [a, b, c, d]; ring
      rw [hm]; exact M.det.isUnit
    let Madj : GL (Fin 2) (RatFunc ℂ) := Matrix.GeneralLinearGroup.mkFinTwo d (-b) (-c) a hdetM
    refine ⟨Madj, ?_, fun i j ↦ ?_, ?_⟩
    · rw [Matrix.ProjGenLinGroup.mk_eq_mkFinTwo M, ← mkFinTwo_def, mkFinTwo_inv]
    · choose p hp hM using hpoly
      fin_cases i <;> fin_cases j
      · exact ⟨p 1 1, hp 1 1, by simp [Madj, d, hM]⟩
      · exact ⟨-p 0 1, fun n ↦ by simpa using R.neg_mem (hp 0 1 n), by simp [Madj, b, hM]⟩
      · exact ⟨-p 1 0, fun n ↦ by simpa using R.neg_mem (hp 1 0 n), by simp [Madj, c, hM]⟩
      · exact ⟨p 0 0, hp 0 0, by simp [Madj, a, hM]⟩
    · convert hdet using 1; apply Units.ext
      rw [show (Madj.det : RatFunc ℂ) = (Madj : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det by simp,
        show (M.det : RatFunc ℂ) = (M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det by simp,
        det_mkFinTwo, Matrix.det_fin_two]
      dsimp [a, b, c, d]; ring

private lemma mem_polyDetSubgroup_mkFinTwo {R : Subring ℂ} {D : Subgroup (RatFunc ℂ)ˣ}
    {a b c d : RatFunc ℂ} (hdet : IsUnit (a * d - b * c))
    (ha : ∃ p : Polynomial ℂ, (∀ n, p.coeff n ∈ R) ∧ a = algebraMap (Polynomial ℂ) (RatFunc ℂ) p)
    (hb : ∃ p : Polynomial ℂ, (∀ n, p.coeff n ∈ R) ∧ b = algebraMap (Polynomial ℂ) (RatFunc ℂ) p)
    (hc : ∃ p : Polynomial ℂ, (∀ n, p.coeff n ∈ R) ∧ c = algebraMap (Polynomial ℂ) (RatFunc ℂ) p)
    (hd : ∃ p : Polynomial ℂ, (∀ n, p.coeff n ∈ R) ∧ d = algebraMap (Polynomial ℂ) (RatFunc ℂ) p)
    (hu : hdet.unit ∈ D) :
    mkFinTwo a b c d hdet ∈ polyDetSubgroup R D := by
  refine ⟨Matrix.GeneralLinearGroup.mkFinTwo a b c d hdet, (mkFinTwo_def a b c d hdet).symm,
    fun i j ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;>
      simpa only [Matrix.GeneralLinearGroup.coe_mkFinTwo, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · convert hu using 1; apply Units.ext
    rw [IsUnit.unit_spec,
      show ((Matrix.GeneralLinearGroup.mkFinTwo a b c d hdet).det : RatFunc ℂ) =
        (Matrix.GeneralLinearGroup.mkFinTwo a b c d hdet :
          Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det by simp,
      det_mkFinTwo]

private lemma poly_int_mem (p : Polynomial ℤ) {x : RatFunc ℂ}
    (hx : x = algebraMap (Polynomial ℂ) (RatFunc ℂ) (p.map (Int.castRingHom ℂ))) :
    ∃ q : Polynomial ℂ, (∀ n, q.coeff n ∈ (Int.castRingHom ℂ).range) ∧
      x = algebraMap (Polynomial ℂ) (RatFunc ℂ) q :=
  ⟨p.map (Int.castRingHom ℂ), fun n ↦ by rw [Polynomial.coeff_map]; exact ⟨p.coeff n, rfl⟩, hx⟩

private lemma poly_eis_mem (p : Polynomial Complex.eisensteinSubring) {x : RatFunc ℂ}
    (hx : x = algebraMap (Polynomial ℂ) (RatFunc ℂ) (p.map Complex.eisensteinSubring.subtype)) :
    ∃ q : Polynomial ℂ, (∀ n, q.coeff n ∈ Complex.eisensteinSubring) ∧
      x = algebraMap (Polynomial ℂ) (RatFunc ℂ) q :=
  ⟨p.map Complex.eisensteinSubring.subtype,
    fun n ↦ by rw [Polynomial.coeff_map]; exact (p.coeff n).2, hx⟩

private lemma quantT_mem_polyDetSubgroup_int :
    quantT ∈ polyDetSubgroup (Int.castRingHom ℂ).range detSubgroupMgoPSL := by
  rw [quantT_def]
  refine mem_polyDetSubgroup_mkFinTwo _
    (poly_int_mem Polynomial.X (by simp [RatFunc.algebraMap_X]))
    (poly_int_mem 1 (by simp)) (poly_int_mem 0 (by simp)) (poly_int_mem 1 (by simp)) ?_
  have hu : (by simpa using RatFunc.X_ne_zero.isUnit :
      IsUnit ((RatFunc.X : RatFunc ℂ) * 1 - 1 * 0)).unit = ratFuncXUnit := by
    apply Units.ext; rw [IsUnit.unit_spec]; dsimp [ratFuncXUnit]; ring
  rw [hu]; exact Subgroup.mem_zpowers ratFuncXUnit

private lemma quantS_mem_polyDetSubgroup_int :
    quantS ∈ polyDetSubgroup (Int.castRingHom ℂ).range detSubgroupMgoPSL := by
  rw [quantS_def]
  refine mem_polyDetSubgroup_mkFinTwo _
    (poly_int_mem 0 (by simp)) (poly_int_mem (-1) (by simp))
    (poly_int_mem Polynomial.X (by simp [RatFunc.algebraMap_X])) (poly_int_mem 0 (by simp)) ?_
  have hu : (by simpa using RatFunc.X_ne_zero.isUnit :
      IsUnit ((0 : RatFunc ℂ) * 0 - (-1) * RatFunc.X)).unit = ratFuncXUnit := by
    apply Units.ext; rw [IsUnit.unit_spec]; dsimp [ratFuncXUnit]; ring
  rw [hu]; exact Subgroup.mem_zpowers ratFuncXUnit

private lemma quantV_mem_polyDetSubgroup_int :
    quantV ∈ polyDetSubgroup (Int.castRingHom ℂ).range detSubgroupMgoPGL := by
  rw [quantV_def]
  refine mem_polyDetSubgroup_mkFinTwo _
    (poly_int_mem Polynomial.X (by simp [RatFunc.algebraMap_X]))
    (poly_int_mem (1 - Polynomial.X) (by simp [RatFunc.algebraMap_X]))
    (poly_int_mem (Polynomial.X - Polynomial.X ^ 2) (by simp [RatFunc.algebraMap_X]))
    (poly_int_mem (-Polynomial.X) (by simp [RatFunc.algebraMap_X])) ?_
  have heq : (isUnit_det_mgoV RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)).unit =
      ratFuncNegCycUnit * ratFuncXUnit := by
    apply Units.ext; rw [IsUnit.unit_spec]; dsimp [ratFuncNegCycUnit, ratFuncXUnit]; ring
  rw [heq]; exact mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))

/-- `PSL₂(ℤ, q)` lies in the subgroup of `PGL(2, RatFunc ℂ)` represented by `ℤ[q]`-matrices with
determinant in `q^ℤ` (`arXiv:2509.06036v1`, line 775). -/
theorem mgoPSLImage_le_polyDetSubgroup :
    mgoPSLImage ≤ polyDetSubgroup (Int.castRingHom ℂ).range detSubgroupMgoPSL := by
  rw [mgoPSLImage_def, MonoidHom.range_eq_map, Subgroup.map_le_iff_le_comap,
    ← TauCeti.ModularGroup.closure_coe_S_coe_T, Subgroup.closure_le]
  rintro _ (rfl | rfl) <;> rw [SetLike.mem_coe, Subgroup.mem_comap]
  · rw [← pslS_def, mgoPSLRep_pslS]; exact quantS_mem_polyDetSubgroup_int
  · rw [← pslT_def, mgoPSLRep_pslT]; exact quantT_mem_polyDetSubgroup_int

/-- `PGL₂(ℤ, q)` lies in the subgroup of `PGL(2, RatFunc ℂ)` represented by `ℤ[q]`-matrices with
determinant in `(-q^2 + q - 1)^ℤ q^ℤ` (`arXiv:2509.06036v1`, line 805). -/
theorem mgoPGLImage_le_polyDetSubgroup :
    mgoPGLImage ≤ polyDetSubgroup (Int.castRingHom ℂ).range detSubgroupMgoPGL := by
  have hsub : detSubgroupMgoPSL ≤ detSubgroupMgoPGL :=
    Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
  have hpoly_sub : polyDetSubgroup (Int.castRingHom ℂ).range detSubgroupMgoPSL ≤
      polyDetSubgroup (Int.castRingHom ℂ).range detSubgroupMgoPGL := by
    rintro g ⟨M, hM, hp, hd⟩; exact ⟨M, hM, hp, hsub hd⟩
  rw [mgoPGLImage_def, MonoidHom.range_eq_map, Subgroup.map_le_iff_le_comap,
    ← closure_pglU_pglV_pglK, Subgroup.closure_le]
  rintro _ (rfl | rfl | rfl) <;> rw [SetLike.mem_coe, Subgroup.mem_comap]
  · rw [mgoPGLRep_pglU, ← quantS_mul_quantV]
    exact mul_mem (hpoly_sub quantS_mem_polyDetSubgroup_int) quantV_mem_polyDetSubgroup_int
  · rw [mgoPGLRep_pglV]; exact quantV_mem_polyDetSubgroup_int
  · rw [mgoPGLRep_pglK, ← quantT_mul_quantV]
    exact mul_mem (hpoly_sub quantT_mem_polyDetSubgroup_int) quantV_mem_polyDetSubgroup_int

private lemma quantT_mem_polyDetSubgroup_eis :
    quantT ∈ polyDetSubgroup Complex.eisensteinSubring detSubgroupConjPSL := by
  rw [quantT_def]
  refine mem_polyDetSubgroup_mkFinTwo _
    (poly_eis_mem Polynomial.X (by simp [RatFunc.algebraMap_X]))
    (poly_eis_mem 1 (by simp)) (poly_eis_mem 0 (by simp)) (poly_eis_mem 1 (by simp)) ?_
  have heq : (by simpa using RatFunc.X_ne_zero.isUnit :
      IsUnit ((RatFunc.X : RatFunc ℂ) * 1 - 1 * 0)).unit = ratFuncXUnit := by
    apply Units.ext; rw [IsUnit.unit_spec]; dsimp [ratFuncXUnit]; ring
  rw [heq]; exact Subgroup.subset_closure (by simp)

private lemma conjSAux_mem_polyDetSubgroup_eis {ζ : Complex.eisensteinSubring}
    (hz : (ζ : ℂ) ^ 2 - (ζ : ℂ) + 1 = 0)
    (hzC : (RatFunc.C (ζ : ℂ)) ^ 2 - RatFunc.C (ζ : ℂ) + 1 = 0) {k : ℤ}
    (hk : ratFuncOmegaUnit ^ k = Units.mk0 (-RatFunc.C (ζ : ℂ))
      (neg_ne_zero.mpr (by simp [cyc_ne_zero hz]))) :
    conjSAux (RatFunc.X : RatFunc ℂ) (RatFunc.C (ζ : ℂ)) RatFunc.X_ne_zero hzC ∈
      polyDetSubgroup Complex.eisensteinSubring detSubgroupConjPSL := by
  have hCz : RatFunc.C (ζ : ℂ) ≠ 0 := by simp [cyc_ne_zero hz]
  have hdet : IsUnit ((RatFunc.X : RatFunc ℂ) * (-RatFunc.X) -
      1 * ((-RatFunc.X + RatFunc.C (ζ : ℂ)) * RatFunc.X)) := by
    rw [show (RatFunc.X : RatFunc ℂ) * (-RatFunc.X) -
      1 * ((-RatFunc.X + RatFunc.C (ζ : ℂ)) * RatFunc.X) =
      -RatFunc.C (ζ : ℂ) * RatFunc.X by ring]
    exact (mul_ne_zero (neg_ne_zero.mpr hCz) RatFunc.X_ne_zero).isUnit
  have hS : conjSAux (RatFunc.X : RatFunc ℂ) (RatFunc.C (ζ : ℂ)) RatFunc.X_ne_zero hzC =
      mkFinTwo (RatFunc.X : RatFunc ℂ) 1
        ((-RatFunc.X + RatFunc.C (ζ : ℂ)) * RatFunc.X) (-RatFunc.X) hdet := by
    rw [conjSAux_def]
    exact mkFinTwo_eq_of_scale _ hdet RatFunc.X_ne_zero (by ring)
      (by field_simp [RatFunc.X_ne_zero]) (by ring) (by ring)
  rw [hS]
  refine mem_polyDetSubgroup_mkFinTwo hdet
    (poly_eis_mem Polynomial.X (by simp [RatFunc.algebraMap_X]))
    (poly_eis_mem 1 (by simp))
    (poly_eis_mem ((-Polynomial.X + Polynomial.C ζ) * Polynomial.X)
      (by simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]))
    (poly_eis_mem (-Polynomial.X) (by simp [RatFunc.algebraMap_X])) ?_
  have heq : hdet.unit = ratFuncOmegaUnit ^ k * ratFuncXUnit := by
    apply Units.ext; rw [IsUnit.unit_spec, Units.val_mul, hk]; dsimp [ratFuncXUnit]; ring
  rw [heq]
  exact mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) _) (Subgroup.subset_closure (by simp))

private lemma conjVAux_mem_polyDetSubgroup_eis {ζ : Complex.eisensteinSubring}
    (hz : (ζ : ℂ) ^ 2 - (ζ : ℂ) + 1 = 0)
    (hzC : (RatFunc.C (ζ : ℂ)) ^ 2 - RatFunc.C (ζ : ℂ) + 1 = 0) {k : ℤ}
    (hk : ratFuncOmegaUnit ^ k = Units.mk0 (-RatFunc.C (ζ : ℂ))
      (neg_ne_zero.mpr (by simp [cyc_ne_zero hz]))) :
    conjVAux (RatFunc.X : RatFunc ℂ) (RatFunc.C (ζ : ℂ)) RatFunc.X_ne_zero
      (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ) hzC ∈
      polyDetSubgroup Complex.eisensteinSubring detSubgroupConjPGL := by
  have hCz : RatFunc.C (ζ : ℂ) ≠ 0 := by simp [cyc_ne_zero hz]
  have hqz := cyc_sub_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ) hzC
  have hq_qz : (RatFunc.X : RatFunc ℂ) * (RatFunc.X - RatFunc.C (ζ : ℂ)) ≠ 0 :=
    mul_ne_zero RatFunc.X_ne_zero hqz
  have hdet : IsUnit (((RatFunc.X : RatFunc ℂ) * (RatFunc.X - RatFunc.C (ζ : ℂ))) *
      (-((RatFunc.X : RatFunc ℂ) * (RatFunc.X - RatFunc.C (ζ : ℂ)))) -
      ((RatFunc.X : RatFunc ℂ) + 1) *
        ((RatFunc.X : RatFunc ℂ) * (RatFunc.X - RatFunc.C (ζ : ℂ)) * (1 - RatFunc.X))) := by
    have hfac : ((RatFunc.X : RatFunc ℂ) * (RatFunc.X - RatFunc.C (ζ : ℂ))) *
        (-((RatFunc.X : RatFunc ℂ) * (RatFunc.X - RatFunc.C (ζ : ℂ)))) -
        ((RatFunc.X : RatFunc ℂ) + 1) *
          ((RatFunc.X : RatFunc ℂ) * (RatFunc.X - RatFunc.C (ζ : ℂ)) * (1 - RatFunc.X)) =
        (-RatFunc.C (ζ : ℂ)) * -((RatFunc.X : RatFunc ℂ) ^ 2 - RatFunc.X + 1) * RatFunc.X := by
      linear_combination -(RatFunc.X : RatFunc ℂ) ^ 2 * hzC
    rw [hfac]
    exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hCz)
      (neg_ne_zero.mpr (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ))) RatFunc.X_ne_zero).isUnit
  have hV : conjVAux (RatFunc.X : RatFunc ℂ) (RatFunc.C (ζ : ℂ)) RatFunc.X_ne_zero
      (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ) hzC =
      mkFinTwo ((RatFunc.X : RatFunc ℂ) * (RatFunc.X - RatFunc.C (ζ : ℂ)))
        ((RatFunc.X : RatFunc ℂ) + 1)
        ((RatFunc.X : RatFunc ℂ) * (RatFunc.X - RatFunc.C (ζ : ℂ)) * (1 - RatFunc.X))
        (-((RatFunc.X : RatFunc ℂ) * (RatFunc.X - RatFunc.C (ζ : ℂ)))) hdet := by
    rw [conjVAux_def]
    refine mkFinTwo_eq_of_scale _ hdet hq_qz (by ring) ?_ (by ring) (by ring)
    field_simp [RatFunc.X_ne_zero, hqz]
  rw [hV]
  refine mem_polyDetSubgroup_mkFinTwo hdet
    (poly_eis_mem (Polynomial.X * (Polynomial.X - Polynomial.C ζ))
      (by simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]))
    (poly_eis_mem (Polynomial.X + 1) (by simp [RatFunc.algebraMap_X]))
    (poly_eis_mem (Polynomial.X * (Polynomial.X - Polynomial.C ζ) * (1 - Polynomial.X))
      (by simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]))
    (poly_eis_mem (-(Polynomial.X * (Polynomial.X - Polynomial.C ζ)))
      (by simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C])) ?_
  have heq : hdet.unit = ratFuncOmegaUnit ^ k * ratFuncNegCycUnit * ratFuncXUnit := by
    apply Units.ext; rw [IsUnit.unit_spec, Units.val_mul, Units.val_mul, hk]
    dsimp [ratFuncNegCycUnit, ratFuncXUnit]; linear_combination -(RatFunc.X : RatFunc ℂ) ^ 2 * hzC
  rw [heq]
  exact mul_mem (mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) _)
    (Subgroup.subset_closure (by simp))) (Subgroup.subset_closure (by simp))

private lemma ratFuncOmegaUnit_pow_four :
    ratFuncOmegaUnit ^ (4 : ℤ) =
      Units.mk0 (-RatFunc.C Complex.sixthRootOmega)
        (neg_ne_zero.mpr (by simp [Complex.sixthRootOmega_ne_zero])) := by
  apply Units.ext; dsimp [ratFuncOmegaUnit]
  rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, zpow_ofNat, ← map_pow,
    show (4 : ℕ) = 3 + 1 by rfl, pow_add, pow_one, Complex.sixthRootOmega_cube]; simp

private lemma ratFuncOmegaUnit_pow_two :
    ratFuncOmegaUnit ^ (2 : ℤ) =
      Units.mk0 (-RatFunc.C Complex.sixthRootOmega⁻¹)
        (neg_ne_zero.mpr (by simp [Complex.sixthRootOmega_ne_zero])) := by
  apply Units.ext; dsimp [ratFuncOmegaUnit]
  rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, zpow_ofNat, ← map_pow]
  have hw2 : Complex.sixthRootOmega ^ 2 = -Complex.sixthRootOmega⁻¹ := by
    rw [Complex.sixthRootOmega_inv]; linear_combination Complex.sixthRootOmega_sq_sub_add_one
  rw [hw2, map_neg]

private lemma quantSPlus_mem_polyDetSubgroup_eis :
    quantSPlus ∈ polyDetSubgroup Complex.eisensteinSubring detSubgroupConjPSL := by
  rw [quantSPlus_def]
  simpa only [conjSAux_def] using conjSAux_mem_polyDetSubgroup_eis
    (ζ := ⟨Complex.sixthRootOmega, Complex.sixthRootOmega_mem_eisensteinSubring⟩)
    Complex.sixthRootOmega_sq_sub_add_one ratFunc_C_sixthRootOmega_sq_sub_add_one
    ratFuncOmegaUnit_pow_four

private lemma quantSMinus_mem_polyDetSubgroup_eis :
    quantSMinus ∈ polyDetSubgroup Complex.eisensteinSubring detSubgroupConjPSL := by
  rw [quantSMinus_def]
  simpa only [conjSAux_def] using conjSAux_mem_polyDetSubgroup_eis
    (ζ := ⟨Complex.sixthRootOmega⁻¹, Complex.sixthRootOmega_inv_mem_eisensteinSubring⟩)
    Complex.sixthRootOmega_inv_sq_sub_add_one ratFunc_C_sixthRootOmega_inv_sq_sub_add_one
    ratFuncOmegaUnit_pow_two

private lemma quantVPlus_mem_polyDetSubgroup_eis :
    quantVPlus ∈ polyDetSubgroup Complex.eisensteinSubring detSubgroupConjPGL := by
  rw [quantVPlus_def]
  simpa only [conjVAux_def] using conjVAux_mem_polyDetSubgroup_eis
    (ζ := ⟨Complex.sixthRootOmega, Complex.sixthRootOmega_mem_eisensteinSubring⟩)
    Complex.sixthRootOmega_sq_sub_add_one ratFunc_C_sixthRootOmega_sq_sub_add_one
    ratFuncOmegaUnit_pow_four

private lemma quantVMinus_mem_polyDetSubgroup_eis :
    quantVMinus ∈ polyDetSubgroup Complex.eisensteinSubring detSubgroupConjPGL := by
  rw [quantVMinus_def]
  simpa only [conjVAux_def] using conjVAux_mem_polyDetSubgroup_eis
    (ζ := ⟨Complex.sixthRootOmega⁻¹, Complex.sixthRootOmega_inv_mem_eisensteinSubring⟩)
    Complex.sixthRootOmega_inv_sq_sub_add_one ratFunc_C_sixthRootOmega_inv_sq_sub_add_one
    ratFuncOmegaUnit_pow_two

/-- `PSL₂^+(ℤ, q)` lies in the subgroup represented by `ℤ[ω][q]`-matrices with determinant in
`ω^ℤ q^ℤ` (`arXiv:2509.06036v1`, line 830). -/
theorem conjPSLPlusImage_le_polyDetSubgroup :
    conjPSLPlusImage ≤ polyDetSubgroup Complex.eisensteinSubring detSubgroupConjPSL := by
  rw [conjPSLPlusImage_def, MonoidHom.range_eq_map, Subgroup.map_le_iff_le_comap,
    ← TauCeti.ModularGroup.closure_coe_S_coe_T, Subgroup.closure_le]
  rintro _ (rfl | rfl) <;> rw [SetLike.mem_coe, Subgroup.mem_comap]
  · rw [← pslS_def, conjPSLRepPlus_pslS]; exact quantSPlus_mem_polyDetSubgroup_eis
  · rw [← pslT_def, conjPSLRepPlus_pslT]; exact quantT_mem_polyDetSubgroup_eis

/-- `PSL₂^-(ℤ, q)` lies in the subgroup represented by `ℤ[ω][q]`-matrices with determinant in
`ω^ℤ q^ℤ` (`arXiv:2509.06036v1`, line 830). -/
theorem conjPSLMinusImage_le_polyDetSubgroup :
    conjPSLMinusImage ≤ polyDetSubgroup Complex.eisensteinSubring detSubgroupConjPSL := by
  rw [conjPSLMinusImage_def, MonoidHom.range_eq_map, Subgroup.map_le_iff_le_comap,
    ← TauCeti.ModularGroup.closure_coe_S_coe_T, Subgroup.closure_le]
  rintro _ (rfl | rfl) <;> rw [SetLike.mem_coe, Subgroup.mem_comap]
  · rw [← pslS_def, conjPSLRepMinus_pslS]; exact quantSMinus_mem_polyDetSubgroup_eis
  · rw [← pslT_def, conjPSLRepMinus_pslT]; exact quantT_mem_polyDetSubgroup_eis

/-- `PGL₂^+(ℤ, q)` lies in the subgroup represented by `ℤ[ω][q]`-matrices with determinant in
`ω^ℤ (-q^2 + q - 1)^ℤ q^ℤ` (`arXiv:2509.06036v1`, line 842). -/
theorem conjPGLPlusImage_le_polyDetSubgroup :
    conjPGLPlusImage ≤ polyDetSubgroup Complex.eisensteinSubring detSubgroupConjPGL := by
  have hsub : detSubgroupConjPSL ≤ detSubgroupConjPGL :=
    Subgroup.closure_mono (by intro x hx; simp at hx ⊢; tauto)
  have hpoly_sub : polyDetSubgroup Complex.eisensteinSubring detSubgroupConjPSL ≤
      polyDetSubgroup Complex.eisensteinSubring detSubgroupConjPGL := by
    rintro g ⟨M, hM, hp, hd⟩; exact ⟨M, hM, hp, hsub hd⟩
  rw [conjPGLPlusImage_def, MonoidHom.range_eq_map, Subgroup.map_le_iff_le_comap,
    ← closure_pglU_pglV_pglK, Subgroup.closure_le]
  rintro _ (rfl | rfl | rfl) <;> rw [SetLike.mem_coe, Subgroup.mem_comap]
  · rw [conjPGLRepPlus_pglU, ← quantSPlus_mul_quantVPlus]
    exact mul_mem (hpoly_sub quantSPlus_mem_polyDetSubgroup_eis) quantVPlus_mem_polyDetSubgroup_eis
  · rw [conjPGLRepPlus_pglV]; exact quantVPlus_mem_polyDetSubgroup_eis
  · rw [conjPGLRepPlus_pglK, ← quantT_mul_quantVPlus]
    exact mul_mem (hpoly_sub quantT_mem_polyDetSubgroup_eis) quantVPlus_mem_polyDetSubgroup_eis

/-- `PGL₂^-(ℤ, q)` lies in the subgroup represented by `ℤ[ω][q]`-matrices with determinant in
`ω^ℤ (-q^2 + q - 1)^ℤ q^ℤ` (`arXiv:2509.06036v1`, line 842). -/
theorem conjPGLMinusImage_le_polyDetSubgroup :
    conjPGLMinusImage ≤ polyDetSubgroup Complex.eisensteinSubring detSubgroupConjPGL := by
  have hsub : detSubgroupConjPSL ≤ detSubgroupConjPGL :=
    Subgroup.closure_mono (by intro x hx; simp at hx ⊢; tauto)
  have hpoly_sub : polyDetSubgroup Complex.eisensteinSubring detSubgroupConjPSL ≤
      polyDetSubgroup Complex.eisensteinSubring detSubgroupConjPGL := by
    rintro g ⟨M, hM, hp, hd⟩; exact ⟨M, hM, hp, hsub hd⟩
  rw [conjPGLMinusImage_def, MonoidHom.range_eq_map, Subgroup.map_le_iff_le_comap,
    ← closure_pglU_pglV_pglK, Subgroup.closure_le]
  rintro _ (rfl | rfl | rfl) <;> rw [SetLike.mem_coe, Subgroup.mem_comap]
  · rw [conjPGLRepMinus_pglU, ← quantSMinus_mul_quantVMinus]
    exact mul_mem (hpoly_sub quantSMinus_mem_polyDetSubgroup_eis)
      quantVMinus_mem_polyDetSubgroup_eis
  · rw [conjPGLRepMinus_pglV]; exact quantVMinus_mem_polyDetSubgroup_eis
  · rw [conjPGLRepMinus_pglK, ← quantT_mul_quantVMinus]
    exact mul_mem (hpoly_sub quantT_mem_polyDetSubgroup_eis) quantVMinus_mem_polyDetSubgroup_eis

/-! ### 4. Proposition 2.2: Conjugation at `q = 1` and faithfulness -/

/-- Subring of rational functions in `RatFunc ℂ` whose reduced denominator does not vanish at
`q = 1`. -/
noncomputable def ratFuncRegularAtOne : Subring (RatFunc ℂ) where
  carrier := {f | Polynomial.eval 1 f.denom ≠ 0}
  mul_mem' {a b} ha hb := fun h0 ↦ by
    have hmul0 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd a b) h0
    rw [Polynomial.eval_mul, mul_eq_zero] at hmul0; exact hmul0.elim ha hb
  one_mem' := by simp
  add_mem' {a b} ha hb := fun h0 ↦ by
    have hmul0 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_add_dvd a b) h0
    rw [Polynomial.eval_mul, mul_eq_zero] at hmul0; exact hmul0.elim ha hb
  zero_mem' := by simp
  neg_mem' {a} ha := fun h0 ↦ by
    have hneg : -a = algebraMap (Polynomial ℂ) (RatFunc ℂ) (-a.num) /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) a.denom := by
      conv_lhs => rw [← RatFunc.num_div_denom a]
      rw [← neg_div, ← map_neg]
    rw [hneg] at h0
    exact ha (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd _ _) h0)

/-- Membership criterion for `ModularGroup.ratFuncRegularAtOne`. -/
@[simp] theorem mem_ratFuncRegularAtOne_iff {f : RatFunc ℂ} :
    f ∈ ratFuncRegularAtOne ↔ Polynomial.eval 1 f.denom ≠ 0 := Iff.rfl

/-- Evaluation at `q = 1` as a ring homomorphism `ratFuncRegularAtOne →+* ℂ`. -/
noncomputable def ratFuncEvalAtOne : ratFuncRegularAtOne →+* ℂ where
  toFun f := RatFunc.eval (RingHom.id ℂ) 1 f.1
  map_one' := RatFunc.eval_one _ _
  map_mul' a b := RatFunc.eval_mul (RingHom.id ℂ) 1
    (by simpa [Polynomial.eval_map] using mem_ratFuncRegularAtOne_iff.mp a.2)
    (by simpa [Polynomial.eval_map] using mem_ratFuncRegularAtOne_iff.mp b.2)
  map_zero' := RatFunc.eval_zero _ _
  map_add' a b := RatFunc.eval_add (RingHom.id ℂ) 1
    (by simpa [Polynomial.eval_map] using mem_ratFuncRegularAtOne_iff.mp a.2)
    (by simpa [Polynomial.eval_map] using mem_ratFuncRegularAtOne_iff.mp b.2)

private noncomputable def regX : ratFuncRegularAtOne := ⟨RatFunc.X, by simp⟩

@[simp] private lemma ratFuncEvalAtOne_regX : ratFuncEvalAtOne regX = 1 := RatFunc.eval_X _ _

private lemma isUnit_reg_of_poly {p : Polynomial ℂ} (hp1 : Polynomial.eval 1 p ≠ 0)
    (hp0 : algebraMap (Polynomial ℂ) (RatFunc ℂ) p ≠ 0) :
    IsUnit (⟨algebraMap (Polynomial ℂ) (RatFunc ℂ) p, by
      rw [mem_ratFuncRegularAtOne_iff, RatFunc.denom_algebraMap]; simp⟩ : ratFuncRegularAtOne) := by
  have hinv_mem : (algebraMap (Polynomial ℂ) (RatFunc ℂ) p)⁻¹ ∈ ratFuncRegularAtOne := by
    have hdiv : (algebraMap (Polynomial ℂ) (RatFunc ℂ) p)⁻¹ =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) 1 / algebraMap (Polynomial ℂ) (RatFunc ℂ) p := by
      rw [map_one, one_div]
    rw [mem_ratFuncRegularAtOne_iff, hdiv]
    exact fun h0 ↦ hp1 (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
      (RatFunc.denom_div_dvd (1 : Polynomial ℂ) p) h0)
  exact ⟨⟨⟨algebraMap (Polynomial ℂ) (RatFunc ℂ) p, by
      rw [mem_ratFuncRegularAtOne_iff, RatFunc.denom_algebraMap]; simp⟩,
    ⟨(algebraMap (Polynomial ℂ) (RatFunc ℂ) p)⁻¹, hinv_mem⟩,
    Subtype.ext (mul_inv_cancel₀ hp0), Subtype.ext (inv_mul_cancel₀ hp0)⟩, rfl⟩

private lemma isUnit_reg_neg_cyc : IsUnit (-(regX ^ 2 - regX + 1)) := by
  have hu := isUnit_reg_of_poly (p := -(Polynomial.X ^ 2 - Polynomial.X + 1)) (by norm_num)
    (by simpa [RatFunc.algebraMap_X] using neg_ne_zero.mpr (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ))
  convert hu using 1; apply Subtype.ext; simp [regX, RatFunc.algebraMap_X]

private lemma isUnit_reg_neg_X_mul_cyc : IsUnit (-regX * (regX ^ 2 - regX + 1)) := by
  have huX := isUnit_reg_of_poly (p := Polynomial.X) (by norm_num)
    (by simpa [RatFunc.algebraMap_X] using RatFunc.X_ne_zero)
  have hu : IsUnit regX := by convert huX using 1; exact Subtype.ext RatFunc.algebraMap_X.symm
  have hneg : IsUnit (-regX ^ 2 + regX - 1) := by convert isUnit_reg_neg_cyc using 1; ring
  convert hu.mul hneg using 1; ring

private noncomputable def quantUReg : PGL(2, ratFuncRegularAtOne) :=
  mkFinTwo (regX - 1) 1 regX (1 - regX) (by convert isUnit_reg_neg_cyc using 1; ring)

private noncomputable def quantVReg : PGL(2, ratFuncRegularAtOne) :=
  mkFinTwo regX (1 - regX) (regX - regX ^ 2) (-regX)
    (by convert isUnit_reg_neg_X_mul_cyc using 1; ring)

private noncomputable def quantKReg : PGL(2, ratFuncRegularAtOne) :=
  mkFinTwo 1 (-regX) (1 - regX) (-1) (by convert isUnit_reg_neg_cyc using 1; ring)

private lemma projGenLinGroup_map_injective_of_injective {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) :
    Function.Injective (Matrix.ProjGenLinGroup.map (n := Fin 2) f) := by
  rw [injective_iff_map_eq_one]; intro x hx
  induction x using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  rw [Matrix.ProjGenLinGroup.map_mk, Matrix.ProjGenLinGroup.mk_eq_one,
    Matrix.GeneralLinearGroup.mem_center_iff_entries] at hx
  rcases hx with ⟨h01, h10, hdiag⟩
  rw [Matrix.ProjGenLinGroup.mk_eq_one, Matrix.GeneralLinearGroup.mem_center_iff_entries]
  exact ⟨hf (by simpa using h01), hf (by simpa using h10), hf (by simpa using hdiag)⟩

private noncomputable def mgoPGLRepReg : PGL(2, ℤ) →* PGL(2, ratFuncRegularAtOne) :=
  have hinj := projGenLinGroup_map_injective_of_injective ratFuncRegularAtOne.subtype
    Subtype.val_injective
  have hU : Matrix.ProjGenLinGroup.map ratFuncRegularAtOne.subtype quantUReg = quantU := by
    rw [quantUReg, quantU_def, Matrix.ProjGenLinGroup.map_mkFinTwo]; rfl
  have hV : Matrix.ProjGenLinGroup.map ratFuncRegularAtOne.subtype quantVReg = quantV := by
    rw [quantVReg, quantV_def, Matrix.ProjGenLinGroup.map_mkFinTwo]; rfl
  have hK : Matrix.ProjGenLinGroup.map ratFuncRegularAtOne.subtype quantKReg = quantK := by
    rw [quantKReg, quantK_def, Matrix.ProjGenLinGroup.map_mkFinTwo]; rfl
  pgl2zLiftUVK quantUReg quantVReg quantKReg
    (hinj (by rw [map_pow, map_one, hU, quantU_sq]))
    (hinj (by rw [map_pow, map_one, hV, quantV_sq]))
    (hinj (by rw [map_pow, map_one, hK, quantK_sq]))
    (hinj (by rw [map_pow, map_mul, map_one, hU, hV,
      ← quantS_mul_quantV, mul_assoc quantS quantV quantV, ← sq, quantV_sq, mul_one, quantS_sq]))
    (hinj (by rw [map_pow, map_mul, map_one, hK, hU, quantK_mul_quantU, quantL_pow_three]))

private lemma map_subtype_comp_mgoPGLRepReg :
    (Matrix.ProjGenLinGroup.map (n := Fin 2) ratFuncRegularAtOne.subtype).comp mgoPGLRepReg =
      mgoPGLRep := by
  refine MonoidHom.eq_of_eqOn_dense closure_pglU_pglV_pglK ?_
  rintro _ (rfl | rfl | rfl)
  · rw [MonoidHom.comp_apply, mgoPGLRepReg, pgl2zLiftUVK_pglU, mgoPGLRep_pglU,
      quantUReg, quantU_def, Matrix.ProjGenLinGroup.map_mkFinTwo]; rfl
  · rw [MonoidHom.comp_apply, mgoPGLRepReg, pgl2zLiftUVK_pglV, mgoPGLRep_pglV,
      quantVReg, quantV_def, Matrix.ProjGenLinGroup.map_mkFinTwo]; rfl
  · rw [MonoidHom.comp_apply, mgoPGLRepReg, pgl2zLiftUVK_pglK, mgoPGLRep_pglK,
      quantKReg, quantK_def, Matrix.ProjGenLinGroup.map_mkFinTwo]; rfl

/-- Specializing `mgoPGLRep` at `q = 1` recovers the canonical embedding `pgl2zToPGL2 ℂ`. -/
theorem mgoSpecPGLRep_one_eq_pgl2zToPGL2 :
    mgoSpecPGLRep 1 one_ne_zero (by norm_num) = pgl2zToPGL2 ℂ := by
  refine MonoidHom.eq_of_eqOn_dense closure_pglU_pglV_pglK ?_
  rintro _ (rfl | rfl | rfl)
  · rw [mgoSpecPGLRep_pglU, pgl2zToPGL2_pglU, specU_def]
    exact mkFinTwo_eq_of_scale _ _ one_ne_zero (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  · rw [mgoSpecPGLRep_pglV, pgl2zToPGL2_pglV, specV_def]
    exact mkFinTwo_eq_of_scale _ _ (by norm_num : (-1 : ℂ) ≠ 0) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · rw [mgoSpecPGLRep_pglK, pgl2zToPGL2_pglK, specK_def]
    exact mkFinTwo_eq_of_scale _ _ (by norm_num : (-1 : ℂ) ≠ 0) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

private lemma map_evalAtOne_comp_mgoPGLRepReg :
    (Matrix.ProjGenLinGroup.map (n := Fin 2) ratFuncEvalAtOne).comp mgoPGLRepReg =
      pgl2zToPGL2 ℂ := by
  rw [← mgoSpecPGLRep_one_eq_pgl2zToPGL2]
  refine MonoidHom.eq_of_eqOn_dense closure_pglU_pglV_pglK ?_
  rintro _ (rfl | rfl | rfl)
  · simp only [MonoidHom.comp_apply, mgoPGLRepReg, pgl2zLiftUVK_pglU, quantUReg,
      Matrix.ProjGenLinGroup.map_mkFinTwo, mgoSpecPGLRep_pglU, specU_def]
    exact mkFinTwo_eq_of_scale _ _ one_ne_zero (by simp) (by simp) (by simp) (by simp)
  · simp only [MonoidHom.comp_apply, mgoPGLRepReg, pgl2zLiftUVK_pglV, quantVReg,
      Matrix.ProjGenLinGroup.map_mkFinTwo, mgoSpecPGLRep_pglV, specV_def]
    exact mkFinTwo_eq_of_scale _ _ one_ne_zero (by simp) (by simp) (by simp) (by simp)
  · simp only [MonoidHom.comp_apply, mgoPGLRepReg, pgl2zLiftUVK_pglK, quantKReg,
      Matrix.ProjGenLinGroup.map_mkFinTwo, mgoSpecPGLRep_pglK, specK_def]
    exact mkFinTwo_eq_of_scale _ _ one_ne_zero (by simp) (by simp) (by simp) (by simp)

/-- The unipotent translation `H^+ = [[1, ω], [0, 1]]` (`x ↦ x + ω`) in `PGL(2, ℂ)`. -/
noncomputable def conjShiftPlus : PGL(2, ℂ) :=
  mkFinTwo 1 Complex.sixthRootOmega 0 1 (by norm_num)
/-- Explicit definition of `ModularGroup.conjShiftPlus`. -/
theorem conjShiftPlus_def :
    conjShiftPlus = mkFinTwo 1 Complex.sixthRootOmega 0 1 (by norm_num) := by rfl

/-- The unipotent translation `H^- = [[1, ω⁻¹], [0, 1]]` (`x ↦ x + ω⁻¹`) in `PGL(2, ℂ)`. -/
noncomputable def conjShiftMinus : PGL(2, ℂ) :=
  mkFinTwo 1 Complex.sixthRootOmega⁻¹ 0 1 (by norm_num)
/-- Explicit definition of `ModularGroup.conjShiftMinus`. -/
theorem conjShiftMinus_def :
    conjShiftMinus = mkFinTwo 1 Complex.sixthRootOmega⁻¹ 0 1 (by norm_num) := by rfl

/-- At `q = 1`, `specNPlus 1` equals `conjShiftPlus` (`x ↦ x + ω`). -/
theorem specNPlus_one_eq_conjShiftPlus
    (h1ω : (1 : ℂ) ≠ Complex.sixthRootOmega := fun h ↦
      cyc_one_sub_ne_zero Complex.sixthRootOmega_sq_sub_add_one (sub_eq_zero.mpr h)) :
    specNPlus 1 h1ω = conjShiftPlus := by
  rw [specNPlus_def, conjShiftPlus_def]
  refine mkFinTwo_eq_of_scale _ _ Complex.sixthRootOmega_ne_zero
    ?_ (by ring) (by ring) ?_
  · linear_combination -Complex.sixthRootOmega_sq_sub_add_one
  · linear_combination -Complex.sixthRootOmega_sq_sub_add_one

/-- At `q = 1`, `specNMinus 1` equals `conjShiftMinus` (`x ↦ x + ω⁻¹`). -/
theorem specNMinus_one_eq_conjShiftMinus
    (h1ωi : (1 : ℂ) ≠ Complex.sixthRootOmega⁻¹ := fun h ↦
      cyc_one_sub_ne_zero Complex.sixthRootOmega_inv_sq_sub_add_one (sub_eq_zero.mpr h)) :
    specNMinus 1 h1ωi = conjShiftMinus := by
  rw [specNMinus_def, conjShiftMinus_def]
  refine mkFinTwo_eq_of_scale _ _ (inv_ne_zero Complex.sixthRootOmega_ne_zero)
    ?_ (by ring) (by ring) ?_
  · linear_combination -Complex.sixthRootOmega_inv_sq_sub_add_one
  · linear_combination -Complex.sixthRootOmega_inv_sq_sub_add_one

/-- Proposition 2.2 (`q = 1` conjugation for `Ψ^+`): conjugating `conjSpecPGLRepPlus 1` by
`H^+ = [[1, ω], [0, 1]]` yields `pgl2zToPGL2 ℂ`. -/
theorem conj_conjShiftPlus_comp_conjSpecPGLRepPlus_one :
    (MulAut.conj conjShiftPlus : PGL(2, ℂ) →* PGL(2, ℂ)).comp
      (conjSpecPGLRepPlus 1 one_ne_zero (by norm_num)) = pgl2zToPGL2 ℂ := by
  rw [← specNPlus_one_eq_conjShiftPlus]
  exact (conj_specNPlus_comp_conjSpecPGLRepPlus one_ne_zero (by norm_num)).trans
    mgoSpecPGLRep_one_eq_pgl2zToPGL2

/-- Proposition 2.2 (`q = 1` conjugation for `Ψ^-`): conjugating `conjSpecPGLRepMinus 1` by
`H^- = [[1, ω⁻¹], [0, 1]]` yields `pgl2zToPGL2 ℂ`. -/
theorem conj_conjShiftMinus_comp_conjSpecPGLRepMinus_one :
    (MulAut.conj conjShiftMinus : PGL(2, ℂ) →* PGL(2, ℂ)).comp
      (conjSpecPGLRepMinus 1 one_ne_zero (by norm_num)) = pgl2zToPGL2 ℂ := by
  rw [← specNMinus_one_eq_conjShiftMinus]
  exact (conj_specNMinus_comp_conjSpecPGLRepMinus one_ne_zero (by norm_num)).trans
    mgoSpecPGLRep_one_eq_pgl2zToPGL2

/-- Generator-by-generator conjugation `H^+ g_1^+ (H^+)⁻¹ = g` at `q = 1` (`T, S, L, U, V, K`)
from Proposition 2.2. -/
theorem conj_conjShiftPlus_generators_one :
    MulAut.conj conjShiftPlus (specT 1 one_ne_zero) = pgl2zToPGL2 ℂ pglT ∧
    MulAut.conj conjShiftPlus (specSPlus 1 one_ne_zero) = pgl2zToPGL2 ℂ pglS ∧
    MulAut.conj conjShiftPlus (specLPlus 1) = pgl2zToPGL2 ℂ pglL ∧
    MulAut.conj conjShiftPlus (specUPlus 1 one_ne_zero (by norm_num)) = pgl2zToPGL2 ℂ pglU ∧
    MulAut.conj conjShiftPlus (specVPlus 1 one_ne_zero (by norm_num)) = pgl2zToPGL2 ℂ pglV ∧
    MulAut.conj conjShiftPlus (specKPlus 1 one_ne_zero (by norm_num)) = pgl2zToPGL2 ℂ pglK := by
  have h := conj_conjShiftPlus_comp_conjSpecPGLRepPlus_one
  exact ⟨by simpa using DFunLike.congr_fun h pglT, by simpa using DFunLike.congr_fun h pglS,
    by simpa using DFunLike.congr_fun h pglL, by simpa using DFunLike.congr_fun h pglU,
    by simpa using DFunLike.congr_fun h pglV, by simpa using DFunLike.congr_fun h pglK⟩

/-- Generator-by-generator conjugation `H^- g_1^- (H^-)⁻¹ = g` at `q = 1` (`T, S, L, U, V, K`)
from Proposition 2.2. -/
theorem conj_conjShiftMinus_generators_one :
    MulAut.conj conjShiftMinus (specT 1 one_ne_zero) = pgl2zToPGL2 ℂ pglT ∧
    MulAut.conj conjShiftMinus (specSMinus 1 one_ne_zero) = pgl2zToPGL2 ℂ pglS ∧
    MulAut.conj conjShiftMinus (specLMinus 1) = pgl2zToPGL2 ℂ pglL ∧
    MulAut.conj conjShiftMinus (specUMinus 1 one_ne_zero (by norm_num)) = pgl2zToPGL2 ℂ pglU ∧
    MulAut.conj conjShiftMinus (specVMinus 1 one_ne_zero (by norm_num)) = pgl2zToPGL2 ℂ pglV ∧
    MulAut.conj conjShiftMinus (specKMinus 1 one_ne_zero (by norm_num)) = pgl2zToPGL2 ℂ pglK := by
  have h := conj_conjShiftMinus_comp_conjSpecPGLRepMinus_one
  exact ⟨by simpa using DFunLike.congr_fun h pglT, by simpa using DFunLike.congr_fun h pglS,
    by simpa using DFunLike.congr_fun h pglL, by simpa using DFunLike.congr_fun h pglU,
    by simpa using DFunLike.congr_fun h pglV, by simpa using DFunLike.congr_fun h pglK⟩

/-- Faithfulness of `mgoPGLRep : PGL(2, ℤ) →* PGL(2, RatFunc ℂ)`. -/
theorem mgoPGLRep_injective : Function.Injective mgoPGLRep := by
  rw [injective_iff_map_eq_one]; intro g hg
  have hreg : mgoPGLRepReg g = 1 :=
    projGenLinGroup_map_injective_of_injective ratFuncRegularAtOne.subtype Subtype.val_injective
      (by rw [← MonoidHom.comp_apply, map_subtype_comp_mgoPGLRepReg, hg, map_one])
  have heval : pgl2zToPGL2 ℂ g = 1 := by
    rw [← map_evalAtOne_comp_mgoPGLRepReg, MonoidHom.comp_apply, hreg, map_one]
  exact pgl2zToPGL2_injective ℂ (heval.trans (map_one _).symm)

/-- Faithfulness of `mgoPSLRep : PSL(2, ℤ) →* PGL(2, RatFunc ℂ)`. -/
theorem mgoPSLRep_injective : Function.Injective mgoPSLRep := by
  rw [← mgoPGLRep_comp_toPGL, MonoidHom.coe_comp]
  exact mgoPGLRep_injective.comp toPGL_injective

/-- Faithfulness of `conjPGLRepPlus : PGL(2, ℤ) →* PGL(2, RatFunc ℂ)` (Proposition 2.2). -/
theorem conjPGLRepPlus_injective : Function.Injective conjPGLRepPlus := by
  intro g₁ g₂ h
  apply mgoPGLRep_injective
  rw [← conj_conjNPlus_comp_conjPGLRepPlus, MonoidHom.comp_apply, MonoidHom.comp_apply, h]

/-- Faithfulness of `conjPGLRepMinus : PGL(2, ℤ) →* PGL(2, RatFunc ℂ)` (Proposition 2.2). -/
theorem conjPGLRepMinus_injective : Function.Injective conjPGLRepMinus := by
  intro g₁ g₂ h
  apply mgoPGLRep_injective
  rw [← conj_conjNMinus_comp_conjPGLRepMinus, MonoidHom.comp_apply, MonoidHom.comp_apply, h]

/-- Faithfulness of `conjPSLRepPlus : PSL(2, ℤ) →* PGL(2, RatFunc ℂ)` (Proposition 2.2). -/
theorem conjPSLRepPlus_injective : Function.Injective conjPSLRepPlus := by
  rw [← conjPGLRepPlus_comp_toPGL, MonoidHom.coe_comp]
  exact conjPGLRepPlus_injective.comp toPGL_injective

/-- Faithfulness of `conjPSLRepMinus : PSL(2, ℤ) →* PGL(2, RatFunc ℂ)` (Proposition 2.2). -/
theorem conjPSLRepMinus_injective : Function.Injective conjPSLRepMinus := by
  rw [← conjPGLRepMinus_comp_toPGL, MonoidHom.coe_comp]
  exact conjPGLRepMinus_injective.comp toPGL_injective

end ModularGroup

end Papers.arxiv_2509_06036
