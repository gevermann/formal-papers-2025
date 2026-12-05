module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. T. Cavalcanti, J. M. Hoff da Silva, "A
   unified approach to spinor duals via Clifford algebras and $G_Ω$ groups", arXiv:2512.00238
   (v1), https://arxiv.org/abs/2512.00238v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
public import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.FullCover
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Kernel
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpinorNorm.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
public import Papers.arxiv_2512_00238.CliffordMatrixEmbeddings
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.FieldTheory.SquareClassGroup.Multiplicative
import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.Action
import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.CliffordGroup
import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.Kernel
import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.Norm
import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.ReverseNorm
import TauCeti.LinearAlgebra.CliffordAlgebra.Pin.Action
import TauCeti.LinearAlgebra.CliffordAlgebra.Pin.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Reversal.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Action
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Map
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Neg
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpecialOrthogonal
import TauCeti.LinearAlgebra.QuadraticForm.CartanDieudonne.SpecialOrthogonal
import TauCeti.LinearAlgebra.QuadraticForm.SpecialOrthogonal.Stabilizer

/-!
# Subgroup Hierarchy Within `Cl(1,3)`: `Spin⁺(1,3)`, `Pin(1,3)`, `Γ_{1,3}`, `SO⁺(1,3)`, and Covers

Formalization of Equation (11), the `tikzpicture` subgroup hierarchy and double-cover quotients,
the untwisted Clifford–Lipschitz characterization, the non-tautological restricted Lorentz group
`SO⁺(1,3)` with orthochronous equivalence, standing-hypothesis non-vacuity, and the
refutations of Theorem 4.1 and Corollary 4.1 from Section 4 of Cavalcanti and
Hoff da Silva (`arXiv:2512.00238v1`).

## Main declarations

* `Papers.arxiv_2512_00238.spinToPinOneThree`, `pinToLipschitzOneThree`, and
  `lipschitzToCliffordUnitsOneThree`: the subgroup inclusion chain of Equation (11), together with
  `mem_lipschitzGroup_iff_untwisted` bridging Mathlib's grade-involution-twisted `lipschitzGroup`
  and the paper's untwisted conjugation definition `x v x⁻¹ ∈ ℝ^{1,3}` in dimension `4`.
* `Papers.arxiv_2512_00238.restrictedLorentzGroup`,
  `Papers.arxiv_2512_00238.mem_restrictedLorentzGroup_iff_orthochronous`,
  `Papers.arxiv_2512_00238.mem_restrictedLorentzGroup_iff_matrix_zero_zero_pos`,
  `Papers.arxiv_2512_00238.restrictedLorentzGroup_lt_top`, and
  `Papers.arxiv_2512_00238.specialOrthogonalToOrthogonal_range_lt_top`: independent kernel-of-
  spinor-norm carrier `SO⁺(1,3)`, orthochronous equivalence `Λ 0 0 > 0`, and strict inclusions
  `SO⁺(1,3) < SO(1,3) < O(1,3)`.
* `Papers.arxiv_2512_00238.mem_ker_cliffordFullCoverToOrthogonal_one_three_iff`,
  `Papers.arxiv_2512_00238.mem_ker_spinToOrthogonal_one_three_iff`,
  `Papers.arxiv_2512_00238.card_ker_spinToSpecialOrthogonal_one_three`,
  `Papers.arxiv_2512_00238.pinOneThreeQuotientEquivOrthogonal`, and
  `Papers.arxiv_2512_00238.spinOneThreeQuotientEquivRestrictedLorentz`: `{±1}` kernel theorems
  and double-cover quotients `Pin(1,3) / {±1} ≃* O(1,3)` and `Spin⁺(1,3) / {±1} ≃* SO⁺(1,3)`.
* `Papers.arxiv_2512_00238.spinToPinOneThree_not_surjective`, ...,
  `Papers.arxiv_2512_00238.weylCliffordUnits_not_surjective`: strict properness of all solid
  inclusions in Equation (11) and the Section 4 diagrams.
* `Papers.arxiv_2512_00238.theorem_4_1_disproof`,
  `Papers.arxiv_2512_00238.corollary_4_1_disproof`, and
  `Papers.arxiv_2512_00238.section_4_standing_nonvacuity`: refutations of Theorem 4.1 and
  Corollary 4.1 together with joint standing non-vacuity.

## Source correspondence

* Section 4, Theorem 4.1 (`dual_TCAM_arxiv.tex:538–544`):
  `theorem_4_1_disproof`.
* Section 4, Corollary 4.1 (`dual_TCAM_arxiv.tex:562–568`):
  `corollary_4_1_disproof`.
* Equation (11) & Section 4 `tikzpicture` (`dual_TCAM_arxiv.tex:587–629`):
  `spinToPinOneThree`, `pinToLipschitzOneThree`, `lipschitzToCliffordUnitsOneThree`,
  `mem_lipschitzGroup_iff_untwisted`, `hierarchy_inclusions_injective`,
  `spin_to_cliffordUnits_chains_agree`, `restrictedLorentzGroup`,
  `mem_restrictedLorentzGroup_iff_orthochronous`,
  `mem_restrictedLorentzGroup_iff_matrix_zero_zero_pos`, `restrictedLorentzGroup_lt_top`,
  `specialOrthogonalToOrthogonal_range_lt_top`, `*_not_surjective`,
  `mem_ker_cliffordFullCoverToOrthogonal_one_three_iff`, `spinToPinOneThree_negOne_ne_one`,
  `mem_ker_spinToOrthogonal_one_three_iff`, `card_ker_spinToSpecialOrthogonal_one_three`,
  `pinOneThreeQuotientEquivOrthogonal`, `spinOneThreeQuotientEquivRestrictedLorentz`,
  `section_4_standing_nonvacuity`.

## Formalization notes

See `Papers/arxiv_2512_00238/README.md` (`## Formalization Notes`) regarding the refutations in
Section 4 of Theorem 4.1 (`dual_TCAM_arxiv.tex:538–544`) and Corollary 4.1
(`dual_TCAM_arxiv.tex:562–568`).
-/

public section

namespace Papers.arxiv_2512_00238

open CliffordAlgebra Complex Matrix TauCeti
open scoped Matrix Quaternion TensorProduct

/-! ### Subgroup Hierarchy (Equation (11)) and Untwisted `Γ_{1,3}` Bridge -/

/-- Canonical inclusion `Spin⁺(1,3) →* Pin(1,3)` (`cliffordFullCover`, Equation (11)). -/
noncomputable def spinToPinOneThree :
    spinGroup (realCliffordForm 1 3) →*
      CliffordAlgebra.cliffordFullCover (realCliffordForm 1 3) :=
  CliffordAlgebra.spinToCliffordFullCover (realCliffordForm 1 3)

/-- Definition of `spinToPinOneThree`. -/
theorem spinToPinOneThree_def :
    spinToPinOneThree = CliffordAlgebra.spinToCliffordFullCover (realCliffordForm 1 3) := by rfl

/-- Canonical inclusion `Pin(1,3) →* Γ_{1,3}` (`lipschitzGroup`, Equation (11)). -/
noncomputable def pinToLipschitzOneThree :
    CliffordAlgebra.cliffordFullCover (realCliffordForm 1 3) →*
      _root_.lipschitzGroup (realCliffordForm 1 3) :=
  (CliffordAlgebra.cliffordFullCover (realCliffordForm 1 3)).subtype

/-- Definition of `pinToLipschitzOneThree`. -/
theorem pinToLipschitzOneThree_def :
    pinToLipschitzOneThree =
      (CliffordAlgebra.cliffordFullCover (realCliffordForm 1 3)).subtype := by rfl

/-- Canonical inclusion `Γ_{1,3} →* Cl(1,3)ˣ` (Equation (11)). -/
def lipschitzToCliffordUnitsOneThree :
    _root_.lipschitzGroup (realCliffordForm 1 3) →*
      (CliffordAlgebra (realCliffordForm 1 3))ˣ :=
  (_root_.lipschitzGroup (realCliffordForm 1 3)).subtype

/-- Definition of `lipschitzToCliffordUnitsOneThree`. -/
theorem lipschitzToCliffordUnitsOneThree_def :
    lipschitzToCliffordUnitsOneThree =
      (_root_.lipschitzGroup (realCliffordForm 1 3)).subtype := by rfl

private lemma matrix_commute_weylGamma_eq_scalar {Z : Matrix (Fin 4) (Fin 4) ℂ}
    (hZ : ∀ μ : Fin 4, Z * weylGamma μ = weylGamma μ * Z) :
    ∃ c : ℂ, Z = c • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hprod :
      Z * (weylGamma 0 * weylGamma 1 * weylGamma 2 * weylGamma 3) =
        (weylGamma 0 * weylGamma 1 * weylGamma 2 * weylGamma 3) * Z := by
    calc
      Z * (weylGamma 0 * weylGamma 1 * weylGamma 2 * weylGamma 3)
          = (Z * weylGamma 0) * weylGamma 1 * weylGamma 2 * weylGamma 3 := by
              simp only [Matrix.mul_assoc]
      _ = (weylGamma 0 * Z) * weylGamma 1 * weylGamma 2 * weylGamma 3 := by rw [hZ 0]
      _ = weylGamma 0 * (Z * weylGamma 1) * weylGamma 2 * weylGamma 3 := by
            simp only [Matrix.mul_assoc]
      _ = weylGamma 0 * (weylGamma 1 * Z) * weylGamma 2 * weylGamma 3 := by rw [hZ 1]
      _ = weylGamma 0 * weylGamma 1 * (Z * weylGamma 2) * weylGamma 3 := by
            simp only [Matrix.mul_assoc]
      _ = weylGamma 0 * weylGamma 1 * (weylGamma 2 * Z) * weylGamma 3 := by rw [hZ 2]
      _ = weylGamma 0 * weylGamma 1 * weylGamma 2 * (Z * weylGamma 3) := by
            simp only [Matrix.mul_assoc]
      _ = weylGamma 0 * weylGamma 1 * weylGamma 2 * (weylGamma 3 * Z) := by rw [hZ 3]
      _ = (weylGamma 0 * weylGamma 1 * weylGamma 2 * weylGamma 3) * Z := by
            simp only [Matrix.mul_assoc]
  rw [weylGamma_ordered_prod_eq_I_smul_weylGammaFive, Matrix.mul_smul,
    Matrix.smul_mul] at hprod
  have hZ5 : Z * weylGammaFive = weylGammaFive * Z :=
    smul_right_injective (Matrix (Fin 4) (Fin 4) ℂ) Complex.I_ne_zero hprod
  have hZ0 := hZ 0
  have hZ1 := hZ 1
  have hZ3 := hZ 3
  have hz_off : ∀ i j : Fin 4,
      ((i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3)) ∨ ((i = 2 ∨ i = 3) ∧ (j = 0 ∨ j = 1)) →
      Z i j = 0 := by
    intro i j hij
    have he := congrFun (congrFun hZ5 i) j
    rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        · simp [weylGammaFive_def, Matrix.mul_apply, Fin.sum_univ_four] at he
          linear_combination he / 2
    · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        · simp [weylGammaFive_def, Matrix.mul_apply, Fin.sum_univ_four] at he
          linear_combination -he / 2
  have h02 := hz_off 0 2 (Or.inl ⟨Or.inl rfl, Or.inl rfl⟩)
  have h03 := hz_off 0 3 (Or.inl ⟨Or.inl rfl, Or.inr rfl⟩)
  have h12 := hz_off 1 2 (Or.inl ⟨Or.inr rfl, Or.inl rfl⟩)
  have h13 := hz_off 1 3 (Or.inl ⟨Or.inr rfl, Or.inr rfl⟩)
  have h20 := hz_off 2 0 (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)
  have h21 := hz_off 2 1 (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)
  have h30 := hz_off 3 0 (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)
  have h31 := hz_off 3 1 (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩)
  have heq0022 : Z 0 0 = Z 2 2 := by
    simpa [weylGamma_zero_eq, Matrix.mul_apply, Fin.sum_univ_four] using congrFun (congrFun hZ0 0) 2
  have heq0123 : Z 0 1 = Z 2 3 := by
    simpa [weylGamma_zero_eq, Matrix.mul_apply, Fin.sum_univ_four] using congrFun (congrFun hZ0 0) 3
  have heq1032 : Z 1 0 = Z 3 2 := by
    simpa [weylGamma_zero_eq, Matrix.mul_apply, Fin.sum_univ_four] using congrFun (congrFun hZ0 1) 2
  have heq1133 : Z 1 1 = Z 3 3 := by
    simpa [weylGamma_zero_eq, Matrix.mul_apply, Fin.sum_univ_four] using congrFun (congrFun hZ0 1) 3
  have hz01 : Z 0 1 = 0 := by
    have he := congrFun (congrFun hZ3 0) 3
    simp [weylGamma_def, pauliThree_def, Matrix.mul_apply, Fin.sum_univ_four] at he
    linear_combination (he + heq0123) / 2
  have hz10 : Z 1 0 = 0 := by
    have he := congrFun (congrFun hZ3 1) 2
    simp [weylGamma_def, pauliThree_def, Matrix.mul_apply, Fin.sum_univ_four] at he
    linear_combination (-he + heq1032) / 2
  have hz23 : Z 2 3 = 0 := heq0123.symm.trans hz01
  have hz32 : Z 3 2 = 0 := heq1032.symm.trans hz10
  have heq0033 : Z 0 0 = Z 3 3 := by
    simpa [weylGamma_def, pauliOne_def, Matrix.mul_apply, Fin.sum_univ_four] using
      congrFun (congrFun hZ1 0) 3
  have heq11 : Z 1 1 = Z 0 0 := heq1133.trans heq0033.symm
  refine ⟨Z 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [h02, h03, h12, h13, h20, h21, h30, h31, hz01, hz10, hz23, hz32,
      ← heq0022, heq11, heq0033]

/-- Bridge between Mathlib's grade-involution-twisted `_root_.lipschitzGroup (realCliffordForm 1 3)`
and the untwisted Clifford–Lipschitz group formula
`{x ∈ Cl(1,3)ˣ | ∀ v ∈ ℝ^{1,3}, x v x⁻¹ ∈ ℝ^{1,3}}` (`dual_TCAM_arxiv.tex:588`). -/
theorem mem_lipschitzGroup_iff_untwisted
    (x : (CliffordAlgebra (realCliffordForm 1 3))ˣ) :
    x ∈ _root_.lipschitzGroup (realCliffordForm 1 3) ↔
      ∀ v : Fin (1 + 3) → ℝ,
        (x : CliffordOneThree) * CliffordAlgebra.ι (realCliffordForm 1 3) v *
            ((x⁻¹ : CliffordOneThreeˣ) : CliffordOneThree) ∈
          LinearMap.range (CliffordAlgebra.ι (realCliffordForm 1 3)) := by
  have hQ := nondegenerate_realCliffordForm 1 3
  have hv0 : ∃ v : Fin (1 + 3) → ℝ, IsUnit (realCliffordForm 1 3 v) := ⟨Pi.single 0 1, by simp⟩
  constructor
  · intro hx v
    have htw :=
      (CliffordAlgebra.mem_lipschitzGroup_iff_involute_act_ι_mem_range_ι
        (realCliffordForm 1 3) hQ hv0).mp hx v
    obtain ⟨p, hp⟩ := _root_.lipschitzGroup.exists_mem_evenOdd hx
    fin_cases p
    · have hinv := CliffordAlgebra.involute_eq_of_mem_even hp
      simpa [hinv] using htw
    · have hinv := CliffordAlgebra.involute_eq_of_mem_odd hp
      have hneg :
          -((CliffordAlgebra.involute (Q := realCliffordForm 1 3) (x : CliffordOneThree)) *
              CliffordAlgebra.ι (realCliffordForm 1 3) v *
              ((x⁻¹ : CliffordOneThreeˣ) : CliffordOneThree)) ∈
            LinearMap.range (CliffordAlgebra.ι (realCliffordForm 1 3)) :=
        Submodule.neg_mem _ htw
      simpa [hinv, neg_mul] using hneg
  · intro hx
    rw [CliffordAlgebra.mem_lipschitzGroup_iff_involute_act_ι_mem_range_ι
      (realCliffordForm 1 3) hQ hv0]
    let z : CliffordOneThree :=
      ((x⁻¹ : CliffordOneThreeˣ) : CliffordOneThree) *
        CliffordAlgebra.involute (Q := realCliffordForm 1 3) (x : CliffordOneThree)
    have hinv_l :
        CliffordAlgebra.involute (Q := realCliffordForm 1 3)
            ((x⁻¹ : CliffordOneThreeˣ) : CliffordOneThree) *
          CliffordAlgebra.involute (Q := realCliffordForm 1 3) (x : CliffordOneThree) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have hinv_r :
        CliffordAlgebra.involute (Q := realCliffordForm 1 3) (x : CliffordOneThree) *
          CliffordAlgebra.involute (Q := realCliffordForm 1 3)
            ((x⁻¹ : CliffordOneThreeˣ) : CliffordOneThree) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hz_comm : ∀ v : Fin (1 + 3) → ℝ,
        z * CliffordAlgebra.ι (realCliffordForm 1 3) v =
          CliffordAlgebra.ι (realCliffordForm 1 3) v * z := by
      intro v
      obtain ⟨w, hw⟩ := hx v
      have hconj := congrArg (CliffordAlgebra.involute (Q := realCliffordForm 1 3)) hw
      rw [map_mul, map_mul, CliffordAlgebra.involute_ι, CliffordAlgebra.involute_ι,
        mul_neg, neg_mul, neg_inj] at hconj
      have heq :
          CliffordAlgebra.involute (Q := realCliffordForm 1 3) (x : CliffordOneThree) *
              CliffordAlgebra.ι (realCliffordForm 1 3) v *
              CliffordAlgebra.involute (Q := realCliffordForm 1 3)
                ((x⁻¹ : CliffordOneThreeˣ) : CliffordOneThree) =
            (x : CliffordOneThree) * CliffordAlgebra.ι (realCliffordForm 1 3) v *
              ((x⁻¹ : CliffordOneThreeˣ) : CliffordOneThree) :=
        hconj.symm.trans hw
      calc
        z * CliffordAlgebra.ι (realCliffordForm 1 3) v
            = ((x⁻¹ : CliffordOneThreeˣ) : CliffordOneThree) *
                ((CliffordAlgebra.involute (Q := realCliffordForm 1 3) (x : CliffordOneThree) *
                    CliffordAlgebra.ι (realCliffordForm 1 3) v *
                    CliffordAlgebra.involute (Q := realCliffordForm 1 3)
                      ((x⁻¹ : CliffordOneThreeˣ) : CliffordOneThree)) *
                  CliffordAlgebra.involute (Q := realCliffordForm 1 3)
                    (x : CliffordOneThree)) := by
                simp only [z, mul_assoc, hinv_l, mul_one]
        _ = ((x⁻¹ : CliffordOneThreeˣ) : CliffordOneThree) *
              (((x : CliffordOneThree) * CliffordAlgebra.ι (realCliffordForm 1 3) v *
                  ((x⁻¹ : CliffordOneThreeˣ) : CliffordOneThree)) *
                CliffordAlgebra.involute (Q := realCliffordForm 1 3)
                  (x : CliffordOneThree)) := by
              rw [heq]
        _ = ((((x⁻¹ : CliffordOneThreeˣ) : CliffordOneThree) * (x : CliffordOneThree)) *
                CliffordAlgebra.ι (realCliffordForm 1 3) v) *
              (((x⁻¹ : CliffordOneThreeˣ) : CliffordOneThree) *
                CliffordAlgebra.involute (Q := realCliffordForm 1 3)
                  (x : CliffordOneThree)) := by
              simp only [mul_assoc]
        _ = CliffordAlgebra.ι (realCliffordForm 1 3) v * z := by
              simp only [Units.inv_mul, one_mul, z]
    have hZcomm : ∀ μ : Fin 4,
        weylCliffordRealHom z * weylGamma μ = weylGamma μ * weylCliffordRealHom z := by
      intro μ
      simpa [map_mul, weylCliffordRealHom_ι_single] using
        congrArg weylCliffordRealHom (hz_comm (Pi.single μ 1))
    obtain ⟨c, hc⟩ := matrix_commute_weylGamma_eq_scalar hZcomm
    have hEq : complexCliffordOneThreeEquivMatrixFour (1 ⊗ₜ[ℝ] z) =
        complexCliffordOneThreeEquivMatrixFour (c ⊗ₜ[ℝ] (1 : CliffordOneThree)) := by
      simp [hc]
    have hten := complexCliffordOneThreeEquivMatrixFour.injective hEq
    let reMap : ℂ →ₗ[ℝ] ℝ :=
      { toFun := Complex.re
        map_add' := Complex.add_re
        map_smul' := fun r w => by simp }
    have hz_eq : z = c.re • (1 : CliffordOneThree) := by
      have hre := congrArg (TensorProduct.lid ℝ CliffordOneThree)
        (congrArg (reMap.rTensor CliffordOneThree) hten)
      simpa [reMap, z] using hre
    have hz_inv : CliffordAlgebra.involute (Q := realCliffordForm 1 3) z * z = 1 := by
      calc
        CliffordAlgebra.involute (Q := realCliffordForm 1 3) z * z
            = (CliffordAlgebra.involute (Q := realCliffordForm 1 3)
                  ((x⁻¹ : CliffordOneThreeˣ) : CliffordOneThree) *
                (CliffordAlgebra.involute (Q := realCliffordForm 1 3)
                    (CliffordAlgebra.involute (Q := realCliffordForm 1 3)
                      (x : CliffordOneThree)) *
                  ((x⁻¹ : CliffordOneThreeˣ) : CliffordOneThree))) *
                CliffordAlgebra.involute (Q := realCliffordForm 1 3) (x : CliffordOneThree) := by
              simp only [z, map_mul, mul_assoc]
        _ = 1 := by
              rw [CliffordAlgebra.involute_involute, Units.mul_inv, mul_one, hinv_l]
    have hcre_sq : c.re * c.re = 1 := by
      have h1 : (c.re * c.re) • (1 : CliffordOneThree) = 1 := by
        have hz_inv' := hz_inv
        rw [hz_eq, map_smul, map_one, smul_mul_smul_comm, mul_one] at hz_inv'
        exact hz_inv'
      have hm := congrArg (fun a : Matrix (Fin 4) (Fin 4) ℂ => (a 0 0).re)
        (congrArg weylCliffordRealHom h1)
      simpa [map_smul, map_one] using hm
    have hinv_x : CliffordAlgebra.involute (Q := realCliffordForm 1 3) (x : CliffordOneThree) =
        c.re • (x : CliffordOneThree) := by
      calc
        CliffordAlgebra.involute (Q := realCliffordForm 1 3) (x : CliffordOneThree)
            = ((x : CliffordOneThree) * ((x⁻¹ : CliffordOneThreeˣ) : CliffordOneThree)) *
                CliffordAlgebra.involute (Q := realCliffordForm 1 3) (x : CliffordOneThree) := by
              rw [Units.mul_inv, one_mul]
        _ = (x : CliffordOneThree) * z := by simp only [z, mul_assoc]
        _ = (x : CliffordOneThree) * (c.re • (1 : CliffordOneThree)) := by rw [hz_eq]
        _ = c.re • (x : CliffordOneThree) := by simp
    intro m
    rcases mul_self_eq_one_iff.mp hcre_sq with h1 | hm1
    · rw [hinv_x, h1, one_smul]
      exact hx m
    · rw [hinv_x, hm1, neg_one_smul, neg_mul, neg_mul]
      exact Submodule.neg_mem _ (hx m)

/-- All inclusions in the hierarchy `Spin⁺(1,3) → Pin(1,3) → Γ_{1,3} → Cl(1,3)ˣ` and
`Spin⁺(1,3) → (Cl⁺(1,3))ˣ → Cl(1,3)ˣ` are injective. -/
theorem hierarchy_inclusions_injective :
    Function.Injective spinToPinOneThree ∧
    Function.Injective pinToLipschitzOneThree ∧
    Function.Injective lipschitzToCliffordUnitsOneThree ∧
    Function.Injective spinToEvenUnitsOneThree ∧
    Function.Injective evenUnitsToCliffordUnitsOneThree := by
  refine ⟨CliffordAlgebra.spinToCliffordFullCover_injective _,
    Subgroup.subtype_injective _,
    Subgroup.subtype_injective _,
    ?_,
    ?_⟩
  · intro s t h
    rw [spinToEvenUnitsOneThree_def] at h
    have h' := congrArg
      (fun u : (CliffordAlgebra.even (realCliffordForm 1 3))ˣ =>
        ((u : CliffordAlgebra.even (realCliffordForm 1 3)) : CliffordOneThree)) h
    simp only [MonoidHom.coe_toHomUnits, CliffordAlgebra.coe_spinGroupToEven_apply] at h'
    exact Subtype.ext h'
  · intro u v h
    apply Units.ext
    apply Subtype.ext
    simpa [evenUnitsToCliffordUnitsOneThree_def] using congrArg Units.val h

/-- Compatibility of the two chains `Spin⁺(1,3) → Pin(1,3) → Γ_{1,3} → Cl(1,3)ˣ` and
`Spin⁺(1,3) → (Cl⁺(1,3))ˣ → Cl(1,3)ˣ` into `Cl(1,3)ˣ`. -/
theorem spin_to_cliffordUnits_chains_agree (s : spinGroup (realCliffordForm 1 3)) :
    lipschitzToCliffordUnitsOneThree (pinToLipschitzOneThree (spinToPinOneThree s)) =
      evenUnitsToCliffordUnitsOneThree (spinToEvenUnitsOneThree s) := by
  apply Units.ext
  rw [lipschitzToCliffordUnitsOneThree_def, pinToLipschitzOneThree_def, spinToPinOneThree_def,
    evenUnitsToCliffordUnitsOneThree_def, spinToEvenUnitsOneThree_def]
  simp only [Subgroup.coe_subtype, CliffordAlgebra.coe_spinToCliffordFullCover_apply,
    CliffordAlgebra.coe_spinToLipschitz_apply, Units.coe_map, MonoidHom.coe_toHomUnits]
  change (s : CliffordOneThree) =
    ((CliffordAlgebra.spinGroupToEven (realCliffordForm 1 3) s :
      CliffordAlgebra.even (realCliffordForm 1 3)) : CliffordOneThree)
  exact (CliffordAlgebra.coe_spinGroupToEven_apply (realCliffordForm 1 3) s).symm

/-! ### Restricted Lorentz Group `SO⁺(1,3)`, Strict Inclusions, and Double-Cover Quotients -/

/-- The restricted Lorentz group `SO⁺(1,3)`, defined as the kernel of the spinor norm on
`SO(1,3)`. -/
noncomputable def restrictedLorentzGroup :
    Subgroup (QuadraticMap.specialOrthogonalGroup (realCliffordForm 1 3)) :=
  (CliffordAlgebra.spinorNorm (realCliffordForm 1 3)
    (nondegenerate_realCliffordForm 1 3)).ker

/-- Definition of `restrictedLorentzGroup`. -/
theorem restrictedLorentzGroup_def :
    restrictedLorentzGroup =
      (CliffordAlgebra.spinorNorm (realCliffordForm 1 3)
        (nondegenerate_realCliffordForm 1 3)).ker := by rfl

/-- `ker (spinToSpecialOrthogonal (realCliffordForm 1 3))` coincides with
`ker (spinToOrthogonal (realCliffordForm 1 3))`. -/
theorem ker_spinToSpecialOrthogonal_one_three_eq :
    (CliffordAlgebra.spinToSpecialOrthogonal (realCliffordForm 1 3)).ker =
      (CliffordAlgebra.spinToOrthogonal (realCliffordForm 1 3)).ker :=
  CliffordAlgebra.ker_spinToSpecialOrthogonal (realCliffordForm 1 3)

/-- The central element `-1` in `Pin(1,3)` is not `1`. -/
theorem spinToPinOneThree_negOne_ne_one :
    spinToPinOneThree
        (CliffordAlgebra.spinGroup.negOne (realCliffordForm 1 3)
          (nondegenerate_realCliffordForm 1 3).ne_zero) ≠ 1 := by
  intro h
  rw [← map_one spinToPinOneThree] at h
  have hspin := CliffordAlgebra.spinToCliffordFullCover_injective (realCliffordForm 1 3) h
  exact CliffordAlgebra.spinGroup.negOne_ne_one (realCliffordForm 1 3)
    (nondegenerate_realCliffordForm 1 3).ne_zero hspin

/-- Kernel characterization `ker(Pin(1,3) → O(1,3)) = {±1}` (Section 4 diagram). -/
theorem mem_ker_cliffordFullCoverToOrthogonal_one_three_iff
    (x : CliffordAlgebra.cliffordFullCover (realCliffordForm 1 3)) :
    x ∈ (CliffordAlgebra.cliffordFullCoverToOrthogonal (realCliffordForm 1 3)).ker ↔
      x = 1 ∨
        x = spinToPinOneThree
          (CliffordAlgebra.spinGroup.negOne (realCliffordForm 1 3)
            (nondegenerate_realCliffordForm 1 3).ne_zero) := by
  rw [spinToPinOneThree_def]
  exact CliffordAlgebra.mem_ker_cliffordFullCoverToOrthogonal_iff
    (nondegenerate_realCliffordForm 1 3)
    (fun ⟨r, hr⟩ => by nlinarith [mul_self_nonneg r]) x

/-- Kernel characterization `ker(Spin⁺(1,3) → SO⁺(1,3)) = {±1}` (Section 4 diagram). -/
theorem mem_ker_spinToOrthogonal_one_three_iff (s : spinGroup (realCliffordForm 1 3)) :
    s ∈ MonoidHom.ker (CliffordAlgebra.spinToOrthogonal (realCliffordForm 1 3)) ↔
      s = 1 ∨
        s = CliffordAlgebra.spinGroup.negOne (realCliffordForm 1 3)
          (nondegenerate_realCliffordForm 1 3).ne_zero := by
  exact CliffordAlgebra.mem_ker_spinToOrthogonal_iff (realCliffordForm 1 3)
    (nondegenerate_realCliffordForm 1 3) s

/-- Exact cardinality `|ker(Spin⁺(1,3) → SO⁺(1,3))| = 2`. -/
theorem card_ker_spinToSpecialOrthogonal_one_three :
    Nat.card (MonoidHom.ker (CliffordAlgebra.spinToSpecialOrthogonal (realCliffordForm 1 3))) =
      2 := by
  have hfin : 0 < Module.finrank ℝ (Fin (1 + 3) → ℝ) := by
    rw [Module.finrank_fin_fun]
    norm_num
  exact CliffordAlgebra.card_ker_spinToSpecialOrthogonal hfin (realCliffordForm 1 3)
    (nondegenerate_realCliffordForm 1 3)

/-- The quotient map `Pin(1,3) → O(1,3)` is surjective. -/
theorem cliffordFullCoverToOrthogonal_one_three_surjective :
    Function.Surjective (CliffordAlgebra.cliffordFullCoverToOrthogonal (realCliffordForm 1 3)) :=
  CliffordAlgebra.cliffordFullCoverToOrthogonal_surjective
    (nondegenerate_realCliffordForm 1 3)
    (fun a => (le_total 0 a).elim
      (fun h => Or.inl ⟨Real.sqrt a, (Real.mul_self_sqrt h).symm⟩)
      (fun h => Or.inr ⟨Real.sqrt (-a), (Real.mul_self_sqrt (neg_nonneg.mpr h)).symm⟩))

/-- Double-cover quotient isomorphism `Pin(1,3) / {±1} ≃* O(1,3)` (Section 4 diagram). -/
noncomputable def pinOneThreeQuotientEquivOrthogonal :
    (CliffordAlgebra.cliffordFullCover (realCliffordForm 1 3) ⧸
        (CliffordAlgebra.cliffordFullCoverToOrthogonal (realCliffordForm 1 3)).ker) ≃*
      QuadraticMap.orthogonalGroup (realCliffordForm 1 3) :=
  QuotientGroup.quotientKerEquivOfSurjective _ cliffordFullCoverToOrthogonal_one_three_surjective

/-- Definition of `pinOneThreeQuotientEquivOrthogonal`. -/
theorem pinOneThreeQuotientEquivOrthogonal_def :
    pinOneThreeQuotientEquivOrthogonal =
      QuotientGroup.quotientKerEquivOfSurjective _
        cliffordFullCoverToOrthogonal_one_three_surjective := by rfl

/-- Non-tautological double-cover quotient isomorphism `Spin⁺(1,3) / {±1} ≃* SO⁺(1,3)`
onto `restrictedLorentzGroup` (`ker (spinorNorm (realCliffordForm 1 3) _)`), constructed via
`CliffordAlgebra.spinToSpinorNormKernel_surjective`. -/
noncomputable def spinOneThreeQuotientEquivRestrictedLorentz :
    (spinGroup (realCliffordForm 1 3) ⧸
        (CliffordAlgebra.spinToOrthogonal (realCliffordForm 1 3)).ker) ≃*
      restrictedLorentzGroup :=
  (QuotientGroup.quotientMulEquivOfEq
    (by
      rw [← CliffordAlgebra.ker_spinToSpecialOrthogonal,
        ← CliffordAlgebra.ker_spinToSpinorNormKernel
          (realCliffordForm 1 3) (nondegenerate_realCliffordForm 1 3)])).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (CliffordAlgebra.spinToSpinorNormKernel (realCliffordForm 1 3)
        (nondegenerate_realCliffordForm 1 3))
      (CliffordAlgebra.spinToSpinorNormKernel_surjective
        (realCliffordForm 1 3) (nondegenerate_realCliffordForm 1 3)))

/-- Explicit action of `spinOneThreeQuotientEquivRestrictedLorentz` on a coset `⟦s⟧`:
its ambient `SO(1,3)` element is `CliffordAlgebra.spinToSpecialOrthogonal _ s`. -/
theorem coe_spinOneThreeQuotientEquivRestrictedLorentz_mk
    (s : spinGroup (realCliffordForm 1 3)) :
    ((spinOneThreeQuotientEquivRestrictedLorentz
        (QuotientGroup.mk s) : restrictedLorentzGroup) :
        QuadraticMap.specialOrthogonalGroup (realCliffordForm 1 3)) =
      CliffordAlgebra.spinToSpecialOrthogonal (realCliffordForm 1 3) s := by
  exact CliffordAlgebra.coe_spinToSpinorNormKernel_apply (realCliffordForm 1 3)
    (nondegenerate_realCliffordForm 1 3) s

/-- Orthochronous characterization of `SO⁺(1,3)`: an element `g ∈ SO(1,3)` lies in the kernel of
the spinor norm if and only if it preserves future time orientation `0 < (g e₀) 0`. -/
theorem mem_restrictedLorentzGroup_iff_orthochronous
    (g : QuadraticMap.specialOrthogonalGroup (realCliffordForm 1 3)) :
    g ∈ restrictedLorentzGroup ↔
      0 < (g : (Fin (1 + 3) → ℝ) ≃ₗ[ℝ] (Fin (1 + 3) → ℝ)) (Pi.single 0 1) 0 := by
  let Q := realCliffordForm 1 3
  let hQ := nondegenerate_realCliffordForm 1 3
  let e₀ : Fin (1 + 3) → ℝ := Pi.single 0 1
  have he₀Q : Q e₀ = 1 := by simp [Q, e₀]
  constructor
  · intro hg
    rw [restrictedLorentzGroup_def,
      ← CliffordAlgebra.range_spinToSpecialOrthogonal_eq_ker_spinorNorm] at hg
    obtain ⟨s, hs⟩ := hg
    let w : Fin (1 + 3) → ℝ :=
      (g : (Fin (1 + 3) → ℝ) ≃ₗ[ℝ] (Fin (1 + 3) → ℝ)) e₀
    have hw_spin : w = CliffordAlgebra.spinVectorAction Q s e₀ := by
      dsimp [w]
      rw [← hs, CliffordAlgebra.coe_spinToSpecialOrthogonal_apply]
    have hιw : CliffordAlgebra.ι Q w =
        (s : CliffordOneThree) * CliffordAlgebra.ι Q e₀ * star (s : CliffordOneThree) := by
      rw [hw_spin]
      exact CliffordAlgebra.ι_spinVectorAction_apply Q s e₀
    let M : Matrix (Fin 4) (Fin 4) ℂ := weylCliffordRealHom (s : CliffordOneThree)
    have hstar : star (s : CliffordOneThree) =
        CliffordAlgebra.reverse (s : CliffordOneThree) :=
      (CliffordAlgebra.reverse_eq_star_of_mem_even
        ⟨(s : CliffordOneThree), spinGroup.mem_even s.2⟩).symm
    have hMιw : weylCliffordRealHom (CliffordAlgebra.ι Q w) * weylGamma 0 = M * Mᴴ := by
      have hι0 : weylCliffordRealHom (CliffordAlgebra.ι Q e₀) = weylGamma 0 :=
        weylCliffordRealHom_ι_single 0
      calc
        weylCliffordRealHom (CliffordAlgebra.ι Q w) * weylGamma 0
            = (M * weylGamma 0 * (weylGamma 0 * Mᴴ * weylGamma 0)) * weylGamma 0 := by
                rw [hιw, hstar, map_mul, map_mul, hι0, ← tauGammaZero_weylCliffordRealHom,
                  tauGammaZero_def]
        _ = M * ((weylGamma 0 * weylGamma 0) * Mᴴ * (weylGamma 0 * weylGamma 0)) := by
              simp only [Matrix.mul_assoc]
        _ = M * Mᴴ := by simp [weylGamma_zero_mul_self]
    have hM_ne : M ≠ 0 := by
      intro hM0
      have h1 : M * weylCliffordRealHom ((s⁻¹ : spinGroup Q) : CliffordOneThree) = 1 := by
        rw [← map_mul]
        have hs_inv : (s : CliffordOneThree) * ((s⁻¹ : spinGroup Q) : CliffordOneThree) = 1 := by
          calc
            (s : CliffordOneThree) * ((s⁻¹ : spinGroup Q) : CliffordOneThree)
                = ((s * s⁻¹ : spinGroup Q) : CliffordOneThree) := rfl
            _ = ((1 : spinGroup Q) : CliffordOneThree) := by rw [mul_inv_cancel]
            _ = 1 := rfl
        rw [hs_inv, map_one]
      rw [hM0, zero_mul] at h1
      exact zero_ne_one h1
    have htr_pos : 0 < (M * Mᴴ).trace.re := by
      have htr_sum : (M * Mᴴ).trace.re =
          ∑ i : Fin 4, ∑ j : Fin 4, Complex.normSq (M i j) := by
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.mul_conj,
          Complex.normSq_apply]
      obtain ⟨i₀, j₀, hij₀⟩ : ∃ i j : Fin 4, M i j ≠ 0 := by
        by_contra hzero
        push Not at hzero
        apply hM_ne
        ext i j
        exact hzero i j
      have hns_pos : 0 < Complex.normSq (M i₀ j₀) := Complex.normSq_pos.mpr hij₀
      have hrow_pos : 0 < ∑ j : Fin 4, Complex.normSq (M i₀ j) :=
        Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _) ⟨j₀, Finset.mem_univ _, hns_pos⟩
      rw [htr_sum]
      exact Finset.sum_pos'
        (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)
        ⟨i₀, Finset.mem_univ _, hrow_pos⟩
    have hw_exp : w = w 0 • Pi.single 0 (1 : ℝ) + w 1 • Pi.single 1 (1 : ℝ) +
        w 2 • Pi.single 2 (1 : ℝ) + w 3 • Pi.single 3 (1 : ℝ) := by
      ext i
      fin_cases i <;> simp
    have hlhs_tr : (weylCliffordRealHom (CliffordAlgebra.ι Q w) * weylGamma 0).trace.re =
        4 * w 0 := by
      have hlin : weylCliffordRealHom (CliffordAlgebra.ι Q w) =
          w 0 • weylGamma 0 + w 1 • weylGamma 1 + w 2 • weylGamma 2 + w 3 • weylGamma 3 := by
        have h0 : weylCliffordRealHom (CliffordAlgebra.ι Q (Pi.single 0 (1 : ℝ))) = weylGamma 0 :=
          weylCliffordRealHom_ι_single 0
        have h1 : weylCliffordRealHom (CliffordAlgebra.ι Q (Pi.single 1 (1 : ℝ))) = weylGamma 1 :=
          weylCliffordRealHom_ι_single 1
        have h2 : weylCliffordRealHom (CliffordAlgebra.ι Q (Pi.single 2 (1 : ℝ))) = weylGamma 2 :=
          weylCliffordRealHom_ι_single 2
        have h3 : weylCliffordRealHom (CliffordAlgebra.ι Q (Pi.single 3 (1 : ℝ))) = weylGamma 3 :=
          weylCliffordRealHom_ι_single 3
        calc
          weylCliffordRealHom (CliffordAlgebra.ι Q w)
              = weylCliffordRealHom (CliffordAlgebra.ι Q
                  (w 0 • Pi.single 0 (1 : ℝ) + w 1 • Pi.single 1 (1 : ℝ) +
                    w 2 • Pi.single 2 (1 : ℝ) + w 3 • Pi.single 3 (1 : ℝ))) := by
                  rw [← hw_exp]
          _ = _ := by
                simp only [map_add, map_smul, h0, h1, h2, h3]
      rw [hlin]
      simp only [add_mul, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul,
        Complex.add_re, Complex.smul_re]
      have htr0 : (weylGamma 0 * weylGamma 0).trace.re = 4 := by
        rw [weylGamma_zero_mul_self]
        simp
      have htr1 : (weylGamma 1 * weylGamma 0).trace.re = 0 := by
        simp [weylGamma_def, pauliOne_def, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Fin.sum_univ_four]
      have htr2 : (weylGamma 2 * weylGamma 0).trace.re = 0 := by
        simp [weylGamma_def, pauliTwo_def, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Fin.sum_univ_four]
      have htr3 : (weylGamma 3 * weylGamma 0).trace.re = 0 := by
        simp [weylGamma_def, pauliThree_def, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Fin.sum_univ_four]
      rw [htr0, htr1, htr2, htr3]
      simp [smul_eq_mul, mul_comm]
    rw [← hMιw, hlhs_tr] at htr_pos
    change 0 < w 0
    linarith
  · intro hw0
    change 0 < ((g : (Fin (1 + 3) → ℝ) ≃ₗ[ℝ] (Fin (1 + 3) → ℝ)) e₀) 0 at hw0
    let w : Fin (1 + 3) → ℝ := (g : (Fin (1 + 3) → ℝ) ≃ₗ[ℝ] (Fin (1 + 3) → ℝ)) e₀
    have hg_orth : (g : (Fin (1 + 3) → ℝ) ≃ₗ[ℝ] (Fin (1 + 3) → ℝ)) ∈
        QuadraticMap.orthogonalGroup Q :=
      ((TauCeti.QuadraticMap.mem_specialOrthogonalGroup_iff).mp g.2).1
    have hwQ : Q w = 1 := by
      have hmap := (TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp hg_orth) e₀
      exact hmap.trans he₀Q
    have hQ_coords : w 0 * w 0 - (w 1 * w 1 + w 2 * w 2 + w 3 * w 3) = 1 := by
      have h := hwQ
      rw [show Q = realCliffordForm 1 3 from rfl, realCliffordForm_apply, Fin.sum_univ_four] at h
      simp only [realCliffordWeight_of_lt (p := 1) (q := 3) (i := 0) (by decide),
        realCliffordWeight_of_le (p := 1) (q := 3) (i := 1) (by decide),
        realCliffordWeight_of_le (p := 1) (q := 3) (i := 2) (by decide),
        realCliffordWeight_of_le (p := 1) (q := 3) (i := 3) (by decide)] at h
      linarith
    have hw0_ge : 1 ≤ w 0 := by
      have hsq : w 0 * w 0 ≥ 1 := by
        nlinarith [mul_self_nonneg (w 1), mul_self_nonneg (w 2), mul_self_nonneg (w 3)]
      nlinarith
    let u : Fin (1 + 3) → ℝ := w + e₀
    have huQ : Q u = 2 * (w 0 + 1) := by
      rw [show Q = realCliffordForm 1 3 from rfl, realCliffordForm_apply, Fin.sum_univ_four]
      simp only [u, Pi.add_apply, e₀, Pi.single_apply, Fin.isValue,
        realCliffordWeight_of_lt (p := 1) (q := 3) (i := 0) (by decide),
        realCliffordWeight_of_le (p := 1) (q := 3) (i := 1) (by decide),
        realCliffordWeight_of_le (p := 1) (q := 3) (i := 2) (by decide),
        realCliffordWeight_of_le (p := 1) (q := 3) (i := 3) (by decide)]
      simp only [↓reduceIte, Fin.reduceEq, add_zero]
      linear_combination hQ_coords
    have huQ_pos : 0 < Q u := by linarith
    let : Invertible (Q e₀) := ⟨1, by simp [he₀Q], by simp [he₀Q]⟩
    let : Invertible (Q u) := ⟨(Q u)⁻¹, inv_mul_cancel₀ huQ_pos.ne', mul_inv_cancel₀ huQ_pos.ne'⟩
    let r := QuadraticMap.reflectionPairSpecialOrthogonal Q e₀ u
    have hr_norm : CliffordAlgebra.spinorNorm Q hQ r = 1 := by
      rw [TauCeti.QuadraticMap.spinorNorm_reflectionPairSpecialOrthogonal,
        TauCeti.squareClassHom_eq_one_iff]
      refine ⟨Units.mk0 (Real.sqrt (Q u)) (Real.sqrt_ne_zero'.mpr huQ_pos), ?_⟩
      ext
      simp only [Units.val_mul, Units.val_mk0, val_unitOfInvertible, he₀Q, one_mul,
        Real.mul_self_sqrt huQ_pos.le]
    have hr_w : (r : (Fin (1 + 3) → ℝ) ≃ₗ[ℝ] (Fin (1 + 3) → ℝ)) w = e₀ := by
      rw [QuadraticMap.reflectionPairSpecialOrthogonal_apply]
      have h1 : TauCeti.QuadraticMap.reflection Q u w = -e₀ :=
        TauCeti.QuadraticMap.reflection_add_apply_eq_neg_of_map_eq Q w e₀ (hwQ.trans he₀Q.symm)
      rw [h1, map_neg, TauCeti.QuadraticMap.reflection_apply_self, neg_neg]
    let h := r * g
    have hh_fix : (h : (Fin (1 + 3) → ℝ) ≃ₗ[ℝ] (Fin (1 + 3) → ℝ)) e₀ = e₀ := by
      change (r : (Fin (1 + 3) → ℝ) ≃ₗ[ℝ] (Fin (1 + 3) → ℝ)) w = e₀
      exact hr_w
    let ePos := TauCeti.realCliffordPositiveSplitIsometry 0 3
    have hePos_e0 : ePos e₀ = (0, 1) := by
      ext i
      · change (ePos e₀).1 i = 0
        have hi : i = Fin.natAdd 0 i := Fin.ext (Nat.zero_add i.1).symm
        rw [hi, TauCeti.realCliffordPositiveSplitIsometry_fst_neg]
        refine Pi.single_eq_of_ne ?_ _
        intro h0
        have hval := congrArg Fin.val h0
        simp [Fin.val_natAdd] at hval
      · change (ePos e₀).2 = 1
        rw [TauCeti.realCliffordPositiveSplitIsometry_snd]
        · convert Pi.single_eq_same (M := fun _ => ℝ) (0 : Fin (1 + 3)) (1 : ℝ)
          exact Fin.ext rfl
    let hProd := ePos.specialOrthogonalGroupCongr h
    have hhProd_mem :
        hProd ∈ QuadraticMap.specialOrthogonalGroupProdLastStabilizer (realCliffordForm 0 3) := by
      rw [QuadraticMap.mem_specialOrthogonalGroupProdLastStabilizer_iff]
      change (ePos.specialOrthogonalGroupCongr h :
          ((Fin (0 + 3) → ℝ) × ℝ) ≃ₗ[ℝ] ((Fin (0 + 3) → ℝ) × ℝ)) (0, 1) = (0, 1)
      rw [← hePos_e0, QuadraticMap.IsometryEquiv.coe_specialOrthogonalGroupCongr_apply,
        ePos.symm_apply_apply, hh_fix]
    have h2reg : IsRegular (2 : ℝ) := (two_ne_zero : (2 : ℝ) ≠ 0).isUnit.isRegular
    let h₀₃ := (QuadraticMap.specialOrthogonalGroupEquivProdLastStabilizer
      (realCliffordForm 0 3) h2reg).symm ⟨hProd, hhProd_mem⟩
    have hh₀₃_eq : ∀ x : (Fin (0 + 3) → ℝ) × ℝ,
        (hProd : ((Fin (0 + 3) → ℝ) × ℝ) ≃ₗ[ℝ] ((Fin (0 + 3) → ℝ) × ℝ)) x =
          ((h₀₃ : (Fin (0 + 3) → ℝ) ≃ₗ[ℝ] (Fin (0 + 3) → ℝ)) x.1, x.2) := by
      intro x
      have heq := (QuadraticMap.specialOrthogonalGroupEquivProdLastStabilizer
        (realCliffordForm 0 3) h2reg).apply_symm_apply ⟨hProd, hhProd_mem⟩
      have hcoe := congrArg
        (fun y : QuadraticMap.specialOrthogonalGroupProdLastStabilizer (realCliffordForm 0 3) =>
          (y.1 : ((Fin (0 + 3) → ℝ) × ℝ) ≃ₗ[ℝ] ((Fin (0 + 3) → ℝ) × ℝ)) x)
        heq
      rw [QuadraticMap.coe_specialOrthogonalGroupEquivProdLastStabilizer_apply] at hcoe
      exact hcoe.symm
    let h₀₃Neg : QuadraticMap.specialOrthogonalGroup (-(realCliffordForm 0 3)) :=
      ⟨(h₀₃ : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)), by
        rw [TauCeti.QuadraticMap.mem_specialOrthogonalGroup_iff, TauCeti.orthogonalGroup_neg]
        exact (TauCeti.QuadraticMap.mem_specialOrthogonalGroup_iff).mp h₀₃.2⟩
    let h₃ := (TauCeti.realCliffordFormNegIsometry 0 3).specialOrthogonalGroupCongr h₀₃Neg
    obtain ⟨s₃, hs₃⟩ :=
      CliffordAlgebra.spinToSpecialOrthogonal_surjective_of_posDef
        (realCliffordForm 3 0) (TauCeti.posDef_realCliffordForm_zero 3) h₃
    let s₀₃ : spinGroup (realCliffordForm 0 3) :=
      (CliffordAlgebra.realCliffordSpinGroupEquivNeg 0 3).symm s₃
    have hs₀₃_action : ∀ m : Fin 3 → ℝ,
        CliffordAlgebra.spinVectorAction (realCliffordForm 0 3) s₀₃ m =
          (h₀₃ : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) m := by
      intro m
      have heq := (TauCeti.realCliffordFormNegIsometry 0 3).coe_specialOrthogonalGroupCongr_apply
        h₀₃Neg (TauCeti.realCliffordFormNegIsometry 0 3 m)
      have hact := CliffordAlgebra.spinVectorAction_realCliffordSpinGroupEquivNeg 0 3 s₀₃ m
      rw [MulEquiv.apply_symm_apply] at hact
      change (h₃ : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ))
          ((TauCeti.realCliffordFormNegIsometry 0 3) m) =
        (TauCeti.realCliffordFormNegIsometry 0 3)
          ((h₀₃ : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ))
            ((TauCeti.realCliffordFormNegIsometry 0 3).symm
              ((TauCeti.realCliffordFormNegIsometry 0 3) m))) at heq
      rw [← hs₃, CliffordAlgebra.coe_spinToSpecialOrthogonal_apply, hact,
        (TauCeti.realCliffordFormNegIsometry 0 3).symm_apply_apply] at heq
      exact (TauCeti.realCliffordFormNegIsometry 0 3).injective
        (by exact_mod_cast heq)
    let : Invertible (2 : ℝ) :=
      ⟨(2 : ℝ)⁻¹, inv_mul_cancel₀ two_ne_zero, mul_inv_cancel₀ two_ne_zero⟩
    let s : spinGroup Q :=
      (ePos.symm.toIsometry.comp
        (QuadraticMap.Isometry.inl (realCliffordForm 0 3) QuadraticMap.sq)).spinGroupMap s₀₃
    have hs_eq : CliffordAlgebra.spinToSpecialOrthogonal Q s = h := by
      ext v
      rw [CliffordAlgebra.coe_spinToSpecialOrthogonal_apply]
      have hprod_act := QuadraticMap.IsometryEquiv.spinGroupMap_spinVectorAction_prod
        ePos s₀₃ (ePos v).1 (ePos v).2
      have hsymm : ePos.symm ((ePos v).1, (ePos v).2) = v := ePos.symm_apply_apply v
      rw [hsymm] at hprod_act
      rw [hprod_act, hs₀₃_action, ← hh₀₃_eq (ePos v),
        QuadraticMap.IsometryEquiv.coe_specialOrthogonalGroupCongr_apply,
        ePos.symm_apply_apply, ePos.symm_apply_apply]
    have hh_norm : CliffordAlgebra.spinorNorm Q hQ h = 1 := by
      rw [← hs_eq]
      exact CliffordAlgebra.spinorNorm_spinToSpecialOrthogonal Q hQ s
    have hg_norm : CliffordAlgebra.spinorNorm Q hQ g = 1 := by
      have hmul : CliffordAlgebra.spinorNorm Q hQ h =
          CliffordAlgebra.spinorNorm Q hQ r * CliffordAlgebra.spinorNorm Q hQ g :=
        map_mul (CliffordAlgebra.spinorNorm Q hQ) r g
      rw [hh_norm, hr_norm, one_mul] at hmul
      exact hmul.symm
    rw [restrictedLorentzGroup_def, MonoidHom.mem_ker]
    exact hg_norm

/-- Matrix characterization of `SO⁺(1,3)`: `g ∈ SO(1,3)` lies in `SO⁺(1,3)` if and only if its
`GL(4, ℝ)` matrix entry `(0, 0)` is positive. -/
theorem mem_restrictedLorentzGroup_iff_matrix_zero_zero_pos
    (g : QuadraticMap.specialOrthogonalGroup (realCliffordForm 1 3)) :
    g ∈ restrictedLorentzGroup ↔
      0 < QuadraticMap.specialOrthogonalToGeneralLinear (realCliffordForm 1 3) g 0 0 := by
  rw [mem_restrictedLorentzGroup_iff_orthochronous,
    QuadraticMap.specialOrthogonalToGeneralLinear_apply]

/-- Properness `SO⁺(1,3) < SO(1,3)`: spatial–temporal double reflection has spinor norm `-1 ≠ 1`
(and `(0,0)` entry `-1`). -/
theorem restrictedLorentzGroup_lt_top : restrictedLorentzGroup < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  let Q := realCliffordForm 1 3
  let hQ := nondegenerate_realCliffordForm 1 3
  let e₀ : Fin (1 + 3) → ℝ := Pi.single 0 1
  let e₁ : Fin (1 + 3) → ℝ := Pi.single 1 1
  have he₀Q : Q e₀ = 1 := by simp [Q, e₀]
  have he₁Q : Q e₁ = -1 := by simp [Q, e₁]
  let : Invertible (Q e₀) := ⟨1, by simp [he₀Q], by simp [he₀Q]⟩
  let : Invertible (Q e₁) := ⟨-1, by simp [he₁Q], by simp [he₁Q]⟩
  let g := QuadraticMap.reflectionPairSpecialOrthogonal Q e₀ e₁
  have hmem : g ∈ restrictedLorentzGroup := by
    rw [htop]
    trivial
  rw [restrictedLorentzGroup_def, MonoidHom.mem_ker,
    TauCeti.QuadraticMap.spinorNorm_reflectionPairSpecialOrthogonal,
    TauCeti.squareClassHom_eq_one_iff] at hmem
  rcases hmem with ⟨u, hu⟩
  have huval := congrArg Units.val hu
  change (unitOfInvertible (Q e₀) : ℝ) * (unitOfInvertible (Q e₁) : ℝ) = (u : ℝ) * (u : ℝ) at huval
  rw [val_unitOfInvertible, val_unitOfInvertible, he₀Q, he₁Q] at huval
  nlinarith [mul_self_nonneg (u : ℝ)]

/-- Properness `SO(1,3) < O(1,3)`: time reversal `reflectionOrthogonal e₀` has determinant `-1`
and therefore lies outside `(specialOrthogonalToOrthogonal (realCliffordForm 1 3)).range`. -/
theorem specialOrthogonalToOrthogonal_range_lt_top :
    (QuadraticMap.specialOrthogonalToOrthogonal (realCliffordForm 1 3)).range < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  let Q := realCliffordForm 1 3
  let e₀ : Fin (1 + 3) → ℝ := Pi.single 0 1
  have he₀Q : Q e₀ = 1 := by simp [Q, e₀]
  let : Invertible (Q e₀) := ⟨1, by simp [he₀Q], by simp [he₀Q]⟩
  let r₀ := TauCeti.QuadraticMap.reflectionOrthogonal Q e₀
  have hmem : r₀ ∈ (QuadraticMap.specialOrthogonalToOrthogonal Q).range := by
    rw [htop]
    trivial
  rw [QuadraticMap.range_specialOrthogonalToOrthogonal,
    QuadraticMap.mem_specialOrthogonalWithin_iff] at hmem
  have hdet : LinearEquiv.det (r₀ : (Fin (1 + 3) → ℝ) ≃ₗ[ℝ] (Fin (1 + 3) → ℝ)) = (-1 : ℝˣ) := by
    rw [TauCeti.QuadraticMap.coe_reflectionOrthogonal]
    exact TauCeti.QuadraticMap.det_reflection Q e₀
  rw [hdet] at hmem
  have hval := congrArg Units.val hmem
  norm_num at hval

/-! ### Strict Properness of Every Solid Inclusion in Eq. (11) and Section 4 Diagrams -/

private lemma clifford_single_sq_zero :
    CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single 0 1) *
      CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single 0 1) = 1 := by
  rw [CliffordAlgebra.ι_sq_scalar, realCliffordForm_apply_single,
    realCliffordWeight_of_lt (by decide), one_pow, mul_one, map_one]

private lemma clifford_single_sq_neg {μ : Fin (1 + 3)} (hμ : 1 ≤ (μ : ℕ)) :
    CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single μ 1) *
      CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single μ 1) = -1 := by
  rw [CliffordAlgebra.ι_sq_scalar, realCliffordForm_apply_single,
    realCliffordWeight_of_le hμ, one_pow, mul_one, map_neg, map_one]

private lemma clifford_single_anticomm {μ ν : Fin (1 + 3)} (h : μ ≠ ν) :
    CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single μ 1) *
        CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single ν 1) =
      -(CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single ν 1) *
        CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single μ 1)) := by
  have hc := clifford_anticomm 1 3 (Pi.single μ 1) (Pi.single ν 1)
  have hpol : QuadraticMap.polar (realCliffordForm 1 3) (Pi.single μ 1) (Pi.single ν 1) = 0 := by
    rw [polar_realCliffordForm_single]
    simp [h]
  rw [hpol, map_zero] at hc
  exact eq_neg_of_add_eq_zero_left hc

private lemma ι_single_zero_not_mem_even :
    CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single 0 1) ∉
      CliffordAlgebra.even (realCliffordForm 1 3) := by
  intro hev
  have hinv : CliffordAlgebra.involute (Q := realCliffordForm 1 3)
      (CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single 0 1)) =
      CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single 0 1) :=
    CliffordAlgebra.involute_eq_of_mem_even hev
  rw [CliffordAlgebra.involute_ι] at hinv
  have hm := congrArg weylCliffordRealHom hinv
  rw [map_neg, weylCliffordRealHom_ι_single] at hm
  have h02 := congrFun (congrFun hm 0) 2
  simp [weylGamma_zero_eq] at h02
  norm_num at h02

/-- `Spin⁺(1,3) → Pin(1,3)` is strictly proper (`e₀ ∈ Pin(1,3) \ Spin⁺(1,3)`). -/
theorem spinToPinOneThree_not_surjective : ¬ Function.Surjective spinToPinOneThree := by
  let v₀ : Fin (1 + 3) → ℝ := Pi.single 0 1
  have hv₀ : realCliffordForm 1 3 v₀ = 1 := by
    simp [v₀]
  let : Invertible (realCliffordForm 1 3 v₀) := ⟨1, by simp [hv₀], by simp [hv₀]⟩
  let u₀ : _root_.lipschitzGroup (realCliffordForm 1 3) :=
    ⟨CliffordAlgebra.unitι (realCliffordForm 1 3) v₀,
      CliffordAlgebra.unitι_mem_lipschitzGroup v₀⟩
  have hu₀ : u₀ ∈ CliffordAlgebra.cliffordFullCover (realCliffordForm 1 3) := by
    rw [CliffordAlgebra.mem_cliffordFullCover_iff]
    left
    ext1
    simp [u₀, CliffordAlgebra.cliffordNorm_unitι, hv₀]
  let p₀ : CliffordAlgebra.cliffordFullCover (realCliffordForm 1 3) := ⟨u₀, hu₀⟩
  intro hsurj
  obtain ⟨s, hs⟩ := hsurj p₀
  have hcoe : (s : CliffordAlgebra (realCliffordForm 1 3)) =
      CliffordAlgebra.ι (realCliffordForm 1 3) v₀ := by
    have := congrArg
      (fun x : CliffordAlgebra.cliffordFullCover (realCliffordForm 1 3) =>
        (((x : _root_.lipschitzGroup (realCliffordForm 1 3)) :
          (CliffordAlgebra (realCliffordForm 1 3))ˣ) :
          CliffordAlgebra (realCliffordForm 1 3)))
      hs
    simpa [p₀, u₀, spinToPinOneThree_def, CliffordAlgebra.coe_spinToCliffordFullCover_apply,
      CliffordAlgebra.coe_spinToLipschitz_apply, CliffordAlgebra.coe_unitι] using this
  have hev : CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single 0 1) ∈
      CliffordAlgebra.even (realCliffordForm 1 3) := by
    change CliffordAlgebra.ι (realCliffordForm 1 3) v₀ ∈ CliffordAlgebra.evenOdd _ 0
    rw [← hcoe]
    exact spinGroup.mem_even s.2
  exact ι_single_zero_not_mem_even hev

/-- `Pin(1,3) → Γ_{1,3}` is strictly proper (`2 • 1 ∈ Γ_{1,3} \ Pin(1,3)`). -/
theorem pinToLipschitzOneThree_not_surjective :
    ¬ Function.Surjective pinToLipschitzOneThree := by
  have hQ : ∃ v : Fin (1 + 3) → ℝ, IsUnit (realCliffordForm 1 3 v) :=
    ⟨Pi.single 0 1, by simp⟩
  let g₂ := CliffordAlgebra.scalarUnits (realCliffordForm 1 3) hQ (Units.mk0 2 two_ne_zero)
  intro hsurj
  obtain ⟨p, hp⟩ := hsurj g₂
  have hmem : g₂ ∈ CliffordAlgebra.cliffordFullCover (realCliffordForm 1 3) := by
    rw [← hp]
    exact p.2
  rw [CliffordAlgebra.mem_cliffordFullCover_iff, CliffordAlgebra.cliffordNorm_scalarUnits] at hmem
  rcases hmem with h1 | hm1
  · have := congrArg Units.val h1
    norm_num at this
  · have := congrArg Units.val hm1
    norm_num at this

/-- `Γ_{1,3} → Cl(1,3)ˣ` is strictly proper (`1 + e₀ e₁ e₂ ∈ Cl(1,3)ˣ \ Γ_{1,3}`). -/
theorem lipschitzToCliffordUnitsOneThree_not_surjective :
    ¬ Function.Surjective lipschitzToCliffordUnitsOneThree := by
  let e₀ : CliffordOneThree := CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single 0 1)
  let e₁ : CliffordOneThree := CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single 1 1)
  let e₂ : CliffordOneThree := CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single 2 1)
  have he₀_sq : e₀ * e₀ = 1 := clifford_single_sq_zero
  have he₁_sq : e₁ * e₁ = -1 := clifford_single_sq_neg (by decide)
  have he₂_sq : e₂ * e₂ = -1 := clifford_single_sq_neg (by decide)
  have hac01 : e₁ * e₀ = -(e₀ * e₁) := clifford_single_anticomm (by decide)
  have hac02 : e₂ * e₀ = -(e₀ * e₂) := clifford_single_anticomm (by decide)
  have hac12 : e₂ * e₁ = -(e₁ * e₂) := clifford_single_anticomm (by decide)
  let t : CliffordOneThree := e₀ * e₁ * e₂
  have ht_sq : t * t = -1 := by
    calc
      (e₀ * e₁ * e₂) * (e₀ * e₁ * e₂)
          = e₀ * e₁ * (e₂ * e₀) * e₁ * e₂ := by simp only [mul_assoc]
      _ = -(e₀ * (e₁ * e₀) * e₂ * e₁ * e₂) := by
            rw [hac02]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = (e₀ * e₀) * e₁ * e₂ * e₁ * e₂ := by
            rw [hac01]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = e₁ * (e₂ * e₁) * e₂ := by rw [he₀_sq, one_mul]; simp only [mul_assoc]
      _ = -((e₁ * e₁) * (e₂ * e₂)) := by rw [hac12]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -((-1) * (-1)) := by rw [he₁_sq, he₂_sq]
      _ = -1 := by simp
  have hmul_l : (1 + t) * ((1 / 2 : ℝ) • (1 - t)) = 1 := by
    rw [mul_smul_comm, add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, ht_sq]
    have h2 : 1 - t + (t - (-1 : CliffordOneThree)) = (2 : ℝ) • (1 : CliffordOneThree) := by
      rw [two_smul]
      abel
    rw [h2, smul_smul]
    norm_num
  have hmul_r : ((1 / 2 : ℝ) • (1 - t)) * (1 + t) = 1 := by
    rw [smul_mul_assoc, mul_add, sub_mul, sub_mul, mul_one, mul_one, one_mul, ht_sq]
    have h2 : 1 - t + (t - (-1 : CliffordOneThree)) = (2 : ℝ) • (1 : CliffordOneThree) := by
      rw [two_smul]
      abel
    rw [h2, smul_smul]
    norm_num
  let u : CliffordOneThreeˣ := ⟨1 + t, (1 / 2 : ℝ) • (1 - t), hmul_l, hmul_r⟩
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj u
  have hxcoe : ((x : CliffordOneThreeˣ) : CliffordOneThree) = 1 + t :=
    congrArg (fun g : CliffordOneThreeˣ => (g : CliffordOneThree)) hx
  obtain ⟨p, hp⟩ := _root_.lipschitzGroup.exists_mem_evenOdd x.2
  rw [hxcoe] at hp
  have hinv_t : CliffordAlgebra.involute (Q := realCliffordForm 1 3) t = -t := by
    simp [t, e₀, e₁, e₂, map_mul, CliffordAlgebra.involute_ι]
  have hinv : CliffordAlgebra.involute (Q := realCliffordForm 1 3) (1 + t) = 1 - t := by
    rw [map_add, map_one, hinv_t, sub_eq_add_neg]
  fin_cases p
  · have hev := CliffordAlgebra.involute_eq_of_mem_even hp
    rw [hinv] at hev
    have h2t : (2 : ℝ) • t = 0 := by
      have : (1 + t) - (1 - t) = 0 := by rw [hev, sub_self]
      have hsub : (1 + t) - (1 - t) = (2 : ℝ) • t := by rw [two_smul]; abel
      rw [← hsub, this]
    have ht0 : t = 0 := smul_right_injective CliffordOneThree (two_ne_zero : (2 : ℝ) ≠ 0)
      (by simpa using h2t)
    have hm := congrArg weylCliffordRealHom
      (by rw [← ht_sq, ht0, mul_zero] : (0 : CliffordOneThree) = -1)
    rw [map_zero, map_neg, map_one] at hm
    have h00 := congrFun (congrFun hm 0) 0
    norm_num at h00
  · have hodd := CliffordAlgebra.involute_eq_of_mem_odd hp
    rw [hinv] at hodd
    have h2 : (2 : ℝ) • (1 : CliffordOneThree) = 0 := by
      have : (1 - t) + (1 + t) = 0 := by rw [hodd, neg_add_cancel]
      have hadd : (1 - t) + (1 + t) = (2 : ℝ) • (1 : CliffordOneThree) := by
        rw [two_smul]; abel
      rw [← hadd, this]
    have hm := congrArg weylCliffordRealHom h2
    rw [map_smul, map_one, map_zero] at hm
    have h00 := congrFun (congrFun hm 0) 0
    norm_num at h00

/-- `Spin⁺(1,3) → (Cl⁺(1,3))ˣ` is strictly proper (`2 • 1 ∈ (Cl⁺(1,3))ˣ \ Spin⁺(1,3)`). -/
theorem spinToEvenUnitsOneThree_not_surjective :
    ¬ Function.Surjective spinToEvenUnitsOneThree := by
  let u2 : (CliffordAlgebra.even (realCliffordForm 1 3))ˣ :=
    Units.map (algebraMap ℝ (CliffordAlgebra.even (realCliffordForm 1 3))).toMonoidHom
      (Units.mk0 2 two_ne_zero)
  intro hsurj
  obtain ⟨s, hs⟩ := hsurj u2
  have hmap := congrArg cliffordOneThreeEvenUnitsEquivGL2C hs
  rw [← tikzcd_bottom_square_commutes s] at hmap
  have hdet := congrArg Matrix.GeneralLinearGroup.det hmap
  rw [sl2CToGL2C_def, Matrix.SpecialLinearGroup.coeToGL_det] at hdet
  have hrhs :
      Matrix.GeneralLinearGroup.det (cliffordOneThreeEvenUnitsEquivGL2C u2) =
        Units.mk0 (4 : ℂ) (by norm_num) := by
    have hu2eq : cliffordOneThreeEvenUnitsEquivGL2C u2 =
        Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (2 : ℂ) two_ne_zero) := by
      apply Units.ext
      rw [cliffordOneThreeEvenUnitsEquivGL2C_def, Units.coe_mapEquiv, RingEquiv.coe_toMulEquiv,
        AlgEquiv.coe_toRingEquiv]
      change cliffordOneThreeEvenEquivMatrixTwoC
          (algebraMap ℝ (CliffordAlgebra.even (realCliffordForm 1 3)) (2 : ℝ)) =
        Matrix.scalar (Fin 2) (2 : ℂ)
      rw [AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
    rw [hu2eq, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
    ext
    norm_num
  rw [hrhs] at hdet
  have hval := congrArg Units.val hdet
  norm_num at hval

/-- `(Cl⁺(1,3))ˣ → Cl(1,3)ˣ` is strictly proper (`e₀ ∈ Cl(1,3)ˣ \ (Cl⁺(1,3))ˣ`). -/
theorem evenUnitsToCliffordUnitsOneThree_not_surjective :
    ¬ Function.Surjective evenUnitsToCliffordUnitsOneThree := by
  let v₀ : Fin (1 + 3) → ℝ := Pi.single 0 1
  have hv₀ : realCliffordForm 1 3 v₀ = 1 := by
    simp [v₀]
  let : Invertible (realCliffordForm 1 3 v₀) := ⟨1, by simp [hv₀], by simp [hv₀]⟩
  intro hsurj
  obtain ⟨u, hu⟩ := hsurj (CliffordAlgebra.unitι (realCliffordForm 1 3) v₀)
  have hcoe : (u.1 : CliffordAlgebra (realCliffordForm 1 3)) =
      CliffordAlgebra.ι (realCliffordForm 1 3) v₀ := by
    simpa [evenUnitsToCliffordUnitsOneThree_def, CliffordAlgebra.coe_unitι] using
      congrArg Units.val hu
  have hev : CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single 0 1) ∈
      CliffordAlgebra.even (realCliffordForm 1 3) := by
    change CliffordAlgebra.ι (realCliffordForm 1 3) v₀ ∈ CliffordAlgebra.even (realCliffordForm 1 3)
    rw [← hcoe]
    exact u.1.2
  exact ι_single_zero_not_mem_even hev

/-- `GL(2, ℂ) → GL(2, ℍ)` is strictly proper (`diag(j, 1) ∈ GL(2, ℍ) \ GL(2, ℂ)`). -/
theorem gl2CToGL2H_not_surjective : ¬ Function.Surjective gl2CToGL2H := by
  let qJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  have hJsq : qJ * (-qJ) = 1 ∧ (-qJ) * qJ = 1 := by
    constructor <;> ext <;> simp [qJ]
  let D : Matrix.GeneralLinearGroup (Fin 2) ℍ[ℝ] :=
    ⟨matTwo qJ 0 0 1, matTwo (-qJ) 0 0 1,
      by ext1 i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hJsq.1],
      by ext1 i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hJsq.2]⟩
  intro hsurj
  obtain ⟨A, hA⟩ := hsurj D
  have h00 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) ℍ[ℝ] => (g 0 0).imJ) hA
  simp [D, complexToQuaternion_apply, qJ] at h00

/-- `GL(2, ℍ) → GL(4, ℂ)` is strictly proper (`i I_4 ∈ GL(4, ℂ) \ GL(2, ℍ)`). -/
theorem gl2HToGL4C_not_surjective : ¬ Function.Surjective gl2HToGL4C := by
  let uI : ℂˣ := ⟨I, -I, by simp, by simp⟩
  let A : Matrix.GeneralLinearGroup (Fin 4) ℂ := Matrix.GeneralLinearGroup.scalar (Fin 4) uI
  intro hsurj
  obtain ⟨M, hM⟩ := hsurj A
  have hm := congrArg
    (fun g : Matrix.GeneralLinearGroup (Fin 4) ℂ => (g : Matrix (Fin 4) (Fin 4) ℂ)) hM
  have htr := congrArg (fun X : Matrix (Fin 4) (Fin 4) ℂ => X.trace.im) hm
  rw [coe_gl2HToGL4C_apply, matrixTwoHToMatrixFourC_trace_im] at htr
  have hrhs : ((A : Matrix (Fin 4) (Fin 4) ℂ)).trace.im = 4 := by
    simp [A, uI, Matrix.GeneralLinearGroup.coe_scalar, Matrix.trace, Matrix.diag,
      Matrix.scalar_apply]
  rw [hrhs] at htr
  norm_num at htr

/-- `GL(2, ℂ) → GL(4, ℂ)` is strictly proper (`γ_5 ∈ GL(4, ℂ) \ GL(2, ℂ)`). -/
theorem gl2CToGL4C_not_surjective : ¬ Function.Surjective gl2CToGL4C := by
  let g5 : Matrix.GeneralLinearGroup (Fin 4) ℂ :=
    ⟨weylGammaFive, weylGammaFive, weylGammaFive_mul_self, weylGammaFive_mul_self⟩
  intro hsurj
  obtain ⟨A, hA⟩ := hsurj g5
  have h00 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 4) ℂ => g 0 0) hA
  have h22 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 4) ℂ => g 2 2) hA
  simp only [coe_gl2CToGL4C_apply, blockDiagEmbed_apply, blockFour_apply_0_0,
    blockFour_apply_2_2] at h00 h22
  have heq : (g5 : Matrix (Fin 4) (Fin 4) ℂ) 0 0 = (g5 : Matrix (Fin 4) (Fin 4) ℂ) 2 2 :=
    h00.symm.trans h22
  simp [g5, weylGammaFive_def] at heq
  norm_num at heq

/-- `SL(2, ℂ) → GL(2, ℂ)` is strictly proper (`2 I_2 ∈ GL(2, ℂ) \ SL(2, ℂ)`). -/
theorem sl2CToGL2C_not_surjective : ¬ Function.Surjective sl2CToGL2C := by
  let g2 : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
    Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 2 two_ne_zero)
  intro hsurj
  obtain ⟨s, hs⟩ := hsurj g2
  have hdet := congrArg Matrix.GeneralLinearGroup.det hs
  rw [sl2CToGL2C_def, Matrix.SpecialLinearGroup.coeToGL_det] at hdet
  have hrhs := Matrix.GeneralLinearGroup.det_scalar (n := Fin 2) (Units.mk0 (2 : ℂ) two_ne_zero)
  rw [hrhs] at hdet
  have hval := congrArg Units.val hdet
  norm_num at hval

/-- `Cl(1,3)ˣ → GL(4, ℂ)` induced by `weylCliffordRealHom` is strictly proper
(`i I_4 ∈ GL(4, ℂ) \ Cl(1,3)ˣ`). -/
theorem weylCliffordUnits_not_surjective :
    ¬ Function.Surjective (Units.map weylCliffordRealHom.toMonoidHom) := by
  let uI : ℂˣ := ⟨I, -I, by simp, by simp⟩
  let gI : Matrix.GeneralLinearGroup (Fin 4) ℂ := Matrix.GeneralLinearGroup.scalar (Fin 4) uI
  intro hsurj
  obtain ⟨u, hu⟩ := hsurj gI
  have hm := congrArg
    (fun g : Matrix.GeneralLinearGroup (Fin 4) ℂ => (g : Matrix (Fin 4) (Fin 4) ℂ)) hu
  have hx : weylCliffordRealHom (u : CliffordOneThree) = I • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    have hval : weylCliffordRealHom (u : CliffordOneThree) = (gI : Matrix (Fin 4) (Fin 4) ℂ) := hm
    rw [hval]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gI, uI, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  have hEq : complexCliffordOneThreeEquivMatrixFour (1 ⊗ₜ[ℝ] (u : CliffordOneThree)) =
      complexCliffordOneThreeEquivMatrixFour (I ⊗ₜ[ℝ] (1 : CliffordOneThree)) := by
    simp [hx]
  have hten : (1 : ℂ) ⊗ₜ[ℝ] (u : CliffordOneThree) = I ⊗ₜ[ℝ] (1 : CliffordOneThree) :=
    complexCliffordOneThreeEquivMatrixFour.injective hEq
  let reMap : ℂ →ₗ[ℝ] ℝ :=
    { toFun := Complex.re
      map_add' := Complex.add_re
      map_smul' := fun r z => by simp }
  have hu0 : (u : CliffordOneThree) = 0 := by
    have hre := congrArg (TensorProduct.lid ℝ CliffordOneThree)
      (congrArg (reMap.rTensor CliffordOneThree) hten)
    simp [reMap] at hre
  rw [hu0, map_zero] at hx
  have h00 := congrFun (congrFun hx 0) 0
  have him := congrArg Complex.im h00
  simp at him

/-! ### Refutations of Theorem 4.1 and Corollary 4.1 and Standing Non-Vacuity -/

private lemma clifford_e1_mul_e2_sq_hierarchy :
    let e₁₂ := CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single 1 1) *
      CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single 2 1)
    e₁₂ * e₁₂ = -1 := by
  let e₁ : CliffordOneThree := CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single 1 1)
  let e₂ : CliffordOneThree := CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single 2 1)
  have he₁_sq : e₁ * e₁ = -1 := clifford_single_sq_neg (by decide)
  have he₂_sq : e₂ * e₂ = -1 := clifford_single_sq_neg (by decide)
  have hac : e₂ * e₁ = -(e₁ * e₂) := clifford_single_anticomm (by decide)
  calc
    (e₁ * e₂) * (e₁ * e₂) = e₁ * (e₂ * e₁) * e₂ := by simp only [mul_assoc]
    _ = e₁ * (-(e₁ * e₂)) * e₂ := by rw [hac]
    _ = -((e₁ * e₁) * (e₂ * e₂)) := by simp only [mul_neg, neg_mul, mul_assoc]
    _ = -((-1) * (-1)) := by rw [he₁_sq, he₂_sq]
    _ = -1 := by simp

private lemma weyl_e1_mul_e2_not_admissible_omega :
    ¬ IsAdmissibleOmega 1
      (weylCliffordRealHom
        (CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single 1 1) *
          CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single 2 1))) := by
  let e₀ : CliffordOneThree := CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single 0 1)
  let e₁ : CliffordOneThree := CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single 1 1)
  let e₂ : CliffordOneThree := CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single 2 1)
  have he₀_sq : e₀ * e₀ = 1 := clifford_single_sq_zero
  have hac01 : e₀ * e₁ = -(e₁ * e₀) := clifford_single_anticomm (by decide)
  have hac02 : e₀ * e₂ = -(e₂ * e₀) := clifford_single_anticomm (by decide)
  have hac12 : e₂ * e₁ = -(e₁ * e₂) := clifford_single_anticomm (by decide)
  have hconj0 : e₀ * (e₁ * e₂) * e₀ = e₁ * e₂ := by
    calc
      e₀ * (e₁ * e₂) * e₀ = (e₀ * e₁) * (e₂ * e₀) := by simp only [mul_assoc]
      _ = (-(e₁ * e₀)) * (-(e₀ * e₂)) := by rw [hac01, hac02, neg_neg]
      _ = e₁ * (e₀ * e₀) * e₂ := by simp only [neg_mul_neg, mul_assoc]
      _ = e₁ * e₂ := by rw [he₀_sq, mul_one]
  have hΞ : IsReferenceDualMatrix (1 : Matrix (Fin 4) (Fin 4) ℂ) :=
    { mul_self := one_mul 1
      conjTranspose_eq := by simp }
  rw [isAdmissibleOmega_iff_isAdmissibleDelta hΞ]
  have hdelta :
      deltaOfOmega 1 (weylCliffordRealHom (e₁ * e₂)) = weylCliffordRealHom (e₁ * e₂) := by
    calc
      deltaOfOmega 1 (weylCliffordRealHom (e₁ * e₂))
          = weylGamma 0 * weylCliffordRealHom (e₁ * e₂) * weylGamma 0 := by
              rw [deltaOfOmega_def, mul_one]
      _ = weylCliffordRealHom (e₀ * (e₁ * e₂) * e₀) := by
            simp only [map_mul, weylCliffordRealHom_ι_single, e₀]
      _ = weylCliffordRealHom (e₁ * e₂) := by rw [hconj0]
  rw [hdelta, isAdmissibleDelta_weylCliffordRealHom_iff_reverse]
  intro hrev
  rw [CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι, CliffordAlgebra.reverse_ι] at hrev
  change e₂ * e₁ = e₁ * e₂ at hrev
  rw [hac12] at hrev
  have h2 : (2 : ℝ) • (e₁ * e₂) = 0 := by
    calc
      (2 : ℝ) • (e₁ * e₂) = e₁ * e₂ + e₁ * e₂ := two_smul ℝ _
      _ = e₁ * e₂ + (-(e₁ * e₂)) := congrArg (e₁ * e₂ + ·) hrev.symm
      _ = 0 := add_neg_cancel _
  have hz : e₁ * e₂ = 0 := smul_right_injective CliffordOneThree (two_ne_zero : (2 : ℝ) ≠ 0)
    (by simpa using h2)
  have hm := congrArg weylCliffordRealHom
    (by rw [← clifford_e1_mul_e2_sq_hierarchy, hz, mul_zero] : (0 : CliffordOneThree) = -1)
  rw [map_zero, map_neg, map_one] at hm
  have h00 := congrFun (congrFun hm 0) 0
  norm_num at h00

/-- **Refutation of Theorem 4.1** (Section 4 `\label{cl13}`, lines 538–544):
1. `IsReferenceDualMatrix 1` holds (the Section 4 standard Dirac-dual specialization `Ξ = I_4`).
2. For *every* reference dual matrix `Ξ` satisfying `IsReferenceDualMatrix Ξ`, no injective group
   homomorphism `GL(2, ℍ) →* GL(4, ℂ)` or `Cl(1,3)ˣ →* GL(4, ℂ)` can have image forming an
   admissible `G_Ω` subgroup (`IsAdmissibleOmegaSubgroup Ξ f.range`), since admissible subgroups are
   Abelian by Theorem 3.1 (`isAdmissibleOmegaSubgroup_commute`) whereas `GL(2, ℍ)` and `Cl(1,3)ˣ`
   are non-Abelian.
3. Under `Ξ = 1`, both `gl2HToGL4C` (witnessed at `diag(i, 1)`) and `weylCliffordRealHom` on
   `Cl(1,3)ˣ` (witnessed at `e₁ e₂`) fail `IsAdmissibleOmega 1`. -/
theorem theorem_4_1_disproof :
    IsReferenceDualMatrix (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
    (∀ (Ξ : Matrix (Fin 4) (Fin 4) ℂ), IsReferenceDualMatrix Ξ →
      ∀ f : Matrix.GeneralLinearGroup (Fin 2) ℍ[ℝ] →*
          Matrix.GeneralLinearGroup (Fin 4) ℂ,
        Function.Injective f → ¬ IsAdmissibleOmegaSubgroup Ξ f.range) ∧
    (∀ (Ξ : Matrix (Fin 4) (Fin 4) ℂ), IsReferenceDualMatrix Ξ →
      ∀ f : (CliffordAlgebra (realCliffordForm 1 3))ˣ →*
          Matrix.GeneralLinearGroup (Fin 4) ℂ,
        Function.Injective f → ¬ IsAdmissibleOmegaSubgroup Ξ f.range) ∧
    (∃ A : Matrix.GeneralLinearGroup (Fin 2) ℍ[ℝ],
      ¬ IsAdmissibleOmega 1 (gl2HToGL4C A).1) ∧
    (∃ u : (CliffordAlgebra (realCliffordForm 1 3))ˣ,
      ¬ IsAdmissibleOmega 1 (weylCliffordRealHom (u : CliffordOneThree))) := by
  have hΞ1 : IsReferenceDualMatrix (1 : Matrix (Fin 4) (Fin 4) ℂ) :=
    { mul_self := one_mul 1
      conjTranspose_eq := by simp }
  let qI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let qJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  have hIsq : qI * (-qI) = 1 ∧ (-qI) * qI = 1 := by
    constructor <;> ext <;> simp [qI]
  have hJsq : qJ * (-qJ) = 1 ∧ (-qJ) * qJ = 1 := by
    constructor <;> ext <;> simp [qJ]
  let D₁ : Matrix.GeneralLinearGroup (Fin 2) ℍ[ℝ] :=
    ⟨matTwo qI 0 0 1, matTwo (-qI) 0 0 1,
      by ext1 i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hIsq.1],
      by ext1 i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hIsq.2]⟩
  let D₂ : Matrix.GeneralLinearGroup (Fin 2) ℍ[ℝ] :=
    ⟨matTwo qJ 0 0 1, matTwo (-qJ) 0 0 1,
      by ext1 i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hJsq.1],
      by ext1 i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hJsq.2]⟩
  have hGL2H_obs :
      ∀ (Ξ : Matrix (Fin 4) (Fin 4) ℂ), IsReferenceDualMatrix Ξ →
        ∀ f : Matrix.GeneralLinearGroup (Fin 2) ℍ[ℝ] →*
            Matrix.GeneralLinearGroup (Fin 4) ℂ,
          Function.Injective f → ¬ IsAdmissibleOmegaSubgroup Ξ f.range := by
    intro Ξ hΞ f hfinj hadm
    have hcomm := isAdmissibleOmegaSubgroup_commute hΞ hadm (⟨D₁, rfl⟩ : f D₁ ∈ f.range)
      (⟨D₂, rfl⟩ : f D₂ ∈ f.range)
    have hmul : f (D₁ * D₂) = f (D₂ * D₁) := by
      rw [map_mul, map_mul, hcomm.eq]
    have hD := hfinj hmul
    have h00 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) ℍ[ℝ] => (g 0 0).imK) hD
    simp [D₁, D₂, qI, qJ, Matrix.mul_apply, Fin.sum_univ_two] at h00
    norm_num at h00
  have hCl_obs :
      ∀ (Ξ : Matrix (Fin 4) (Fin 4) ℂ), IsReferenceDualMatrix Ξ →
        ∀ f : (CliffordAlgebra (realCliffordForm 1 3))ˣ →*
            Matrix.GeneralLinearGroup (Fin 4) ℂ,
          Function.Injective f → ¬ IsAdmissibleOmegaSubgroup Ξ f.range := by
    intro Ξ hΞ f hfinj hadm
    let g := f.comp cliffordOneThreeUnitsEquivGL2H.symm.toMonoidHom
    have hginj : Function.Injective g :=
      hfinj.comp cliffordOneThreeUnitsEquivGL2H.symm.injective
    have hadm_g : IsAdmissibleOmegaSubgroup Ξ g.range := by
      rw [isAdmissibleOmegaSubgroup_def] at hadm ⊢
      intro x hx
      rcases hx with ⟨A, rfl⟩
      exact hadm (f (cliffordOneThreeUnitsEquivGL2H.symm A)) ⟨_, rfl⟩
    exact hGL2H_obs Ξ hΞ g hginj hadm_g
  have hD₁_not : ¬ IsAdmissibleOmega 1 (gl2HToGL4C D₁).1 := by
    intro hadm
    rw [isAdmissibleOmega_def] at hadm
    have h00 : (-I : ℂ) = 1 := by
      simpa [D₁, qI, weylGamma_zero_eq, blockFour_mul] using congrFun (congrFun hadm 0) 0
    have him := congrArg Complex.im h00
    norm_num at him
  let e₁₂ : CliffordOneThree :=
    CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single 1 1) *
      CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single 2 1)
  let u₁₂ : CliffordOneThreeˣ :=
    ⟨e₁₂, -e₁₂,
      by rw [mul_neg, clifford_e1_mul_e2_sq_hierarchy, neg_neg],
      by rw [neg_mul, clifford_e1_mul_e2_sq_hierarchy, neg_neg]⟩
  exact ⟨hΞ1, hGL2H_obs, hCl_obs, ⟨D₁, hD₁_not⟩, ⟨u₁₂, weyl_e1_mul_e2_not_admissible_omega⟩⟩

/-- **Refutation of Corollary 4.1** (Section 4 `\label{cl13}`, lines 562–568):
1. For *every* reference dual matrix `Ξ` satisfying `IsReferenceDualMatrix Ξ`, no injective group
   homomorphism `GL(2, ℂ) →* GL(4, ℂ)` or `(Cl⁺(1,3))ˣ →* GL(4, ℂ)` can land in an admissible
   subgroup (`IsAdmissibleOmegaSubgroup Ξ f.range`), since `GL(2, ℂ)` and `(Cl⁺(1,3))ˣ` are
   non-Abelian.
2. Under `Ξ = 1`, both `gl2CToGL4C` (witnessed at `i I_2`) and `weylCliffordRealHom` on
   `(Cl⁺(1,3))ˣ` (witnessed at `e₁ e₂`) fail `IsAdmissibleOmega 1`. -/
theorem corollary_4_1_disproof :
    IsReferenceDualMatrix (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
    (∀ (Ξ : Matrix (Fin 4) (Fin 4) ℂ), IsReferenceDualMatrix Ξ →
      ∀ f : Matrix.GeneralLinearGroup (Fin 2) ℂ →*
          Matrix.GeneralLinearGroup (Fin 4) ℂ,
        Function.Injective f → ¬ IsAdmissibleOmegaSubgroup Ξ f.range) ∧
    (∀ (Ξ : Matrix (Fin 4) (Fin 4) ℂ), IsReferenceDualMatrix Ξ →
      ∀ f : (CliffordAlgebra.even (realCliffordForm 1 3))ˣ →*
          Matrix.GeneralLinearGroup (Fin 4) ℂ,
        Function.Injective f → ¬ IsAdmissibleOmegaSubgroup Ξ f.range) ∧
    (∃ A : Matrix.GeneralLinearGroup (Fin 2) ℂ,
      ¬ IsAdmissibleOmega 1 (gl2CToGL4C A).1) ∧
    (∃ u : (CliffordAlgebra.even (realCliffordForm 1 3))ˣ,
      ¬ IsAdmissibleOmega 1 (weylCliffordRealHom (u.1 : CliffordOneThree))) := by
  have hΞ1 : IsReferenceDualMatrix (1 : Matrix (Fin 4) (Fin 4) ℂ) :=
    { mul_self := one_mul 1
      conjTranspose_eq := by simp }
  let S₁ : Matrix (Fin 2) (Fin 2) ℂ := matTwo 0 1 1 0
  let S₂ : Matrix (Fin 2) (Fin 2) ℂ := matTwo 1 0 0 (-1)
  have hS₁ : S₁ * S₁ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hS₂ : S₂ * S₂ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S₂, Matrix.mul_apply, Fin.sum_univ_two]
  let G₁ : Matrix.GeneralLinearGroup (Fin 2) ℂ := ⟨S₁, S₁, hS₁, hS₁⟩
  let G₂ : Matrix.GeneralLinearGroup (Fin 2) ℂ := ⟨S₂, S₂, hS₂, hS₂⟩
  have hGL2C_obs :
      ∀ (Ξ : Matrix (Fin 4) (Fin 4) ℂ), IsReferenceDualMatrix Ξ →
        ∀ f : Matrix.GeneralLinearGroup (Fin 2) ℂ →*
            Matrix.GeneralLinearGroup (Fin 4) ℂ,
          Function.Injective f → ¬ IsAdmissibleOmegaSubgroup Ξ f.range := by
    intro Ξ hΞ f hfinj hadm
    have hcomm := isAdmissibleOmegaSubgroup_commute hΞ hadm (⟨G₁, rfl⟩ : f G₁ ∈ f.range)
      (⟨G₂, rfl⟩ : f G₂ ∈ f.range)
    have hmul : f (G₁ * G₂) = f (G₂ * G₁) := by
      rw [map_mul, map_mul, hcomm.eq]
    have hG := hfinj hmul
    have h01 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) ℂ => g 0 1) hG
    simp [G₁, G₂, S₁, S₂, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  have hEven_obs :
      ∀ (Ξ : Matrix (Fin 4) (Fin 4) ℂ), IsReferenceDualMatrix Ξ →
        ∀ f : (CliffordAlgebra.even (realCliffordForm 1 3))ˣ →*
            Matrix.GeneralLinearGroup (Fin 4) ℂ,
          Function.Injective f → ¬ IsAdmissibleOmegaSubgroup Ξ f.range := by
    intro Ξ hΞ f hfinj hadm
    let g := f.comp cliffordOneThreeEvenUnitsEquivGL2C.symm.toMonoidHom
    have hginj : Function.Injective g :=
      hfinj.comp cliffordOneThreeEvenUnitsEquivGL2C.symm.injective
    have hadm_g : IsAdmissibleOmegaSubgroup Ξ g.range := by
      rw [isAdmissibleOmegaSubgroup_def] at hadm ⊢
      intro x hx
      rcases hx with ⟨A, rfl⟩
      exact hadm (f (cliffordOneThreeEvenUnitsEquivGL2C.symm A)) ⟨_, rfl⟩
    exact hGL2C_obs Ξ hΞ g hginj hadm_g
  let uI : ℂˣ := ⟨I, -I, by simp, by simp⟩
  let A_I : Matrix.GeneralLinearGroup (Fin 2) ℂ := Matrix.GeneralLinearGroup.scalar (Fin 2) uI
  have hA_I_not : ¬ IsAdmissibleOmega 1 (gl2CToGL4C A_I).1 := by
    intro hadm
    rw [isAdmissibleOmega_def] at hadm
    have h00 : (-I : ℂ) = I := by
      simpa [A_I, uI, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        weylGamma_zero_eq, blockFour_mul] using congrFun (congrFun hadm 0) 0
    have him := congrArg Complex.im h00
    norm_num at him
  let ev₁₂ : CliffordAlgebra.even (realCliffordForm 1 3) :=
    (CliffordAlgebra.even.ι (realCliffordForm 1 3)).bilin (Pi.single 1 1) (Pi.single 2 1)
  have hev₁₂_coe : (ev₁₂ : CliffordOneThree) =
      CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single 1 1) *
        CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single 2 1) := by
    simp [ev₁₂]
  have hev₁₂_sq : ev₁₂ * ev₁₂ = -1 := by
    apply Subtype.ext
    simpa [hev₁₂_coe] using clifford_e1_mul_e2_sq_hierarchy
  let uev₁₂ : (CliffordAlgebra.even (realCliffordForm 1 3))ˣ :=
    ⟨ev₁₂, -ev₁₂, by rw [mul_neg, hev₁₂_sq, neg_neg], by rw [neg_mul, hev₁₂_sq, neg_neg]⟩
  have huev₁₂_not : ¬ IsAdmissibleOmega 1 (weylCliffordRealHom (uev₁₂.1 : CliffordOneThree)) := by
    change ¬ IsAdmissibleOmega 1 (weylCliffordRealHom (ev₁₂ : CliffordOneThree))
    rw [hev₁₂_coe]
    exact weyl_e1_mul_e2_not_admissible_omega
  exact ⟨hΞ1, hGL2C_obs, hEven_obs, ⟨A_I, hA_I_not⟩, ⟨uev₁₂, huev₁₂_not⟩⟩

/-- Standing-hypothesis non-vacuity for Section 4: the Dirac-dual reference
matrix `Ξ = 1` satisfies `IsReferenceDualMatrix 1`, admits a nontrivial admissible subgroup
`G ≤ GL(4, ℂ)` (`G = ⟨γ^0⟩`), and all eight groups in the Section 4 hierarchy (`Spin⁺(1,3)`,
`Pin(1,3)`, `Γ_{1,3}`, `(Cl⁺(1,3))ˣ`, `Cl(1,3)ˣ`, `SL(2, ℂ)`, `GL(2, ℂ)`, `GL(2, ℍ)`) are
jointly inhabited by explicit non-identity elements. -/
theorem section_4_standing_nonvacuity :
    IsReferenceDualMatrix (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
    (∃ (G : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℂ))
      (g : Matrix.GeneralLinearGroup (Fin 4) ℂ),
      IsAdmissibleOmegaSubgroup 1 G ∧ g ∈ G ∧ g ≠ 1 ∧ IsAdmissibleOmega 1 g.1) ∧
    (∃ s : spinGroup (realCliffordForm 1 3), s ≠ 1) ∧
    (∃ p : CliffordAlgebra.cliffordFullCover (realCliffordForm 1 3), p ≠ 1) ∧
    (∃ γ : _root_.lipschitzGroup (realCliffordForm 1 3), γ ≠ 1) ∧
    (∃ u_even : (CliffordAlgebra.even (realCliffordForm 1 3))ˣ, u_even ≠ 1) ∧
    (∃ u_cl : (CliffordAlgebra (realCliffordForm 1 3))ˣ, u_cl ≠ 1) ∧
    (∃ A_sl : Matrix.SpecialLinearGroup (Fin 2) ℂ, A_sl ≠ 1) ∧
    (∃ A_gl2c : Matrix.GeneralLinearGroup (Fin 2) ℂ, A_gl2c ≠ 1) ∧
    (∃ A_gl2h : Matrix.GeneralLinearGroup (Fin 2) ℍ[ℝ], A_gl2h ≠ 1) := by
  have hΞ1 : IsReferenceDualMatrix (1 : Matrix (Fin 4) (Fin 4) ℂ) :=
    { mul_self := one_mul 1
      conjTranspose_eq := by simp }
  let g₀ : Matrix.GeneralLinearGroup (Fin 4) ℂ :=
    ⟨weylGamma 0, weylGamma 0, weylGamma_zero_mul_self, weylGamma_zero_mul_self⟩
  have hg₀_adm : IsAdmissibleOmega 1 g₀.1 := by
    rw [isAdmissibleOmega_def]
    simp [g₀]
  have hg₀_ne : g₀ ≠ 1 := by
    intro h
    have := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 4) ℂ => g 0 0) h
    simp [g₀, weylGamma_zero_eq] at this
  let G : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℂ) := Subgroup.closure {g₀}
  have hG_adm : IsAdmissibleOmegaSubgroup 1 G := by
    rw [isAdmissibleOmegaSubgroup_closure_iff hΞ1]
    · intro a ha b hb
      simp only [Set.mem_singleton_iff] at ha hb
      rw [ha, hb]
    · intro a ha
      simp only [Set.mem_singleton_iff] at ha
      rw [ha]
      exact hg₀_adm
  let s₀ : spinGroup (realCliffordForm 1 3) :=
    CliffordAlgebra.spinGroup.negOne (realCliffordForm 1 3)
      (nondegenerate_realCliffordForm 1 3).ne_zero
  have hs₀_ne : s₀ ≠ 1 :=
    CliffordAlgebra.spinGroup.negOne_ne_one (realCliffordForm 1 3)
      (nondegenerate_realCliffordForm 1 3).ne_zero
  let p₀ := spinToPinOneThree s₀
  have hp₀_ne : p₀ ≠ 1 := spinToPinOneThree_negOne_ne_one
  let γ₀ := pinToLipschitzOneThree p₀
  have hγ₀_ne : γ₀ ≠ 1 := by
    intro h
    rw [← map_one pinToLipschitzOneThree] at h
    exact hp₀_ne (hierarchy_inclusions_injective.2.1 h)
  let u_even := spinToEvenUnitsOneThree s₀
  have hu_even_ne : u_even ≠ 1 := by
    intro h
    rw [← map_one spinToEvenUnitsOneThree] at h
    exact hs₀_ne (hierarchy_inclusions_injective.2.2.2.1 h)
  let u_cl := lipschitzToCliffordUnitsOneThree γ₀
  have hu_cl_ne : u_cl ≠ 1 := by
    intro h
    rw [← map_one lipschitzToCliffordUnitsOneThree] at h
    exact hγ₀_ne (hierarchy_inclusions_injective.2.2.1 h)
  let A_sl := spinOneThreeEquivSL2C s₀
  have hA_sl_ne : A_sl ≠ 1 := by
    intro h
    rw [← map_one spinOneThreeEquivSL2C] at h
    exact hs₀_ne (spinOneThreeEquivSL2C.injective h)
  let A_gl2c := sl2CToGL2C A_sl
  have hA_gl2c_ne : A_gl2c ≠ 1 := by
    intro h
    rw [← map_one sl2CToGL2C] at h
    exact hA_sl_ne (sl2CToGL2C_injective h)
  let A_gl2h := cliffordOneThreeUnitsEquivGL2H u_cl
  have hA_gl2h_ne : A_gl2h ≠ 1 := by
    intro h
    rw [← map_one cliffordOneThreeUnitsEquivGL2H] at h
    exact hu_cl_ne (cliffordOneThreeUnitsEquivGL2H.injective h)
  exact ⟨hΞ1, ⟨G, g₀, hG_adm, Subgroup.subset_closure rfl, hg₀_ne, hg₀_adm⟩,
    ⟨s₀, hs₀_ne⟩, ⟨p₀, hp₀_ne⟩, ⟨γ₀, hγ₀_ne⟩, ⟨u_even, hu_even_ne⟩, ⟨u_cl, hu_cl_ne⟩,
    ⟨A_sl, hA_sl_ne⟩, ⟨A_gl2c, hA_gl2c_ne⟩, ⟨A_gl2h, hA_gl2h_ne⟩⟩

end Papers.arxiv_2512_00238
