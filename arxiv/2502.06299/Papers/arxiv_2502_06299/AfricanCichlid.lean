module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yolanda Cabrera Casado, Manuel Ladra,
   Andrés Pérez-Rodríguez, "Gonosomal algebras and operators associated to genetic systems with
   a single male genotype", arXiv:2502.06299, https://arxiv.org/abs/2502.06299. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Papers.arxiv_2502_06299.ArcticLemming
public import Papers.arxiv_2502_06299.WoodLemmingXY

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# African Cichlid Fish Gonosomal System

Formalization of Section 5 of Cabrera Casado, Ladra, and Pérez-Rodríguez (`arXiv:2502.06299v1`):
the 4-dimensional multi-locus baric algebra `TableAlgebra (Fin 2 × Fin 2) cichlidBaricConst`,
the non-reducible quotient space `CichlidDuplicateQuot` (`(A ⊗ A) / I`) with linear independence
and cross-multiplication identities for `{f₁, f₂, f₃, h}`, the type-`(3, 1)` African cichlid fish
gonosomal algebra and evolution operators `cichlidOp` and `normCichlidOp`, their exact
identifications with `genWoodLemmingGamma` / `genWoodLemmingOp` at `γ = ![1/2, 1/4, 1/4]`
(`main.tex:924`), global convergence to `(1/2, 0, 0, 1/2)`, and a counterexample and explicit
negation (`cichlid_literal_subscript_false`) to the literal subscript typo `Ṽ_{1/2, 1/4, 0}` on
`main.tex:926`. All proofs rely only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2502_06299

open Filter Module NonAssocAlgebra TensorProduct
open scoped Topology

section AfricanCichlidFish

/-- Structure constants of the 4-dimensional baric algebra `A = A_ZW ⊗ B_XY` with basis
`{e_{(i,j)} : i, j ∈ {0, 1}}` (1-based `1, 2` in the source) for the African cichlid fish
multi-locus system (`main.tex:893-899`). -/
@[expose] noncomputable def cichlidBaricConst (p q r : Fin 2 × Fin 2) : ℝ :=
  if p ≠ (1, 1) ∧ q ≠ (1, 1) then
    (if r = (p.1, p.2) then 1 / 4 else 0) + (if r = (p.1, q.2) then 1 / 4 else 0) +
    (if r = (q.1, p.2) then 1 / 4 else 0) + (if r = (q.1, q.2) then 1 / 4 else 0)
  else
    (if r = (p.1, 0) then 1 / 2 else 0) + (if r = (1, 0) then 1 / 2 else 0)

theorem cichlidBaricConst_sum_eq_one (p q : Fin 2 × Fin 2) :
    ∑ r : Fin 2 × Fin 2, cichlidBaricConst p q r = 1 := by
  rcases p with ⟨i, j⟩; rcases q with ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [cichlidBaricConst, Fintype.sum_prod_type] <;> norm_num

/-- `TableAlgebra (Fin 2 × Fin 2) cichlidBaricConst` is a baric `ℝ`-algebra (`main.tex:893-900`). -/
theorem isBaric_cichlidBaric :
    NonAssocRing.IsBaric ℝ (TableAlgebra (Fin 2 × Fin 2) cichlidBaricConst) :=
  TableAlgebra.isBaric cichlidBaricConst cichlidBaricConst_sum_eq_one

/-- Basis element `e_{(i,j)}` of `TableAlgebra (Fin 2 × Fin 2) cichlidBaricConst`. -/
@[expose] noncomputable def cichlidBasis (p : Fin 2 × Fin 2) :
    TableAlgebra (Fin 2 × Fin 2) cichlidBaricConst :=
  TableAlgebra.basis (Fin 2 × Fin 2) cichlidBaricConst p

/-- Quotient submodule `I` of `A ⊗[ℝ] A` spanned by commutators
`e_{(i,j)} ⊗ e_{(k,l)} - e_{(k,l)} ⊗ e_{(i,j)}` and allele-exchange differences
`e_{(i,j)} ⊗ e_{(k,l)} - e_{(i,l)} ⊗ e_{(k,j)}` (`main.tex:902`). -/
noncomputable def cichlidIdeal :
    Submodule ℝ
      (TableAlgebra (Fin 2 × Fin 2) cichlidBaricConst ⊗[ℝ]
        TableAlgebra (Fin 2 × Fin 2) cichlidBaricConst) :=
  Submodule.span ℝ
    ({z | ∃ p q : Fin 2 × Fin 2, z = cichlidBasis p ⊗ₜ[ℝ] cichlidBasis q -
        cichlidBasis q ⊗ₜ[ℝ] cichlidBasis p} ∪
     {z | ∃ i j k l : Fin 2, z = cichlidBasis (i, j) ⊗ₜ[ℝ] cichlidBasis (k, l) -
        cichlidBasis (i, l) ⊗ₜ[ℝ] cichlidBasis (k, j)})

/-- Non-reducible wrapper for the quotient space `(A ⊗ A) / I` of the African cichlid fish
construction (`main.tex:904`). -/
structure CichlidDuplicateQuot where
  /-- Construct a wrapped quotient class from an element of `(A ⊗ A) / I`. -/
  ofQuotient ::
  /-- Underlying quotient class in `(A ⊗ A) / I`. -/
  toQuotient :
    (TableAlgebra (Fin 2 × Fin 2) cichlidBaricConst ⊗[ℝ]
      TableAlgebra (Fin 2 × Fin 2) cichlidBaricConst) ⧸ cichlidIdeal

namespace CichlidDuplicateQuot

@[ext] theorem ext {u v : CichlidDuplicateQuot} (h : u.toQuotient = v.toQuotient) : u = v := by
  cases u; cases v; congr

noncomputable instance instAddCommGroup : AddCommGroup CichlidDuplicateQuot where
  add u v := ⟨u.toQuotient + v.toQuotient⟩; zero := ⟨0⟩; neg u := ⟨-u.toQuotient⟩
  sub u v := ⟨u.toQuotient - v.toQuotient⟩; nsmul k a := ⟨k • a.toQuotient⟩
  zsmul z a := ⟨z • a.toQuotient⟩; add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _); add_zero _ := ext (add_zero _)
  nsmul_zero _ := ext (zero_nsmul _); nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' k a := ext (SubNegMonoid.zsmul_succ' k a.toQuotient)
  zsmul_neg' k a := ext (SubNegMonoid.zsmul_neg' k a.toQuotient)
  neg_add_cancel _ := ext (neg_add_cancel _); add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)

noncomputable instance instModule : Module ℝ CichlidDuplicateQuot where
  smul r u := ⟨r • u.toQuotient⟩; one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _); smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _); add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul ℝ _)

@[simp] theorem toQuotient_zero : (0 : CichlidDuplicateQuot).toQuotient = 0 := rfl
@[simp] theorem toQuotient_add (u v : CichlidDuplicateQuot) :
    (u + v).toQuotient = u.toQuotient + v.toQuotient := rfl
@[simp] theorem toQuotient_neg (u : CichlidDuplicateQuot) : (-u).toQuotient = -u.toQuotient := rfl
@[simp] theorem toQuotient_sub (u v : CichlidDuplicateQuot) :
    (u - v).toQuotient = u.toQuotient - v.toQuotient := rfl
@[simp] theorem toQuotient_smul (r : ℝ) (u : CichlidDuplicateQuot) :
    (r • u).toQuotient = r • u.toQuotient := rfl

/-- Canonical `ℝ`-linear equivalence between `CichlidDuplicateQuot` and `(A ⊗ A) / I`. -/
@[expose] noncomputable def equivQuotient :
    CichlidDuplicateQuot ≃ₗ[ℝ]
      ((TableAlgebra (Fin 2 × Fin 2) cichlidBaricConst ⊗[ℝ]
        TableAlgebra (Fin 2 × Fin 2) cichlidBaricConst) ⧸ cichlidIdeal) where
  toFun := toQuotient; invFun := ofQuotient; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp] theorem equivQuotient_apply (u : CichlidDuplicateQuot) :
    equivQuotient u = u.toQuotient := rfl

end CichlidDuplicateQuot

/-- Canonical `ℝ`-linear quotient map `A ⊗ A → CichlidDuplicateQuot`. -/
noncomputable def cichlidQuotMk :
    (TableAlgebra (Fin 2 × Fin 2) cichlidBaricConst ⊗[ℝ]
      TableAlgebra (Fin 2 × Fin 2) cichlidBaricConst) →ₗ[ℝ] CichlidDuplicateQuot :=
  CichlidDuplicateQuot.equivQuotient.symm.toLinearMap.comp cichlidIdeal.mkQ

@[simp] theorem cichlidQuotMk_toQuotient
    (x : TableAlgebra (Fin 2 × Fin 2) cichlidBaricConst ⊗[ℝ]
      TableAlgebra (Fin 2 × Fin 2) cichlidBaricConst) :
    (cichlidQuotMk x).toQuotient = cichlidIdeal.mkQ x := by rfl

/-- Female genotype basis class `f₁ = [e_{(1,1)} ⊗ e_{(1,1)}]` (`ZZXX`) in `(A ⊗ A) / I`. -/
noncomputable def cichlidF1 : CichlidDuplicateQuot :=
  cichlidQuotMk (cichlidBasis (0, 0) ⊗ₜ[ℝ] cichlidBasis (0, 0))
/-- Female genotype basis class `f₂ = [e_{(1,1)} ⊗ e_{(2,1)}]` (`ZWXX`) in `(A ⊗ A) / I`. -/
noncomputable def cichlidF2 : CichlidDuplicateQuot :=
  cichlidQuotMk (cichlidBasis (0, 0) ⊗ₜ[ℝ] cichlidBasis (1, 0))
/-- Female genotype basis class `f₃ = [e_{(1,1)} ⊗ e_{(2,2)}]` (`ZWXY`) in `(A ⊗ A) / I`. -/
noncomputable def cichlidF3 : CichlidDuplicateQuot :=
  cichlidQuotMk (cichlidBasis (0, 0) ⊗ₜ[ℝ] cichlidBasis (1, 1))
/-- Male genotype basis class `h = [e_{(1,1)} ⊗ e_{(1,2)}]` (`ZZXY`) in `(A ⊗ A) / I`. -/
noncomputable def cichlidH : CichlidDuplicateQuot :=
  cichlidQuotMk (cichlidBasis (0, 0) ⊗ₜ[ℝ] cichlidBasis (0, 1))

private def cichlidInvVec (p q : Fin 2 × Fin 2) : Fin 4 → ℝ :=
  if p.1 = 0 ∧ q.1 = 0 ∧ p.2 = 0 ∧ q.2 = 0 then ![1, 0, 0, 0]
  else if p.1 ≠ q.1 ∧ p.2 = 0 ∧ q.2 = 0 then ![0, 1, 0, 0]
  else if p.1 ≠ q.1 ∧ p.2 ≠ q.2 then ![0, 0, 1, 0]
  else if p.1 = 0 ∧ q.1 = 0 ∧ p.2 ≠ q.2 then ![0, 0, 0, 1]
  else ![0, 0, 0, 0]

private theorem cichlidInvVec_swap_pair (p q : Fin 2 × Fin 2) :
    cichlidInvVec p q = cichlidInvVec q p := by
  rcases p with ⟨i, j⟩; rcases q with ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [cichlidInvVec]

private theorem cichlidInvVec_swap_snd (i j k l : Fin 2) :
    cichlidInvVec (i, j) (k, l) = cichlidInvVec (i, l) (k, j) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [cichlidInvVec]

/-- The four genotype classes `{f₁, f₂, f₃, h}` are linearly independent in
`CichlidDuplicateQuot`. -/
theorem cichlid_quotient_linearIndependent :
    LinearIndependent ℝ ![cichlidF1, cichlidF2, cichlidF3, cichlidH] := by
  classical
  let b := TableAlgebra.basis (Fin 2 × Fin 2) cichlidBaricConst
  let bil : TableAlgebra (Fin 2 × Fin 2) cichlidBaricConst →ₗ[ℝ]
      TableAlgebra (Fin 2 × Fin 2) cichlidBaricConst →ₗ[ℝ] (Fin 4 → ℝ) :=
    b.constr ℝ fun p ↦ b.constr ℝ fun q ↦ cichlidInvVec p q
  have hbil : ∀ p q : Fin 2 × Fin 2, bil (cichlidBasis p) (cichlidBasis q) = cichlidInvVec p q :=
    fun p q ↦ by change bil (b p) (b q) = cichlidInvVec p q; simp [bil]
  let liftTens := TensorProduct.lift bil
  have hker : cichlidIdeal ≤ liftTens.ker := by
    refine Submodule.span_le.mpr ?_
    rintro z (⟨p, q, rfl⟩ | ⟨i, j, k, l, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
      change bil (cichlidBasis p) (cichlidBasis q) - bil (cichlidBasis q) (cichlidBasis p) = 0
      rw [hbil, hbil, cichlidInvVec_swap_pair, sub_self]
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
      change bil (cichlidBasis (i, j)) (cichlidBasis (k, l)) -
        bil (cichlidBasis (i, l)) (cichlidBasis (k, j)) = 0
      rw [hbil, hbil, cichlidInvVec_swap_snd, sub_self]
  let φ : CichlidDuplicateQuot →ₗ[ℝ] (Fin 4 → ℝ) :=
    (Submodule.liftQ cichlidIdeal liftTens hker).comp
      CichlidDuplicateQuot.equivQuotient.toLinearMap
  have hφ_vals : (φ ∘ ![cichlidF1, cichlidF2, cichlidF3, cichlidH]) =
      (fun a : Fin 4 ↦ Pi.single a (1 : ℝ)) := by
    ext a r
    fin_cases a <;> fin_cases r <;>
      simp [φ, liftTens, cichlidF1, cichlidF2, cichlidF3, cichlidH, cichlidQuotMk, hbil,
        cichlidInvVec]
  have hpi : LinearIndependent ℝ (fun a : Fin 4 ↦ Pi.single a (1 : ℝ)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg a
    simpa [Finset.sum_apply, Pi.single_apply] using congr_fun hg a
  rw [← hφ_vals] at hpi; exact hpi.of_comp φ

private theorem cichlid_quotient_swap_pair (p q : Fin 2 × Fin 2) :
    cichlidQuotMk (cichlidBasis p ⊗ₜ[ℝ] cichlidBasis q) =
      cichlidQuotMk (cichlidBasis q ⊗ₜ[ℝ] cichlidBasis p) := by
  refine CichlidDuplicateQuot.ext ?_
  simp only [cichlidQuotMk_toQuotient, Submodule.mkQ_apply, Submodule.Quotient.eq]
  exact Submodule.subset_span (.inl ⟨p, q, rfl⟩)

private theorem cichlid_quotient_swap_snd (i j k l : Fin 2) :
    cichlidQuotMk (cichlidBasis (i, j) ⊗ₜ[ℝ] cichlidBasis (k, l)) =
      cichlidQuotMk (cichlidBasis (i, l) ⊗ₜ[ℝ] cichlidBasis (k, j)) := by
  refine CichlidDuplicateQuot.ext ?_
  simp only [cichlidQuotMk_toQuotient, Submodule.mkQ_apply, Submodule.Quotient.eq]
  exact Submodule.subset_span (.inr ⟨i, j, k, l, rfl⟩)

private theorem cichlid_basis_mul_00_00 :
    cichlidBasis (0, 0) * cichlidBasis (0, 0) = cichlidBasis (0, 0) := by
  simp only [cichlidBasis, TableAlgebra.basis_mul]
  refine TableAlgebra.ext (Finsupp.ext fun ⟨a, b⟩ ↦ ?_)
  rw [← TableAlgebra.equivFinsupp_apply, map_sum]
  fin_cases a <;> fin_cases b <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, cichlidBaricConst]; norm_num

private theorem cichlid_basis_mul_00_01 :
    cichlidBasis (0, 0) * cichlidBasis (0, 1) =
      (1 / 2 : ℝ) • cichlidBasis (0, 0) + (1 / 2 : ℝ) • cichlidBasis (0, 1) := by
  simp only [cichlidBasis, TableAlgebra.basis_mul]
  refine TableAlgebra.ext (Finsupp.ext fun ⟨a, b⟩ ↦ ?_)
  rw [← TableAlgebra.equivFinsupp_apply, map_sum]
  fin_cases a <;> fin_cases b <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, cichlidBaricConst] <;> norm_num

private theorem cichlid_basis_mul_00_10 :
    cichlidBasis (0, 0) * cichlidBasis (1, 0) =
      (1 / 2 : ℝ) • cichlidBasis (0, 0) + (1 / 2 : ℝ) • cichlidBasis (1, 0) := by
  simp only [cichlidBasis, TableAlgebra.basis_mul]
  refine TableAlgebra.ext (Finsupp.ext fun ⟨a, b⟩ ↦ ?_)
  rw [← TableAlgebra.equivFinsupp_apply, map_sum]
  fin_cases a <;> fin_cases b <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, cichlidBaricConst] <;> norm_num

private theorem cichlid_basis_mul_00_11 :
    cichlidBasis (0, 0) * cichlidBasis (1, 1) =
      (1 / 2 : ℝ) • cichlidBasis (0, 0) + (1 / 2 : ℝ) • cichlidBasis (1, 0) := by
  simp only [cichlidBasis, TableAlgebra.basis_mul]
  refine TableAlgebra.ext (Finsupp.ext fun ⟨a, b⟩ ↦ ?_)
  rw [← TableAlgebra.equivFinsupp_apply, map_sum]
  fin_cases a <;> fin_cases b <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, cichlidBaricConst]

/-- Quotient cross-multiplication identity `f₁ h = (1/2) f₁ + (1/2) h` in `\eqref{al_af_fish}`. -/
theorem cichlid_quotient_cross_f1 :
    cichlidQuotMk
        ((cichlidBasis (0, 0) * cichlidBasis (0, 0)) ⊗ₜ[ℝ]
          (cichlidBasis (0, 0) * cichlidBasis (0, 1))) =
      (1 / 2 : ℝ) • cichlidF1 + (1 / 2 : ℝ) • cichlidH := by
  rw [cichlid_basis_mul_00_00, cichlid_basis_mul_00_01, TensorProduct.tmul_add,
    TensorProduct.tmul_smul, TensorProduct.tmul_smul, map_add, map_smul, map_smul]; rfl

/-- Quotient cross-multiplication identity `f₂ h = (1/4)(f₁ + f₂ + f₃ + h)` in
`\eqref{al_af_fish}`. -/
theorem cichlid_quotient_cross_f2 :
    cichlidQuotMk
        ((cichlidBasis (0, 0) * cichlidBasis (1, 0)) ⊗ₜ[ℝ]
          (cichlidBasis (0, 0) * cichlidBasis (0, 1))) =
      (1 / 4 : ℝ) • cichlidF1 + (1 / 4 : ℝ) • cichlidF2 +
        (1 / 4 : ℝ) • cichlidF3 + (1 / 4 : ℝ) • cichlidH := by
  simp only [cichlid_basis_mul_00_10, cichlid_basis_mul_00_01, TensorProduct.add_tmul,
    TensorProduct.tmul_add, TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_add, map_smul]
  have h10_00 : cichlidQuotMk (cichlidBasis (1, 0) ⊗ₜ[ℝ] cichlidBasis (0, 0)) = cichlidF2 :=
    cichlid_quotient_swap_pair (1, 0) (0, 0)
  have h10_01 : cichlidQuotMk (cichlidBasis (1, 0) ⊗ₜ[ℝ] cichlidBasis (0, 1)) = cichlidF3 := by
    rw [cichlid_quotient_swap_pair (1, 0) (0, 1), cichlid_quotient_swap_snd 0 1 1 0]; rfl
  rw [h10_00, h10_01]
  change (1 / 2 : ℝ) • ((1 / 2 : ℝ) • cichlidF1 + (1 / 2 : ℝ) • cichlidF2) +
      (1 / 2 : ℝ) • ((1 / 2 : ℝ) • cichlidH + (1 / 2 : ℝ) • cichlidF3) = _
  simp only [smul_add, smul_smul]; norm_num; abel

/-- Quotient cross-multiplication identity `f₃ h = (1/4)(f₁ + f₂ + f₃ + h)` in
`\eqref{al_af_fish}`. -/
theorem cichlid_quotient_cross_f3 :
    cichlidQuotMk
        ((cichlidBasis (0, 0) * cichlidBasis (1, 1)) ⊗ₜ[ℝ]
          (cichlidBasis (0, 0) * cichlidBasis (0, 1))) =
      (1 / 4 : ℝ) • cichlidF1 + (1 / 4 : ℝ) • cichlidF2 +
        (1 / 4 : ℝ) • cichlidF3 + (1 / 4 : ℝ) • cichlidH := by
  rw [cichlid_basis_mul_00_11, ← cichlid_basis_mul_00_10]; exact cichlid_quotient_cross_f2

/-- Female-female structure constants `γ` of the African cichlid fish gonosomal algebra
(`\eqref{al_af_fish}`): `γ₁ = 1/2`, `γ₂ = γ₃ = 1/4`. -/
@[expose] noncomputable def cichlidGamma : Fin 3 → Fin 3 → ℝ :=
  ![![1 / 2, 0, 0], ![1 / 4, 1 / 4, 1 / 4], ![1 / 4, 1 / 4, 1 / 4]]

/-- Female-male structure constants `γ̃` of the African cichlid fish gonosomal algebra. -/
@[expose] noncomputable def cichlidGammaT : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]

/-- The African cichlid fish coordinate model of type `(3, 1)` is a gonosomal `ℝ`-algebra. -/
theorem isGonosomalAlgebra_cichlid :
    IsGonosomalAlgebra ℝ
      (GonosomalAlgebra ℝ 3 1 (fun i _ j ↦ cichlidGamma i j) (fun i _ _ ↦ cichlidGammaT i))
      3 1 := by
  refine isGonosomalAlgebra_gonosomalAlgebra (by norm_num : ringChar ℝ ≠ 2) 3 1 _ _ fun i p ↦ ?_
  fin_cases p; simp only [Fin.sum_univ_three, Fin.sum_univ_one]
  fin_cases i <;> simp [cichlidGamma, cichlidGammaT] <;> norm_num

/-- Unnormalized gonosomal evolution operator `V` for the African cichlid fish
(`\eqref{op_af_fish}`). -/
@[expose] noncomputable def cichlidOp (z : (Fin 3 → ℝ) × ℝ) : (Fin 3 → ℝ) × ℝ :=
  (![(1 / 2) * z.1 0 * z.2 + (1 / 4) * z.1 1 * z.2 + (1 / 4) * z.1 2 * z.2,
     (1 / 4) * z.1 1 * z.2 + (1 / 4) * z.1 2 * z.2,
     (1 / 4) * z.1 1 * z.2 + (1 / 4) * z.1 2 * z.2],
   (1 / 2) * z.1 0 * z.2 + (1 / 4) * z.1 1 * z.2 + (1 / 4) * z.1 2 * z.2)

@[simp] theorem cichlidOp_fst_zero (x : Fin 3 → ℝ) (u : ℝ) :
    (cichlidOp (x, u)).1 0 = (1 / 2) * x 0 * u + (1 / 4) * x 1 * u + (1 / 4) * x 2 * u := rfl
@[simp] theorem cichlidOp_fst_one (x : Fin 3 → ℝ) (u : ℝ) :
    (cichlidOp (x, u)).1 1 = (1 / 4) * x 1 * u + (1 / 4) * x 2 * u := rfl
@[simp] theorem cichlidOp_fst_two (x : Fin 3 → ℝ) (u : ℝ) :
    (cichlidOp (x, u)).1 2 = (1 / 4) * x 1 * u + (1 / 4) * x 2 * u := rfl
@[simp] theorem cichlidOp_snd (x : Fin 3 → ℝ) (u : ℝ) :
    (cichlidOp (x, u)).2 = (1 / 2) * x 0 * u + (1 / 4) * x 1 * u + (1 / 4) * x 2 * u := rfl

/-- `cichlidOp` coincides with `singleMaleGonosomalOp cichlidGamma cichlidGammaT`. -/
theorem cichlidOp_eq_singleMaleGonosomalOp :
    cichlidOp = singleMaleGonosomalOp cichlidGamma cichlidGammaT := by
  ext ⟨x, u⟩ j
  · fin_cases j <;>
      simp [cichlidOp, singleMaleGonosomalOp_fst, cichlidGamma, Fin.sum_univ_three] <;> ring
  · simp [cichlidOp, singleMaleGonosomalOp_snd, cichlidGammaT, Fin.sum_univ_three]; ring

/-- Normalized gonosomal evolution operator `Ṽ` for the African cichlid fish
(`\eqref{op_af_fish}`). -/
@[expose] noncomputable def normCichlidOp (z : (Fin 3 → ℝ) × ℝ) : (Fin 3 → ℝ) × ℝ :=
  (![(z.2 * (2 * z.1 0 + z.1 1 + z.1 2)) / (4 * z.2 * (z.1 0 + z.1 1 + z.1 2)),
     (z.2 * (z.1 1 + z.1 2)) / (4 * z.2 * (z.1 0 + z.1 1 + z.1 2)),
     (z.2 * (z.1 1 + z.1 2)) / (4 * z.2 * (z.1 0 + z.1 1 + z.1 2))],
   (z.2 * (2 * z.1 0 + z.1 1 + z.1 2)) / (4 * z.2 * (z.1 0 + z.1 1 + z.1 2)))

@[simp] theorem normCichlidOp_fst_zero (x : Fin 3 → ℝ) (u : ℝ) :
    (normCichlidOp (x, u)).1 0 = (u * (2 * x 0 + x 1 + x 2)) / (4 * u * (x 0 + x 1 + x 2)) := rfl
@[simp] theorem normCichlidOp_fst_one (x : Fin 3 → ℝ) (u : ℝ) :
    (normCichlidOp (x, u)).1 1 = (u * (x 1 + x 2)) / (4 * u * (x 0 + x 1 + x 2)) := rfl
@[simp] theorem normCichlidOp_fst_two (x : Fin 3 → ℝ) (u : ℝ) :
    (normCichlidOp (x, u)).1 2 = (u * (x 1 + x 2)) / (4 * u * (x 0 + x 1 + x 2)) := rfl
@[simp] theorem normCichlidOp_snd (x : Fin 3 → ℝ) (u : ℝ) :
    (normCichlidOp (x, u)).2 = (u * (2 * x 0 + x 1 + x 2)) / (4 * u * (x 0 + x 1 + x 2)) := rfl

/-- `normCichlidOp` coincides with `normSingleMaleGonosomalOp cichlidGamma cichlidGammaT`. -/
theorem normCichlidOp_eq_normSingleMaleGonosomalOp :
    normCichlidOp = normSingleMaleGonosomalOp cichlidGamma cichlidGammaT := by
  have hdiv : ∀ a b : ℝ, (4 * a) / (4 * b) = a / b := fun a b ↦ mul_div_mul_left a b (by norm_num)
  ext ⟨x, u⟩ j
  · fin_cases j <;> (
      simp only [normCichlidOp, normSingleMaleGonosomalOp_fst, cichlidGamma,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
      rw [eq_comm, ← hdiv]
      congr 1 <;> ring)
  · simp only [normCichlidOp, normSingleMaleGonosomalOp_snd, cichlidGammaT, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    rw [eq_comm, ← hdiv]; congr 1 <;> ring

/-- The African cichlid female structure constants coincide with `genWoodLemmingGamma` at
`γ = ![1 / 2, 1 / 4, 1 / 4]` (`main.tex:924`). -/
theorem cichlidGamma_eq_genWoodLemmingGamma :
    cichlidGamma = genWoodLemmingGamma ![1 / 2, 1 / 4, 1 / 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cichlidGamma, genWoodLemmingGamma_apply] <;> norm_num

/-- The African cichlid male structure constants coincide with `genWoodLemmingGammaT` at
`γ = ![1 / 2, 1 / 4, 1 / 4]` (`main.tex:924`). -/
theorem cichlidGammaT_eq_genWoodLemmingGammaT :
    cichlidGammaT = genWoodLemmingGammaT ![1 / 2, 1 / 4, 1 / 4] :=
  rfl

/-- `cichlidOp` coincides with `genWoodLemmingOp ![1 / 2, 1 / 4, 1 / 4]` (`main.tex:924`). -/
theorem cichlidOp_eq_genWoodLemmingOp :
    cichlidOp = genWoodLemmingOp ![1 / 2, 1 / 4, 1 / 4] := by
  rw [cichlidOp_eq_singleMaleGonosomalOp, cichlidGamma_eq_genWoodLemmingGamma,
    cichlidGammaT_eq_genWoodLemmingGammaT, ← genWoodLemmingOp_eq_singleMaleGonosomalOp]

/-- `normCichlidOp` coincides with `normGenWoodLemmingOp ![1 / 2, 1 / 4, 1 / 4]`
(`main.tex:924`). -/
theorem normCichlidOp_eq_normGenWoodLemmingOp :
    normCichlidOp = normGenWoodLemmingOp ![1 / 2, 1 / 4, 1 / 4] := by
  rw [normCichlidOp_eq_normSingleMaleGonosomalOp, cichlidGamma_eq_genWoodLemmingGamma,
    cichlidGammaT_eq_genWoodLemmingGammaT, ← normGenWoodLemmingOp_def]

/-- By Corollary 4.3 (`genWoodLemmingOp_all_fixedPoints_nonneg_iff`) at `γ = ![1/2, 1/4, 1/4]`,
every non-zero fixed point of `cichlidOp` is non-negative (`main.tex:924`). -/
theorem cichlidOp_all_fixedPoints_nonneg :
    ∀ z : (Fin 3 → ℝ) × ℝ, z ≠ 0 → Function.IsFixedPt cichlidOp z →
      (∀ i : Fin 3, 0 ≤ z.1 i) ∧ 0 ≤ z.2 := by
  rw [cichlidOp_eq_genWoodLemmingOp]
  refine (genWoodLemmingOp_all_fixedPoints_nonneg_iff (n := 3) (by omega) ![1 / 2, 1 / 4, 1 / 4]
    (fun i ↦ by fin_cases i <;> norm_num) ⟨0, by norm_num⟩).mpr (Or.inl ⟨by norm_num, ?_⟩)
  have huniv : Finset.univ.erase (0 : Fin 3) = ({1, 2} : Finset (Fin 3)) := by decide
  rw [huniv]; norm_num

/-- `normCichlidOp` maps the frequency simplex `S^{3,1}` into itself. -/
theorem normCichlidOp_mapsTo_simplex :
    Set.MapsTo normCichlidOp (singleMaleGonosomalSimplex 3) (singleMaleGonosomalSimplex 3) := by
  rw [normCichlidOp_eq_normSingleMaleGonosomalOp]
  refine (mapsTo_singleMaleGonosomalSimplex_iff cichlidGamma cichlidGammaT
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [cichlidGamma])
    (fun i ↦ by fin_cases i <;> simp [cichlidGammaT])
    (fun i ↦ by fin_cases i <;> simp [cichlidGamma, cichlidGammaT, Fin.sum_univ_three] <;> norm_num)
    ).mpr fun i ↦ mem_singleMaleGonosomalSimplex_iff.mpr
      ⟨fun j ↦ by fin_cases i <;> fin_cases j <;> simp [cichlidGamma],
       by fin_cases i <;> simp [cichlidGammaT],
       by fin_cases i <;> simp [cichlidGamma, Fin.sum_univ_three] <;> norm_num,
       by fin_cases i <;> simp [cichlidGamma, cichlidGammaT, Fin.sum_univ_three] <;> norm_num⟩

private theorem cichlid_iterate_mem_simplex {s : (Fin 3 → ℝ) × ℝ}
    (hs : s ∈ singleMaleGonosomalSimplex 3) (k : ℕ) :
    (normCichlidOp)^[k] s ∈ singleMaleGonosomalSimplex 3 :=
  iterate_mem_of_mapsTo normCichlidOp_mapsTo_simplex hs k

private theorem cichlid_iterate_fst_two_eq_one {s : (Fin 3 → ℝ) × ℝ} {k : ℕ} (hk : 1 ≤ k) :
    ((normCichlidOp)^[k] s).1 2 = ((normCichlidOp)^[k] s).1 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 1 m, Function.iterate_succ_apply']; rfl

private theorem cichlid_iterate_snd_eq_fst_zero {s : (Fin 3 → ℝ) × ℝ} {k : ℕ} (hk : 1 ≤ k) :
    ((normCichlidOp)^[k] s).2 = ((normCichlidOp)^[k] s).1 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 1 m, Function.iterate_succ_apply']; rfl

private theorem cichlid_iterate_fst_zero_eq {s : (Fin 3 → ℝ) × ℝ}
    (hs : s ∈ singleMaleGonosomalSimplex 3) {k : ℕ} (hk : 1 ≤ k) :
    ((normCichlidOp)^[k] s).1 0 = 1 / 2 - ((normCichlidOp)^[k] s).1 1 := by
  have hsum := (mem_singleMaleGonosomalSimplex_iff.mp (cichlid_iterate_mem_simplex hs k)).2.2.2
  simp only [Fin.sum_univ_three] at hsum
  rw [cichlid_iterate_fst_two_eq_one hk, cichlid_iterate_snd_eq_fst_zero hk] at hsum; linarith

private theorem cichlid_iterate_step_one {s : (Fin 3 → ℝ) × ℝ}
    (hs : s ∈ singleMaleGonosomalSimplex 3) {k : ℕ} (hk : 1 ≤ k) :
    ((normCichlidOp)^[k + 1] s).1 1 =
      ((normCichlidOp)^[k] s).1 1 / (1 + 2 * ((normCichlidOp)^[k] s).1 1) := by
  have hu : ((normCichlidOp)^[k] s).2 ≠ 0 :=
    ne_of_gt (mem_singleMaleGonosomalSimplex_iff.mp (cichlid_iterate_mem_simplex hs k)).2.1
  rw [Function.iterate_succ_apply', normCichlidOp_fst_one,
    cichlid_iterate_fst_zero_eq hs hk, cichlid_iterate_fst_two_eq_one hk]
  have hnum : ((normCichlidOp)^[k] s).2 *
      (((normCichlidOp)^[k] s).1 1 + ((normCichlidOp)^[k] s).1 1) =
      (((normCichlidOp)^[k] s).2 * 2) * ((normCichlidOp)^[k] s).1 1 := by ring
  have hden : 4 * ((normCichlidOp)^[k] s).2 *
      (1 / 2 - ((normCichlidOp)^[k] s).1 1 + ((normCichlidOp)^[k] s).1 1 +
        ((normCichlidOp)^[k] s).1 1) =
      (((normCichlidOp)^[k] s).2 * 2) * (1 + 2 * ((normCichlidOp)^[k] s).1 1) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (mul_ne_zero hu (by norm_num))]

/-- **Section 5 Limit Theorem**: For every initial state `s ∈ S^{3,1}`, the trajectory of the
normalized African cichlid fish operator `normCichlidOp` converges to `(1/2, 0, 0, 1/2)`. -/
theorem cichlid_tendsto {s : (Fin 3 → ℝ) × ℝ} (hs : s ∈ singleMaleGonosomalSimplex 3) :
    Tendsto (fun k ↦ (normCichlidOp)^[k] s) atTop (nhds (![1 / 2, 0, 0], 1 / 2)) := by
  let a : ℝ := ((normCichlidOp)^[1] s).1 1
  have ha_nn : 0 ≤ a :=
    (mem_singleMaleGonosomalSimplex_iff.mp (cichlid_iterate_mem_simplex hs 1)).1 1
  have hclosed : ∀ m : ℕ, ((normCichlidOp)^[m + 1] s).1 1 = a / (1 + 2 * (m : ℝ) * a) := by
    intro m; induction m with
    | zero => simp [a]
    | succ m ih =>
      have hden1 : 1 + 2 * (m : ℝ) * a ≠ 0 := by positivity
      have hden2 : 1 + 2 * ((m + 1 : ℕ) : ℝ) * a ≠ 0 := by positivity
      rw [cichlid_iterate_step_one hs (by omega), ih]; field_simp [hden1, hden2]; push_cast; ring
  have h1_shift : Tendsto (fun m : ℕ ↦ ((normCichlidOp)^[m + 1] s).1 1) atTop (nhds 0) := by
    simp_rw [hclosed]
    by_cases ha0 : a = 0
    · simp [ha0]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
      exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop 1
        ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_mul_const
          ha_pos))
  have h1 : Tendsto (fun k ↦ ((normCichlidOp)^[k] s).1 1) atTop (nhds 0) :=
    (tendsto_add_atTop_iff_nat 1).mp h1_shift
  have h2 : Tendsto (fun k ↦ ((normCichlidOp)^[k] s).1 2) atTop (nhds 0) :=
    (tendsto_add_atTop_iff_nat 1).mp (by
      rwa [show (fun m ↦ ((normCichlidOp)^[m + 1] s).1 2) = fun m ↦ ((normCichlidOp)^[m + 1] s).1 1
        from funext fun m ↦ cichlid_iterate_fst_two_eq_one (by omega)])
  have h0_shift : Tendsto (fun m : ℕ ↦ ((normCichlidOp)^[m + 1] s).1 0) atTop (nhds (1 / 2)) := by
    rw [show (fun m ↦ ((normCichlidOp)^[m + 1] s).1 0) =
      fun m ↦ 1 / 2 - ((normCichlidOp)^[m + 1] s).1 1 from
        funext fun m ↦ cichlid_iterate_fst_zero_eq hs (by omega)]
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h1_shift
  have h0 : Tendsto (fun k ↦ ((normCichlidOp)^[k] s).1 0) atTop (nhds (1 / 2)) :=
    (tendsto_add_atTop_iff_nat 1).mp h0_shift
  have hu : Tendsto (fun k ↦ ((normCichlidOp)^[k] s).2) atTop (nhds (1 / 2)) :=
    (tendsto_add_atTop_iff_nat 1).mp (by
      rwa [show (fun m ↦ ((normCichlidOp)^[m + 1] s).2) = fun m ↦ ((normCichlidOp)^[m + 1] s).1 0
        from funext fun m ↦ cichlid_iterate_snd_eq_fst_zero (by omega)])
  exact Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun i ↦ by fin_cases i <;> assumption) hu

/-- Female-female structure constants `γ` of the wood lemming operator `Ṽ_{1/2, 1/4, 0}`
(`\eqref{op_musminutoides}`, `γ₁ = 1/2`, `γ₂ = 1/4`, `γ₃ = 0`). -/
@[expose] noncomputable def woodLemmingExampleGamma : Fin 3 → Fin 3 → ℝ :=
  ![![1 / 2, 0, 0], ![1 / 4, 1 / 4, 1 / 4], ![0, 1 / 2, 1 / 2]]

/-- Female-male structure constants `γ̃` of the wood lemming operator `Ṽ_{1/2, 1/4, 0}`. -/
@[expose] noncomputable def woodLemmingExampleGammaT : Fin 3 → ℝ := ![1 / 2, 1 / 4, 0]

/-- Normalized wood lemming operator `Ṽ_{1/2, 1/4, 0}` (`\eqref{op_musminutoides}`). -/
@[expose] noncomputable def normWoodLemmingExampleOp : (Fin 3 → ℝ) × ℝ → (Fin 3 → ℝ) × ℝ :=
  normSingleMaleGonosomalOp woodLemmingExampleGamma woodLemmingExampleGammaT

/-- `woodLemmingExampleGamma` coincides with `genWoodLemmingGamma ![1 / 2, 1 / 4, 0]`. -/
theorem woodLemmingExampleGamma_eq_genWoodLemmingGamma :
    woodLemmingExampleGamma = genWoodLemmingGamma ![1 / 2, 1 / 4, 0] :=
  woodLemmingExample_gamma_eq.symm

/-- `woodLemmingExampleGammaT` coincides with `genWoodLemmingGammaT ![1 / 2, 1 / 4, 0]`. -/
theorem woodLemmingExampleGammaT_eq_genWoodLemmingGammaT :
    woodLemmingExampleGammaT = genWoodLemmingGammaT ![1 / 2, 1 / 4, 0] :=
  woodLemmingExample_gammaT_eq.symm

/-- `normWoodLemmingExampleOp` coincides with `normGenWoodLemmingOp ![1 / 2, 1 / 4, 0]`
(`main.tex:746, 926`). -/
theorem normWoodLemmingExampleOp_eq_normGenWoodLemmingOp :
    normWoodLemmingExampleOp = normGenWoodLemmingOp ![1 / 2, 1 / 4, 0] := by
  rw [normWoodLemmingExampleOp, woodLemmingExampleGamma_eq_genWoodLemmingGamma,
    woodLemmingExampleGammaT_eq_genWoodLemmingGammaT, ← normGenWoodLemmingOp_def]

/-- **Counterexample to the literal subscript typo on `main.tex:926`**: Line 926 of `main.tex`
prints `lim_{k → ∞} Ṽ_{1/2, 1/4, 0}^k(s) = (1/2, 0, 0, 1/2)` for all `s ∈ S^{3,1}` (a subscript
typo for the African cichlid operator `Ṽ_{1/2, 1/4, 1/4}`, proved in `cichlid_tendsto`). For the
literal operator `Ṽ_{1/2, 1/4, 0}`, the state `s₀ = ((1/4, 1/4, 1/4), 1/4) ∈ S^{3,1}` is a fixed
point (`(Ṽ_{1/2, 1/4, 0})^k(s₀) = s₀`), so its limit is `s₀ ≠ ((1/2, 0, 0), 1/2)`. -/
theorem cichlid_literal_subscript_counterexample :
    let s₀ : (Fin 3 → ℝ) × ℝ := (![1 / 4, 1 / 4, 1 / 4], 1 / 4)
    s₀ ∈ singleMaleGonosomalSimplex 3 ∧
      (∀ k : ℕ, (normWoodLemmingExampleOp)^[k] s₀ = s₀) ∧
      Tendsto (fun k ↦ (normWoodLemmingExampleOp)^[k] s₀) atTop (nhds s₀) ∧
      s₀ ≠ (![1 / 2, 0, 0], 1 / 2) := by
  dsimp only
  have hmem : (![1 / 4, 1 / 4, 1 / 4], (1 / 4 : ℝ)) ∈ singleMaleGonosomalSimplex 3 := by
    refine mem_singleMaleGonosomalSimplex_iff.mpr ⟨fun i ↦ ?_, by norm_num, ?_, ?_⟩
    · fin_cases i <;> simp
    · simp [Fin.sum_univ_three]; norm_num
    · simp [Fin.sum_univ_three]; norm_num
  have hfix : normWoodLemmingExampleOp (![1 / 4, 1 / 4, 1 / 4], 1 / 4) =
      (![1 / 4, 1 / 4, 1 / 4], 1 / 4) := by
    ext i
    · fin_cases i <;> simp [normWoodLemmingExampleOp, normSingleMaleGonosomalOp_fst,
        woodLemmingExampleGamma, Fin.sum_univ_three] <;> norm_num
    · simp [normWoodLemmingExampleOp, normSingleMaleGonosomalOp_snd,
        woodLemmingExampleGammaT, Fin.sum_univ_three]; norm_num
  have hiter : ∀ k : ℕ,
      (normWoodLemmingExampleOp)^[k] (![1 / 4, 1 / 4, 1 / 4], 1 / 4) =
        (![1 / 4, 1 / 4, 1 / 4], 1 / 4) := fun k ↦ Function.IsFixedPt.iterate hfix k
  have hlim : Tendsto (fun k ↦ (normWoodLemmingExampleOp)^[k] (![1 / 4, 1 / 4, 1 / 4], 1 / 4))
      atTop (nhds (![1 / 4, 1 / 4, 1 / 4], 1 / 4)) := by
    simp_rw [hiter]; exact tendsto_const_nhds
  have hne : (![(1 : ℝ) / 4, 1 / 4, 1 / 4], (1 / 4 : ℝ)) ≠ (![1 / 2, 0, 0], 1 / 2) := fun h ↦ by
    have := congr_arg Prod.snd h; norm_num at this
  exact ⟨hmem, hiter, hlim, hne⟩

/-- Explicit negation of the literal subscript claim on `main.tex:926`: not every trajectory of
`Ṽ_{1/2, 1/4, 0}` starting in `S^{3,1}` converges to `(1/2, 0, 0, 1/2)`. -/
theorem cichlid_literal_subscript_false :
    ¬ ∀ s ∈ singleMaleGonosomalSimplex 3,
        Tendsto (fun k ↦ (normWoodLemmingExampleOp)^[k] s) atTop
          (nhds (![1 / 2, 0, 0], 1 / 2)) := by
  intro hall
  obtain ⟨hmem, _, hlim, hne⟩ := cichlid_literal_subscript_counterexample
  exact hne (tendsto_nhds_unique hlim (hall _ hmem))

end AfricanCichlidFish
end Papers.arxiv_2502_06299
