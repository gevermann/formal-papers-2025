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

public import PaperLib.Algebra.NonAssociative.BaricAlgebra
public import PaperLib.Algebra.NonAssociative.GonosomalAlgebra
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.MonotoneConvergence
public import Papers.arxiv_2502_06299.Preliminaries

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arctic Lemming Gonosomal System

Formalization of Section 4.2 of Cabrera Casado, Ladra, and Pérez-Rodríguez
(`arXiv:2502.06299v1`): the non-reducible coordinate structure-constant algebra `TableAlgebra` with
`TableAlgebra.isBaric`, the Arctic lemming (*Dicrostonyx torquatus*) gonosomal algebra realized
via Constructions 2.1 and 2.3 and connected by `arcticSurvivingEquiv` / `arcticReducedLinearEquiv`,
and the evolution operators `arcticOp` and `normArcticOp` (Propositions 4.11–4.12, Remark 4.13,
and Theorem 4.14). All proofs rely only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2502_06299

open Filter Module NonAssocAlgebra
open scoped Topology

section TableAlgebra

/-- Coordinate carrier `ι →₀ ℝ` wrapped as a non-reducible structure for a finite-dimensional real
non-associative algebra given by structure constants `c : ι → ι → ι → ℝ`. -/
structure TableAlgebra (ι : Type*) (_c : ι → ι → ι → ℝ) where
  /-- Underlying coordinate vector indexed by `ι`. -/
  toFinsupp : ι →₀ ℝ

namespace TableAlgebra

@[ext] theorem ext {ι : Type*} {c : ι → ι → ι → ℝ} {u v : TableAlgebra ι c}
    (h : u.toFinsupp = v.toFinsupp) : u = v := by cases u; cases v; congr
noncomputable instance instAddCommGroup (ι : Type*) (c : ι → ι → ι → ℝ) :
    AddCommGroup (TableAlgebra ι c) where
  add u v := ⟨u.toFinsupp + v.toFinsupp⟩; zero := ⟨0⟩; neg u := ⟨-u.toFinsupp⟩
  sub u v := ⟨u.toFinsupp - v.toFinsupp⟩; nsmul k a := ⟨k • a.toFinsupp⟩
  zsmul z a := ⟨z • a.toFinsupp⟩; add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _); add_zero _ := ext (add_zero _)
  nsmul_zero _ := ext (zero_nsmul _); nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' k a := ext (SubNegMonoid.zsmul_succ' k a.toFinsupp)
  zsmul_neg' k a := ext (SubNegMonoid.zsmul_neg' k a.toFinsupp)
  neg_add_cancel _ := ext (neg_add_cancel _); add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
noncomputable instance instModule (ι : Type*) (c : ι → ι → ι → ℝ) :
    Module ℝ (TableAlgebra ι c) where
  smul r u := ⟨r • u.toFinsupp⟩; one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _); smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _); add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul ℝ _)
section
variable {ι : Type*} {c : ι → ι → ι → ℝ} (r : ℝ) (u v : TableAlgebra ι c)
@[simp] theorem toFinsupp_zero : (0 : TableAlgebra ι c).toFinsupp = 0 := rfl
@[simp] theorem toFinsupp_add : (u + v).toFinsupp = u.toFinsupp + v.toFinsupp := rfl
@[simp] theorem toFinsupp_neg : (-u).toFinsupp = -u.toFinsupp := rfl
@[simp] theorem toFinsupp_sub : (u - v).toFinsupp = u.toFinsupp - v.toFinsupp := rfl
@[simp] theorem toFinsupp_smul : (r • u).toFinsupp = r • u.toFinsupp := rfl
end
/-- Canonical `ℝ`-linear equivalence between `TableAlgebra ι c` and `ι →₀ ℝ`. -/
@[expose] noncomputable def equivFinsupp (ι : Type*) (c : ι → ι → ι → ℝ) :
    TableAlgebra ι c ≃ₗ[ℝ] (ι →₀ ℝ) where
  toFun := toFinsupp; invFun := mk; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp] theorem equivFinsupp_apply (ι : Type*) (c : ι → ι → ι → ℝ) (u : TableAlgebra ι c) :
    equivFinsupp ι c u = u.toFinsupp := rfl
/-- Bilinear multiplication on coordinate vectors extending `e_i * e_j = ∑ k, c i j k • e_k`. -/
@[expose] noncomputable def mulAux {ι : Type*} [Fintype ι] (c : ι → ι → ι → ℝ) (u v : ι →₀ ℝ) :
    ι →₀ ℝ :=
  u.sum fun i a ↦ v.sum fun j b ↦ (a * b) • ∑ k : ι, Finsupp.single k (c i j k)
noncomputable instance instMul (ι : Type*) [Fintype ι] (c : ι → ι → ι → ℝ) :
    Mul (TableAlgebra ι c) where mul u v := ⟨mulAux c u.toFinsupp v.toFinsupp⟩
noncomputable instance instNonUnitalNonAssocRing (ι : Type*) [Fintype ι] (c : ι → ι → ι → ℝ) :
    NonUnitalNonAssocRing (TableAlgebra ι c) where
  left_distrib u v w := by
    classical
    refine ext ?_; change mulAux c u.toFinsupp (v.toFinsupp + w.toFinsupp) =
      mulAux c u.toFinsupp v.toFinsupp + mulAux c u.toFinsupp w.toFinsupp
    unfold mulAux; rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦
      Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [mul_add, add_smul])
  right_distrib u v w := by
    classical
    refine ext ?_; change mulAux c (u.toFinsupp + v.toFinsupp) w.toFinsupp =
      mulAux c u.toFinsupp w.toFinsupp + mulAux c v.toFinsupp w.toFinsupp
    unfold mulAux; rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by
      simp only [add_mul, add_smul, Finsupp.sum, Finset.sum_add_distrib])]
  zero_mul v := ext (by change mulAux c 0 v.toFinsupp = 0; simp [mulAux])
  mul_zero u := ext (by change mulAux c u.toFinsupp 0 = 0; simp [mulAux])
instance instIsScalarTower (ι : Type*) [Fintype ι] (c : ι → ι → ι → ℝ) :
    IsScalarTower ℝ (TableAlgebra ι c) (TableAlgebra ι c) where
  smul_assoc r u v := by
    classical
    refine ext ?_; change mulAux c (r • u.toFinsupp) v.toFinsupp =
      r • mulAux c u.toFinsupp v.toFinsupp
    unfold mulAux; rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; dsimp only; rw [Finsupp.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [smul_smul, smul_eq_mul, mul_assoc]
instance instSMulCommClass (ι : Type*) [Fintype ι] (c : ι → ι → ι → ℝ) :
    SMulCommClass ℝ (TableAlgebra ι c) (TableAlgebra ι c) where
  smul_comm r u v := by
    classical
    refine ext ?_; change r • mulAux c u.toFinsupp v.toFinsupp =
      mulAux c u.toFinsupp (r • v.toFinsupp)
    unfold mulAux; rw [Finsupp.smul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; dsimp only
    rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [smul_smul, smul_eq_mul, mul_left_comm]
/-- Standard coordinate basis of `TableAlgebra ι c`. -/
@[expose] noncomputable def basis (ι : Type*) (c : ι → ι → ι → ℝ) :
    Basis ι ℝ (TableAlgebra ι c) := Finsupp.basisSingleOne.map (equivFinsupp ι c).symm
@[simp] theorem basis_apply (ι : Type*) (c : ι → ι → ι → ℝ) (i : ι) :
    basis ι c i = ⟨Finsupp.single i 1⟩ := rfl
theorem basis_mul {ι : Type*} [Fintype ι] (c : ι → ι → ι → ℝ) (i j : ι) :
    basis ι c i * basis ι c j = ∑ k : ι, c i j k • basis ι c k := by
  refine ext ?_; rw [eq_comm, ← equivFinsupp_apply, map_sum]
  change _ = mulAux c (Finsupp.single i 1) (Finsupp.single j 1); unfold mulAux
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), one_mul, one_smul]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [map_smul, equivFinsupp_apply, basis_apply, Finsupp.smul_single, smul_eq_mul, mul_one]
/-- Any structure constant table on a finite non-empty basis with unit column sums defines a
baric `ℝ`-algebra on `TableAlgebra ι c`. -/
theorem isBaric {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → ι → ι → ℝ)
    (hsum : ∀ i j : ι, ∑ k : ι, c i j k = 1) : NonAssocRing.IsBaric ℝ (TableAlgebra ι c) := by
  classical
  rw [NonAssocRing.isBaric_iff_exists_isSemiNatural (basis ι c)]
  refine ⟨basis ι c, (Module.Basis.isSemiNatural_iff _).mpr fun i j ↦ ?_⟩
  have hsc : ∀ k : ι, (basis ι c).structureConstants i j k = c i j k := fun k ↦ by
    rw [Module.Basis.structureConstants_apply, basis_mul, map_sum]
    simp [-basis_apply, Finsupp.single_apply]
  simp_rw [hsc]; exact hsum i j
end TableAlgebra
end TableAlgebra

section ArcticLemming

/-- Structure constants of the 3-dimensional baric algebra `A` for the Arctic lemming
(*Dicrostonyx torquatus*, Section 4.2): `e_i e_j = (1/2)(e_i + e_j)`. -/
@[expose] noncomputable def arcticBaricConst (i j k : Fin 3) : ℝ :=
  (if k = i then 1 / 2 else 0) + (if k = j then 1 / 2 else 0)

theorem arcticBaricConst_symm (i j k : Fin 3) :
    arcticBaricConst i j k = arcticBaricConst j i k := by simp only [arcticBaricConst, add_comm]
theorem arcticBaricConst_sum_eq_one (i j : Fin 3) : ∑ k : Fin 3, arcticBaricConst i j k = 1 := by
  fin_cases i <;> fin_cases j <;> simp [arcticBaricConst, Fin.sum_univ_three] <;> norm_num

/-- The 3-dimensional algebra `TableAlgebra (Fin 3) arcticBaricConst` is baric. -/
theorem isBaric_arcticBaric : NonAssocRing.IsBaric ℝ (TableAlgebra (Fin 3) arcticBaricConst) :=
  TableAlgebra.isBaric arcticBaricConst arcticBaricConst_sum_eq_one

/-- Four female pairs `f₁ = e₁ ⊗ e₁`, `f₂ = e₁ ⊗ e₂`, `f₃ = e₂ ⊗ e₃`, `f₄ = e₃ ⊗ e₃`. -/
@[expose] def arcticDupFemalePairs : Fin 4 → Fin 3 × Fin 3 := ![(0, 0), (0, 1), (1, 2), (2, 2)]
/-- Single male pair `h = e₁ ⊗ e₃` in Construction 2.1 for the Arctic lemming. -/
@[expose] def arcticDupMalePair : Fin 3 × Fin 3 := (0, 2)
/-- Female-female structure constants of the intermediate `(4, 1)` duplicate gonosomal algebra. -/
@[expose] noncomputable def arcticDupGamma : Fin 4 → Fin 1 → Fin 4 → ℝ :=
  liftSingleMaleGamma (duplicateGamma arcticBaricConst arcticDupFemalePairs arcticDupMalePair)
/-- Female-male structure constants of the intermediate `(4, 1)` duplicate gonosomal algebra. -/
@[expose] noncomputable def arcticDupGammaT : Fin 4 → Fin 1 → Fin 1 → ℝ :=
  liftSingleMaleGammaT (duplicateGammaT arcticBaricConst arcticDupFemalePairs arcticDupMalePair)

private theorem sum_sym2_pair_eq (f m t : Fin 3 × Fin 3) (v : ℝ)
    (h : (∑ p : Fin 3, ∑ q : Fin 3, if (p = t.1 ∧ q = t.2) ∨ (p = t.2 ∧ q = t.1) then
      arcticBaricConst f.1 f.2 p * arcticBaricConst m.1 m.2 q else 0) = v) :
    (let _ := Classical.decEq (Sym2 (Fin 3))
      ∑ pq : Fin 3 × Fin 3 with s(pq.1, pq.2) = s(t.1, t.2),
        arcticBaricConst f.1 f.2 pq.1 * arcticBaricConst m.1 m.2 pq.2) = v := by
  classical
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Eq.trans (Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_) h
  split_ifs with h1 h2 h2 <;>
    [rfl; exact absurd (Sym2.eq_iff.mp h1) h2; exact absurd (Sym2.eq_iff.mpr h2) h1; rfl]

private theorem arcticDupGamma_eval (a b : Fin 4) :
    arcticDupGamma a 0 b = (![![1 / 2, 0, 0, 0], ![1 / 4, 1 / 4, 1 / 4, 0],
      ![0, 1 / 4, 1 / 4, 1 / 4], ![0, 0, 0, 1 / 2]] : Fin 4 → Fin 4 → ℝ) a b := by
  change duplicateGamma arcticBaricConst arcticDupFemalePairs arcticDupMalePair a b = _
  rw [duplicateGamma_apply]
  fin_cases a <;> fin_cases b <;> refine sum_sym2_pair_eq _ _ _ _ ?_ <;>
    simp [Fin.sum_univ_three, arcticDupFemalePairs, arcticDupMalePair, arcticBaricConst] <;>
    norm_num
private theorem arcticDupGammaT_eval (a : Fin 4) :
    arcticDupGammaT a 0 0 = (![1 / 2, 1 / 4, 1 / 4, 1 / 2] : Fin 4 → ℝ) a := by
  change duplicateGammaT arcticBaricConst arcticDupFemalePairs arcticDupMalePair a = _
  rw [duplicateGammaT_apply]
  fin_cases a <;> (refine sum_sym2_pair_eq _ _ _ _ ?_; simp [Fin.sum_univ_three,
    arcticDupFemalePairs, arcticDupMalePair, arcticBaricConst]; norm_num)

private theorem arcticDup_sum_eq_one (i : Fin 4) (p : Fin 1) :
    ∑ k : Fin 4, arcticDupGamma i p k + ∑ r : Fin 1, arcticDupGammaT i p r = 1 := by
  fin_cases p; simp only [Fin.zero_eta, Fin.sum_univ_four, Fin.sum_univ_one]
  rw [arcticDupGamma_eval, arcticDupGamma_eval, arcticDupGamma_eval, arcticDupGamma_eval,
    arcticDupGammaT_eval]; fin_cases i <;> simp <;> norm_num

/-- **Section 4.2 Duplicate-Subset Construction**: Duplicating `arcticBaricConst` on the four
female pairs `{(1,1), (1,2), (2,3), (3,3)}` and one male pair `(1,3)` satisfies Construction 2.1
(`construction1_gonosomal`) and yields a gonosomal `ℝ`-algebra of type `(4, 1)`. -/
theorem isGonosomalAlgebra_arcticDuplicate :
    IsGonosomalAlgebra ℝ (GonosomalAlgebra ℝ 4 1 arcticDupGamma arcticDupGammaT) 4 1 := by
  refine construction1_gonosomal arcticBaricConst arcticBaricConst_sum_eq_one
    arcticDupFemalePairs arcticDupMalePair
    (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [arcticDupFemalePairs])
    (fun a hab ↦ by fin_cases a <;> simp [arcticDupFemalePairs, arcticDupMalePair] at hab) ?_
  have hsupp : ∀ {i j k : Fin 3}, arcticBaricConst i j k ≠ 0 → k = i ∨ k = j := by
    intro i j k hk; by_contra h; push Not at h; exact hk (by simp [arcticBaricConst, h.1, h.2])
  intro a p q hpq
  rcases hsupp (left_ne_zero_of_mul hpq) with hp | hp <;>
    rcases hsupp (right_ne_zero_of_mul hpq) with hq | hq <;> subst hp hq <;> fin_cases a <;>
    simp only [arcticDupFemalePairs, arcticDupMalePair]
  all_goals first
    | exact Or.inl ⟨0, rfl⟩ | exact Or.inl ⟨1, Sym2.eq_swap⟩ | exact Or.inl ⟨2, rfl⟩
    | exact Or.inl ⟨3, rfl⟩ | exact Or.inr rfl | exact Or.inr Sym2.eq_swap

private theorem arcticDup_sigma_ne_zero (i : Fin 4) (hi : i ∉ ({3} : Finset (Fin 4)))
    (p : Fin 1) : 1 - ∑ k ∈ ({3} : Finset (Fin 4)), arcticDupGamma i p k ≠ 0 := by
  fin_cases p; simp only [Fin.zero_eta, Finset.sum_singleton]; rw [arcticDupGamma_eval]
  fin_cases i <;> simp at hi ⊢; norm_num

/-- Female-female structure constants `γ` of the Arctic lemming gonosomal algebra (Section 4.2). -/
@[expose] noncomputable def arcticGamma : Fin 3 → Fin 3 → ℝ :=
  ![![1 / 2, 0, 0], ![1 / 4, 1 / 4, 1 / 4], ![0, 1 / 3, 1 / 3]]
/-- Female-male structure constants `γ̃` of the Arctic lemming gonosomal algebra. -/
@[expose] noncomputable def arcticGammaT : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 3]

/-- Explicit bijection between `Fin 3` and the surviving female subtype `{x : Fin 4 // x ∉ {3}}`. -/
def arcticSurvivingSubEquiv : Fin 3 ≃ {x : Fin 4 // x ∉ ({3} : Finset (Fin 4))} where
  toFun := ![⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
  invFun x := ⟨x.1.1, by
    rcases x with ⟨⟨v, hv⟩, hne⟩; dsimp only
    have : v ≠ 3 := fun h ↦ hne (by simp only [Finset.mem_singleton]; exact Fin.ext h); omega⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨v, hv⟩; fin_cases v <;> first | rfl | exact absurd (by decide) hv
/-- Explicit equivalence `Fin 3 ≃ Fin (Fintype.card {x : Fin 4 // x ∉ {3}})` via
`![⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩]` composed with `Fintype.equivFin _`. -/
noncomputable def arcticSurvivingEquiv :
    Fin 3 ≃ Fin (Fintype.card {x : Fin 4 // x ∉ ({3} : Finset (Fin 4))}) :=
  arcticSurvivingSubEquiv.trans (Fintype.equivFin _)

/-- Reduced female-female structure constants from eliminating `S = {3}` via Construction 2.3. -/
@[expose] noncomputable def arcticReducedGamma
    (a : Fin (Fintype.card {x : Fin 4 // x ∉ ({3} : Finset (Fin 4))})) (p : Fin 1)
    (b : Fin (Fintype.card {x : Fin 4 // x ∉ ({3} : Finset (Fin 4))})) : ℝ :=
  (1 - ∑ s ∈ ({3} : Finset (Fin 4)), arcticDupGamma ((Fintype.equivFin _).symm a).1 p s)⁻¹ *
    arcticDupGamma ((Fintype.equivFin _).symm a).1 p ((Fintype.equivFin _).symm b).1
/-- Reduced female-male structure constants from eliminating `S = {3}` via Construction 2.3. -/
@[expose] noncomputable def arcticReducedGammaT
    (a : Fin (Fintype.card {x : Fin 4 // x ∉ ({3} : Finset (Fin 4))})) (p r : Fin 1) : ℝ :=
  (1 - ∑ s ∈ ({3} : Finset (Fin 4)), arcticDupGamma ((Fintype.equivFin _).symm a).1 p s)⁻¹ *
    arcticDupGammaT ((Fintype.equivFin _).symm a).1 p r

/-- Under `arcticSurvivingEquiv`, `arcticReducedGamma` coincides with `arcticGamma`. -/
theorem arctic_basisReduction_eq_gamma (i j : Fin 3) (p : Fin 1) :
    arcticReducedGamma (arcticSurvivingEquiv i) p (arcticSurvivingEquiv j) = arcticGamma i j := by
  fin_cases p
  simp only [arcticReducedGamma, arcticSurvivingEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
    Fin.zero_eta, Finset.sum_singleton, arcticDupGamma_eval]
  fin_cases i <;> fin_cases j <;> simp [arcticSurvivingSubEquiv, arcticGamma] <;> norm_num
/-- Under `arcticSurvivingEquiv`, `arcticReducedGammaT` coincides with `arcticGammaT`. -/
theorem arctic_basisReduction_eq_gammaT (i : Fin 3) (p r : Fin 1) :
    arcticReducedGammaT (arcticSurvivingEquiv i) p r = arcticGammaT i := by
  fin_cases p; fin_cases r
  simp only [arcticReducedGammaT, arcticSurvivingEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
    Fin.zero_eta, Finset.sum_singleton, arcticDupGamma_eval, arcticDupGammaT_eval]
  fin_cases i <;> simp [arcticSurvivingSubEquiv, arcticGammaT]; norm_num

/-- Applying Construction 2.3 (`isGonosomalAlgebra_basisReduction`) with `S = {3}` to the
intermediate duplicate algebra yields a gonosomal algebra of type `(3, 1)`. -/
theorem isGonosomalAlgebra_arcticBasisReduction :
    IsGonosomalAlgebra ℝ
      (GonosomalAlgebra ℝ (Fintype.card {x : Fin 4 // x ∉ ({3} : Finset (Fin 4))}) 1
        arcticReducedGamma arcticReducedGammaT)
      (Fintype.card {x : Fin 4 // x ∉ ({3} : Finset (Fin 4))}) 1 :=
  isGonosomalAlgebra_basisReduction (by norm_num : ringChar ℝ ≠ 2)
    arcticDupGamma arcticDupGammaT arcticDup_sum_eq_one {3} arcticDup_sigma_ne_zero

/-- Explicit `ℝ`-linear equivalence induced by `arcticSurvivingEquiv` between the basis-reduced
gonosomal algebra of Construction 2.3 and the explicit `(3, 1)` Arctic lemming model. -/
noncomputable def arcticReducedLinearEquiv :
    GonosomalAlgebra ℝ (Fintype.card {x : Fin 4 // x ∉ ({3} : Finset (Fin 4))}) 1
        arcticReducedGamma arcticReducedGammaT ≃ₗ[ℝ]
      GonosomalAlgebra ℝ 3 1 (fun i _ j ↦ arcticGamma i j) (fun i _ _ ↦ arcticGammaT i) :=
  (GonosomalAlgebra.basis ℝ _ 1 arcticReducedGamma arcticReducedGammaT).equiv
    (GonosomalAlgebra.basis ℝ 3 1 (fun i _ j ↦ arcticGamma i j) (fun i _ _ ↦ arcticGammaT i))
    (Equiv.sumCongr arcticSurvivingEquiv.symm (Equiv.refl (Fin 1)))

/-- `arcticReducedLinearEquiv` is an `ℝ`-algebra isomorphism (`map_mul`). -/
theorem arcticReducedLinearEquiv_map_mul (u v :
    GonosomalAlgebra ℝ (Fintype.card {x : Fin 4 // x ∉ ({3} : Finset (Fin 4))}) 1
      arcticReducedGamma arcticReducedGammaT) :
    arcticReducedLinearEquiv (u * v) =
      arcticReducedLinearEquiv u * arcticReducedLinearEquiv v := by
  let n' := Fintype.card {x : Fin 4 // x ∉ ({3} : Finset (Fin 4))}
  let b₁ := GonosomalAlgebra.basis ℝ n' 1 arcticReducedGamma arcticReducedGammaT
  let b₂ := GonosomalAlgebra.basis ℝ 3 1 (fun i _ j ↦ arcticGamma i j) (fun i _ _ ↦ arcticGammaT i)
  let eSum := Equiv.sumCongr arcticSurvivingEquiv.symm (Equiv.refl (Fin 1))
  have hsum₂ : ∀ (i : Fin 3) (p : Fin 1),
      ∑ j : Fin 3, arcticGamma i j + ∑ _r : Fin 1, arcticGammaT i = 1 := fun i p ↦ by
    fin_cases i <;> simp [arcticGamma, arcticGammaT, Fin.sum_univ_three] <;> norm_num
  have hsum₁ : ∀ a p, ∑ b : Fin n', arcticReducedGamma a p b +
      ∑ r : Fin 1, arcticReducedGammaT a p r = 1 := fun a p ↦ by
    rw [← arcticSurvivingEquiv.apply_symm_apply a, ← Equiv.sum_comp arcticSurvivingEquiv]
    simpa only [arctic_basisReduction_eq_gamma, arctic_basisReduction_eq_gammaT] using
      hsum₂ (arcticSurvivingEquiv.symm a) p
  have hb₁ := (isGonosomalBasis_iff _ _ _ _).mp (GonosomalAlgebra.isGonosomalBasis ℝ n' 1 _ _ hsum₁)
  have hb₂ := (isGonosomalBasis_iff _ _ _ _).mp (GonosomalAlgebra.isGonosomalBasis ℝ 3 1 _ _ hsum₂)
  have hΦb : ∀ z, arcticReducedLinearEquiv
      (GonosomalAlgebra.basis ℝ n' 1 arcticReducedGamma arcticReducedGammaT z) =
      GonosomalAlgebra.basis ℝ 3 1 (fun i _ j ↦ arcticGamma i j) (fun i _ _ ↦ arcticGammaT i)
        (eSum z) := fun z ↦ b₁.equiv_apply z b₂ eSum
  have hcross : ∀ (a : Fin n') (p : Fin 1),
      arcticReducedLinearEquiv (b₁ (.inl a) * b₁ (.inr p)) =
        arcticReducedLinearEquiv (b₁ (.inl a)) * arcticReducedLinearEquiv (b₁ (.inr p)) := by
    intro a p; have ha := arcticSurvivingEquiv.apply_symm_apply a
    dsimp only [b₁]; rw [hb₁.2.2.1 a p, hΦb, hΦb, map_add, map_sum, map_sum]
    simp only [map_smul, hΦb, eSum, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      Equiv.refl_apply, hb₂.2.2.1]; congr 1
    · rw [← Equiv.sum_comp arcticSurvivingEquiv]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [arcticSurvivingEquiv.symm_apply_apply, ← ha, arctic_basisReduction_eq_gamma,
          arcticSurvivingEquiv.symm_apply_apply]
    · exact Finset.sum_congr rfl fun r _ ↦ by
        rw [← ha, arctic_basisReduction_eq_gammaT, arcticSurvivingEquiv.symm_apply_apply]
  have hmul : ∀ x y : Fin n' ⊕ Fin 1, arcticReducedLinearEquiv (b₁ x * b₁ y) =
      arcticReducedLinearEquiv (b₁ x) * arcticReducedLinearEquiv (b₁ y) := by
    rintro (a | p) (b | q)
    · dsimp only [b₁]; rw [hb₁.1, map_zero, hΦb, hΦb]; simp [eSum, hb₂.1]
    · exact hcross a q
    · dsimp only [b₁]; rw [hb₁.2.2.2.1, hcross b p, hΦb, hΦb]; simp [eSum, hb₂.2.2.2.1]
    · dsimp only [b₁]; rw [hb₁.2.1, map_zero, hΦb, hΦb]; simp [eSum, hb₂.2.1]
  rw [← b₁.sum_repr u, ← b₁.sum_repr v]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul, hmul]

/-- The reduced Arctic lemming coordinate model of type `(3, 1)` is a gonosomal `ℝ`-algebra,
deduced from `isGonosomalAlgebra_arcticBasisReduction` via `arcticReducedLinearEquiv`,
`arcticReducedLinearEquiv_map_mul`, and `arcticSurvivingEquiv`. -/
theorem isGonosomalAlgebra_arcticLemming :
    IsGonosomalAlgebra ℝ
      (GonosomalAlgebra ℝ 3 1 (fun i _ j ↦ arcticGamma i j) (fun i _ _ ↦ arcticGammaT i)) 3 1 := by
  rcases (isGonosomalAlgebra_iff _ _ _ _).mp isGonosomalAlgebra_arcticBasisReduction with
    ⟨hchar, b, g, gt, hb⟩
  rcases (isGonosomalBasis_iff _ b g gt).mp hb with ⟨hff, hhh, hfh, hhf, hsum⟩
  let b' : Basis (Fin 3 ⊕ Fin 1) ℝ _ :=
    (b.map arcticReducedLinearEquiv).reindex (Equiv.sumCongr arcticSurvivingEquiv (.refl _)).symm
  have h1 : ∀ i, b' (.inl i) = arcticReducedLinearEquiv (b (.inl (arcticSurvivingEquiv i))) :=
    fun i ↦ by simp [b']
  have h2 : ∀ p, b' (.inr p) = arcticReducedLinearEquiv (b (.inr p)) := fun p ↦ by simp [b']
  refine (isGonosomalAlgebra_iff _ _ _ _).mpr ⟨hchar, b',
    fun i p j ↦ g (arcticSurvivingEquiv i) p (arcticSurvivingEquiv j),
    fun i p r ↦ gt (arcticSurvivingEquiv i) p r, (isGonosomalBasis_iff _ _ _ _).mpr
    ⟨fun i j ↦ by rw [h1, h1, ← arcticReducedLinearEquiv_map_mul, hff, map_zero],
     fun p q ↦ by rw [h2, h2, ← arcticReducedLinearEquiv_map_mul, hhh, map_zero],
     fun i p ↦ by
       rw [h1, h2, ← arcticReducedLinearEquiv_map_mul, hfh, map_add, map_sum, map_sum]
       simp only [map_smul, h1, h2]; rw [← Equiv.sum_comp arcticSurvivingEquiv],
     fun i p ↦ by
       rw [h2, h1, ← arcticReducedLinearEquiv_map_mul, hhf, arcticReducedLinearEquiv_map_mul],
     fun i p ↦ by rw [Equiv.sum_comp arcticSurvivingEquiv]; exact hsum _ p⟩⟩

/-- Unnormalized gonosomal evolution operator `V` for the Arctic lemming (`\eqref{op_artic}`). -/
@[expose] noncomputable def arcticOp (z : (Fin 3 → ℝ) × ℝ) : (Fin 3 → ℝ) × ℝ :=
  (![(1 / 2) * z.1 0 * z.2 + (1 / 4) * z.1 1 * z.2,
     (1 / 4) * z.1 1 * z.2 + (1 / 3) * z.1 2 * z.2,
     (1 / 4) * z.1 1 * z.2 + (1 / 3) * z.1 2 * z.2],
   (1 / 2) * z.1 0 * z.2 + (1 / 4) * z.1 1 * z.2 + (1 / 3) * z.1 2 * z.2)
@[simp] theorem arcticOp_fst_zero (x : Fin 3 → ℝ) (u : ℝ) :
    (arcticOp (x, u)).1 0 = (1 / 2) * x 0 * u + (1 / 4) * x 1 * u := rfl
@[simp] theorem arcticOp_fst_one (x : Fin 3 → ℝ) (u : ℝ) :
    (arcticOp (x, u)).1 1 = (1 / 4) * x 1 * u + (1 / 3) * x 2 * u := rfl
@[simp] theorem arcticOp_fst_two (x : Fin 3 → ℝ) (u : ℝ) :
    (arcticOp (x, u)).1 2 = (1 / 4) * x 1 * u + (1 / 3) * x 2 * u := rfl
@[simp] theorem arcticOp_snd (x : Fin 3 → ℝ) (u : ℝ) :
    (arcticOp (x, u)).2 = (1 / 2) * x 0 * u + (1 / 4) * x 1 * u + (1 / 3) * x 2 * u := rfl
/-- `arcticOp` coincides with `singleMaleGonosomalOp arcticGamma arcticGammaT`. -/
theorem arcticOp_eq_singleMaleGonosomalOp :
    arcticOp = singleMaleGonosomalOp arcticGamma arcticGammaT := by
  ext ⟨x, u⟩ j
  · fin_cases j <;>
      simp [arcticOp, singleMaleGonosomalOp_fst, arcticGamma, Fin.sum_univ_three] <;> ring
  · simp [arcticOp, singleMaleGonosomalOp_snd, arcticGammaT, Fin.sum_univ_three]; ring

/-- Normalized gonosomal evolution operator `Ṽ` for the Arctic lemming
(`\eqref{op_artic_norm}`). -/
@[expose] noncomputable def normArcticOp (z : (Fin 3 → ℝ) × ℝ) : (Fin 3 → ℝ) × ℝ :=
  (![(z.2 * (6 * z.1 0 + 3 * z.1 1)) / (12 * z.2 * (z.1 0 + z.1 1 + z.1 2)),
     (z.2 * (3 * z.1 1 + 4 * z.1 2)) / (12 * z.2 * (z.1 0 + z.1 1 + z.1 2)),
     (z.2 * (3 * z.1 1 + 4 * z.1 2)) / (12 * z.2 * (z.1 0 + z.1 1 + z.1 2))],
   (z.2 * (6 * z.1 0 + 3 * z.1 1 + 4 * z.1 2)) / (12 * z.2 * (z.1 0 + z.1 1 + z.1 2)))
@[simp] theorem normArcticOp_fst_zero (x : Fin 3 → ℝ) (u : ℝ) :
    (normArcticOp (x, u)).1 0 = (u * (6 * x 0 + 3 * x 1)) / (12 * u * (x 0 + x 1 + x 2)) := rfl
@[simp] theorem normArcticOp_fst_one (x : Fin 3 → ℝ) (u : ℝ) :
    (normArcticOp (x, u)).1 1 = (u * (3 * x 1 + 4 * x 2)) / (12 * u * (x 0 + x 1 + x 2)) := rfl
@[simp] theorem normArcticOp_fst_two (x : Fin 3 → ℝ) (u : ℝ) :
    (normArcticOp (x, u)).1 2 = (u * (3 * x 1 + 4 * x 2)) / (12 * u * (x 0 + x 1 + x 2)) := rfl
@[simp] theorem normArcticOp_snd (x : Fin 3 → ℝ) (u : ℝ) :
    (normArcticOp (x, u)).2 =
      (u * (6 * x 0 + 3 * x 1 + 4 * x 2)) / (12 * u * (x 0 + x 1 + x 2)) := rfl
/-- `normArcticOp` coincides with `normSingleMaleGonosomalOp arcticGamma arcticGammaT`. -/
theorem normArcticOp_eq_normSingleMaleGonosomalOp :
    normArcticOp = normSingleMaleGonosomalOp arcticGamma arcticGammaT := by
  have hdiv : ∀ a b : ℝ, (12 * a) / (12 * b) = a / b := fun a b ↦ mul_div_mul_left a b (by norm_num)
  ext ⟨x, u⟩ j
  · fin_cases j <;> (
      simp only [normArcticOp, normSingleMaleGonosomalOp_fst, arcticGamma,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
      rw [eq_comm, ← hdiv]
      congr 1 <;> ring)
  · simp only [normArcticOp, normSingleMaleGonosomalOp_snd, arcticGammaT, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    rw [eq_comm, ← hdiv]; congr 1 <;> ring

/-- **Proposition 4.11**: The non-zero fixed points of `arcticOp`
are `(2, 0, 0, 2)` and `(36/25, 12/25, 12/25, 12/7)`. -/
theorem arcticOp_fixedPoints {z : (Fin 3 → ℝ) × ℝ} (hz : z ≠ 0) :
    Function.IsFixedPt arcticOp z ↔
      z = (![2, 0, 0], 2) ∨ z = (![36 / 25, 12 / 25, 12 / 25], 12 / 7) := by
  rcases z with ⟨x, u⟩; constructor
  · intro hfix
    have h0 : (1 / 2) * x 0 * u + (1 / 4) * x 1 * u = x 0 := congr_fun (congr_arg Prod.fst hfix) 0
    have h1 : (1 / 4) * x 1 * u + (1 / 3) * x 2 * u = x 1 := congr_fun (congr_arg Prod.fst hfix) 1
    have h2 : (1 / 4) * x 1 * u + (1 / 3) * x 2 * u = x 2 := congr_fun (congr_arg Prod.fst hfix) 2
    have hu : (1 / 2) * x 0 * u + (1 / 4) * x 1 * u + (1 / 3) * x 2 * u = u :=
      congr_arg Prod.snd hfix
    have hx12 : x 1 = x 2 := h1.symm.trans h2
    by_cases hx1 : x 1 = 0
    · have hx2 : x 2 = 0 := hx12.symm.trans hx1
      by_cases hu0 : u = 0
      · refine (hz (Prod.ext (funext fun i ↦ ?_) hu0)).elim
        fin_cases i
        · exact show x 0 = 0 by rw [← h0, hu0]; ring
        · exact hx1
        · exact hx2
      · have hx0 : x 0 = 2 := by
          linarith [(mul_eq_zero.mp (by linarith : u * ((1 / 2) * x 0 - 1) = 0)).resolve_left hu0]
        exact .inl (Prod.ext (funext fun i ↦ by fin_cases i <;> simp [hx0, hx1, hx2])
          (by rw [hx0, hx1] at h0; linarith))
    · have hu_val : u = 12 / 7 := by
        linarith [(mul_eq_zero.mp (by rw [← hx12] at h1; linarith :
          x 1 * ((7 / 12) * u - 1) = 0)).resolve_left hx1]
      have hx0 : x 0 = 2 - (7 / 6) * x 1 := by rw [← hx12, hu_val] at hu; linarith
      have hx1_val : x 1 = 12 / 25 := by rw [hu_val, hx0] at h0; linarith
      exact .inr (Prod.ext (funext fun i ↦ by
        fin_cases i <;> simp [show x 0 = 36 / 25 by linarith, hx1_val, hx12.symm.trans hx1_val])
        hu_val)
  · rintro (heq | heq) <;> rw [heq]
    · exact Prod.ext (funext fun i ↦ by fin_cases i <;> simp [arcticOp]) (by simp [arcticOp])
    · exact Prod.ext (funext fun i ↦ by fin_cases i <;> simp [arcticOp] <;> norm_num)
        (by simp [arcticOp]; norm_num)

/-- `normArcticOp` maps the frequency simplex `S^{3,1}` into itself. -/
theorem normArcticOp_mapsTo_simplex :
    Set.MapsTo normArcticOp (singleMaleGonosomalSimplex 3) (singleMaleGonosomalSimplex 3) := by
  rw [normArcticOp_eq_normSingleMaleGonosomalOp]
  refine (mapsTo_singleMaleGonosomalSimplex_iff arcticGamma arcticGammaT
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [arcticGamma])
    (fun i ↦ by fin_cases i <;> simp [arcticGammaT])
    (fun i ↦ by fin_cases i <;> simp [arcticGamma, arcticGammaT, Fin.sum_univ_three] <;> norm_num)
    ).mpr fun i ↦ mem_singleMaleGonosomalSimplex_iff.mpr
      ⟨fun j ↦ by fin_cases i <;> fin_cases j <;> simp [arcticGamma],
       by fin_cases i <;> simp [arcticGammaT],
       by fin_cases i <;> simp [arcticGamma, Fin.sum_univ_three]; norm_num,
       by fin_cases i <;> simp [arcticGamma, arcticGammaT, Fin.sum_univ_three] <;> norm_num⟩

/-- The fixed points of `normArcticOp` in `S^{3,1}` are `(1/2, 0, 0, 1/2)` and
`(7/20, 7/60, 7/60, 5/12)`. -/
theorem normArcticOp_fixedPoints_simplex {w : (Fin 3 → ℝ) × ℝ}
    (hw : w ∈ singleMaleGonosomalSimplex 3) :
    Function.IsFixedPt normArcticOp w ↔
      w = (![1 / 2, 0, 0], 1 / 2) ∨ w = (![7 / 20, 7 / 60, 7 / 60], 5 / 12) := by
  have hsum : ∀ i, ∑ j : Fin 3, arcticGamma i j + arcticGammaT i = 1 := fun i ↦ by
    fin_cases i <;> simp [arcticGamma, arcticGammaT, Fin.sum_univ_three] <;> norm_num
  rw [normArcticOp_eq_normSingleMaleGonosomalOp,
    isFixedPt_normSingleMaleGonosomalOp_iff arcticGamma arcticGammaT hsum hw]
  have hn1 : (fun i ↦ (∑ j, (![(2 : ℝ), 0, 0] : Fin 3 → ℝ) j + 2)⁻¹ * ![2, 0, 0] i,
      (∑ j : Fin 3, ![(2 : ℝ), 0, 0] j + 2)⁻¹ * 2) = (![1 / 2, 0, 0], 1 / 2) :=
    Prod.ext (funext fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_three]; norm_num)
      (by simp [Fin.sum_univ_three]; norm_num)
  have hn2 : (fun i ↦ (∑ j, (![(36 : ℝ) / 25, 12 / 25, 12 / 25] : Fin 3 → ℝ) j + 12 / 7)⁻¹ *
      ![36 / 25, 12 / 25, 12 / 25] i,
      (∑ j : Fin 3, ![(36 : ℝ) / 25, 12 / 25, 12 / 25] j + 12 / 7)⁻¹ * (12 / 7)) =
      (![7 / 20, 7 / 60, 7 / 60], 5 / 12) :=
    Prod.ext (funext fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num)
      (by simp [Fin.sum_univ_three]; norm_num)
  constructor
  · rintro ⟨z, _, _, hz, hfix, rfl⟩; rw [← arcticOp_eq_singleMaleGonosomalOp] at hfix
    rcases (arcticOp_fixedPoints hz).mp hfix with rfl | rfl
    · exact .inl hn1
    · exact .inr hn2
  · rintro (rfl | rfl)
    · have hne : (![(2 : ℝ), 0, 0], (2 : ℝ)) ≠ 0 := fun h ↦ by simpa using congr_arg Prod.snd h
      exact ⟨_, fun i ↦ by fin_cases i <;> simp, by norm_num, hne,
        arcticOp_eq_singleMaleGonosomalOp ▸ (arcticOp_fixedPoints hne).mpr (.inl rfl), hn1⟩
    · have hne : (![(36 : ℝ) / 25, 12 / 25, 12 / 25], (12 : ℝ) / 7) ≠ 0 := fun h ↦ by
        have := congr_arg Prod.snd h; norm_num at this
      exact ⟨_, fun i ↦ by fin_cases i <;> simp <;> norm_num, by norm_num, hne,
        arcticOp_eq_singleMaleGonosomalOp ▸ (arcticOp_fixedPoints hne).mpr (.inr rfl), hn2⟩

private theorem normArcticOp_steps {z : (Fin 3 → ℝ) × ℝ} (hz : z ∈ singleMaleGonosomalSimplex 3) :
    (normArcticOp z).1 0 = (6 * z.1 0 + 3 * z.1 1) / (12 * (z.1 0 + z.1 1 + z.1 2)) ∧
    (normArcticOp z).1 1 = (3 * z.1 1 + 4 * z.1 2) / (12 * (z.1 0 + z.1 1 + z.1 2)) := by
  have hu : z.2 ≠ 0 := ne_of_gt (mem_singleMaleGonosomalSimplex_iff.mp hz).2.1
  have hd : 12 * z.2 * (z.1 0 + z.1 1 + z.1 2) = z.2 * (12 * (z.1 0 + z.1 1 + z.1 2)) := by ring
  exact ⟨by rw [normArcticOp_fst_zero, hd, mul_div_mul_left _ _ hu],
         by rw [normArcticOp_fst_one, hd, mul_div_mul_left _ _ hu]⟩
private theorem arctic_iter_mem {s : (Fin 3 → ℝ) × ℝ} (hs : s ∈ singleMaleGonosomalSimplex 3)
    (k : ℕ) : (normArcticOp)^[k] s ∈ singleMaleGonosomalSimplex 3 :=
  iterate_mem_of_mapsTo normArcticOp_mapsTo_simplex hs k
private theorem arctic_iter_fst2 {s : (Fin 3 → ℝ) × ℝ} {k : ℕ} (hk : 1 ≤ k) :
    ((normArcticOp)^[k] s).1 2 = ((normArcticOp)^[k] s).1 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [Nat.add_comm 1 m, Function.iterate_succ_apply']
  rfl
private theorem normArcticOp_steps_eq {z : (Fin 3 → ℝ) × ℝ}
    (hz : z ∈ singleMaleGonosomalSimplex 3) (heq : z.1 2 = z.1 1) :
    (normArcticOp z).1 0 = (6 * z.1 0 + 3 * z.1 1) / (12 * (z.1 0 + 2 * z.1 1)) ∧
    (normArcticOp z).1 1 = (7 * z.1 1) / (12 * (z.1 0 + 2 * z.1 1)) := by
  obtain ⟨h0, h1⟩ := normArcticOp_steps hz; rw [heq] at h0 h1
  exact ⟨by rw [h0]; congr 1; ring, by rw [h1]; congr 1 <;> ring⟩
private theorem arctic_denom_pos {z : (Fin 3 → ℝ) × ℝ} (hz : z ∈ singleMaleGonosomalSimplex 3) :
    0 < 12 * (z.1 0 + z.1 1 + z.1 2) := by
  have h : 0 < z.1 0 + z.1 1 + z.1 2 := by
    simpa [Fin.sum_univ_three, add_assoc] using (mem_singleMaleGonosomalSimplex_iff.mp hz).2.2.1
  linarith
private theorem arctic_denom_k_pos {s : (Fin 3 → ℝ) × ℝ} (hs : s ∈ singleMaleGonosomalSimplex 3)
    {k : ℕ} (hk : 1 ≤ k) :
    0 < 12 * (((normArcticOp)^[k] s).1 0 + 2 * ((normArcticOp)^[k] s).1 1) := by
  have h0 := arctic_denom_pos (arctic_iter_mem hs k); rw [arctic_iter_fst2 hk] at h0; linarith
private theorem mul_sign_nonpos_iff {c t u : ℝ} (ht : 0 < t) : c * (u / t) ≤ 0 ↔ c * u ≤ 0 := by
  rw [← mul_div_assoc, div_nonpos_iff]
  exact ⟨fun h ↦ h.elim (fun h ↦ by linarith) And.left, fun h ↦ .inr ⟨h, le_of_lt ht⟩⟩

private theorem arctic_trajectory_equiv_signed {s : (Fin 3 → ℝ) × ℝ}
    (hs : s ∈ singleMaleGonosomalSimplex 3) (c : ℝ) :
    [c * (6 * s.1 0 - (6 * s.1 1 + 12 * s.1 2)) ≤ 0,
     ∀ k : ℕ, 1 ≤ k → c * (((normArcticOp)^[k] s).1 0 - 3 * ((normArcticOp)^[k] s).1 1) ≤ 0,
     ∀ k : ℕ, 2 ≤ k → c * (7 / 60 - ((normArcticOp)^[k] s).1 1) ≤ 0,
     ∀ k : ℕ, 2 ≤ k → c * ((7 / 24 - (1 / 2) * ((normArcticOp)^[k] s).1 0) -
       ((normArcticOp)^[k] s).1 1) ≤ 0].TFAE := by
  have h1 : c * (((normArcticOp)^[1] s).1 0 - 3 * ((normArcticOp)^[1] s).1 1) ≤ 0 ↔
      c * (6 * s.1 0 - (6 * s.1 1 + 12 * s.1 2)) ≤ 0 := by
    have hD := arctic_denom_pos hs; have ⟨s0, s1⟩ := normArcticOp_steps hs
    rw [show ((normArcticOp)^[1] s).1 0 - 3 * ((normArcticOp)^[1] s).1 1 =
      (6 * s.1 0 - (6 * s.1 1 + 12 * s.1 2)) / (12 * (s.1 0 + s.1 1 + s.1 2)) by
        change (normArcticOp s).1 0 - 3 * (normArcticOp s).1 1 = _
        rw [s0, s1, eq_div_iff (ne_of_gt hD), sub_mul, div_mul_cancel₀ _ (ne_of_gt hD), mul_assoc,
          div_mul_cancel₀ _ (ne_of_gt hD)]; ring, mul_sign_nonpos_iff hD]
  have hstep : ∀ {k : ℕ} (hk : 1 ≤ k),
      (c * (((normArcticOp)^[k + 1] s).1 0 - 3 * ((normArcticOp)^[k + 1] s).1 1) ≤ 0 ↔
        c * (((normArcticOp)^[k] s).1 0 - 3 * ((normArcticOp)^[k] s).1 1) ≤ 0) ∧
      (c * (7 / 60 - ((normArcticOp)^[k + 1] s).1 1) ≤ 0 ↔
        c * (((normArcticOp)^[k] s).1 0 - 3 * ((normArcticOp)^[k] s).1 1) ≤ 0) ∧
      (c * ((7 / 24 - (1 / 2) * ((normArcticOp)^[k + 1] s).1 0) -
          ((normArcticOp)^[k + 1] s).1 1) ≤ 0 ↔
        c * (((normArcticOp)^[k] s).1 0 - 3 * ((normArcticOp)^[k] s).1 1) ≤ 0) := by
    intro k hk; have hD := arctic_denom_k_pos hs hk; have hD_ne := ne_of_gt hD
    have ⟨s0, s1⟩ := normArcticOp_steps_eq (arctic_iter_mem hs k) (arctic_iter_fst2 hk)
    rw [← Function.iterate_succ_apply' normArcticOp k s] at s0 s1
    set a := ((normArcticOp)^[k] s).1 0; set b := ((normArcticOp)^[k] s).1 1
    set D := 12 * (a + 2 * b)
    have hm : ∀ m x : ℝ, (x / D) * (m * D) = m * x := fun m x ↦ by
      rw [mul_comm m, ← mul_assoc, div_mul_cancel₀ _ hD_ne, mul_comm]
    refine ⟨?_, ?_, ?_⟩
    · rw [show ((normArcticOp)^[k + 1] s).1 0 - 3 * ((normArcticOp)^[k + 1] s).1 1 =
        (6 * (a - 3 * b)) / D by rw [s0, s1, eq_div_iff hD_ne, sub_mul, div_mul_cancel₀ _ hD_ne,
          mul_assoc, div_mul_cancel₀ _ hD_ne]; ring, mul_sign_nonpos_iff hD]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · rw [show 7 / 60 - ((normArcticOp)^[k + 1] s).1 1 = (7 * (a - 3 * b)) / (5 * D) by
        rw [s1, eq_div_iff (by positivity), sub_mul, hm 5]; ring,
        mul_sign_nonpos_iff (by positivity)]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · rw [show (7 / 24 - (1 / 2) * ((normArcticOp)^[k + 1] s).1 0) -
          ((normArcticOp)^[k + 1] s).1 1 = (a - 3 * b) / (2 * D) by
        rw [s0, s1, eq_div_iff (by positivity), sub_mul, sub_mul, mul_assoc (1 / 2 : ℝ), hm 2,
          hm 2]; ring, mul_sign_nonpos_iff (by positivity)]
  have hshift : ∀ {P Q : ℕ → Prop}, (∀ k, 1 ≤ k → (Q (k + 1) ↔ P k)) →
      ((∀ k, 1 ≤ k → P k) ↔ (∀ k, 2 ≤ k → Q k)) := fun h ↦
    ⟨fun hall m hm ↦ by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [show 2 + r = (1 + r) + 1 by omega]; exact (h (1 + r) (by omega)).mpr (hall _ (by omega)),
     fun hall k hk ↦ (h k hk).mp (hall (k + 1) (by omega))⟩
  tfae_have 1 ↔ 2 := ⟨fun h0 k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction m with
    | zero => exact h1.mpr h0
    | succ m ih => rw [Nat.add_succ]; exact (hstep (by omega)).1.mpr (ih (by omega)),
    fun hall ↦ h1.mp (hall 1 le_rfl)⟩
  tfae_have 2 ↔ 3 := hshift fun _ hk ↦ (hstep hk).2.1
  tfae_have 2 ↔ 4 := hshift fun _ hk ↦ (hstep hk).2.2; tfae_finish

/-- **Proposition 4.12** (`\label{prop:equiv}`, `≤` direction): Four-way equivalence of
invariant trajectory inequalities for `normArcticOp` starting from `s ∈ S^{3,1}`. -/
theorem arctic_trajectory_equiv_le {s : (Fin 3 → ℝ) × ℝ}
    (hs : s ∈ singleMaleGonosomalSimplex 3) :
    [6 * s.1 0 ≤ 6 * s.1 1 + 12 * s.1 2,
     ∀ k : ℕ, 1 ≤ k → ((normArcticOp)^[k] s).1 0 ≤ 3 * ((normArcticOp)^[k] s).1 1,
     ∀ k : ℕ, 2 ≤ k → 7 / 60 ≤ ((normArcticOp)^[k] s).1 1,
     ∀ k : ℕ, 2 ≤ k →
       7 / 24 - (1 / 2) * ((normArcticOp)^[k] s).1 0 ≤ ((normArcticOp)^[k] s).1 1].TFAE := by
  simpa [one_mul, sub_nonpos] using arctic_trajectory_equiv_signed hs 1

/-- **Proposition 4.12** (`\label{prop:equiv}`, `≥` direction): Symmetric four-way equivalence of
invariant trajectory inequalities for `normArcticOp` starting from `s ∈ S^{3,1}`. -/
theorem arctic_trajectory_equiv_ge {s : (Fin 3 → ℝ) × ℝ}
    (hs : s ∈ singleMaleGonosomalSimplex 3) :
    [6 * s.1 1 + 12 * s.1 2 ≤ 6 * s.1 0,
     ∀ k : ℕ, 1 ≤ k → 3 * ((normArcticOp)^[k] s).1 1 ≤ ((normArcticOp)^[k] s).1 0,
     ∀ k : ℕ, 2 ≤ k → ((normArcticOp)^[k] s).1 1 ≤ 7 / 60,
     ∀ k : ℕ, 2 ≤ k →
       ((normArcticOp)^[k] s).1 1 ≤ 7 / 24 - (1 / 2) * ((normArcticOp)^[k] s).1 0].TFAE := by
  simpa [neg_mul, one_mul, neg_nonpos, sub_nonneg] using arctic_trajectory_equiv_signed hs (-1)

/-- **Remark 4.13**: If the three female genotype frequencies along an
Arctic lemming trajectory in `S^{3,1}` converge, then `u^{(k)}` converges to a non-zero limit. -/
theorem arctic_limit_u_ne_zero {s : (Fin 3 → ℝ) × ℝ}
    (hs : s ∈ singleMaleGonosomalSimplex 3) {L₁ L₂ L₃ : ℝ}
    (h₁ : Tendsto (fun k ↦ ((normArcticOp)^[k] s).1 0) atTop (nhds L₁))
    (h₂ : Tendsto (fun k ↦ ((normArcticOp)^[k] s).1 1) atTop (nhds L₂))
    (h₃ : Tendsto (fun k ↦ ((normArcticOp)^[k] s).1 2) atTop (nhds L₃)) :
    ∃ L_u : ℝ, L_u ≠ 0 ∧ Tendsto (fun k ↦ ((normArcticOp)^[k] s).2) atTop (nhds L_u) := by
  let L_u : ℝ := 1 - (L₁ + L₂ + L₃); have hmem := arctic_iter_mem hs
  have hu_tendsto : Tendsto (fun k ↦ ((normArcticOp)^[k] s).2) atTop (nhds L_u) := by
    have hu_eq : ∀ k, ((normArcticOp)^[k] s).2 = 1 - (((normArcticOp)^[k] s).1 0 +
        ((normArcticOp)^[k] s).1 1 + ((normArcticOp)^[k] s).1 2) := fun k ↦ by
      have h := (mem_singleMaleGonosomalSimplex_iff.mp (hmem k)).2.2.2
      simp only [Fin.sum_univ_three] at h; linarith
    simp_rw [hu_eq]; exact tendsto_const_nhds.sub ((h₁.add h₂).add h₃)
  refine ⟨L_u, fun hLu0 ↦ ?_, hu_tendsto⟩
  have hL : 0 ≤ L₁ ∧ 0 ≤ L₂ ∧ 0 ≤ L₃ :=
    ⟨ge_of_tendsto' h₁ fun k ↦ (mem_singleMaleGonosomalSimplex_iff.mp (hmem k)).1 0,
     ge_of_tendsto' h₂ fun k ↦ (mem_singleMaleGonosomalSimplex_iff.mp (hmem k)).1 1,
     ge_of_tendsto' h₃ fun k ↦ (mem_singleMaleGonosomalSimplex_iff.mp (hmem k)).1 2⟩
  have hrel : ∀ k, ((normArcticOp)^[k + 1] s).2 * (12 * (((normArcticOp)^[k] s).1 0 +
      ((normArcticOp)^[k] s).1 1 + ((normArcticOp)^[k] s).1 2)) = 6 * ((normArcticOp)^[k] s).1 0 +
      3 * ((normArcticOp)^[k] s).1 1 + 4 * ((normArcticOp)^[k] s).1 2 := fun k ↦ by
    have hu_ne := ne_of_gt (mem_singleMaleGonosomalSimplex_iff.mp (hmem k)).2.1
    have hsum_ne : ((normArcticOp)^[k] s).1 0 + ((normArcticOp)^[k] s).1 1 +
        ((normArcticOp)^[k] s).1 2 ≠ 0 := by linarith [arctic_denom_pos (hmem k)]
    rw [Function.iterate_succ_apply', normArcticOp_snd]; field_simp [hu_ne, hsum_ne]
  have hlim_lhs := ((tendsto_add_atTop_iff_nat 1).mpr hu_tendsto).mul
    (((h₁.add h₂).add h₃).const_mul 12)
  simp_rw [hrel] at hlim_lhs
  have heq := tendsto_nhds_unique hlim_lhs
    (((h₁.const_mul 6).add (h₂.const_mul 3)).add (h₃.const_mul 4))
  rw [hLu0, zero_mul] at heq; dsimp only [L_u] at hLu0; linarith

/-- **Theorem 4.14**: Global convergence of trajectories of `normArcticOp` on `S^{3,1}`:
trajectories with `x₂^{(0)} = x₃^{(0)} = 0` converge to `(1/2, 0, 0, 1/2)`, and all other
trajectories in `S^{3,1}` converge to `(7/20, 7/60, 7/60, 5/12)`. -/
theorem arctic_tendsto {s : (Fin 3 → ℝ) × ℝ} (hs : s ∈ singleMaleGonosomalSimplex 3) :
    Tendsto (fun k ↦ (normArcticOp)^[k] s) atTop
      (nhds (if s.1 1 = 0 ∧ s.1 2 = 0 then (![1 / 2, 0, 0], 1 / 2)
            else (![7 / 20, 7 / 60, 7 / 60], 5 / 12))) := by
  have hs' := mem_singleMaleGonosomalSimplex_iff.mp hs
  split_ifs with hzero
  · have hx0_ne : s.1 0 ≠ 0 := by
      have h : 0 < s.1 0 + s.1 1 + s.1 2 := by simpa [Fin.sum_univ_three, add_assoc] using hs'.2.2.1
      linarith [hzero.1, hzero.2]
    have hu0_ne := ne_of_gt hs'.2.1
    have hstep1 : normArcticOp s = (![1 / 2, 0, 0], 1 / 2) := Prod.ext (funext fun i ↦ by
      fin_cases i <;> simp [normArcticOp, hzero.1, hzero.2]; field_simp [hx0_ne, hu0_ne]; norm_num)
      (by simp only [normArcticOp, hzero.1, hzero.2, mul_zero, add_zero]
          field_simp [hx0_ne, hu0_ne]; norm_num)
    have hfix : Function.IsFixedPt normArcticOp (![1 / 2, 0, 0], 1 / 2) :=
      (normArcticOp_fixedPoints_simplex (hstep1 ▸ normArcticOp_mapsTo_simplex hs)).mpr (.inl rfl)
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun k hk ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction m with
    | zero => simpa using hstep1
    | succ m ih => rw [Nat.add_succ, Function.iterate_succ_apply', ih (by omega)]; exact hfix
  · let x : ℕ → Fin 3 → ℝ := fun k ↦ ((normArcticOp)^[k] s).1
    have hcomb_pos : 0 < 3 * s.1 1 + 4 * s.1 2 := by
      by_cases h1 : s.1 1 = 0
      · linarith [lt_of_le_of_ne (hs'.1 2) (Ne.symm fun h2 ↦ hzero ⟨h1, h2⟩)]
      · linarith [lt_of_le_of_ne (hs'.1 1) (Ne.symm h1), hs'.1 2]
    have hx2_pos : ∀ k, 1 ≤ k → 0 < x k 1 := fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction m with
      | zero =>
        change 0 < (normArcticOp s).1 1
        rw [(normArcticOp_steps hs).2]; exact div_pos hcomb_pos (arctic_denom_pos hs)
      | succ m ih =>
        rw [Nat.add_succ]; change 0 < ((normArcticOp)^[(1 + m) + 1] s).1 1
        rw [Function.iterate_succ_apply',
          (normArcticOp_steps_eq (arctic_iter_mem hs _) (arctic_iter_fst2 (by omega))).2]
        exact div_pos (mul_pos (by norm_num) (ih (by omega))) (arctic_denom_k_pos hs (by omega))
    have hdiff : ∀ {k}, 1 ≤ k → x (k + 1) 1 - x k 1 =
        (24 * x k 1 * ((7 / 24 - (1 / 2) * x k 0) - x k 1)) / (12 * (x k 0 + 2 * x k 1)) :=
      fun {k} hk ↦ by
        have hD_ne := ne_of_gt (arctic_denom_k_pos hs hk)
        change ((normArcticOp)^[k + 1] s).1 1 - x k 1 = _
        rw [Function.iterate_succ_apply',
          (normArcticOp_steps_eq (arctic_iter_mem hs k) (arctic_iter_fst2 hk)).2,
          eq_div_iff hD_ne, sub_mul, div_mul_cancel₀ _ hD_ne]; ring
    have hex_L2 : ∃ L₂ : ℝ, 0 < L₂ ∧ Tendsto (fun k ↦ x k 1) atTop (nhds L₂) := by
      rcases le_total (6 * s.1 0) (6 * s.1 1 + 12 * s.1 2) with hle | hge
      · have hlow := ((arctic_trajectory_equiv_le hs).out 1 3).mp hle
        have hiv := ((arctic_trajectory_equiv_le hs).out 1 4).mp hle
        refine ⟨⨅ m : ℕ, x (m + 2) 1, by linarith [le_ciInf fun m ↦ hlow (m + 2) (by omega)],
          (tendsto_add_atTop_iff_nat 2).mp (tendsto_atTop_ciInf (antitone_nat_of_succ_le fun m ↦ by
            have hd := hdiff (k := m + 2) (by omega); rw [Nat.add_right_comm]
            have := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
              (mul_nonneg (by norm_num : (0 : ℝ) ≤ 24) (le_of_lt (hx2_pos (m + 2) (by omega))))
              (sub_nonpos.mpr (hiv (m + 2) (by omega))))
              (le_of_lt (arctic_denom_k_pos hs (k := m + 2) (by omega))); linarith)
            ⟨7 / 60, by rintro _ ⟨m, rfl⟩; exact hlow (m + 2) (by omega)⟩)⟩
      · have hhigh := ((arctic_trajectory_equiv_ge hs).out 1 3).mp hge
        have hiv := ((arctic_trajectory_equiv_ge hs).out 1 4).mp hge
        have hbdd : BddAbove (Set.range fun m : ℕ ↦ x (m + 2) 1) :=
          ⟨7 / 60, by rintro _ ⟨m, rfl⟩; exact hhigh (m + 2) (by omega)⟩
        exact ⟨⨆ m : ℕ, x (m + 2) 1, lt_of_lt_of_le (hx2_pos 2 (by omega)) (le_ciSup hbdd 0),
          (tendsto_add_atTop_iff_nat 2).mp (tendsto_atTop_ciSup (monotone_nat_of_le_succ fun m ↦ by
            have hd := hdiff (k := m + 2) (by omega); rw [Nat.add_right_comm]
            have := div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 24)
              (le_of_lt (hx2_pos (m + 2) (by omega)))) (sub_nonneg.mpr (hiv (m + 2) (by omega))))
              (le_of_lt (arctic_denom_k_pos hs (k := m + 2) (by omega))); linarith) hbdd)⟩
    obtain ⟨L₂, hL2_pos, h2⟩ := hex_L2; have hL2_ne := ne_of_gt hL2_pos
    have h21 := (tendsto_add_atTop_iff_nat 1).mpr h2
    have h3 : Tendsto (fun k ↦ x k 2) atTop (nhds L₂) := (tendsto_add_atTop_iff_nat 1).mp (by
      rwa [show (fun k ↦ x (k + 1) 2) = fun k ↦ x (k + 1) 1 from
        funext fun k ↦ arctic_iter_fst2 (by omega)])
    let L₁ : ℝ := 7 / 12 - 2 * L₂
    have h1 : Tendsto (fun k ↦ x k 0) atTop (nhds L₁) := by
      refine (tendsto_add_atTop_iff_nat 1).mp ?_
      have hform : ∀ m, x (m + 1) 0 = (7 * x (m + 1) 1) / (12 * x (m + 2) 1) - 2 * x (m + 1) 1 :=
        fun m ↦ by
          have hk : 1 ≤ m + 1 := by omega
          have hs' := (normArcticOp_steps_eq (arctic_iter_mem hs _) (arctic_iter_fst2 hk)).2
          rw [← Function.iterate_succ_apply' normArcticOp (m + 1) s] at hs'
          set a := x (m + 1) 0; set b := x (m + 1) 1
          rw [eq_sub_iff_add_eq, eq_div_iff (mul_ne_zero (by norm_num) (ne_of_gt (hx2_pos _ (by
            omega)))), show x (m + 2) 1 = 7 * b / (12 * (a + 2 * b)) from hs',
            show (a + 2 * b) * (12 * (7 * b / (12 * (a + 2 * b)))) =
              (7 * b / (12 * (a + 2 * b))) * (12 * (a + 2 * b)) by ring,
            div_mul_cancel₀ _ (ne_of_gt (arctic_denom_k_pos hs hk))]
      simp_rw [hform]
      have hlim := ((h21.const_mul 7).div (((tendsto_add_atTop_iff_nat 2).mpr h2).const_mul 12)
        (mul_ne_zero (by norm_num) hL2_ne)).sub (h21.const_mul 2)
      rwa [show (7 * L₂) / (12 * L₂) - 2 * L₂ = L₁ by dsimp only [L₁]; field_simp [hL2_ne]] at hlim
    obtain ⟨L_u, hLu_ne, hu⟩ := arctic_limit_u_ne_zero hs h1 h2 h3
    let z_inf : (Fin 3 → ℝ) × ℝ := (![L₁, L₂, L₂], L_u)
    have hz_t : Tendsto (fun k ↦ (normArcticOp)^[k] s) atTop (nhds z_inf) :=
      Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun i ↦ by fin_cases i <;> simpa [z_inf]) hu
    have hz_mem : z_inf ∈ singleMaleGonosomalSimplex 3 := by
      have hL1_nn := ge_of_tendsto' h1 fun k ↦
        (mem_singleMaleGonosomalSimplex_iff.mp (arctic_iter_mem hs k)).1 0
      have hLu_nn := ge_of_tendsto' hu fun k ↦
        le_of_lt (mem_singleMaleGonosomalSimplex_iff.mp (arctic_iter_mem hs k)).2.1
      have hsum_eq : L₁ + L₂ + L₂ + L_u = 1 := tendsto_nhds_unique (by
        have hlim := ((h1.add h2).add h3).add hu
        rwa [show (fun k ↦ x k 0 + x k 1 + x k 2 + ((normArcticOp)^[k] s).2) = fun _ ↦ (1 : ℝ) from
          funext fun k ↦ by
            have hk := (mem_singleMaleGonosomalSimplex_iff.mp (arctic_iter_mem hs k)).2.2.2
            simp only [Fin.sum_univ_three] at hk; linarith] at hlim) tendsto_const_nhds
      exact mem_singleMaleGonosomalSimplex_iff.mpr
        ⟨fun i ↦ by fin_cases i <;> simp [z_inf, hL1_nn, le_of_lt hL2_pos],
         lt_of_le_of_ne hLu_nn (Ne.symm hLu_ne), by simp [z_inf, Fin.sum_univ_three]; linarith,
         by simp [z_inf, Fin.sum_univ_three]; linarith⟩
    have hcont : ContinuousAt normArcticOp z_inf := by
      have hm := mem_singleMaleGonosomalSimplex_iff.mp hz_mem
      have hD_ne : 12 * z_inf.2 * (z_inf.1 0 + z_inf.1 1 + z_inf.1 2) ≠ 0 := by
        have h1' := hm.2.1; have h2' : 0 < z_inf.1 0 + z_inf.1 1 + z_inf.1 2 := by
          simpa [Fin.sum_univ_three, add_assoc] using hm.2.2.1
        positivity
      exact ContinuousAt.prodMk (continuousAt_pi.mpr fun i ↦ by
        fin_cases i <;> dsimp only [normArcticOp] <;> fun_prop (disch := exact hD_ne))
        (by fun_prop (disch := exact hD_ne))
    have hz_fix : Function.IsFixedPt normArcticOp z_inf := tendsto_nhds_unique (hcont.tendsto.comp
      hz_t) (by simpa [Function.comp_def, Function.iterate_succ_apply'] using
        (tendsto_add_atTop_iff_nat 1).mpr hz_t)
    rcases (normArcticOp_fixedPoints_simplex hz_mem).mp hz_fix with heq | heq
    · exfalso; have := congr_fun (congr_arg Prod.fst heq) 1; simp [z_inf] at this; linarith
    · rwa [heq] at hz_t
end ArcticLemming
end Papers.arxiv_2502_06299
