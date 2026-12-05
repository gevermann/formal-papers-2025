module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ladra, Andrés Pérez-Rodríguez, "A
   Frattini theory for evolution algebras", arXiv:2507.01935, https://arxiv.org/abs/2507.01935v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01935.SupersolvableNilradical
public import Papers.arxiv_2507_01935.AlmostAbelian

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Worked Examples from Section 4: Frattini Ideal and Supersolvable Nilradical

Formalization of the two Section 4 worked examples from Manuel Ladra and Andrés Pérez-Rodríguez,
*A Frattini theory for evolution algebras*, `arXiv:2507.01935v1`, over an arbitrary field `K`
(hence a fortiori under the paper's standing hypothesis `char K ≠ 2`). All results are proved under
standard Lean axioms.

## Main declarations

- **5-dimensional `snil(E)²` not an ideal example (L534–536)**:
  `exSnilSqNotIdealMatrix`, `exSnilSqNotIdealMatrix_def`, `exSnilSqNotIdealMatrix_apply`,
  `exSnilSqNotIdeal_props`.
- **3-dimensional converse-of-`th:phi-free1` example (L579–611)**:
  `exConversePhiFreeMatrix`, `exConversePhiFreeMatrix_def`, `exConversePhiFreeMatrix_apply`,
  `exConversePhiFree_props`.

## Source correspondence

- `frattini_evolution.tex`:
  - Example L534–536: `exSnilSqNotIdealMatrix`, `exSnilSqNotIdeal_props`.
  - Example L579–611: `exConversePhiFreeMatrix`, `exConversePhiFree_props`.

## Formalization Notes

None in these examples.
-/

public section

namespace Papers.arxiv_2507_01935

open EvolutionAlgebra NonAssocAlgebra

/-! ### 0. Shared coordinate and step-generator helpers on `OfMatrix` -/

section OfMatrixHelpers

variable {n : ℕ} {K : Type*} [Field K]

private lemma ofMatrix_eq_sum_stdBasis (ω : Matrix (Fin n) (Fin n) K) (x : OfMatrix ω) :
    x = ∑ i : Fin n, x i • stdBasis ω i := by
  funext j
  rw [ofMatrix_sum_apply, Finset.sum_eq_single j]
  · simp [ofMatrix_smul_apply, stdBasis_apply]
  · intro i _ hij; simp [ofMatrix_smul_apply, stdBasis_apply, hij.symm]
  · intro h; exact (h (Finset.mem_univ j)).elim

private lemma stdBasis_repr_apply (ω : Matrix (Fin n) (Fin n) K) (x : OfMatrix ω) (i : Fin n) :
    (stdBasis ω).repr x i = x i := by
  conv_lhs => rw [ofMatrix_eq_sum_stdBasis ω x]
  simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
    mul_one, Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hbi; simp [Ne.symm hbi]
  · intro h; exact (h (Finset.mem_univ i)).elim

private lemma mem_support_stdBasis_iff (ω : Matrix (Fin n) (Fin n) K) (x : OfMatrix ω)
    (i : Fin n) : i ∈ support (stdBasis ω) x ↔ x i ≠ 0 := by
  rw [mem_support_iff, stdBasis_repr_apply]

private lemma mul_stdBasis_eq_smul_sq (ω : Matrix (Fin n) (Fin n) K) (x : OfMatrix ω)
    (i : Fin n) : x * stdBasis ω i = x i • (stdBasis ω i * stdBasis ω i) := by
  simpa [stdBasis_repr_apply] using
    (isNaturalBasis_stdBasis ω).mul_basis_eq_smul_mul_self x i

private lemma isTwoSidedIdealSubmodule_of_mul_stdBasis (ω : Matrix (Fin n) (Fin n) K)
    {S : Submodule K (OfMatrix ω)} (h : ∀ x ∈ S, ∀ i : Fin n, x * stdBasis ω i ∈ S) :
    IsTwoSidedIdealSubmodule K S := by
  refine ((isNaturalBasis_stdBasis ω).isTwoSidedIdealSubmodule_iff_isRightIdealSubmodule).mpr ?_
  intro x hx a
  rw [ofMatrix_eq_sum_stdBasis ω a, Finset.mul_sum]
  exact S.sum_mem fun i _ ↦ by rw [mul_smul_comm]; exact S.smul_mem (a i) (h x hx i)

private lemma mul_self_mem_of_stepGen (ω : Matrix (Fin n) (Fin n) K)
    {M : Ideal K (OfMatrix ω)} {w : OfMatrix ω}
    (hw : IsStepGenerator (stdBasis ω) M w) {i : Fin n} (hwi : w i ≠ 0) :
    ∃ c : K, ∃ m ∈ M, stdBasis ω i * stdBasis ω i = c • w + m := by
  have hmem : w * stdBasis ω i ∈ (K ∙ w) ⊔ M.toSubmodule :=
    ((isStepGenerator_iff (stdBasis ω) M w).mp hw).2.2.2.2 w
      (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton w))) (stdBasis ω i)
  rw [mul_stdBasis_eq_smul_sq] at hmem
  have hsq : stdBasis ω i * stdBasis ω i ∈ (K ∙ w) ⊔ M.toSubmodule := by
    simpa [inv_smul_smul₀ hwi] using ((K ∙ w) ⊔ M.toSubmodule).smul_mem (w i)⁻¹ hmem
  rcases Submodule.mem_sup.mp hsq with ⟨z, hz, m, hm, hzm⟩
  rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
  exact ⟨c, m, hm, hzm.symm⟩

private lemma mul_self_mem_of_stepGen_bot (ω : Matrix (Fin n) (Fin n) K)
    {w : OfMatrix ω} (hw : IsStepGenerator (stdBasis ω) ⊥ w) {i : Fin n} (hwi : w i ≠ 0) :
    ∃ c : K, stdBasis ω i * stdBasis ω i = c • w := by
  obtain ⟨c, m, hm, heq⟩ := mul_self_mem_of_stepGen ω hw hwi
  rw [NonAssocAlgebra.Ideal.mem_bot] at hm
  exact ⟨c, by rwa [hm, add_zero] at heq⟩

private lemma supersolvableStep_eq_self_of_submoduleSupport_eq_univ
    (ω : Matrix (Fin n) (Fin n) K) (M : Ideal K (OfMatrix ω))
    (hsupp : submoduleSupport (stdBasis ω) M.toSubmodule = Finset.univ) :
    supersolvableStep (stdBasis ω) M = M := by
  rw [supersolvableStep_def]
  refine le_antisymm (sup_le le_rfl (sSup_le ?_)) le_sup_left
  rintro _ ⟨w, hw, rfl⟩; exfalso
  have hw0 : w ≠ 0 := fun h0 ↦ ((isStepGenerator_iff (stdBasis ω) M w).mp hw).1 (h0 ▸ M.zero_mem)
  obtain ⟨i, hi⟩ := (support_nonempty_iff (b := stdBasis ω)).mpr hw0
  have hdisj := hw.disjoint_support; rw [hsupp] at hdisj
  exact Finset.disjoint_left.mp hdisj hi (Finset.mem_univ i)

private lemma mem_span_of_mul_self_eq_smul {ω : Matrix (Fin n) (Fin n) K}
    {w v : OfMatrix ω} {c : K} (h : v = c • w) {i : Fin n} (hvi : v i ≠ 0) :
    ∃ d : K, w = d • v ∧ d ≠ 0 := by
  have hc : c ≠ 0 := fun h0 ↦ by rw [h0, zero_smul] at h; exact hvi (by rw [h]; rfl)
  exact ⟨c⁻¹, by rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul], inv_ne_zero hc⟩

end OfMatrixHelpers

/-! ### 1. Example L534 (`frattini_evolution.tex:534-536`): `snil(E)²` need not be an ideal -/

section ExSnilSqNotIdeal

/-- Structure matrix of the 5-dimensional evolution algebra in Example L534
(`frattini_evolution.tex:534-536`): `e₀² = -e₁² = e₀ + e₁ + e₂`, `e₂² = 0`,
`e₃² = e₀ + e₁ + e₂ + e₃ + e₄`, `e₄² = -e₂ - e₃ - e₄`. -/
def exSnilSqNotIdealMatrix (K : Type*) [Ring K] : Matrix (Fin 5) (Fin 5) K :=
  Matrix.of ![
    ![ 1,  1,  1,  0,  0], ![-1, -1, -1,  0,  0], ![ 0,  0,  0,  0,  0],
    ![ 1,  1,  1,  1,  1], ![ 0,  0, -1, -1, -1]]

/-- Unfolding characterization of `exSnilSqNotIdealMatrix`. -/
theorem exSnilSqNotIdealMatrix_def (K : Type*) [Ring K] :
    exSnilSqNotIdealMatrix K = Matrix.of ![
      ![ 1,  1,  1,  0,  0], ![-1, -1, -1,  0,  0], ![ 0,  0,  0,  0,  0],
      ![ 1,  1,  1,  1,  1], ![ 0,  0, -1, -1, -1]] := by
  rfl

/-- Entrywise evaluation of `exSnilSqNotIdealMatrix`. -/
@[simp, grind =] theorem exSnilSqNotIdealMatrix_apply (K : Type*) [Ring K] (i j : Fin 5) :
    exSnilSqNotIdealMatrix K i j = ![
      ![ 1,  1,  1,  0,  0], ![-1, -1, -1,  0,  0], ![ 0,  0,  0,  0,  0],
      ![ 1,  1,  1,  1,  1], ![ 0,  0, -1, -1, -1]] i j := by
  rfl

variable {K : Type*} [Field K]

local notation "eS" => stdBasis (exSnilSqNotIdealMatrix K)

private lemma exSnilSq_mul_apply (x y : OfMatrix (exSnilSqNotIdealMatrix K)) (j : Fin 5) :
    (x * y) j =
      exSnilSqNotIdealMatrix K 0 j * (x 0 * y 0) + exSnilSqNotIdealMatrix K 1 j * (x 1 * y 1) +
      exSnilSqNotIdealMatrix K 2 j * (x 2 * y 2) + exSnilSqNotIdealMatrix K 3 j * (x 3 * y 3) +
      exSnilSqNotIdealMatrix K 4 j * (x 4 * y 4) := by
  rw [ofMatrix_mul_apply, Fin.sum_univ_five]

private lemma exSnilSq_mem_N1_iff (x : OfMatrix (exSnilSqNotIdealMatrix K)) :
    x ∈ Submodule.span K ({eS 0 + eS 1, eS 2} : Set (OfMatrix (exSnilSqNotIdealMatrix K))) ↔
      x 0 = x 1 ∧ x 3 = 0 ∧ x 4 = 0 := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy => rcases hy with rfl | rfl <;> simp [ofMatrix_add_apply, stdBasis_apply]
    | zero => simp [ofMatrix_zero_apply]
    | add _ _ _ _ hy hz =>
      simp only [ofMatrix_add_apply]
      exact ⟨by rw [hy.1, hz.1], by rw [hy.2.1, hz.2.1, add_zero], by rw [hy.2.2, hz.2.2, add_zero]⟩
    | smul _ _ _ hy =>
      simp only [ofMatrix_smul_apply]
      exact ⟨by rw [hy.1], by rw [hy.2.1, mul_zero], by rw [hy.2.2, mul_zero]⟩
  · rintro ⟨h01, h3, h4⟩
    have hx : x = x 0 • (eS 0 + eS 1) + x 2 • eS 2 := by
      funext i; fin_cases i <;>
        simp [ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply, h01, h3, h4]
    rw [hx]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

private lemma exSnilSq_mem_N2_iff (x : OfMatrix (exSnilSqNotIdealMatrix K)) :
    x ∈ Submodule.span K ({eS 0 + eS 1, eS 2, eS 3 + eS 4} :
        Set (OfMatrix (exSnilSqNotIdealMatrix K))) ↔
      x 0 = x 1 ∧ x 3 = x 4 := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy => rcases hy with rfl | rfl | rfl <;> simp [ofMatrix_add_apply, stdBasis_apply]
    | zero => simp [ofMatrix_zero_apply]
    | add _ _ _ _ hy hz => simp only [ofMatrix_add_apply]; exact ⟨by rw [hy.1, hz.1], by rw [hy.2,
      hz.2]⟩
    | smul _ _ _ hy => simp only [ofMatrix_smul_apply]; exact ⟨by rw [hy.1], by rw [hy.2]⟩
  · rintro ⟨h01, h34⟩
    have hx : x = x 0 • (eS 0 + eS 1) + x 2 • eS 2 + x 3 • (eS 3 + eS 4) := by
      funext i; fin_cases i <;>
        simp [ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply, h01, h34]
    rw [hx]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
        (Set.mem_insert _ _)))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))

private lemma exSnilSq_series_one :
    (supersolvableSeries eS 1).toSubmodule =
      Submodule.span K ({eS 0 + eS 1, eS 2} : Set (OfMatrix (exSnilSqNotIdealMatrix K))) := by
  have hb := isNaturalBasis_stdBasis (exSnilSqNotIdealMatrix K)
  refine le_antisymm ?_ ?_
  · rw [supersolvableSeries_succ, supersolvableSeries_zero, supersolvableStep_def,
      Ideal.toSubmodule_sup, Ideal.toSubmodule_bot, bot_sup_eq, Ideal.toSubmodule_sSup]
    refine iSup₂_le fun _ ⟨w, hw, hEq⟩ ↦ ?_; subst hEq; intro x hx
    rw [exSnilSq_mem_N1_iff]
    have hw3 : w 3 = 0 := by
      by_contra h3
      obtain ⟨c, hc⟩ := mul_self_mem_of_stepGen_bot (exSnilSqNotIdealMatrix K) hw h3
      obtain ⟨d, hwd, hd0⟩ := mem_span_of_mul_self_eq_smul hc (i := 3) (by
        rw [stdBasis_mul_self]; simp)
      have hw4 : w 4 ≠ 0 := by rw [hwd, ofMatrix_smul_apply, stdBasis_mul_self]; simp [hd0]
      obtain ⟨c', hc'⟩ := mul_self_mem_of_stepGen_bot (exSnilSqNotIdealMatrix K) hw hw4
      have h0' := congrFun hc' 0; have h3' := congrFun hc' 3
      rw [hwd, ofMatrix_smul_apply, ofMatrix_smul_apply, stdBasis_mul_self,
        stdBasis_mul_self] at h0' h3'
      simp only [exSnilSqNotIdealMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val,
        mul_one] at h0' h3'
      exact one_ne_zero (neg_eq_zero.mp (h3'.trans h0'.symm))
    have hw4 : w 4 = 0 := by
      by_contra h4
      obtain ⟨c, hc⟩ := mul_self_mem_of_stepGen_bot (exSnilSqNotIdealMatrix K) hw h4
      obtain ⟨d, hwd, hd0⟩ := mem_span_of_mul_self_eq_smul hc (i := 3) (by
        rw [stdBasis_mul_self]; simp)
      exact (by rw [hwd, ofMatrix_smul_apply, stdBasis_mul_self]; simp [hd0] : w 3 ≠ 0) hw3
    have hx' := (mem_stepIdeal_iff eS hb ⊥ w hw).mp hx
    rw [Ideal.toSubmodule_bot, sup_bot_eq, mem_span_image_iff_support_subset] at hx'
    have hx_zero_of : ∀ i : Fin 5, w i = 0 → x i = 0 := fun i hwi ↦ by
      by_contra hxi
      exact (mem_support_stdBasis_iff (exSnilSqNotIdealMatrix K) w i).mp
        (hx'.1 ((mem_support_stdBasis_iff (exSnilSqNotIdealMatrix K) x i).mpr hxi)) hwi
    have hx3 := hx_zero_of 3 hw3; have hx4 := hx_zero_of 4 hw4
    refine ⟨?_, hx3, hx4⟩
    by_cases h01 : w 0 ≠ 0 ∨ w 1 ≠ 0
    · obtain ⟨c, hc⟩ : ∃ c : K, eS 0 * eS 0 = c • w := by
        rcases h01 with h0 | h1
        · exact mul_self_mem_of_stepGen_bot (exSnilSqNotIdealMatrix K) hw h0
        · obtain ⟨c, hc⟩ := mul_self_mem_of_stepGen_bot (exSnilSqNotIdealMatrix K) hw h1
          refine ⟨-c, funext fun j ↦ ?_⟩
          have h1j := congrFun hc j; rw [stdBasis_mul_self, ofMatrix_smul_apply] at h1j ⊢
          have hrow : exSnilSqNotIdealMatrix K 0 j = -exSnilSqNotIdealMatrix K 1 j := by
            fin_cases j <;> simp
          rw [hrow, h1j]; ring
      obtain ⟨d, hwd, hd0⟩ := mem_span_of_mul_self_eq_smul hc (i := 0) (by
        rw [stdBasis_mul_self]; simp)
      have hxw : (x * w) 0 = 0 := by rw [NonAssocAlgebra.Ideal.mem_bot.mp hx'.2]; rfl
      rw [exSnilSq_mul_apply, hx3, hx4, hwd] at hxw
      simp only [ofMatrix_smul_apply, stdBasis_mul_self, exSnilSqNotIdealMatrix_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
        add_zero, mul_one] at hxw
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hxw :
        d * (x 0 - x 1) = 0)).resolve_left hd0)
    · push Not at h01; rw [hx_zero_of 0 h01.1, hx_zero_of 1 h01.2]
  · rw [supersolvableSeries_succ, supersolvableSeries_zero]; refine Submodule.span_le.mpr ?_
    let v₀ : OfMatrix (exSnilSqNotIdealMatrix K) := eS 0 + eS 1 + eS 2
    have hv₀_gen : IsStepGenerator eS ⊥ v₀ := by
      refine isStepGenerator_bot hb ?_ ?_ ?_
      · intro h0; have := congrFun h0 0
        simp only [v₀, ofMatrix_add_apply, ofMatrix_zero_apply, stdBasis_apply] at this
        norm_num at this
      · funext j; rw [exSnilSq_mul_apply]
        fin_cases j <;> simp only [v₀, ofMatrix_add_apply, ofMatrix_zero_apply, stdBasis_apply,
          exSnilSqNotIdealMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] <;> norm_num
      · refine (hb.isTwoSidedIdealSubmodule_iff_isRightIdealSubmodule).mp
          (isTwoSidedIdealSubmodule_of_mul_stdBasis (exSnilSqNotIdealMatrix K) fun y hy i ↦ ?_)
        rcases Submodule.mem_span_singleton.mp hy with ⟨r, rfl⟩
        rw [smul_mul_assoc]; refine Submodule.smul_mem _ r ?_
        fin_cases i
        · exact Submodule.mem_span_singleton.mpr ⟨1, funext fun j ↦ by
            rw [mul_stdBasis_eq_smul_sq]; fin_cases j <;>
              simp [v₀, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply]⟩
        · exact Submodule.mem_span_singleton.mpr ⟨-1, funext fun j ↦ by
            rw [mul_stdBasis_eq_smul_sq]; fin_cases j <;>
              simp [v₀, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply]⟩
        all_goals
          exact Submodule.mem_span_singleton.mpr ⟨0, funext fun j ↦ by
            rw [mul_stdBasis_eq_smul_sq]; fin_cases j <;>
              simp [v₀, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply]⟩
    have hv₀_supp : ∀ i : Fin 5, i ∈ support eS v₀ ↔ i = 0 ∨ i = 1 ∨ i = 2 := fun i ↦ by
      rw [mem_support_stdBasis_iff]; fin_cases i <;> simp [v₀, ofMatrix_add_apply, stdBasis_apply]
    rintro _ (rfl | rfl)
    · refine stepIdeal_le_supersolvableStep eS ⊥ v₀ hv₀_gen
        ((mem_stepIdeal_iff eS hb ⊥ v₀ hv₀_gen).mpr ⟨Submodule.mem_sup_left
          ((mem_span_image_iff_support_subset eS _ _).mpr fun i hi ↦ ?_), ?_⟩)
      · rw [Finset.mem_coe, mem_support_stdBasis_iff] at hi; rw [Finset.mem_coe, hv₀_supp]
        fin_cases i <;> simp [ofMatrix_add_apply, stdBasis_apply] at hi ⊢
      · rw [NonAssocAlgebra.Ideal.mem_bot]; funext j; rw [exSnilSq_mul_apply]
        fin_cases j <;> simp only [v₀, ofMatrix_add_apply, ofMatrix_zero_apply, stdBasis_apply,
          exSnilSqNotIdealMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] <;> norm_num
    · refine stepIdeal_le_supersolvableStep eS ⊥ v₀ hv₀_gen
        ((mem_stepIdeal_iff eS hb ⊥ v₀ hv₀_gen).mpr ⟨Submodule.mem_sup_left
          ((mem_span_image_iff_support_subset eS _ _).mpr fun i hi ↦ ?_), ?_⟩)
      · rw [Finset.mem_coe, mem_support_stdBasis_iff] at hi; rw [Finset.mem_coe, hv₀_supp]
        fin_cases i <;> simp [stdBasis_apply] at hi ⊢
      · rw [NonAssocAlgebra.Ideal.mem_bot]; funext j; rw [exSnilSq_mul_apply]
        fin_cases j <;> simp only [v₀, ofMatrix_add_apply, ofMatrix_zero_apply, stdBasis_apply,
          exSnilSqNotIdealMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] <;> norm_num

/-- **Example L534 (`frattini_evolution.tex:534-536`)**: in the 5-dimensional evolution algebra
`OfMatrix (exSnilSqNotIdealMatrix K)`, `snil(E) = span{e₀ + e₁, e₂, e₃ + e₄}`, its square is
`snil(E)² = span{e₀ + e₁}`, and `snil(E)²` is not a two-sided ideal of `E`. -/
theorem exSnilSqNotIdeal_props :
    (supersolvableNilradical K (OfMatrix (exSnilSqNotIdealMatrix K))).toSubmodule =
      Submodule.span K ({eS 0 + eS 1, eS 2, eS 3 + eS 4} :
        Set (OfMatrix (exSnilSqNotIdealMatrix K))) ∧
    mulSubmodule K (supersolvableNilradical K (OfMatrix (exSnilSqNotIdealMatrix K))).toSubmodule
        (supersolvableNilradical K (OfMatrix (exSnilSqNotIdealMatrix K))).toSubmodule =
      Submodule.span K ({eS 0 + eS 1} : Set (OfMatrix (exSnilSqNotIdealMatrix K))) ∧
    ¬ IsTwoSidedIdealSubmodule K
        (mulSubmodule K
          (supersolvableNilradical K (OfMatrix (exSnilSqNotIdealMatrix K))).toSubmodule
          (supersolvableNilradical K (OfMatrix (exSnilSqNotIdealMatrix K))).toSubmodule) := by
  let : FiniteDimensional K (OfMatrix (exSnilSqNotIdealMatrix K)) :=
    finiteDimensional_ofMatrix (exSnilSqNotIdealMatrix K)
  have hb := isNaturalBasis_stdBasis (exSnilSqNotIdealMatrix K)
  let N1 := supersolvableSeries eS 1
  have hN1_iff : ∀ x : OfMatrix (exSnilSqNotIdealMatrix K),
      x ∈ N1 ↔ x 0 = x 1 ∧ x 3 = 0 ∧ x 4 = 0 := fun x ↦ by
    rw [← Ideal.mem_toSubmodule, exSnilSq_series_one, exSnilSq_mem_N1_iff]
  have hN1_supp : submoduleSupport eS N1.toSubmodule = {0, 1, 2} := by
    ext i; rw [mem_submoduleSupport_iff, exSnilSq_series_one]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨x, hx, hi⟩; rw [exSnilSq_mem_N1_iff] at hx; rw [mem_support_stdBasis_iff] at hi
      fin_cases i <;> simp_all
    · rintro (rfl | rfl | rfl)
      · exact ⟨eS 0 + eS 1, Submodule.subset_span (Set.mem_insert _ _), by
          rw [mem_support_stdBasis_iff]; simp [ofMatrix_add_apply, stdBasis_apply]⟩
      · exact ⟨eS 0 + eS 1, Submodule.subset_span (Set.mem_insert _ _), by
          rw [mem_support_stdBasis_iff]; simp [ofMatrix_add_apply, stdBasis_apply]⟩
      · exact ⟨eS 2, Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)), by
          rw [mem_support_stdBasis_iff]; simp [stdBasis_apply]⟩
  have hN2 : (supersolvableSeries eS 2).toSubmodule =
      Submodule.span K ({eS 0 + eS 1, eS 2, eS 3 + eS 4} :
        Set (OfMatrix (exSnilSqNotIdealMatrix K))) := by
    refine le_antisymm ?_ ?_
    · rw [show (2 : ℕ) = 1 + 1 by rfl, supersolvableSeries_succ, supersolvableStep_def,
        Ideal.toSubmodule_sup, Ideal.toSubmodule_sSup]
      refine sup_le ?_ (iSup₂_le fun _ ⟨w, hw, hEq⟩ ↦ ?_)
      · intro x hx; rw [exSnilSq_mem_N2_iff]
        have h := (hN1_iff x).mp hx; exact ⟨h.1, h.2.1.trans h.2.2.symm⟩
      · subst hEq; intro x hx; rw [exSnilSq_mem_N2_iff]
        have hw_lo : w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 := by
          have hdisj := hw.disjoint_support; rw [hN1_supp] at hdisj
          refine ⟨?_, ?_, ?_⟩ <;> {
            by_contra hnz
            exact Finset.disjoint_left.mp hdisj
              ((mem_support_stdBasis_iff (exSnilSqNotIdealMatrix K) w _).mpr hnz) (by simp) }
        have hx' := (mem_stepIdeal_iff eS hb N1 w hw).mp hx
        rcases Submodule.mem_sup.mp hx'.1 with ⟨y, hy, m, hm, rfl⟩
        rw [mem_span_image_iff_support_subset] at hy
        have hy_zero_of : ∀ i : Fin 5, w i = 0 → y i = 0 := fun i hwi ↦ by
          by_contra hyi
          exact (mem_support_stdBasis_iff (exSnilSqNotIdealMatrix K) w i).mp
            (hy ((mem_support_stdBasis_iff (exSnilSqNotIdealMatrix K) y i).mpr hyi)) hwi
        have hmN := (hN1_iff m).mp hm
        have hxw := (hN1_iff ((y + m) * w)).mp hx'.2
        have hw34 : w 3 ≠ 0 ∨ w 4 ≠ 0 := by
          by_contra hall; push Not at hall
          exact ((isStepGenerator_iff eS N1 w).mp hw).1
            ((hN1_iff w).mpr ⟨hw_lo.1.trans hw_lo.2.1.symm, hall.1, hall.2⟩)
        have h34_eq : w 3 = w 4 ∧ w 3 ≠ 0 := by
          rcases hw34 with hw3 | hw4
          · obtain ⟨c, m', hm', hc⟩ := mul_self_mem_of_stepGen (exSnilSqNotIdealMatrix K) hw hw3
            have hm'3 := ((hN1_iff m').mp hm').2
            have h3 := congrFun hc 3; have h4 := congrFun hc 4
            rw [stdBasis_mul_self, ofMatrix_add_apply, ofMatrix_smul_apply] at h3 h4
            simp only [exSnilSqNotIdealMatrix_apply, Matrix.cons_val, hm'3.1, hm'3.2,
              add_zero] at h3 h4
            have hc0 : c ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at h3; exact one_ne_zero h3
            exact ⟨mul_left_cancel₀ hc0 (h3.symm.trans h4), hw3⟩
          · obtain ⟨c, m', hm', hc⟩ := mul_self_mem_of_stepGen (exSnilSqNotIdealMatrix K) hw hw4
            have hm'3 := ((hN1_iff m').mp hm').2
            have h3 := congrFun hc 3; have h4 := congrFun hc 4
            rw [stdBasis_mul_self, ofMatrix_add_apply, ofMatrix_smul_apply] at h3 h4
            simp only [exSnilSqNotIdealMatrix_apply, Matrix.cons_val, hm'3.1, hm'3.2,
              add_zero] at h3 h4
            have hc0 : c ≠ 0 := fun h0 ↦ by
              rw [h0, zero_mul] at h4; exact one_ne_zero (neg_eq_zero.mp h4)
            have heq := mul_left_cancel₀ hc0 (h3.symm.trans h4)
            exact ⟨heq, heq ▸ hw4⟩
        have hmul3 := hxw.2.1; rw [exSnilSq_mul_apply] at hmul3
        simp only [exSnilSqNotIdealMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, zero_mul, add_zero, zero_add, one_mul, neg_mul,
          ofMatrix_add_apply, hmN.2.1, hmN.2.2, ← h34_eq.1] at hmul3
        have hy34 : y 3 = y 4 :=
          sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hmul3 :
            w 3 * (y 3 - y 4) = 0)).resolve_left h34_eq.2)
        exact ⟨by simp [ofMatrix_add_apply, hy_zero_of 0 hw_lo.1, hy_zero_of 1 hw_lo.2.1, hmN.1],
          by simp [ofMatrix_add_apply, hy34, hmN.2.1, hmN.2.2]⟩
    · refine Submodule.span_le.mpr ?_
      have hN1_le : N1 ≤ supersolvableSeries eS 2 := supersolvableSeries_mono eS (by omega)
      let w₁ : OfMatrix (exSnilSqNotIdealMatrix K) := eS 3 + eS 4
      have hw₁_gen : IsStepGenerator eS N1 w₁ := by
        rw [isStepGenerator_iff_disjoint]
        refine ⟨fun h ↦ by have := ((hN1_iff w₁).mp h).2.1; simp [w₁, ofMatrix_add_apply,
              stdBasis_apply] at this,
          (hN1_iff (w₁ * w₁)).mpr (by
            simp only [exSnilSq_mul_apply, w₁, ofMatrix_add_apply, stdBasis_apply,
              exSnilSqNotIdealMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]; norm_num),
          by rw [hN1_supp, Finset.disjoint_left]; intro i hi hmem
             rw [mem_support_stdBasis_iff] at hi
             fin_cases i <;> simp [w₁, ofMatrix_add_apply, stdBasis_apply] at hi hmem,
          isTwoSidedIdealSubmodule_of_mul_stdBasis (exSnilSqNotIdealMatrix K) fun z hz i ↦ by
            rcases Submodule.mem_sup.mp hz with ⟨u, hu, m, hm, rfl⟩
            rcases Submodule.mem_span_singleton.mp hu with ⟨r, rfl⟩
            rw [add_mul, smul_mul_assoc]
            refine Submodule.add_mem _ (Submodule.smul_mem _ r ?_)
              (Submodule.mem_sup_right (N1.mul_mem_right hm (eS i)))
            by_cases hi3 : i = 3
            · subst hi3
              exact Submodule.mem_sup.mpr ⟨w₁, Submodule.subset_span rfl, w₁ * eS 3 - w₁,
                (hN1_iff _).mpr (by
                  simp only [ofMatrix_sub_apply, exSnilSq_mul_apply, w₁, ofMatrix_add_apply,
                    stdBasis_apply, exSnilSqNotIdealMatrix_apply, Matrix.cons_val_zero,
                    Matrix.cons_val_one, Matrix.cons_val]; norm_num), add_sub_cancel _ _⟩
            · by_cases hi4 : i = 4
              · subst hi4
                exact Submodule.mem_sup.mpr ⟨(-1 : K) • w₁,
                  Submodule.smul_mem _ (-1) (Submodule.subset_span rfl), w₁ * eS 4 + w₁,
                  (hN1_iff _).mpr (by
                    simp only [ofMatrix_add_apply, exSnilSq_mul_apply, w₁, stdBasis_apply,
                      exSnilSqNotIdealMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                      Matrix.cons_val]; norm_num), by simp [neg_smul]⟩
              · have hzero : w₁ * eS i = 0 := by
                  rw [mul_stdBasis_eq_smul_sq,
                    show w₁ i = 0 by simp [w₁, ofMatrix_add_apply, stdBasis_apply, hi3, hi4],
                    zero_smul]
                rw [hzero]; exact Submodule.zero_mem _⟩
      rintro _ (rfl | rfl | rfl)
      · exact hN1_le ((hN1_iff _).mpr (by simp [ofMatrix_add_apply, stdBasis_apply]))
      · exact hN1_le ((hN1_iff _).mpr (by simp [stdBasis_apply]))
      · rw [show (2 : ℕ) = 1 + 1 by rfl, supersolvableSeries_succ]
        exact stepIdeal_le_supersolvableStep eS N1 w₁ hw₁_gen
          (mem_stepIdeal_self eS hb N1 w₁ hw₁_gen)
  have hsupp2 : submoduleSupport eS (supersolvableSeries eS 2).toSubmodule = Finset.univ := by
    ext i; simp only [Finset.mem_univ, iff_true, mem_submoduleSupport_iff]; rw [hN2]
    fin_cases i
    · exact ⟨eS 0 + eS 1, Submodule.subset_span (Set.mem_insert _ _), by
        rw [mem_support_stdBasis_iff]; simp [ofMatrix_add_apply, stdBasis_apply]⟩
    · exact ⟨eS 0 + eS 1, Submodule.subset_span (Set.mem_insert _ _), by
        rw [mem_support_stdBasis_iff]; simp [ofMatrix_add_apply, stdBasis_apply]⟩
    · exact ⟨eS 2, Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)), by
        rw [mem_support_stdBasis_iff]; simp [stdBasis_apply]⟩
    · exact ⟨eS 3 + eS 4, Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_singleton _))), by
        rw [mem_support_stdBasis_iff]; simp [ofMatrix_add_apply, stdBasis_apply]⟩
    · exact ⟨eS 3 + eS 4, Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_singleton _))), by
        rw [mem_support_stdBasis_iff]; simp [ofMatrix_add_apply, stdBasis_apply]⟩
  have hstab : supersolvableSeries eS (2 + 1) = supersolvableSeries eS 2 := by
    rw [supersolvableSeries_succ]
    exact supersolvableStep_eq_self_of_submoduleSupport_eq_univ (exSnilSqNotIdealMatrix K) _ hsupp2
  have hsnil : (supersolvableNilradical K (OfMatrix (exSnilSqNotIdealMatrix K))).toSubmodule =
      Submodule.span K ({eS 0 + eS 1, eS 2, eS 3 + eS 4} :
        Set (OfMatrix (exSnilSqNotIdealMatrix K))) := by
    rw [supersolvableNilradical_eq_supersolvableSeries_of_stabilizes eS hb hstab, hN2]
  have hsq : mulSubmodule K
      (supersolvableNilradical K (OfMatrix (exSnilSqNotIdealMatrix K))).toSubmodule
      (supersolvableNilradical K (OfMatrix (exSnilSqNotIdealMatrix K))).toSubmodule =
      Submodule.span K ({eS 0 + eS 1} : Set (OfMatrix (exSnilSqNotIdealMatrix K))) := by
    rw [hsnil]
    refine le_antisymm (mulSubmodule_le_iff.mpr fun x hx y hy ↦ ?_) (Submodule.span_le.mpr ?_)
    · rw [exSnilSq_mem_N2_iff] at hx hy
      refine Submodule.mem_span_singleton.mpr ⟨x 3 * y 3, funext fun j ↦ ?_⟩
      rw [ofMatrix_smul_apply, exSnilSq_mul_apply]
      fin_cases j <;> simp [ofMatrix_add_apply, stdBasis_apply, hx.1, hx.2, hy.1, hy.2]
    · rintro _ rfl
      have hprod : (eS 3 + eS 4) * (eS 3 + eS 4) = eS 0 + eS 1 := funext fun j ↦ by
        rw [exSnilSq_mul_apply]; fin_cases j <;> simp [ofMatrix_add_apply, stdBasis_apply]
      rw [← hprod]
      exact mul_mem_mulSubmodule
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  refine ⟨hsnil, hsq, fun hId ↦ ?_⟩
  rw [hsq] at hId
  rcases Submodule.mem_span_singleton.mp (hId.2 (eS 0 + eS 1) (Submodule.subset_span rfl) (eS 0))
    with ⟨r, hr⟩
  have h2 := congrFun hr 2; rw [ofMatrix_smul_apply, exSnilSq_mul_apply] at h2
  simp only [ofMatrix_add_apply, stdBasis_apply, exSnilSqNotIdealMatrix_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h2; norm_num at h2

end ExSnilSqNotIdeal

/-! ### 2. Example L579 (`frattini_evolution.tex:579-611`): converse of `th:phi-free1` fails -/

section ExConversePhiFree

/-- Structure matrix of the 3-dimensional evolution algebra in Example L579
(`frattini_evolution.tex:579-611`): `e₀² = -e₁² = e₀ + e₁`, `e₂² = e₁`. -/
def exConversePhiFreeMatrix (K : Type*) [Ring K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of ![![1, 1, 0], ![-1, -1, 0], ![0, 1, 0]]

/-- Unfolding characterization of `exConversePhiFreeMatrix`. -/
theorem exConversePhiFreeMatrix_def (K : Type*) [Ring K] :
    exConversePhiFreeMatrix K = Matrix.of ![![1, 1, 0], ![-1, -1, 0], ![0, 1, 0]] := by
  rfl

/-- Entrywise evaluation of `exConversePhiFreeMatrix`. -/
@[simp, grind =] theorem exConversePhiFreeMatrix_apply (K : Type*) [Ring K] (i j : Fin 3) :
    exConversePhiFreeMatrix K i j = ![![1, 1, 0], ![-1, -1, 0], ![0, 1, 0]] i j := by
  rfl

variable {K : Type*} [Field K]

local notation "eC" => stdBasis (exConversePhiFreeMatrix K)

private lemma exConv_mul_zero (x y : OfMatrix (exConversePhiFreeMatrix K)) :
    (x * y) 0 = x 0 * y 0 - x 1 * y 1 := by
  rw [ofMatrix_mul_apply, Fin.sum_univ_three]; simp [exConversePhiFreeMatrix_apply]; ring

private lemma exConv_mul_one (x y : OfMatrix (exConversePhiFreeMatrix K)) :
    (x * y) 1 = x 0 * y 0 - x 1 * y 1 + x 2 * y 2 := by
  rw [ofMatrix_mul_apply, Fin.sum_univ_three]; simp [exConversePhiFreeMatrix_apply]; ring

private lemma exConv_mul_two (x y : OfMatrix (exConversePhiFreeMatrix K)) :
    (x * y) 2 = 0 := by
  rw [ofMatrix_mul_apply, Fin.sum_univ_three]; simp [exConversePhiFreeMatrix_apply]

private lemma exConv_proper_subalg_coord_two_eq_zero
    {U : NonUnitalSubalgebra K (OfMatrix (exConversePhiFreeMatrix K))}
    (hU : U ≠ ⊤) {x : OfMatrix (exConversePhiFreeMatrix K)} (hx : x ∈ U) : x 2 = 0 := by
  by_contra hx2
  let u : OfMatrix (exConversePhiFreeMatrix K) := (x 2)⁻¹ • x
  have huU : u ∈ U := U.smul_mem (x 2)⁻¹ hx
  have hu2 : u 2 = 1 := by change (x 2)⁻¹ * x 2 = 1; exact inv_mul_cancel₀ hx2
  let a : K := u 0; let b : K := u 1; let d : K := a * a - b * b
  let y : OfMatrix (exConversePhiFreeMatrix K) := u * u
  have hyU : y ∈ U := U.mul_mem huU huU
  have hy0 : y 0 = d := exConv_mul_zero u u
  have hy1 : y 1 = d + 1 := by
    change (u * u) 1 = a * a - b * b + 1; rw [exConv_mul_one, hu2, mul_one]
  have hy2 : y 2 = 0 := exConv_mul_two u u
  have hfinish : eC 0 ∈ U → eC 1 ∈ U → False := fun he0 he1 ↦ by
    have he2 : eC 2 ∈ U := by
      have heq : eC 2 = u - a • eC 0 - b • eC 1 := funext fun j ↦ by
        fin_cases j <;> simp [a, b, hu2, ofMatrix_sub_apply, ofMatrix_smul_apply, stdBasis_apply]
      rw [heq]; exact U.sub_mem (U.sub_mem huU (U.smul_mem a he0)) (U.smul_mem b he1)
    apply hU; refine NonUnitalAlgebra.eq_top_iff.mpr fun v ↦ ?_
    rw [show v = v 0 • eC 0 + v 1 • eC 1 + v 2 • eC 2 from funext fun j ↦ by
      fin_cases j <;> simp [ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply]]
    exact U.add_mem (U.add_mem (U.smul_mem _ he0) (U.smul_mem _ he1)) (U.smul_mem _ he2)
  let z : OfMatrix (exConversePhiFreeMatrix K) := y * y
  have hzU : z ∈ U := U.mul_mem hyU hyU
  have hz_eq : z = (-(2 * d + 1)) • (eC 0 + eC 1) := funext fun j ↦ by
    fin_cases j
    · change (y * y) 0 = -(2 * d + 1) * (eC 0 + eC 1) 0
      rw [exConv_mul_zero, hy0, hy1]; simp [ofMatrix_add_apply, stdBasis_apply]; ring
    · change (y * y) 1 = -(2 * d + 1) * (eC 0 + eC 1) 1
      rw [exConv_mul_one, hy0, hy1, hy2]; simp [ofMatrix_add_apply, stdBasis_apply]; ring
    · change (y * y) 2 = -(2 * d + 1) * (eC 0 + eC 1) 2
      rw [exConv_mul_two]; simp [ofMatrix_add_apply, stdBasis_apply]
  by_cases h2d : 2 * d + 1 ≠ 0
  · have h01U : eC 0 + eC 1 ∈ U := by
      have h := U.smul_mem (-(2 * d + 1))⁻¹ hzU
      rwa [hz_eq, inv_smul_smul₀ (neg_ne_zero.mpr h2d)] at h
    have he1 : eC 1 ∈ U := by
      rw [show eC 1 = y - d • (eC 0 + eC 1) from funext fun j ↦ by
        fin_cases j <;> simp [hy0, hy1, hy2, ofMatrix_sub_apply, ofMatrix_smul_apply,
          ofMatrix_add_apply, stdBasis_apply]]
      exact U.sub_mem hyU (U.smul_mem d h01U)
    have he0 : eC 0 ∈ U := by
      rw [show eC 0 = (eC 0 + eC 1) - eC 1 from funext fun j ↦ by
        fin_cases j <;> simp [ofMatrix_sub_apply, ofMatrix_add_apply, stdBasis_apply]]
      exact U.sub_mem h01U he1
    exact hfinish he0 he1
  · push Not at h2d
    have h2ne : (2 : K) ≠ 0 := fun h20 ↦ by
      rw [h20, zero_mul, zero_add] at h2d; exact one_ne_zero h2d
    have hd0 : d ≠ 0 := fun hdz ↦ by
      rw [hdz, mul_zero, zero_add] at h2d; exact one_ne_zero h2d
    have hy_eq : y = d • (eC 0 - eC 1) := funext fun j ↦ by
      fin_cases j
      · change y 0 = (d • (eC 0 - eC 1)) 0
        rw [ofMatrix_smul_apply, hy0]; simp [ofMatrix_sub_apply, stdBasis_apply]
      · change y 1 = (d • (eC 0 - eC 1)) 1
        rw [ofMatrix_smul_apply, hy1]; simp [ofMatrix_sub_apply, stdBasis_apply]
        linear_combination h2d
      · change y 2 = (d • (eC 0 - eC 1)) 2
        rw [ofMatrix_smul_apply, hy2]; simp [ofMatrix_sub_apply, stdBasis_apply]
    have hsubU : eC 0 - eC 1 ∈ U := by
      have h := U.smul_mem d⁻¹ hyU; rwa [hy_eq, inv_smul_smul₀ hd0] at h
    have hab : a + b ≠ 0 := fun h0 ↦ hd0 (by
      change a * a - b * b = 0; linear_combination (a - b) * h0)
    have hprod : u * (eC 0 - eC 1) = (a + b) • (eC 0 + eC 1) := funext fun j ↦ by
      fin_cases j
      · change (u * (eC 0 - eC 1)) 0 = ((a + b) • (eC 0 + eC 1)) 0
        rw [exConv_mul_zero, ofMatrix_smul_apply]
        simp [a, b, ofMatrix_add_apply, ofMatrix_sub_apply, stdBasis_apply]
      · change (u * (eC 0 - eC 1)) 1 = ((a + b) • (eC 0 + eC 1)) 1
        rw [exConv_mul_one, ofMatrix_smul_apply]
        simp [a, b, ofMatrix_add_apply, ofMatrix_sub_apply, stdBasis_apply]
      · change (u * (eC 0 - eC 1)) 2 = ((a + b) • (eC 0 + eC 1)) 2
        rw [exConv_mul_two, ofMatrix_smul_apply]; simp [ofMatrix_add_apply, stdBasis_apply]
    have h01U : eC 0 + eC 1 ∈ U := by
      have h := U.smul_mem (a + b)⁻¹ (U.mul_mem huU hsubU)
      rwa [hprod, inv_smul_smul₀ hab] at h
    have he0 : eC 0 ∈ U := by
      have heq : eC 0 = (2 : K)⁻¹ • ((eC 0 + eC 1) + (eC 0 - eC 1)) := funext fun j ↦ by
        fin_cases j
        · change eC 0 0 = ((2 : K)⁻¹ • ((eC 0 + eC 1) + (eC 0 - eC 1))) 0
          rw [ofMatrix_smul_apply, ofMatrix_add_apply, ofMatrix_add_apply, ofMatrix_sub_apply]
          simp [stdBasis_apply, ← two_mul, inv_mul_cancel₀ h2ne]
        · change eC 0 1 = ((2 : K)⁻¹ • ((eC 0 + eC 1) + (eC 0 - eC 1))) 1
          rw [ofMatrix_smul_apply, ofMatrix_add_apply, ofMatrix_add_apply, ofMatrix_sub_apply]
          simp [stdBasis_apply]
        · change eC 0 2 = ((2 : K)⁻¹ • ((eC 0 + eC 1) + (eC 0 - eC 1))) 2
          rw [ofMatrix_smul_apply, ofMatrix_add_apply, ofMatrix_add_apply, ofMatrix_sub_apply]
          simp [stdBasis_apply]
      rw [heq]; exact U.smul_mem (2 : K)⁻¹ (U.add_mem h01U hsubU)
    have he1 : eC 1 ∈ U := by
      rw [show eC 1 = (eC 0 + eC 1) - eC 0 from funext fun j ↦ by
        fin_cases j <;> simp [ofMatrix_sub_apply, ofMatrix_add_apply, stdBasis_apply]]
      exact U.sub_mem h01U he0
    exact hfinish he0 he1

/-- **Example L579 (`frattini_evolution.tex:579-611`)**: in the 3-dimensional evolution algebra
`OfMatrix (exConversePhiFreeMatrix K)`, `Asoc₁(E) = snil(E) = span{e₀ + e₁}`, yet
`φ(E) = span{e₀, e₁} ≠ ⊥`, showing that the converse of `th:phi-free1` fails in general. -/
theorem exConversePhiFree_props :
    (oneDimAbelianSocle K (OfMatrix (exConversePhiFreeMatrix K))).toSubmodule =
      Submodule.span K ({eC 0 + eC 1} : Set (OfMatrix (exConversePhiFreeMatrix K))) ∧
    supersolvableNilradical K (OfMatrix (exConversePhiFreeMatrix K)) =
      oneDimAbelianSocle K (OfMatrix (exConversePhiFreeMatrix K)) ∧
    (frattiniIdeal K (OfMatrix (exConversePhiFreeMatrix K))).toSubmodule =
      Submodule.span K ({eC 0, eC 1} : Set (OfMatrix (exConversePhiFreeMatrix K))) ∧
    frattiniIdeal K (OfMatrix (exConversePhiFreeMatrix K)) ≠ ⊥ := by
  let : FiniteDimensional K (OfMatrix (exConversePhiFreeMatrix K)) :=
    finiteDimensional_ofMatrix (exConversePhiFreeMatrix K)
  have hb := isNaturalBasis_stdBasis (exConversePhiFreeMatrix K)
  have hmem_span01 : ∀ x : OfMatrix (exConversePhiFreeMatrix K),
      x ∈ Submodule.span K ({eC 0 + eC 1} : Set (OfMatrix (exConversePhiFreeMatrix K))) ↔
      x 0 = x 1 ∧ x 2 = 0 := fun x ↦ by
    rw [Submodule.mem_span_singleton]
    refine ⟨by rintro ⟨c, rfl⟩; simp [ofMatrix_smul_apply, ofMatrix_add_apply, stdBasis_apply],
      fun ⟨h01, h2⟩ ↦ ⟨x 0, funext fun j ↦ by
        fin_cases j <;> simp [ofMatrix_smul_apply, ofMatrix_add_apply, stdBasis_apply, h01, h2]⟩⟩
  have hstep_bot_le : ∀ (w : OfMatrix (exConversePhiFreeMatrix K)) (hw : IsStepGenerator eC ⊥ w),
      (stepIdeal eC ⊥ w hw).toSubmodule ≤
        Submodule.span K ({eC 0 + eC 1} : Set (OfMatrix (exConversePhiFreeMatrix K))) := by
    intro w hw x hx; rw [hmem_span01]
    have hw2 : w 2 = 0 := by
      by_contra h2
      obtain ⟨c, hc⟩ := mul_self_mem_of_stepGen_bot (exConversePhiFreeMatrix K) hw h2
      obtain ⟨d, hwd, _⟩ := mem_span_of_mul_self_eq_smul hc (i := 1) (by
        rw [stdBasis_mul_self]; simp)
      have h2' : w 2 = 0 := by
        simpa [ofMatrix_smul_apply, stdBasis_mul_self] using congrFun hwd 2
      exact h2 h2'
    have hx' := (mem_stepIdeal_iff eC hb ⊥ w hw).mp hx
    rw [Ideal.toSubmodule_bot, sup_bot_eq, mem_span_image_iff_support_subset] at hx'
    have hx2 : x 2 = 0 := by
      by_contra h2
      exact (mem_support_stdBasis_iff (exConversePhiFreeMatrix K) w 2).mp
        (hx'.1 ((mem_support_stdBasis_iff (exConversePhiFreeMatrix K) x 2).mpr h2)) hw2
    have hw01 : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
      by_contra hall; push Not at hall
      exact ((isStepGenerator_iff eC ⊥ w).mp hw).1
        (NonAssocAlgebra.Ideal.mem_bot.mpr (funext fun j ↦ by
          rw [ofMatrix_zero_apply]; fin_cases j <;> simp [hall.1, hall.2, hw2]))
    obtain ⟨c, hc⟩ : ∃ c : K, eC 0 * eC 0 = c • w := by
      rcases hw01 with h0 | h1
      · exact mul_self_mem_of_stepGen_bot (exConversePhiFreeMatrix K) hw h0
      · obtain ⟨c, hc⟩ := mul_self_mem_of_stepGen_bot (exConversePhiFreeMatrix K) hw h1
        refine ⟨-c, funext fun j ↦ ?_⟩
        have h1j := congrFun hc j; rw [stdBasis_mul_self, ofMatrix_smul_apply] at h1j ⊢
        have hrow : exConversePhiFreeMatrix K 0 j = -exConversePhiFreeMatrix K 1 j := by
          fin_cases j <;> simp
        rw [hrow, h1j]; ring
    obtain ⟨d, hwd, hd0⟩ := mem_span_of_mul_self_eq_smul hc (i := 0) (by
      rw [stdBasis_mul_self]; simp)
    have hxw : (x * w) 0 = 0 := by rw [NonAssocAlgebra.Ideal.mem_bot.mp hx'.2]; rfl
    rw [exConv_mul_zero, hwd] at hxw
    simp only [ofMatrix_smul_apply, stdBasis_mul_self, exConversePhiFreeMatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hxw
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hxw :
      d * (x 0 - x 1) = 0)).resolve_left hd0), hx2⟩
  have hL_ideal : IsTwoSidedIdealSubmodule K
      (Submodule.span K ({eC 0 + eC 1} : Set (OfMatrix (exConversePhiFreeMatrix K)))) :=
    isTwoSidedIdealSubmodule_of_mul_stdBasis (exConversePhiFreeMatrix K) fun x hx i ↦ by
      rw [hmem_span01] at hx ⊢
      exact ⟨by rw [exConv_mul_zero, exConv_mul_one, hx.2, zero_mul, add_zero], exConv_mul_two _ _⟩
  let L : Ideal K (OfMatrix (exConversePhiFreeMatrix K)) := Ideal.ofMulMem _ hL_ideal.1 hL_ideal.2
  have hL_le_asoc : L ≤ oneDimAbelianSocle K (OfMatrix (exConversePhiFreeMatrix K)) := by
    rw [oneDimAbelianSocle_def]
    refine le_sSup ⟨fun x hx y hy ↦ ?_, ?_⟩
    · have hx' := (hmem_span01 x).mp hx; have hy' := (hmem_span01 y).mp hy
      funext j; rw [ofMatrix_zero_apply]; fin_cases j
      · change (x * y) 0 = 0; rw [exConv_mul_zero, hx'.1, hy'.1, sub_self]
      · change (x * y) 1 = 0; rw [exConv_mul_one, hx'.1, hy'.1, hx'.2, sub_self, zero_mul, add_zero]
      · exact exConv_mul_two x y
    · change Module.finrank K (Submodule.span K ({eC 0 + eC 1} :
        Set (OfMatrix (exConversePhiFreeMatrix K)))) = 1
      refine finrank_span_singleton fun h0 ↦ ?_
      have := congrFun h0 0; simp [ofMatrix_add_apply, ofMatrix_zero_apply, stdBasis_apply] at this
  have hN1_le : (supersolvableSeries eC 1).toSubmodule ≤
      Submodule.span K ({eC 0 + eC 1} : Set (OfMatrix (exConversePhiFreeMatrix K))) := by
    rw [supersolvableSeries_succ, supersolvableSeries_zero, supersolvableStep_def,
      Ideal.toSubmodule_sup, Ideal.toSubmodule_bot, bot_sup_eq, Ideal.toSubmodule_sSup]
    exact iSup₂_le fun _ ⟨w, hw, hEq⟩ ↦ hEq ▸ hstep_bot_le w hw
  have hasoc_eq : (oneDimAbelianSocle K (OfMatrix (exConversePhiFreeMatrix K))).toSubmodule =
      Submodule.span K ({eC 0 + eC 1} : Set (OfMatrix (exConversePhiFreeMatrix K))) := by
    refine le_antisymm
      ((Ideal.toSubmodule_le_toSubmodule.mpr
        (oneDimAbelianSocle_le_supersolvableSeries_one eC hb)).trans hN1_le) ?_
    calc Submodule.span K ({eC 0 + eC 1} : Set (OfMatrix (exConversePhiFreeMatrix K)))
        = L.toSubmodule := (Ideal.toSubmodule_ofMulMem _ _ _).symm
      _ ≤ (oneDimAbelianSocle K (OfMatrix (exConversePhiFreeMatrix K))).toSubmodule :=
        Ideal.toSubmodule_le_toSubmodule.mpr hL_le_asoc
  have hN1_eq : supersolvableSeries eC 1 =
      oneDimAbelianSocle K (OfMatrix (exConversePhiFreeMatrix K)) :=
    Ideal.toSubmodule_injective (le_antisymm (hasoc_eq ▸ hN1_le)
      (Ideal.toSubmodule_le_toSubmodule.mpr (oneDimAbelianSocle_le_supersolvableSeries_one eC hb)))
  have hstab : supersolvableSeries eC (1 + 1) = supersolvableSeries eC 1 := by
    rw [supersolvableSeries_succ, supersolvableStep_def]
    refine le_antisymm (sup_le le_rfl (sSup_le ?_)) le_sup_left
    rintro _ ⟨w, hw, rfl⟩; exfalso
    have hN1_mem : ∀ u : OfMatrix (exConversePhiFreeMatrix K),
        u ∈ supersolvableSeries eC 1 ↔ u 0 = u 1 ∧ u 2 = 0 := fun u ↦ by
      rw [← Ideal.mem_toSubmodule, hN1_eq, hasoc_eq, hmem_span01]
    have h01 : eC 0 + eC 1 ∈ supersolvableSeries eC 1 :=
      (hN1_mem _).mpr (by simp [ofMatrix_add_apply, stdBasis_apply])
    have hw0 : w 0 = 0 := by
      by_contra h0
      exact ((isStepGenerator_iff eC _ w).mp hw).2.2.1 0
        ((mem_support_stdBasis_iff (exConversePhiFreeMatrix K) w 0).mpr h0) _ h01
        ((mem_support_stdBasis_iff (exConversePhiFreeMatrix K) _ 0).mpr
          (by simp [ofMatrix_add_apply, stdBasis_apply]))
    have hw1 : w 1 = 0 := by
      by_contra h1
      exact ((isStepGenerator_iff eC _ w).mp hw).2.2.1 1
        ((mem_support_stdBasis_iff (exConversePhiFreeMatrix K) w 1).mpr h1) _ h01
        ((mem_support_stdBasis_iff (exConversePhiFreeMatrix K) _ 1).mpr
          (by simp [ofMatrix_add_apply, stdBasis_apply]))
    have hw2 : w 2 ≠ 0 := fun h2 ↦
      ((isStepGenerator_iff eC _ w).mp hw).1 ((hN1_mem w).mpr ⟨hw0.trans hw1.symm, h2⟩)
    have hww := ((hN1_mem (w * w)).mp ((isStepGenerator_iff eC _ w).mp hw).2.1).1
    rw [exConv_mul_zero, exConv_mul_one, hw0, hw1] at hww
    exact hw2 (mul_self_eq_zero.mp (by linear_combination -hww))
  have hsnil_eq : supersolvableNilradical K (OfMatrix (exConversePhiFreeMatrix K)) =
      oneDimAbelianSocle K (OfMatrix (exConversePhiFreeMatrix K)) := by
    rw [supersolvableNilradical_eq_supersolvableSeries_of_stabilizes eC hb hstab, hN1_eq]
  let φ : OfMatrix (exConversePhiFreeMatrix K) →ₗ[K] K :=
    { toFun := fun x ↦ x 2
      map_add' := fun x y ↦ ofMatrix_add_apply (exConversePhiFreeMatrix K) x y 2
      map_smul' := fun r x ↦ by rw [ofMatrix_smul_apply]; rfl }
  have hker_eq : LinearMap.ker φ =
      Submodule.span K ({eC 0, eC 1} : Set (OfMatrix (exConversePhiFreeMatrix K))) := by
    ext x; rw [LinearMap.mem_ker]
    change x 2 = 0 ↔
      x ∈ Submodule.span K ({eC 0, eC 1} : Set (OfMatrix (exConversePhiFreeMatrix K)))
    constructor
    · intro hx2
      rw [show x = x 0 • eC 0 + x 1 • eC 1 from funext fun j ↦ by
        fin_cases j <;> simp [ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply, hx2]]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
          (Set.mem_singleton _))))
    · intro hx
      induction hx using Submodule.span_induction with
      | mem y hy => rcases hy with rfl | rfl <;> simp [stdBasis_apply]
      | zero => rfl
      | add _ _ _ _ hy hz => simp [ofMatrix_add_apply, hy, hz]
      | smul _ _ _ hy => simp [ofMatrix_smul_apply, hy]
  let M : Ideal K (OfMatrix (exConversePhiFreeMatrix K)) := Ideal.ofMulMem (LinearMap.ker φ)
    (fun a x _ ↦ by rw [LinearMap.mem_ker]; exact exConv_mul_two a x)
    (fun x _ a ↦ by rw [LinearMap.mem_ker]; exact exConv_mul_two x a)
  have hM_max : IsMaximalSubalgebra M.toNonUnitalSubalgebra := by
    refine isMaximalSubalgebra_of_codim_one ?_
    change Module.finrank K (OfMatrix (exConversePhiFreeMatrix K) ⧸ LinearMap.ker φ) = 1
    exact codim_ker_eq_one_of_surjective φ fun c ↦ ⟨c • eC 2, by
      change (c • eC 2) 2 = c; simp [ofMatrix_smul_apply, stdBasis_apply]⟩
  have hM_le_frat : M.toNonUnitalSubalgebra ≤
      frattiniSubalgebra K (OfMatrix (exConversePhiFreeMatrix K)) := by
    rw [le_frattiniSubalgebra_iff]; intro U hU
    have hUM : U ≤ M.toNonUnitalSubalgebra := fun x hx ↦
      exConv_proper_subalg_coord_two_eq_zero hU.ne_top hx
    exact (by by_contra hne; exact hM_max.ne_top (hU.2 _ (lt_of_le_of_ne hUM hne)) :
      U = M.toNonUnitalSubalgebra).ge
  have hfrat_eq : frattiniIdeal K (OfMatrix (exConversePhiFreeMatrix K)) = M :=
    le_antisymm (fun x hx ↦ frattiniSubalgebra_le_of_isMaximal hM_max
        (frattiniIdeal_toNonUnitalSubalgebra_le K _ hx))
      ((le_frattiniIdeal_iff).mpr hM_le_frat)
  have hfrat_sub : (frattiniIdeal K (OfMatrix (exConversePhiFreeMatrix K))).toSubmodule =
      Submodule.span K ({eC 0, eC 1} : Set (OfMatrix (exConversePhiFreeMatrix K))) := by
    rw [hfrat_eq, ← hker_eq]; exact Ideal.toSubmodule_ofMulMem _ _ _
  have hfrat_ne : frattiniIdeal K (OfMatrix (exConversePhiFreeMatrix K)) ≠ ⊥ := fun hbot ↦ by
    have he0 : eC 0 ∈ (frattiniIdeal K (OfMatrix (exConversePhiFreeMatrix K))).toSubmodule := by
      rw [hfrat_sub]; exact Submodule.subset_span (Set.mem_insert _ _)
    rw [hbot, Ideal.toSubmodule_bot, Submodule.mem_bot] at he0
    exact Module.Basis.ne_zero (stdBasis (exConversePhiFreeMatrix K)) 0 he0
  exact ⟨hasoc_eq, hsnil_eq, hfrat_sub, hfrat_ne⟩

end ExConversePhiFree

end Papers.arxiv_2507_01935
