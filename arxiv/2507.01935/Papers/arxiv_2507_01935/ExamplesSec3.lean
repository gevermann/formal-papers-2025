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
# Worked Examples from Section 3: Supersolvable Nilradical vs. Nilradical

Formalization of the two Section 3 worked examples from Manuel Ladra and Andrés Pérez-Rodríguez,
*A Frattini theory for evolution algebras*, `arXiv:2507.01935v1`, over an arbitrary field `K`
(hence a fortiori under the paper's standing hypothesis `char K ≠ 2`). All results are proved under
standard Lean axioms.

## Main declarations

- **8-dimensional supersolvable nilradical example (`ex:ejemplo`, L445–469)**:
  `exEjemploMatrix`, `exEjemploMatrix_def`, `exEjemploMatrix_apply`, `exEjemplo_series_one`,
  `exEjemplo_snil`.
- **4-dimensional `nil(E) ≠ snil(E)` example (L485–487)**:
  `exNilNeSnilMatrix`, `exNilNeSnilMatrix_def`, `exNilNeSnilMatrix_apply`, `exNilNeSnil_props`.

## Source correspondence

- `frattini_evolution.tex`:
  -  (L445–469): `exEjemploMatrix`, `exEjemplo_series_one`, `exEjemplo_snil`.
  - Example L485–487: `exNilNeSnilMatrix`, `exNilNeSnil_props`.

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

/-! ### 1. Example `ex:ejemplo` (`frattini_evolution.tex:445-469`) -/

section ExEjemplo

/-- Structure matrix of the 8-dimensional evolution algebra in Example `ex:ejemplo`
(`frattini_evolution.tex:445-469`). -/
def exEjemploMatrix (K : Type*) [Ring K] : Matrix (Fin 8) (Fin 8) K :=
  Matrix.of ![
    ![ 1,  1,  1, 0,  0,  0,  0,  0], ![ 1,  1,  1, 0,  0,  0,  0,  0],
    ![-2, -2, -2, 0,  0,  0,  0,  0], ![ 0,  0,  0, 0,  0,  0,  0,  0],
    ![ 1, -1,  0, 0,  1,  1,  0,  0], ![ 4,  0,  2, 0, -1, -1,  0,  0],
    ![ 1,  1,  1, 0,  0,  0,  1,  1], ![ 0,  0,  0, 0,  0,  0, -1, -1]]

/-- Unfolding characterization of `exEjemploMatrix`. -/
theorem exEjemploMatrix_def (K : Type*) [Ring K] :
    exEjemploMatrix K = Matrix.of ![
      ![ 1,  1,  1, 0,  0,  0,  0,  0], ![ 1,  1,  1, 0,  0,  0,  0,  0],
      ![-2, -2, -2, 0,  0,  0,  0,  0], ![ 0,  0,  0, 0,  0,  0,  0,  0],
      ![ 1, -1,  0, 0,  1,  1,  0,  0], ![ 4,  0,  2, 0, -1, -1,  0,  0],
      ![ 1,  1,  1, 0,  0,  0,  1,  1], ![ 0,  0,  0, 0,  0,  0, -1, -1]] := by
  rfl

/-- Entrywise evaluation of `exEjemploMatrix`. -/
@[simp, grind =] theorem exEjemploMatrix_apply (K : Type*) [Ring K] (i j : Fin 8) :
    exEjemploMatrix K i j = ![
      ![ 1,  1,  1, 0,  0,  0,  0,  0], ![ 1,  1,  1, 0,  0,  0,  0,  0],
      ![-2, -2, -2, 0,  0,  0,  0,  0], ![ 0,  0,  0, 0,  0,  0,  0,  0],
      ![ 1, -1,  0, 0,  1,  1,  0,  0], ![ 4,  0,  2, 0, -1, -1,  0,  0],
      ![ 1,  1,  1, 0,  0,  0,  1,  1], ![ 0,  0,  0, 0,  0,  0, -1, -1]] i j := by
  rfl

variable {K : Type*} [Field K]

local notation "eE" => stdBasis (exEjemploMatrix K)

private lemma exEjemplo_mul_apply (x y : OfMatrix (exEjemploMatrix K)) (j : Fin 8) :
    (x * y) j =
      exEjemploMatrix K 0 j * (x 0 * y 0) + exEjemploMatrix K 1 j * (x 1 * y 1) +
      exEjemploMatrix K 2 j * (x 2 * y 2) + exEjemploMatrix K 3 j * (x 3 * y 3) +
      exEjemploMatrix K 4 j * (x 4 * y 4) + exEjemploMatrix K 5 j * (x 5 * y 5) +
      exEjemploMatrix K 6 j * (x 6 * y 6) + exEjemploMatrix K 7 j * (x 7 * y 7) := by
  rw [ofMatrix_mul_apply, Fin.sum_univ_eight]

private lemma exEjemplo_mem_N1_span_iff (x : OfMatrix (exEjemploMatrix K)) :
    x ∈ Submodule.span K ({eE 1 - eE 0, (2 : K) • eE 0 + eE 2, eE 3} :
        Set (OfMatrix (exEjemploMatrix K))) ↔
      x 0 + x 1 - 2 * x 2 = 0 ∧ x 4 = 0 ∧ x 5 = 0 ∧ x 6 = 0 ∧ x 7 = 0 := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with rfl | rfl | rfl <;>
        simp only [ofMatrix_sub_apply, ofMatrix_add_apply, ofMatrix_smul_apply,
          stdBasis_apply] <;> norm_num
    | zero => simp [ofMatrix_zero_apply]
    | add _ _ _ _ hy hz =>
      simp only [ofMatrix_add_apply]
      exact ⟨by linear_combination hy.1 + hz.1, by linear_combination hy.2.1 + hz.2.1,
        by linear_combination hy.2.2.1 + hz.2.2.1, by linear_combination hy.2.2.2.1 + hz.2.2.2.1,
        by linear_combination hy.2.2.2.2 + hz.2.2.2.2⟩
    | smul r _ _ hy =>
      simp only [ofMatrix_smul_apply]
      exact ⟨by linear_combination r * hy.1, by linear_combination r * hy.2.1,
        by linear_combination r * hy.2.2.1, by linear_combination r * hy.2.2.2.1,
        by linear_combination r * hy.2.2.2.2⟩
  · rintro ⟨h012, h4, h5, h6, h7⟩
    have hx : x = x 1 • (eE 1 - eE 0) + x 2 • ((2 : K) • eE 0 + eE 2) + x 3 • eE 3 := by
      funext i; fin_cases i <;>
        simp only [ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply,
          stdBasis_apply] <;> norm_num
      · linear_combination h012
      · exact h4
      · exact h5
      · exact h6
      · exact h7
    rw [hx]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
        (Set.mem_insert _ _)))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))

private lemma exEjemplo_mem_N2_span_iff (x : OfMatrix (exEjemploMatrix K)) :
    x ∈ Submodule.span K ({eE 1 - eE 0, (2 : K) • eE 0 + eE 2, eE 3, eE 4 + eE 5, eE 6 + eE 7} :
        Set (OfMatrix (exEjemploMatrix K))) ↔
      x 0 + x 1 - 2 * x 2 = 0 ∧ x 4 = x 5 ∧ x 6 = x 7 := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with rfl | rfl | rfl | rfl | rfl <;>
        simp only [ofMatrix_sub_apply, ofMatrix_add_apply, ofMatrix_smul_apply,
          stdBasis_apply] <;> norm_num
    | zero => simp [ofMatrix_zero_apply]
    | add _ _ _ _ hy hz =>
      simp only [ofMatrix_add_apply]
      exact ⟨by linear_combination hy.1 + hz.1, by linear_combination hy.2.1 + hz.2.1,
        by linear_combination hy.2.2 + hz.2.2⟩
    | smul r _ _ hy =>
      simp only [ofMatrix_smul_apply]
      exact ⟨by linear_combination r * hy.1, by linear_combination r * hy.2.1,
        by linear_combination r * hy.2.2⟩
  · rintro ⟨h012, h45, h67⟩
    have hx : x = x 1 • (eE 1 - eE 0) + x 2 • ((2 : K) • eE 0 + eE 2) + x 3 • eE 3 +
        x 4 • (eE 4 + eE 5) + x 6 • (eE 6 + eE 7) := by
      funext i; fin_cases i <;>
        simp only [ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply,
          stdBasis_apply] <;> norm_num
      · linear_combination h012
      · exact h45.symm
      · exact h67.symm
    rw [hx]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_)
      ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
        (Set.mem_insert _ _)))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_singleton _))))))

private lemma exEjemplo_stepGen_bot_hi_zero {w : OfMatrix (exEjemploMatrix K)}
    (hw : IsStepGenerator eE ⊥ w) : w 4 = 0 ∧ w 5 = 0 ∧ w 6 = 0 ∧ w 7 = 0 := by
  have h4 : w 4 = 0 := by
    by_contra hw4
    obtain ⟨c, hc⟩ := mul_self_mem_of_stepGen_bot (exEjemploMatrix K) hw hw4
    obtain ⟨d, hwd, hd0⟩ := mem_span_of_mul_self_eq_smul hc (i := 4) (by
      rw [stdBasis_mul_self]; simp)
    have hw5 : w 5 ≠ 0 := by rw [hwd, ofMatrix_smul_apply, stdBasis_mul_self]; simp [hd0]
    obtain ⟨c', hc'⟩ := mul_self_mem_of_stepGen_bot (exEjemploMatrix K) hw hw5
    have h4' := congrFun hc' 4; have h1' := congrFun hc' 1
    rw [hwd, ofMatrix_smul_apply, ofMatrix_smul_apply, stdBasis_mul_self,
      stdBasis_mul_self] at h4' h1'
    simp only [exEjemploMatrix_apply, Matrix.cons_val_one, Matrix.cons_val] at h4' h1'
    exact one_ne_zero (by linear_combination -h4' - h1')
  have h5 : w 5 = 0 := by
    by_contra hw5
    obtain ⟨c, hc⟩ := mul_self_mem_of_stepGen_bot (exEjemploMatrix K) hw hw5
    obtain ⟨d, hwd, hd0⟩ := mem_span_of_mul_self_eq_smul hc (i := 4) (by
      rw [stdBasis_mul_self]; simp)
    exact (by rw [hwd, ofMatrix_smul_apply, stdBasis_mul_self]; simp [hd0] : w 4 ≠ 0) h4
  have h6 : w 6 = 0 := by
    by_contra hw6
    obtain ⟨c, hc⟩ := mul_self_mem_of_stepGen_bot (exEjemploMatrix K) hw hw6
    obtain ⟨d, hwd, hd0⟩ := mem_span_of_mul_self_eq_smul hc (i := 6) (by
      rw [stdBasis_mul_self]; simp)
    have hw7 : w 7 ≠ 0 := by rw [hwd, ofMatrix_smul_apply, stdBasis_mul_self]; simp [hd0]
    obtain ⟨c', hc'⟩ := mul_self_mem_of_stepGen_bot (exEjemploMatrix K) hw hw7
    have h6' := congrFun hc' 6; have h0' := congrFun hc' 0
    rw [hwd, ofMatrix_smul_apply, ofMatrix_smul_apply, stdBasis_mul_self,
      stdBasis_mul_self] at h6' h0'
    simp only [exEjemploMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val] at h6' h0'
    exact one_ne_zero (by linear_combination -h6' + h0')
  have h7 : w 7 = 0 := by
    by_contra hw7
    obtain ⟨c, hc⟩ := mul_self_mem_of_stepGen_bot (exEjemploMatrix K) hw hw7
    obtain ⟨d, hwd, hd0⟩ := mem_span_of_mul_self_eq_smul hc (i := 6) (by
      rw [stdBasis_mul_self]; simp)
    exact (by rw [hwd, ofMatrix_smul_apply, stdBasis_mul_self]; simp [hd0] : w 6 ≠ 0) h6
  exact ⟨h4, h5, h6, h7⟩

/-- First term `N¹(E)` of the `E`-supersolvable nilpotent series in Example `ex:ejemplo`
(`frattini_evolution.tex:445-464`): `N¹(E) = span{e₁ - e₀, 2 e₀ + e₂, e₃}` (0-indexed). -/
theorem exEjemplo_series_one :
    (supersolvableSeries eE 1).toSubmodule =
      Submodule.span K ({eE 1 - eE 0, (2 : K) • eE 0 + eE 2, eE 3} :
        Set (OfMatrix (exEjemploMatrix K))) := by
  have hb := isNaturalBasis_stdBasis (exEjemploMatrix K)
  refine le_antisymm ?_ ?_
  · rw [supersolvableSeries_succ, supersolvableSeries_zero, supersolvableStep_def,
      Ideal.toSubmodule_sup, Ideal.toSubmodule_bot, bot_sup_eq, Ideal.toSubmodule_sSup]
    refine iSup₂_le fun _ ⟨w, hw, hEq⟩ ↦ ?_; subst hEq; intro x hx
    rw [exEjemplo_mem_N1_span_iff]
    obtain ⟨hw4, hw5, hw6, hw7⟩ := exEjemplo_stepGen_bot_hi_zero hw
    have hx' := (mem_stepIdeal_iff eE hb ⊥ w hw).mp hx
    rw [Ideal.toSubmodule_bot, sup_bot_eq, mem_span_image_iff_support_subset] at hx'
    have hx_zero_of : ∀ i : Fin 8, w i = 0 → x i = 0 := fun i hwi ↦ by
      by_contra hxi
      exact (mem_support_stdBasis_iff (exEjemploMatrix K) w i).mp
        (hx'.1 ((mem_support_stdBasis_iff (exEjemploMatrix K) x i).mpr hxi)) hwi
    have hx4 := hx_zero_of 4 hw4; have hx5 := hx_zero_of 5 hw5
    have hx6 := hx_zero_of 6 hw6; have hx7 := hx_zero_of 7 hw7
    refine ⟨?_, hx4, hx5, hx6, hx7⟩
    by_cases h01 : w 0 ≠ 0 ∨ w 1 ≠ 0
    · obtain ⟨c, hc⟩ : ∃ c : K, eE 0 * eE 0 = c • w := by
        rcases h01 with hw0 | hw1
        · exact mul_self_mem_of_stepGen_bot (exEjemploMatrix K) hw hw0
        · obtain ⟨c, hc⟩ := mul_self_mem_of_stepGen_bot (exEjemploMatrix K) hw hw1
          exact ⟨c, (funext fun j ↦ by
            rw [stdBasis_mul_self, stdBasis_mul_self]; fin_cases j <;> simp).trans hc⟩
      obtain ⟨d, hwd, hd0⟩ := mem_span_of_mul_self_eq_smul hc (i := 0) (by
        rw [stdBasis_mul_self]; simp)
      have hxw : (x * w) 0 = 0 := by rw [NonAssocAlgebra.Ideal.mem_bot.mp hx'.2]; rfl
      rw [exEjemplo_mul_apply, hx4, hx5, hx6, hx7, hwd] at hxw
      simp only [ofMatrix_smul_apply, stdBasis_mul_self, exEjemploMatrix_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
        add_zero, mul_one] at hxw
      exact (mul_eq_zero.mp (by linear_combination hxw : d * (x 0 + x 1 - 2 * x 2) =
        0)).resolve_left hd0
    · push Not at h01
      have hx0 := hx_zero_of 0 h01.1; have hx1 := hx_zero_of 1 h01.2
      by_cases hw2 : w 2 = 0
      · rw [hx0, hx1, hx_zero_of 2 hw2]; ring
      · obtain ⟨c, hc⟩ := mul_self_mem_of_stepGen_bot (exEjemploMatrix K) hw hw2
        have h0c := congrFun hc 0
        rw [stdBasis_mul_self, ofMatrix_smul_apply, h01.1] at h0c
        simp only [exEjemploMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val, mul_zero] at h0c
        have h2zero : (2 : K) = 0 := by linear_combination -h0c
        rw [hx0, hx1, h2zero]; ring
  · rw [supersolvableSeries_succ, supersolvableSeries_zero]; refine Submodule.span_le.mpr ?_
    let v₀ : OfMatrix (exEjemploMatrix K) := eE 0 + eE 1 + eE 2
    have hv₀_gen : IsStepGenerator eE ⊥ v₀ := by
      refine isStepGenerator_bot hb ?_ ?_ ?_
      · intro h0; have := congrFun h0 0
        simp only [v₀, ofMatrix_add_apply, ofMatrix_zero_apply, stdBasis_apply] at this
        norm_num at this
      · funext j; rw [exEjemplo_mul_apply]
        fin_cases j <;> simp only [v₀, ofMatrix_add_apply, ofMatrix_zero_apply, stdBasis_apply,
          exEjemploMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
          norm_num
      · refine (hb.isTwoSidedIdealSubmodule_iff_isRightIdealSubmodule).mp
          (isTwoSidedIdealSubmodule_of_mul_stdBasis (exEjemploMatrix K) fun y hy i ↦ ?_)
        rcases Submodule.mem_span_singleton.mp hy with ⟨r, rfl⟩
        rw [smul_mul_assoc]; refine Submodule.smul_mem _ r ?_
        fin_cases i
        · exact Submodule.mem_span_singleton.mpr ⟨1, funext fun j ↦ by
            rw [mul_stdBasis_eq_smul_sq]; fin_cases j <;>
              simp [v₀, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply]⟩
        · exact Submodule.mem_span_singleton.mpr ⟨1, funext fun j ↦ by
            rw [mul_stdBasis_eq_smul_sq]; fin_cases j <;>
              simp [v₀, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply]⟩
        · exact Submodule.mem_span_singleton.mpr ⟨-2, funext fun j ↦ by
            rw [mul_stdBasis_eq_smul_sq]; fin_cases j <;>
              simp [v₀, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply]⟩
        all_goals
          exact Submodule.mem_span_singleton.mpr ⟨0, funext fun j ↦ by
            rw [mul_stdBasis_eq_smul_sq]; fin_cases j <;>
              simp [v₀, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply]⟩
    have hv₀_supp : ∀ i : Fin 8, i ∈ support eE v₀ ↔ i = 0 ∨ i = 1 ∨ i = 2 := fun i ↦ by
      rw [mem_support_stdBasis_iff]; fin_cases i <;> simp [v₀, ofMatrix_add_apply, stdBasis_apply]
    have he3_gen : IsStepGenerator eE ⊥ (eE 3) := by
      refine isStepGenerator_bot hb (Module.Basis.ne_zero (stdBasis (exEjemploMatrix K)) 3)
        (funext fun j ↦ by rw [stdBasis_mul_self, ofMatrix_zero_apply]; fin_cases j <;> simp) ?_
      refine (hb.isTwoSidedIdealSubmodule_iff_isRightIdealSubmodule).mp
        (isTwoSidedIdealSubmodule_of_mul_stdBasis (exEjemploMatrix K) fun y hy i ↦ ?_)
      rcases Submodule.mem_span_singleton.mp hy with ⟨r, rfl⟩
      have hzero : (r • eE 3) * eE i = 0 := by
        rw [smul_mul_assoc, mul_stdBasis_eq_smul_sq, stdBasis_apply]
        by_cases hi : i = 3
        · subst hi
          have h33 : eE 3 * eE 3 = 0 := funext fun j ↦ by
            rw [stdBasis_mul_self, ofMatrix_zero_apply]; fin_cases j <;> simp
          simp [h33]
        · simp [hi]
      rw [hzero]; exact Submodule.zero_mem _
    rintro _ (rfl | rfl | rfl)
    · refine stepIdeal_le_supersolvableStep eE ⊥ v₀ hv₀_gen
        ((mem_stepIdeal_iff eE hb ⊥ v₀ hv₀_gen).mpr ⟨Submodule.mem_sup_left
          ((mem_span_image_iff_support_subset eE _ _).mpr fun i hi ↦ ?_), ?_⟩)
      · rw [Finset.mem_coe, mem_support_stdBasis_iff] at hi; rw [Finset.mem_coe, hv₀_supp]
        fin_cases i <;> simp [ofMatrix_sub_apply, stdBasis_apply] at hi ⊢
      · rw [NonAssocAlgebra.Ideal.mem_bot]; funext j; rw [exEjemplo_mul_apply]
        fin_cases j <;> simp only [v₀, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_zero_apply,
          stdBasis_apply, exEjemploMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] <;> norm_num
    · refine stepIdeal_le_supersolvableStep eE ⊥ v₀ hv₀_gen
        ((mem_stepIdeal_iff eE hb ⊥ v₀ hv₀_gen).mpr ⟨Submodule.mem_sup_left
          ((mem_span_image_iff_support_subset eE _ _).mpr fun i hi ↦ ?_), ?_⟩)
      · rw [Finset.mem_coe, mem_support_stdBasis_iff] at hi; rw [Finset.mem_coe, hv₀_supp]
        fin_cases i <;> simp [ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply] at hi ⊢
      · rw [NonAssocAlgebra.Ideal.mem_bot]; funext j; rw [exEjemplo_mul_apply]
        fin_cases j <;> simp only [v₀, ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_zero_apply,
          stdBasis_apply, exEjemploMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] <;> norm_num
    · exact stepIdeal_le_supersolvableStep eE ⊥ _ he3_gen (mem_stepIdeal_self eE hb ⊥ _ he3_gen)

private lemma exEjemplo_N1_support :
    submoduleSupport eE (supersolvableSeries eE 1).toSubmodule = {0, 1, 2, 3} := by
  ext i; rw [mem_submoduleSupport_iff, exEjemplo_series_one]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, hx, hi⟩; rw [exEjemplo_mem_N1_span_iff] at hx; rw [mem_support_stdBasis_iff] at hi
    fin_cases i <;> simp_all
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨eE 1 - eE 0, Submodule.subset_span (Set.mem_insert _ _), by
        rw [mem_support_stdBasis_iff]; simp [ofMatrix_sub_apply, stdBasis_apply]⟩
    · exact ⟨eE 1 - eE 0, Submodule.subset_span (Set.mem_insert _ _), by
        rw [mem_support_stdBasis_iff]; simp [ofMatrix_sub_apply, stdBasis_apply]⟩
    · exact ⟨(2 : K) • eE 0 + eE 2,
        Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)), by
        rw [mem_support_stdBasis_iff]; simp [ofMatrix_add_apply, ofMatrix_smul_apply,
          stdBasis_apply]⟩
    · exact ⟨eE 3, Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_singleton _))), by rw [mem_support_stdBasis_iff]; simp [stdBasis_apply]⟩

private lemma exEjemplo_series_two :
    (supersolvableSeries eE 2).toSubmodule =
      Submodule.span K ({eE 1 - eE 0, (2 : K) • eE 0 + eE 2, eE 3, eE 4 + eE 5, eE 6 + eE 7} :
        Set (OfMatrix (exEjemploMatrix K))) := by
  let N1 := supersolvableSeries eE 1
  have hb := isNaturalBasis_stdBasis (exEjemploMatrix K)
  have hN1_iff : ∀ x : OfMatrix (exEjemploMatrix K), x ∈ N1 ↔
      x 0 + x 1 - 2 * x 2 = 0 ∧ x 4 = 0 ∧ x 5 = 0 ∧ x 6 = 0 ∧ x 7 = 0 := fun x ↦ by
    rw [← Ideal.mem_toSubmodule, exEjemplo_series_one, exEjemplo_mem_N1_span_iff]
  have hN1_supp : submoduleSupport eE N1.toSubmodule = {0, 1, 2, 3} := exEjemplo_N1_support
  refine le_antisymm ?_ ?_
  · rw [show (2 : ℕ) = 1 + 1 by rfl, supersolvableSeries_succ, supersolvableStep_def,
      Ideal.toSubmodule_sup, Ideal.toSubmodule_sSup]
    refine sup_le ?_ (iSup₂_le fun _ ⟨w, hw, hEq⟩ ↦ ?_)
    · intro x hx; rw [exEjemplo_mem_N2_span_iff]
      have h := (hN1_iff x).mp hx
      exact ⟨h.1, h.2.1.trans h.2.2.1.symm, h.2.2.2.1.trans h.2.2.2.2.symm⟩
    · subst hEq; intro x hx; rw [exEjemplo_mem_N2_span_iff]
      have hw_lo : w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 := by
        have hdisj := hw.disjoint_support; rw [hN1_supp] at hdisj
        refine ⟨?_, ?_, ?_, ?_⟩ <;> {
          by_contra hnz
          exact Finset.disjoint_left.mp hdisj
            ((mem_support_stdBasis_iff (exEjemploMatrix K) w _).mpr hnz) (by simp) }
      have hx' := (mem_stepIdeal_iff eE hb N1 w hw).mp hx
      rcases Submodule.mem_sup.mp hx'.1 with ⟨y, hy, m, hm, rfl⟩
      rw [mem_span_image_iff_support_subset] at hy
      have hy_zero_of : ∀ i : Fin 8, w i = 0 → y i = 0 := fun i hwi ↦ by
        by_contra hyi
        exact (mem_support_stdBasis_iff (exEjemploMatrix K) w i).mp
          (hy ((mem_support_stdBasis_iff (exEjemploMatrix K) y i).mpr hyi)) hwi
      have hmN := (hN1_iff m).mp hm
      have h012 : (y + m) 0 + (y + m) 1 - 2 * (y + m) 2 = 0 := by
        simp only [ofMatrix_add_apply, hy_zero_of 0 hw_lo.1, hy_zero_of 1 hw_lo.2.1,
          hy_zero_of 2 hw_lo.2.2.1, zero_add]; exact hmN.1
      have hxw := (hN1_iff ((y + m) * w)).mp hx'.2
      have hw_ne : (w 4 ≠ 0 ∨ w 5 ≠ 0) ∨ (w 6 ≠ 0 ∨ w 7 ≠ 0) := by
        by_contra hall; push Not at hall
        exact ((isStepGenerator_iff eE N1 w).mp hw).1 ((hN1_iff w).mpr
          ⟨by rw [hw_lo.1, hw_lo.2.1, hw_lo.2.2.1]; ring, hall.1.1, hall.1.2, hall.2.1, hall.2.2⟩)
      rcases hw_ne with h45 | h67
      · have hpair : w 4 = w 5 ∧ w 4 ≠ 0 ∧ w 6 = 0 ∧ w 7 = 0 := by
          rcases h45 with hw4 | hw5
          · obtain ⟨c, m', hm', hc⟩ := mul_self_mem_of_stepGen (exEjemploMatrix K) hw hw4
            have hm'4 := ((hN1_iff m').mp hm').2
            have h4 := congrFun hc 4; have h5 := congrFun hc 5
            have h6 := congrFun hc 6; have h7 := congrFun hc 7
            rw [stdBasis_mul_self, ofMatrix_add_apply, ofMatrix_smul_apply] at h4 h5 h6 h7
            simp only [exEjemploMatrix_apply, Matrix.cons_val, hm'4.1, hm'4.2.1, hm'4.2.2.1,
              hm'4.2.2.2, add_zero] at h4 h5 h6 h7
            have hc0 : c ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at h4; exact one_ne_zero h4
            exact ⟨mul_left_cancel₀ hc0 (h4.symm.trans h5), hw4,
              (mul_eq_zero.mp h6.symm).resolve_left hc0, (mul_eq_zero.mp h7.symm).resolve_left hc0⟩
          · obtain ⟨c, m', hm', hc⟩ := mul_self_mem_of_stepGen (exEjemploMatrix K) hw hw5
            have hm'4 := ((hN1_iff m').mp hm').2
            have h4 := congrFun hc 4; have h5 := congrFun hc 5
            have h6 := congrFun hc 6; have h7 := congrFun hc 7
            rw [stdBasis_mul_self, ofMatrix_add_apply, ofMatrix_smul_apply] at h4 h5 h6 h7
            simp only [exEjemploMatrix_apply, Matrix.cons_val, hm'4.1, hm'4.2.1, hm'4.2.2.1,
              hm'4.2.2.2, add_zero] at h4 h5 h6 h7
            have hc0 : c ≠ 0 := fun h0 ↦ by
              rw [h0, zero_mul] at h5; exact one_ne_zero (neg_eq_zero.mp h5)
            have heq := mul_left_cancel₀ hc0 (h4.symm.trans h5)
            exact ⟨heq, heq ▸ hw5, (mul_eq_zero.mp h6.symm).resolve_left hc0,
              (mul_eq_zero.mp h7.symm).resolve_left hc0⟩
        have hmul4 := hxw.2.1; rw [exEjemplo_mul_apply] at hmul4
        simp only [exEjemploMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, zero_mul, add_zero, zero_add, one_mul, neg_mul,
          ofMatrix_add_apply, hmN.2.1, hmN.2.2.1, ← hpair.1] at hmul4
        have hy45 : y 4 = y 5 :=
          sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hmul4 :
            w 4 * (y 4 - y 5) = 0)).resolve_left hpair.2.1)
        exact ⟨h012, by simp [ofMatrix_add_apply, hy45, hmN.2.1, hmN.2.2.1],
          by simp [ofMatrix_add_apply, hy_zero_of 6 hpair.2.2.1, hy_zero_of 7 hpair.2.2.2,
            hmN.2.2.2.1, hmN.2.2.2.2]⟩
      · have hpair : w 6 = w 7 ∧ w 6 ≠ 0 ∧ w 4 = 0 ∧ w 5 = 0 := by
          rcases h67 with hw6 | hw7
          · obtain ⟨c, m', hm', hc⟩ := mul_self_mem_of_stepGen (exEjemploMatrix K) hw hw6
            have hm'4 := ((hN1_iff m').mp hm').2
            have h4 := congrFun hc 4; have h5 := congrFun hc 5
            have h6 := congrFun hc 6; have h7 := congrFun hc 7
            rw [stdBasis_mul_self, ofMatrix_add_apply, ofMatrix_smul_apply] at h4 h5 h6 h7
            simp only [exEjemploMatrix_apply, Matrix.cons_val, hm'4.1, hm'4.2.1, hm'4.2.2.1,
              hm'4.2.2.2, add_zero] at h4 h5 h6 h7
            have hc0 : c ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at h6; exact one_ne_zero h6
            exact ⟨mul_left_cancel₀ hc0 (h6.symm.trans h7), hw6,
              (mul_eq_zero.mp h4.symm).resolve_left hc0, (mul_eq_zero.mp h5.symm).resolve_left hc0⟩
          · obtain ⟨c, m', hm', hc⟩ := mul_self_mem_of_stepGen (exEjemploMatrix K) hw hw7
            have hm'4 := ((hN1_iff m').mp hm').2
            have h4 := congrFun hc 4; have h5 := congrFun hc 5
            have h6 := congrFun hc 6; have h7 := congrFun hc 7
            rw [stdBasis_mul_self, ofMatrix_add_apply, ofMatrix_smul_apply] at h4 h5 h6 h7
            simp only [exEjemploMatrix_apply, Matrix.cons_val, hm'4.1, hm'4.2.1, hm'4.2.2.1,
              hm'4.2.2.2, add_zero] at h4 h5 h6 h7
            have hc0 : c ≠ 0 := fun h0 ↦ by
              rw [h0, zero_mul] at h7; exact one_ne_zero (neg_eq_zero.mp h7)
            have heq := mul_left_cancel₀ hc0 (h6.symm.trans h7)
            exact ⟨heq, heq ▸ hw7, (mul_eq_zero.mp h4.symm).resolve_left hc0,
              (mul_eq_zero.mp h5.symm).resolve_left hc0⟩
        have hmul6 := hxw.2.2.2.1; rw [exEjemplo_mul_apply] at hmul6
        simp only [exEjemploMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, zero_mul, add_zero, zero_add, one_mul, neg_mul,
          ofMatrix_add_apply, hmN.2.2.2.1, hmN.2.2.2.2, ← hpair.1] at hmul6
        have hy67 : y 6 = y 7 :=
          sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hmul6 :
            w 6 * (y 6 - y 7) = 0)).resolve_left hpair.2.1)
        exact ⟨h012, by simp [ofMatrix_add_apply, hy_zero_of 4 hpair.2.2.1,
            hy_zero_of 5 hpair.2.2.2, hmN.2.1, hmN.2.2.1],
          by simp [ofMatrix_add_apply, hy67, hmN.2.2.2.1, hmN.2.2.2.2]⟩
  · refine Submodule.span_le.mpr ?_
    have hN1_le_N2 : N1 ≤ supersolvableSeries eE 2 := supersolvableSeries_mono eE (by omega)
    let w₁ : OfMatrix (exEjemploMatrix K) := eE 4 + eE 5
    have hw₁_gen : IsStepGenerator eE N1 w₁ := by
      rw [isStepGenerator_iff_disjoint]
      refine ⟨fun h ↦ by have := ((hN1_iff w₁).mp h).2.1; simp [w₁, ofMatrix_add_apply,
            stdBasis_apply] at this,
        (hN1_iff (w₁ * w₁)).mpr (by
          simp only [exEjemplo_mul_apply, w₁, ofMatrix_add_apply, stdBasis_apply,
            exEjemploMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          norm_num),
        by rw [hN1_supp, Finset.disjoint_left]; intro i hi hmem; rw [mem_support_stdBasis_iff] at hi
           fin_cases i <;> simp [w₁, ofMatrix_add_apply, stdBasis_apply] at hi hmem,
        isTwoSidedIdealSubmodule_of_mul_stdBasis (exEjemploMatrix K) fun z hz i ↦ by
          rcases Submodule.mem_sup.mp hz with ⟨u, hu, m, hm, rfl⟩
          rcases Submodule.mem_span_singleton.mp hu with ⟨r, rfl⟩
          rw [add_mul, smul_mul_assoc]
          refine Submodule.add_mem _ (Submodule.smul_mem _ r ?_)
            (Submodule.mem_sup_right (N1.mul_mem_right hm (eE i)))
          by_cases hi4 : i = 4
          · subst hi4
            exact Submodule.mem_sup.mpr ⟨w₁, Submodule.subset_span rfl, w₁ * eE 4 - w₁,
              (hN1_iff _).mpr (by
                simp only [ofMatrix_sub_apply, exEjemplo_mul_apply, w₁, ofMatrix_add_apply,
                  stdBasis_apply, exEjemploMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val]; norm_num), add_sub_cancel _ _⟩
          · by_cases hi5 : i = 5
            · subst hi5
              exact Submodule.mem_sup.mpr ⟨(-1 : K) • w₁,
                Submodule.smul_mem _ (-1) (Submodule.subset_span rfl), w₁ * eE 5 + w₁,
                (hN1_iff _).mpr (by
                  simp only [ofMatrix_add_apply, exEjemplo_mul_apply, w₁, stdBasis_apply,
                    exEjemploMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                    Matrix.cons_val]; norm_num), by simp [neg_smul]⟩
            · have hzero : w₁ * eE i = 0 := by
                rw [mul_stdBasis_eq_smul_sq,
                  show w₁ i = 0 by simp [w₁, ofMatrix_add_apply, stdBasis_apply, hi4, hi5],
                  zero_smul]
              rw [hzero]; exact Submodule.zero_mem _⟩
    let w₂ : OfMatrix (exEjemploMatrix K) := eE 6 + eE 7
    have hw₂_gen : IsStepGenerator eE N1 w₂ := by
      rw [isStepGenerator_iff_disjoint]
      refine ⟨fun h ↦ by have := ((hN1_iff w₂).mp h).2.2.2.1; simp [w₂, ofMatrix_add_apply,
            stdBasis_apply] at this,
        (hN1_iff (w₂ * w₂)).mpr (by
          simp only [exEjemplo_mul_apply, w₂, ofMatrix_add_apply, stdBasis_apply,
            exEjemploMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          norm_num),
        by rw [hN1_supp, Finset.disjoint_left]; intro i hi hmem; rw [mem_support_stdBasis_iff] at hi
           fin_cases i <;> simp [w₂, ofMatrix_add_apply, stdBasis_apply] at hi hmem,
        isTwoSidedIdealSubmodule_of_mul_stdBasis (exEjemploMatrix K) fun z hz i ↦ by
          rcases Submodule.mem_sup.mp hz with ⟨u, hu, m, hm, rfl⟩
          rcases Submodule.mem_span_singleton.mp hu with ⟨r, rfl⟩
          rw [add_mul, smul_mul_assoc]
          refine Submodule.add_mem _ (Submodule.smul_mem _ r ?_)
            (Submodule.mem_sup_right (N1.mul_mem_right hm (eE i)))
          by_cases hi6 : i = 6
          · subst hi6
            exact Submodule.mem_sup.mpr ⟨w₂, Submodule.subset_span rfl, w₂ * eE 6 - w₂,
              (hN1_iff _).mpr (by
                simp only [ofMatrix_sub_apply, exEjemplo_mul_apply, w₂, ofMatrix_add_apply,
                  stdBasis_apply, exEjemploMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val]; norm_num), add_sub_cancel _ _⟩
          · by_cases hi7 : i = 7
            · subst hi7
              exact Submodule.mem_sup.mpr ⟨(-1 : K) • w₂,
                Submodule.smul_mem _ (-1) (Submodule.subset_span rfl), w₂ * eE 7 + w₂,
                (hN1_iff _).mpr (by
                  simp only [ofMatrix_add_apply, exEjemplo_mul_apply, w₂, stdBasis_apply,
                    exEjemploMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                    Matrix.cons_val]; norm_num), by simp [neg_smul]⟩
            · have hzero : w₂ * eE i = 0 := by
                rw [mul_stdBasis_eq_smul_sq,
                  show w₂ i = 0 by simp [w₂, ofMatrix_add_apply, stdBasis_apply, hi6, hi7],
                  zero_smul]
              rw [hzero]; exact Submodule.zero_mem _⟩
    rintro _ (rfl | rfl | rfl | rfl | rfl)
    · exact hN1_le_N2 ((hN1_iff _).mpr (by simp [ofMatrix_sub_apply, stdBasis_apply]))
    · exact hN1_le_N2 ((hN1_iff _).mpr (by
        simp [ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply]))
    · exact hN1_le_N2 ((hN1_iff _).mpr (by simp [stdBasis_apply]))
    · rw [show (2 : ℕ) = 1 + 1 by rfl, supersolvableSeries_succ]
      exact stepIdeal_le_supersolvableStep eE N1 w₁ hw₁_gen (mem_stepIdeal_self eE hb N1 w₁ hw₁_gen)
    · rw [show (2 : ℕ) = 1 + 1 by rfl, supersolvableSeries_succ]
      exact stepIdeal_le_supersolvableStep eE N1 w₂ hw₂_gen (mem_stepIdeal_self eE hb N1 w₂ hw₂_gen)

/-- **Example `ex:ejemplo` (`frattini_evolution.tex:445-469`)**: in the 8-dimensional evolution
algebra `OfMatrix (exEjemploMatrix K)`, the supersolvable nilradical stabilizes at step 2 as
`span{e₁ - e₀, 2 e₀ + e₂, e₃, e₄ + e₅, e₆ + e₇}` and has full support `Finset.univ`. -/
theorem exEjemplo_snil :
    (supersolvableNilradical K (OfMatrix (exEjemploMatrix K))).toSubmodule =
      Submodule.span K ({eE 1 - eE 0, (2 : K) • eE 0 + eE 2, eE 3, eE 4 + eE 5, eE 6 + eE 7} :
        Set (OfMatrix (exEjemploMatrix K))) ∧
    submoduleSupport eE (supersolvableNilradical K (OfMatrix (exEjemploMatrix K))).toSubmodule =
      Finset.univ := by
  let : FiniteDimensional K (OfMatrix (exEjemploMatrix K)) :=
    finiteDimensional_ofMatrix (exEjemploMatrix K)
  have hN2 := exEjemplo_series_two (K := K)
  have hsupp2 : submoduleSupport eE (supersolvableSeries eE 2).toSubmodule = Finset.univ := by
    ext i; simp only [Finset.mem_univ, iff_true, mem_submoduleSupport_iff]; rw [hN2]
    fin_cases i
    · exact ⟨eE 1 - eE 0, Submodule.subset_span (Set.mem_insert _ _), by
        rw [mem_support_stdBasis_iff]; simp [ofMatrix_sub_apply, stdBasis_apply]⟩
    · exact ⟨eE 1 - eE 0, Submodule.subset_span (Set.mem_insert _ _), by
        rw [mem_support_stdBasis_iff]; simp [ofMatrix_sub_apply, stdBasis_apply]⟩
    · exact ⟨(2 : K) • eE 0 + eE 2,
        Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)), by
        rw [mem_support_stdBasis_iff]; simp [ofMatrix_add_apply, ofMatrix_smul_apply,
          stdBasis_apply]⟩
    · exact ⟨eE 3, Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert _ _))), by rw [mem_support_stdBasis_iff]; simp [stdBasis_apply]⟩
    · exact ⟨eE 4 + eE 5, Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))), by
        rw [mem_support_stdBasis_iff]; simp [ofMatrix_add_apply, stdBasis_apply]⟩
    · exact ⟨eE 4 + eE 5, Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))), by
        rw [mem_support_stdBasis_iff]; simp [ofMatrix_add_apply, stdBasis_apply]⟩
    · exact ⟨eE 6 + eE 7, Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))), by
        rw [mem_support_stdBasis_iff]; simp [ofMatrix_add_apply, stdBasis_apply]⟩
    · exact ⟨eE 6 + eE 7, Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))), by
        rw [mem_support_stdBasis_iff]; simp [ofMatrix_add_apply, stdBasis_apply]⟩
  have hstab : supersolvableSeries eE (2 + 1) = supersolvableSeries eE 2 := by
    rw [supersolvableSeries_succ]
    exact supersolvableStep_eq_self_of_submoduleSupport_eq_univ (exEjemploMatrix K) _ hsupp2
  rw [supersolvableNilradical_eq_supersolvableSeries_of_stabilizes
    eE (isNaturalBasis_stdBasis (exEjemploMatrix K)) hstab]
  exact ⟨hN2, hsupp2⟩

end ExEjemplo

/-! ### 2. Example L485 (`frattini_evolution.tex:485-487`): `nil(E) ≠ snil(E)` -/

section ExNilNeSnil

/-- Structure matrix of the 4-dimensional evolution algebra in Example L485
(`frattini_evolution.tex:485-487`): `e₀² = -e₁² = e₀ + e₁ + e₂ + e₃`, `e₂² = -e₃² = e₀ + e₁`. -/
def exNilNeSnilMatrix (K : Type*) [Ring K] : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of ![
    ![ 1,  1,  1,  1], ![-1, -1, -1, -1],
    ![ 1,  1,  0,  0], ![-1, -1,  0,  0]]

/-- Unfolding characterization of `exNilNeSnilMatrix`. -/
theorem exNilNeSnilMatrix_def (K : Type*) [Ring K] :
    exNilNeSnilMatrix K = Matrix.of ![
      ![ 1,  1,  1,  1], ![-1, -1, -1, -1],
      ![ 1,  1,  0,  0], ![-1, -1,  0,  0]] := by
  rfl

/-- Entrywise evaluation of `exNilNeSnilMatrix`. -/
@[simp, grind =] theorem exNilNeSnilMatrix_apply (K : Type*) [Ring K] (i j : Fin 4) :
    exNilNeSnilMatrix K i j = ![
      ![ 1,  1,  1,  1], ![-1, -1, -1, -1],
      ![ 1,  1,  0,  0], ![-1, -1,  0,  0]] i j := by
  rfl

variable {K : Type*} [Field K]

local notation "eN" => stdBasis (exNilNeSnilMatrix K)

private lemma exNilNeSnil_mul_apply (x y : OfMatrix (exNilNeSnilMatrix K)) (j : Fin 4) :
    (x * y) j =
      exNilNeSnilMatrix K 0 j * (x 0 * y 0) + exNilNeSnilMatrix K 1 j * (x 1 * y 1) +
      exNilNeSnilMatrix K 2 j * (x 2 * y 2) + exNilNeSnilMatrix K 3 j * (x 3 * y 3) := by
  rw [ofMatrix_mul_apply, Fin.sum_univ_four]

private lemma exNilNeSnil_mem_N_iff (x : OfMatrix (exNilNeSnilMatrix K)) :
    x ∈ Submodule.span K ({eN 0 + eN 1, eN 2, eN 3} : Set (OfMatrix (exNilNeSnilMatrix K))) ↔
      x 0 = x 1 := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy => rcases hy with rfl | rfl | rfl <;> simp [ofMatrix_add_apply, stdBasis_apply]
    | zero => simp [ofMatrix_zero_apply]
    | add _ _ _ _ hy hz => simp only [ofMatrix_add_apply]; rw [hy, hz]
    | smul _ _ _ hy => simp only [ofMatrix_smul_apply]; rw [hy]
  · intro h01
    have hx : x = x 0 • (eN 0 + eN 1) + x 2 • eN 2 + x 3 • eN 3 := by
      funext i; fin_cases i <;>
        simp [ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply, h01]
    rw [hx]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
        (Set.mem_insert _ _)))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))

/-- **Example L485 (`frattini_evolution.tex:485-487`)**: the 4-dimensional evolution algebra
`OfMatrix (exNilNeSnilMatrix K)` has a unique maximal nilpotent ideal
`nil(E) = span{e₀ + e₁, e₂, e₃}`, while `snil(E) = ⊥`. -/
theorem exNilNeSnil_props :
    HasUniqueMaximalNilpotentIdeal K (OfMatrix (exNilNeSnilMatrix K)) ∧
      (nilradical K (OfMatrix (exNilNeSnilMatrix K))).toSubmodule =
        Submodule.span K ({eN 0 + eN 1, eN 2, eN 3} : Set (OfMatrix (exNilNeSnilMatrix K))) ∧
      supersolvableNilradical K (OfMatrix (exNilNeSnilMatrix K)) = ⊥ := by
  let : FiniteDimensional K (OfMatrix (exNilNeSnilMatrix K)) :=
    finiteDimensional_ofMatrix (exNilNeSnilMatrix K)
  let Nsub : Submodule K (OfMatrix (exNilNeSnilMatrix K)) :=
    Submodule.span K ({eN 0 + eN 1, eN 2, eN 3} : Set (OfMatrix (exNilNeSnilMatrix K)))
  have hmul_mem_N : ∀ a b : OfMatrix (exNilNeSnilMatrix K), a * b ∈ Nsub := fun a b ↦ by
    rw [exNilNeSnil_mem_N_iff, exNilNeSnil_mul_apply, exNilNeSnil_mul_apply]; simp
  let N : Ideal K (OfMatrix (exNilNeSnilMatrix K)) :=
    Ideal.ofMulMem Nsub (fun a x _ ↦ hmul_mem_N a x) (fun x _ a ↦ hmul_mem_N x a)
  have hN_sub : N.toSubmodule = Nsub := Ideal.toSubmodule_ofMulMem _ _ _
  have hN_mem : ∀ x : OfMatrix (exNilNeSnilMatrix K), x ∈ N ↔ x 0 = x 1 := fun x ↦ by
    rw [← Ideal.mem_toSubmodule, hN_sub]; exact exNilNeSnil_mem_N_iff x
  have hN_nil : NonAssocAlgebra.IsNilpotent K N := by
    refine ⟨3, by omega, eq_bot_iff.mpr ?_⟩
    rw [lowerPower_eq_iSup K N (by omega)]; refine iSup₂_le fun i hi ↦ ?_
    simp only [Finset.mem_Ico] at hi
    have hsq_zero : ∀ u : N, u ∈ lowerPower K N 2 → u.1 2 = 0 ∧ u.1 3 = 0 := fun u hu ↦ by
      rw [lowerPower_two, squareSubmodule_def] at hu
      have hsub : mulSubmodule K (⊤ : Submodule K N) ⊤ ≤
          { carrier := {z : N | z.1 2 = 0 ∧ z.1 3 = 0}
            add_mem' := fun {a b} ha hb ↦
              ⟨by change a.1 2 + b.1 2 = 0; rw [ha.1, hb.1, add_zero],
               by change a.1 3 + b.1 3 = 0; rw [ha.2, hb.2, add_zero]⟩
            zero_mem' := ⟨rfl, rfl⟩
            smul_mem' := fun r {z} hz ↦
              ⟨by change r * z.1 2 = 0; rw [hz.1, mul_zero],
               by change r * z.1 3 = 0; rw [hz.2, mul_zero]⟩ } := by
        rw [mulSubmodule_le_iff]; intro a _ b _
        have ha := (hN_mem a.1).mp a.2; have hb := (hN_mem b.1).mp b.2
        refine ⟨?_, ?_⟩ <;> (change (a.1 * b.1) _ = 0; rw [exNilNeSnil_mul_apply]; simp [ha, hb])
      exact hsub hu
    have hprod_zero : ∀ a b : N, (a.1 2 = 0 ∧ a.1 3 = 0) ∨ (b.1 2 = 0 ∧ b.1 3 = 0) →
        a * b = 0 := fun a b h ↦ Subtype.ext <| funext fun j ↦ by
      have ha := (hN_mem a.1).mp a.2; have hb := (hN_mem b.1).mp b.2
      change (a.1 * b.1) j = 0; rw [exNilNeSnil_mul_apply]
      rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> fin_cases j <;> simp [ha, hb, h2, h3]
    rw [mulSubmodule_le_iff]; intro a ha b hb; rw [Submodule.mem_bot]
    rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
    · exact hprod_zero a b (Or.inr (hsq_zero b hb))
    · exact hprod_zero a b (Or.inl (hsq_zero a ha))
  have hle_N : ∀ I : Ideal K (OfMatrix (exNilNeSnilMatrix K)),
      NonAssocAlgebra.IsNilpotent K I → I ≤ N := by
    intro I hI; by_contra hnot
    have hex : ∃ x ∈ I, x 0 ≠ x 1 := by
      by_contra hall; push Not at hall; exact hnot fun x hx ↦ (hN_mem x).mpr (hall x hx)
    obtain ⟨x, hxI, hx01⟩ := hex
    let v : OfMatrix (exNilNeSnilMatrix K) := eN 0 + eN 1 + eN 2 + eN 3
    let w : OfMatrix (exNilNeSnilMatrix K) := eN 0 + eN 1
    have hvI : v ∈ I := by
      have he0 : eN 0 * eN 0 = v := funext fun j ↦ by
        rw [stdBasis_mul_self]; fin_cases j <;> simp [v, ofMatrix_add_apply, stdBasis_apply]
      have he1 : eN 1 * eN 1 = -v := funext fun j ↦ by
        rw [stdBasis_mul_self, ofMatrix_neg_apply]
        fin_cases j <;> simp [v, ofMatrix_add_apply, stdBasis_apply]
      by_cases hx0 : x 0 ≠ 0
      · have hmul : x * eN 0 ∈ I := I.mul_mem_right hxI (eN 0)
        rw [mul_stdBasis_eq_smul_sq, he0] at hmul
        simpa [inv_smul_smul₀ hx0] using I.smul_mem (x 0)⁻¹ hmul
      · push Not at hx0
        have hx1 : x 1 ≠ 0 := fun h1 ↦ hx01 (hx0.trans h1.symm)
        have hmul : x * eN 1 ∈ I := I.mul_mem_right hxI (eN 1)
        rw [mul_stdBasis_eq_smul_sq, he1, smul_neg, ← neg_smul] at hmul
        have hmul' := I.smul_mem (-x 1)⁻¹ hmul
        rwa [inv_smul_smul₀ (neg_ne_zero.mpr hx1)] at hmul'
    have hwI : w ∈ I := by
      have hve2 : v * eN 2 = w := funext fun j ↦ by
        rw [mul_stdBasis_eq_smul_sq, ofMatrix_smul_apply, stdBasis_mul_self]
        fin_cases j <;> simp [v, w, ofMatrix_add_apply, stdBasis_apply]
      exact hve2 ▸ I.mul_mem_right hvI (eN 2)
    let c : K := x 0 - x 1; let t : K := x 2 - x 3
    have hc0 : c ≠ 0 := sub_ne_zero.mpr hx01
    have hstep_mul : ∀ p q : K, (p • w + q • v) * x = (t * q) • w + (c * (p + q)) • v :=
      fun p q ↦ funext fun j ↦ by
        rw [exNilNeSnil_mul_apply]
        fin_cases j <;>
          simp [v, w, c, t, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply] <;> ring
    have hiter_in : ∀ u ∈ I, ∀ m : ℕ, iterMulRight x u m ∈ I ∧
        ∃ z ∈ rightPower K I (m + 1), (z : OfMatrix (exNilNeSnilMatrix K)) =
          iterMulRight x u m := by
      intro u hu m; induction m with
      | zero =>
        rw [iterMulRight_zero]
        exact ⟨hu, ⟨u, hu⟩, by rw [rightPower_one]; exact Submodule.mem_top, rfl⟩
      | succ m ih =>
        obtain ⟨hmI, z, hz_rp, hzeq⟩ := ih
        rw [iterMulRight_succ]
        refine ⟨I.mul_mem_right hmI x, z * ⟨x, hxI⟩, ?_, ?_⟩
        · rw [rightPower_succ K I (by omega)]; exact mul_mem_mulSubmodule hz_rp Submodule.mem_top
        · change (z : OfMatrix (exNilNeSnilMatrix K)) * x = iterMulRight x u m * x; rw [hzeq]
    obtain ⟨s, hs1, hs_bot⟩ := hI.isRightNilpotent
    have hiter_zero : ∀ u ∈ I, iterMulRight x u (s - 1) = 0 := fun u hu ↦ by
      obtain ⟨_, z, hz_rp, hzeq⟩ := hiter_in u hu (s - 1)
      rw [Nat.sub_add_cancel hs1, hs_bot, Submodule.mem_bot] at hz_rp; rw [← hzeq, hz_rp]; rfl
    have hiter_w_form : ∀ m : ℕ, ∃ p q : K, iterMulRight x w m = p • w + q • v := fun m ↦ by
      induction m with
      | zero => exact ⟨1, 0, by simp [iterMulRight_zero]⟩
      | succ m ih =>
        obtain ⟨p, q, hpq⟩ := ih
        exact ⟨t * q, c * (p + q), by rw [iterMulRight_succ, hpq, hstep_mul]⟩
    have hzero_ex : ∃ m : ℕ, iterMulRight x w m = 0 := ⟨s - 1, hiter_zero w hwI⟩
    classical
    let m₀ := Nat.find hzero_ex
    have hm₀_zero : iterMulRight x w m₀ = 0 := Nat.find_spec hzero_ex
    have hm₀_pos : 0 < m₀ := by
      by_contra h0; have hm0 : m₀ = 0 := by omega
      rw [hm0, iterMulRight_zero] at hm₀_zero; have h := congrFun hm₀_zero 0
      simp only [w, ofMatrix_add_apply, ofMatrix_zero_apply, stdBasis_apply] at h; norm_num at h
    obtain ⟨p, q, hpq⟩ := hiter_w_form (m₀ - 1)
    have hmul0 : (t * q) • w + (c * (p + q)) • v = 0 := by
      rw [← hstep_mul, ← hpq, ← iterMulRight_succ, Nat.sub_add_cancel hm₀_pos, hm₀_zero]
    have h0eq : t * q + c * (p + q) = 0 := by
      simpa [v, w, ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_zero_apply,
        stdBasis_apply] using congrFun hmul0 0
    have h2eq : c = 0 ∨ p + q = 0 := by
      simpa [v, w, ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_zero_apply,
        stdBasis_apply] using congrFun hmul0 2
    have hpq0 : p + q = 0 := h2eq.resolve_left hc0
    have hcpq : c * (p + q) = 0 := mul_eq_zero.mpr h2eq
    have hq0 : q ≠ 0 := fun hqz ↦ Nat.find_min hzero_ex (by omega : m₀ - 1 < m₀) <| by
      rw [hpq, show p = 0 by linear_combination hpq0 - hqz, hqz, zero_smul, zero_smul, add_zero]
    have ht0 : t = 0 :=
      (mul_eq_zero.mp (by linear_combination h0eq - hcpq : t * q = 0)).resolve_right hq0
    have hiter_v : ∀ m : ℕ, iterMulRight x v m = c ^ m • v := fun m ↦ by
      induction m with
      | zero => simp [iterMulRight_zero]
      | succ m ih =>
        rw [iterMulRight_succ, ih, smul_mul_assoc,
          show v * x = c • v by simpa [ht0] using hstep_mul 0 1, smul_smul, pow_succ]
    have hvs0 : c = 0 ∧ ¬s - 1 = 0 := by
      simpa [v, ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_zero_apply,
        stdBasis_apply] using congrFun ((hiter_v (s - 1)).symm.trans (hiter_zero v hvI)) 0
    exact hc0 hvs0.1
  have hN_max : IsMaximalNilpotentIdeal K (OfMatrix (exNilNeSnilMatrix K)) N :=
    (isMaximalNilpotentIdeal_iff K _ N).mpr ⟨hN_nil, fun J hJ hNJ ↦ le_antisymm (hle_N J hJ) hNJ⟩
  have huniq : HasUniqueMaximalNilpotentIdeal K (OfMatrix (exNilNeSnilMatrix K)) :=
    (hasUniqueMaximalNilpotentIdeal_iff K _).mpr ⟨N, hN_max, fun M hM ↦
      (((isMaximalNilpotentIdeal_iff K _ M).mp hM).2 N hN_nil
        (hle_N M ((isMaximalNilpotentIdeal_iff K _ M).mp hM).1)).symm⟩
  have hnil : (nilradical K (OfMatrix (exNilNeSnilMatrix K))).toSubmodule = Nsub := by
    rw [nilradical_eq_of_isMaximalNilpotentIdeal huniq hN_max, hN_sub]
  have hsnil : supersolvableNilradical K (OfMatrix (exNilNeSnilMatrix K)) = ⊥ := by
    have hstab : supersolvableSeries eN (0 + 1) = supersolvableSeries eN 0 := by
      rw [supersolvableSeries_succ, supersolvableSeries_zero, supersolvableStep_def, bot_sup_eq]
      refine le_antisymm (sSup_le ?_) bot_le
      rintro _ ⟨w, hw, rfl⟩; exfalso
      have hw0 : w ≠ 0 := fun h0 ↦
        ((isStepGenerator_iff eN ⊥ w).mp hw).1
          (h0 ▸ (⊥ : Ideal K (OfMatrix (exNilNeSnilMatrix K))).zero_mem)
      by_cases h01 : w 0 ≠ 0 ∨ w 1 ≠ 0
      · obtain ⟨c, hc⟩ : ∃ c : K, eN 0 * eN 0 = c • w := by
          rcases h01 with h0 | h1
          · exact mul_self_mem_of_stepGen_bot (exNilNeSnilMatrix K) hw h0
          · obtain ⟨c, hc⟩ := mul_self_mem_of_stepGen_bot (exNilNeSnilMatrix K) hw h1
            refine ⟨-c, funext fun j ↦ ?_⟩
            have h1j := congrFun hc j; rw [stdBasis_mul_self, ofMatrix_smul_apply] at h1j ⊢
            have hrow : exNilNeSnilMatrix K 0 j = -exNilNeSnilMatrix K 1 j := by
              fin_cases j <;> simp
            rw [hrow, h1j]; ring
        obtain ⟨d, hwd, hd0⟩ := mem_span_of_mul_self_eq_smul hc (i := 0) (by
          rw [stdBasis_mul_self]; simp)
        have hw2 : w 2 ≠ 0 := by rw [hwd, ofMatrix_smul_apply, stdBasis_mul_self]; simp [hd0]
        obtain ⟨c', hc'⟩ := mul_self_mem_of_stepGen_bot (exNilNeSnilMatrix K) hw hw2
        have h0' := congrFun hc' 0; have h2' := congrFun hc' 2
        rw [hwd, ofMatrix_smul_apply, ofMatrix_smul_apply, stdBasis_mul_self,
          stdBasis_mul_self] at h0' h2'
        simp only [exNilNeSnilMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val,
          mul_one] at h0' h2'
        exact one_ne_zero (h0'.trans h2'.symm)
      · push Not at h01
        have h23 : w 2 ≠ 0 ∨ w 3 ≠ 0 := by
          by_contra hall; push Not at hall
          exact hw0 (funext fun j ↦ by
            rw [ofMatrix_zero_apply]; fin_cases j <;> simp [h01.1, h01.2, hall.1, hall.2])
        obtain ⟨c, hc⟩ : ∃ c : K, eN 2 * eN 2 = c • w := by
          rcases h23 with h2 | h3
          · exact mul_self_mem_of_stepGen_bot (exNilNeSnilMatrix K) hw h2
          · obtain ⟨c, hc⟩ := mul_self_mem_of_stepGen_bot (exNilNeSnilMatrix K) hw h3
            refine ⟨-c, funext fun j ↦ ?_⟩
            have h3j := congrFun hc j; rw [stdBasis_mul_self, ofMatrix_smul_apply] at h3j ⊢
            have hrow : exNilNeSnilMatrix K 2 j = -exNilNeSnilMatrix K 3 j := by
              fin_cases j <;> simp
            rw [hrow, h3j]; ring
        have h0' := congrFun hc 0
        rw [stdBasis_mul_self, ofMatrix_smul_apply, h01.1, mul_zero] at h0'; simp at h0'
    rw [supersolvableNilradical_eq_supersolvableSeries_of_stabilizes
      eN (isNaturalBasis_stdBasis (exNilNeSnilMatrix K)) hstab, supersolvableSeries_zero]
  exact ⟨huniq, hnil, hsnil⟩

end ExNilNeSnil

end Papers.arxiv_2507_01935
