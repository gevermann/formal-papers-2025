module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang-dong Hou, Shujun Zhao, "On a
   Conjecture About the Sum-Freedom of the Binary Multiplicative Inverse Function",
   arXiv:2504.21805, https://arxiv.org/abs/2504.21805. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21805.MooreCriteria

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Evaluation Criteria and Moore Determinant Degrees

This module formalizes Bullets 1–3 of Section 3 from Xiang-dong Hou and Shujun Zhao,
*"On a Conjecture About the Sum-Freedom of the Binary Multiplicative Inverse Function"*
(`arXiv:2504.21805`):

1. **Evaluation criteria (Section 3, Bullets 1–2)**:
   `linearIndependent_iff_aeval_mooreDelta_ne_zero` and
   `nonZeroSumBasis_iff_aeval_mooreDeltaSkip_ne_zero`.
2. **Specialization matrix API**:
   `deltaSkipMatrix`, `deltaSkipMatrix_apply`, and `deltaSkipSpec_eq_det`.
3. **Total degree of specialized Moore determinants (Section 3, Bullet 3)**:
   `totalDegree_deltaSpec`, showing $\deg \Delta(X_0, \dots, X_{k-1}, u_0, \dots, u_{l-1}) =
   2^{k + l} - 2^l$ whenever $u_0, \dots, u_{l-1}$ are $\mathbb{F}_2$-linearly independent.

## Main declarations

* `Papers.arxiv_2504_21805.linearIndependent_iff_aeval_mooreDelta_ne_zero`
* `Papers.arxiv_2504_21805.nonZeroSumBasis_iff_aeval_mooreDeltaSkip_ne_zero`
* `Papers.arxiv_2504_21805.deltaSkipMatrix`
* `Papers.arxiv_2504_21805.deltaSkipMatrix_apply`
* `Papers.arxiv_2504_21805.deltaSkipSpec_eq_det`
* `Papers.arxiv_2504_21805.totalDegree_deltaSpec`

## Source correspondence

* `main.tex` (`arXiv:2504.21805`):
  * Section 3, eq. `\eqref{3.1}` and Bullets 1–3 (`linearIndependent_iff_aeval_mooreDelta_ne_zero`,
    `nonZeroSumBasis_iff_aeval_mooreDeltaSkip_ne_zero`, `totalDegree_deltaSpec`).

## Formalization Notes

None.
-/

public section

open MvPolynomial

namespace Papers.arxiv_2504_21805

private lemma zmod_two_eq_one_of_ne_zero {c : ZMod 2} (hc : c ≠ 0) : c = 1 := by
  fin_cases c
  · exact False.elim (hc rfl)
  · rfl

/-! ### 1. Linear-Independence and Non-Zero-Sum Evaluations (Section 3, Bullets 1–2) -/

section EvaluationCriteria

private lemma sum_fin_split_at {M : Type*} [AddCommMonoid M] (k : ℕ) (j : Fin k)
    (f : Fin k → M) :
    ∑ i : Fin k, f i =
      f j + ∑ r : Fin j, f (Fin.castLT r (r.is_lt.trans j.is_lt)) +
        ∑ i ∈ Finset.filter (fun i : Fin k ↦ (j : ℕ) < (i : ℕ)) Finset.univ, f i := by
  classical
  have hsplit : (Finset.univ : Finset (Fin k)) =
      insert j (Finset.filter (fun i : Fin k ↦ (i : ℕ) < (j : ℕ)) Finset.univ) ∪
        Finset.filter (fun i : Fin k ↦ (j : ℕ) < (i : ℕ)) Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and, true_iff]
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl (Fin.ext h))
    · exact Or.inr h
  have hdisj :
      Disjoint
        (insert j (Finset.filter (fun i : Fin k ↦ (i : ℕ) < (j : ℕ)) Finset.univ))
        (Finset.filter (fun i : Fin k ↦ (j : ℕ) < (i : ℕ)) Finset.univ) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    rcases hi1 with rfl | hi1 <;> omega
  have hj_not : j ∉ Finset.filter (fun i : Fin k ↦ (i : ℕ) < (j : ℕ)) Finset.univ := by
    simp
  conv_lhs => rw [hsplit]
  rw [Finset.sum_union hdisj, Finset.sum_insert hj_not]
  congr 1
  congr 1
  refine (Finset.sum_bij (fun (r : Fin j) _ ↦ Fin.castLT r (r.is_lt.trans j.is_lt))
    (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.is_lt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

/-- **Section 3, Bullet 1**: $v_0, \dots, v_{k-1} \in K$ are linearly independent over
$\mathbb{F}_2$ if and only if $\Delta(v_0, \dots, v_{k-1}) \ne 0$. -/
theorem linearIndependent_iff_aeval_mooreDelta_ne_zero {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {k : ℕ} (v : Fin k → K) :
    LinearIndependent (ZMod 2) v ↔ MvPolynomial.aeval v (mooreDelta k) ≠ 0 := by
  have : CharP K 2 := charP_of_injective_ringHom (RingHom.injective (algebraMap (ZMod 2) K)) 2
  rw [mooreDelta_def, MvPolynomial.mooreDetPoly_eq_prod (ZMod 2) k, map_prod,
    Finset.prod_ne_zero_iff]
  simp_rw [map_prod, Finset.prod_ne_zero_iff, map_add, map_sum, map_smul, aeval_X,
    Algebra.smul_def]
  constructor
  · intro hv j _ c _ h0
    let g : Fin k → ZMod 2 := fun i ↦
      if h : (i : ℕ) < (j : ℕ) then c ⟨i, h⟩ else if i = j then 1 else 0
    have hsum : ∑ i : Fin k, g i • v i = 0 := by
      have hhi :
          (∑ i ∈ Finset.filter (fun i : Fin k ↦ (j : ℕ) < (i : ℕ)) Finset.univ, g i • v i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hgt := (Finset.mem_filter.mp hi).2
          have hnot : ¬ (i : ℕ) < (j : ℕ) := by omega
          simp only [g, dite_eq_right hnot, ite_eq_right (Fin.ne_of_gt hgt), zero_smul]
      rw [sum_fin_split_at k j, hhi, add_zero]
      have hsub :
          (∑ r : Fin j, g (Fin.castLT r (r.is_lt.trans j.is_lt)) •
              v (Fin.castLT r (r.is_lt.trans j.is_lt))) =
            ∑ r : Fin j,
              algebraMap (ZMod 2) K (c r) * v (Fin.castLT r (r.is_lt.trans j.is_lt)) :=
        Finset.sum_congr rfl fun r _ ↦ by
          dsimp only [g]
          rw [dite_eq_left (show (Fin.castLT r (r.is_lt.trans j.is_lt) : ℕ) < (j : ℕ) from r.is_lt),
            Algebra.smul_def]
          rfl
      rw [show g j • v j = v j by simp [g], hsub]
      exact h0
    have hgj0 := Fintype.linearIndependent_iff.mp hv g hsum j
    simp [g] at hgj0
  · intro hprod
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hg0
    obtain ⟨j, hj⟩ : ∃ j : Fin k, g j ≠ 0 := by
      by_contra! hall
      exact hg0 hall
    let S : Finset (Fin k) := Finset.univ.filter fun j ↦ g j ≠ 0
    obtain ⟨j, hjS, hjmax⟩ := Finset.exists_max_image S (fun j : Fin k ↦ (j : ℕ))
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    have hgj1 : g j = 1 := zmod_two_eq_one_of_ne_zero (Finset.mem_filter.mp hjS).2
    let c : Fin j → ZMod 2 := fun r ↦ g (Fin.castLT r (r.is_lt.trans j.is_lt))
    refine hprod j (Finset.mem_univ _) c (Finset.mem_univ _) ?_
    rw [sum_fin_split_at k j] at hg
    have hzero_hi :
        (∑ i ∈ Finset.filter (fun i : Fin k ↦ (j : ℕ) < (i : ℕ)) Finset.univ, g i • v i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hgt := (Finset.mem_filter.mp hi).2
        have hgi0 : g i = 0 := by
          by_contra hne
          have hle := hjmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          omega
        simp [hgi0]
    rw [hzero_hi, add_zero, hgj1, one_smul] at hg
    simpa [c, Algebra.smul_def] using hg

/-- **Section 3, Bullet 2**: for $k \ge 1$, $v_0, \dots, v_{k-1} \in K$ form a basis of a non
zero-sum subspace of $K$ if and only if $\Delta_1(v_0, \dots, v_{k-1}) \ne 0$. -/
theorem nonZeroSumBasis_iff_aeval_mooreDeltaSkip_ne_zero
    {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {k : ℕ} (hk : 1 ≤ k) (v : Fin k → K) :
    (LinearIndependent (ZMod 2) v ∧
        ¬ FiniteField.IsZeroSumSubspace (Submodule.span (ZMod 2) (Set.range v))) ↔
      MvPolynomial.aeval v (mooreDeltaSkip k ⟨1, Nat.succ_le_succ hk⟩) ≠ 0 := by
  rw [mooreDeltaSkip_one_eq k hk, map_mul, mul_ne_zero_iff,
    ← linearIndependent_iff_aeval_mooreDelta_ne_zero v]
  refine and_congr_right fun hv ↦ ?_
  rw [not_iff_not]
  exact theorem_2_4_of_linearIndependent hk hv

/-- Specialization matrix whose determinant is $\Delta_i(X_0, \dots, X_{k-1}, u_0, \dots, u_{l-1})$
in $K[X_0, \dots, X_{k-1}]$. -/
noncomputable def deltaSkipMatrix {K : Type*} [CommRing K]
    (k l : ℕ) (i : Fin (k + l + 1)) (u : Fin l → K) :
    Matrix (Fin (k + l)) (Fin (k + l)) (MvPolynomial (Fin k) K) :=
  Matrix.of fun (r c : Fin (k + l)) ↦
    Fin.addCases
      (fun j : Fin k ↦ (X j : MvPolynomial (Fin k) K) ^ (2 ^ (i.succAbove r : ℕ)))
      (fun s : Fin l ↦ C (u s ^ (2 ^ (i.succAbove r : ℕ))))
      c

@[simp]
theorem deltaSkipMatrix_apply {K : Type*} [CommRing K]
    (k l : ℕ) (i : Fin (k + l + 1)) (u : Fin l → K) (r c : Fin (k + l)) :
    deltaSkipMatrix k l i u r c =
      Fin.addCases
        (fun j : Fin k ↦ (X j : MvPolynomial (Fin k) K) ^ (2 ^ (i.succAbove r : ℕ)))
        (fun s : Fin l ↦ C (u s ^ (2 ^ (i.succAbove r : ℕ))))
        c := by
  rfl

/-- Determinant expression for `deltaSkipSpec k l i u`. -/
theorem deltaSkipSpec_eq_det {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (k l : ℕ) (i : Fin (k + l + 1)) (u : Fin l → K) :
    deltaSkipSpec k l i u = (deltaSkipMatrix k l i u).det := by
  rw [deltaSkipSpec_def, mooreDeltaSkip_def, ← AlgHom.coe_toRingHom (specAlgHom k l u),
    RingHom.map_det]
  congr 1
  ext r c
  refine Fin.addCases (fun j ↦ ?_) (fun s ↦ ?_) c <;> simp

end EvaluationCriteria

/-! ### 2. Total Degree of Specialized Moore Determinants (Section 3, Bullet 3) -/

section MooreTotalDegree

private lemma nat_pow_two_sub_sum {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, 2 ^ i = 2 ^ b - 2 ^ a := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b := by omega
      rw [Finset.sum_Ico_succ_top hab', ih hab', pow_succ]
      have hle : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hab'
      omega

private lemma sum_fin_pow_two (m : ℕ) : (∑ i : Fin m, 2 ^ (i : ℕ)) = 2 ^ m - 1 := by
  have hsum_range : (∑ i : Fin m, 2 ^ (i : ℕ)) = ∑ i ∈ Finset.Ico 0 m, 2 ^ i :=
    Finset.sum_bij (fun (i : Fin m) _ ↦ (i : ℕ))
      (fun i _ ↦ Finset.mem_Ico.mpr ⟨Nat.zero_le _, i.is_lt⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun i hi ↦ ⟨⟨i, (Finset.mem_Ico.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_range, nat_pow_two_sub_sum (Nat.zero_le m), pow_zero]

private lemma prod_ne_zero_and_totalDegree_eq_sum {ι σ K : Type*} [Field K]
    (s : Finset ι) (f : ι → MvPolynomial σ K) (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i) ≠ 0 ∧ (∏ i ∈ s, f i).totalDegree = ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hs := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have ha0 := hf a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact ⟨mul_ne_zero ha0 hs.1,
      (totalDegree_mul_of_isDomain ha0 hs.1).trans (congrArg ((f a).totalDegree + ·) hs.2)⟩

private lemma deltaSpec_linearFactor_ne_zero_and_deg {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (k l : ℕ) {u : Fin l → K} (hu : LinearIndependent (ZMod 2) u)
    (m : Fin (k + l)) (v : Fin m → ZMod 2) :
    let L : MvPolynomial (Fin k) K :=
      specAlgHom k l u (X m + ∑ j : Fin m, v j • X (Fin.castLT j (j.is_lt.trans m.is_lt)))
    L ≠ 0 ∧
      L.totalDegree =
        if (m : ℕ) < k ∨ ∃ (j : Fin k) (hj : (j : ℕ) < (m : ℕ)), v ⟨j, hj⟩ ≠ 0
        then 1 else 0 := by
  classical
  intro L
  have hdeg_le : L.totalDegree ≤ 1 := by
    dsimp only [L]
    rw [map_add, map_sum]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine Fin.addCases (fun j ↦ ?_) (fun r ↦ ?_) m <;> simp
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦ ?_)
      rw [map_smul]
      refine (totalDegree_smul_le _ _).trans ?_
      refine Fin.addCases (fun j' ↦ ?_) (fun r ↦ ?_)
          (Fin.castLT j (j.is_lt.trans m.is_lt)) <;> simp
  have hcoeff_single : ∀ (j₀ : Fin k),
      ((m : ℕ) ≠ (j₀ : ℕ) → ∃ hj₀ : (j₀ : ℕ) < (m : ℕ), v ⟨j₀, hj₀⟩ = 1) →
      L.coeff (Finsupp.single j₀ 1) = 1 := fun j₀ hj₀_spec ↦ by
    dsimp only [L]
    have hadd : ∀ p q : MvPolynomial (Fin k) K,
        (p + q).coeff (Finsupp.single j₀ 1) =
          p.coeff (Finsupp.single j₀ 1) + q.coeff (Finsupp.single j₀ 1) :=
      fun p q ↦ (coeffAddMonoidHom (Finsupp.single j₀ 1)).map_add p q
    rw [map_add, hadd]
    rcases lt_or_ge (m : ℕ) k with hmk | hmk
    · have hm_eq : m = Fin.castAdd l ⟨m, hmk⟩ := Fin.ext rfl
      by_cases hj₀_eq : (⟨m, hmk⟩ : Fin k) = j₀
      · have hm_eq' : m = Fin.castAdd l j₀ := hm_eq.trans (congrArg (Fin.castAdd l) hj₀_eq)
        have h1 : (specAlgHom k l u (X m)).coeff (Finsupp.single j₀ 1) = 1 := by
          rw [hm_eq', specAlgHom_X_castAdd]
          simp [coeff_X]
        have h2 :
            (specAlgHom k l u
                (∑ j : Fin m, v j • X (Fin.castLT j (j.is_lt.trans m.is_lt)))).coeff
              (Finsupp.single j₀ 1) = 0 := by
          rw [map_sum, coeff_sum]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hjk : (j : ℕ) < k := j.is_lt.trans hmk
          have hcj : Fin.castLT j (j.is_lt.trans m.is_lt) = Fin.castAdd l ⟨j, hjk⟩ :=
            Fin.ext rfl
          have hne : (⟨j, hjk⟩ : Fin k) ≠ j₀ := fun h ↦ by
            have h1' : (j : ℕ) = (j₀ : ℕ) := congrArg Fin.val h
            have h2' : (m : ℕ) = (j₀ : ℕ) := congrArg Fin.val hj₀_eq
            have hj_lt := j.is_lt
            omega
          rw [map_smul, hcj, specAlgHom_X_castAdd, Algebra.smul_def, algebraMap_apply,
            coeff_C_mul]
          simp [coeff_X, Finsupp.single_eq_single_iff, hne]
        rw [h1, h2, add_zero]
      · have hne_val : (m : ℕ) ≠ (j₀ : ℕ) := fun h ↦ hj₀_eq (Fin.ext h)
        obtain ⟨hj₀, hvj₀⟩ := hj₀_spec hne_val
        have hcast_eq :
            Fin.castLT (⟨j₀, hj₀⟩ : Fin m) (hj₀.trans m.is_lt) = Fin.castAdd l j₀ :=
          Fin.ext rfl
        have h1 : (specAlgHom k l u (X m)).coeff (Finsupp.single j₀ 1) = 0 := by
          rw [hm_eq, specAlgHom_X_castAdd]
          simp [coeff_X, Finsupp.single_eq_single_iff, hj₀_eq]
        have h2 :
            (specAlgHom k l u
                (∑ j : Fin m, v j • X (Fin.castLT j (j.is_lt.trans m.is_lt)))).coeff
              (Finsupp.single j₀ 1) = 1 := by
          rw [map_sum, coeff_sum, Finset.sum_eq_single ⟨j₀, hj₀⟩]
          · rw [map_smul, hcast_eq, specAlgHom_X_castAdd, Algebra.smul_def, algebraMap_apply,
              coeff_C_mul, hvj₀, map_one, one_mul]
            simp [coeff_X]
          · intro j _ hne
            have hjk : (j : ℕ) < k := j.is_lt.trans hmk
            have hcj : Fin.castLT j (j.is_lt.trans m.is_lt) = Fin.castAdd l ⟨j, hjk⟩ :=
              Fin.ext rfl
            have hne' : (⟨j, hjk⟩ : Fin k) ≠ j₀ := fun h ↦
              hne (Fin.ext (by simpa using congrArg Fin.val h))
            rw [map_smul, hcj, specAlgHom_X_castAdd, Algebra.smul_def, algebraMap_apply,
              coeff_C_mul]
            simp [coeff_X, Finsupp.single_eq_single_iff, hne']
          · exact fun h ↦ False.elim (h (Finset.mem_univ _))
        rw [h1, zero_add, h2]
    · have hne_val : (m : ℕ) ≠ (j₀ : ℕ) := by
        have := j₀.is_lt
        omega
      obtain ⟨hj₀, hvj₀⟩ := hj₀_spec hne_val
      have hcast_eq :
          Fin.castLT (⟨j₀, hj₀⟩ : Fin m) (hj₀.trans m.is_lt) = Fin.castAdd l j₀ :=
        Fin.ext rfl
      obtain ⟨s, rfl⟩ : ∃ s : Fin l, m = Fin.natAdd k s :=
        ⟨⟨(m : ℕ) - k, by omega⟩, Fin.ext (by simp [hmk])⟩
      have h1 : (specAlgHom k l u (X (Fin.natAdd k s))).coeff (Finsupp.single j₀ 1) = 0 := by
        rw [specAlgHom_X_natAdd, coeff_C,
          ite_eq_right (fun h ↦ Finsupp.single_ne_zero.mpr Nat.one_ne_zero h.symm)]
      have h2 :
          (specAlgHom k l u
              (∑ j : Fin (Fin.natAdd k s),
                v j • X (Fin.castLT j (j.is_lt.trans (Fin.natAdd k s).is_lt)))).coeff
            (Finsupp.single j₀ 1) = 1 := by
        rw [map_sum, coeff_sum, Finset.sum_eq_single ⟨j₀, hj₀⟩]
        · rw [map_smul, hcast_eq, specAlgHom_X_castAdd, Algebra.smul_def, algebraMap_apply,
            coeff_C_mul, hvj₀, map_one, one_mul]
          simp [coeff_X]
        · intro j _ hne
          rw [map_smul, Algebra.smul_def, algebraMap_apply, coeff_C_mul]
          rcases lt_or_ge (j : ℕ) k with hjk | hjk
          · have hcj : Fin.castLT j (j.is_lt.trans (Fin.natAdd k s).is_lt) =
                Fin.castAdd l ⟨j, hjk⟩ := Fin.ext rfl
            have hne' : (⟨j, hjk⟩ : Fin k) ≠ j₀ := fun h ↦
              hne (Fin.ext (by simpa using congrArg Fin.val h))
            rw [hcj, specAlgHom_X_castAdd]
            simp [coeff_X, Finsupp.single_eq_single_iff, hne']
          · obtain ⟨r, hr⟩ : ∃ r : Fin l, (j : ℕ) = k + (r : ℕ) :=
              ⟨⟨(j : ℕ) - k, by omega⟩, by simp; omega⟩
            have hcj : Fin.castLT j (j.is_lt.trans (Fin.natAdd k s).is_lt) =
                Fin.natAdd k r := Fin.ext (by simp [hr])
            rw [hcj, specAlgHom_X_natAdd, coeff_C,
              ite_eq_right (fun h ↦ Finsupp.single_ne_zero.mpr Nat.one_ne_zero h.symm), mul_zero]
        · exact fun h ↦ False.elim (h (Finset.mem_univ _))
      rw [h1, zero_add, h2]
  by_cases hex : (m : ℕ) < k ∨ ∃ (j : Fin k) (hj : (j : ℕ) < (m : ℕ)), v ⟨j, hj⟩ ≠ 0
  · rw [ite_eq_left hex]
    obtain ⟨j₀, hcoeff⟩ : ∃ j₀ : Fin k, L.coeff (Finsupp.single j₀ 1) = 1 := by
      rcases hex with hmk | ⟨j₀, hj₀, hvj₀⟩
      · exact ⟨⟨m, hmk⟩, hcoeff_single ⟨m, hmk⟩ fun hne ↦ False.elim (hne rfl)⟩
      · exact ⟨j₀, hcoeff_single j₀ fun _ ↦ ⟨hj₀, zmod_two_eq_one_of_ne_zero hvj₀⟩⟩
    have hL_ne : L ≠ 0 := fun h0 ↦ by
      rw [h0, AddMonoidAlgebra.coeff_zero] at hcoeff
      exact zero_ne_one hcoeff
    have hdeg_ge : 1 ≤ L.totalDegree := by
      have hmem : Finsupp.single j₀ 1 ∈ L.support :=
        mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)
      simpa using MvPolynomial.le_totalDegree hmem
    exact ⟨hL_ne, le_antisymm hdeg_le hdeg_ge⟩
  · rw [ite_eq_right hex]
    push Not at hex
    rcases hex with ⟨hm_ge, hex⟩
    obtain ⟨s, rfl⟩ : ∃ s : Fin l, m = Fin.natAdd k s :=
      ⟨⟨(m : ℕ) - k, by omega⟩, Fin.ext (by simp [hm_ge])⟩
    let c : Fin l → ZMod 2 := fun r ↦
      if h : (r : ℕ) < (s : ℕ) then v ⟨k + r, by simp; omega⟩
      else if r = s then 1 else 0
    have hc_ne : c ≠ 0 := fun h ↦ by
      have hs1 : c s = 1 := by simp [c]
      rw [h] at hs1
      exact one_ne_zero hs1.symm
    have hcomb : ∑ r : Fin l, c r • u r ≠ 0 :=
      fun h0 ↦ hc_ne (funext fun r ↦ Fintype.linearIndependent_iff.mp hu c h0 r)
    have hL_eq : L = C (∑ r : Fin l, c r • u r) := by
      dsimp only [L]
      rw [map_add, specAlgHom_X_natAdd]
      have hsum_eq :
          specAlgHom k l u
              (∑ j : Fin (Fin.natAdd k s),
                v j • X (Fin.castLT j (j.is_lt.trans (Fin.natAdd k s).is_lt))) =
            C (∑ r ∈ Finset.univ.filter (fun r : Fin l ↦ r.val < s.val), c r • u r) := by
        rw [map_sum]
        have hfin : (Fin.natAdd k s : ℕ) = k + (s : ℕ) := by simp
        let g : Fin (Fin.natAdd k s) → MvPolynomial (Fin k) K := fun j ↦
          specAlgHom k l u (v j • X (Fin.castLT j (j.is_lt.trans (Fin.natAdd k s).is_lt)))
        refine (Fintype.sum_equiv (finCongr hfin) g (g ∘ finCongr hfin.symm)
          (fun j ↦ by simp)).trans ?_
        rw [Fin.sum_univ_add]
        have hleft0 : (∑ x : Fin k, (g ∘ finCongr hfin.symm) (Fin.castAdd (s : ℕ) x)) = 0 := by
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          dsimp only [Function.comp_apply, g]
          have hvx : v (finCongr hfin.symm (Fin.castAdd (s : ℕ) x)) = 0 :=
            hex x (by simp; omega)
          rw [hvx, zero_smul, map_zero]
        rw [hleft0, zero_add, map_sum]
        refine Finset.sum_bij (fun (r : Fin s) _ ↦ (⟨r, r.is_lt.trans s.is_lt⟩ : Fin l))
          (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.is_lt⟩)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun r hr ↦ ⟨⟨r, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun r _ ↦ ?_)
        dsimp only [Function.comp_apply, g]
        have hv_eq :
            v (finCongr hfin.symm (Fin.natAdd k r)) =
              c ⟨r, r.is_lt.trans s.is_lt⟩ := by
          dsimp only [c]
          rw [dite_eq_left r.is_lt]
          rfl
        have hnat :
            Fin.castLT (finCongr hfin.symm (Fin.natAdd k r))
                ((finCongr hfin.symm (Fin.natAdd k r)).is_lt.trans (Fin.natAdd k s).is_lt) =
              Fin.natAdd k ⟨r, r.is_lt.trans s.is_lt⟩ := by
          ext
          simp
        rw [hv_eq, hnat, map_smul, specAlgHom_X_natAdd]
        simp [Algebra.smul_def, algebraMap_apply]
      rw [hsum_eq, ← map_add]
      congr 1
      have hsplit : (Finset.univ : Finset (Fin l)) =
          insert s (Finset.univ.filter (fun r : Fin l ↦ r.val < s.val)) ∪
            Finset.univ.filter (fun r : Fin l ↦ s.val < r.val) := by
        ext r
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
          true_and, true_iff]
        rcases lt_trichotomy (r : ℕ) (s : ℕ) with h | h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl (Fin.ext h))
        · exact Or.inr h
      have hdisj :
          Disjoint
            (insert s (Finset.univ.filter (fun r : Fin l ↦ r.val < s.val)))
            (Finset.univ.filter (fun r : Fin l ↦ s.val < r.val)) := by
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
        rcases hr1 with rfl | hr1 <;> omega
      have hs_not : s ∉ Finset.univ.filter (fun r : Fin l ↦ r.val < s.val) := by
        simp
      have hzero_hi :
          ∑ r ∈ Finset.univ.filter (fun r : Fin l ↦ s.val < r.val), c r • u r = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          have hgt : (s : ℕ) < (r : ℕ) := (Finset.mem_filter.mp hr).2
          have hnot : ¬ (r : ℕ) < (s : ℕ) := by omega
          simp only [c, dite_eq_right hnot, ite_eq_right (Fin.ne_of_gt hgt), zero_smul]
      conv_rhs => rw [hsplit]
      rw [Finset.sum_union hdisj, Finset.sum_insert hs_not, hzero_hi, add_zero,
        show c s • u s = u s by simp [c], add_comm]
    rw [hL_eq]
    exact ⟨C_ne_zero.mpr hcomb, totalDegree_C _⟩

/-- **Section 3, Bullet 3**: if $u_0, \dots, u_{l-1} \in K$ are linearly independent over
$\mathbb{F}_2$, then $\Delta(X_0, \dots, X_{k-1}, u_0, \dots, u_{l-1})$ is nonzero and has total
degree $2^{k + l} - 2^l$. -/
theorem totalDegree_deltaSpec {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (k l : ℕ) {u : Fin l → K} (hu : LinearIndependent (ZMod 2) u) :
    deltaSpec k l u ≠ 0 ∧ (deltaSpec k l u).totalDegree = 2 ^ (k + l) - 2 ^ l := by
  classical
  let L : ∀ (m : Fin (k + l)), (Fin m → ZMod 2) → MvPolynomial (Fin k) K := fun m v ↦
    specAlgHom k l u (X m + ∑ j : Fin m, v j • X (Fin.castLT j (j.is_lt.trans m.is_lt)))
  have hprod_eq : deltaSpec k l u = ∏ m : Fin (k + l), ∏ v : Fin m → ZMod 2, L m v := by
    rw [deltaSpec_def, mooreDelta_def, MvPolynomial.mooreDetPoly_eq_prod (ZMod 2) (k + l), map_prod]
    exact Finset.prod_congr rfl fun m _ ↦ map_prod _ _ _
  have hinner : ∀ m : Fin (k + l),
      (∏ v : Fin m → ZMod 2, L m v) ≠ 0 ∧
        (∏ v : Fin m → ZMod 2, L m v).totalDegree =
          ∑ v : Fin m → ZMod 2,
            (if (m : ℕ) < k ∨ ∃ (j : Fin k) (hj : (j : ℕ) < (m : ℕ)), v ⟨j, hj⟩ ≠ 0
            then 1 else 0) := fun m ↦ by
    have h1 := prod_ne_zero_and_totalDegree_eq_sum Finset.univ (L m)
      (fun v _ ↦ (deltaSpec_linearFactor_ne_zero_and_deg k l hu m v).1)
    refine ⟨h1.1, h1.2.trans (Finset.sum_congr rfl fun v _ ↦
      (deltaSpec_linearFactor_ne_zero_and_deg k l hu m v).2)⟩
  have houter := prod_ne_zero_and_totalDegree_eq_sum Finset.univ
    (fun m : Fin (k + l) ↦ ∏ v : Fin m → ZMod 2, L m v) (fun m _ ↦ (hinner m).1)
  rw [← hprod_eq] at houter
  refine ⟨houter.1, houter.2.trans ?_⟩
  simp_rw [fun m ↦ (hinner m).2]
  rw [Fin.sum_univ_add]
  have hleft :
      (∑ j : Fin k, ∑ v : Fin (Fin.castAdd l j) → ZMod 2,
          (if ((Fin.castAdd l j : Fin (k + l)) : ℕ) < k ∨
              ∃ (r : Fin k) (hr : (r : ℕ) < ((Fin.castAdd l j : Fin (k + l)) : ℕ)),
                v ⟨r, hr⟩ ≠ 0 then 1 else 0)) =
        2 ^ k - 1 := by
    have hterm : ∀ j : Fin k,
        (∑ v : Fin (Fin.castAdd l j) → ZMod 2,
            (if ((Fin.castAdd l j : Fin (k + l)) : ℕ) < k ∨
                ∃ (r : Fin k) (hr : (r : ℕ) < ((Fin.castAdd l j : Fin (k + l)) : ℕ)),
                  v ⟨r, hr⟩ ≠ 0 then 1 else 0)) =
          2 ^ (j : ℕ) := fun j ↦ by
      have hite : ∀ v : Fin (Fin.castAdd l j) → ZMod 2,
          (if ((Fin.castAdd l j : Fin (k + l)) : ℕ) < k ∨
              ∃ (r : Fin k) (hr : (r : ℕ) < ((Fin.castAdd l j : Fin (k + l)) : ℕ)),
                v ⟨r, hr⟩ ≠ 0 then 1 else 0) = 1 :=
        fun _ ↦ ite_eq_left (Or.inl j.is_lt)
      simp_rw [hite]
      simp
    simp_rw [hterm]
    exact sum_fin_pow_two k
  have hright :
      (∑ s : Fin l, ∑ v : Fin (Fin.natAdd k s) → ZMod 2,
          (if ((Fin.natAdd k s : Fin (k + l)) : ℕ) < k ∨
              ∃ (r : Fin k) (hr : (r : ℕ) < ((Fin.natAdd k s : Fin (k + l)) : ℕ)),
                v ⟨r, hr⟩ ≠ 0 then 1 else 0)) =
        (2 ^ k - 1) * (2 ^ l - 1) := by
    have hterm : ∀ s : Fin l,
        (∑ v : Fin (Fin.natAdd k s) → ZMod 2,
            (if ((Fin.natAdd k s : Fin (k + l)) : ℕ) < k ∨
                ∃ (r : Fin k) (hr : (r : ℕ) < ((Fin.natAdd k s : Fin (k + l)) : ℕ)),
                  v ⟨r, hr⟩ ≠ 0 then 1 else 0)) =
          (2 ^ k - 1) * 2 ^ (s : ℕ) := fun s ↦ by
      let eIdx : Fin (Fin.natAdd k s) ≃ Fin k ⊕ Fin s :=
        (finCongr (Fin.val_natAdd k s)).trans finSumFinEquiv.symm
      let eV : (Fin (Fin.natAdd k s) → ZMod 2) ≃ (Fin k → ZMod 2) × (Fin s → ZMod 2) :=
        (Equiv.arrowCongr eIdx (Equiv.refl (ZMod 2))).trans
          (Equiv.sumArrowEquivProdArrow (Fin k) (Fin s) (ZMod 2))
      refine (Fintype.sum_equiv eV _ (fun pq ↦ if pq.1 ≠ 0 then 1 else 0) fun v ↦ ?_).trans ?_
      · have hex_iff :
            (((Fin.natAdd k s : Fin (k + l)) : ℕ) < k ∨
              ∃ (r : Fin k) (hr : (r : ℕ) < ((Fin.natAdd k s : Fin (k + l)) : ℕ)),
                v ⟨r, hr⟩ ≠ 0) ↔ (eV v).1 ≠ 0 := by
          have hnot : ¬ ((Fin.natAdd k s : Fin (k + l)) : ℕ) < k := by simp
          rw [eq_false hnot, false_or]
          simp only [ne_eq, funext_iff, Pi.zero_apply, not_forall, eV, eIdx]
          exact exists_congr fun r ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨by simp; omega, h⟩⟩
        rw [if_congr hex_iff rfl rfl]
      · rw [Fintype.sum_prod_type]
        have hinner_const : ∀ p : Fin k → ZMod 2,
            (∑ _q : Fin s → ZMod 2, if p ≠ 0 then 1 else 0) =
              2 ^ (s : ℕ) * (if p ≠ 0 then 1 else 0) := fun p ↦ by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
            smul_eq_mul]
        simp_rw [hinner_const, ← Finset.mul_sum]
        rw [mul_comm]
        congr 1
        have hcard1 :
            (Finset.univ.filter (fun p : Fin k → ZMod 2 ↦ p ≠ 0)).card = 2 ^ k - 1 := by
          have h0 : (0 : Fin k → ZMod 2) ∈ Finset.univ := Finset.mem_univ _
          have hfer :
              Finset.univ.filter (fun p : Fin k → ZMod 2 ↦ p ≠ 0) = Finset.univ.erase 0 := by
            ext p
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
            tauto
          rw [hfer, Finset.card_erase_of_mem h0, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, ZMod.card]
        rw [← Finset.sum_filter]
        simp [hcard1]
    simp_rw [hterm, ← Finset.mul_sum, sum_fin_pow_two l]
  rw [hleft, hright]
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2l : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  zify [h2k, h2l, show 2 ^ l ≤ 2 ^ (k + l) from Nat.pow_le_pow_right (by decide : 1 ≤ 2)
    (Nat.le_add_left l k)]
  rw [pow_add]
  ring

end MooreTotalDegree

end Papers.arxiv_2504_21805
