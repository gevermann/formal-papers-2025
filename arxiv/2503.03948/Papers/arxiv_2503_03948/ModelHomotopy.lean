module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ki Young Lee, Stephan Wong, Sachin Vaidya,
   Terry A. Loring, Alexander Cerjan, "Classification of Fragile Topology Enabled by Matrix
   Homotopy", arXiv:2503.03948 (v1), https://arxiv.org/abs/2503.03948, DOI:
   https://doi.org/10.1103/5rqd-bp11. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03948.ModelKReduction
import Papers.arxiv_2503_03948.AtomicHomotopy
import Papers.arxiv_2503_03948.PerturbationAndFlattening
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Complete Homotopy Classification in $\mathcal{M}_0(\mathcal{K}, 2m)$ (Proposition SI.9)

This module completes the homotopy classification of the zero-commutator transformed model space
$\mathcal{M}_0(\mathcal{K}, 2m)$ from Supplementary Section SI.D (Proposition SI.9) of Lee, Wong,
Vaidya, Loring, and Cerjan, *Classification of Fragile Topology Enabled by Matrix Homotopy*
(`arXiv:2503.03948v1`).

## Source correspondence

* Section SI.D, Proposition SI.9: `exists_path_to_canonicalModelK`,
  `pfaffianK_eq_of_arePathConnectedInModelK`, `arePathConnectedInModelK_zero_iff`.
-/

namespace Papers.arxiv_2503_03948

open scoped Kronecker Matrix Matrix.Norms.L2Operator

public section

/-! ### Pair-flipping, coordinate swaps, and canonical reduction in $\mathcal{M}_0(\mathcal{K}, 2m)$
-/

private lemma arePathConnectedInModelK_flip_pair {m : ℕ} (s : Fin (2 * m) → ℝ)
    (hs : ∀ k, s k = 1 ∨ s k = -1) {i j : Fin (2 * m)} (hij : i ≠ j)
    (hi : s i = -1) (hj : s j = -1) :
    let s' : Fin (2 * m) → ℝ := fun k ↦ if k = i ∨ k = j then 1 else s k
    have hs' : ∀ k, s' k = 1 ∨ s' k = -1 := fun k ↦ by dsimp [s']; split_ifs <;> simp [hs k]
    ArePathConnectedInModelK (diagSignModelK s hs) (diagSignModelK s' hs') := by
  intro s' hs'
  rw [arePathConnectedInModelK_iff]
  have hji : j ≠ i := hij.symm
  let Y_t : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := fun t ↦ Matrix.of fun a b ↦
    if a = i ∧ b = j then -Complex.I * (Real.sin ((1 - t) * Real.pi) : ℂ)
    else if a = j ∧ b = i then Complex.I * (Real.sin ((1 - t) * Real.pi) : ℂ)
    else 0
  let H_t : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := fun t ↦
    Matrix.diagonal fun k ↦
      if k = i ∨ k = j then (Real.cos ((1 - t) * Real.pi) : ℂ) else (s k : ℂ)
  refine ⟨fun _ ↦ 0, Y_t, H_t, fun _ _ ↦ continuous_const, fun a b ↦ ?_, fun a b ↦ ?_,
    fun t _ ↦ ?_, (diagSignModelK_X s hs).symm, ?_, ?_, (diagSignModelK_X s' hs').symm, ?_, ?_⟩
  · simp only [Y_t, Matrix.of_apply]; split_ifs <;> fun_prop
  · by_cases hab : a = b
    · subst hab; simp only [H_t, Matrix.diagonal_apply, ↓reduceIte]; split_ifs <;> fun_prop
    · simp [H_t, hab, continuous_const]
  · have hY_herm : (Y_t t).IsHermitian := by
      ext a b
      simp only [Matrix.conjTranspose_apply, Y_t, Matrix.of_apply]
      by_cases hai : a = i <;> by_cases haj : a = j <;>
        by_cases hbi : b = i <;> by_cases hbj : b = j <;>
        simp_all [-Complex.ofReal_sin]
    have hH_herm : (H_t t).IsHermitian := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp only [Matrix.conjTranspose_apply, H_t, Matrix.diagonal_apply, ↓reduceIte]
        split_ifs <;> simp [-Complex.ofReal_cos]
      · simp [Matrix.conjTranspose_apply, H_t, hab, Ne.symm hab]
    have hsymm_t : IsConjSymmetricTriple (0 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
        (Y_t t) (H_t t) := by
      rw [isConjSymmetricTriple_iff_real_imag]
      refine ⟨by simp [Matrix.IsHermitian], hY_herm, hH_herm, by simp, fun a b ↦ ?_, fun a b ↦ ?_⟩
      · simp only [Y_t, Matrix.of_apply]; split_ifs <;> simp [-Complex.ofReal_sin]
      · by_cases hab : a = b
        · subst hab; simp only [H_t, Matrix.diagonal_apply, ↓reduceIte]
          split_ifs <;> simp [-Complex.ofReal_cos]
        · simp [H_t, hab]
    have hHY_t : Commute (H_t t) (Y_t t) := by
      ext a b
      simp only [Matrix.mul_apply, H_t, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
        Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq', Y_t, Matrix.of_apply]
      by_cases hai : a = i <;> by_cases haj : a = j <;>
        by_cases hbi : b = i <;> by_cases hbj : b = j <;>
        simp_all [-Complex.ofReal_sin, -Complex.ofReal_cos, mul_comm]
    have hL2 : (spectralLocalizerOrigin (0 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
        (Y_t t) (H_t t)) ^ 2 = 1 := by
      rw [spectralLocalizerOrigin_sq_eq]
      have hcommYH : Y_t t * H_t t - H_t t * Y_t t = 0 := sub_eq_zero.mpr hHY_t.symm.eq
      simp only [Matrix.zero_mul, Matrix.mul_zero, sub_self, hcommYH, Matrix.zero_kronecker,
        add_zero, quadraticOperator_def, zero_add]
      have hQH : Y_t t * Y_t t + H_t t * H_t t = 1 := by
        ext a b
        have hY2 : (Y_t t * Y_t t) a b =
            if a = b ∧ (a = i ∨ a = j) then (Real.sin ((1 - t) * Real.pi) : ℂ) ^ 2 else 0 := by
          simp only [Matrix.mul_apply, Y_t, Matrix.of_apply]
          by_cases hab : a = b
          · subst hab
            by_cases hai : a = i
            · subst hai
              rw [Finset.sum_eq_single j]
              · simp only [hij, hji, ↓reduceIte, and_self, true_or]
                calc
                  (-Complex.I * (Real.sin ((1 - t) * Real.pi) : ℂ)) *
                      (Complex.I * (Real.sin ((1 - t) * Real.pi) : ℂ))
                      = -(Complex.I * Complex.I) * (Real.sin ((1 - t) * Real.pi) : ℂ) ^ 2 := by
                        ring
                  _ = (Real.sin ((1 - t) * Real.pi) : ℂ) ^ 2 := by
                        rw [Complex.I_mul_I, neg_neg, one_mul]
              · intro k _ hk; simp [hk, hij]
              · intro h; exact absurd (Finset.mem_univ j) h
            · by_cases haj : a = j
              · subst haj
                rw [Finset.sum_eq_single i]
                · simp only [hij, hji, ↓reduceIte, and_self, or_true]
                  calc
                    (Complex.I * (Real.sin ((1 - t) * Real.pi) : ℂ)) *
                        (-Complex.I * (Real.sin ((1 - t) * Real.pi) : ℂ))
                        = -(Complex.I * Complex.I) * (Real.sin ((1 - t) * Real.pi) : ℂ) ^ 2 := by
                          ring
                    _ = (Real.sin ((1 - t) * Real.pi) : ℂ) ^ 2 := by
                          rw [Complex.I_mul_I, neg_neg, one_mul]
                · intro k _ hk; simp [hk, hji]
                · intro h; exact absurd (Finset.mem_univ i) h
              · simp [hai, haj]
          · have hzero : ∀ k : Fin (2 * m),
                (if a = i ∧ k = j then -Complex.I * (Real.sin ((1 - t) * Real.pi) : ℂ)
                  else if a = j ∧ k = i then Complex.I * (Real.sin ((1 - t) * Real.pi) : ℂ)
                  else 0) *
                (if k = i ∧ b = j then -Complex.I * (Real.sin ((1 - t) * Real.pi) : ℂ)
                  else if k = j ∧ b = i then Complex.I * (Real.sin ((1 - t) * Real.pi) : ℂ)
                  else 0) = 0 := by
              intro k
              by_cases hai : a = i <;> by_cases haj : a = j <;>
                by_cases hbi : b = i <;> by_cases hbj : b = j <;>
                by_cases hki : k = i <;> by_cases hkj : k = j <;>
                simp_all
            rw [Finset.sum_eq_zero fun k _ ↦ hzero k]
            simp [hab]
        have hH2 : (H_t t * H_t t) a b =
            if a = b then
              (if a = i ∨ a = j then (Real.cos ((1 - t) * Real.pi) : ℂ) ^ 2 else (s a : ℂ) ^ 2)
            else 0 := by
          simp only [H_t, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
          split_ifs with hab hij_a <;> simp [sq]
        rw [Matrix.add_apply, hY2, hH2, Matrix.one_apply]
        by_cases hab : a = b
        · subst hab
          by_cases hij_a : a = i ∨ a = j
          · simp only [hij_a, ↓reduceIte, and_self]
            exact_mod_cast Real.sin_sq_add_cos_sq ((1 - t) * Real.pi)
          · have hsa : s a ^ 2 = 1 := by rcases hs a with h | h <;> rw [h] <;> norm_num
            simp only [hij_a, ↓reduceIte, and_false, zero_add]
            exact_mod_cast hsa
        · simp [hab]
      rw [hQH, Matrix.one_kronecker_one]
    have hunit : IsUnit (spectralLocalizerOrigin (0 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
        (Y_t t) (H_t t)) :=
      isUnit_iff_exists_inv.mpr ⟨spectralLocalizerOrigin 0 (Y_t t) (H_t t), by rw [← sq, hL2]⟩
    refine ⟨hsymm_t, Commute.zero_left _, by simp, ?_, hunit⟩
    rw [sub_eq_zero.mpr hHY_t.eq, norm_zero]
  · ext a b; simp [Y_t]
  · ext a b
    by_cases hab : a = b
    · subst hab
      simp only [H_t, Matrix.diagonal_apply, ↓reduceIte, sub_zero, one_mul, Real.cos_pi,
        Complex.ofReal_neg, Complex.ofReal_one, diagSignModelK_H]
      split_ifs with h
      · rcases h with rfl | rfl <;> simp [hi, hj]
      · rfl
    · simp [H_t, hab]
  · ext a b; simp [Y_t]
  · ext a b
    by_cases hab : a = b
    · subst hab
      simp only [H_t, Matrix.diagonal_apply, ↓reduceIte, sub_self, zero_mul, Real.cos_zero,
        Complex.ofReal_one, diagSignModelK_H, s']
      split_ifs <;> rfl
    · simp [H_t, hab]

private noncomputable def swapSO {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Matrix.specialOrthogonalGroup (Fin n) ℝ :=
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun a ↦ if a = i then -1 else 1
  let P : Matrix (Fin n) (Fin n) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ).submatrix (Equiv.swap i j) id
  ⟨D * P, by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_unitaryGroup_iff']
    refine ⟨?_, ?_⟩
    · change (D * P)ᵀ * (D * P) = 1
      have hDT : Dᵀ = D := by
        ext a b
        by_cases hab : a = b
        · subst hab; simp [D]
        · simp [D, hab, Ne.symm hab]
      have hDD : Dᵀ * D = 1 := by
        rw [hDT]
        ext a b
        by_cases hab : a = b
        · subst hab; simp [D]; split_ifs <;> norm_num
        · simp [D, hab]
      have hPP : Pᵀ * P = 1 := by
        ext a b
        simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
          Matrix.one_apply]
        rw [Finset.sum_eq_single (Equiv.swap i j a)]
        · by_cases hab : a = b
          · subst hab; simp
          · simp [hab]
        · intro k _ hk
          have hne : Equiv.swap i j k ≠ a := by
            intro h; apply hk; simpa using congrArg (Equiv.swap i j) h
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      calc
        (D * P)ᵀ * (D * P) = Pᵀ * (Dᵀ * D) * P := by
          rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
        _ = 1 := by rw [hDD, Matrix.mul_one, hPP]
    · rw [Matrix.det_mul]
      have hdetD : D.det = -1 := by
        rw [Matrix.det_diagonal]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hrest : ∏ a ∈ Finset.univ.erase i, (if a = i then (-1 : ℝ) else 1) = 1 :=
          Finset.prod_eq_one fun a ha ↦ by simp [(Finset.mem_erase.mp ha).1]
        simp [hrest]
      have hdetP : P.det = -1 := by
        dsimp [P]
        rw [Matrix.det_permute, Equiv.Perm.sign_swap hij, Matrix.det_one]
        norm_num
      rw [hdetD, hdetP]
      norm_num⟩

private lemma arePathConnectedInModelK_swap_diagSign {m : ℕ} (s : Fin (2 * m) → ℝ)
    (hs : ∀ k, s k = 1 ∨ s k = -1) {i j : Fin (2 * m)} (hij : i ≠ j) :
    let s' : Fin (2 * m) → ℝ := fun k ↦ s (Equiv.swap i j k)
    have hs' : ∀ k, s' k = 1 ∨ s' k = -1 := fun _ ↦ hs _
    ArePathConnectedInModelK (diagSignModelK s' hs') (diagSignModelK s hs) := by
  intro s' hs'
  have hconj_eq : soConjTriple (swapSO hij) (diagSignModelK s hs) = diagSignModelK s' hs' := by
    let UC : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
      ((swapSO hij : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)).map (algebraMap ℝ ℂ)
    have hHX : UC * (0 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) * UCᴴ = 0 := by simp
    have hUC_entry (x y : Fin (2 * m)) :
        UC x y = if Equiv.swap i j x = y then (if x = i then (-1 : ℂ) else 1) else 0 := by
      simp only [UC, swapSO, Matrix.map_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.submatrix_apply, id_eq, Matrix.one_apply]
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte]
        by_cases hxy : Equiv.swap i j x = y
        · simp only [hxy, ↓reduceIte]
          by_cases hxi : x = i <;> simp [hxi]
        · simp [hxy]
      · intro k _ hkx; simp [hkx.symm]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    have hHH : UC * (diagSignModelK s hs).H * UCᴴ = (diagSignModelK s' hs').H := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, diagSignModelK_H,
        Matrix.diagonal_apply, s']
      have hsum : ∑ x : Fin (2 * m), (∑ k : Fin (2 * m), UC a k *
          (if k = x then (s k : ℂ) else 0)) * star (UC b x) =
          ∑ x : Fin (2 * m), UC a x * (s x : ℂ) * star (UC b x) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_eq_single x]
        · simp
        · intro k _ hk; simp [hk]
        · intro hx; exact absurd (Finset.mem_univ x) hx
      rw [hsum, Finset.sum_eq_single (Equiv.swap i j a)]
      · rw [hUC_entry a (Equiv.swap i j a), hUC_entry b (Equiv.swap i j a)]
        simp only [↓reduceIte]
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte]
          split_ifs <;> simp
        · have hne : Equiv.swap i j b ≠ Equiv.swap i j a :=
            fun h ↦ hab ((Equiv.swap i j).injective h).symm
          simp [hab, hne]
      · intro x _ hx
        rw [hUC_entry a x, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hx), zero_mul, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    refine modelTripleK_ext ?_ ?_ ?_
    · rw [soConjTriple_X, diagSignModelK_X, diagSignModelK_X]; exact hHX
    · rw [soConjTriple_Y, diagSignModelK_Y, diagSignModelK_Y]; exact hHX
    · rw [soConjTriple_H]; exact hHH
  rw [← hconj_eq]
  exact arePathConnectedInModelK_soConj (swapSO hij) (diagSignModelK s hs)

private lemma diagSign_to_canonical {m : ℕ} (s : Fin (2 * m) → ℝ)
    (hs : ∀ k, s k = 1 ∨ s k = -1) :
    ArePathConnectedInModelK (diagSignModelK s hs) (canonicalModelKPos m) ∨
      ArePathConnectedInModelK (diagSignModelK s hs) (canonicalModelKNeg m) := by
  classical
  let P : ℕ → Prop := fun n ↦
    ∀ (s : Fin (2 * m) → ℝ) (hs : ∀ k, s k = 1 ∨ s k = -1),
      (Finset.univ.filter fun k ↦ s k = -1).card = n →
      ArePathConnectedInModelK (diagSignModelK s hs) (canonicalModelKPos m) ∨
        ArePathConnectedInModelK (diagSignModelK s hs) (canonicalModelKNeg m)
  suffices h : ∀ n, P n from h (Finset.univ.filter fun k ↦ s k = -1).card s hs rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hs hcard
    let negSet : Finset (Fin (2 * m)) := Finset.univ.filter fun k ↦ s k = -1
    rcases Nat.lt_trichotomy negSet.card 1 with h0 | h1 | hgt1
    · have hcard0 : negSet.card = 0 := by omega
      have hempty : negSet = ∅ := Finset.card_eq_zero.mp hcard0
      have hs1 : ∀ k, s k = 1 := by
        intro k
        have hnot : k ∉ negSet := by rw [hempty]; exact Finset.notMem_empty k
        have hne : s k ≠ -1 := fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
        exact (hs k).resolve_right hne
      have heq : diagSignModelK s hs = canonicalModelKPos m := by
        refine modelTripleK_ext (by simp) (by simp) ?_
        ext a b
        by_cases hab : a = b <;> simp [hs1, hab]
      rw [heq]
      exact Or.inl (arePathConnectedInModelK_refl _)
    · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
      have hi₀_mem : i₀ ∈ negSet := by rw [hi₀]; exact Finset.mem_singleton_self i₀
      have hi₀_val : s i₀ = -1 := (Finset.mem_filter.mp hi₀_mem).2
      have hne1 : ∀ k : Fin (2 * m), k ≠ i₀ → s k = 1 := by
        intro k hki
        have hnot : k ∉ negSet := by rw [hi₀]; exact Finset.notMem_singleton.mpr hki
        exact (hs k).resolve_right fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
      have hm_pos : 0 < 2 * m := Fin.pos i₀
      let z : Fin (2 * m) := ⟨0, hm_pos⟩
      by_cases hzi : z = i₀
      · have heq : diagSignModelK s hs = canonicalModelKNeg m := by
          refine modelTripleK_ext (by simp) (by simp) ?_
          ext a b
          by_cases hab : a = b
          · subst hab
            rw [diagSignModelK_H, canonicalModelKNeg_H]
            simp only [Matrix.diagonal_apply, ↓reduceIte]
            by_cases ha0 : a.1 = 0
            · have haz : a = z := Fin.ext ha0
              have hi₀0 : i₀.1 = 0 := by rw [← hzi, ← haz, ha0]
              rw [haz, hzi, hi₀_val]
              simp [hi₀0]
            · have hai : a ≠ i₀ := fun h ↦ ha0 (by rw [h, ← hzi])
              simp [ha0, hne1 a hai]
          · simp [hab]
        rw [heq]
        exact Or.inr (arePathConnectedInModelK_refl _)
      · let s' : Fin (2 * m) → ℝ := fun k ↦ s (Equiv.swap z i₀ k)
        have hs' : ∀ k, s' k = 1 ∨ s' k = -1 := fun k ↦ hs _
        have hpath : ArePathConnectedInModelK (diagSignModelK s' hs') (diagSignModelK s hs) :=
          arePathConnectedInModelK_swap_diagSign s hs hzi
        have heq : diagSignModelK s' hs' = canonicalModelKNeg m := by
          refine modelTripleK_ext (by simp) (by simp) ?_
          ext a b
          by_cases hab : a = b
          · subst hab
            rw [diagSignModelK_H, canonicalModelKNeg_H]
            simp only [Matrix.diagonal_apply, ↓reduceIte]
            by_cases ha0 : a.1 = 0
            · have haz : a = z := Fin.ext ha0
              simp [s', haz, hi₀_val, z]
            · have haz : a ≠ z := fun h ↦ ha0 (by simp [h, z])
              have hsw_ne : Equiv.swap z i₀ a ≠ i₀ := by
                intro h
                exact haz ((Equiv.swap z i₀).injective
                  (h.trans (Equiv.swap_apply_left z i₀).symm))
              simp [s', hne1 _ hsw_ne, ha0]
          · simp [hab]
        rw [heq] at hpath
        exact Or.inr (arePathConnectedInModelK_symm hpath)
    · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hgt1
      have hi_val : s i = -1 := (Finset.mem_filter.mp hi).2
      have hj_val : s j = -1 := (Finset.mem_filter.mp hj).2
      let s' : Fin (2 * m) → ℝ := fun k ↦ if k = i ∨ k = j then 1 else s k
      have hs' : ∀ k, s' k = 1 ∨ s' k = -1 := fun k ↦ by dsimp [s']; split_ifs <;> simp [hs k]
      have hflip := arePathConnectedInModelK_flip_pair s hs hij hi_val hj_val
      let negSet' : Finset (Fin (2 * m)) := Finset.univ.filter fun k ↦ s' k = -1
      have hsub : negSet' ⊂ negSet := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨i, hi, fun hmem ↦ ?_⟩
          have hsi' : s' i = -1 := (Finset.mem_filter.mp hmem).2
          have : (1 : ℝ) = -1 := by simpa [s'] using hsi'
          norm_num at this
        · intro k hk
          have hsk' : s' k = -1 := (Finset.mem_filter.mp hk).2
          dsimp [s'] at hsk'
          split_ifs at hsk'
          · norm_num at hsk'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hsk'⟩
      have hlt_n : negSet'.card < n := hcard ▸ Finset.card_lt_card hsub
      rcases ih negSet'.card hlt_n s' hs' rfl with hpos | hneg
      · exact Or.inl (arePathConnectedInModelK_trans hflip hpos)
      · exact Or.inr (arePathConnectedInModelK_trans hflip hneg)

/-- Every triple `T : ModelTripleK m 0` is path-connected in $\mathcal{M}_0(\mathcal{K}, 2m)$ to
either `canonicalModelKPos m` or `canonicalModelKNeg m`. -/
theorem exists_path_to_canonicalModelK {m : ℕ} (T : ModelTripleK m 0) :
    ArePathConnectedInModelK T (canonicalModelKPos m) ∨
      ArePathConnectedInModelK T (canonicalModelKNeg m) := by
  have hHX0 : ‖T.H * T.X - T.X * T.H‖ = 0 := le_antisymm T.comm_H_X (norm_nonneg _)
  have hHY0 : ‖T.H * T.Y - T.Y * T.H‖ = 0 := le_antisymm T.comm_H_Y (norm_nonneg _)
  have hHX : Commute T.H T.X := sub_eq_zero.mp (norm_eq_zero.mp hHX0)
  have hHY : Commute T.H T.Y := sub_eq_zero.mp (norm_eq_zero.mp hHY0)
  obtain ⟨U, bX, bY, dH, hXU, hYU, hHU, hBlock⟩ :=
    exists_specialOrthogonal_conj_isConjSymmetricTriple T.symm T.comm_X_Y hHX hHY
  let X_D := blockDiag2 (fun p ↦ imagHermitianBlock2 (bX p))
  let Y_D := blockDiag2 (fun p ↦ imagHermitianBlock2 (bY p))
  let H_D := Matrix.diagonal fun k : Fin (2 * m) ↦ (dH k : ℂ)
  let UC : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
    (U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ).map (algebraMap ℝ ℂ)
  have hU_mem := U.2
  have hUU' : (U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)ᵀ * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialOrthogonalGroup_iff.mp hU_mem).1
  have hUCH : UCᴴ = (U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)ᵀ.map (algebraMap ℝ ℂ) := by
    ext i j; simp [UC]
  have hUC_mem : UC ∈ Matrix.unitaryGroup (Fin (2 * m)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change UCᴴ * UC = 1
    rw [hUCH, ← Matrix.map_mul, hUU']
    ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
  have hsymm_D : IsConjSymmetricTriple X_D Y_D H_D := by
    rw [isConjSymmetricTriple_iff_real_imag]
    refine ⟨blockDiag2_imagHermitianBlock2_isHermitian bX,
      blockDiag2_imagHermitianBlock2_isHermitian bY, ?_,
      blockDiag2_imagHermitianBlock2_re_eq_zero bX,
      blockDiag2_imagHermitianBlock2_re_eq_zero bY,
      fun i j ↦ by by_cases h : i = j <;> simp [H_D, h]⟩
    ext i j
    by_cases h : i = j
    · subst h; simp [H_D]
    · simp [H_D, h, Ne.symm h]
  have hXY_D : Commute X_D Y_D := by
    dsimp [Commute, SemiconjBy, X_D, Y_D]
    rw [blockDiag2_mul, blockDiag2_mul]
    congr 1; ext p
    rw [imagHermitianBlock2_eq_smul_sigmaY, imagHermitianBlock2_eq_smul_sigmaY,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_comm]
  have hHX_D : Commute H_D X_D :=
    (blockDiag2_imagHermitianBlock2_commute_diagonal_iff bX dH).mpr fun p ↦
      (hBlock p).imp (fun h ↦ h.1) id
  have hHY_D : Commute H_D Y_D :=
    (blockDiag2_imagHermitianBlock2_commute_diagonal_iff bY dH).mpr fun p ↦
      (hBlock p).imp (fun h ↦ h.2) id
  have hinv_D : IsUnit (spectralLocalizerOrigin X_D Y_D H_D) := by
    rw [← isUnit_spectralLocalizerOrigin_unitary_conj hUC_mem X_D Y_D H_D, ← hXU, ← hYU, ← hHU]
    exact T.invertible
  let T_D : ModelTripleK m 0 :=
    { X := X_D, Y := Y_D, H := H_D, symm := hsymm_D, comm_X_Y := hXY_D,
      comm_H_X := by rw [sub_eq_zero.mpr hHX_D.eq, norm_zero]
      comm_H_Y := by rw [sub_eq_zero.mpr hHY_D.eq, norm_zero]
      invertible := hinv_D }
  have hT_eq : T = soConjTriple U T_D := by
    refine modelTripleK_ext ?_ ?_ ?_
    · rw [soConjTriple_X]; exact hXU
    · rw [soConjTriple_Y]; exact hYU
    · rw [soConjTriple_H]; exact hHU
  have h1 : ArePathConnectedInModelK T T_D := by
    rw [hT_eq]; exact arePathConnectedInModelK_soConj U T_D
  obtain ⟨s, hs, h2⟩ := blockTriple_to_diagSign bX bY dH hBlock T_D rfl rfl rfl
  rcases diagSign_to_canonical s hs with h3 | h3
  · exact Or.inl (arePathConnectedInModelK_trans h1 (arePathConnectedInModelK_trans h2 h3))
  · exact Or.inr (arePathConnectedInModelK_trans h1 (arePathConnectedInModelK_trans h2 h3))

/-- Reindexing a Hermitian matrix by an equivalence on both sides preserves Hermiticity. -/
theorem isHermitian_reindex {α β : Type*}
    {M : Matrix α α ℂ} (hM : M.IsHermitian) (e : α ≃ β) :
    (M.reindex e e).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact congrFun (congrFun hM.eq (e.symm i)) (e.symm j)

/-- Reindexing a matrix by an equivalence on both sides preserves invertibility. -/
theorem isUnit_reindex {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {M : Matrix α α ℂ} (hM : IsUnit M) (e : α ≃ β) :
    IsUnit (M.reindex e e) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self, ← Matrix.isUnit_iff_isUnit_det]
  exact hM

/-- Path-connected triples in $\mathcal{M}_0(\mathcal{K}, 2m)$ have equal Pfaffian signs. -/
theorem pfaffianK_eq_of_arePathConnectedInModelK {m : ℕ} {T₁ T₂ : ModelTripleK m 0}
    (hpath : ArePathConnectedInModelK T₁ T₂) :
    realSignInt (pfaffianK T₁.X T₁.Y T₁.H
      ((isConjSymmetricTriple_iff _ _ _).mp T₁.symm).2.2.2.1
      ((isConjSymmetricTriple_iff _ _ _).mp T₁.symm).2.2.2.2.1
      ((isConjSymmetricTriple_iff _ _ _).mp T₁.symm).2.2.2.2.2).re =
    realSignInt (pfaffianK T₂.X T₂.Y T₂.H
      ((isConjSymmetricTriple_iff _ _ _).mp T₂.symm).2.2.2.1
      ((isConjSymmetricTriple_iff _ _ _).mp T₂.symm).2.2.2.2.1
      ((isConjSymmetricTriple_iff _ _ _).mp T₂.symm).2.2.2.2.2).re := by
  rw [arePathConnectedInModelK_iff] at hpath
  obtain ⟨X, Y, H, hXc, hYc, hHc, hM, hX0, hY0, hH0, hX1, hY1, hH1⟩ := hpath
  let c : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  have hc_mem : ∀ t : ℝ, c t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩
  have hc_cont : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  let M : ℝ → Matrix (Fin (2 * (2 * m))) (Fin (2 * (2 * m))) ℂ := fun t ↦
    (spectralLocalizerScaled 1 0 0 0 (X (c t)) (Y (c t)) (H (c t))).reindex
      (pauliBlockEquiv m) (pauliBlockEquiv m)
  have hHerm : ∀ t ∈ Set.Icc (0 : ℝ) 1, (M t).IsHermitian := by
    intro t _
    obtain ⟨hX, hY, hH, _⟩ := (isConjSymmetricTriple_iff _ _ _).mp (hM (c t) (hc_mem t)).1
    exact isHermitian_reindex (spectralLocalizerScaled_isHermitian 1 0 0 0 hX hY hH) _
  have hAlt : ∀ t, (M t).IsAlternating := by
    intro t
    obtain ⟨_, _, _, hXT, hYT, hHT⟩ :=
      (isConjSymmetricTriple_iff _ _ _).mp (hM (c t) (hc_mem t)).1
    exact (spectralLocalizerScaled_isAlternating_at_origin 1 0 hXT hYT hHT).reindex _
  have hCont : ∀ i j, Continuous fun t ↦ M t i j := by
    intro i j
    let p := (pauliBlockEquiv m).symm i
    let q := (pauliBlockEquiv m).symm j
    have h_entry : ∀ A B C : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ,
        (spectralLocalizerScaled 1 0 0 0 A B C) p q =
          ((((1 : ℂ) • (A - (0 : ℂ) • 1)) ⊗ₖ sigmaX +
            ((1 : ℂ) • (B - (0 : ℂ) • 1)) ⊗ₖ sigmaZ +
            (C - (0 : ℂ) • 1) ⊗ₖ sigmaY :
              Matrix (Fin (2 * m) × Fin 2) (Fin (2 * m) × Fin 2) ℂ)) p q := by
      intro A B C; rw [spectralLocalizerScaled_def]
      simp only [Complex.ofReal_one, Complex.ofReal_zero]
    change Continuous fun t ↦ (spectralLocalizerScaled 1 0 0 0 (X (c t)) (Y (c t)) (H (c t))) p q
    simp_rw [h_entry]
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    have hXc' : Continuous fun t ↦ X (c t) p.1 q.1 := (hXc p.1 q.1).comp hc_cont
    have hYc' : Continuous fun t ↦ Y (c t) p.1 q.1 := (hYc p.1 q.1).comp hc_cont
    have hHc' : Continuous fun t ↦ H (c t) p.1 q.1 := (hHc p.1 q.1).comp hc_cont
    fun_prop
  have hUnit : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (M t) := by
    intro t _
    have hU := (hM (c t) (hc_mem t)).2.2.2.2
    rw [spectralLocalizerOrigin_eq] at hU
    have heq : spectralLocalizerScaled 1 0 0 0 (X (c t)) (Y (c t)) (H (c t)) =
        X (c t) ⊗ₖ sigmaX + Y (c t) ⊗ₖ sigmaZ + H (c t) ⊗ₖ sigmaY := by
      rw [spectralLocalizerScaled_def]; simp
    rw [← heq] at hU
    exact isUnit_reindex hU _
  have hsign := realSignInt_pfaffian_eq_of_isHermitian_isAlternating M hHerm hAlt hCont hUnit
  have h0 : (hAlt 0).pfaffian = pfaffianK T₁.X T₁.Y T₁.H
      ((isConjSymmetricTriple_iff _ _ _).mp T₁.symm).2.2.2.1
      ((isConjSymmetricTriple_iff _ _ _).mp T₁.symm).2.2.2.2.1
      ((isConjSymmetricTriple_iff _ _ _).mp T₁.symm).2.2.2.2.2 := by
    rw [pfaffianK_def]
    refine Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun p q ↦ ?_
    have hc0 : c 0 = 0 := by simp [c]
    simp [M, hc0, hX0, hY0, hH0]
  have h1 : (hAlt 1).pfaffian = pfaffianK T₂.X T₂.Y T₂.H
      ((isConjSymmetricTriple_iff _ _ _).mp T₂.symm).2.2.2.1
      ((isConjSymmetricTriple_iff _ _ _).mp T₂.symm).2.2.2.2.1
      ((isConjSymmetricTriple_iff _ _ _).mp T₂.symm).2.2.2.2.2 := by
    rw [pfaffianK_def]
    refine Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun p q ↦ ?_
    have hc1 : c 1 = 1 := by simp [c]
    simp [M, hc1, hX1, hY1, hH1]
  rw [← h0, ← h1]
  exact hsign

/-- **Proposition SI.9 (Complete homotopy classification of $\mathcal{M}_0(\mathcal{K}, 2m)$)**:
two triples `(X₁, Y₁, H₁)` and `(X₂, Y₂, H₂)` in $\mathcal{M}_0(\mathcal{K}, 2m)$ are connected
by a path in $\mathcal{M}_0(\mathcal{K}, 2m)$ if and only if their Pfaffian signs coincide:
$\mathrm{sign}(\mathrm{Re}\,\mathrm{Pf}(L(X_1, Y_1, H_1))) =
\mathrm{sign}(\mathrm{Re}\,\mathrm{Pf}(L(X_2, Y_2, H_2)))$. -/
theorem arePathConnectedInModelK_zero_iff {m : ℕ} (T₁ T₂ : ModelTripleK m 0) :
    ArePathConnectedInModelK T₁ T₂ ↔
      realSignInt (pfaffianK T₁.X T₁.Y T₁.H
        ((isConjSymmetricTriple_iff _ _ _).mp T₁.symm).2.2.2.1
        ((isConjSymmetricTriple_iff _ _ _).mp T₁.symm).2.2.2.2.1
        ((isConjSymmetricTriple_iff _ _ _).mp T₁.symm).2.2.2.2.2).re =
      realSignInt (pfaffianK T₂.X T₂.Y T₂.H
        ((isConjSymmetricTriple_iff _ _ _).mp T₂.symm).2.2.2.1
        ((isConjSymmetricTriple_iff _ _ _).mp T₂.symm).2.2.2.2.1
        ((isConjSymmetricTriple_iff _ _ _).mp T₂.symm).2.2.2.2.2).re := by
  constructor
  · exact pfaffianK_eq_of_arePathConnectedInModelK
  · intro hsign
    rcases exists_path_to_canonicalModelK T₁ with h1 | h1 <;>
      rcases exists_path_to_canonicalModelK T₂ with h2 | h2
    · exact arePathConnectedInModelK_trans h1 (arePathConnectedInModelK_symm h2)
    · cases m with
      | zero =>
        have hposneg : canonicalModelKPos 0 = canonicalModelKNeg 0 :=
          modelTripleK_ext (Matrix.ext fun i _ ↦ Fin.elim0 i)
            (Matrix.ext fun i _ ↦ Fin.elim0 i) (Matrix.ext fun i _ ↦ Fin.elim0 i)
        rw [← hposneg] at h2
        exact arePathConnectedInModelK_trans h1 (arePathConnectedInModelK_symm h2)
      | succ m =>
        exfalso
        have hs1 := pfaffianK_eq_of_arePathConnectedInModelK h1
        have hs2 := pfaffianK_eq_of_arePathConnectedInModelK h2
        rw [pfaffianK_canonicalModelKPos] at hs1
        rw [pfaffianK_canonicalModelKNeg (Nat.succ_pos m)] at hs2
        have hp1 : realSignInt (1 : ℂ).re = 1 := by simp
        have hn1 : realSignInt (-1 : ℂ).re = -1 := by simp
        omega
    · cases m with
      | zero =>
        have hposneg : canonicalModelKPos 0 = canonicalModelKNeg 0 :=
          modelTripleK_ext (Matrix.ext fun i _ ↦ Fin.elim0 i)
            (Matrix.ext fun i _ ↦ Fin.elim0 i) (Matrix.ext fun i _ ↦ Fin.elim0 i)
        rw [hposneg] at h2
        exact arePathConnectedInModelK_trans h1 (arePathConnectedInModelK_symm h2)
      | succ m =>
        exfalso
        have hs1 := pfaffianK_eq_of_arePathConnectedInModelK h1
        have hs2 := pfaffianK_eq_of_arePathConnectedInModelK h2
        rw [pfaffianK_canonicalModelKNeg (Nat.succ_pos m)] at hs1
        rw [pfaffianK_canonicalModelKPos] at hs2
        have hp1 : realSignInt (1 : ℂ).re = 1 := by simp
        have hn1 : realSignInt (-1 : ℂ).re = -1 := by simp
        omega
    · exact arePathConnectedInModelK_trans h1 (arePathConnectedInModelK_symm h2)

end

end Papers.arxiv_2503_03948
