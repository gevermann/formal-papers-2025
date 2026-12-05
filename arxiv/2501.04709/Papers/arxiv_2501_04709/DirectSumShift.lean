/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Pietrzycki, Marcel Scherer, Jan
   Stochel, "Hyperrigidity III", arXiv:2501.04709, https://arxiv.org/abs/2501.04709. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04709.SeparableHilbertShift

/-!
# Direct-Sum Shift Operator and Representation Sequence on `ℓ²(ℕ, L)`

Operator-theoretic machinery on `ℓ²(ℕ, L)` used in the proof of Theorem 2.1
(`\section{Hyperrigidity via representations}`, `main.tex`):
- `headShift` ($V = I_L \oplus S$) and `headBackShift` ($V^\dagger = I_L \oplus S^\dagger$) on
  `lp (fun _ : ℕ ↦ L) 2`;
- finite-prefix tail projections `tailProj m` ($Q_m = I - V^m (V^\dagger)^m$) and rank-one-block
  head projection `headProj` ($P_0$) onto coordinate `0`;
- strong convergence $(V^\dagger)^m y \to P_0 y$ (`tendsto_adjoint_headShift_pow`);
- approximating unital $\star$-representations
  `shiftRepApprox ρ σ m a = V^m ρ(a) (V^\dagger)^m + (I - V^m (V^\dagger)^m) σ_∞(a)`
  and their weak-operator limit `shiftRepLimit πL σ` (`tendsto_wot_shiftRepApprox`).

## Main declarations

- `Papers.arxiv_2501_04709.headShift`
- `Papers.arxiv_2501_04709.headProj`
- `Papers.arxiv_2501_04709.tendsto_adjoint_headShift_pow`
- `Papers.arxiv_2501_04709.shiftRepApprox`
- `Papers.arxiv_2501_04709.shiftRepLimit`
- `Papers.arxiv_2501_04709.tendsto_wot_shiftRepApprox`

## Source correspondence

- `main.tex` (`\section{Hyperrigidity via representations}`,
  proof of Theorem 2.1): operator sequence $\pi_m$ and its weak-operator convergence.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ComplexOrder CStarAlgebra ENNReal InnerProductSpace lp

namespace Papers.arxiv_2501_04709

section DirectSumShiftOperator

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- Coordinate sequence `(y 0, 0, y 1, y 2, ...)` representing `V = I_L ⊕ S` on `ℓ²(ℕ, L)`. -/
def headShiftSeq (y : ℕ → L) : ℕ → L
  | 0 => y 0
  | 1 => 0
  | n + 2 => y (n + 1)

/-- Coordinate sequence `(y 0, y 2, y 3, ...)` representing `V† = I_L ⊕ S†` on `ℓ²(ℕ, L)`. -/
def headBackShiftSeq (y : ℕ → L) : ℕ → L
  | 0 => y 0
  | n + 1 => y (n + 2)

omit [InnerProductSpace ℂ L] [CompleteSpace L] in
lemma memℓp_headShiftSeq (y : lp (fun _ : ℕ ↦ L) 2) :
    Memℓp (headShiftSeq (y : ℕ → L)) 2 := by
  refine memℓp_gen ?_
  have hsum : Summable (fun n : ℕ ↦ ‖(y : ℕ → L) n‖ ^ (2 : ℝ)) := by
    simpa using (lp.memℓp y).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hsum1 : Summable (fun n : ℕ ↦ ‖headShiftSeq (y : ℕ → L) (n + 1)‖ ^ (2 : ℝ)) := by
    have hshift : Summable (fun n : ℕ ↦ ‖headShiftSeq (y : ℕ → L) (n + 2)‖ ^ (2 : ℝ)) :=
      (summable_nat_add_iff (f := fun n : ℕ ↦ ‖(y : ℕ → L) n‖ ^ (2 : ℝ)) 1).mpr hsum
    exact (summable_nat_add_iff
      (f := fun n : ℕ ↦ ‖headShiftSeq (y : ℕ → L) (n + 1)‖ ^ (2 : ℝ)) 1).mp hshift
  exact (summable_nat_add_iff
    (f := fun n : ℕ ↦ ‖headShiftSeq (y : ℕ → L) n‖ ^ (2 : ℝ)) 1).mp hsum1

omit [InnerProductSpace ℂ L] [CompleteSpace L] in
lemma memℓp_headBackShiftSeq (y : lp (fun _ : ℕ ↦ L) 2) :
    Memℓp (headBackShiftSeq (y : ℕ → L)) 2 := by
  refine memℓp_gen ?_
  have hsum : Summable (fun n : ℕ ↦ ‖(y : ℕ → L) n‖ ^ (2 : ℝ)) := by
    simpa using (lp.memℓp y).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hsum1 : Summable (fun n : ℕ ↦ ‖headBackShiftSeq (y : ℕ → L) (n + 1)‖ ^ (2 : ℝ)) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ ‖(y : ℕ → L) n‖ ^ (2 : ℝ)) 2).mpr hsum
  exact (summable_nat_add_iff
    (f := fun n : ℕ ↦ ‖headBackShiftSeq (y : ℕ → L) n‖ ^ (2 : ℝ)) 1).mp hsum1

omit [InnerProductSpace ℂ L] [CompleteSpace L] in
private lemma summable_lp_norm_sq (y : lp (fun _ : ℕ ↦ L) 2) :
    Summable (fun n : ℕ ↦ ‖(y : ℕ → L) n‖ ^ 2) := by
  have hs := (lp.memℓp y).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  norm_num at hs
  exact hs

/-- Underlying linear map of the adjoint direct-sum backward shift on `ℓ²(ℕ, L)`. -/
def headBackShiftLM :
    lp (fun _ : ℕ ↦ L) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ L) 2 where
  toFun y := ⟨headBackShiftSeq (y : ℕ → L), memℓp_headBackShiftSeq y⟩
  map_add' _ _ := by
    apply lp.ext; ext n; cases n <;> (simp [headBackShiftSeq]; rfl)
  map_smul' _ _ := by
    apply lp.ext; ext n; cases n <;> simp [headBackShiftSeq]

/-- Adjoint direct-sum backward shift `V† = I_L ⊕ S†` on `ℓ²(ℕ, L)`. -/
noncomputable def headBackShift :
    lp (fun _ : ℕ ↦ L) 2 →L[ℂ] lp (fun _ : ℕ ↦ L) 2 :=
  LinearMap.mkContinuous headBackShiftLM 1 fun y ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have h1 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (headBackShiftLM y)
    have h2 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) y
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
    rw [h1, h2]
    have hsum : Summable (fun n : ℕ ↦ ‖(y : ℕ → L) n‖ ^ 2) := summable_lp_norm_sq y
    have hsum_back : Summable (fun n : ℕ ↦ ‖(headBackShiftLM y : ℕ → L) n‖ ^ 2) :=
      summable_lp_norm_sq (headBackShiftLM y)
    rw [hsum_back.tsum_eq_zero_add, hsum.tsum_eq_zero_add]
    have hsum1 : Summable (fun n : ℕ ↦ ‖(y : ℕ → L) (n + 1)‖ ^ 2) :=
      (summable_nat_add_iff (f := fun n : ℕ ↦ ‖(y : ℕ → L) n‖ ^ 2) 1).mpr hsum
    rw [hsum1.tsum_eq_zero_add]
    have hb0 : (headBackShiftLM y : ℕ → L) 0 = (y : ℕ → L) 0 := rfl
    have hbs (n : ℕ) : (headBackShiftLM y : ℕ → L) (n + 1) = (y : ℕ → L) (n + 2) := rfl
    simp only [hb0, hbs]
    linarith [sq_nonneg ‖(y : ℕ → L) 1‖]

/-- Underlying linear map of the isometric direct-sum shift `V = I_L ⊕ S` on `ℓ²(ℕ, L)`. -/
def headShiftLM :
    lp (fun _ : ℕ ↦ L) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ L) 2 where
  toFun y := ⟨headShiftSeq (y : ℕ → L), memℓp_headShiftSeq y⟩
  map_add' _ _ := by
    apply lp.ext; ext n
    rcases n with _ | _ | k
    · rfl
    · exact (add_zero 0).symm
    · rfl
  map_smul' _ _ := by
    apply lp.ext; ext n
    rcases n with _ | _ | k <;> simp [headShiftSeq]

/-- Isometric direct-sum operator `V = I_L ⊕ S` on `ℓ²(ℕ, L)`, sending
`(y_0, y_1, y_2, ...)` to `(y_0, 0, y_1, y_2, ...)`. -/
noncomputable def headShift :
    lp (fun _ : ℕ ↦ L) 2 →L[ℂ] lp (fun _ : ℕ ↦ L) 2 :=
  LinearMap.mkContinuous headShiftLM 1 fun y ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have h1 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (headShiftLM y)
    have h2 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) y
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
    rw [h1, h2]
    have hsum : Summable (fun n : ℕ ↦ ‖(headShiftLM y : ℕ → L) n‖ ^ 2) :=
      summable_lp_norm_sq (headShiftLM y)
    have hsum1 : Summable (fun n : ℕ ↦ ‖(headShiftLM y : ℕ → L) (n + 1)‖ ^ 2) :=
      (summable_nat_add_iff (f := fun n : ℕ ↦ ‖(headShiftLM y : ℕ → L) n‖ ^ 2) 1).mpr hsum
    rw [hsum.tsum_eq_zero_add, hsum1.tsum_eq_zero_add]
    have hs0 : (headShiftLM y : ℕ → L) 0 = (y : ℕ → L) 0 := rfl
    have hs1 : (headShiftLM y : ℕ → L) 1 = 0 := rfl
    have hss (n : ℕ) : (headShiftLM y : ℕ → L) (n + 2) = (y : ℕ → L) (n + 1) := rfl
    simp only [hs0, hs1, hss, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add]
    rw [(summable_lp_norm_sq y).tsum_eq_zero_add]

omit [CompleteSpace L] in
lemma headShift_apply_zero (y : lp (fun _ : ℕ ↦ L) 2) :
    (headShift y) 0 = y 0 := by
  rw [headShift, LinearMap.mkContinuous_apply]
  rfl

omit [CompleteSpace L] in
lemma headShift_apply_one (y : lp (fun _ : ℕ ↦ L) 2) :
    (headShift y) 1 = 0 := by
  rw [headShift, LinearMap.mkContinuous_apply]
  rfl

omit [CompleteSpace L] in
lemma headShift_apply_succ_succ (y : lp (fun _ : ℕ ↦ L) 2) (n : ℕ) :
    (headShift y) (n + 2) = y (n + 1) := by
  rw [headShift, LinearMap.mkContinuous_apply]
  rfl

lemma adjoint_headShift_eq : (headShift (L := L)).adjoint = headBackShift := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hsum : Summable (fun n : ℕ ↦ ⟪x n, (headShift y) n⟫_ℂ) :=
    lp.summable_inner x (headShift y)
  have hsum1 : Summable (fun n : ℕ ↦ ⟪x (n + 1), (headShift y) (n + 1)⟫_ℂ) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ ⟪x n, (headShift y) n⟫_ℂ) 1).mpr hsum
  have hsum_back : Summable (fun n : ℕ ↦ ⟪(headBackShift x) n, y n⟫_ℂ) :=
    lp.summable_inner (headBackShift x) y
  rw [hsum_back.tsum_eq_zero_add, hsum.tsum_eq_zero_add, hsum1.tsum_eq_zero_add]
  have hb0 : (headBackShift x) 0 = x 0 := by
    rw [headBackShift, LinearMap.mkContinuous_apply]
    rfl
  have hbs (i : ℕ) : (headBackShift x) (i + 1) = x (i + 2) := by
    rw [headBackShift, LinearMap.mkContinuous_apply]
    rfl
  simp only [hb0, hbs, headShift_apply_zero, headShift_apply_one, headShift_apply_succ_succ,
    inner_zero_right, zero_add]

lemma adjoint_headShift_apply_zero (y : lp (fun _ : ℕ ↦ L) 2) :
    ((headShift (L := L)).adjoint y) 0 = y 0 := by
  rw [adjoint_headShift_eq, headBackShift, LinearMap.mkContinuous_apply]
  rfl

lemma adjoint_headShift_apply_succ (y : lp (fun _ : ℕ ↦ L) 2) (n : ℕ) :
    ((headShift (L := L)).adjoint y) (n + 1) = y (n + 2) := by
  rw [adjoint_headShift_eq, headBackShift, LinearMap.mkContinuous_apply]
  rfl

lemma adjoint_headShift_pow_apply_zero (m : ℕ) (y : lp (fun _ : ℕ ↦ L) 2) :
    (((headShift (L := L)).adjoint ^ m) y) 0 = y 0 := by
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ih ((headShift (L := L)).adjoint y), adjoint_headShift_apply_zero]

lemma adjoint_headShift_pow_apply_succ (m : ℕ) (y : lp (fun _ : ℕ ↦ L) 2) (k : ℕ) :
    (((headShift (L := L)).adjoint ^ m) y) (k + 1) = y (k + 1 + m) := by
  induction m generalizing y k with
  | zero => simp
  | succ m ih =>
    have hk : k + 1 + m = (k + m) + 1 := by omega
    rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ih ((headShift (L := L)).adjoint y) k, hk, adjoint_headShift_apply_succ]
    exact congrArg y (by omega)

omit [CompleteSpace L] in
lemma headShift_pow_apply_zero (m : ℕ) (y : lp (fun _ : ℕ ↦ L) 2) :
    ((headShift (L := L) ^ m) y) 0 = y 0 := by
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ih (headShift (L := L) y), headShift_apply_zero]

omit [CompleteSpace L] in
lemma headShift_pow_apply_succ (m : ℕ) (y : lp (fun _ : ℕ ↦ L) 2) (k : ℕ) :
    ((headShift (L := L) ^ m) y) (k + 1) = if m ≤ k then y (k + 1 - m) else 0 := by
  induction m generalizing y k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ih (headShift (L := L) y) k]
    cases k with
    | zero =>
      simp only [nonpos_iff_eq_zero, Nat.succ_ne_zero, ↓reduceIte]
      split_ifs with hm
      · subst hm
        exact headShift_apply_one y
      · rfl
    | succ j =>
      by_cases hmj : m ≤ j
      · have h1 : m + 1 ≤ j + 1 := Nat.succ_le_succ hmj
        have h2 : m ≤ j + 1 := Nat.le_succ_of_le hmj
        have hsub : j + 1 + 1 - m = (j - m) + 2 := by omega
        simp only [h1, h2, ↓reduceIte, hsub, headShift_apply_succ_succ]
        exact congrArg y (by omega)
      · have h1 : ¬ (m + 1 ≤ j + 1) := by omega
        by_cases h2 : m ≤ j + 1
        · have hsub : j + 1 + 1 - m = 1 := by omega
          simp [h1, h2, hsub, headShift_apply_one]
        · simp [h1, h2]

/-- Finite-prefix tail projection `Q_m := 1 - V^m (V†)^m` on `ℓ²(ℕ, L)`. -/
noncomputable def tailProj (m : ℕ) :
    lp (fun _ : ℕ ↦ L) 2 →L[ℂ] lp (fun _ : ℕ ↦ L) 2 :=
  1 - (headShift (L := L) ^ m) * ((headShift (L := L)).adjoint ^ m)

lemma tailProj_apply_zero (m : ℕ) (y : lp (fun _ : ℕ ↦ L) 2) :
    (tailProj m y) 0 = 0 := by
  simp [tailProj, ContinuousLinearMap.mul_def, headShift_pow_apply_zero,
    adjoint_headShift_pow_apply_zero]

lemma tailProj_apply_succ (m : ℕ) (y : lp (fun _ : ℕ ↦ L) 2) (k : ℕ) :
    (tailProj m y) (k + 1) = if k < m then y (k + 1) else 0 := by
  change (y - (headShift (L := L) ^ m) (((headShift (L := L)).adjoint ^ m) y)) (k + 1) = _
  rw [lp.coeFn_sub, Pi.sub_apply, headShift_pow_apply_succ]
  by_cases hkm : k < m
  · have hnot : ¬ (m ≤ k) := not_le.mpr hkm
    simp [hkm, hnot]
  · have hle : m ≤ k := not_lt.mp hkm
    have hk1 : k + 1 - m = (k - m) + 1 := by omega
    have heq : k - m + 1 + m = k + 1 := by omega
    simp [hkm, hle, hk1, adjoint_headShift_pow_apply_succ, heq]

lemma adjoint_tailProj (m : ℕ) : (tailProj (L := L) m).adjoint = tailProj m := by
  simp only [tailProj, ← ContinuousLinearMap.star_eq_adjoint, star_sub, star_one,
    star_mul, star_pow, star_star]

lemma tailProj_mul_tailProj (m : ℕ) :
    (tailProj (L := L) m) * (tailProj m) = tailProj m := by
  apply ContinuousLinearMap.ext; intro y
  apply lp.ext; ext n
  rcases n with _ | k
  · simp [ContinuousLinearMap.mul_def, tailProj_apply_zero]
  · simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, tailProj_apply_succ]
    split_ifs <;> simp

lemma adjoint_headShift_pow_mul_tailProj (m : ℕ) :
    ((headShift (L := L)).adjoint ^ m) * (tailProj m) = 0 := by
  apply ContinuousLinearMap.ext; intro y
  apply lp.ext; ext n
  rcases n with _ | k
  · simp [ContinuousLinearMap.mul_def, adjoint_headShift_pow_apply_zero, tailProj_apply_zero]
  · have hk1 : k + 1 + m = (k + m) + 1 := by omega
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      adjoint_headShift_pow_apply_succ, hk1, tailProj_apply_succ]
    have hnot : ¬ (k + m < m) := by omega
    simp [hnot]

lemma tailProj_mul_headShift_pow (m : ℕ) :
    (tailProj (L := L) m) * (headShift (L := L) ^ m) = 0 := by
  apply ContinuousLinearMap.ext; intro y
  apply lp.ext; ext n
  rcases n with _ | k
  · simp [ContinuousLinearMap.mul_def, tailProj_apply_zero]
  · simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      tailProj_apply_succ, headShift_pow_apply_succ]
    split_ifs with h1 h2
    · omega
    · rfl
    · rfl

lemma adjoint_headShift_pow_mul_headShift_pow (m : ℕ) :
    ((headShift (L := L)).adjoint ^ m) * (headShift (L := L) ^ m) = 1 := by
  apply ContinuousLinearMap.ext; intro y
  apply lp.ext; ext n
  rcases n with _ | k
  · simp [ContinuousLinearMap.mul_def, adjoint_headShift_pow_apply_zero,
      headShift_pow_apply_zero]
  · have hk1 : k + 1 + m = (k + m) + 1 := by omega
    have hle : m ≤ k + m := Nat.le_add_left m k
    have heq : k + m + 1 - m = k + 1 := by omega
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      adjoint_headShift_pow_apply_succ, hk1, headShift_pow_apply_succ]
    simp [hle, heq]

lemma commute_tailProj_ampliation (m : ℕ) (T : L →L[ℂ] L) :
    Commute (tailProj (L := L) m) (lp.ampliation ℕ 2 T) := by
  rw [Commute, SemiconjBy]
  apply ContinuousLinearMap.ext; intro y
  apply lp.ext; ext n
  rcases n with _ | k
  · simp [mul_apply_eq_comp, tailProj_apply_zero, lp.ampliation_apply_apply]
  · simp only [mul_apply_eq_comp, tailProj_apply_succ, lp.ampliation_apply_apply]
    split_ifs <;> simp

omit [InnerProductSpace ℂ L] [CompleteSpace L] in
private lemma norm_lpSingleZero (x : L) :
    ‖lp.single (E := fun _ : ℕ ↦ L) 2 0 x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have h1 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (lp.single (E := fun _ : ℕ ↦ L) 2 0 x)
  norm_num at h1
  rw [h1, tsum_eq_single 0]
  · simp
  · intro n hn; simp [hn]

/-- Rank-one-block projection `P₀` onto coordinate `0` of `ℓ²(ℕ, L)`. -/
noncomputable def headProj :
    lp (fun _ : ℕ ↦ L) 2 →L[ℂ] lp (fun _ : ℕ ↦ L) 2 :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ lp.single (E := fun _ : ℕ ↦ L) 2 0 (y 0)
      map_add' := fun _ _ ↦ by simp [lp.single_add]
      map_smul' := fun _ _ ↦ by simp [lp.single_smul] }
    1
    (fun y ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      change ‖lp.single (E := fun _ : ℕ ↦ L) 2 0 (y 0)‖ ^ 2 ≤ ‖y‖ ^ 2
      rw [norm_lpSingleZero]
      have h2 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) y
      norm_num at h2
      rw [h2]
      have hsum : Summable (fun n : ℕ ↦ ‖(y : ℕ → L) n‖ ^ 2) := summable_lp_norm_sq y
      have hnonneg : 0 ≤ ∑' n : ℕ, ‖(y : ℕ → L) (n + 1)‖ ^ 2 :=
        tsum_nonneg (L := SummationFilter.unconditional _) fun n ↦ sq_nonneg ‖(y : ℕ → L) (n + 1)‖
      rw [hsum.tsum_eq_zero_add]
      linarith)

omit [CompleteSpace L] in
lemma headProj_apply_zero (y : lp (fun _ : ℕ ↦ L) 2) :
    (headProj y) 0 = y 0 := by
  rw [headProj, LinearMap.mkContinuous_apply]
  simp [lp.single_apply]

omit [CompleteSpace L] in
lemma headProj_apply_succ (y : lp (fun _ : ℕ ↦ L) 2) (k : ℕ) :
    (headProj y) (k + 1) = 0 := by
  rw [headProj, LinearMap.mkContinuous_apply]
  simp [lp.single_apply]

lemma adjoint_headProj : (headProj (L := L)).adjoint = headProj := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, tsum_eq_single 0, tsum_eq_single 0]
  · simp [headProj_apply_zero]
  · intro n hn; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; simp [headProj_apply_succ]
  · intro n hn; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; simp [headProj_apply_succ]

omit [CompleteSpace L] in
lemma headProj_mul_headProj :
    (headProj (L := L)) * headProj = headProj := by
  apply ContinuousLinearMap.ext; intro y
  apply lp.ext; ext n
  rcases n with _ | k
  · simp [ContinuousLinearMap.mul_def, headProj_apply_zero]
  · simp [ContinuousLinearMap.mul_def, headProj_apply_succ]

omit [CompleteSpace L] in
lemma commute_headProj_ampliation (T : L →L[ℂ] L) :
    Commute (headProj (L := L)) (lp.ampliation ℕ 2 T) := by
  rw [Commute, SemiconjBy]
  apply ContinuousLinearMap.ext; intro y
  apply lp.ext; ext n
  rcases n with _ | k
  · simp [mul_apply_eq_comp, headProj_apply_zero, lp.ampliation_apply_apply]
  · simp [mul_apply_eq_comp, headProj_apply_succ, lp.ampliation_apply_apply]

/-- Strong convergence `(V†)^m y → P₀ y` as `m → ∞` on `ℓ²(ℕ, L)`. -/
theorem tendsto_adjoint_headShift_pow (y : lp (fun _ : ℕ ↦ L) 2) :
    Tendsto (fun m : ℕ ↦ ((headShift (L := L)).adjoint ^ m) y) atTop (𝓝 (headProj y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsum : Summable (fun n : ℕ ↦ ‖y n‖ ^ 2) := summable_lp_norm_sq y
  have htail : Tendsto (fun m : ℕ ↦ ∑' k : ℕ, ‖y (k + 1 + m)‖ ^ 2) atTop (𝓝 0) := by
    have hlim := hsum.hasSum.tendsto_sum_nat
    have heq (m : ℕ) : ∑' k : ℕ, ‖y (k + 1 + m)‖ ^ 2 =
        (∑' n : ℕ, ‖y n‖ ^ 2) - ∑ n ∈ Finset.range (m + 1), ‖y n‖ ^ 2 := by
      have hsplit := hsum.sum_add_tsum_nat_add (m + 1)
      have hshift : (∑' k : ℕ, ‖y (k + (m + 1))‖ ^ 2) = ∑' k : ℕ, ‖y (k + 1 + m)‖ ^ 2 := by
        refine tsum_congr fun k ↦ ?_
        exact congrArg (fun n ↦ ‖y n‖ ^ 2) (by omega)
      linarith
    simp_rw [heq]
    have hsub : Tendsto
        (fun m : ℕ ↦ (∑' n : ℕ, ‖y n‖ ^ 2) - ∑ n ∈ Finset.range (m + 1), ‖y n‖ ^ 2)
        atTop (𝓝 ((∑' n : ℕ, ‖y n‖ ^ 2) - ∑' n : ℕ, ‖y n‖ ^ 2)) :=
      tendsto_const_nhds.sub (hlim.comp (tendsto_add_atTop_nat 1))
    simpa only [sub_self] using hsub
  have hsq : Tendsto (fun m : ℕ ↦ ‖((headShift (L := L)).adjoint ^ m) y - headProj y‖ ^ 2)
      atTop (𝓝 0) := by
    refine htail.congr fun m ↦ ?_
    have h1 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      (((headShift (L := L)).adjoint ^ m) y - headProj y)
    have hsum_diff :
        Summable (fun n : ℕ ↦ ‖(((headShift (L := L)).adjoint ^ m) y - headProj y) n‖ ^ 2) :=
      summable_lp_norm_sq (((headShift (L := L)).adjoint ^ m) y - headProj y)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1
    rw [h1, hsum_diff.tsum_eq_zero_add]
    have h0 : (((headShift (L := L)).adjoint ^ m) y - headProj y) 0 = 0 := by
      rw [lp.coeFn_sub, Pi.sub_apply, adjoint_headShift_pow_apply_zero, headProj_apply_zero,
        sub_self]
    have hs (k : ℕ) : (((headShift (L := L)).adjoint ^ m) y - headProj y) (k + 1) =
        y (k + 1 + m) := by
      rw [lp.coeFn_sub, Pi.sub_apply, adjoint_headShift_pow_apply_succ, headProj_apply_succ,
        sub_zero]
    simp_rw [h0, hs, norm_zero, sq, zero_mul, zero_add]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simp only [Real.sqrt_zero, Function.comp_def] at hsqrt
  exact hsqrt.congr fun m ↦ Real.sqrt_sq (norm_nonneg _)

end DirectSumShiftOperator

section ShiftRepresentationSequence

universe u

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma ampliation_mul
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L] (S T : L →L[ℂ] L) :
    lp.ampliation ℕ 2 (S * T) = lp.ampliation ℕ 2 S * lp.ampliation ℕ 2 T := by
  apply ContinuousLinearMap.ext; intro y
  apply lp.ext; ext n
  simp [mul_apply_eq_comp, lp.ampliation_apply_apply]

/-- Approximating unital $\star$-representation
`π_m(a) = V^m ρ(a) (V†)^m + (1 - V^m (V†)^m) σ_∞(a)` on `ℓ²(ℕ, L)`. -/
noncomputable def shiftRepApprox
    {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (ρ : A →⋆ₐ[ℂ] (lp (fun _ : ℕ ↦ L) 2 →L[ℂ] lp (fun _ : ℕ ↦ L) 2))
    (σ : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (m : ℕ) :
    A →⋆ₐ[ℂ] (lp (fun _ : ℕ ↦ L) 2 →L[ℂ] lp (fun _ : ℕ ↦ L) 2) where
  toFun a :=
    (headShift (L := L) ^ m) * (ρ a) * ((headShift (L := L)).adjoint ^ m) +
      (tailProj (L := L) m) * (lp.ampliation ℕ 2 (σ a))
  map_one' := by
    simp [tailProj]
  map_mul' a b := by
    have hcommA : (tailProj (L := L) m) * (lp.ampliation ℕ 2 (σ a)) =
        (lp.ampliation ℕ 2 (σ a)) * (tailProj (L := L) m) :=
      (commute_tailProj_ampliation m (σ a)).eq
    have hamp : lp.ampliation ℕ 2 (σ a * σ b) =
        lp.ampliation ℕ 2 (σ a) * lp.ampliation ℕ 2 (σ b) :=
      ampliation_mul (σ a) (σ b)
    simp only [map_mul, mul_add, add_mul, mul_assoc]
    rw [← mul_assoc ((headShift (L := L)).adjoint ^ m) (headShift ^ m),
      adjoint_headShift_pow_mul_headShift_pow, one_mul,
      ← mul_assoc ((headShift (L := L)).adjoint ^ m) (tailProj m),
      adjoint_headShift_pow_mul_tailProj, zero_mul, mul_zero,
      ← mul_assoc (tailProj m) (lp.ampliation ℕ 2 (σ a)),
      hcommA, mul_assoc (lp.ampliation ℕ 2 (σ a)) (tailProj m),
      ← mul_assoc (tailProj m) (headShift ^ m),
      tailProj_mul_headShift_pow, zero_mul, mul_zero,
      ← mul_assoc (lp.ampliation ℕ 2 (σ a)) (tailProj m) (lp.ampliation ℕ 2 (σ b)),
      ← hcommA, mul_assoc (tailProj m) (lp.ampliation ℕ 2 (σ a)),
      ← mul_assoc (tailProj m) (tailProj m),
      tailProj_mul_tailProj, hamp]
    simp only [mul_zero, zero_add, add_zero]
  map_zero' := by simp
  map_add' a b := by
    simp only [map_add, mul_add, add_mul]
    abel
  commutes' c := by
    simp [Algebra.algebraMap_eq_smul_one, ← smul_add, tailProj]
  map_star' a := by
    have hcomm : (lp.ampliation ℕ 2 (σ (star a))) * (tailProj (L := L) m) =
        (tailProj (L := L) m) * (lp.ampliation ℕ 2 (σ (star a))) :=
      (commute_tailProj_ampliation m (σ (star a))).eq.symm
    simp only [star_add, star_mul, star_pow, lp.star_ampliation, ← map_star ρ, ← map_star σ]
    simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint,
      adjoint_tailProj]
    rw [hcomm, mul_assoc]

omit [PartialOrder A] [StarOrderedRing A] in
@[simp]
theorem shiftRepApprox_apply
    {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (ρ : A →⋆ₐ[ℂ] (lp (fun _ : ℕ ↦ L) 2 →L[ℂ] lp (fun _ : ℕ ↦ L) 2))
    (σ : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (m : ℕ) (a : A) :
    shiftRepApprox ρ σ m a =
      (headShift (L := L) ^ m) * (ρ a) * ((headShift (L := L)).adjoint ^ m) +
        (tailProj (L := L) m) * (lp.ampliation ℕ 2 (σ a)) := rfl

/-- Asymptotic unital $\star$-representation
`π_∞(a) = P₀ (ι₀ πL(a) ι₀†) P₀ + (1 - P₀) σ_∞(a)` on `ℓ²(ℕ, L)`. -/
noncomputable def shiftRepLimit
    {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (πL : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (σ : A →⋆ₐ[ℂ] (L →L[ℂ] L)) :
    A →⋆ₐ[ℂ] (lp (fun _ : ℕ ↦ L) 2 →L[ℂ] lp (fun _ : ℕ ↦ L) 2) where
  toFun a :=
    (headProj (L := L)) * (lp.ampliation ℕ 2 (πL a)) * (headProj (L := L)) +
      (1 - (headProj (L := L))) * (lp.ampliation ℕ 2 (σ a))
  map_one' := by
    simp [headProj_mul_headProj]
  map_mul' a b := by
    have hcommP : (headProj (L := L)) * (lp.ampliation ℕ 2 (πL b)) =
        (lp.ampliation ℕ 2 (πL b)) * (headProj (L := L)) :=
      (commute_headProj_ampliation (πL b)).eq
    have hcommA1 : (1 - (headProj (L := L))) * (lp.ampliation ℕ 2 (σ a)) =
        (lp.ampliation ℕ 2 (σ a)) * (1 - (headProj (L := L))) := by
      have h := (commute_headProj_ampliation (σ a)).eq
      simp only [sub_mul, mul_sub, one_mul, mul_one, h]
    have hidem : (1 - (headProj (L := L))) * (1 - (headProj (L := L))) = 1 - headProj := by
      simp [sub_mul, mul_sub, headProj_mul_headProj]
    have horth1 : (headProj (L := L)) * (1 - (headProj (L := L))) = 0 := by
      simp [mul_sub, headProj_mul_headProj]
    have horth2 : (1 - (headProj (L := L))) * (headProj (L := L)) = 0 := by
      simp [sub_mul, headProj_mul_headProj]
    have hampP : lp.ampliation ℕ 2 (πL a * πL b) =
        lp.ampliation ℕ 2 (πL a) * lp.ampliation ℕ 2 (πL b) :=
      ampliation_mul (πL a) (πL b)
    have hampS : lp.ampliation ℕ 2 (σ a * σ b) =
        lp.ampliation ℕ 2 (σ a) * lp.ampliation ℕ 2 (σ b) :=
      ampliation_mul (σ a) (σ b)
    simp only [map_mul, mul_add, add_mul, mul_assoc]
    rw [← mul_assoc (headProj (L := L)) (headProj (L := L)),
      headProj_mul_headProj,
      ← mul_assoc (headProj (L := L)) (1 - headProj),
      horth1, zero_mul, mul_zero,
      ← mul_assoc (1 - headProj) (lp.ampliation ℕ 2 (σ a)),
      hcommA1, mul_assoc (lp.ampliation ℕ 2 (σ a)) (1 - headProj),
      ← mul_assoc (1 - headProj) (headProj (L := L)),
      horth2, zero_mul, mul_zero,
      ← mul_assoc (lp.ampliation ℕ 2 (σ a)) (1 - headProj) (lp.ampliation ℕ 2 (σ b)),
      ← hcommA1, mul_assoc (1 - headProj) (lp.ampliation ℕ 2 (σ a)),
      ← mul_assoc (1 - headProj) (1 - headProj), hidem,
      hampP, hampS,
      ← mul_assoc (headProj (L := L)) (lp.ampliation ℕ 2 (πL b)) headProj,
      hcommP, mul_assoc (lp.ampliation ℕ 2 (πL b)) headProj headProj,
      headProj_mul_headProj, mul_assoc (lp.ampliation ℕ 2 (πL a))]
    simp only [mul_zero, zero_add, add_zero]
  map_zero' := by simp
  map_add' a b := by
    simp only [map_add, mul_add, add_mul]
    abel
  commutes' c := by
    simp [Algebra.algebraMap_eq_smul_one, ← smul_add, headProj_mul_headProj]
  map_star' a := by
    have hcommP : (lp.ampliation ℕ 2 (πL (star a))) * (headProj (L := L)) =
        (headProj (L := L)) * (lp.ampliation ℕ 2 (πL (star a))) :=
      (commute_headProj_ampliation (πL (star a))).eq.symm
    have hcomm1 : (lp.ampliation ℕ 2 (σ (star a))) * (1 - (headProj (L := L))) =
        (1 - (headProj (L := L))) * (lp.ampliation ℕ 2 (σ (star a))) := by
      have h := (commute_headProj_ampliation (σ (star a))).eq.symm
      simp only [sub_mul, mul_sub, one_mul, mul_one, h]
    simp only [star_add, star_mul, star_sub, star_one, lp.star_ampliation, ← map_star πL,
      ← map_star σ]
    simp only [ContinuousLinearMap.star_eq_adjoint, adjoint_headProj]
    rw [hcomm1]
    conv_lhs => rw [hcommP.symm, mul_assoc, headProj_mul_headProj]
    conv_rhs => rw [← mul_assoc (headProj (L := L)), hcommP.symm, mul_assoc,
      headProj_mul_headProj]

omit [PartialOrder A] [StarOrderedRing A] in
@[simp]
theorem shiftRepLimit_apply
    {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (πL : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (σ : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (a : A) :
    shiftRepLimit πL σ a =
      (headProj (L := L)) * (lp.ampliation ℕ 2 (πL a)) * (headProj (L := L)) +
        (1 - (headProj (L := L))) * (lp.ampliation ℕ 2 (σ a)) := rfl

omit [PartialOrder A] [StarOrderedRing A] in
/-- WOT convergence of `shiftRepApprox ρ σ m a` as `m → ∞`. -/
theorem tendsto_wot_shiftRepApprox
    {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (ρ : A →⋆ₐ[ℂ] (lp (fun _ : ℕ ↦ L) 2 →L[ℂ] lp (fun _ : ℕ ↦ L) 2))
    (σ : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (a : A)
    (x y : lp (fun _ : ℕ ↦ L) 2) :
    Tendsto (fun m : ℕ ↦ ⟪x, shiftRepApprox ρ σ m a y⟫_ℂ) atTop
      (𝓝 (⟪headProj x, ρ a (headProj y)⟫_ℂ +
        ⟪x, ((1 - headProj (L := L)) * (lp.ampliation ℕ 2 (σ a))) y⟫_ℂ)) := by
  have heq (m : ℕ) : ⟪x, shiftRepApprox ρ σ m a y⟫_ℂ =
      ⟪((headShift (L := L)).adjoint ^ m) x, ρ a (((headShift (L := L)).adjoint ^ m) y)⟫_ℂ +
        (⟪x, lp.ampliation ℕ 2 (σ a) y⟫_ℂ -
          ⟪((headShift (L := L)).adjoint ^ m) x,
            ((headShift (L := L)).adjoint ^ m) (lp.ampliation ℕ 2 (σ a) y)⟫_ℂ) := by
    simp only [shiftRepApprox_apply, add_apply, mul_apply_eq_comp, inner_add_right, tailProj,
      sub_apply, one_apply_eq_self, inner_sub_right]
    rw [← ContinuousLinearMap.adjoint_inner_left ((headShift (L := L)) ^ m),
      ← ContinuousLinearMap.adjoint_inner_left ((headShift (L := L)) ^ m),
      ← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint]
  simp_rw [heq]
  have h1 : Tendsto
      (fun m : ℕ ↦ ⟪((headShift (L := L)).adjoint ^ m) x,
        ρ a (((headShift (L := L)).adjoint ^ m) y)⟫_ℂ)
      atTop (𝓝 ⟪headProj x, ρ a (headProj y)⟫_ℂ) :=
    (tendsto_adjoint_headShift_pow x).inner
      ((ρ a).continuous.tendsto (headProj y) |>.comp (tendsto_adjoint_headShift_pow y))
  have h2 : Tendsto
      (fun m : ℕ ↦ ⟪((headShift (L := L)).adjoint ^ m) x,
        ((headShift (L := L)).adjoint ^ m) (lp.ampliation ℕ 2 (σ a) y)⟫_ℂ)
      atTop (𝓝 ⟪headProj x, headProj (lp.ampliation ℕ 2 (σ a) y)⟫_ℂ) :=
    (tendsto_adjoint_headShift_pow x).inner
      (tendsto_adjoint_headShift_pow (lp.ampliation ℕ 2 (σ a) y))
  have hrhs : ⟪x, ((1 - headProj (L := L)) * (lp.ampliation ℕ 2 (σ a))) y⟫_ℂ =
      ⟪x, lp.ampliation ℕ 2 (σ a) y⟫_ℂ - ⟪headProj x, headProj (lp.ampliation ℕ 2 (σ a) y)⟫_ℂ := by
    simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self, inner_sub_right]
    congr 1
    conv_lhs =>
      rw [← headProj_mul_headProj (L := L), mul_apply_eq_comp,
        ← adjoint_headProj (L := L), ContinuousLinearMap.adjoint_inner_right, adjoint_headProj]
  rw [hrhs]
  exact h1.add (tendsto_const_nhds.sub h2)

end ShiftRepresentationSequence

end Papers.arxiv_2501_04709
