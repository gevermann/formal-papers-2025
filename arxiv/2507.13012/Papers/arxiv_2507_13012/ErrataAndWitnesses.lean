module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuolin Du, Yisheng Song, "A Nonparallel
   Support Tensor Machine for Binary Classification based Large Margin Distribution and
   Iterative Optimization", arXiv:2507.13012 (v1), https://arxiv.org/abs/2507.13012. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13012.DecisionAndConvergence

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Statement Discrepancy Counterexamples and Joint Intended-Domain Witnesses

Concrete 3rd-order (`2 × 2 × 2`) real tensor counterexamples for the three compiled statement
discrepancies documented in `README.md#formalization-notes` (`arXiv:2507.13012v1`), together
with rank-2 (`R = 2`) joint non-vacuity witnesses inhabiting all hypotheses and conclusions of the
mode-`j` Representer, Wolfe dual, decision-function, and Algorithm 1 convergence theorems
simultaneously.

## Main declarations

* `Papers.arxiv_2507_13012.erratum_marginVariance_counterexample`: `2 × 2 × 2` tensor instance
  with pairwise distinct nonzero samples (`Function.Injective`) where `marginVar` vanishes for both
  standing single-class label vectors `fun _ ↦ 1` and `fun _ ↦ -1` while `marginVarDiag = 1 / 2`.
* `Papers.arxiv_2507_13012.erratum_coeffHessian_singular_counterexample`: `2 × 2 × 2` rank-1
  instance (`c_reg = 1`, `lam_var = 1`, `gramOther` positive definite, four distinct nonzero
  sample tensors with nonzero transformed vectors) where `coeffHessian` is singular (`det = 0`,
  not `PosDef`) for both `centeringMat 2` and `diagVarMat 2`, while `primalHessian` is `PosDef`.
* `Papers.arxiv_2507_13012.erratum_decisionFunction_missing_sqrt_counterexample`: `2 × 2 × 2`
  rank-1 CP tensor instance (`‖𝒲‖_F = 2`, `⟨𝒲, 𝒲⟩ = 4`) separating unrooted denominators (`= 1`)
  from the perpendicular hyperplane distance (`= 2`).
* `Papers.arxiv_2507_13012.joint_lmd_npstm_witness`,
  `Papers.arxiv_2507_13012.joint_lmd_npstm_witness_diagVarMat`: `2 × 2 × 2` rank-2 (`R = 2`)
  witnesses satisfying all hypotheses and conclusions of the Representer, Wolfe dual, and
  Algorithm 1 convergence theorems.

## Source correspondence

Compiled source `STM1.tex` (`arXiv:2507.13012v1`):
* Equation `\label{3.2}` (L363–386): `erratum_marginVariance_counterexample`.
* Section 3.1 / Theorem `\label{th4.2}` (L424–429, L700, L722):
  `erratum_coeffHessian_singular_counterexample`.
* Decision-function theorem (L729–742): `erratum_decisionFunction_missing_sqrt_counterexample`.
* Representer, Wolfe dual, and Algorithm 1 convergence theorems (L575–981):
  `joint_lmd_npstm_witness`, `joint_lmd_npstm_witness_diagVarMat`.

## Formalization Notes

Verifies on `2 × 2 × 2` tensors the three discrepancies in `README.md#formalization-notes`
(`arXiv:2507.13012v1`): (1) omitted cross terms in Equation `\label{3.2}` (`STM1.tex:363-386`);
(2) unstated full-column-rank condition on `V^{(j)}` for nonsingularity of `G_1, G_2`
(`STM1.tex:424-429`, `700`, `722`); (3) omitted square roots in the first two denominators of the
decision-function theorem (`STM1.tex:729-742`).
-/

public section

namespace Papers.arxiv_2507_13012

open scoped Matrix

/-! ### Private 3rd-Order `2 × 2 × 2` Tensor Helpers -/

private def basis3 (a b c : Fin 2) : Tensor (fun _ : Fin 3 ↦ 2) :=
  fun idx ↦ if idx = ![a, b, c] then 1 else 0
private lemma basis3_self (a b c : Fin 2) : basis3 a b c ![a, b, c] = 1 := by simp [basis3]
private lemma basis3_ne_zero (a b c : Fin 2) : basis3 a b c ≠ 0 :=
  fun h ↦ one_ne_zero ((basis3_self a b c).symm.trans (congrFun h ![a, b, c]))
private lemma frobeniusInner_basis3_left (a b c : Fin 2) (𝒳 : Tensor (fun _ : Fin 3 ↦ 2)) :
    Matrix.frobeniusInner (basis3 a b c) 𝒳 = 𝒳 ![a, b, c] := by
  rw [Matrix.frobeniusInner_def]; simp [basis3]
private lemma frobeniusInner_basis3_right (𝒲 : Tensor (fun _ : Fin 3 ↦ 2)) (a b c : Fin 2) :
    Matrix.frobeniusInner 𝒲 (basis3 a b c) = 𝒲 ![a, b, c] := by
  rw [Matrix.frobeniusInner_comm, frobeniusInner_basis3_left]

private lemma gramOther_otherModesKhatriRao_eq_one {R : ℕ}
    {U : (k : Fin 3) → Matrix (Fin 2) (Fin R) ℝ} {j : Fin 3}
    {F : Matrix (Fin 2) (Fin R) ℝ} (hU : ∀ s : Fin 2, U (skipMode j s) = F) (hF : Fᵀ * F = 1) :
    gramOther (otherModesKhatriRao U j) = 1 := by
  ext r₁ r₂
  rw [gramOther_def, Matrix.mul_apply, ← (modeColEquiv (fun _ : Fin 3 ↦ 2) j).sum_comp]
  simp only [Matrix.transpose_apply, otherModesKhatriRao_apply_modeColEquiv, hU]
  change (∑ x : Fin 2 → Fin 2, (∏ s : Fin 2, F (x s) r₁) * (∏ s : Fin 2, F (x s) r₂)) =
    (1 : Matrix (Fin R) (Fin R) ℝ) r₁ r₂
  simp only [Fin.prod_univ_two]
  have hsum : (∑ x : Fin 2 → Fin 2, F (x 0) r₁ * F (x 1) r₁ * (F (x 0) r₂ * F (x 1) r₂)) =
      ∑ p : Fin 2 × Fin 2, F p.1 r₁ * F p.2 r₁ * (F p.1 r₂ * F p.2 r₂) :=
    Fintype.sum_equiv (piFinTwoEquiv fun _ ↦ Fin 2) _ _ fun _ ↦ rfl
  rw [hsum, Fintype.sum_prod_type]
  have hfac : (∑ a : Fin 2, ∑ b : Fin 2, F a r₁ * F b r₁ * (F a r₂ * F b r₂)) =
      ((Fᵀ * F) r₁ r₂) * ((Fᵀ * F) r₁ r₂) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]; ring
  rw [hfac, hF, Matrix.one_apply]; split_ifs <;> ring

private lemma tildeSampleVec_apply_of_gramOther_eq_one {R : ℕ}
    {U : (k : Fin 3) → Matrix (Fin 2) (Fin R) ℝ} {j : Fin 3}
    (hgram : gramOther (otherModesKhatriRao U j) = 1)
    (𝒳 : Tensor (fun _ : Fin 3 ↦ 2)) (p : Fin R × Fin 2) :
    tildeSampleVec U j 𝒳 p =
      Matrix.frobeniusInner (cpTensor (Function.update U j (Matrix.single p.2 p.1 1))) 𝒳 := by
  have hA : (gramOther (otherModesKhatriRao U j)).PosDef := hgram ▸ Matrix.PosDef.one
  have htf : tildeFactor (otherModesKhatriRao U j) (Matrix.single p.2 p.1 1) =
      Matrix.single p.2 p.1 1 := by
    rw [tildeFactor_def, gramSqrt_def, hgram, Matrix.posSemidefRpow_one_matrix, Matrix.mul_one]
  rw [frobeniusInner_cpTensor_update_eq_dotProduct_tilde hA, htf, Matrix.vec_single]; simp

private lemma transpose_mul_self_single_zero :
    (Matrix.single (0 : Fin 2) (0 : Fin 1) (1 : ℝ))ᵀ *
      Matrix.single (0 : Fin 2) (0 : Fin 1) (1 : ℝ) = 1 := by
  ext r₁ r₂; fin_cases r₁; fin_cases r₂; simp [Matrix.mul_apply, Fin.sum_univ_two]

/-! ### 1. Margin Variance Diagonal Proxy Counterexample -/

/-- Concrete `2 × 2 × 2` 3rd-order tensor instance with `m = 2` pairwise distinct nonzero sample
tensors `𝒳` (`Function.Injective 𝒳`) and nonzero weight tensor `𝒲` for which the true empirical
margin variance vanishes under both standing single-class label vectors `fun _ ↦ 1` (`y₁`) and
`fun _ ↦ -1` (`y₂`), while the diagonal variance expression `marginVarDiag 𝒳 𝒲` equals `1 / 2`. -/
theorem erratum_marginVariance_counterexample :
    ∃ (𝒳 : Fin 2 → Tensor (fun _ : Fin 3 ↦ 2)) (𝒲 : Tensor (fun _ : Fin 3 ↦ 2)),
      𝒲 ≠ 0 ∧ (∀ p, 𝒳 p ≠ 0) ∧ Function.Injective 𝒳 ∧
      marginVar (fun _ ↦ (1 : ℝ)) 𝒳 𝒲 = 0 ∧
      marginVar (fun _ ↦ (-1 : ℝ)) 𝒳 𝒲 = 0 ∧
      marginVarDiag 𝒳 𝒲 = 1 / 2 ∧
      marginVar (fun _ ↦ (1 : ℝ)) 𝒳 𝒲 ≠ marginVarDiag 𝒳 𝒲 ∧
      marginVar (fun _ ↦ (-1 : ℝ)) 𝒳 𝒲 ≠ marginVarDiag 𝒳 𝒲 := by
  let 𝒲 : Tensor (fun _ : Fin 3 ↦ 2) := basis3 0 0 0
  let 𝒳 : Fin 2 → Tensor (fun _ : Fin 3 ↦ 2) := ![basis3 0 0 0, basis3 0 0 0 + basis3 1 1 1]
  have hinner0 : Matrix.frobeniusInner 𝒲 (𝒳 0) = 1 := by
    dsimp only [𝒲, 𝒳]; simp only [Matrix.cons_val_zero]
    rw [frobeniusInner_basis3_left, basis3_self]
  have hinner1 : Matrix.frobeniusInner 𝒲 (𝒳 1) = 1 := by
    dsimp only [𝒲, 𝒳]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [frobeniusInner_basis3_left, Pi.add_apply, basis3_self]
    have h01 : (![0, 0, 0] : Fin 3 → Fin 2) ≠ ![1, 1, 1] := by decide
    simp [basis3, h01]
  have h𝒳_ne : ∀ p, 𝒳 p ≠ 0 := fun p h0 ↦ by
    have hp := congrFun h0 ![0, 0, 0]
    fin_cases p
    · simp [𝒳, basis3] at hp
    · have h01 : (![0, 0, 0] : Fin 3 → Fin 2) ≠ ![1, 1, 1] := by decide
      simp [𝒳, basis3, h01] at hp
  have hinj : Function.Injective 𝒳 := fun p₁ p₂ h ↦ by
    fin_cases p₁ <;> fin_cases p₂
    · rfl
    · have h1 := congrFun h ![1, 1, 1]
      have h10 : (![1, 1, 1] : Fin 3 → Fin 2) ≠ ![0, 0, 0] := by decide
      simp [𝒳, basis3, h10] at h1
    · have h1 := congrFun h ![1, 1, 1]
      have h10 : (![1, 1, 1] : Fin 3 → Fin 2) ≠ ![0, 0, 0] := by decide
      simp [𝒳, basis3, h10] at h1
    · rfl
  have hmean_pos : marginMean (fun _ ↦ (1 : ℝ)) 𝒳 𝒲 = 1 := by
    rw [marginMean_def, Fin.sum_univ_two, marginVec_apply, marginVec_apply, hinner0, hinner1]
    norm_num
  have hmean_neg : marginMean (fun _ ↦ (-1 : ℝ)) 𝒳 𝒲 = -1 := by
    rw [marginMean_def, Fin.sum_univ_two, marginVec_apply, marginVec_apply, hinner0, hinner1]
    norm_num
  have hvar_pos : marginVar (fun _ ↦ (1 : ℝ)) 𝒳 𝒲 = 0 := by
    rw [marginVar_def, Fin.sum_univ_two, marginVec_apply, marginVec_apply, hinner0, hinner1,
      hmean_pos]
    norm_num
  have hvar_neg : marginVar (fun _ ↦ (-1 : ℝ)) 𝒳 𝒲 = 0 := by
    rw [marginVar_def, Fin.sum_univ_two, marginVec_apply, marginVec_apply, hinner0, hinner1,
      hmean_neg]
    norm_num
  have hdiag : marginVarDiag 𝒳 𝒲 = 1 / 2 := by
    rw [marginVarDiag_def, Fin.sum_univ_two, hinner0, hinner1]; norm_num
  exact ⟨𝒳, 𝒲, basis3_ne_zero 0 0 0, h𝒳_ne, hinj, hvar_pos, hvar_neg, hdiag,
    by rw [hvar_pos, hdiag]; norm_num, by rw [hvar_neg, hdiag]; norm_num⟩

/-! ### 2. Coefficient-Space Hessian Singularity Counterexample -/

/-- Concrete `2 × 2 × 2` 3rd-order rank-1 (`R = 1`) tensor instance with `c_reg = 1`,
`lam_var = 1`, positive definite other-mode Gram matrix `A = gramOther (otherModesKhatriRao U 0)`,
and four pairwise distinct nonzero sample tensors whose mode-`0` transformed sample vectors are
all nonzero, for which `coeffHessian` is singular (`det = 0`, not `PosDef`) under both
`centeringMat 2` and `diagVarMat 2`, whereas `primalHessian` is positive definite for both. -/
theorem erratum_coeffHessian_singular_counterexample :
    ∃ (U : (k : Fin 3) → Matrix (Fin 2) (Fin 1) ℝ)
      (X_same X_opp : Fin 2 → Tensor (fun _ : Fin 3 ↦ 2)),
      let X_vec := fun p ↦ tildeSampleVec U 0 (X_same p)
      let Y_vec := fun q ↦ tildeSampleVec U 0 (X_opp q)
      (gramOther (otherModesKhatriRao U 0)).PosDef ∧
      (∀ p, X_vec p ≠ 0) ∧ (∀ q, Y_vec q ≠ 0) ∧
      Function.Injective X_same ∧ Function.Injective X_opp ∧ (∀ p q, X_same p ≠ X_opp q) ∧
      ¬ (coeffHessian X_vec Y_vec (centeringMat 2) 1 1).PosDef ∧
      Matrix.det (coeffHessian X_vec Y_vec (centeringMat 2) 1 1) = 0 ∧
      ¬ (coeffHessian X_vec Y_vec (diagVarMat 2) 1 1).PosDef ∧
      Matrix.det (coeffHessian X_vec Y_vec (diagVarMat 2) 1 1) = 0 ∧
      (primalHessian X_vec Y_vec (centeringMat 2) 1 1).PosDef ∧
      (primalHessian X_vec Y_vec (diagVarMat 2) 1 1).PosDef := by
  let F : Matrix (Fin 2) (Fin 1) ℝ := Matrix.single 0 0 1
  let U : (k : Fin 3) → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ F
  let X_same : Fin 2 → Tensor (fun _ : Fin 3 ↦ 2) := fun p ↦ basis3 p 0 0
  let X_opp : Fin 2 → Tensor (fun _ : Fin 3 ↦ 2) := fun q ↦ (2 : ℝ) • basis3 q 0 0
  let X_vec := fun p ↦ tildeSampleVec U 0 (X_same p)
  let Y_vec := fun q ↦ tildeSampleVec U 0 (X_opp q)
  have hgram : gramOther (otherModesKhatriRao U 0) = 1 :=
    gramOther_otherModesKhatriRao_eq_one (fun _ ↦ rfl) transpose_mul_self_single_zero
  have hA : (gramOther (otherModesKhatriRao U 0)).PosDef := hgram ▸ Matrix.PosDef.one
  have hX_eval (a : Fin 2) (p : Fin 1 × Fin 2) :
      tildeSampleVec U 0 (basis3 a 0 0) p = if p.2 = a then 1 else 0 := by
    rcases p with ⟨r, i⟩; fin_cases r
    rw [tildeSampleVec_apply_of_gramOther_eq_one hgram, frobeniusInner_basis3_right,
      cpTensor_apply, Fin.sum_univ_one, Fin.prod_univ_three]
    simp [U, F, Matrix.single, eq_comm]
  have hY_eval (q : Fin 2) (p : Fin 1 × Fin 2) : Y_vec q p = 2 * X_vec q p := by
    simp only [Y_vec, X_vec, X_opp, X_same, tildeSampleVec_apply_of_gramOther_eq_one hgram,
      Matrix.frobeniusInner_smul_right]
  have hX_ne : ∀ p, X_vec p ≠ 0 := fun p h0 ↦ by
    have hp := congrFun h0 (0, p); simp [X_vec, X_same, hX_eval] at hp
  have hY_ne : ∀ q, Y_vec q ≠ 0 := fun q h0 ↦ by
    have hq := congrFun h0 (0, q); simp [hY_eval, X_vec, X_same, hX_eval] at hq
  have hinj_same : Function.Injective X_same := fun p₁ p₂ h ↦ by
    by_cases hp : p₁ = p₂; · exact hp
    have h0 := congrFun h ![p₁, 0, 0]; simp [X_same, basis3, hp] at h0
  have hinj_opp : Function.Injective X_opp := fun q₁ q₂ h ↦ by
    by_cases hq : q₁ = q₂; · exact hq
    have h0 := congrFun h ![q₁, 0, 0]; simp [X_opp, basis3, hq] at h0
  have hdisj : ∀ p q, X_same p ≠ X_opp q := fun p q h ↦ by
    have hq := congrFun h ![q, 0, 0]
    by_cases hpq : q = p <;> simp [X_same, X_opp, basis3, hpq] at hq
  let β₀ : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![2, 0] ![-1, 0]
  have hβ₀_ne : β₀ ≠ 0 := fun h0 ↦ by have h := congrFun h0 (Sum.inl 0); norm_num [β₀] at h
  have hVβ₀ : sampleMatrix X_vec Y_vec *ᵥ β₀ = 0 := by
    ext idx; change (∑ s : Fin 2 ⊕ Fin 2, sampleMatrix X_vec Y_vec idx s * β₀ s) = 0
    rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [sampleMatrix_apply_inl, sampleMatrix_apply_inr, β₀, Sum.elim_inl, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one, hY_eval]; ring
  have hnot_inj : ¬ Function.Injective (sampleMatrix X_vec Y_vec).mulVec := fun hinj ↦
    hβ₀_ne (hinj (by rw [hVβ₀, Matrix.mulVec_zero]))
  have hsing (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S.PosSemidef) :
      ¬ (coeffHessian X_vec Y_vec S 1 1).PosDef ∧
        Matrix.det (coeffHessian X_vec Y_vec S 1 1) = 0 ∧
        (primalHessian X_vec Y_vec S 1 1).PosDef := by
    have hGβ₀ : coeffHessian X_vec Y_vec S 1 1 *ᵥ β₀ = 0 := by
      rw [coeffHessian_eq_transpose_mul_primalHessian_mul, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVβ₀, Matrix.mulVec_zero,
        Matrix.mulVec_zero]
    exact ⟨fun hpd ↦ hnot_inj ((posDef_coeffHessian_iff X_vec Y_vec hS zero_lt_one zero_le_one).mp
        hpd), Matrix.exists_mulVec_eq_zero_iff.mp ⟨β₀, hβ₀_ne, hGβ₀⟩,
      posDef_primalHessian X_vec Y_vec hS zero_lt_one zero_le_one⟩
  obtain ⟨hc1, hc2, hc3⟩ := hsing (centeringMat 2) (posSemidef_centeringMat 2)
  obtain ⟨hd1, hd2, hd3⟩ := hsing (diagVarMat 2) (posSemidef_diagVarMat (by norm_num))
  exact ⟨U, X_same, X_opp, hA, hX_ne, hY_ne, hinj_same, hinj_opp, hdisj,
    hc1, hc2, hd1, hd2, hc3, hd3⟩

/-! ### 3. Decision Function Missing Square-Root Counterexample -/

/-- Concrete `2 × 2 × 2` 3rd-order rank-1 (`R = 1`) CP tensor instance with `‖𝒲‖_F = 2`
(`⟨𝒲, 𝒲⟩ = 4`) and positive definite `gramOther (otherModesKhatriRao U 0)`, showing that the
unrooted ratios `|⟨𝒲, 𝒳⟩| / ⟨𝒲, 𝒲⟩` and `|vec(Ũ)ᵀ vec(X̃)| / (vec(Ũ)ᵀ vec(Ũ))` equal `1` whereas
the perpendicular distance `|⟨𝒲, 𝒳⟩| / ‖𝒲‖_F` and its rooted vectorized counterpart equal `2`. -/
theorem erratum_decisionFunction_missing_sqrt_counterexample :
    ∃ (U : (k : Fin 3) → Matrix (Fin 2) (Fin 1) ℝ) (𝒳 : Tensor (fun _ : Fin 3 ↦ 2)),
      let 𝒲 := cpTensor U
      let uVec := (tildeFactor (otherModesKhatriRao U 0) (U 0)).vec
      (gramOther (otherModesKhatriRao U 0)).PosDef ∧
      𝒲 ≠ 0 ∧ Matrix.frobeniusInner 𝒲 𝒲 = 4 ∧ Matrix.frobeniusNorm 𝒲 = 2 ∧
      |Matrix.frobeniusInner 𝒲 𝒳| / Matrix.frobeniusInner 𝒲 𝒲 = 1 ∧
      |uVec ⬝ᵥ tildeSampleVec U 0 𝒳| / (uVec ⬝ᵥ uVec) = 1 ∧
      |Matrix.frobeniusInner 𝒲 𝒳| / Matrix.frobeniusNorm 𝒲 = 2 ∧
      |uVec ⬝ᵥ tildeSampleVec U 0 𝒳| / Real.sqrt (uVec ⬝ᵥ uVec) = 2 ∧
      |Matrix.frobeniusInner 𝒲 𝒳| / Matrix.frobeniusInner 𝒲 𝒲 ≠
        |Matrix.frobeniusInner 𝒲 𝒳| / Matrix.frobeniusNorm 𝒲 := by
  let F : Matrix (Fin 2) (Fin 1) ℝ := Matrix.single 0 0 1
  let U : (k : Fin 3) → Matrix (Fin 2) (Fin 1) ℝ :=
    Function.update (fun _ ↦ F) 0 (Matrix.single 0 0 2)
  let 𝒲 := cpTensor U; let uVec := (tildeFactor (otherModesKhatriRao U 0) (U 0)).vec
  have hgram : gramOther (otherModesKhatriRao U 0) = 1 :=
    gramOther_otherModesKhatriRao_eq_one
      (fun s ↦ by dsimp only [U]; exact Function.update_of_ne (skipMode_ne (0 : Fin 3) s) _ _)
      transpose_mul_self_single_zero
  have hA : (gramOther (otherModesKhatriRao U 0)).PosDef := hgram ▸ Matrix.PosDef.one
  have hW_eq : 𝒲 = (2 : ℝ) • basis3 0 0 0 := by
    ext idx
    obtain ⟨a, b, c, rfl⟩ : ∃ a b c : Fin 2, idx = ![a, b, c] :=
      ⟨idx 0, idx 1, idx 2, by funext k; fin_cases k <;> rfl⟩
    dsimp only [𝒲]; rw [cpTensor_apply, Fin.sum_univ_one, Fin.prod_univ_three]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [U, F, basis3, Matrix.single]
  have hW_ne : 𝒲 ≠ 0 := fun h0 ↦ by
    have h := congrFun h0 ![0, 0, 0]; rw [hW_eq] at h; simp [basis3] at h
  have hWW : Matrix.frobeniusInner 𝒲 𝒲 = 4 := by
    rw [hW_eq, Matrix.frobeniusInner_smul_left, Matrix.frobeniusInner_smul_right,
      frobeniusInner_basis3_left, basis3_self]; norm_num
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnorm : Matrix.frobeniusNorm 𝒲 = 2 := by rw [Matrix.frobeniusNorm_def, hWW, hsqrt4]
  have hu_dot_x : uVec ⬝ᵥ tildeSampleVec U 0 𝒲 = 4 := by
    have h := frobeniusInner_cpTensor_update_eq_dotProduct_tilde hA (U 0) 𝒲
    rw [Function.update_eq_self] at h; exact h.symm.trans hWW
  have hu_dot_u : uVec ⬝ᵥ uVec = 4 := by
    have h := sq_frobeniusNorm_cpTensor_update_eq_dotProduct_tilde U 0 (U 0)
    rw [Function.update_eq_self, Matrix.sq_frobeniusNorm, hWW] at h; exact h.symm
  exact ⟨U, 𝒲, hA, hW_ne, hWW, hnorm, by rw [hWW]; norm_num,
    by rw [hu_dot_x, hu_dot_u]; norm_num, by rw [hWW, hnorm]; norm_num,
    by rw [hu_dot_x, hu_dot_u, hsqrt4]; norm_num, by rw [hWW, hnorm]; norm_num⟩

/-! ### 4. Joint Non-Vacuity Witnesses on `2 × 2 × 2` Rank-2 Tensors -/

private lemma exists_joint_opt_package {U : (k : Fin 3) → Matrix (Fin 2) (Fin 2) ℝ}
    {X_same X_opp : Fin 2 → Tensor (fun _ : Fin 3 ↦ 2)}
    (y_opp : Fin 2 → ℝ) {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef)
    (hA : ∀ j : Fin 3, (gramOther (otherModesKhatriRao U j)).PosDef)
    (hinj : Function.Injective (sampleMatrix (fun p ↦ tildeSampleVec U 0 (X_same p))
      (fun q ↦ tildeSampleVec U 0 (X_opp q))).mulVec) :
    let X_vec := fun p ↦ tildeSampleVec U 0 (X_same p)
    let Y_vec := fun q ↦ tildeSampleVec U 0 (X_opp q)
    (∃ (Uj : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) (β : Fin 2 ⊕ Fin 2 → ℝ) (α : Fin 2 → ℝ),
      IsModeSubOpt X_same X_opp y_opp S 1 1 1 1 U 0 Uj ξ ∧
      (tildeFactor (otherModesKhatriRao U 0) Uj).vec = sampleMatrix X_vec Y_vec *ᵥ β ∧
      IsCoeffSubOpt X_vec Y_vec y_opp S 1 1 1 1 β ξ ∧
      IsCanonDualOpt (coeffHessian X_vec Y_vec S 1 1)
        (oppKernelMat X_vec Y_vec) ((1 / (2 : ℝ)) • y_opp) 1 α ∧
      β = canonPrimalFromDual (coeffHessian X_vec Y_vec S 1 1)
        (oppKernelMat X_vec Y_vec) ((1 / (2 : ℝ)) • y_opp) α ∧
      canonDualMat (coeffHessian X_vec Y_vec S 1 1) (oppKernelMat X_vec Y_vec) =
        canonDualMat (primalHessian X_vec Y_vec S 1 1) (oppMat Y_vec)ᵀ) ∧
    (∃ (U_seq : ℕ → (k : Fin 3) → Matrix (Fin 2) (Fin 2) ℝ) (ξ_seq : ℕ → Fin 2 → ℝ),
      U_seq 0 = U ∧
      IsAlternatingProjectionSeq (by decide : 0 < 3) X_same X_opp y_opp S 1 1 1 1 U_seq ξ_seq ∧
      Filter.Tendsto (seqObj X_same X_opp y_opp S 1 1 1 1 U_seq ξ_seq) Filter.atTop
        (nhds (⨅ t, seqObj X_same X_opp y_opp S 1 1 1 1 U_seq ξ_seq t))) := by
  set X_vec := fun p ↦ tildeSampleVec U 0 (X_same p)
  set Y_vec := fun q ↦ tildeSampleVec U 0 (X_opp q)
  obtain ⟨β, ξ, α, hCanonP, hCanonD, hβ_rec, _⟩ :=
    (wolfeDual_coeffSpace X_vec Y_vec y_opp hS zero_lt_one zero_le_one zero_le_one 1 hinj).1
  have hcast : ((1 : ℝ) / ((2 : ℕ) : ℝ)) = 1 / (2 : ℝ) := by norm_num
  rw [hcast] at hCanonP hCanonD hβ_rec
  have hCoeffOpt : IsCoeffSubOpt X_vec Y_vec y_opp S 1 1 1 1 β ξ :=
    (isCoeffSubOpt_iff_canon X_vec Y_vec y_opp S 1 1 1 1 β ξ).mpr (by rwa [hcast])
  have hVecOpt : IsVecSubOpt X_vec Y_vec y_opp S 1 1 1 1 (sampleMatrix X_vec Y_vec *ᵥ β) ξ :=
    (isCoeffSubOpt_iff_isVecSubOpt zero_lt_one).mp hCoeffOpt
  let Uj : Matrix (Fin 2) (Fin 2) ℝ :=
    (Matrix.vecLinearEquiv ℝ (Fin 2) (Fin 2)).symm (sampleMatrix X_vec Y_vec *ᵥ β) *
      gramInvSqrt (otherModesKhatriRao U 0)
  have htilde : (tildeFactor (otherModesKhatriRao U 0) Uj).vec = sampleMatrix X_vec Y_vec *ᵥ β := by
    rw [tildeFactor_of_mul_gramInvSqrt (hA 0), ← Matrix.coe_vecLinearEquiv (R := ℝ)]
    exact (Matrix.vecLinearEquiv ℝ (Fin 2) (Fin 2)).apply_symm_apply _
  obtain ⟨U_seq, ξ_seq, hU0, hseq⟩ := exists_isAlternatingProjectionSeq (by decide : 0 < 3)
    X_same X_opp y_opp hS zero_lt_one zero_le_one zero_le_one 1 U
  exact ⟨⟨Uj, ξ, β, α,
      (isModeSubOpt_iff_isVecSubOpt X_same X_opp y_opp S 1 1 1 1 (hA 0) Uj ξ).mpr (by rwa [htilde]),
      htilde, hCoeffOpt, hCanonD, hβ_rec,
      canonDualMat_coeff_eq_primal X_vec Y_vec hS zero_lt_one zero_le_one hinj⟩,
    ⟨U_seq, ξ_seq, hU0, hseq, tendsto_seqObj hS zero_lt_one zero_le_one zero_le_one hseq⟩⟩

private def rank2U : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
private def rank2Same : Fin 2 → Tensor (fun _ : Fin 3 ↦ 2) := fun p ↦ basis3 p 0 0
private def rank2Opp : Fin 2 → Tensor (fun _ : Fin 3 ↦ 2) := fun q ↦ basis3 q 1 1
private noncomputable def rank2SameVec : Fin 2 → Fin 2 × Fin 2 → ℝ :=
  fun p ↦ tildeSampleVec rank2U 0 (rank2Same p)
private noncomputable def rank2OppVec : Fin 2 → Fin 2 × Fin 2 → ℝ :=
  fun q ↦ tildeSampleVec rank2U 0 (rank2Opp q)

private lemma rank2_sample_setup :
    (∀ j : Fin 3, (gramOther (otherModesKhatriRao rank2U j)).PosDef) ∧
    Function.Injective rank2Same ∧ Function.Injective rank2Opp ∧
    (∀ p q, rank2Same p ≠ rank2Opp q) ∧
    Function.Injective (sampleMatrix rank2SameVec rank2OppVec).mulVec ∧
    (coeffHessian rank2SameVec rank2OppVec (centeringMat 2) 1 1).PosDef ∧
    (coeffHessian rank2SameVec rank2OppVec (diagVarMat 2) 1 1).PosDef := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 = 1 := by rw [Matrix.transpose_one, Matrix.one_mul]
  have hgram (j : Fin 3) : gramOther (otherModesKhatriRao rank2U j) = 1 :=
    gramOther_otherModesKhatriRao_eq_one (fun _ ↦ rfl) h1
  have hA (j : Fin 3) : (gramOther (otherModesKhatriRao rank2U j)).PosDef :=
    hgram j ▸ Matrix.PosDef.one
  have h_eval (a b : Fin 2) (idx : Fin 2 × Fin 2) :
      tildeSampleVec rank2U 0 (basis3 a b b) idx = if idx = (b, a) then 1 else 0 := by
    rcases idx with ⟨r, i⟩
    rw [tildeSampleVec_apply_of_gramOther_eq_one (hgram 0), frobeniusInner_basis3_right,
      cpTensor_apply]
    simp only [Fin.sum_univ_two, Fin.prod_univ_three]
    fin_cases a <;> fin_cases b <;> fin_cases r <;> fin_cases i <;> simp [rank2U, Matrix.single]
  have hinj_same : Function.Injective rank2Same := fun p₁ p₂ h ↦ by
    by_cases hp : p₁ = p₂; · exact hp
    have h0 := congrFun h ![p₁, 0, 0]; simp [rank2Same, basis3, hp] at h0
  have hinj_opp : Function.Injective rank2Opp := fun q₁ q₂ h ↦ by
    by_cases hq : q₁ = q₂; · exact hq
    have h0 := congrFun h ![q₁, 1, 1]; simp [rank2Opp, basis3, hq] at h0
  have hdisj : ∀ p q, rank2Same p ≠ rank2Opp q := fun p q h ↦ by
    have hp := congrFun h ![p, 0, 0]; simp [rank2Same, rank2Opp, basis3] at hp
  have hmulVec (β : Fin 2 ⊕ Fin 2 → ℝ) (r i : Fin 2) :
      (sampleMatrix rank2SameVec rank2OppVec *ᵥ β) (r, i) =
        if r = 0 then β (Sum.inl i) else β (Sum.inr i) := by
    change (∑ s : Fin 2 ⊕ Fin 2, sampleMatrix rank2SameVec rank2OppVec (r, i) s * β s) = _
    rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [sampleMatrix_apply_inl, sampleMatrix_apply_inr, rank2SameVec, rank2OppVec,
      rank2Same, rank2Opp, h_eval]
    fin_cases r <;> fin_cases i <;> simp
  have hinj : Function.Injective (sampleMatrix rank2SameVec rank2OppVec).mulVec := fun β₁ β₂ h ↦ by
    funext s; cases s with
    | inl p =>
      have hp : (sampleMatrix rank2SameVec rank2OppVec *ᵥ β₁) (0, p) =
          (sampleMatrix rank2SameVec rank2OppVec *ᵥ β₂) (0, p) := congrFun h (0, p)
      rwa [hmulVec, hmulVec, ite_eq_left rfl, ite_eq_left rfl] at hp
    | inr q =>
      have hq : (sampleMatrix rank2SameVec rank2OppVec *ᵥ β₁) (1, q) =
          (sampleMatrix rank2SameVec rank2OppVec *ᵥ β₂) (1, q) := congrFun h (1, q)
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      rwa [hmulVec, hmulVec, ite_eq_right h10, ite_eq_right h10] at hq
  exact ⟨hA, hinj_same, hinj_opp, hdisj, hinj,
    (posDef_coeffHessian_iff _ _ (posSemidef_centeringMat 2) zero_lt_one zero_le_one).mpr hinj,
    (posDef_coeffHessian_iff _ _ (posSemidef_diagVarMat (by norm_num)) zero_lt_one
      zero_le_one).mpr hinj⟩

/-- Joint intended-domain non-vacuity witness on `2 × 2 × 2` rank-2 (`R = 2`) tensors for the
exact empirical margin variance matrix `centeringMat 2`: exhibits rank-2 CP factors `U` with
positive definite `gramOther` on every mode and four pairwise distinct basis tensors whose
mode-`0` transformed sample matrix has full column rank, simultaneously inhabiting mode-`0` CP
subproblem optimality, the Representer expansion, coefficient-space optimality, Wolfe dual
optimality, dual-to-primal recovery, primal–coefficient dual matrix equality, and a convergent
cyclic alternating-projection trajectory starting from `U`. -/
theorem joint_lmd_npstm_witness :
    ∃ (U : (k : Fin 3) → Matrix (Fin 2) (Fin 2) ℝ)
      (X_same X_opp : Fin 2 → Tensor (fun _ : Fin 3 ↦ 2)),
      let y_opp : Fin 2 → ℝ := fun _ ↦ -1
      let X_vec := fun p ↦ tildeSampleVec U 0 (X_same p)
      let Y_vec := fun q ↦ tildeSampleVec U 0 (X_opp q)
      (∀ j : Fin 3, (gramOther (otherModesKhatriRao U j)).PosDef) ∧
      Function.Injective X_same ∧ Function.Injective X_opp ∧ (∀ p q, X_same p ≠ X_opp q) ∧
      Function.Injective (sampleMatrix X_vec Y_vec).mulVec ∧
      (coeffHessian X_vec Y_vec (centeringMat 2) 1 1).PosDef ∧
      (coeffHessian X_vec Y_vec (diagVarMat 2) 1 1).PosDef ∧
      (∃ (Uj : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) (β : Fin 2 ⊕ Fin 2 → ℝ) (α : Fin 2 → ℝ),
        IsModeSubOpt X_same X_opp y_opp (centeringMat 2) 1 1 1 1 U 0 Uj ξ ∧
        (tildeFactor (otherModesKhatriRao U 0) Uj).vec = sampleMatrix X_vec Y_vec *ᵥ β ∧
        IsCoeffSubOpt X_vec Y_vec y_opp (centeringMat 2) 1 1 1 1 β ξ ∧
        IsCanonDualOpt (coeffHessian X_vec Y_vec (centeringMat 2) 1 1)
          (oppKernelMat X_vec Y_vec) ((1 / (2 : ℝ)) • y_opp) 1 α ∧
        β = canonPrimalFromDual (coeffHessian X_vec Y_vec (centeringMat 2) 1 1)
          (oppKernelMat X_vec Y_vec) ((1 / (2 : ℝ)) • y_opp) α ∧
        canonDualMat (coeffHessian X_vec Y_vec (centeringMat 2) 1 1) (oppKernelMat X_vec Y_vec) =
          canonDualMat (primalHessian X_vec Y_vec (centeringMat 2) 1 1) (oppMat Y_vec)ᵀ) ∧
      (∃ (U_seq : ℕ → (k : Fin 3) → Matrix (Fin 2) (Fin 2) ℝ) (ξ_seq : ℕ → Fin 2 → ℝ),
        U_seq 0 = U ∧
        IsAlternatingProjectionSeq (by decide : 0 < 3) X_same X_opp y_opp (centeringMat 2)
          1 1 1 1 U_seq ξ_seq ∧
        Filter.Tendsto (seqObj X_same X_opp y_opp (centeringMat 2) 1 1 1 1 U_seq ξ_seq)
          Filter.atTop (nhds (⨅ t, seqObj X_same X_opp y_opp (centeringMat 2)
            1 1 1 1 U_seq ξ_seq t))) := by
  obtain ⟨hA, hinj_same, hinj_opp, hdisj, hinj, hGc, hGd⟩ := rank2_sample_setup
  exact ⟨rank2U, rank2Same, rank2Opp, hA, hinj_same, hinj_opp, hdisj, hinj, hGc, hGd,
    exists_joint_opt_package (fun _ ↦ -1) (posSemidef_centeringMat 2) hA hinj⟩

/-- Joint intended-domain non-vacuity witness on `2 × 2 × 2` rank-2 (`R = 2`) tensors for the
diagonal margin-variance matrix `diagVarMat 2`, establishing all Representer, Wolfe dual, and
cyclic alternating-projection convergence conclusions simultaneously on the same concrete rank-2
tensor classification problem. -/
theorem joint_lmd_npstm_witness_diagVarMat :
    ∃ (U : (k : Fin 3) → Matrix (Fin 2) (Fin 2) ℝ)
      (X_same X_opp : Fin 2 → Tensor (fun _ : Fin 3 ↦ 2)),
      let y_opp : Fin 2 → ℝ := fun _ ↦ -1
      let X_vec := fun p ↦ tildeSampleVec U 0 (X_same p)
      let Y_vec := fun q ↦ tildeSampleVec U 0 (X_opp q)
      (∀ j : Fin 3, (gramOther (otherModesKhatriRao U j)).PosDef) ∧
      Function.Injective X_same ∧ Function.Injective X_opp ∧ (∀ p q, X_same p ≠ X_opp q) ∧
      Function.Injective (sampleMatrix X_vec Y_vec).mulVec ∧
      (coeffHessian X_vec Y_vec (centeringMat 2) 1 1).PosDef ∧
      (coeffHessian X_vec Y_vec (diagVarMat 2) 1 1).PosDef ∧
      (∃ (Uj : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) (β : Fin 2 ⊕ Fin 2 → ℝ) (α : Fin 2 → ℝ),
        IsModeSubOpt X_same X_opp y_opp (diagVarMat 2) 1 1 1 1 U 0 Uj ξ ∧
        (tildeFactor (otherModesKhatriRao U 0) Uj).vec = sampleMatrix X_vec Y_vec *ᵥ β ∧
        IsCoeffSubOpt X_vec Y_vec y_opp (diagVarMat 2) 1 1 1 1 β ξ ∧
        IsCanonDualOpt (coeffHessian X_vec Y_vec (diagVarMat 2) 1 1)
          (oppKernelMat X_vec Y_vec) ((1 / (2 : ℝ)) • y_opp) 1 α ∧
        β = canonPrimalFromDual (coeffHessian X_vec Y_vec (diagVarMat 2) 1 1)
          (oppKernelMat X_vec Y_vec) ((1 / (2 : ℝ)) • y_opp) α ∧
        canonDualMat (coeffHessian X_vec Y_vec (diagVarMat 2) 1 1) (oppKernelMat X_vec Y_vec) =
          canonDualMat (primalHessian X_vec Y_vec (diagVarMat 2) 1 1) (oppMat Y_vec)ᵀ) ∧
      (∃ (U_seq : ℕ → (k : Fin 3) → Matrix (Fin 2) (Fin 2) ℝ) (ξ_seq : ℕ → Fin 2 → ℝ),
        U_seq 0 = U ∧
        IsAlternatingProjectionSeq (by decide : 0 < 3) X_same X_opp y_opp (diagVarMat 2)
          1 1 1 1 U_seq ξ_seq ∧
        Filter.Tendsto (seqObj X_same X_opp y_opp (diagVarMat 2) 1 1 1 1 U_seq ξ_seq)
          Filter.atTop (nhds (⨅ t, seqObj X_same X_opp y_opp (diagVarMat 2)
            1 1 1 1 U_seq ξ_seq t))) := by
  obtain ⟨hA, hinj_same, hinj_opp, hdisj, hinj, hGc, hGd⟩ := rank2_sample_setup
  exact ⟨rank2U, rank2Same, rank2Opp, hA, hinj_same, hinj_opp, hdisj, hinj, hGc, hGd,
    exists_joint_opt_package (fun _ ↦ -1) (posSemidef_diagVarMat (by norm_num)) hA hinj⟩

end Papers.arxiv_2507_13012
