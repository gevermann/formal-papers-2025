module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Orzel, Srikanth Srinivasan, Sébastien
   Tavenas, Amir Yehudayoff, "The Algebraic Cost of a Boolean Sum", arXiv:2502.02442,
   https://arxiv.org/abs/2502.02442. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02442.BorderDetLowerBound
public import Papers.arxiv_2502_02442.PermGadget
import CslibFrontier.Foundations.Data.Matrix.Permanent.BooleanSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Permanent Upper Bounds and Single-Variable Boolean Sum Cost

Formalization of Section 3.2 (Claim 4 `clm:per`, `boolean_sum.tex:422-428, 598-775`),
Section 3.3 (Claim 7, `boolean_sum.tex:846-899`), and the complete Theorem 3
(`thm:alpha_two`, `boolean_sum.tex:318-321`) of
Ian Orzel, Srikanth Srinivasan, Sébastien Tavenas, and Amir Yehudayoff,
*The Algebraic Cost of a Boolean Sum* (`arXiv:2502.02442`).

## Main results

* `Papers.arxiv_2502_02442.boolSumCost_det_one`, `Papers.arxiv_2502_02442.boolSumCost_perm_one`:
  Claim 7 (`boolean_sum.tex:846-899`), `α_det(1) = α_perm(1) = 0`.
* `Papers.arxiv_2502_02442.boolSumTwoIndepPerm_isSimpleScaledProjection`,
  `Papers.arxiv_2502_02442.boolSumSameRowPerm_eq_permanent`,
  `Papers.arxiv_2502_02442.boolSumSameColPerm_eq_permanent`: Claim 4 (`clm:per`), proving both
  the independent/diagonal two-entry case of Section 3.2 and the literal same-row
  `{x_{1,1}, x_{1,2}}` statement at `boolean_sum.tex:425`.
* `Papers.arxiv_2502_02442.boolSumCost_perm_two_le_three`: `α_perm(2) ≤ 3`.
* `Papers.arxiv_2502_02442.theorem_alpha_two`: Theorem 3 (`thm:alpha_two`),
  `α_perm(2) ≤ 3 ∧ α_det(2) = ∞ ∧ underline{α}_det(2) = ∞`.
-/

public section

namespace Papers.arxiv_2502_02442

open Cslib.Circuits.Arithmetic MvPolynomial Matrix Finset

private theorem isSimpleMap_substSetConst {σ K : Type*} (S : Finset σ) (b : K) :
    IsSimpleMap (substSetConst S b) := by
  classical
  intro x y₁ y₂ h₁ h₂
  by_cases hy1 : y₁ ∈ S
  · rw [substSetConst_apply_mem hy1] at h₁; simp at h₁
  · by_cases hy2 : y₂ ∈ S
    · rw [substSetConst_apply_mem hy2] at h₂; simp at h₂
    · rw [substSetConst_apply_notMem hy1] at h₁
      rw [substSetConst_apply_notMem hy2] at h₂
      exact (Sum.inl.inj h₁).trans (Sum.inl.inj h₂).symm

/-! ### Section 3.3: Claim 7 (`α_det(1) = α_perm(1) = 0`) -/

section SingleVarCost

variable {K : Type*} [Field K]

/-- **Claim 7 (determinant identity, `boolean_sum.tex:853-899`)**: summing `det_n` over a single
variable `k` equals `2 * det_n(X[k ↦ 1/2])`. -/
theorem boolSumOn_singleton_det (h2 : (2 : K) ≠ 0) (n : ℕ) (k : Fin (n * n)) :
    boolSumOn ({k} : Finset (Fin (n * n))) (genericMatrix K n).det =
      C (2 : K) * projection (substSetConst {k} (2 : K)⁻¹) (genericMatrix K n).det := by
  let rc := finProdFinEquiv.symm k
  let r : Fin n := rc.1
  let c : Fin n := rc.2
  have hk_eq : finProdFinEquiv (r, c) = k := Equiv.apply_symm_apply finProdFinEquiv k
  have hproj (b : K) :
      projection (substSetConst ({k} : Finset (Fin (n * n))) b) (genericMatrix K n).det =
        ((genericMatrix K n).updateRow r
          (Function.update (genericMatrix K n r) c (C b))).det := by
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, genericMatrix, Matrix.of_apply,
      projection_X, Matrix.updateRow_apply]
    by_cases hi : i = r
    · subst hi
      by_cases hj : j = c
      · subst hj
        have hmem : finProdFinEquiv (r, c) ∈ ({k} : Finset (Fin (n * n))) := by simp [hk_eq]
        simp [substSetConst_apply_mem hmem]
      · have hnot : finProdFinEquiv (r, j) ∉ ({k} : Finset (Fin (n * n))) := by
          simp only [Finset.mem_singleton, ← hk_eq, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
          intro h; exact hj h.2
        simp [substSetConst_apply_notMem hnot, Function.update_of_ne hj]
    · have hnot : finProdFinEquiv (i, j) ∉ ({k} : Finset (Fin (n * n))) := by
        simp only [Finset.mem_singleton, ← hk_eq, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
        intro h; exact hi h.1
      simp [hi, substSetConst_apply_notMem hnot]
  rw [boolSumOn_eq, hproj 0, hproj 1, hproj (2 : K)⁻¹, ← Matrix.det_updateRow_add]
  have hrows :
      Function.update (genericMatrix K n r) c (C 0) +
        Function.update (genericMatrix K n r) c (C 1) =
      (C (2 : K) : MvPolynomial (Fin (n * n)) K) •
        Function.update (genericMatrix K n r) c (C (2 : K)⁻¹) := by
    funext j
    by_cases hj : j = c
    · subst hj
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_self, map_zero,
        map_one, zero_add, ← MvPolynomial.C_mul, mul_inv_cancel₀ h2]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_of_ne hj, map_ofNat]
      ring
  rw [hrows, Matrix.det_updateRow_smul]

/-- **Claim 7 (permanent identity, `boolean_sum.tex:853-899`)**: summing `perm_n` over a single
variable `k` equals `2 * perm_n(X[k ↦ 1/2])`. -/
theorem boolSumOn_singleton_perm (h2 : (2 : K) ≠ 0) (n : ℕ) (k : Fin (n * n)) :
    boolSumOn ({k} : Finset (Fin (n * n))) (genericMatrix K n).permanent =
      C (2 : K) * projection (substSetConst {k} (2 : K)⁻¹) (genericMatrix K n).permanent := by
  let rc := finProdFinEquiv.symm k
  let r : Fin n := rc.1
  let c : Fin n := rc.2
  have hk_eq : finProdFinEquiv (r, c) = k := Equiv.apply_symm_apply finProdFinEquiv k
  have hproj (b : K) :
      projection (substSetConst ({k} : Finset (Fin (n * n))) b) (genericMatrix K n).permanent =
        ((genericMatrix K n).updateRow r
          (Function.update (genericMatrix K n r) c (C b))).permanent := by
    rw [AlgHom.map_permanent]
    congr 1
    ext i j
    simp only [Matrix.map_apply, genericMatrix, Matrix.of_apply, projection_X,
      Matrix.updateRow_apply]
    by_cases hi : i = r
    · subst hi
      by_cases hj : j = c
      · subst hj
        have hmem : finProdFinEquiv (r, c) ∈ ({k} : Finset (Fin (n * n))) := by simp [hk_eq]
        simp [substSetConst_apply_mem hmem]
      · have hnot : finProdFinEquiv (r, j) ∉ ({k} : Finset (Fin (n * n))) := by
          simp only [Finset.mem_singleton, ← hk_eq, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
          intro h; exact hj h.2
        simp [substSetConst_apply_notMem hnot, Function.update_of_ne hj]
    · have hnot : finProdFinEquiv (i, j) ∉ ({k} : Finset (Fin (n * n))) := by
        simp only [Finset.mem_singleton, ← hk_eq, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
        intro h; exact hi h.1
      simp [hi, substSetConst_apply_notMem hnot]
  rw [boolSumOn_eq, hproj 0, hproj 1, hproj (2 : K)⁻¹]
  simp only [map_zero, map_one]
  have hhalf : (2 : MvPolynomial (Fin (n * n)) K) * C (2 : K)⁻¹ = 1 := by
    rw [← map_ofNat C 2, ← MvPolynomial.C_mul, mul_inv_cancel₀ h2, map_one]
  simpa [map_ofNat] using
    Matrix.permanent_updateRow_update_zero_add_one (genericMatrix K n) r c (C (2 : K)⁻¹) hhalf

/-- **Claim 7 (determinant cost, `boolean_sum.tex:846-899`)**: `α_det(1) = 0`. -/
theorem boolSumCost_det_one (h2 : (2 : K) ≠ 0) :
    boolSumCost (detFamily K) 1 = 0 := by
  refine le_antisymm (boolSumCost_le fun n S hS => ?_) bot_le
  dsimp only [detFamily] at S hS ⊢
  by_cases hne : S = ∅
  · subst hne
    exact ⟨2, Sum.inl, h2, isSimpleMap_inl, by rw [boolSumOn_empty, projection_inl]; rfl⟩
  · have hcard1 : S.card = 1 := by
      have hpos : 0 < S.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne)
      omega
    obtain ⟨k, rfl⟩ := Finset.card_eq_one.1 hcard1
    refine ⟨2, substSetConst {k} (2 : K)⁻¹, h2, isSimpleMap_substSetConst _ _, ?_⟩
    exact (boolSumOn_singleton_det h2 n k).symm

/-- **Claim 7 (permanent cost, `boolean_sum.tex:846-899`)**: `α_perm(1) = 0`. -/
theorem boolSumCost_perm_one (h2 : (2 : K) ≠ 0) :
    boolSumCost (permFamily K) 1 = 0 := by
  refine le_antisymm (boolSumCost_le fun n S hS => ?_) bot_le
  dsimp only [permFamily] at S hS ⊢
  by_cases hne : S = ∅
  · subst hne
    exact ⟨2, Sum.inl, h2, isSimpleMap_inl, by rw [boolSumOn_empty, projection_inl]; rfl⟩
  · have hcard1 : S.card = 1 := by
      have hpos : 0 < S.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne)
      omega
    obtain ⟨k, rfl⟩ := Finset.card_eq_one.1 hcard1
    refine ⟨2, substSetConst {k} (2 : K)⁻¹, h2, isSimpleMap_substSetConst _ _, ?_⟩
    exact (boolSumOn_singleton_perm h2 n k).symm

end SingleVarCost

/-! ### Section 3.2: Claim 4 (`clm:per`), `α_perm(2) ≤ 3`, and Theorem 3 -/

section PermUpperBoundTheorems

variable {K : Type*} [Field K]

/-- Same-row two-variable permanent Boolean sum: summing two entries `(r, c₀)`, `(r, c₁)` in the
same row equals `2 * perm_n(X[(r,c₀) ↦ 1/2, (r,c₁) ↦ 1/2])`. -/
theorem boolSumSameRowPerm_eq_permanent (h2 : (2 : K) ≠ 0) {n : ℕ}
    (r c₀ c₁ : Fin n) :
    boolSumOn ({finProdFinEquiv (r, c₀), finProdFinEquiv (r, c₁)} : Finset (Fin (n * n)))
        (genericMatrix K n).permanent =
      C (2 : K) * projection
        (substSetConst {finProdFinEquiv (r, c₀), finProdFinEquiv (r, c₁)} (2 : K)⁻¹)
        (genericMatrix K n).permanent := by
  let S : Finset (Fin (n * n)) := {finProdFinEquiv (r, c₀), finProdFinEquiv (r, c₁)}
  let rowWith (b : K) : Fin n → MvPolynomial (Fin (n * n)) K :=
    fun j => if j = c₀ ∨ j = c₁ then C b else genericMatrix K n r j
  have hproj (b : K) :
      projection (substSetConst S b) (genericMatrix K n).permanent =
        ((genericMatrix K n).updateRow r (rowWith b)).permanent := by
    rw [AlgHom.map_permanent]
    congr 1
    ext i j
    simp only [Matrix.map_apply, genericMatrix, Matrix.of_apply, projection_X,
      Matrix.updateRow_apply, rowWith]
    by_cases hi : i = r
    · subst i
      by_cases hj : j = c₀ ∨ j = c₁
      · have hmem : finProdFinEquiv (r, j) ∈ S := by
          rcases hj with rfl | rfl <;> simp [S]
        simp [substSetConst_apply_mem hmem, hj]
      · have hnot : finProdFinEquiv (r, j) ∉ S := by
          simp only [S, mem_insert, mem_singleton, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
          rintro (h | h)
          · exact hj (Or.inl h.2)
          · exact hj (Or.inr h.2)
        simp [substSetConst_apply_notMem hnot, hj]
    · have hnot : finProdFinEquiv (i, j) ∉ S := by
        simp only [S, mem_insert, mem_singleton, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
        rintro (h | h) <;> exact hi h.1
      simp [hi, substSetConst_apply_notMem hnot]
  rw [boolSumOn_eq, hproj 0, hproj 1, hproj (2 : K)⁻¹, ← Matrix.permanent_updateRow_add]
  have hrows : rowWith 0 + rowWith 1 =
      (C (2 : K) : MvPolynomial (Fin (n * n)) K) • rowWith (2 : K)⁻¹ := by
    funext j
    by_cases hj : j = c₀ ∨ j = c₁
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rowWith, hj, ↓reduceIte, map_zero,
        map_one, zero_add, ← MvPolynomial.C_mul, mul_inv_cancel₀ h2]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rowWith, hj, ↓reduceIte, map_ofNat]
      ring
  rw [hrows, Matrix.permanent_updateRow_smul]

/-- Same-column two-variable permanent Boolean sum: by transposition, summing `(r₀, c)` and
`(r₁, c)` equals `2 * perm_n(X[(r₀,c) ↦ 1/2, (r₁,c) ↦ 1/2])`. -/
theorem boolSumSameColPerm_eq_permanent (h2 : (2 : K) ≠ 0) {n : ℕ}
    (r₀ r₁ c : Fin n) :
    boolSumOn ({finProdFinEquiv (r₀, c), finProdFinEquiv (r₁, c)} : Finset (Fin (n * n)))
        (genericMatrix K n).permanent =
      C (2 : K) * projection
        (substSetConst {finProdFinEquiv (r₀, c), finProdFinEquiv (r₁, c)} (2 : K)⁻¹)
        (genericMatrix K n).permanent := by
  let S : Finset (Fin (n * n)) := {finProdFinEquiv (r₀, c), finProdFinEquiv (r₁, c)}
  let colWith (b : K) : Fin n → MvPolynomial (Fin (n * n)) K :=
    fun i => if i = r₀ ∨ i = r₁ then C b else genericMatrix K n i c
  have hproj (b : K) :
      projection (substSetConst S b) (genericMatrix K n).permanent =
        (((genericMatrix K n)ᵀ).updateRow c (colWith b)).permanent := by
    rw [AlgHom.map_permanent, ← Matrix.permanent_transpose]
    congr 1
    ext i j
    simp only [Matrix.transpose_apply, Matrix.map_apply, genericMatrix, Matrix.of_apply,
      projection_X, Matrix.updateRow_apply, colWith]
    by_cases hi : i = c
    · subst i
      by_cases hj : j = r₀ ∨ j = r₁
      · have hmem : finProdFinEquiv (j, c) ∈ S := by
          rcases hj with rfl | rfl <;> simp [S]
        simp [substSetConst_apply_mem hmem, hj]
      · have hnot : finProdFinEquiv (j, c) ∉ S := by
          simp only [S, mem_insert, mem_singleton, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
          rintro (h | h)
          · exact hj (Or.inl h.1)
          · exact hj (Or.inr h.1)
        simp [substSetConst_apply_notMem hnot, hj]
    · have hnot : finProdFinEquiv (j, i) ∉ S := by
        simp only [S, mem_insert, mem_singleton, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
        rintro (h | h) <;> exact hi h.2
      simp [hi, substSetConst_apply_notMem hnot]
  rw [boolSumOn_eq, hproj 0, hproj 1, hproj (2 : K)⁻¹, ← Matrix.permanent_updateRow_add]
  have hrows : colWith 0 + colWith 1 =
      (C (2 : K) : MvPolynomial (Fin (n * n)) K) • colWith (2 : K)⁻¹ := by
    funext i
    by_cases hi : i = r₀ ∨ i = r₁
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, colWith, hi, ↓reduceIte, map_zero,
        map_one, zero_add, ← MvPolynomial.C_mul, mul_inv_cancel₀ h2]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, colWith, hi, ↓reduceIte, map_ofNat]
      ring
  rw [hrows, Matrix.permanent_updateRow_smul]

/-- Embed a simple projection of `perm_n` into `perm_{n + 3}` by padding with `I_3`. -/
private theorem isSimpleScaledProjection_perm_pad3 {n : ℕ}
    {P : MvPolynomial (Fin (n * n)) K}
    (h : IsSimpleScaledProjection P (genericMatrix K n).permanent) :
    IsSimpleScaledProjection P (genericMatrix K (n + 3)).permanent := by
  obtain ⟨c, ρ, hc, hsimple, hP⟩ := h
  let e : Fin 3 ⊕ Fin n ≃ Fin (n + 3) := finSumFinEquiv.trans (finCongr (by omega))
  let ρ' : Fin ((n + 3) * (n + 3)) → Fin (n * n) ⊕ K := fun k =>
    match e.symm (finProdFinEquiv.symm k).1, e.symm (finProdFinEquiv.symm k).2 with
    | Sum.inl i, Sum.inl j => Sum.inr (if i = j then 1 else 0)
    | Sum.inl _, Sum.inr _ => Sum.inr 0
    | Sum.inr _, Sum.inl _ => Sum.inr 0
    | Sum.inr r, Sum.inr c => ρ (finProdFinEquiv (r, c))
  have hsimple' : IsSimpleMap ρ' := by
    intro x y₁ y₂ h₁ h₂
    dsimp only [ρ'] at h₁ h₂
    cases hr1 : e.symm (finProdFinEquiv.symm y₁).1 with
    | inl i1 =>
      cases hc1 : e.symm (finProdFinEquiv.symm y₁).2 with
      | inl j1 => rw [hr1, hc1] at h₁; simp at h₁
      | inr c1 => rw [hr1, hc1] at h₁; simp at h₁
    | inr r1 =>
      cases hc1 : e.symm (finProdFinEquiv.symm y₁).2 with
      | inl j1 => rw [hr1, hc1] at h₁; simp at h₁
      | inr c1 =>
        cases hr2 : e.symm (finProdFinEquiv.symm y₂).1 with
        | inl i2 =>
          cases hc2 : e.symm (finProdFinEquiv.symm y₂).2 with
          | inl j2 => rw [hr2, hc2] at h₂; simp at h₂
          | inr c2 => rw [hr2, hc2] at h₂; simp at h₂
        | inr r2 =>
          cases hc2 : e.symm (finProdFinEquiv.symm y₂).2 with
          | inl j2 => rw [hr2, hc2] at h₂; simp at h₂
          | inr c2 =>
            rw [hr1, hc1] at h₁
            rw [hr2, hc2] at h₂
            have hrc := finProdFinEquiv.injective (hsimple x _ _ h₁ h₂)
            have hr_eq : (finProdFinEquiv.symm y₁).1 = (finProdFinEquiv.symm y₂).1 :=
              e.symm.injective
                (hr1.trans ((congrArg Sum.inr (congrArg Prod.fst hrc)).trans hr2.symm))
            have hc_eq : (finProdFinEquiv.symm y₁).2 = (finProdFinEquiv.symm y₂).2 :=
              e.symm.injective
                (hc1.trans ((congrArg Sum.inr (congrArg Prod.snd hrc)).trans hc2.symm))
            exact finProdFinEquiv.symm.injective (Prod.ext hr_eq hc_eq)
  refine ⟨c, ρ', hc, hsimple', ?_⟩
  rw [← hP]
  congr 1
  rw [AlgHom.map_permanent, AlgHom.map_permanent, ← Matrix.permanent_submatrix_equiv_equiv e e]
  have hblk : (((genericMatrix K (n + 3)).map (projection ρ')).submatrix e e) =
      Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin (n * n)) K)) 0 0
        ((genericMatrix K n).map (projection ρ)) := by
    ext x y
    rcases x with i | r <;> rcases y with j | c
    · simp only [Matrix.submatrix_apply, Matrix.map_apply, genericMatrix, Matrix.of_apply,
        projection_X, ρ', Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      by_cases hij : i = j <;> simp [hij]
    · simp only [Matrix.submatrix_apply, Matrix.map_apply, genericMatrix, Matrix.of_apply,
        projection_X, ρ', Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        Sum.elim_inr, map_zero]
    · simp only [Matrix.submatrix_apply, Matrix.map_apply, genericMatrix, Matrix.of_apply,
        projection_X, ρ', Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        Sum.elim_inr, map_zero]
    · simp only [Matrix.submatrix_apply, Matrix.map_apply, genericMatrix, Matrix.of_apply,
        projection_X, ρ', Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂]
  rw [hblk, Matrix.permanent_fromBlocks_zero₂₁, Matrix.permanent_one, one_mul]

/-- **Claim 4 (`clm:per`, `boolean_sum.tex:422-428, 598-775`)**: for any `n` and any two entries
`(r₀, c₀)`, `(r₁, c₁)` with `c₀ ≠ c₁` (in particular for `r₀ ≠ r₁` and `c₀ ≠ c₁`), the Boolean sum
`Σ_{x_{r₀,c₀}, x_{r₁,c₁}} perm_n` is an exact unscaled simple projection of `perm_{n + 3}`. -/
theorem boolSumTwoIndepPerm_isSimpleScaledProjection (h2 : (2 : K) ≠ 0) {n : ℕ}
    {r₀ c₀ r₁ c₁ : Fin n} (hc : c₀ ≠ c₁) :
    IsSimpleScaledProjection
      (boolSumOn ({finProdFinEquiv (r₀, c₀), finProdFinEquiv (r₁, c₁)} : Finset (Fin (n * n)))
        (genericMatrix K n).permanent)
      (genericMatrix K (n + 3)).permanent := by
  let S : Finset (Fin (n * n)) := {finProdFinEquiv (r₀, c₀), finProdFinEquiv (r₁, c₁)}
  let e : Fin 3 ⊕ Fin n ≃ Fin (n + 3) := finSumFinEquiv.trans (finCongr (by omega))
  let ρ : Fin ((n + 3) * (n + 3)) → Fin (n * n) ⊕ K := fun k =>
    match e.symm (finProdFinEquiv.symm k).1, e.symm (finProdFinEquiv.symm k).2 with
    | Sum.inl i, Sum.inl j => Sum.inr (permGadgetU (2 : K)⁻¹ i j)
    | Sum.inl i, Sum.inr c => Sum.inr (if (i = 1 ∧ c = c₀) ∨ (i = 2 ∧ c = c₁) then 1 else 0)
    | Sum.inr r, Sum.inl j => Sum.inr (if (r = r₀ ∧ j = 1) ∨ (r = r₁ ∧ j = 2) then 1 else 0)
    | Sum.inr r, Sum.inr c =>
      if (r = r₀ ∧ c = c₀) ∨ (r = r₁ ∧ c = c₁) then Sum.inr 0
      else Sum.inl (finProdFinEquiv (r, c))
  have hsimple : IsSimpleMap ρ := by
    intro x y₁ y₂ h₁ h₂
    dsimp only [ρ] at h₁ h₂
    cases hr1 : e.symm (finProdFinEquiv.symm y₁).1 with
    | inl i1 =>
      cases hc1 : e.symm (finProdFinEquiv.symm y₁).2 with
      | inl j1 => rw [hr1, hc1] at h₁; simp at h₁
      | inr c1 => rw [hr1, hc1] at h₁; simp at h₁
    | inr r1 =>
      cases hc1 : e.symm (finProdFinEquiv.symm y₁).2 with
      | inl j1 => rw [hr1, hc1] at h₁; simp at h₁
      | inr c1 =>
        cases hr2 : e.symm (finProdFinEquiv.symm y₂).1 with
        | inl i2 =>
          cases hc2 : e.symm (finProdFinEquiv.symm y₂).2 with
          | inl j2 => rw [hr2, hc2] at h₂; simp at h₂
          | inr c2 => rw [hr2, hc2] at h₂; simp at h₂
        | inr r2 =>
          cases hc2 : e.symm (finProdFinEquiv.symm y₂).2 with
          | inl j2 => rw [hr2, hc2] at h₂; simp at h₂
          | inr c2 =>
            rw [hr1, hc1] at h₁
            rw [hr2, hc2] at h₂
            dsimp only at h₁ h₂
            split_ifs at h₁
            split_ifs at h₂
            have hrc := finProdFinEquiv.injective (Sum.inl.inj (h₁.trans h₂.symm))
            have hr_eq : (finProdFinEquiv.symm y₁).1 = (finProdFinEquiv.symm y₂).1 :=
              e.symm.injective
                (hr1.trans ((congrArg Sum.inr (congrArg Prod.fst hrc)).trans hr2.symm))
            have hc_eq : (finProdFinEquiv.symm y₁).2 = (finProdFinEquiv.symm y₂).2 :=
              e.symm.injective
                (hc1.trans ((congrArg Sum.inr (congrArg Prod.snd hrc)).trans hc2.symm))
            exact finProdFinEquiv.symm.injective (Prod.ext hr_eq hc_eq)
  refine ⟨1, ρ, one_ne_zero, hsimple, ?_⟩
  rw [map_one, one_mul, AlgHom.map_permanent, ← Matrix.permanent_submatrix_equiv_equiv e e]
  have hsub : ((genericMatrix K (n + 3)).map (projection ρ)).submatrix e e =
      permTwoEntryGadgetBlock (C (2 : K)⁻¹) (genericMatrix K n) r₀ c₀ r₁ c₁ := by
    ext x y
    rcases x with i | r <;> rcases y with j | c
    · simp only [Matrix.submatrix_apply, Matrix.map_apply, genericMatrix, Matrix.of_apply,
        projection_X, ρ, Equiv.symm_apply_apply, Sum.elim_inr, permTwoEntryGadgetBlock_inl_inl]
      fin_cases i <;> fin_cases j <;>
        simp [permGadgetU_zero, permGadgetU_one_zero, permGadgetU_one_one, permGadgetU_one_two,
          permGadgetU_two_zero, permGadgetU_two_one, permGadgetU_two_two,
          map_neg, map_mul, map_ofNat]
    · simp only [Matrix.submatrix_apply, Matrix.map_apply, genericMatrix, Matrix.of_apply,
        projection_X, ρ, Equiv.symm_apply_apply, Sum.elim_inr, permTwoEntryGadgetBlock_inl_inr]
      split_ifs <;> simp
    · simp only [Matrix.submatrix_apply, Matrix.map_apply, genericMatrix, Matrix.of_apply,
        projection_X, ρ, Equiv.symm_apply_apply, Sum.elim_inr, permTwoEntryGadgetBlock_inr_inl]
      split_ifs <;> simp
    · simp only [Matrix.submatrix_apply, Matrix.map_apply, genericMatrix, Matrix.of_apply,
        projection_X, ρ, Equiv.symm_apply_apply, permTwoEntryGadgetBlock_inr_inr,
        setTwoEntries_apply]
      split_ifs <;> simp
  rw [hsub]
  have hhalf : (2 : MvPolynomial (Fin (n * n)) K) * C (2 : K)⁻¹ = 1 := by
    rw [← map_ofNat C 2, ← MvPolynomial.C_mul, mul_inv_cancel₀ h2, map_one]
  rw [permanent_permTwoEntryGadgetBlock (C (2 : K)⁻¹) hhalf (genericMatrix K n) hc]
  have hset (b : K) :
      (setTwoEntries (genericMatrix K n) r₀ c₀ r₁ c₁ (C b)).permanent =
        projection (substSetConst S b) (genericMatrix K n).permanent := by
    rw [AlgHom.map_permanent]
    congr 1
    ext i j
    simp only [setTwoEntries_apply, Matrix.map_apply, genericMatrix, Matrix.of_apply, projection_X]
    by_cases hmem : (i = r₀ ∧ j = c₀) ∨ (i = r₁ ∧ j = c₁)
    · have hS : finProdFinEquiv (i, j) ∈ S := by
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [S]
      simp [hmem, substSetConst_apply_mem hS]
    · have hS : finProdFinEquiv (i, j) ∉ S := by
        simp only [S, mem_insert, mem_singleton, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
        exact hmem
      simp [hmem, substSetConst_apply_notMem hS]
  rw [boolSumOn_eq, ← hset 0, ← hset 1]
  simp

/-- **Theorem 3 (permanent part, `thm:alpha_two`, `boolean_sum.tex:319`)**:
`α_perm(2) ≤ 3` over every field of characteristic not two. -/
theorem boolSumCost_perm_two_le_three (h2 : (2 : K) ≠ 0) :
    boolSumCost (permFamily K) 2 ≤ 3 := by
  refine boolSumCost_le fun n S hS => ?_
  dsimp only [permFamily] at S hS ⊢
  by_cases hle1 : S.card ≤ 1
  · have h1 : IsSimpleScaledProjection (boolSumOn S (genericMatrix K n).permanent)
        (genericMatrix K n).permanent := by
      by_cases hne : S = ∅
      · subst hne
        exact ⟨2, Sum.inl, h2, isSimpleMap_inl, by rw [boolSumOn_empty, projection_inl]; rfl⟩
      · have hcard1 : S.card = 1 := by
          have hpos : 0 < S.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne)
          omega
        obtain ⟨k, rfl⟩ := Finset.card_eq_one.1 hcard1
        exact ⟨2, substSetConst {k} (2 : K)⁻¹, h2, isSimpleMap_substSetConst _ _,
          (boolSumOn_singleton_perm h2 n k).symm⟩
    exact isSimpleScaledProjection_perm_pad3 h1
  · have hcard2 : S.card = 2 := by omega
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 hcard2
    let rc0 := finProdFinEquiv.symm p
    let rc1 := finProdFinEquiv.symm q
    have hp : finProdFinEquiv (rc0.1, rc0.2) = p := Equiv.apply_symm_apply finProdFinEquiv p
    have hq : finProdFinEquiv (rc1.1, rc1.2) = q := Equiv.apply_symm_apply finProdFinEquiv q
    rw [← hp, ← hq]
    by_cases hr : rc0.1 = rc1.1
    · rw [← hr]
      refine isSimpleScaledProjection_perm_pad3
        ⟨2, substSetConst {finProdFinEquiv (rc0.1, rc0.2), finProdFinEquiv (rc0.1, rc1.2)}
          (2 : K)⁻¹, h2, isSimpleMap_substSetConst _ _,
          (boolSumSameRowPerm_eq_permanent h2 rc0.1 rc0.2 rc1.2).symm⟩
    · by_cases hc : rc0.2 = rc1.2
      · rw [← hc]
        refine isSimpleScaledProjection_perm_pad3
          ⟨2, substSetConst {finProdFinEquiv (rc0.1, rc0.2), finProdFinEquiv (rc1.1, rc0.2)}
            (2 : K)⁻¹, h2, isSimpleMap_substSetConst _ _,
            (boolSumSameColPerm_eq_permanent h2 rc0.1 rc1.1 rc0.2).symm⟩
      · exact boolSumTwoIndepPerm_isSimpleScaledProjection h2 hc

/-- **Theorem 3 (`thm:alpha_two`, `boolean_sum.tex:318-321`)**: over every field with `2 ≠ 0`,
`α_perm(2) ≤ 3`, `α_det(2) = ∞`, and (under the repaired border definition)
`underline{α}_det(2) = ∞`. -/
theorem theorem_alpha_two (h2 : (2 : K) ≠ 0) :
    boolSumCost (permFamily K) 2 ≤ 3 ∧
      boolSumCost (detFamily K) 2 = ⊤ ∧
      borderBoolSumCost (detFamily K) 2 = ⊤ :=
  ⟨boolSumCost_perm_two_le_three h2,
   boolSumCost_det_two_eq_top K h2,
   borderBoolSumCost_det_two_eq_top h2⟩

end PermUpperBoundTheorems

end Papers.arxiv_2502_02442
