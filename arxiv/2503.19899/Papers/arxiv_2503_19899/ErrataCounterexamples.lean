module
/- Source paper attribution (adapted work):
   Title: Observability on the classes of non-nilpotent solvable three-dimensional Lie groups
   Creators: Victor Ayala, Thiago Matheus Cavalheiro, Alexandre José Santana
   Source: arXiv:2503.19899v1 (2025-03-25), https://arxiv.org/abs/2503.19899
   Copyright: Copyright © 2025 Victor Ayala, Thiago Matheus Cavalheiro, Alexandre José Santana
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work. -/

public import Papers.arxiv_2503_19899.Solvable3DObservability

/-!
# Explicit Counterexamples for Source Discrepancies (`arXiv:2503.19899v1`)

This module provides compiling counterexample theorems on the genuine Lie group carriers of the
paper for the remaining source discrepancies documented in `README.md#formalization-notes`:

1. `nonnormal_indistinguishableSubgroup_counterexample`: for a closed non-normal subgroup
   $K \le G$ (`r2SubgroupG6` in `R₂Group`) under the trivial linear flow, the indistinguishability
   subgroup $I = K$ is closed but not normal in $G$ (Section 2, line 213).
2. `r2HomG1_ker_second_row_counterexample`: when $\det B = 0$ with $\alpha_1 = \alpha_2 = 0$ and
   $(\beta_1, \beta_2) = (1, 0)$, $\ker h = G_3 \ne R_2$ (Section 3.2.3, line 557).
3. `r2Group_G1_case1_mixed_eigenbasis_counterexample`: for
   $\mathcal{D}^* = \begin{bmatrix} 1 & 1 \\ 1 & 1 \end{bmatrix} = P^{-1}\mathrm{diag}(2, 0)P$
   with $P = \begin{bmatrix} 1 & 1 \\ 1 & -1 \end{bmatrix}$, $(\mathcal{X}, \pi_K)$ is locally
   and globally observable on $R_2$ for both $K = \{t = x = 0\}$ and $K = \{t = y = 0\}$
   (Section 3.2.2 Proposition 3.1, Section 3.2.3 Proposition 3.4, Section 3.2.4 Propositions
   3.5–3.6, Section 3.2.5 Propositions 3.8 & 3.10).
4. `r3LambdaHomG3_source_formula_counterexample`: on $R_{3,1/2}$, the formula
   $(t, x, y) \mapsto (\lambda^{-1} t, \beta_2 x, 0)$ written at Section 3.4.3 (line 1046) does
   not land in $G_3 = \mathbb{R} \times \{0\} \times \mathbb{R}$ and is not a group homomorphism
   (the coordinate-swap repair $h_2(t, x, y) = (\lambda^{-1} t, 0, \beta_2 x)$ for $\lambda \ne 0$
   and the direct homomorphism $h_1(t, x, y) = (t, 0, \beta_3 y)$ are formalized in
   `Solvable3DObservability.lean`).

## Source correspondence

Anchored to `main.tex` (`arXiv:2503.19899v1`), lines 213, 507–563,
669–691, 724–767, 832–906, and 1046.

## Formalization Notes

See `README.md#formalization-notes`, items 1, 4, 7, and 8.
-/

public section

namespace Papers.arxiv_2503_19899

open LieGroup
open scoped Manifold Matrix

noncomputable section

/-- **Counterexample for Section 2 (line 213)**: for the trivial linear flow on `R₂Group` and the
closed non-normal subgroup `K = r2SubgroupG6 = {(t, 0, 0) : t ∈ ℝ}`, the indistinguishability
subgroup `I` equals `K` and is not normal in `R₂Group`. -/
theorem nonnormal_indistinguishableSubgroup_counterexample :
    let φ := LinearFlow.trivial 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) R₂Group;
    φ.indistinguishableSubgroup r2SubgroupG6 = r2SubgroupG6 ∧
    ¬ (φ.indistinguishableSubgroup r2SubgroupG6).Normal := by
  dsimp only
  have hI : (LinearFlow.trivial 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) R₂Group).indistinguishableSubgroup
      r2SubgroupG6 = r2SubgroupG6 := by
    ext g
    rw [LinearFlow.mem_indistinguishableSubgroup]
    simp [LinearFlow.trivial_apply]
  refine ⟨hI, fun hnorm ↦ ?_⟩
  rw [hI] at hnorm
  let g : R₂Group := SemidirectLieGroup3D.mkCoord 0 0 1
  let n : R₂Group := SemidirectLieGroup3D.mkCoord 1 0 0
  have hn : n ∈ r2SubgroupG6 := (mem_r2SubgroupG6 n).mpr ⟨rfl, rfl⟩
  have hconj := hnorm.conj_mem n hn g
  rw [mem_r2SubgroupG6] at hconj
  have hy : (g * n * g⁻¹).y = 1 - Real.exp 1 := by
    have hgn : g * n = SemidirectLieGroup3D.mkCoord (θ := thetaR2) 1 0 1 := by
      dsimp only [g, n]
      rw [r2Group_mkCoord_mul]
      exact SemidirectLieGroup3D.ext_coord (by simp) (by simp) (by simp)
    have hginv : g⁻¹ = SemidirectLieGroup3D.mkCoord (θ := thetaR2) 0 0 (-1) := by
      refine SemidirectLieGroup3D.ext_coord ?_ ?_ ?_
      · change g⁻¹.t = 0; simp [g, SemidirectLieGroup3D.t_inv]
      · change g⁻¹.v 0 = 0
        rw [SemidirectLieGroup3D.v_inv]
        simp [g]
      · change g⁻¹.v 1 = -1
        rw [SemidirectLieGroup3D.v_inv]
        simp [g]
    rw [hgn, hginv, r2Group_mkCoord_mul]
    simp [sub_eq_add_neg]
  rw [hconj.1] at hy
  linarith [Real.add_one_lt_exp one_ne_zero]

/-- **Counterexample for Section 3.2.3 (line 557)**: when `α₁ = α₂ = 0` and `(β₁, β₂) = (1, 0)`
(`det B = 0`), `(r2HomG1 0 0 1 0).ker = r2SubgroupG3 ≠ ⊤`. -/
theorem r2HomG1_ker_second_row_counterexample :
    (r2HomG1 0 0 1 0).ker = r2SubgroupG3 ∧
    (r2HomG1 0 0 1 0).ker ≠ ⊤ := by
  have hker : (r2HomG1 0 0 1 0).ker = r2SubgroupG3 := by
    ext p
    simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, mem_r2SubgroupG3,
      r2HomG1_apply]
    refine ⟨fun heq ↦ ?_, fun ht ↦ SemidirectLieGroup3D.ext_coord (by simp) (by simp [ht]) rfl⟩
    have hx := congrArg SemidirectLieGroup3D.x heq
    simpa using hx
  refine ⟨hker, fun htop ↦ ?_⟩
  rw [hker] at htop
  have hmem : SemidirectLieGroup3D.mkCoord (θ := thetaR2) 1 0 0 ∈ r2SubgroupG3 := by
    rw [htop]; trivial
  rw [mem_r2SubgroupG3] at hmem
  exact one_ne_zero hmem

/-- **Counterexample for Section 3.2.2 (Prop. 3.1), 3.2.3 (Prop. 3.4), 3.2.4 (Props. 3.5–3.6), &
3.2.5 (Props. 3.8 & 3.10)**: for `Dstar = [[1, 1], [1, 1]]` and `P = [[1, 1], [1, -1]]`,
`P * Dstar * P⁻¹ = diagMat2 2 0`, yet `(X, π_K)` is both locally and globally observable on
`R₂Group` for both `K = {t = x = 0}` (`r2SubgroupG4`) and `K = {t = y = 0}` (`r2SubgroupG5`). -/
theorem r2Group_G1_case1_mixed_eigenbasis_counterexample (ξ : Fin 2 → ℝ) :
    let Dstar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]];
    let P : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
      { val := Matrix.of ![![1, 1], ![1, -1]]
        inv := Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, -1 / 2]]
        val_inv := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
        inv_val := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num };
    (P : Matrix (Fin 2) (Fin 2) ℝ) * Dstar * (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) = diagMat2 2 0 ∧
    semidirectIsLocallyObservable thetaR2 Dstar ξ r2SubgroupG4 ∧
    semidirectIsObservable thetaR2 Dstar ξ r2SubgroupG4 ∧
    semidirectIsLocallyObservable thetaR2 Dstar ξ r2SubgroupG5 ∧
    semidirectIsObservable thetaR2 Dstar ξ r2SubgroupG5 := by
  dsimp only
  let Dstar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
  have hPinv : ((Matrix.of ![![1, 1], ![1, -1]] : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, -1 / 2]] :=
    Matrix.inv_eq_right_inv (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
  have hsim : (Matrix.of ![![1, 1], ![1, -1]] : Matrix (Fin 2) (Fin 2) ℝ) * Dstar *
      ((Matrix.of ![![1, 1], ![1, -1]] : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      diagMat2 2 0 := by
    rw [hPinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Dstar, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hsum_zero : ∀ v : Fin 2 → ℝ,
      (∀ s : ℝ, (NormedSpace.exp (s • Dstar) *ᵥ v) 0 = 0) → v 0 + v 1 = 0 := by
    intro v hv
    have hd : HasDerivAt
        (fun s : ℝ ↦ NormedSpace.exp (s • Dstar) 0 0 * v 0 + NormedSpace.exp (s • Dstar) 0 1 * v 1)
        ((NormedSpace.exp ((0 : ℝ) • Dstar) * Dstar) 0 0 * v 0 +
         (NormedSpace.exp ((0 : ℝ) • Dstar) * Dstar) 0 1 * v 1) 0 :=
      ((hasDerivAt_exp_smul_matrix_elem Dstar 0 0 0).mul_const (v 0)).add
        ((hasDerivAt_exp_smul_matrix_elem Dstar 0 0 1).mul_const (v 1))
    have hd0 : HasDerivAt
        (fun s : ℝ ↦ NormedSpace.exp (s • Dstar) 0 0 * v 0 + NormedSpace.exp (s • Dstar) 0 1 * v 1)
        0 0 :=
      (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hv s)
    have heq := hd.unique hd0
    simp only [zero_smul, NormedSpace.exp_zero, Dstar, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      one_mul] at heq
    exact heq
  obtain ⟨hobs4, hloc4⟩ := semidirectIsObservable_iff_of_subset_t_eq_zero
    (θ := thetaR2) (Dstar := Dstar) (ξ := ξ) (K := r2SubgroupG4)
    (fun _ hp ↦ ((mem_r2SubgroupG4 _).mp hp).2)
    (fun c v hv ↦ by
      rw [mem_r2SubgroupG4] at hv ⊢
      refine ⟨?_, rfl⟩
      rw [SemidirectLieGroup3D.x_mk, Pi.smul_apply, smul_eq_mul]
      have hv0 : v 0 = 0 := by simpa [SemidirectLieGroup3D.x_mk] using hv.1
      rw [hv0, mul_zero])
  have htriv4 : ∀ v : Fin 2 → ℝ,
      (∀ s : ℝ, SemidirectLieGroup3D.mk (θ := thetaR2) 0 (NormedSpace.exp (s • Dstar) *ᵥ v) ∈
        r2SubgroupG4) → v = 0 := by
    intro v hv
    have hv0 : v 0 = 0 := by
      have h0 := ((mem_r2SubgroupG4 _).mp (hv 0)).1
      simpa [SemidirectLieGroup3D.x_mk] using h0
    have hsum : v 0 + v 1 = 0 := hsum_zero v fun s ↦ by
      have hs := ((mem_r2SubgroupG4 _).mp (hv s)).1
      simpa [SemidirectLieGroup3D.x_mk] using hs
    ext i; fin_cases i <;> simp [hv0, show v 1 = 0 by linarith]
  obtain ⟨hobs5, hloc5⟩ := semidirectIsObservable_iff_of_subset_t_eq_zero
    (θ := thetaR2) (Dstar := Dstar) (ξ := ξ) (K := r2SubgroupG5)
    (fun _ hp ↦ ((mem_r2SubgroupG5 _).mp hp).2)
    (fun c v hv ↦ by
      rw [mem_r2SubgroupG5] at hv ⊢
      refine ⟨?_, rfl⟩
      rw [SemidirectLieGroup3D.y_mk, Pi.smul_apply, smul_eq_mul]
      have hv1 : v 1 = 0 := by simpa [SemidirectLieGroup3D.y_mk] using hv.1
      rw [hv1, mul_zero])
  have htriv5 : ∀ v : Fin 2 → ℝ,
      (∀ s : ℝ, SemidirectLieGroup3D.mk (θ := thetaR2) 0 (NormedSpace.exp (s • Dstar) *ᵥ v) ∈
        r2SubgroupG5) → v = 0 := by
    intro v hv
    have hv1 : v 1 = 0 := by
      have h0 := ((mem_r2SubgroupG5 _).mp (hv 0)).1
      simpa [SemidirectLieGroup3D.y_mk] using h0
    have hsum : v 0 + v 1 = 0 := by
      have hd : HasDerivAt
          (fun s : ℝ ↦ NormedSpace.exp (s • Dstar) 1 0 * v 0 +
            NormedSpace.exp (s • Dstar) 1 1 * v 1)
          ((NormedSpace.exp ((0 : ℝ) • Dstar) * Dstar) 1 0 * v 0 +
           (NormedSpace.exp ((0 : ℝ) • Dstar) * Dstar) 1 1 * v 1) 0 :=
        ((hasDerivAt_exp_smul_matrix_elem Dstar 0 1 0).mul_const (v 0)).add
          ((hasDerivAt_exp_smul_matrix_elem Dstar 0 1 1).mul_const (v 1))
      have hd0 : HasDerivAt
          (fun s : ℝ ↦ NormedSpace.exp (s • Dstar) 1 0 * v 0 +
            NormedSpace.exp (s • Dstar) 1 1 * v 1) 0 0 :=
        (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
          have hs : (SemidirectLieGroup3D.mk (θ := thetaR2) 0
              (NormedSpace.exp (s • Dstar) *ᵥ v)).y = 0 := ((mem_r2SubgroupG5 _).mp (hv s)).1
          rw [SemidirectLieGroup3D.y_mk] at hs
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hs)
      have heq := hd.unique hd0
      simp only [zero_smul, NormedSpace.exp_zero, Dstar, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
        one_mul] at heq
      exact heq
    ext i; fin_cases i <;> simp [hv1, show v 0 = 0 by linarith]
  exact ⟨hsim, hloc4.mpr htriv4, hobs4.mpr htriv4, hloc5.mpr htriv5, hobs5.mpr htriv5⟩

/-- **Counterexample for Section 3.4.3 (line 1046)**: on `R₃LambdaGroup (1/2)`, the map
`f(t, x, y) = (2 * t, x, 0)` printed in the preprint neither lands in
`G_3 = r3LambdaSubgroupG3 (1/2)` (`{x = 0}`) nor preserves multiplication in
`R₃LambdaGroup (1/2)`. -/
theorem r3LambdaHomG3_source_formula_counterexample :
    let f : R₃LambdaGroup (1 / 2) → R₃LambdaGroup (1 / 2) :=
      fun p ↦ SemidirectLieGroup3D.mkCoord ((1 / 2 : ℝ)⁻¹ * p.t) (1 * p.x) 0;
    let p : R₃LambdaGroup (1 / 2) := SemidirectLieGroup3D.mkCoord 1 0 0;
    let q : R₃LambdaGroup (1 / 2) := SemidirectLieGroup3D.mkCoord 0 1 0;
    f q ∉ r3LambdaSubgroupG3 (1 / 2) ∧
    f (p * q) ≠ f p * f q := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [mem_r3LambdaSubgroupG3]
    simp
  · intro hmul
    have hx := congrArg SemidirectLieGroup3D.x hmul
    rw [r3LambdaGroup_mkCoord_mul, r3LambdaGroup_mkCoord_mul] at hx
    simp only [SemidirectLieGroup3D.t_mkCoord, SemidirectLieGroup3D.x_mkCoord,
      one_mul, mul_one, mul_zero, add_zero, zero_add] at hx
    norm_num at hx

end
end Papers.arxiv_2503_19899
