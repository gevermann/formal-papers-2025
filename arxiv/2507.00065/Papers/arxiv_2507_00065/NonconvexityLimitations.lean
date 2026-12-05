module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James C. Hateley, "Segmentation-Based
   Regression for Quantum Neural Networks", arXiv:2507.00065 (v1),
   https://arxiv.org/abs/2507.00065. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00065.ConvergenceBounds

/-!
# Non-Convexity, Suboptimal Basins, and Digitwise Error Jumps

Formalizes Section 6.1 (`6.tex:9-65`) of *Segmentation-Based Regression for Quantum Neural
Networks* (James C. Hateley, `arXiv:2507.00065v1`), proved under standard Lean axioms. Covers
Proposition 7 (`digitwise_optimization_suboptimal_local_min`, wired to `algorithm1Output`) and
Proposition 8 (`norm_vecDigitEval_succ_digit_sub`, `linfty_norm_vecDigitEval_succ_digit_sub`,
and `exists_adjacent_digit_error_jump_gt`).
-/

public section

namespace Papers.arxiv_2507_00065

attribute [local instance] Classical.propDecidable

private theorem scalarDigitEval_two_one_zero (u : ℤ → ℕ) :
    scalarDigitEval 2 1 0 u = (u 0 : ℝ) + 2 * (u 1 : ℝ) := by
  have h_set : digitIndices 1 0 = ({0, 1} : Finset ℤ) := by
    ext i; simp only [mem_digitIndices, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [scalarDigitEval_def, h_set, Finset.sum_pair (by decide)]; norm_num; ring

/-- Proposition 7 (`6.tex:9-27`): for `F(v) = v²` on `ℝ^1` and `theta_star 0 = 3/2 ∉ Y_{2,1,0}`
inside `conv(Y_{2,1,0})`, `algorithm1Output` returns `y_hat` (`vecDigitEval = 2`), a strict
digitwise local minimum of `forwardError F (F theta_star)` strictly worse than `v_opt = 1`. -/
theorem digitwise_optimization_suboptimal_local_min :
    ∃ (F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (theta_star : EuclideanSpace ℝ (Fin 1)) (y_hat : Fin 1 → ℤ → ℕ),
      let x_obs := F theta_star
      let L_obj := fun y : Fin 1 → ℤ → ℕ ↦ forwardError F x_obs (vecDigitEval 1 2 1 0 y)
      Continuous F ∧
      (¬ ∃ (A : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
        (b₀ : EuclideanSpace ℝ (Fin 1)), ∀ v, F v = A v + b₀) ∧
      theta_star ∉ segmentedSpace 1 2 1 0 ∧
      theta_star ∈ convexHull ℝ (segmentedSpace 1 2 1 0 : Set (EuclideanSpace ℝ (Fin 1))) ∧
      y_hat ∈ validVecDigitFinset 1 2 1 0 ∧
      y_hat = algorithm1Output L_obj (fun _ _ ↦ Finset.range 2) 1 0 ∧
      IsStrictDigitwiseLocalMin 1 0 L_obj (fun _ _ ↦ Finset.range 2) y_hat ∧
      ∃ v_opt ∈ segmentedSpace 1 2 1 0, forwardError F x_obs v_opt < L_obj y_hat := by
  let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun v ↦ ((v 0) ^ 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let theta_star : EuclideanSpace ℝ (Fin 1) :=
    (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ (3 / 2 : ℝ))
  let y₀ : Fin 1 → ℤ → ℕ := fun _ _ ↦ 0
  let y_hat : Fin 1 → ℤ → ℕ := perturbDigitTable 0 1 1 y₀
  let y_opt : Fin 1 → ℤ → ℕ := perturbDigitTable 0 0 1 y₀
  have hF0 : ∀ v : EuclideanSpace ℝ (Fin 1), F v 0 = (v 0) ^ 2 := fun v ↦ by
    simp only [F, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.isValue, ↓reduceIte,
      mul_one]
  have hL_eq : ∀ y : Fin 1 → ℤ → ℕ,
      forwardError F (F theta_star) (vecDigitEval 1 2 1 0 y) =
        (((y 0 0 : ℝ) + 2 * (y 0 1 : ℝ)) ^ 2 - 9 / 4) ^ 2 := by
    intro y
    rw [forwardError_def, EuclideanSpace.norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Real.norm_eq_abs, sq_abs, PiLp.sub_apply, hF0, hF0]
    change ((vecDigitEval 1 2 1 0 y 0) ^ 2 - (3 / 2 : ℝ) ^ 2) ^ 2 = _
    rw [vecDigitEval_apply, scalarDigitEval_two_one_zero]; ring
  have hF_cont : Continuous F :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).pow 2).smul continuous_const
  have hF_nonlin : ¬ ∃ (A : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
      (b₀ : EuclideanSpace ℝ (Fin 1)), ∀ v, F v = A v + b₀ := by
    rintro ⟨A, b₀, h_aff⟩
    let e₁ : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 1)
    have h_sum := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (calc
      F e₁ + F (-e₁) = (A e₁ + b₀) + (A (-e₁) + b₀) := by rw [h_aff e₁, h_aff (-e₁)]
      _ = b₀ + b₀ := by rw [map_neg]; abel
      _ = F 0 + F 0 := by rw [h_aff 0, map_zero, zero_add])
    simp only [PiLp.add_apply, hF0, PiLp.neg_apply, PiLp.zero_apply] at h_sum
    change (1 : ℝ) ^ 2 + (-(1 : ℝ)) ^ 2 = (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 at h_sum
    norm_num at h_sum
  have hy₀ : IsValidVecDigits 1 2 1 0 y₀ := isValidVecDigits_zero (by decide) 1 0
  refine ⟨F, theta_star, y_hat, hF_cont, hF_nonlin, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h_mem; rw [mem_segmentedSpace_iff] at h_mem
    rcases admitsBaseExpansion_iff.mp (mem_scalarDigitLattice_iff.mp (h_mem 0)) with
      ⟨u, hu, h_eval⟩
    rw [scalarDigitEval_two_one_zero] at h_eval
    have hu0 : u 0 < 2 := (isValidScalarDigits_iff.mp hu).1 0 (by rw [mem_digitIndices]; omega)
    have hu1 : u 1 < 2 := (isValidScalarDigits_iff.mp hu).1 1 (by rw [mem_digitIndices]; omega)
    change (u 0 : ℝ) + 2 * (u 1 : ℝ) = 3 / 2 at h_eval
    rcases (by omega : u 0 = 0 ∨ u 0 = 1) with h0 | h0 <;>
      rcases (by omega : u 1 = 0 ∨ u 1 = 1) with h1 | h1 <;>
      rw [h0, h1] at h_eval <;> norm_num at h_eval
  · let v_min : EuclideanSpace ℝ (Fin 1) := 0
    let v_max : EuclideanSpace ℝ (Fin 1) := vecDigitEval 1 2 1 0 (fun _ ↦ maxScalarDigits 2 1 0)
    have hv_min : v_min ∈ (segmentedSpace 1 2 1 0 : Set (EuclideanSpace ℝ (Fin 1))) :=
      Finset.mem_coe.mpr (zero_mem_segmentedSpace (by decide))
    have hv_max : v_max ∈ (segmentedSpace 1 2 1 0 : Set (EuclideanSpace ℝ (Fin 1))) := by
      rw [Finset.mem_coe, mem_segmentedSpace_iff]; intro k
      rw [vecDigitEval_apply, scalarDigitEval_maxScalarDigits (b := 2) (by decide) 1 0]
      exact thetaMax_mem_scalarDigitLattice (by decide) 1 0
    have h_max0 : v_max 0 = 3 := by
      dsimp [v_max]; rw [vecDigitEval_apply,
        scalarDigitEval_maxScalarDigits (b := 2) (by decide) 1 0,
        thetaMax_eq_zpow_sub (b := 2) (by decide) 1 0]; norm_num
    have h_comb : (1 / 2 : ℝ) • v_min + (1 / 2 : ℝ) • v_max = theta_star := by
      ext k; fin_cases k; change (1 / 2 : ℝ) * v_min 0 + (1 / 2 : ℝ) * v_max 0 = 3 / 2
      rw [h_max0]; simp [v_min]; norm_num
    rw [← h_comb, mem_convexHull_iff]
    exact fun S hS_sub hS_conv ↦ hS_conv (hS_sub hv_min) (hS_sub hv_max)
      (by norm_num) (by norm_num) (by norm_num)
  · exact mem_validVecDigitFinset.mpr
      (hy₀.perturbDigitTable 0 (by rw [mem_digitIndices]; omega) (by decide))
  · let L_obj : (Fin 1 → ℤ → ℕ) → ℝ :=
      fun y ↦ forwardError F (F theta_star) (vecDigitEval 1 2 1 0 y)
    have hy₁ : greedyDigitStep L_obj 0 1 (Finset.range 2) y₀ = perturbDigitTable 0 1 1 y₀ :=
      greedyDigitStep_eq_of_unique_min L_obj 0 1 (by decide) y₀ fun j hj _ ↦ by
        rcases (by rw [Finset.mem_range] at hj; omega : j = 0) with rfl
        dsimp [L_obj]; rw [hL_eq, hL_eq]; simp [y₀]; norm_num
    have hy₂ : greedyDigitStep L_obj 0 0 (Finset.range 2) (perturbDigitTable 0 1 1 y₀) =
        perturbDigitTable 0 0 0 (perturbDigitTable 0 1 1 y₀) :=
      greedyDigitStep_eq_of_unique_min L_obj 0 0 (by decide) _ fun j hj _ ↦ by
        rcases (by rw [Finset.mem_range] at hj; omega : j = 1) with rfl
        dsimp [L_obj]; rw [hL_eq, hL_eq]; simp [y₀]; norm_num
    have hfr1 : List.finRange 1 = [0] := rfl
    rw [algorithm1Output_def, show digitDepth 1 0 = 2 by rw [digitDepth_def],
      algorithm1Trajectory_succ, algorithm1Trajectory_succ, algorithm1Trajectory_zero,
      algorithm1LayerStep_def, algorithm1LayerStep_def, hfr1, List.foldl_cons, List.foldl_nil,
      List.foldl_cons, List.foldl_nil, show layerOfStep 1 0 = 1 by rw [layerOfStep_def]; norm_num,
      show layerOfStep 1 1 = 0 by rw [layerOfStep_def]; norm_num]
    change _ = greedyDigitStep L_obj 0 0 (Finset.range 2)
      (greedyDigitStep L_obj 0 1 (Finset.range 2) y₀)
    rw [hy₁, hy₂]; ext k i; fin_cases k; by_cases hi : i = 0 <;> simp [hi, y_hat, y₀]
  · rw [isStrictDigitwiseLocalMin_iff]; intro k i hi j hj hj_ne; fin_cases k
    rw [mem_digitIndices] at hi; rw [Finset.mem_range] at hj
    dsimp only; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · have hj1 : j = 1 := by simp [y_hat, y₀] at hj_ne; omega
      subst hj1; rw [hL_eq, hL_eq]; simp [y_hat, y₀]; norm_num
    · have hj0 : j = 0 := by simp [y_hat, y₀] at hj_ne; omega
      subst hj0; rw [hL_eq, hL_eq]; simp [y_hat, y₀]; norm_num
  · have hy_opt : y_opt ∈ validVecDigitFinset 1 2 1 0 := mem_validVecDigitFinset.mpr
      (hy₀.perturbDigitTable 0 (by rw [mem_digitIndices]; omega) (by decide))
    refine ⟨vecDigitEval 1 2 1 0 y_opt,
      segmentedSpace_def 1 2 1 0 ▸ Finset.mem_image_of_mem _ hy_opt, ?_⟩
    dsimp only; rw [hL_eq, hL_eq]; simp [y_opt, y_hat, y₀]; norm_num

/-- Proposition 8, part 1 (`6.tex:50-53`): incrementing digit `(k, i)` (`i ∈ digitIndices n m`) by
`1` changes the Euclidean parameter evaluation by `‖vecDigitEval y' - vecDigitEval y‖ = b^i`. -/
theorem norm_vecDigitEval_succ_digit_sub {M b n m : ℕ} (hb : 0 < b)
    (y : Fin M → ℤ → ℕ) (k : Fin M) {i : ℤ} (hi : i ∈ digitIndices n m) :
    ‖vecDigitEval M b n m (perturbDigitTable k i (y k i + 1) y) -
      vecDigitEval M b n m y‖ = (b : ℝ) ^ i := by
  rw [norm_vecDigitEval_perturbDigitTable_sub hb y k hi (y k i + 1)]
  push_cast; rw [add_sub_cancel_left, abs_one, one_mul]

/-- Sup-norm step identity (`6.tex:35`, Prop. 8): incrementing digit `(k, i)`
(`i ∈ digitIndices n m`) by `1` changes `vecDigitEval` by `‖y' - y‖_∞ = b^i` (clarifying the
`6.tex:35` `b^{-i}` sign typo relative to `6.tex:52`: at `i = -m`, the step is `b^{-m}`). -/
theorem linfty_norm_vecDigitEval_succ_digit_sub {M b n m : ℕ} (hb : 0 < b)
    (y : Fin M → ℤ → ℕ) (k : Fin M) {i : ℤ} (hi : i ∈ digitIndices n m) :
    let y' := perturbDigitTable k i (y k i + 1) y
    ‖(WithLp.equiv ⊤ (Fin M → ℝ)).symm
      ((vecDigitEval M b n m y').ofLp - (vecDigitEval M b n m y).ofLp)‖ = (b : ℝ) ^ i := by
  intro y'
  have h_eq : (WithLp.equiv ⊤ (Fin M → ℝ)).symm
      ((vecDigitEval M b n m y').ofLp - (vecDigitEval M b n m y).ofLp) =
      PiLp.single ⊤ k ((b : ℝ) ^ i) := by
    ext k'
    have h_diff := congr_arg (fun v : EuclideanSpace ℝ (Fin M) ↦ v k')
      (vecDigitEval_perturbDigitTable_sub (M := M) (b := b) (n := n) (m := m) y k hi (y k i + 1))
    simpa [y'] using h_diff
  rw [h_eq, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- Proposition 8, part 2 (`6.tex:28-65`): for any prescribed ratio `K` (`1 ≤ M`, `1 ≤ L`,
`2 ≤ b`, `i ∈ digitIndices n m`), there exist continuous `F`, `x`, `k`, and adjacent
`y, y' ∈ validVecDigitFinset M b n m` differing by `1` at `(k, i)` with `‖y' - y‖ = b^i` and
`|E(y') - E(y)| > K * ‖y' - y‖`. -/
theorem exists_adjacent_digit_error_jump_gt {M L b n m : ℕ}
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hb : 2 ≤ b) {i : ℤ} (hi : i ∈ digitIndices n m) (K : ℝ) :
    ∃ (F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin L))
      (x : EuclideanSpace ℝ (Fin L)) (k : Fin M) (y y' : Fin M → ℤ → ℕ),
      Continuous F ∧ y ∈ validVecDigitFinset M b n m ∧ y' ∈ validVecDigitFinset M b n m ∧
      y' = perturbDigitTable k i (y k i + 1) y ∧
      ‖vecDigitEval M b n m y' - vecDigitEval M b n m y‖ = (b : ℝ) ^ i ∧
      K * ‖vecDigitEval M b n m y' - vecDigitEval M b n m y‖ <
        |forwardError F x (vecDigitEval M b n m y') -
          forwardError F x (vecDigitEval M b n m y)| := by
  let k₀ : Fin M := ⟨0, by omega⟩; let l₀ : Fin L := ⟨0, by omega⟩; let A : ℝ := |K| + 1
  let F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin L) :=
    fun v ↦ (v k₀) • EuclideanSpace.single l₀ (1 : ℝ)
  let x : EuclideanSpace ℝ (Fin L) := (-A) • EuclideanSpace.single l₀ (1 : ℝ)
  let y : Fin M → ℤ → ℕ := fun _ _ ↦ 0
  let y' : Fin M → ℤ → ℕ := perturbDigitTable k₀ i (y k₀ i + 1) y
  have hy_valid : IsValidVecDigits M b n m y := isValidVecDigits_zero (by omega) n m
  have hy'_valid : IsValidVecDigits M b n m y' :=
    hy_valid.perturbDigitTable k₀ hi (by simp [y]; omega)
  have hF_cont : Continuous F := (PiLp.continuous_apply 2 (fun _ : Fin M ↦ ℝ) k₀).smul
    continuous_const
  have h_norm : ‖vecDigitEval M b n m y' - vecDigitEval M b n m y‖ = (b : ℝ) ^ i :=
    norm_vecDigitEval_succ_digit_sub (by omega) y k₀ hi
  have h_err : ∀ v : EuclideanSpace ℝ (Fin M), forwardError F x v = (v k₀ + A) ^ 2 := fun v ↦ by
    have h_sub : F v - x = (v k₀ + A) • EuclideanSpace.single l₀ (1 : ℝ) := by
      dsimp [F, x]; module
    rw [forwardError_def, h_sub, norm_smul, PiLp.norm_single, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_one, mul_one, sq_abs]
  have h_vy : (vecDigitEval M b n m y) k₀ = 0 := by simp [y]
  have h_vy' : (vecDigitEval M b n m y') k₀ = (b : ℝ) ^ i := by
    have h_diff := congr_arg (fun v : EuclideanSpace ℝ (Fin M) ↦ v k₀)
      (vecDigitEval_perturbDigitTable_sub (M := M) (b := b) (n := n) (m := m) y k₀ hi 1)
    simp only [PiLp.sub_apply, h_vy, sub_zero, y, Nat.cast_one, Nat.cast_zero, one_smul,
      PiLp.single_apply] at h_diff
    simpa using h_diff
  refine ⟨F, x, k₀, y, y', hF_cont, mem_validVecDigitFinset.mpr hy_valid,
    mem_validVecDigitFinset.mpr hy'_valid, rfl, h_norm, ?_⟩
  rw [h_norm, h_err, h_err, h_vy, h_vy']
  have hbi_pos : (0 : ℝ) < (b : ℝ) ^ i := by positivity
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have h_diff_pos : 0 < ((b : ℝ) ^ i + A) ^ 2 - (0 + A) ^ 2 := by
    rw [show ((b : ℝ) ^ i + A) ^ 2 - (0 + A) ^ 2 = ((b : ℝ) ^ i) ^ 2 + 2 * A * (b : ℝ) ^ i
      from by ring]
    positivity
  rw [abs_of_pos h_diff_pos]
  have h_step : K * (b : ℝ) ^ i < A * (b : ℝ) ^ i :=
    mul_lt_mul_of_pos_right (by dsimp [A]; linarith [le_abs_self K]) hbi_pos
  have h_expand : ((b : ℝ) ^ i + A) ^ 2 - (0 + A) ^ 2 =
      ((b : ℝ) ^ i) ^ 2 + 2 * (A * (b : ℝ) ^ i) := by ring
  have h_pos_extra : 0 < ((b : ℝ) ^ i) ^ 2 + A * (b : ℝ) ^ i := by positivity
  linarith

end Papers.arxiv_2507_00065
