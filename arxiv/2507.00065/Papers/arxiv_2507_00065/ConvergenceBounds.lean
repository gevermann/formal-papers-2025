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

public import Mathlib.Analysis.Convex.Combination
public import Papers.arxiv_2507_00065.SegmentationAlgorithm

/-!
# Convergence Bounds, Local Optimality, Unimodality, and Convexity Guarantees

Formalizes Section 3.2 (`3.tex:43-211`) of *Segmentation-Based Regression for Quantum Neural
Networks* (James C. Hateley, `arXiv:2507.00065v1`), proved under standard Lean axioms. Covers
Assumptions 2–3, Theorem 1, Corollary 1, Theorem 2, Lemma 1, Proposition 1, and Theorem 3.
-/

public section
namespace Papers.arxiv_2507_00065
attribute [local instance] Classical.propDecidable

/-! ### 1. Forward Model Regularity and Digitwise Sensitivity (Assumptions 2–3) -/
/-- Under Assumption 2 (`F` `L_F`-Lipschitz), `forwardError F x` is `2 B L_F`-Lipschitz where
`‖F y - x‖ ≤ B`. -/
theorem abs_forwardError_sub_le {M L : ℕ}
    {F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin L)} (x : EuclideanSpace ℝ (Fin L))
    {L_F B : ℝ} (hLip : ∀ y y', ‖F y - F y'‖ ≤ L_F * ‖y - y'‖) {y y' : EuclideanSpace ℝ (Fin M)}
    (hy : ‖F y - x‖ ≤ B) (hy' : ‖F y' - x‖ ≤ B) :
    |forwardError F x y - forwardError F x y'| ≤ 2 * B * L_F * ‖y - y'‖ := by
  rw [forwardError_def, forwardError_def, sq_sub_sq, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact (mul_le_mul (add_le_add hy hy') ((abs_norm_sub_norm_le _ _).trans (by
    simpa [sub_sub_sub_cancel_right] using hLip y y')) (abs_nonneg _)
    (by linarith [norm_nonneg (F y - x)])).trans_eq (by ring)
/-- On any subset where `‖F y - x‖ ≤ B` and `0 ≤ lam`, `regularizedLoss (forwardError F x) R lam`
is `(2 B L_F + lam L_R)`-Lipschitz. -/
theorem abs_regularizedLoss_forwardError_sub_le {M L : ℕ}
    {F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin L)} (x : EuclideanSpace ℝ (Fin L))
    {R : EuclideanSpace ℝ (Fin M) → ℝ} {L_F L_R B lam : ℝ} (hlam : 0 ≤ lam)
    (hLipF : ∀ y y', ‖F y - F y'‖ ≤ L_F * ‖y - y'‖)
    (hLipR : ∀ y y', |R y - R y'| ≤ L_R * ‖y - y'‖) {y y' : EuclideanSpace ℝ (Fin M)}
    (hy : ‖F y - x‖ ≤ B) (hy' : ‖F y' - x‖ ≤ B) :
    |regularizedLoss (forwardError F x) R lam y - regularizedLoss (forwardError F x) R lam y'| ≤
      (2 * B * L_F + lam * L_R) * ‖y - y'‖ := by
  rw [regularizedLoss_def, regularizedLoss_def, add_sub_add_comm, ← mul_sub]
  linarith [abs_add_le (forwardError F x y - forwardError F x y') (lam * (R y - R y')),
    abs_forwardError_sub_le x hLipF hy hy', show |lam * (R y - R y')| ≤ lam * (L_R * ‖y - y'‖)
      by rw [abs_mul, abs_of_nonneg hlam]; exact mul_le_mul_of_nonneg_left (hLipR y y') hlam]
/-- Exact ball-restricted Lipschitz bound (`3.tex:52`) on `‖y‖ ≤ R_y`, `‖y'‖ ≤ R_y`. -/
theorem abs_regularizedLoss_forwardError_sub_le_of_norm_le {M L : ℕ}
    {F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin L)} (x : EuclideanSpace ℝ (Fin L))
    {R : EuclideanSpace ℝ (Fin M) → ℝ} {L_F L_R R_y lam : ℝ} (hLF : 0 ≤ L_F) (hlam : 0 ≤ lam)
    (hLipF : ∀ y y', ‖F y - F y'‖ ≤ L_F * ‖y - y'‖)
    (hLipR : ∀ y y', |R y - R y'| ≤ L_R * ‖y - y'‖) {y y' : EuclideanSpace ℝ (Fin M)}
    (hy : ‖y‖ ≤ R_y) (hy' : ‖y'‖ ≤ R_y) :
    |regularizedLoss (forwardError F x) R lam y - regularizedLoss (forwardError F x) R lam y'| ≤
      (2 * L_F * (L_F * R_y + ‖F 0 - x‖) + lam * L_R) * ‖y - y'‖ := by
  have h_res : ∀ u, ‖u‖ ≤ R_y → ‖F u - x‖ ≤ L_F * R_y + ‖F 0 - x‖ := fun u hu ↦ by
    linarith [(hLipF u 0).trans (mul_le_mul_of_nonneg_left (by simpa using hu) hLF),
      show ‖F u - x‖ ≤ ‖F u - F 0‖ + ‖F 0 - x‖ by
        simpa [dist_eq_norm] using dist_triangle (F u) (F 0) x]
  exact (abs_regularizedLoss_forwardError_sub_le x hlam hLipF hLipR (h_res y hy)
    (h_res y' hy')).trans_eq (by ring)
/-- Witness clarifying `3.tex:52`: `forwardError id 0` is not globally Lipschitz on `ℝ^1`. -/
theorem forwardError_not_globally_lipschitz_witness :
    ∀ L_g : ℝ, ∃ y y' : EuclideanSpace ℝ (Fin 1), L_g * ‖y - y'‖ <
      |forwardError (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) 0 y -
        forwardError (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) 0 y'| := by
  intro L_g; let r : ℝ := |L_g| + 1; refine ⟨r • EuclideanSpace.single 0 1, 0, ?_⟩
  have hn : ‖r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = r := by
    simp [norm_smul, PiLp.norm_single, abs_of_pos (by dsimp [r]; positivity : 0 < r)]
  rw [sub_zero, hn, forwardError_def, forwardError_def]; simp [hn]
  nlinarith [le_abs_self L_g, show 0 < r by dsimp [r]; positivity]
/-- Assumption 3 (`eq:digitwise-sensitivity`): `F` has digitwise sensitivity bounded by `α`. -/
def HasDigitwiseSensitivity {M L : ℕ} (b n m : ℕ) (α : ℝ)
    (F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin L)) : Prop :=
  ∀ y : Fin M → ℤ → ℕ, IsValidVecDigits M b n m y → ∀ k : Fin M, ∀ i ∈ digitIndices n m,
    ∀ j < b, ‖F (vecDigitEval M b n m (perturbDigitTable k i j y)) -
      F (vecDigitEval M b n m y)‖ ^ 2 ≤ α * (b : ℝ) ^ i
theorem hasDigitwiseSensitivity_iff {M L b n m : ℕ} {α : ℝ}
    {F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin L)} :
    HasDigitwiseSensitivity b n m α F ↔ ∀ y, IsValidVecDigits M b n m y → ∀ k : Fin M,
      ∀ i ∈ digitIndices n m, ∀ j < b, ‖F (vecDigitEval M b n m (perturbDigitTable k i j y)) -
        F (vecDigitEval M b n m y)‖ ^ 2 ≤ α * (b : ℝ) ^ i := Iff.rfl
/-- Every `L_F`-Lipschitz forward model satisfies `HasDigitwiseSensitivity` with
`α = L_F² (b - 1)² b^n`. -/
theorem hasDigitwiseSensitivity_of_lipschitz {M L b n m : ℕ} (hb : 1 ≤ b) {L_F : ℝ}
    {F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin L)}
    (hLip : ∀ y y', ‖F y - F y'‖ ≤ L_F * ‖y - y'‖) :
    HasDigitwiseSensitivity b n m (L_F ^ 2 * ((b : ℝ) - 1) ^ 2 * (b : ℝ) ^ (n : ℤ)) F := by
  intro y hy k i hi j hj
  have hyki := (isValidScalarDigits_iff.mp ((isValidVecDigits_iff.mp hy) k)).1 i hi
  have h_norm : ‖vecDigitEval M b n m (perturbDigitTable k i j y) - vecDigitEval M b n m y‖ ≤
      ((b : ℝ) - 1) * (b : ℝ) ^ i := by
    rw [norm_vecDigitEval_perturbDigitTable_sub (by omega : 0 < b) y k hi j]
    refine mul_le_mul_of_nonneg_right (abs_sub_le_iff.mpr ⟨?_, ?_⟩) (by positivity) <;>
      linarith [show (j : ℝ) + 1 ≤ b by exact_mod_cast hj,
        show (y k i : ℝ) + 1 ≤ b by exact_mod_cast hyki,
        Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) (y k i)]
  refine ((pow_le_pow_left₀ (norm_nonneg _) (hLip _ _) 2).trans_eq (mul_pow _ _ 2)).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h_norm 2) (sq_nonneg L_F)).trans
    (by rw [mul_pow, sq ((b : ℝ) ^ i), ← mul_assoc, ← mul_assoc]
        gcongr <;> [exact_mod_cast hb; exact (mem_digitIndices.mp hi).2]))

/-! ### 2. Projection Error Bounds and Quantization (Theorem 1, Corollary 1) -/
/-- Existence of a closest point `Π_Y(θ*) ∈ segmentedSpace M b n m` when `1 ≤ b`. -/
theorem exists_closest_segmentedSpace {M b n m : ℕ} (hb : 1 ≤ b)
    (theta_star : EuclideanSpace ℝ (Fin M)) : ∃ y_proj ∈ segmentedSpace M b n m,
      ∀ y ∈ segmentedSpace M b n m, ‖theta_star - y_proj‖ ≤ ‖theta_star - y‖ :=
  Finset.exists_min_image _ (fun y ↦ ‖theta_star - y‖) (segmentedSpace_nonempty hb)
private theorem exists_nat_base_expansion {b : ℕ} (hb : 1 ≤ b) : ∀ d {N}, N < b ^ d →
    ∃ f : ℕ → ℕ, (∀ k < d, f k < b) ∧ ∑ k ∈ Finset.range d, f k * b ^ k = N
  | 0, _, hN => ⟨fun _ ↦ 0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _),
      by simp [Nat.lt_one_iff.mp (pow_zero b ▸ hN)]⟩
  | d + 1, N, hN => by
    rcases exists_nat_base_expansion hb d (Nat.mod_lt N (pow_pos (by omega) d)) with ⟨f₀, hf, hs⟩
    have hd : N / b ^ d < b := Nat.div_lt_of_lt_mul (by rwa [pow_succ] at hN)
    refine ⟨fun k ↦ if k = d then N / b ^ d else f₀ k, fun k hk ↦ (Nat.lt_succ_iff_lt_or_eq.mp
      hk).elim (fun h ↦ by simp [h.ne, hf k h]) fun h ↦ by simp [h, hd], ?_⟩
    rw [Finset.sum_range_succ, Finset.sum_congr rfl (g := fun k ↦ f₀ k * b ^ k) fun k hk ↦ by
      simp [(Finset.mem_range.mp hk).ne], hs]; simp [mul_comm (N / b ^ d), Nat.mod_add_div]
private theorem nat_mul_zpow_mem_scalarDigitLattice {b n m : ℕ} (hb : 1 ≤ b) {N : ℕ}
    (hN : N < b ^ digitDepth n m) :
    (N : ℝ) * (b : ℝ) ^ (-(m : ℤ)) ∈ scalarDigitLattice b n m := by
  rcases exists_nat_base_expansion hb (digitDepth n m) hN with ⟨f, hf_lt, hf_sum⟩
  let y : ℤ → ℕ := fun i ↦ if i ∈ digitIndices n m then f (i + (m : ℤ)).toNat else 0
  refine mem_scalarDigitLattice_iff.mpr (admitsBaseExpansion_iff.mpr ⟨y,
    isValidScalarDigits_iff.mpr ⟨fun i hi ↦ by dsimp [y]; split_ifs; exact hf_lt _ (by
        rw [mem_digitIndices] at hi; rw [digitDepth_def]; omega),
      fun i hi ↦ by dsimp [y]; split_ifs; rfl⟩, ?_⟩)
  rw [scalarDigitEval_def, ← hf_sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_bij (s := digitIndices n m) (t := Finset.range (digitDepth n m))
    (fun i _ ↦ (i + (m : ℤ)).toNat) (fun i hi ↦ by
      rw [mem_digitIndices] at hi; rw [Finset.mem_range, digitDepth_def]; omega)
    (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [mem_digitIndices] at hi₁ hi₂; omega) (fun k hk ↦ ⟨(k : ℤ) - m,
      (by rw [Finset.mem_range, digitDepth_def] at hk; rw [mem_digitIndices]; omega), by omega⟩)
    fun i hi ↦ by
      simp only [y, hi, ↓reduceIte]; push_cast; rw [← zpow_natCast (b : ℝ), mul_assoc,
        ← zpow_add₀ (by positivity), Int.toNat_of_nonneg (by rw [mem_digitIndices] at hi; omega),
        add_neg_cancel_right]
/-- 1D quantization spacing bound (`b ≥ 2`): `θ ∈ [thetaMin, thetaMax b n m]` is within
`b^{-m} / 2` of `scalarDigitLattice b n m`. -/
theorem exists_scalarDigitLattice_dist_le {b n m : ℕ} (hb : 2 ≤ b) {θ : ℝ}
    (h_min : thetaMin ≤ θ) (h_max : θ ≤ thetaMax b n m) :
    ∃ v ∈ scalarDigitLattice b n m, |θ - v| ≤ (b : ℝ) ^ (-(m : ℤ)) / 2 := by
  have hbm : (0 : ℝ) < (b : ℝ) ^ (m : ℤ) := by positivity
  rw [thetaMin_def] at h_min; rw [thetaMax_eq_zpow_sub hb n m] at h_max
  let u : ℝ := θ * (b : ℝ) ^ (m : ℤ); let N : ℕ := ⌊u + 1 / 2⌋₊
  have hu_le : u ≤ (b ^ digitDepth n m : ℝ) - 1 :=
    (mul_le_mul_of_nonneg_right h_max hbm.le).trans_eq (by
      rw [sub_mul, ← zpow_add₀ (by positivity), ← zpow_add₀ (by positivity), neg_add_cancel,
        zpow_zero, show (n : ℤ) + 1 + m = (digitDepth n m : ℤ) by rw [digitDepth_def]; omega,
        zpow_natCast])
  have hN1 : (N : ℝ) ≤ u + 1 / 2 := Nat.floor_le (by linarith [mul_nonneg h_min hbm.le])
  refine ⟨(N : ℝ) * (b : ℝ) ^ (-(m : ℤ)), nat_mul_zpow_mem_scalarDigitLattice (by omega)
    (Nat.cast_lt.mp (show (N : ℝ) < ((b ^ digitDepth n m : ℕ) : ℝ) by push_cast; linarith)), ?_⟩
  rw [show θ = u * (b : ℝ) ^ (-(m : ℤ)) by dsimp [u]; rw [mul_assoc, ← zpow_add₀ (by positivity),
    add_neg_cancel, zpow_zero, mul_one], ← sub_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (b : ℝ) ^ (-(m : ℤ))), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,
    by linarith [Nat.lt_floor_add_one (u + 1 / 2)]⟩) (by positivity)
/-- `M`-dimensional quantization bound (`b ≥ 2`): `‖theta_star - y_proj‖ ≤ √M (b^{-m} / 2)`. -/
theorem norm_sub_closest_segmentedSpace_le {M b n m : ℕ} (hb : 2 ≤ b)
    {theta_star : EuclideanSpace ℝ (Fin M)}
    (h_bounds : ∀ k : Fin M, thetaMin ≤ theta_star k ∧ theta_star k ≤ thetaMax b n m)
    {y_proj : EuclideanSpace ℝ (Fin M)}
    (h_proj : ∀ y ∈ segmentedSpace M b n m, ‖theta_star - y_proj‖ ≤ ‖theta_star - y‖) :
    ‖theta_star - y_proj‖ ≤ Real.sqrt (M : ℝ) * ((b : ℝ) ^ (-(m : ℤ)) / 2) := by
  choose v hv_mem hv_dist using fun k : Fin M ↦
    exists_scalarDigitLattice_dist_le hb (h_bounds k).1 (h_bounds k).2
  have h_sq : ‖theta_star - (WithLp.equiv 2 (Fin M → ℝ)).symm v‖ ^ 2 ≤
      (Real.sqrt (M : ℝ) * ((b : ℝ) ^ (-(m : ℤ)) / 2)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
    refine (Finset.sum_le_card_nsmul _ _ _ fun k _ ↦ (pow_le_pow_left₀ (abs_nonneg _) (hv_dist k)
      2).trans_eq' (by simp [PiLp.sub_apply, Real.norm_eq_abs])).trans_eq (by simp)
  exact (h_proj _ (mem_segmentedSpace_iff.mpr hv_mem)).trans
    (abs_le_of_sq_le_sq' h_sq (by positivity)).2
/-- Theorem 1 (`3.tex:67-90`): error bound via digit lattice projection for global minimizers. -/
theorem error_bound_via_digit_lattice_projection {M L b n m : ℕ}
    {F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin L)}
    (x : EuclideanSpace ℝ (Fin L)) (theta_star : EuclideanSpace ℝ (Fin M))
    {L_F : ℝ} (hLip : ∀ y y', ‖F y - F y'‖ ≤ L_F * ‖y - y'‖)
    {y_tilde y_proj : EuclideanSpace ℝ (Fin M)} (hy_proj : y_proj ∈ segmentedSpace M b n m)
    (h_min : ∀ y ∈ segmentedSpace M b n m, forwardError F x y_tilde ≤ forwardError F x y) :
    ‖F y_tilde - x‖ ≤ ‖F theta_star - x‖ + L_F * ‖theta_star - y_proj‖ := by
  linarith [(abs_le_of_sq_le_sq' (by simpa [forwardError_def] using h_min y_proj hy_proj)
    (norm_nonneg _)).2, show ‖F y_proj - x‖ ≤ ‖F theta_star - x‖ + ‖F y_proj - F theta_star‖ by
    simpa [sub_add_sub_cancel'] using norm_add_le (F theta_star - x) (F y_proj - F theta_star),
    norm_sub_rev theta_star y_proj ▸ hLip y_proj theta_star]
/-- Corollary 1 (`3.tex:92-116`): precision-dependent error bound for global minimizers. -/
theorem precision_dependent_error_bound {M L b n m : ℕ} (hb : 2 ≤ b)
    {F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin L)}
    (x : EuclideanSpace ℝ (Fin L)) (theta_star : EuclideanSpace ℝ (Fin M))
    {L_F : ℝ} (hL_F : 0 ≤ L_F) (hLip : ∀ y y', ‖F y - F y'‖ ≤ L_F * ‖y - y'‖)
    (h_bounds : ∀ k : Fin M, thetaMin ≤ theta_star k ∧ theta_star k ≤ thetaMax b n m)
    {y_tilde : EuclideanSpace ℝ (Fin M)}
    (h_min : ∀ y ∈ segmentedSpace M b n m, forwardError F x y_tilde ≤ forwardError F x y) :
    ‖F y_tilde - x‖ ≤
      ‖F theta_star - x‖ + L_F * Real.sqrt (M : ℝ) * ((b : ℝ) ^ (-(m : ℤ)) / 2) := by
  rcases exists_closest_segmentedSpace (M := M) (b := b) (n := n) (m := m) (by omega) theta_star
    with ⟨y_proj, hy_proj, h_proj⟩
  linarith [error_bound_via_digit_lattice_projection x theta_star hLip hy_proj h_min,
    mul_le_mul_of_nonneg_left (norm_sub_closest_segmentedSpace_le hb h_bounds h_proj) hL_F]
/-- Corollary 1 specialization when `x = F theta_star`. -/
theorem precision_dependent_error_bound_exact {M L b n m : ℕ} (hb : 2 ≤ b)
    {F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin L)}
    (theta_star : EuclideanSpace ℝ (Fin M)) {L_F : ℝ} (hL_F : 0 ≤ L_F)
    (hLip : ∀ y y', ‖F y - F y'‖ ≤ L_F * ‖y - y'‖)
    (h_bounds : ∀ k : Fin M, thetaMin ≤ theta_star k ∧ theta_star k ≤ thetaMax b n m)
    {y_tilde : EuclideanSpace ℝ (Fin M)} (h_min : ∀ y ∈ segmentedSpace M b n m,
      forwardError F (F theta_star) y_tilde ≤ forwardError F (F theta_star) y) :
    ‖F y_tilde - F theta_star‖ ≤ L_F * Real.sqrt (M : ℝ) * ((b : ℝ) ^ (-(m : ℤ)) / 2) := by
  simpa using precision_dependent_error_bound hb _ theta_star hL_F hLip h_bounds h_min
private theorem scalarDigitEval_two_one_zero (u : ℤ → ℕ) :
    scalarDigitEval 2 1 0 u = (u 0 : ℝ) + 2 * (u 1 : ℝ) := by
  rw [scalarDigitEval_def, show digitIndices 1 0 = ({0, 1} : Finset ℤ) by
    ext i; simp [mem_digitIndices]; omega, Finset.sum_pair (by decide)]; norm_num; ring
private theorem scalarDigitEval_two_zero_zero (u : ℤ → ℕ) :
    scalarDigitEval 2 0 0 u = (u 0 : ℝ) := by
  rw [scalarDigitEval_def, show digitIndices 0 0 = ({0} : Finset ℤ) by
    ext i; simp [mem_digitIndices]; omega]; simp
private theorem norm_fin1_eq (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  simpa [Finset.univ_unique, Fin.default_eq_zero, Real.norm_eq_abs, Real.sqrt_sq (norm_nonneg v),
    Real.sqrt_sq_eq_abs] using congr_arg Real.sqrt (EuclideanSpace.norm_sq_eq v)
private theorem eval_seven_fifths (y : Fin 1 → ℤ → ℕ) :
    forwardError id ((WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ (7 / 5 : ℝ)))
      (vecDigitEval 1 2 1 0 y) = ((y 0 0 : ℝ) + 2 * (y 0 1 : ℝ) - 7 / 5) ^ 2 := by
  rw [forwardError_def, norm_fin1_eq, sq_abs, PiLp.sub_apply, id_eq, vecDigitEval_apply,
    scalarDigitEval_two_one_zero]; rfl
private theorem seven_fifths_local_min_ineq : ∀ k : Fin 1, ∀ i ∈ digitIndices 1 0,
    ∀ j ∈ Finset.range 2, j ≠ perturbDigitTable 0 1 1 (fun _ _ ↦ 0) k i →
      forwardError id ((WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ (7 / 5 : ℝ)))
        (vecDigitEval 1 2 1 0 (perturbDigitTable 0 1 1 (fun _ _ ↦ 0))) <
      forwardError id ((WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ (7 / 5 : ℝ))) (vecDigitEval 1 2
        1 0 (perturbDigitTable k i j (perturbDigitTable 0 1 1 (fun _ _ ↦ 0)))) := by
  intro k i hi j hj hne; fin_cases k; rw [mem_digitIndices] at hi; rw [Finset.mem_range] at hj
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    [rcases (by simp at hne; omega : j = 1) with rfl;
     rcases (by simp at hne; omega : j = 0) with rfl] <;>
    (rw [eval_seven_fifths, eval_seven_fifths]; simp; norm_num)
/-- Counterexample for Theorem 1 & Corollary 1 on `algorithm1Output`: `M = 1, b = 2, n = 1,
m = 0`, `F = id`, `theta_star 0 = 7/5` gives `vecDigitEval = 2`, violating `1/2` and `2/5`. -/
theorem greedy_algorithm1_counterexample_error_bound :
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let theta_star : EuclideanSpace ℝ (Fin 1) :=
      (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ (7 / 5 : ℝ))
    let x : EuclideanSpace ℝ (Fin 1) := F theta_star
    let L_obj : (Fin 1 → ℤ → ℕ) → ℝ := fun y ↦ forwardError F x (vecDigitEval 1 2 1 0 y)
    let y₀ : Fin 1 → ℤ → ℕ := fun _ _ ↦ 0
    let y_tilde : Fin 1 → ℤ → ℕ := algorithm1Output L_obj (fun _ _ ↦ Finset.range 2) 1 0
    let y_opt : Fin 1 → ℤ → ℕ := perturbDigitTable 0 0 1 y₀
    let y_proj : EuclideanSpace ℝ (Fin 1) := vecDigitEval 1 2 1 0 y_opt
    (∀ v₁ v₂, ‖F v₁ - F v₂‖ ≤ 1 * ‖v₁ - v₂‖) ∧
    (∀ k : Fin 1, thetaMin ≤ theta_star k ∧ theta_star k ≤ thetaMax 2 1 0) ∧
    y_tilde ∈ validVecDigitFinset 1 2 1 0 ∧ y_proj ∈ segmentedSpace 1 2 1 0 ∧
    (∀ y ∈ segmentedSpace 1 2 1 0, ‖theta_star - y_proj‖ ≤ ‖theta_star - y‖) ∧
    vecDigitEval 1 2 1 0 y_tilde 0 = 2 ∧
    (∀ k : Fin 1, ∀ i ∈ digitIndices 1 0, ∀ j ∈ Finset.range 2,
      j ≠ y_tilde k i → L_obj y_tilde < L_obj (perturbDigitTable k i j y_tilde)) ∧
    1 * Real.sqrt (1 : ℝ) * ((2 : ℝ) ^ (-(0 : ℤ)) / 2) <
      ‖F (vecDigitEval 1 2 1 0 y_tilde) - F theta_star‖ ∧
    ‖F theta_star - x‖ + 1 * ‖theta_star - y_proj‖ <
      ‖F (vecDigitEval 1 2 1 0 y_tilde) - x‖ := by
  intro F theta_star x L_obj y₀ y_tilde y_opt y_proj
  have hL : ∀ y, L_obj y = ((y 0 0 : ℝ) + 2 * (y 0 1 : ℝ) - 7 / 5) ^ 2 := eval_seven_fifths
  have hy_eq : y_tilde = perturbDigitTable 0 1 1 y₀ := by
    dsimp [y_tilde]; rw [algorithm1Output_eq_greedyScheduleSweep, show (List.range (digitDepth 1
      0)).flatMap (fun ℓ ↦ (List.finRange 1).map fun k' ↦ (k', layerOfStep 1 ℓ)) = [(0, 1),
      (0, 0)] by simp only [digitDepth_def, layerOfStep_def]; decide, greedyScheduleSweep_cons,
      greedyScheduleSweep_cons, greedyScheduleSweep_nil]; dsimp
    rw [greedyDigitStep_eq_of_unique_min L_obj 0 1 (C := Finset.range 2) (j_star := 1) (by decide)
      y₀ fun j hj _ ↦ by
        obtain rfl : j = 0 := (by simp at hj; omega); rw [hL, hL]; simp [y₀]; norm_num,
      greedyDigitStep_eq_of_unique_min L_obj 0 0 (C := Finset.range 2) (j_star := 0) (by decide)
      _ fun j hj _ ↦ by
        obtain rfl : j = 1 := (by simp at hj; omega); rw [hL, hL]; simp [y₀]; norm_num]
    ext k i; fin_cases k; by_cases hi : i = 0 <;> simp [hi, y₀]
  have hy₀ : IsValidVecDigits 1 2 1 0 y₀ := isValidVecDigits_zero (by decide) 1 0
  have h2 : vecDigitEval 1 2 1 0 y_tilde 0 = 2 := by
    simp [hy_eq, scalarDigitEval_two_one_zero, y₀]
  have h1 : vecDigitEval 1 2 1 0 y_opt 0 = 1 := by simp [scalarDigitEval_two_one_zero, y_opt, y₀]
  refine ⟨fun _ _ ↦ by simp [F], fun k ↦ by fin_cases k; rw [thetaMin_def,
      thetaMax_eq_zpow_sub (by decide) 1 0]; norm_num [theta_star],
    hy_eq ▸ mem_validVecDigitFinset.mpr (hy₀.perturbDigitTable 0 (top_mem_digitIndices 1 0)
      (by decide)),
    (segmentedSpace_def 1 2 1 0).symm ▸ Finset.mem_image_of_mem _ (mem_validVecDigitFinset.mpr
      (hy₀.perturbDigitTable 0 (zero_mem_digitIndices 1 0) (by decide))), fun y hy ↦ ?_, h2,
    fun k i hi j hj hne ↦ hy_eq ▸ seven_fifths_local_min_ineq k i hi j hj (hy_eq ▸ hne),
    by simp only [norm_fin1_eq, PiLp.sub_apply, F, h2, id_eq]; norm_num [theta_star],
    by simp only [norm_fin1_eq, PiLp.sub_apply, F, x, y_proj, h2, h1, id_eq]
       norm_num [theta_star]⟩
  rw [segmentedSpace_def, Finset.mem_image] at hy; rcases hy with ⟨u, _, rfl⟩
  rw [norm_fin1_eq, norm_fin1_eq, PiLp.sub_apply, PiLp.sub_apply, h1, vecDigitEval_apply,
    scalarDigitEval_two_one_zero, show theta_star 0 = 7 / 5 from rfl]; norm_num
  rcases le_or_gt (u 0 0 + 2 * u 0 1) 1 with h | h
  · have : (u 0 0 : ℝ) + 2 * u 0 1 ≤ 1 := by exact_mod_cast h
    linarith [le_abs_self (7 / 5 - ((u 0 0 : ℝ) + 2 * u 0 1))]
  · have : (2 : ℝ) ≤ u 0 0 + 2 * u 0 1 := by exact_mod_cast h
    linarith [neg_le_abs (7 / 5 - ((u 0 0 : ℝ) + 2 * u 0 1))]

/-! ### 3. Monotonic Descent, Local Optimality, Separability, and Unimodality -/
theorem le_of_isGreedyDigitStep {M : ℕ} {L_obj : (Fin M → ℤ → ℕ) → ℝ} {k : Fin M} {i : ℤ}
    {C : Finset ℕ} {y y' : Fin M → ℤ → ℕ} (h_step : IsGreedyDigitStep L_obj k i C y y')
    (hy_mem : y k i ∈ C) : L_obj y' ≤ L_obj y := by
  rcases isGreedyDigitStep_iff.mp h_step with ⟨_, _, rfl, h⟩
  simpa [perturbDigitTable_self] using h (y k i) hy_mem
theorem local_opt_coord_of_isGreedyDigitStep {M : ℕ} {L_obj : (Fin M → ℤ → ℕ) → ℝ} {k : Fin M}
    {i : ℤ} {C : Finset ℕ} {y y' : Fin M → ℤ → ℕ} (h_step : IsGreedyDigitStep L_obj k i C y y') :
    ∀ j ∈ C, L_obj y' ≤ L_obj (perturbDigitTable k i j y') := fun j hj ↦ by
  rcases isGreedyDigitStep_iff.mp h_step with ⟨_, _, rfl, h⟩
  simpa [perturbDigitTable_idem] using h j hj
theorem monotonic_descent_of_isGreedyDigitStep_seq {M : ℕ} {L_obj : (Fin M → ℤ → ℕ) → ℝ} {T : ℕ}
    {k_seq : ℕ → Fin M} {i_seq : ℕ → ℤ} {C_seq : ℕ → Finset ℕ} {y_seq : ℕ → (Fin M → ℤ → ℕ)}
    (h_steps : ∀ ℓ < T, IsGreedyDigitStep L_obj (k_seq ℓ) (i_seq ℓ) (C_seq ℓ) (y_seq ℓ)
      (y_seq (ℓ + 1))) (h_mem : ∀ ℓ < T, y_seq ℓ (k_seq ℓ) (i_seq ℓ) ∈ C_seq ℓ) :
    (∀ ℓ < T, L_obj (y_seq (ℓ + 1)) ≤ L_obj (y_seq ℓ)) ∧
      (∀ ℓ₁ ℓ₂, ℓ₁ ≤ ℓ₂ → ℓ₂ ≤ T → L_obj (y_seq ℓ₂) ≤ L_obj (y_seq ℓ₁)) := by
  have h1 := fun ℓ hℓ ↦ le_of_isGreedyDigitStep (h_steps ℓ hℓ) (h_mem ℓ hℓ)
  refine ⟨h1, fun ℓ₁ ℓ₂ h12 h2T ↦ ?_⟩
  induction ℓ₂ with
  | zero => simp [Nat.le_zero.mp h12]
  | succ m ih => exact (Nat.of_le_succ h12).elim (fun h ↦ (h1 m (by omega)).trans
                   (ih h (by omega))) (fun h ↦ by subst h; exact le_rfl)
/-- Digitwise local optimality (`3.tex:127`, `eq:local-minimum`). -/
def IsDigitwiseLocalMin {M : ℕ} (n m : ℕ) (L_obj : (Fin M → ℤ → ℕ) → ℝ)
    (C : Fin M → ℤ → Finset ℕ) (y : Fin M → ℤ → ℕ) : Prop :=
  ∀ k : Fin M, ∀ i ∈ digitIndices n m, ∀ j ∈ C k i, L_obj y ≤ L_obj (perturbDigitTable k i j y)
theorem isDigitwiseLocalMin_iff {M n m : ℕ} {L_obj : (Fin M → ℤ → ℕ) → ℝ}
    {C : Fin M → ℤ → Finset ℕ} {y : Fin M → ℤ → ℕ} : IsDigitwiseLocalMin n m L_obj C y ↔
      ∀ k, ∀ i ∈ digitIndices n m, ∀ j ∈ C k i, L_obj y ≤ L_obj (perturbDigitTable k i j y) :=
  Iff.rfl
/-- Strict digitwise local optimality (`3.tex:148`, `3.tex:168`). -/
def IsStrictDigitwiseLocalMin {M : ℕ} (n m : ℕ) (L_obj : (Fin M → ℤ → ℕ) → ℝ)
    (C : Fin M → ℤ → Finset ℕ) (y : Fin M → ℤ → ℕ) : Prop :=
  ∀ k : Fin M, ∀ i ∈ digitIndices n m, ∀ j ∈ C k i, j ≠ y k i →
    L_obj y < L_obj (perturbDigitTable k i j y)
theorem isStrictDigitwiseLocalMin_iff {M n m : ℕ} {L_obj : (Fin M → ℤ → ℕ) → ℝ}
    {C : Fin M → ℤ → Finset ℕ} {y : Fin M → ℤ → ℕ} : IsStrictDigitwiseLocalMin n m L_obj C y ↔
      ∀ k, ∀ i ∈ digitIndices n m, ∀ j ∈ C k i, j ≠ y k i →
        L_obj y < L_obj (perturbDigitTable k i j y) := Iff.rfl
theorem IsStrictDigitwiseLocalMin.isDigitwiseLocalMin {M n m : ℕ}
    {L_obj : (Fin M → ℤ → ℕ) → ℝ} {C : Fin M → ℤ → Finset ℕ} {y : Fin M → ℤ → ℕ}
    (h : IsStrictDigitwiseLocalMin n m L_obj C y) : IsDigitwiseLocalMin n m L_obj C y :=
  fun k i hi j hj ↦ if h_eq : j = y k i then by subst h_eq; simp else (h k i hi j hj h_eq).le
/-- An objective functional `L_obj` is digitwise separable over `digitIndices n m`. -/
def IsDigitwiseSeparable {M : ℕ} (n m : ℕ) (L_obj : (Fin M → ℤ → ℕ) → ℝ) : Prop :=
  ∃ (c₀ : ℝ) (φ : Fin M → ℤ → ℕ → ℝ),
    ∀ y : Fin M → ℤ → ℕ, L_obj y = c₀ + ∑ k : Fin M, ∑ i ∈ digitIndices n m, φ k i (y k i)
theorem isDigitwiseSeparable_iff {M n m : ℕ} {L_obj : (Fin M → ℤ → ℕ) → ℝ} :
    IsDigitwiseSeparable n m L_obj ↔ ∃ (c₀ : ℝ) (φ : Fin M → ℤ → ℕ → ℝ),
      ∀ y, L_obj y = c₀ + ∑ k : Fin M, ∑ i ∈ digitIndices n m, φ k i (y k i) := Iff.rfl
theorem isDigitwiseSeparable_digitL1Regularizer {M : ℕ} (n m : ℕ) (ω : Fin M → ℤ → ℝ) :
    IsDigitwiseSeparable n m (digitL1Regularizer n m ω) :=
  ⟨0, fun k i d ↦ ω k i * |(d : ℝ)|, fun y ↦ by simp [digitL1Regularizer_def]⟩
private theorem sub_perturbDigitTable_of_additive {M n m : ℕ} {L_obj : (Fin M → ℤ → ℕ) → ℝ}
    {c₀ : ℝ} {φ : Fin M → ℤ → ℕ → ℝ} (hL : ∀ y, L_obj y = c₀ + ∑ k : Fin M,
      ∑ i ∈ digitIndices n m, φ k i (y k i)) (y : Fin M → ℤ → ℕ) (k : Fin M) {i : ℤ}
    (hi : i ∈ digitIndices n m) (j : ℕ) :
    L_obj (perturbDigitTable k i j y) - L_obj y = φ k i j - φ k i (y k i) := by
  rw [hL _, hL y, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem k (Finset.mem_univ k) fun _ _ hkk ↦ sub_eq_zero.mpr
      (Finset.sum_congr rfl fun _ _ ↦ by simp [perturbDigitTable_of_ne_comp hkk]),
    ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i hi fun _ _ hii ↦ by
      simp [perturbDigitTable_of_ne_idx k hii]]; simp
/-- Under `IsDigitwiseSeparable`, any covering sequence of greedy updates yields
`IsDigitwiseLocalMin`. -/
theorem isDigitwiseLocalMin_of_isDigitwiseSeparable {M n m : ℕ} {L_obj : (Fin M → ℤ → ℕ) → ℝ}
    (h_sep : IsDigitwiseSeparable n m L_obj) {C : Fin M → ℤ → Finset ℕ} {T : ℕ}
    {k_seq : ℕ → Fin M} {i_seq : ℕ → ℤ} {y_seq : ℕ → (Fin M → ℤ → ℕ)}
    (h_steps : ∀ ℓ < T, IsGreedyDigitStep L_obj (k_seq ℓ) (i_seq ℓ) (C (k_seq ℓ) (i_seq ℓ))
      (y_seq ℓ) (y_seq (ℓ + 1))) (h_other : ∀ ℓ < T, ∀ (k : Fin M) (i : ℤ),
      (k, i) ≠ (k_seq ℓ, i_seq ℓ) → y_seq (ℓ + 1) k i = y_seq ℓ k i)
    (h_cover : ∀ k : Fin M, ∀ i ∈ digitIndices n m, ∃ ℓ < T, k_seq ℓ = k ∧ i_seq ℓ = i) :
    IsDigitwiseLocalMin n m L_obj C (y_seq T) := by
  rcases h_sep with ⟨c₀, φ, hL⟩
  have h_inv : ∀ t ≤ T, ∀ ℓ < t, i_seq ℓ ∈ digitIndices n m → ∀ j ∈ C (k_seq ℓ) (i_seq ℓ),
      φ (k_seq ℓ) (i_seq ℓ) (y_seq t (k_seq ℓ) (i_seq ℓ)) ≤ φ (k_seq ℓ) (i_seq ℓ) j := by
    intro t; induction t with | zero => simp | succ s ih =>
      intro ht ℓ hℓ hi j hj; by_cases hs : (k_seq ℓ, i_seq ℓ) = (k_seq s, i_seq s)
      · have := Prod.mk.inj hs; rw [this.2] at hi; rw [this.1, this.2] at hj ⊢
        linarith [local_opt_coord_of_isGreedyDigitStep (h_steps s (by omega)) j hj,
          sub_perturbDigitTable_of_additive hL (y_seq (s + 1)) (k_seq s) hi j]
      · rw [h_other s (by omega) _ _ hs]; exact ih (by omega) ℓ
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp hℓ) fun h ↦ hs (by subst h; rfl)) hi j hj
  intro k i hi j hj; rcases h_cover k i hi with ⟨ℓ, hℓT, rfl, rfl⟩
  linarith [h_inv T le_rfl ℓ hℓT hi j hj,
    sub_perturbDigitTable_of_additive hL (y_seq T) (k_seq ℓ) hi j]
private theorem greedyScheduleSweep_apply_of_notMem {M : ℕ} (L_obj : (Fin M → ℤ → ℕ) → ℝ)
    (C : Fin M → ℤ → Finset ℕ) (k : Fin M) (i : ℤ) : ∀ (s : List (Fin M × ℤ))
      (y₀ : Fin M → ℤ → ℕ), (k, i) ∉ s → greedyScheduleSweep L_obj C s y₀ k i = y₀ k i
  | [], _, _ => by rw [greedyScheduleSweep_nil]
  | _ :: s, _, hp => by
    rw [List.mem_cons, not_or] at hp
    rw [greedyScheduleSweep_cons, greedyScheduleSweep_apply_of_notMem L_obj C k i s _ hp.2,
      greedyDigitStep_apply_of_ne L_obj hp.1]
private theorem greedyScheduleSweep_phi_le {M n m : ℕ} {L_obj : (Fin M → ℤ → ℕ) → ℝ}
    {c₀ : ℝ} {φ : Fin M → ℤ → ℕ → ℝ} (hL : ∀ y, L_obj y = c₀ + ∑ k : Fin M,
      ∑ i ∈ digitIndices n m, φ k i (y k i)) (C : Fin M → ℤ → Finset ℕ) :
    ∀ (s : List (Fin M × ℤ)) (y₀ : Fin M → ℤ → ℕ) (k : Fin M) {i : ℤ},
    i ∈ digitIndices n m → (k, i) ∈ s → ∀ j ∈ C k i,
    φ k i (greedyScheduleSweep L_obj C s y₀ k i) ≤ φ k i j
  | [], _, _, _, _, h_in, _, _ => absurd h_in List.not_mem_nil
  | p :: s, y₀, k, i, hi, h_in, j, hj => by
    rw [greedyScheduleSweep_cons]; by_cases h_tail : (k, i) ∈ s
    · exact greedyScheduleSweep_phi_le hL C s _ k hi h_tail j hj
    · obtain rfl : (k, i) = p := (List.mem_cons.mp h_in).resolve_right h_tail
      rw [greedyScheduleSweep_apply_of_notMem L_obj C k i s _ h_tail]
      linarith [local_opt_coord_of_isGreedyDigitStep (isGreedyDigitStep_greedyDigitStep L_obj k
        i ⟨j, hj⟩ y₀) j hj, sub_perturbDigitTable_of_additive hL
        (greedyDigitStep L_obj k i (C k i) y₀) k hi j]
/-- Under `IsDigitwiseSeparable`, `algorithm1Output` satisfies `IsDigitwiseLocalMin`. -/
theorem algorithm1Output_isDigitwiseLocalMin_of_isDigitwiseSeparable {M n m : ℕ}
    {L_obj : (Fin M → ℤ → ℕ) → ℝ} (h_sep : IsDigitwiseSeparable n m L_obj)
    (C : Fin M → ℤ → Finset ℕ) :
    IsDigitwiseLocalMin n m L_obj C (algorithm1Output L_obj C n m) := by
  rcases h_sep with ⟨c₀, φ, hL⟩; intro k i hi j hj; rw [algorithm1Output_eq_greedyScheduleSweep]
  have hi' := mem_digitIndices.mp hi; let s := (List.range (digitDepth n m)).flatMap
    fun ℓ ↦ (List.finRange M).map fun k' ↦ (k', layerOfStep n ℓ)
  have h_mem : (k, i) ∈ s := List.mem_flatMap.mpr ⟨((n : ℤ) - i).toNat, List.mem_range.mpr
    (by rw [digitDepth_def]; omega), List.mem_map.mpr ⟨k, List.mem_finRange k, Prod.ext rfl
    (by rw [layerOfStep_def]; omega)⟩⟩
  linarith [greedyScheduleSweep_phi_le hL C s (fun _ _ ↦ 0) k hi h_mem j hj,
    sub_perturbDigitTable_of_additive hL (greedyScheduleSweep L_obj C s (fun _ _ ↦ 0)) k hi j]
/-- Counterexample for Theorem 2 without digitwise separability, wired directly to
`algorithm1Output` (`M = 2, b = 2, n = 0, m = 0`). -/
theorem single_pass_not_digitwiseLocalMin_counterexample :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun v ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun k ↦ if k = 0 then v 0 + v 1 else v 1)
    let x : EuclideanSpace ℝ (Fin 2) :=
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun k ↦ if k = 0 then (6 / 5 : ℝ) else (9 / 10 : ℝ))
    let L_obj : (Fin 2 → ℤ → ℕ) → ℝ := fun y ↦ forwardError F x (vecDigitEval 2 2 0 0 y)
    let C : Fin 2 → ℤ → Finset ℕ := fun _ _ ↦ Finset.range 2
    let y₀ : Fin 2 → ℤ → ℕ := fun _ _ ↦ 0
    let y₁ : Fin 2 → ℤ → ℕ := greedyDigitStep L_obj 0 0 (C 0 0) y₀
    let y₂ : Fin 2 → ℤ → ℕ := algorithm1Output L_obj C 0 0
    Function.Injective F ∧ L_obj y₀ = 225 / 100 ∧ L_obj y₁ = 85 / 100 ∧
      L_obj y₂ = 65 / 100 ∧ L_obj (perturbDigitTable 0 0 0 y₂) = 5 / 100 ∧
      L_obj (perturbDigitTable 0 0 0 y₂) < L_obj y₂ ∧ ¬ IsDigitwiseLocalMin 0 0 L_obj C y₂ := by
  intro F x L_obj C y₀ y₁ y₂
  have hL (y) : L_obj y = ((y 0 0 : ℝ) + (y 1 0 : ℝ) - 6 / 5) ^ 2 + ((y 1 0 : ℝ) - 9 / 10) ^ 2
    := by dsimp [L_obj]; rw [forwardError_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [F, x, vecDigitEval_apply, scalarDigitEval_two_zero_zero, Real.norm_eq_abs, sq_abs]
  have hy₁ : y₁ = perturbDigitTable 0 0 1 y₀ := greedyDigitStep_eq_of_unique_min L_obj 0 0
    (by decide) y₀ fun j hj _ ↦ by
      obtain rfl : j = 0 := (by simp [C] at hj; omega); rw [hL, hL]; simp [y₀]; norm_num
  have hy₂ : y₂ = perturbDigitTable 1 0 1 y₁ := by
    dsimp [y₂]; rw [algorithm1Output_def, show digitDepth 0 0 = 1 by rw [digitDepth_def],
      algorithm1Trajectory_succ, algorithm1Trajectory_zero, algorithm1LayerStep_def,
      show List.finRange 2 = [0, 1] from rfl, List.foldl_cons, List.foldl_cons, List.foldl_nil,
      layerOfStep_zero]
    exact greedyDigitStep_eq_of_unique_min L_obj 1 0 (by decide) y₁ fun j hj _ ↦ by
      obtain rfl : j = 0 := (by simp [C] at hj; omega); simp only [hy₁, hL, y₀]; norm_num
  refine ⟨fun v₁ v₂ h_eq ↦ PiLp.ext fun k ↦ by
      have h0 : v₁ 0 + v₁ 1 = v₂ 0 + v₂ 1 := by simpa [F] using PiLp.ext_iff.mp h_eq 0
      have h1 : v₁ 1 = v₂ 1 := by simpa [F] using PiLp.ext_iff.mp h_eq 1
      fin_cases k <;> [exact (show v₁ 0 = v₂ 0 by linarith); exact h1],
    by simp [hL, y₀]; norm_num, by simp [hy₁, hL, y₀]; norm_num,
    by simp [hy₂, hy₁, hL, y₀]; norm_num, by simp [hy₂, hy₁, hL, y₀]; norm_num,
    by simp [hy₂, hy₁, hL, y₀]; norm_num, fun h ↦ not_le.mpr
      (by simp [hy₂, hy₁, hL, y₀]; norm_num) (h 0 0 (zero_mem_digitIndices 0 0) 0 (by decide))⟩
/-- Weak discrete unimodality of `f : ℕ → ℝ` over `C : Finset ℕ`. -/
def IsDiscretelyUnimodal (C : Finset ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ j_star ∈ C, (∀ j₁ ∈ C, ∀ j₂ ∈ C, j₁ ≤ j₂ → j₂ ≤ j_star → f j₂ ≤ f j₁) ∧
    (∀ j₁ ∈ C, ∀ j₂ ∈ C, j_star ≤ j₁ → j₁ ≤ j₂ → f j₁ ≤ f j₂)
theorem isDiscretelyUnimodal_iff {C : Finset ℕ} {f : ℕ → ℝ} : IsDiscretelyUnimodal C f ↔
    ∃ j_star ∈ C, (∀ j₁ ∈ C, ∀ j₂ ∈ C, j₁ ≤ j₂ → j₂ ≤ j_star → f j₂ ≤ f j₁) ∧
      (∀ j₁ ∈ C, ∀ j₂ ∈ C, j_star ≤ j₁ → j₁ ≤ j₂ → f j₁ ≤ f j₂) := Iff.rfl
/-- Strict discrete unimodality of `f : ℕ → ℝ` over `C : Finset ℕ`. -/
def IsStrictlyDiscretelyUnimodal (C : Finset ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ j_star ∈ C, (∀ j₁ ∈ C, ∀ j₂ ∈ C, j₁ < j₂ → j₂ ≤ j_star → f j₂ < f j₁) ∧
    (∀ j₁ ∈ C, ∀ j₂ ∈ C, j_star ≤ j₁ → j₁ < j₂ → f j₁ < f j₂)
theorem isStrictlyDiscretelyUnimodal_iff {C : Finset ℕ} {f : ℕ → ℝ} :
    IsStrictlyDiscretelyUnimodal C f ↔ ∃ j_star ∈ C, (∀ j₁ ∈ C, ∀ j₂ ∈ C, j₁ < j₂ →
      j₂ ≤ j_star → f j₂ < f j₁) ∧ (∀ j₁ ∈ C, ∀ j₂ ∈ C, j_star ≤ j₁ → j₁ < j₂ → f j₁ < f j₂) :=
  Iff.rfl
theorem IsStrictlyDiscretelyUnimodal.isDiscretelyUnimodal {C : Finset ℕ} {f : ℕ → ℝ}
    (hf : IsStrictlyDiscretelyUnimodal C f) : IsDiscretelyUnimodal C f :=
  let ⟨j, hj, hd, hi⟩ := hf; ⟨j, hj, fun j₁ hj₁ j₂ hj₂ h12 h2s ↦ (eq_or_lt_of_le h12).elim
    (· ▸ le_rfl) fun h ↦ (hd j₁ hj₁ j₂ hj₂ h h2s).le, fun j₁ hj₁ j₂ hj₂ hs1 h12 ↦
    (eq_or_lt_of_le h12).elim (· ▸ le_rfl) fun h ↦ (hi j₁ hj₁ j₂ hj₂ hs1 h).le⟩
theorem IsStrictlyDiscretelyUnimodal.lt_of_isMin {C : Finset ℕ} {f : ℕ → ℝ}
    (hf : IsStrictlyDiscretelyUnimodal C f) {j₀ : ℕ} (hj₀ : j₀ ∈ C)
    (h_min : ∀ j ∈ C, f j₀ ≤ f j) {j : ℕ} (hj : j ∈ C) (hne : j ≠ j₀) : f j₀ < f j := by
  rcases hf with ⟨j_star, hj_star, h_dec, h_inc⟩
  obtain rfl : j₀ = j_star := by_contra fun h_ne ↦ (lt_or_gt_of_ne h_ne).elim
    (fun h ↦ absurd (h_dec j₀ hj₀ j_star hj_star h le_rfl) (not_lt_of_ge (h_min _ hj_star)))
    fun h ↦ absurd (h_inc j_star hj_star j₀ hj₀ le_rfl h) (not_lt_of_ge (h_min _ hj_star))
  exact (lt_or_gt_of_ne hne).elim (h_dec j hj j₀ hj₀ · le_rfl) (h_inc j₀ hj₀ j hj le_rfl ·)
theorem IsStrictlyDiscretelyUnimodal.unique_min {C : Finset ℕ} {f : ℕ → ℝ}
    (hf : IsStrictlyDiscretelyUnimodal C f) : ∃! j_star ∈ C, ∀ j ∈ C, f j_star ≤ f j := by
  let ⟨js, hj, hd, hi⟩ := hf; have hm : ∀ j ∈ C, f js ≤ f j := fun j h ↦
    (lt_trichotomy j js).elim (fun h' ↦ (hd j h js hj h' le_rfl).le) fun h' ↦
      h'.elim (· ▸ le_rfl) fun h' ↦ (hi js hj j h le_rfl h').le
  exact ⟨js, ⟨hj, hm⟩, fun j' ⟨hj', hm'⟩ ↦ by_contra fun hne ↦
    not_lt_of_ge (hm' js hj) (hf.lt_of_isMin hj hm hj' hne)⟩
/-- Lemma 1 (`3.tex:145-162`): strict discrete unimodality of every coordinate slice upgrades
`IsDigitwiseLocalMin` to `IsStrictDigitwiseLocalMin`. -/
theorem strict_digitwise_local_min_of_strictlyDiscretelyUnimodal {M n m : ℕ}
    {L_obj : (Fin M → ℤ → ℕ) → ℝ} {C : Fin M → ℤ → Finset ℕ} {y_star : Fin M → ℤ → ℕ}
    (h_min : IsDigitwiseLocalMin n m L_obj C y_star)
    (hy_mem : ∀ k : Fin M, ∀ i ∈ digitIndices n m, y_star k i ∈ C k i)
    (h_uni : ∀ k : Fin M, ∀ i ∈ digitIndices n m,
      IsStrictlyDiscretelyUnimodal (C k i) (fun j ↦ L_obj (perturbDigitTable k i j y_star))) :
    IsStrictDigitwiseLocalMin n m L_obj C y_star := fun k i hi j hj hj_ne ↦ by
  simpa [perturbDigitTable_self] using (h_uni k i hi).lt_of_isMin (hy_mem k i hi)
    (fun j' hj' ↦ by simpa [perturbDigitTable_self] using h_min k i hi j' hj') hj hj_ne
theorem strict_digitwise_local_min_of_unique_slice_min {M n m : ℕ}
    {L_obj : (Fin M → ℤ → ℕ) → ℝ} {C : Fin M → ℤ → Finset ℕ} {y_star : Fin M → ℤ → ℕ}
    (h_min : IsDigitwiseLocalMin n m L_obj C y_star)
    (h_uniq : ∀ k : Fin M, ∀ i ∈ digitIndices n m,
      ∀ j ∈ C k i, L_obj (perturbDigitTable k i j y_star) ≤ L_obj y_star → j = y_star k i) :
    IsStrictDigitwiseLocalMin n m L_obj C y_star := fun k i hi j hj hj_ne ↦
  lt_of_le_of_ne (h_min k i hi j hj) fun h_eq ↦ hj_ne (h_uniq k i hi j hj (le_of_eq h_eq.symm))
/-- Proposition 1 (`3.tex:164-187`): digitwise-local injectivity and zero residual imply strict
digitwise local optimality. -/
theorem strict_digitwise_local_min_of_zero_residual {M L b n m : ℕ}
    {F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin L)} (x : EuclideanSpace ℝ (Fin L))
    (h_inj : IsDigitwiseLocallyInjective b n m F) {C : Fin M → ℤ → Finset ℕ}
    (hC : ∀ k : Fin M, ∀ i ∈ digitIndices n m, ∀ j ∈ C k i, j < b)
    {y_star : Fin M → ℤ → ℕ} (hy_star : IsValidVecDigits M b n m y_star)
    (h_zero : F (vecDigitEval M b n m y_star) = x) : IsStrictDigitwiseLocalMin n m
      (fun y ↦ forwardError F x (vecDigitEval M b n m y)) C y_star := by
  intro k i hi j hj hj_ne; dsimp only; rw [(forwardError_eq_zero_iff F x _).mpr h_zero]
  exact lt_of_le_of_ne (forwardError_nonneg F x _) (Ne.symm fun heq ↦
    (h_zero ▸ isDigitwiseLocallyInjective_iff.mp h_inj hy_star k hi (hC k i hi j hj) hj_ne)
      ((forwardError_eq_zero_iff F x _).mp heq))
/-- Counterexample for Lemma 1 & Proposition 1 when residual is nonzero: `F = id` is
digitwise-locally injective and weakly discretely unimodal, yet `y₀ = 0` ties `y₁ = 1`. -/
theorem digitwiseLocallyInjective_tie_counterexample :
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let x : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ (1 / 2 : ℝ))
    let L_obj : (Fin 1 → ℤ → ℕ) → ℝ := fun y ↦ forwardError F x (vecDigitEval 1 2 0 0 y)
    let C : Fin 1 → ℤ → Finset ℕ := fun _ _ ↦ Finset.range 2
    let y₀ : Fin 1 → ℤ → ℕ := fun _ _ ↦ 0
    let y₁ : Fin 1 → ℤ → ℕ := perturbDigitTable 0 0 1 y₀
    IsDigitwiseLocallyInjective 2 0 0 F ∧ IsValidVecDigits 1 2 0 0 y₀ ∧
      IsDigitwiseLocalMin 0 0 L_obj C y₀ ∧
      IsDiscretelyUnimodal (Finset.range 2) (fun j ↦ L_obj (perturbDigitTable 0 0 j y₀)) ∧
      F (vecDigitEval 1 2 0 0 y₁) ≠ F (vecDigitEval 1 2 0 0 y₀) ∧
      L_obj y₀ = 1 / 4 ∧ L_obj y₁ = 1 / 4 ∧ ¬ IsStrictDigitwiseLocalMin 0 0 L_obj C y₀ ∧
      ¬ IsStrictDigitwiseLocalMin 0 0 L_obj C (algorithm1Output L_obj C 0 0) := by
  intro F x L_obj C y₀ y₁
  have h_inj : IsDigitwiseLocallyInjective 2 0 0 F := .of_injective (by decide) fun _ _ h ↦ h
  have hy₀ : IsValidVecDigits 1 2 0 0 y₀ := isValidVecDigits_zero (by decide) 0 0
  have hL : ∀ y : Fin 1 → ℤ → ℕ, L_obj y = ((y 0 0 : ℝ) - 1 / 2) ^ 2 := fun y ↦ by
    dsimp [L_obj, F]; rw [forwardError_def, norm_fin1_eq, sq_abs]
    simp [x, vecDigitEval_apply, scalarDigitEval_two_zero_zero]
  have hf : ∀ j ∈ Finset.range 2, L_obj (perturbDigitTable 0 0 j y₀) = 1 / 4 := fun j hj ↦ by
    rcases (by rw [Finset.mem_range] at hj; omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      (rw [hL]; simp [y₀]; norm_num)
  have h0 : L_obj y₀ = 1 / 4 := by rw [hL]; simp [y₀]; norm_num
  have h_alg : algorithm1Output L_obj C 0 0 = greedyDigitStep L_obj 0 0 (C 0 0) y₀ := by
    rw [algorithm1Output_eq_greedyScheduleSweep, show (List.range (digitDepth 0
      0)).flatMap (fun ℓ ↦ (List.finRange 1).map fun k' ↦ (k', layerOfStep 0 ℓ)) = [(0, 0)] by
      simp only [digitDepth_def, layerOfStep_def]; decide, greedyScheduleSweep_cons,
      greedyScheduleSweep_nil]
  refine ⟨h_inj, hy₀, fun k i hi j hj ↦ by fin_cases k; obtain rfl : i = 0 :=
      (by rw [mem_digitIndices] at hi; omega); dsimp; rw [hf j hj, h0],
    ⟨0, by decide, fun j₁ hj₁ j₂ hj₂ _ _ ↦ by dsimp; rw [hf j₁ hj₁, hf j₂ hj₂],
      fun j₁ hj₁ j₂ hj₂ _ _ ↦ by dsimp; rw [hf j₁ hj₁, hf j₂ hj₂]⟩,
    isDigitwiseLocallyInjective_iff.mp h_inj hy₀ 0 (zero_mem_digitIndices 0 0) (by decide)
      (by decide), h0, hf 1 (by decide), fun hs ↦ by
      linarith [hs 0 0 (zero_mem_digitIndices 0 0) 1 (by decide) (by decide), h0,
        hf 1 (by decide)], fun hs ↦ by
      rcases isGreedyDigitStep_iff.mp (isGreedyDigitStep_greedyDigitStep L_obj 0 0 (C := C 0 0)
        ⟨0, by decide⟩ y₀) with ⟨j_alg, hj_alg, h_eq, _⟩
      rw [← h_alg] at h_eq
      have hj_lt : j_alg < 2 := Finset.mem_range.mp hj_alg
      have h_other_lt : 1 - j_alg ∈ Finset.range 2 := Finset.mem_range.mpr (by omega)
      have h_ne : 1 - j_alg ≠ algorithm1Output L_obj C 0 0 0 0 := by
        rw [h_eq]; simp; omega
      have h_lt := hs 0 0 (zero_mem_digitIndices 0 0) (1 - j_alg) h_other_lt h_ne
      have h_lhs : L_obj (algorithm1Output L_obj C 0 0) = 1 / 4 := by
        rw [h_eq]; exact hf j_alg hj_alg
      have h_rhs : L_obj (perturbDigitTable 0 0 (1 - j_alg) (algorithm1Output L_obj C 0 0)) =
          1 / 4 := by
        rw [h_eq, hL]; simp only [Fin.isValue, perturbDigitTable_same, one_div]
        rcases (by omega : j_alg = 0 ∨ j_alg = 1) with rfl | rfl <;> norm_num
      linarith⟩

/-! ### 4. Global Optimality Under Digitwise Separability and Convexity Counterexamples -/
/-- Theorem 3 (`3.tex:195-210`): under `IsDigitwiseSeparable`, every digitwise local minimum over
`Finset.range b` is a global minimizer over `validVecDigitFinset M b n m`. -/
theorem global_min_of_isDigitwiseSeparable_of_isDigitwiseLocalMin {M b n m : ℕ}
    {L_obj : (Fin M → ℤ → ℕ) → ℝ} (h_sep : IsDigitwiseSeparable n m L_obj)
    {y_star : Fin M → ℤ → ℕ}
    (h_local : IsDigitwiseLocalMin n m L_obj (fun _ _ ↦ Finset.range b) y_star) :
    ∀ y ∈ validVecDigitFinset M b n m, L_obj y_star ≤ L_obj y := by
  rcases h_sep with ⟨c₀, φ, hL⟩; intro y hy
  rw [mem_validVecDigitFinset, isValidVecDigits_iff] at hy; rw [hL y_star, hL y]
  refine add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i hi ↦ ?_)
  linarith [h_local k i hi (y k i) (Finset.mem_range.mpr ((isValidScalarDigits_iff.mp
    (hy k)).1 i hi)), sub_perturbDigitTable_of_additive hL y_star k hi (y k i)]
private theorem abs_affine_convex_ineq {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a * x + b * y| ≤ a * |x| + b * |y| := by
  calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
    _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
/-- Counterexample for Theorem 3 (`3.tex:195-210`): coupled binary digits (`M = 1, b = 2, n = 1,
m = 0`) with convex globally `1`-Lipschitz `E(v) = |v 0 - 7/5|`. -/
theorem convex_loss_strict_local_not_global_counterexample :
    let E : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ |v 0 - 7 / 5|
    let L_obj : (Fin 1 → ℤ → ℕ) → ℝ := fun y ↦ E (vecDigitEval 1 2 1 0 y)
    let y₀ : Fin 1 → ℤ → ℕ := fun _ _ ↦ 0
    let y_tilde : Fin 1 → ℤ → ℕ := perturbDigitTable 0 1 1 y₀
    let y_opt : Fin 1 → ℤ → ℕ := perturbDigitTable 0 0 1 y₀
    ConvexOn ℝ Set.univ E ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ u v, |E u - E v| ≤ K * ‖u - v‖) ∧
      y_tilde ∈ validVecDigitFinset 1 2 1 0 ∧
      y_opt ∈ validVecDigitFinset 1 2 1 0 ∧
      y_tilde = algorithm1Output L_obj (fun _ _ ↦ Finset.range 2) 1 0 ∧
      IsStrictDigitwiseLocalMin 1 0 L_obj (fun _ _ ↦ Finset.range 2) y_tilde ∧
      L_obj y_opt = 2 / 5 ∧ L_obj y_tilde = 3 / 5 ∧ L_obj y_opt < L_obj y_tilde := by
  intro E L_obj y₀ y_tilde y_opt
  have hL : ∀ y, L_obj y = |(y 0 0 : ℝ) + 2 * (y 0 1 : ℝ) - 7 / 5| := fun y ↦ by
    dsimp [L_obj, E]; rw [vecDigitEval_apply, scalarDigitEval_two_one_zero]
  have h_val : ∀ i ∈ digitIndices 1 0, perturbDigitTable 0 i 1 y₀ ∈ validVecDigitFinset 1 2 1 0 :=
    fun i hi ↦ mem_validVecDigitFinset.mpr
      ((isValidVecDigits_zero (by decide) 1 0).perturbDigitTable 0 hi (by decide))
  have h_alg : y_tilde = algorithm1Output L_obj (fun _ _ ↦ Finset.range 2) 1 0 := by
    rw [algorithm1Output_eq_greedyScheduleSweep, show (List.range (digitDepth 1
      0)).flatMap (fun ℓ ↦ (List.finRange 1).map fun k' ↦ (k', layerOfStep 1 ℓ)) = [(0, 1),
      (0, 0)] by simp only [digitDepth_def, layerOfStep_def]; decide, greedyScheduleSweep_cons,
      greedyScheduleSweep_cons, greedyScheduleSweep_nil]; dsimp
    rw [greedyDigitStep_eq_of_unique_min L_obj 0 1 (C := Finset.range 2) (j_star := 1) (by decide)
      y₀ fun j hj _ ↦ by
        obtain rfl : j = 0 := (by simp at hj; omega); rw [hL, hL]; simp [y₀]; norm_num,
      greedyDigitStep_eq_of_unique_min L_obj 0 0 (C := Finset.range 2) (j_star := 0) (by decide)
      _ fun j hj _ ↦ by
        obtain rfl : j = 1 := (by simp at hj; omega); rw [hL, hL]; simp [y₀]; norm_num]
    ext k i; fin_cases k; by_cases hi : i = 0 <;> simp [hi, y_tilde, y₀]
  have h_loc : IsStrictDigitwiseLocalMin 1 0 L_obj (fun _ _ ↦ Finset.range 2) y_tilde := by
    intro k i hi j hj hne; fin_cases k; rw [mem_digitIndices] at hi; rw [Finset.mem_range] at hj
    dsimp only; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      [rcases (by simp [y_tilde, y₀] at hne; omega : j = 1) with rfl;
       rcases (by simp [y_tilde, y₀] at hne; omega : j = 0) with rfl] <;>
      (rw [hL, hL]; simp [y_tilde, y₀]; norm_num)
  refine ⟨⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
      simp only [E, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [show a * u 0 + b * v 0 - 7 / 5 = a * (u 0 - 7 / 5) + b * (v 0 - 7 / 5) by
        rw [show b = 1 - a by linarith]; ring]
      exact abs_affine_convex_ineq ha hb⟩,
    ⟨1, zero_le_one, fun u v ↦ by
      dsimp [E]; rw [one_mul, norm_fin1_eq, PiLp.sub_apply]
      calc abs (|u 0 - 7 / 5| - |v 0 - 7 / 5|) ≤ |(u 0 - 7 / 5) - (v 0 - 7 / 5)| :=
          abs_abs_sub_abs_le_abs_sub _ _
        _ = |u 0 - v 0| := by ring_nf⟩,
    h_val 1 (by rw [mem_digitIndices]; omega), h_val 0 (zero_mem_digitIndices 1 0),
    h_alg, h_loc, by simp [hL, y_opt, y₀]; norm_num,
    by simp [hL, y_tilde, y₀]; norm_num, by simp [hL, y_opt, y_tilde, y₀]; norm_num⟩
/-- Single-digit-per-component coupled convex globally Lipschitz counterexample (`M = 2, n = 0,
m = 0, b = 2`) for Theorem 3: `E(v) = 4 |v 0 - v 1| + |v 0 + v 1 - 2|` has `(0, 0)` as the
`algorithm1Output` strict local minimum. -/
theorem coupled_convex_single_digit_strict_local_not_global_counterexample :
    let E : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ 4 * |v 0 - v 1| + |v 0 + v 1 - 2|
    let L_obj : (Fin 2 → ℤ → ℕ) → ℝ := fun y ↦ E (vecDigitEval 2 2 0 0 y)
    let y_tilde : Fin 2 → ℤ → ℕ := fun _ _ ↦ 0
    let y_opt : Fin 2 → ℤ → ℕ := fun _ i ↦ if i = 0 then 1 else 0
    ConvexOn ℝ Set.univ E ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ u v, |E u - E v| ≤ K * ‖u - v‖) ∧
      y_tilde ∈ validVecDigitFinset 2 2 0 0 ∧
      y_opt ∈ validVecDigitFinset 2 2 0 0 ∧
      y_tilde = algorithm1Output L_obj (fun _ _ ↦ Finset.range 2) 0 0 ∧
      IsStrictDigitwiseLocalMin 0 0 L_obj (fun _ _ ↦ Finset.range 2) y_tilde ∧
      L_obj y_opt = 0 ∧ L_obj y_tilde = 2 ∧ L_obj y_opt < L_obj y_tilde := by
  intro E L_obj y_tilde y_opt
  have hL (y) : L_obj y = 4 * |(y 0 0 : ℝ) - (y 1 0 : ℝ)| +
      |(y 0 0 : ℝ) + (y 1 0 : ℝ) - 2| := by
    dsimp [L_obj, E]; simp only [vecDigitEval_apply, scalarDigitEval_two_zero_zero]
  have h_alg : y_tilde = algorithm1Output L_obj (fun _ _ ↦ Finset.range 2) 0 0 := by
    rw [algorithm1Output_eq_greedyScheduleSweep, show (List.range (digitDepth 0
      0)).flatMap (fun ℓ ↦ (List.finRange 2).map fun k' ↦ (k', layerOfStep 0 ℓ)) = [(0, 0),
      (1, 0)] by simp only [digitDepth_def, layerOfStep_def]; decide, greedyScheduleSweep_cons,
      greedyScheduleSweep_cons, greedyScheduleSweep_nil]; dsimp
    rw [greedyDigitStep_eq_of_unique_min L_obj 0 0 (C := Finset.range 2) (j_star := 0) (by decide)
      y_tilde fun j hj _ ↦ by
        obtain rfl : j = 1 := (by simp at hj; omega); rw [hL, hL]; simp [y_tilde]; norm_num,
      greedyDigitStep_eq_of_unique_min L_obj 1 0 (C := Finset.range 2) (j_star := 0) (by decide)
      _ fun j hj _ ↦ by
        obtain rfl : j = 1 := (by simp at hj; omega); rw [hL, hL]; simp [y_tilde]; norm_num]
    ext k i; fin_cases k <;> by_cases hi : i = 0 <;> simp [hi, y_tilde]
  refine ⟨⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
      simp only [E, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h1 := abs_affine_convex_ineq (x := u 0 - u 1) (y := v 0 - v 1) ha hb
      have h2 := abs_affine_convex_ineq (x := u 0 + u 1 - 2) (y := v 0 + v 1 - 2) ha hb
      rw [show a * (u 0 - u 1) + b * (v 0 - v 1) = (a * u 0 + b * v 0) - (a * u 1 + b * v 1)
        by ring] at h1
      rw [show a * (u 0 + u 1 - 2) + b * (v 0 + v 1 - 2) = (a * u 0 + b * v 0) +
        (a * u 1 + b * v 1) - 2 by rw [show b = 1 - a by linarith]; ring] at h2; linarith⟩,
    ⟨10, by norm_num, fun u v ↦ by
      have h0 : |u 0 - v 0| ≤ ‖u - v‖ := by
        simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (u - v) 0
      have h1 : |u 1 - v 1| ≤ ‖u - v‖ := by
        simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (u - v) 1
      have h_d1 : abs (|u 0 - u 1| - |v 0 - v 1|) ≤ |u 0 - v 0| + |u 1 - v 1| := by
        calc abs (|u 0 - u 1| - |v 0 - v 1|) ≤ |(u 0 - u 1) - (v 0 - v 1)| :=
            abs_abs_sub_abs_le_abs_sub _ _
          _ = |(u 0 - v 0) - (u 1 - v 1)| := by ring_nf
          _ ≤ |u 0 - v 0| + |u 1 - v 1| := abs_sub _ _
      have h_d2 : abs (|u 0 + u 1 - 2| - |v 0 + v 1 - 2|) ≤ |u 0 - v 0| + |u 1 - v 1| := by
        calc abs (|u 0 + u 1 - 2| - |v 0 + v 1 - 2|) ≤ |(u 0 + u 1 - 2) - (v 0 + v 1 - 2)| :=
            abs_abs_sub_abs_le_abs_sub _ _
          _ = |(u 0 - v 0) + (u 1 - v 1)| := by ring_nf
          _ ≤ |u 0 - v 0| + |u 1 - v 1| := abs_add_le _ _
      calc |E u - E v| = |4 * (|u 0 - u 1| - |v 0 - v 1|) +
            (|u 0 + u 1 - 2| - |v 0 + v 1 - 2|)| := by dsimp [E]; ring_nf
        _ ≤ |4 * (|u 0 - u 1| - |v 0 - v 1|)| + abs (|u 0 + u 1 - 2| - |v 0 + v 1 - 2|) :=
            abs_add_le _ _
        _ = 4 * abs (|u 0 - u 1| - |v 0 - v 1|) + abs (|u 0 + u 1 - 2| - |v 0 + v 1 - 2|) := by
            rw [abs_mul, abs_of_nonneg (by norm_num)]
        _ ≤ 10 * ‖u - v‖ := by linarith⟩,
    mem_validVecDigitFinset.mpr (isValidVecDigits_zero (by decide) 0 0),
    by rw [mem_validVecDigitFinset, isValidVecDigits_iff]; intro _
       rw [isValidScalarDigits_iff]; exact ⟨fun _ _ ↦ by dsimp [y_opt]; split_ifs <;> decide,
         fun i hi ↦ by simp [y_opt, show i ≠ 0 by rw [mem_digitIndices] at hi; omega]⟩,
    h_alg,
    fun k i hi j hj hj_ne ↦ by
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := ⟨by rw [mem_digitIndices] at hi; omega,
        by rw [Finset.mem_range] at hj; simp [y_tilde] at hj_ne; omega⟩
      fin_cases k <;> simp [hL, y_tilde] <;> norm_num,
    by simp [hL, y_opt]; norm_num, by simp [hL, y_tilde],
    by simp [hL, y_opt, y_tilde]; norm_num⟩
end Papers.arxiv_2507_00065
