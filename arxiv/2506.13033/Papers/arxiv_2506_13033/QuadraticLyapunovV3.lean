module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao V. Cavalcanti, Laurent Lessard, Ashia
   C. Wilson, "Adaptive Acceleration Without Strong Convexity Priors Or Restarts",
   arXiv:2506.13033v3, https://arxiv.org/abs/2506.13033v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13033.QuadraticAcceleration

import Mathlib.Tactic.FinCases

/-!
# Discrete Mode Lyapunov Bounds for `1 / 4 ≤ r`

Extension of discrete mode Lyapunov bounds from `Papers.arxiv_2506_13033.QuadraticAcceleration`
to `1 / 4 ≤ r ≤ 1` (`arXiv:2506.13033v3`, `appendices/app_local_acceleration.tex`,
lines 1608–1835) under standard Lean axioms:

- `modeLyapVal_properties_of_quarter_le`, `modeState_lyap_const_seg_of_quarter_le`, and
  `modeState_lyap_at_most_one_switch_of_quarter_le`: discrete Lyapunov bounds for `1 / 4 ≤ r`.
- `nagSpectralRadius_le_quadSigma_rate_of_one_lt` and `quadratic_local_acceleration_final_regime`:
  unified spectral-radius bound and final-regime contraction for arbitrary `\gamma > 1`.
-/

namespace Papers.arxiv_2506_13033

open Set
open scoped Matrix

public section

/-! ### Discrete Mode Lyapunov Form for `1 / 4 ≤ r` -/

private lemma modeNormSq_companionMat_pow_le_r_of_quarter_le {LBar s ℓ r : ℝ}
    (hr_lo : nagSpectralRadius LBar s ℓ ≤ r) (hr_quarter : 1 / 4 ≤ r) (hr_one : r ≤ 1)
    (k : ℕ) (v : Fin 2 → ℝ) :
    modeNormSq ((companionMat LBar s ℓ ^ k) *ᵥ v) ≤
      82 * (k + 1 : ℝ) ^ 2 * r ^ (2 * k) * modeNormSq v := by
  have hr0 : 0 ≤ r := by linarith
  set G := companionMat LBar s ℓ
  set ζ := nagEigPlus LBar s ℓ; set ξ := nagEigMinus LBar s ℓ
  have hζ_r : ‖ζ‖ ≤ r := (norm_nagEigPlus_le_nagSpectralRadius LBar s ℓ).trans hr_lo
  have hξ_r : ‖ξ‖ ≤ r := (norm_nagEigMinus_le_nagSpectralRadius LBar s ℓ).trans hr_lo
  set u : ℕ → ℂ := fun n ↦ (((G ^ n) *ᵥ v) 0 : ℂ)
  have hu_one : ∀ n : ℕ, (((G ^ n) *ᵥ v) 1 : ℂ) = u (n + 1) := fun n ↦ by
    dsimp [u]
    rw [pow_succ' G n, ← Matrix.mulVec_mulVec, companionMat_mulVec_zero]
  have hu_rec : ∀ n : ℕ, u (n + 2) = (ζ + ξ) * u (n + 1) - (ζ * ξ) * u n := fun n ↦ by
    have hsum := nagEigPlus_add_nagEigMinus LBar s ℓ
    have hprod := nagEigPlus_mul_nagEigMinus LBar s ℓ
    rw [trace_companionMat] at hsum; rw [det_companionMat] at hprod
    rw [← hu_one (n + 1), pow_succ' G n, ← Matrix.mulVec_mulVec, companionMat_mulVec_one,
      show -nagFreeMomentum LBar s * (1 - ℓ / LBar) * ((G ^ n *ᵥ v) 0) +
          (1 + nagFreeMomentum LBar s) * (1 - ℓ / LBar) * ((G ^ n *ᵥ v) 1) =
        (1 + nagFreeMomentum LBar s) * (1 - ℓ / LBar) * ((G ^ n *ᵥ v) 1) -
          (nagFreeMomentum LBar s * (1 - ℓ / LBar)) * ((G ^ n *ᵥ v) 0) by ring,
      Complex.ofReal_sub,
      Complex.ofReal_mul ((1 + nagFreeMomentum LBar s) * (1 - ℓ / LBar)),
      Complex.ofReal_mul (nagFreeMomentum LBar s * (1 - ℓ / LBar)),
      ← hsum, ← hprod, hu_one n]
  set S := |v 0| + |v 1|
  have hS_nn : 0 ≤ S := by positivity
  set w : ℕ → ℂ := fun n ↦ u (n + 1) - ζ * u n
  have hw_step : ∀ n : ℕ, w (n + 1) = ξ * w n := fun n ↦ by
    dsimp [w]; rw [hu_rec n]; ring
  have hw_bd : ∀ n : ℕ, ‖w n‖ ≤ r ^ n * S := fun n ↦ by
    induction n with
    | zero =>
      have hu0 : u 0 = (v 0 : ℂ) := by simp [u]
      have hu1 : u 1 = (v 1 : ℂ) := by rw [← hu_one 0]; simp
      dsimp [w]; rw [hu0, hu1, pow_zero, one_mul]
      have ht := norm_sub_le (v 1 : ℂ) (ζ * (v 0 : ℂ))
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at ht
      have hζ1 : ‖ζ‖ ≤ 1 := hζ_r.trans hr_one
      dsimp [S]; linarith [mul_le_mul_of_nonneg_right hζ1 (abs_nonneg (v 0))]
    | succ n ih =>
      rw [hw_step n, norm_mul, pow_succ' r n, mul_assoc]
      exact mul_le_mul hξ_r ih (norm_nonneg _) hr0
  have hu_bd : ∀ n : ℕ, ‖u n‖ ≤ (4 * (n : ℝ) + 1) * r ^ n * S := fun n ↦ by
    induction n with
    | zero =>
      have hu0 : u 0 = (v 0 : ℂ) := by simp [u]
      rw [hu0, Complex.norm_real, Real.norm_eq_abs, Nat.cast_zero, mul_zero, zero_add, one_mul,
        pow_zero, one_mul]
      dsimp [S]; linarith [abs_nonneg (v 1)]
    | succ n ih =>
      have hid : u (n + 1) = ζ * u n + w n := by dsimp [w]; ring
      have htri : ‖u (n + 1)‖ ≤ ‖ζ‖ * ‖u n‖ + ‖w n‖ := by
        rw [hid]; exact (norm_add_le _ _).trans_eq (by rw [norm_mul])
      have h1 : ‖ζ‖ * ‖u n‖ ≤ (4 * (n : ℝ) + 1) * r ^ (n + 1) * S := by
        calc
          ‖ζ‖ * ‖u n‖ ≤ r * ((4 * (n : ℝ) + 1) * r ^ n * S) :=
            mul_le_mul hζ_r ih (norm_nonneg _) hr0
          _ = (4 * (n : ℝ) + 1) * r ^ (n + 1) * S := by rw [pow_succ' r n]; ring
      have h2 : r ^ n * S ≤ 4 * r ^ (n + 1) * S := by
        rw [pow_succ' r n]
        have : 1 * (r ^ n * S) ≤ (4 * r) * (r ^ n * S) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (pow_nonneg hr0 n) hS_nn)
        linarith
      push_cast; linarith [hw_bd n]
  have hnorm_eq : modeNormSq ((G ^ k) *ᵥ v) = ‖u k‖ ^ 2 + ‖u (k + 1)‖ ^ 2 := by
    rw [modeNormSq_apply]
    have h0 : ‖u k‖ ^ 2 = ((G ^ k) *ᵥ v) 0 ^ 2 := by
      dsimp [u]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h1 : ‖u (k + 1)‖ ^ 2 = ((G ^ k) *ᵥ v) 1 ^ 2 := by
      rw [← hu_one k, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    linarith
  have huk_le : ‖u k‖ ≤ 4 * (k + 1 : ℝ) * r ^ k * S :=
    (hu_bd k).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr0 k)) hS_nn)
  have huk1_le : ‖u (k + 1)‖ ≤ 5 * (k + 1 : ℝ) * r ^ k * S := by
    have hb := hu_bd (k + 1)
    have hr_pow_le : r ^ (k + 1) ≤ r ^ k := pow_le_pow_of_le_one hr0 hr_one (Nat.le_succ k)
    push_cast at hb
    calc
      ‖u (k + 1)‖ ≤ (4 * ((k : ℝ) + 1) + 1) * r ^ (k + 1) * S := hb
      _ ≤ (5 * ((k : ℝ) + 1)) * r ^ k * S :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (by linarith) hr_pow_le (pow_nonneg hr0 _) (by positivity)) hS_nn
  have hS_sq : S ^ 2 ≤ 2 * modeNormSq v := by
    dsimp [S]; rw [modeNormSq_apply]
    nlinarith [sq_abs (v 0), sq_abs (v 1), sq_nonneg (|v 0| - |v 1|)]
  rw [hnorm_eq]
  have hsum_u : ‖u k‖ ^ 2 + ‖u (k + 1)‖ ^ 2 ≤
      41 * (k + 1 : ℝ) ^ 2 * r ^ (2 * k) * S ^ 2 := by
    have hk_sq := pow_le_pow_left₀ (norm_nonneg _) huk_le 2
    have hk1_sq := pow_le_pow_left₀ (norm_nonneg _) huk1_le 2
    have hpow2 : (r ^ k) ^ 2 = r ^ (2 * k) := by rw [← pow_mul, mul_comm]
    linarith [show (4 * (k + 1 : ℝ) * r ^ k * S) ^ 2 + (5 * (k + 1 : ℝ) * r ^ k * S) ^ 2 =
      41 * (k + 1 : ℝ) ^ 2 * (r ^ k) ^ 2 * S ^ 2 by ring,
      show 41 * (k + 1 : ℝ) ^ 2 * (r ^ k) ^ 2 * S ^ 2 =
        41 * (k + 1 : ℝ) ^ 2 * r ^ (2 * k) * S ^ 2 by rw [hpow2]]
  exact hsum_u.trans ((mul_le_mul_of_nonneg_left hS_sq (by positivity)).trans_eq (by ring))

private lemma hasSum_succ_sq_geom_v3 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    HasSum (fun k : ℕ ↦ (k + 1 : ℝ) ^ 2 * α ^ k) ((1 + α) / (1 - α) ^ 3) := by
  have hshift := (hasSum_nat_add_iff' 1).mpr (hasSum_sq_mul_geometric_of_norm_lt_one (𝕜 := ℝ)
    (by rw [Real.norm_of_nonneg hα0.le]; exact hα1))
  simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul, sub_zero, Nat.cast_add, Nat.cast_one] at hshift
  have hmul := hshift.mul_left α⁻¹
  rw [show α⁻¹ * (α * (1 + α) / (1 - α) ^ 3) = (1 + α) / (1 - α) ^ 3 by field_simp] at hmul
  refine hmul.congr_fun fun k ↦ ?_; rw [pow_succ']; field_simp; ring

/-- Complete coercivity, upper-bound (`1312 / \delta^3`), one-step contraction, and norm-triangle
properties of `modeLyapVal` for `1 / 4 ≤ r ≤ 1`. -/
theorem modeLyapVal_properties_of_quarter_le {LBar s ℓ r δ : ℝ}
    (hr_lo : nagSpectralRadius LBar s ℓ ≤ r) (hr_quarter : 1 / 4 ≤ r) (hr_one : r ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (∀ v : Fin 2 → ℝ, modeNormSq v ≤ modeLyapVal LBar s ℓ r δ v) ∧
      (∀ v : Fin 2 → ℝ, modeLyapVal LBar s ℓ r δ v ≤ (1312 / δ ^ 3) * modeNormSq v) ∧
      (∀ v : Fin 2 → ℝ,
        modeLyapVal LBar s ℓ r δ (companionMat LBar s ℓ *ᵥ v) =
          ((1 + δ) * r) ^ 2 * (modeLyapVal LBar s ℓ r δ v - modeNormSq v)) ∧
      (∀ v : Fin 2 → ℝ,
        modeLyapVal LBar s ℓ r δ (companionMat LBar s ℓ *ᵥ v) ≤
          ((1 + δ) * r) ^ 2 * modeLyapVal LBar s ℓ r δ v) ∧
      (∀ u w : Fin 2 → ℝ,
        Real.sqrt (modeLyapVal LBar s ℓ r δ (u + w)) ≤
          Real.sqrt (modeLyapVal LBar s ℓ r δ u) + Real.sqrt (modeLyapVal LBar s ℓ r δ w)) := by
  have hr0 : 0 < r := by linarith
  have h1δ : 1 < 1 + δ := by linarith
  set ν := (1 + δ) * r
  have hν0 : 0 < ν := mul_pos (zero_lt_one.trans h1δ) hr0
  set q := (1 + δ)⁻¹; set α := q ^ 2
  have hq0 : 0 < q := inv_pos.mpr (zero_lt_one.trans h1δ)
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ h1δ
  have hα0 : 0 < α := sq_pos_of_pos hq0
  have hα1 : α < 1 := by dsimp [α]; nlinarith
  set G := companionMat LBar s ℓ
  have hterm_le : ∀ (k : ℕ) (v : Fin 2 → ℝ),
      (ν ^ 2)⁻¹ ^ k * modeNormSq ((G ^ k) *ᵥ v) ≤
        82 * ((k + 1 : ℝ) ^ 2 * α ^ k) * modeNormSq v := fun k v ↦ by
    have h1 := modeNormSq_companionMat_pow_le_r_of_quarter_le hr_lo hr_quarter hr_one k v
    have hcoeff : (ν ^ 2)⁻¹ ^ k * r ^ (2 * k) = α ^ k := by
      rw [pow_mul r 2 k, ← mul_pow]
      congr 1
      dsimp [ν, α, q]
      field_simp [hr0.ne', (zero_lt_one.trans h1δ).ne']
    calc
      (ν ^ 2)⁻¹ ^ k * modeNormSq ((G ^ k) *ᵥ v) ≤
          (ν ^ 2)⁻¹ ^ k * (82 * (k + 1 : ℝ) ^ 2 * r ^ (2 * k) * modeNormSq v) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 82 * (k + 1 : ℝ) ^ 2 * ((ν ^ 2)⁻¹ ^ k * r ^ (2 * k)) * modeNormSq v := by ring
      _ = 82 * ((k + 1 : ℝ) ^ 2 * α ^ k) * modeNormSq v := by rw [hcoeff]; ring
  have hsum_maj : ∀ v : Fin 2 → ℝ,
      HasSum (fun k : ℕ ↦ 82 * ((k + 1 : ℝ) ^ 2 * α ^ k) * modeNormSq v)
        (82 * ((1 + α) / (1 - α) ^ 3) * modeNormSq v) := fun v ↦ by
    simpa [mul_assoc] using ((hasSum_succ_sq_geom_v3 hα0 hα1).mul_left 82).mul_right (modeNormSq v)
  have hsummable : ∀ v : Fin 2 → ℝ,
      Summable (fun k : ℕ ↦ (ν ^ 2)⁻¹ ^ k * modeNormSq ((G ^ k) *ᵥ v)) := fun v ↦
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr (sq_nonneg ν)) _) (modeNormSq_nonneg _))
      (fun k ↦ hterm_le k v) (hsum_maj v).summable
  have hlb : ∀ v : Fin 2 → ℝ, modeNormSq v ≤ modeLyapVal LBar s ℓ r δ v := fun v ↦ by
    rw [modeLyapVal_def, (hsummable v).tsum_eq_zero_add]
    simp only [pow_zero, one_mul, Matrix.one_mulVec]
    have hnn : 0 ≤ ∑' b : ℕ, (ν ^ 2)⁻¹ ^ (b + 1) * modeNormSq ((G ^ (b + 1)) *ᵥ v) :=
      tsum_nonneg fun b ↦
        mul_nonneg (pow_nonneg (inv_nonneg.mpr (sq_nonneg ν)) _) (modeNormSq_nonneg _)
    linarith
  have hub : ∀ v : Fin 2 → ℝ, modeLyapVal LBar s ℓ r δ v ≤ (1312 / δ ^ 3) * modeNormSq v :=
    fun v ↦ by
      have hts := Summable.tsum_le_tsum (fun k ↦ hterm_le k v) (hsummable v)
        (hsum_maj v).summable
      rw [(hsum_maj v).tsum_eq] at hts
      have h1mα : δ / 2 ≤ 1 - α := by
        have h1δ_pos : 0 < (1 + δ) ^ 2 := sq_pos_of_pos (zero_lt_one.trans h1δ)
        have heq : 1 - α = (2 * δ + δ ^ 2) / (1 + δ) ^ 2 := by
          dsimp [α, q]; rw [inv_pow]; field_simp [(zero_lt_one.trans h1δ).ne']; ring
        rw [heq, div_le_div_iff₀ zero_lt_two h1δ_pos]
        nlinarith
      have hcoef : 82 * ((1 + α) / (1 - α) ^ 3) ≤ 1312 / δ ^ 3 := by
        have hnum : 1 + α ≤ 2 := by linarith
        have hden : (δ / 2) ^ 3 ≤ (1 - α) ^ 3 := pow_le_pow_left₀ (by positivity) h1mα 3
        calc
          82 * ((1 + α) / (1 - α) ^ 3) ≤ 82 * (2 / (δ / 2) ^ 3) :=
            mul_le_mul_of_nonneg_left
              (div_le_div₀ zero_le_two hnum (pow_pos (half_pos hδ0) 3) hden) (by norm_num)
          _ = 1312 / δ ^ 3 := by ring
      exact (modeLyapVal_def LBar s ℓ r δ v ▸ hts).trans
        (mul_le_mul_of_nonneg_right hcoef (modeNormSq_nonneg v))
  have hident : ∀ v : Fin 2 → ℝ,
      modeLyapVal LBar s ℓ r δ (G *ᵥ v) =
        ν ^ 2 * (modeLyapVal LBar s ℓ r δ v - modeNormSq v) := fun v ↦ by
    rw [modeLyapVal_def, modeLyapVal_def, (hsummable v).tsum_eq_zero_add]
    simp only [pow_zero, one_mul, Matrix.one_mulVec, add_sub_cancel_left]
    have hν2_ne : ν ^ 2 ≠ 0 := (sq_pos_of_pos hν0).ne'
    rw [show (fun k : ℕ ↦ (ν ^ 2)⁻¹ ^ k * modeNormSq ((G ^ k) *ᵥ (G *ᵥ v))) =
        fun k : ℕ ↦ ν ^ 2 * ((ν ^ 2)⁻¹ ^ (k + 1) * modeNormSq ((G ^ (k + 1)) *ᵥ v)) by
      ext k
      rw [Matrix.mulVec_mulVec, ← pow_succ, pow_succ' ((ν ^ 2)⁻¹) k, ← mul_assoc, ← mul_assoc]
      congr 1; rw [mul_inv_cancel₀ hν2_ne, one_mul], tsum_mul_left]
  have htri : ∀ u w : Fin 2 → ℝ,
      Real.sqrt (modeLyapVal LBar s ℓ r δ (u + w)) ≤
        Real.sqrt (modeLyapVal LBar s ℓ r δ u) + Real.sqrt (modeLyapVal LBar s ℓ r δ w) := by
    intro u w
    set A := Real.sqrt (modeLyapVal LBar s ℓ r δ u)
    set B := Real.sqrt (modeLyapVal LBar s ℓ r δ w)
    have hVu_nn := (modeNormSq_nonneg u).trans (hlb u)
    have hVw_nn := (modeNormSq_nonneg w).trans (hlb w)
    by_cases hA0 : A = 0
    · have hVu0 : modeLyapVal LBar s ℓ r δ u = 0 := by
        have := congr_arg (· ^ 2) hA0; simpa [A, Real.sq_sqrt hVu_nn] using this
      have hnu0 : u 0 ^ 2 + u 1 ^ 2 ≤ 0 := by
        rw [← modeNormSq_apply]; linarith [hlb u]
      have hu_zero : u = 0 := by
        ext j; fin_cases j <;> simp <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
      rw [hu_zero, zero_add, hA0, zero_add]
    · by_cases hB0 : B = 0
      · have hVw0 : modeLyapVal LBar s ℓ r δ w = 0 := by
          have := congr_arg (· ^ 2) hB0; simpa [B, Real.sq_sqrt hVw_nn] using this
        have hnw0 : w 0 ^ 2 + w 1 ^ 2 ≤ 0 := by
          rw [← modeNormSq_apply]; linarith [hlb w]
        have hw_zero : w = 0 := by
          ext j; fin_cases j <;> simp <;> nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
        rw [hw_zero, add_zero, hB0, add_zero]
      · have hA_pos : 0 < A := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hA0)
        have hB_pos : 0 < B := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hB0)
        have hpt : ∀ k : ℕ,
            A * B * ((ν ^ 2)⁻¹ ^ k * modeNormSq ((G ^ k) *ᵥ (u + w))) ≤
              B * (A + B) * ((ν ^ 2)⁻¹ ^ k * modeNormSq ((G ^ k) *ᵥ u)) +
                A * (A + B) * ((ν ^ 2)⁻¹ ^ k * modeNormSq ((G ^ k) *ᵥ w)) := fun k ↦ by
          rw [Matrix.mulVec_add]
          set ak := (G ^ k) *ᵥ u; set bk := (G ^ k) *ᵥ w
          have hvec : A * B * modeNormSq (ak + bk) ≤
              B * (A + B) * modeNormSq ak + A * (A + B) * modeNormSq bk := by
            simp only [modeNormSq_apply, Pi.add_apply]
            nlinarith [sq_nonneg (B * ak 0 - A * bk 0), sq_nonneg (B * ak 1 - A * bk 1)]
          have hc_nn : 0 ≤ (ν ^ 2)⁻¹ ^ k := pow_nonneg (inv_nonneg.mpr (sq_nonneg ν)) k
          have hm := mul_le_mul_of_nonneg_left hvec hc_nn
          linarith [show (ν ^ 2)⁻¹ ^ k * (A * B * modeNormSq (ak + bk)) =
              A * B * ((ν ^ 2)⁻¹ ^ k * modeNormSq (ak + bk)) by ring,
            show (ν ^ 2)⁻¹ ^ k * (B * (A + B) * modeNormSq ak + A * (A + B) * modeNormSq bk) =
              B * (A + B) * ((ν ^ 2)⁻¹ ^ k * modeNormSq ak) +
                A * (A + B) * ((ν ^ 2)⁻¹ ^ k * modeNormSq bk) by ring]
        have hsum_rhs := ((hsummable u).mul_left (B * (A + B))).add
          ((hsummable w).mul_left (A * (A + B)))
        have hrhs_eq : (∑' k : ℕ, (B * (A + B) * ((ν ^ 2)⁻¹ ^ k * modeNormSq ((G ^ k) *ᵥ u)) +
              A * (A + B) * ((ν ^ 2)⁻¹ ^ k * modeNormSq ((G ^ k) *ᵥ w)))) =
            A * B * (A + B) ^ 2 := by
          have hs1 := (hsummable u).hasSum.mul_left (B * (A + B))
          have hs2 := (hsummable w).hasSum.mul_left (A * (A + B))
          rw [(hs1.add hs2).tsum_eq, ← modeLyapVal_def, ← modeLyapVal_def,
            show modeLyapVal LBar s ℓ r δ u = A ^ 2 from (Real.sq_sqrt hVu_nn).symm,
            show modeLyapVal LBar s ℓ r δ w = B ^ 2 from (Real.sq_sqrt hVw_nn).symm]
          ring
        have hts_le2 := Summable.tsum_le_tsum hpt ((hsummable (u + w)).mul_left (A * B)) hsum_rhs
        rw [tsum_mul_left, hrhs_eq, ← modeLyapVal_def] at hts_le2
        have hv_le : modeLyapVal LBar s ℓ r δ (u + w) ≤ (A + B) ^ 2 :=
          le_of_mul_le_mul_left hts_le2 (mul_pos hA_pos hB_pos)
        exact (Real.sqrt_le_sqrt hv_le).trans_eq (Real.sqrt_sq (by positivity))
  exact ⟨hlb, hub, hident,
    fun v ↦ by rw [hident v]; nlinarith [modeNormSq_nonneg v, sq_pos_of_pos hν0], htri⟩

/-- Public single-constant-segment Lyapunov contraction for `1 / 4 ≤ r ≤ 1`. -/
theorem modeState_lyap_const_seg_of_quarter_le {d : ℕ} {LBar ℓ r δ : ℝ}
    {fBasis : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ} {i : Fin d}
    (hr_quarter : 1 / 4 ≤ r) (hr_one : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {p q : ℕ} (hpq : p ≤ q)
    (hstep : ∀ k ∈ Finset.Ico p q,
      modeState fBasis xStar x i (k + 1) =
        companionMat LBar (mEst k) ℓ *ᵥ modeState fBasis xStar x i k)
    (hconst : ∀ k ∈ Finset.Ico p q, mEst k = mEst p)
    (hρ : p < q → nagSpectralRadius LBar (mEst p) ℓ ≤ r) :
    modeNormSq (modeState fBasis xStar x i q) ≤
      (1312 / δ ^ 3) * (((1 + δ) * r) ^ 2) ^ (q - p) *
        modeNormSq (modeState fBasis xStar x i p) := by
  have hcoef_ge1 : 1 ≤ 1312 / δ ^ 3 := by
    rw [one_le_div (pow_pos hδ0 3)]
    have : δ ^ 3 ≤ 1 := pow_le_one₀ hδ0.le hδ1
    linarith
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · simp only [Nat.sub_self, pow_zero, mul_one]
    exact le_mul_of_one_le_left (modeNormSq_nonneg _) hcoef_ge1
  · obtain ⟨hlb, hub, _, hcontr, _⟩ :=
      modeLyapVal_properties_of_quarter_le (hρ hlt) hr_quarter hr_one hδ0 hδ1
    set V := modeLyapVal LBar (mEst p) ℓ r δ
    have hiter : ∀ n : ℕ, p + n ≤ q →
        V (modeState fBasis xStar x i (p + n)) ≤
          (((1 + δ) * r) ^ 2) ^ n * V (modeState fBasis xStar x i p) := by
      intro n; induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hpn1
        have hk_mem : p + n ∈ Finset.Ico p q := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        rw [Nat.add_succ, hstep (p + n) hk_mem, hconst (p + n) hk_mem, pow_succ']
        exact (hcontr _).trans
          (mul_le_mul_of_nonneg_left (ih (by omega)) (sq_nonneg _)) |>.trans_eq (by ring)
    have hVq := hiter (q - p) (by omega)
    rw [Nat.add_sub_of_le hpq] at hVq
    calc
      modeNormSq (modeState fBasis xStar x i q) ≤ V (modeState fBasis xStar x i q) := hlb _
      _ ≤ (((1 + δ) * r) ^ 2) ^ (q - p) * V (modeState fBasis xStar x i p) := hVq
      _ ≤ (((1 + δ) * r) ^ 2) ^ (q - p) * ((1312 / δ ^ 3) *
            modeNormSq (modeState fBasis xStar x i p)) :=
          mul_le_mul_of_nonneg_left (hub _) (pow_nonneg (sq_nonneg _) _)
      _ = (1312 / δ ^ 3) * (((1 + δ) * r) ^ 2) ^ (q - p) *
            modeNormSq (modeState fBasis xStar x i p) := by ring

/-- At-most-one-switch Lyapunov contraction on `[a, b]` for `1 / 4 ≤ r ≤ 1`. -/
theorem modeState_lyap_at_most_one_switch_of_quarter_le {d : ℕ} {LBar ℓ r δ : ℝ}
    {fBasis : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ} {i : Fin d}
    (hant : Antitone mEst)
    (hr_quarter : 1 / 4 ≤ r) (hr_one : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {a b : ℕ} (hab : a ≤ b)
    (hstep : ∀ k ∈ Finset.Ico a b,
      modeState fBasis xStar x i (k + 1) =
        companionMat LBar (mEst k) ℓ *ᵥ modeState fBasis xStar x i k)
    (hρ : ∀ k ∈ Finset.Ico a b, nagSpectralRadius LBar (mEst k) ℓ ≤ r)
    (hone_sw : ∀ k₁ k₂ : ℕ, a ≤ k₁ → k₁ < k₂ →
      mEst (k₁ + 1) < mEst k₁ → ¬ (mEst (k₂ + 1) < mEst k₂)) :
    modeNormSq (modeState fBasis xStar x i b) ≤
      (1312 / δ ^ 3) ^ 2 * (((1 + δ) * r) ^ 2) ^ (b - a) *
        modeNormSq (modeState fBasis xStar x i a) := by
  classical
  have hcoef_ge1 : 1 ≤ 1312 / δ ^ 3 := by
    rw [one_le_div (pow_pos hδ0 3)]
    have : δ ^ 3 ≤ 1 := pow_le_one₀ hδ0.le hδ1
    linarith
  have hno_sw_const : ∀ p q : ℕ, p ≤ q →
      (∀ k ∈ Finset.Ico p q, k + 1 < q → ¬ (mEst (k + 1) < mEst k)) →
      ∀ k ∈ Finset.Ico p q, mEst k = mEst p := by
    intro p q _ hno
    have haux : ∀ k, p ≤ k → k < q → mEst k = mEst p := by
      intro k hpk; induction k, hpk using Nat.le_induction with
      | base => intro _; rfl
      | succ k hpk ih =>
        intro hk1
        have hnot := hno k (Finset.mem_Ico.mpr ⟨hpk, by omega⟩) hk1
        exact (le_antisymm (hant (Nat.le_succ k)) (not_lt.mp hnot)).trans (ih (by omega))
    exact fun k hk ↦ haux k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
  set Sw := (Finset.Ico a b).filter (fun k ↦ k + 1 < b ∧ mEst (k + 1) < mEst k)
  by_cases hSw : Sw.Nonempty
  · set s := Sw.min' hSw
    have hs_mem : s ∈ Sw := Finset.min'_mem Sw hSw
    obtain ⟨h1_mem, hs1_lt_b, hs_drop⟩ := Finset.mem_filter.mp hs_mem
    have hs_ico := Finset.mem_Ico.mp h1_mem
    have hconst1 : ∀ k ∈ Finset.Ico a (s + 1), mEst k = mEst a := by
      refine hno_sw_const a (s + 1) (by omega) fun k hk hk1 hlt ↦ ?_
      have hk_in : k ∈ Sw := Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1, by omega⟩, ⟨by omega, hlt⟩⟩
      have := Finset.min'_le Sw k hk_in; omega
    have hconst2 : ∀ k ∈ Finset.Ico (s + 1) b, mEst k = mEst (s + 1) := by
      refine hno_sw_const (s + 1) b (by omega) fun k hk _ hlt ↦ ?_
      have hk_lo := (Finset.mem_Ico.mp hk).1
      exact hone_sw s k hs_ico.1 (by omega) hs_drop hlt
    have hseg1 := modeState_lyap_const_seg_of_quarter_le hr_quarter hr_one hδ0 hδ1
      (by omega : a ≤ s + 1)
      (fun k hk ↦ hstep k (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1,
        by have := (Finset.mem_Ico.mp hk).2; omega⟩))
      hconst1 (fun _ ↦ hρ a (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))
    have hseg2 := modeState_lyap_const_seg_of_quarter_le hr_quarter hr_one hδ0 hδ1
      (by omega : s + 1 ≤ b)
      (fun k hk ↦ hstep k (Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hk).1; omega,
        (Finset.mem_Ico.mp hk).2⟩))
      hconst2 (fun _ ↦ hρ (s + 1) (Finset.mem_Ico.mpr ⟨by omega, hs1_lt_b⟩))
    have hpow_split : (((1 + δ) * r) ^ 2) ^ (b - (s + 1)) *
        (((1 + δ) * r) ^ 2) ^ (s + 1 - a) = (((1 + δ) * r) ^ 2) ^ (b - a) := by
      rw [← pow_add]; congr 1; omega
    calc
      modeNormSq (modeState fBasis xStar x i b) ≤
          (1312 / δ ^ 3) * (((1 + δ) * r) ^ 2) ^ (b - (s + 1)) *
            ((1312 / δ ^ 3) * (((1 + δ) * r) ^ 2) ^ (s + 1 - a) *
              modeNormSq (modeState fBasis xStar x i a)) :=
        hseg2.trans (mul_le_mul_of_nonneg_left hseg1 (by positivity))
      _ = (1312 / δ ^ 3) ^ 2 *
            ((((1 + δ) * r) ^ 2) ^ (b - (s + 1)) * (((1 + δ) * r) ^ 2) ^ (s + 1 - a)) *
            modeNormSq (modeState fBasis xStar x i a) := by ring
      _ = (1312 / δ ^ 3) ^ 2 * (((1 + δ) * r) ^ 2) ^ (b - a) *
            modeNormSq (modeState fBasis xStar x i a) := by rw [hpow_split]
  · rw [Finset.not_nonempty_iff_eq_empty] at hSw
    have hconst : ∀ k ∈ Finset.Ico a b, mEst k = mEst a := by
      refine hno_sw_const a b hab fun k hk hk1 hlt ↦ ?_
      have hk_in : k ∈ Sw := Finset.mem_filter.mpr ⟨hk, ⟨hk1, hlt⟩⟩
      rw [hSw] at hk_in; exact Finset.notMem_empty k hk_in
    have hseg := modeState_lyap_const_seg_of_quarter_le hr_quarter hr_one hδ0 hδ1 hab hstep hconst
      (fun hlt ↦ hρ a (Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩))
    have hsq_coef : 1312 / δ ^ 3 ≤ (1312 / δ ^ 3) ^ 2 := by
      rw [sq]; exact le_mul_of_one_le_left (by linarith) hcoef_ge1
    exact hseg.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsq_coef (pow_nonneg (sq_nonneg _) _)) (modeNormSq_nonneg _))

/-! ### Unified Spectral Radius and Final-Regime Contraction for `\gamma > 1` -/

/-- Unified spectral radius bound across the neighborhood `s ∈ [m / \gamma, (1 + \delta_m) m]`
and spectrum `\ell ∈ [m, L]` for arbitrary `\gamma > 1`. -/
theorem nagSpectralRadius_le_quadSigma_rate_of_one_lt {LBar L m γ δm δu s ℓ : ℝ}
    (hm : 0 < m) (hmL : m ≤ L) (hLLBar : L < LBar) (hγ : 1 < γ) (hδm : 0 < δm)
    (hs_lo : m / γ ≤ s) (hs_hi : s ≤ (1 + δm) * m) (hs_L : s ≤ L) (hℓ : ℓ ∈ Icc m L) :
    nagSpectralRadius LBar s ℓ ≤ accRate (quadSigma γ δm δu (LBar / m) * (LBar / m)) := by
  have hLBar : 0 < LBar := (hm.trans_le hmL).trans hLLBar
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hs0 : 0 < s := (div_pos hm hγ0).trans_le hs_lo
  have hs_LBar : s ≤ LBar := hs_L.trans hLLBar.le
  set κBar := LBar / m
  have hκBar_gt1 : 1 < κBar := (one_lt_div hm).mpr (hmL.trans_lt hLLBar)
  set σ := quadSigma γ δm δu κBar
  have hγ_le_σ : γ ≤ σ := by dsimp [σ]; rw [quadSigma_def]; exact le_max_left _ _
  have hσκ_ge1 : 1 ≤ σ * κBar := by nlinarith
  have hle_m : nagSpectralRadius LBar s ℓ ≤ nagSpectralRadius LBar s m :=
    nagSpectralRadius_le_of_le ⟨hs0, hs_LBar⟩ hm.le hℓ.1 (hℓ.2.trans hLLBar.le)
  refine hle_m.trans ?_
  rcases le_or_gt s m with hsm | hms
  · have hmγ0 : 0 < m / γ := div_pos hm hγ0
    have hmγ_m : m / γ ≤ m := div_le_self hm.le hγ.le
    have hmγ_L : m / γ ≤ LBar := hmγ_m.trans (hmL.trans hLLBar.le)
    have hβ_le : nagFreeMomentum LBar s ≤ nagFreeMomentum LBar (m / γ) := by
      rw [nagFreeMomentum_def, nagFreeMomentum_def]
      have hd1 := add_pos (Real.sqrt_pos.mpr hLBar) (Real.sqrt_pos.mpr hs0)
      have hd2 := add_pos (Real.sqrt_pos.mpr hLBar) (Real.sqrt_pos.mpr hmγ0)
      rw [div_le_div_iff₀ hd1 hd2]
      nlinarith [Real.sqrt_nonneg LBar, Real.sqrt_le_sqrt hs_lo]
    have hq_le : 1 - m / LBar ≤ 1 - (m / γ) / LBar := by
      linarith [div_le_div_of_nonneg_right hmγ_m hLBar.le]
    have hprod_le : nagFreeMomentum LBar s * (1 - m / LBar) ≤
        nagFreeMomentum LBar (m / γ) * (1 - (m / γ) / LBar) :=
      mul_le_mul hβ_le hq_le (sub_nonneg.mpr ((div_le_one hLBar).mpr (hmL.trans hLLBar.le)))
        (nagFreeMomentum_nonneg hmγ_L)
    rw [nagSpectralRadius_of_ge hLBar hs0.le hsm (hmL.trans hLLBar.le)]
    calc
      Real.sqrt (nagFreeMomentum LBar s * (1 - m / LBar)) ≤
          Real.sqrt (nagFreeMomentum LBar (m / γ) * (1 - (m / γ) / LBar)) :=
        Real.sqrt_le_sqrt hprod_le
      _ = nagSpectralRadius LBar (m / γ) (m / γ) :=
        (nagSpectralRadius_of_ge hLBar hmγ0.le le_rfl hmγ_L).symm
      _ = accRate (γ * κBar) := by
        rw [nagSpectralRadius_self hLBar hmγ0 hmγ_L,
          show LBar / (m / γ) = γ * κBar by dsimp [κBar]; field_simp [hm.ne', hγ0.ne']]
      _ ≤ accRate (σ * κBar) :=
        accRate_mono_right (mul_le_mul_of_nonneg_right hγ_le_σ (by positivity)) hσκ_ge1
  · set δ_eff := min δm (L / m - 1)
    have hδ_eff_nn : 0 ≤ δ_eff := le_min hδm.le (sub_nonneg.mpr ((one_le_div hm).mpr hmL))
    have hδ_eff_le : δ_eff ≤ δm := min_le_left _ _
    have hs_eff : s ≤ (1 + δ_eff) * m := by
      have h1 : (1 + δ_eff) * m = min ((1 + δm) * m) L := by
        dsimp [δ_eff]
        rcases le_total δm (L / m - 1) with hle | hge
        · rw [min_eq_left hle, min_eq_left]
          linarith [(le_sub_iff_add_le.mp hle), div_mul_cancel₀ L hm.ne',
            mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mp hle) hm.le]
        · rw [min_eq_right hge, min_eq_right]
          · field_simp [hm.ne']; ring
          · have hm1 := mul_le_mul_of_nonneg_right hge hm.le
            field_simp [hm.ne'] at hm1; linarith
      rw [h1]; exact le_min hs_hi hs_L
    have heff_LBar : (1 + δ_eff) * m ≤ LBar := by
      have : δ_eff ≤ L / m - 1 := min_le_right _ _
      have hm1 := mul_le_mul_of_nonneg_right this hm.le
      have h1 : (L / m - 1) * m = L - m := by field_simp [hm.ne']
      linarith
    set σ_m := 1 + 2 * δm + 2 * Real.sqrt (δm * (1 + δm))
    have hσ_m_gt1 : 1 < σ_m := by
      dsimp [σ_m]; have : 0 < Real.sqrt (δm * (1 + δm)) := Real.sqrt_pos.mpr (by positivity)
      linarith
    have hσ_m_le : σ_m ≤ σ := by
      dsimp [σ]; rw [quadSigma_def]; exact (le_max_left _ _).trans (le_max_right _ _)
    have hδm_eq : δm = (σ_m - 1) ^ 2 / (4 * σ_m) := by
      rw [eq_div_iff (by positivity)]
      dsimp [σ_m]
      nlinarith [Real.sq_sqrt (show 0 ≤ δm * (1 + δm) by positivity)]
    exact nagSpectralRadius_le_accRate_of_sigma hm hσ_m_gt1 hσ_m_le hδ_eff_nn
      (hδ_eff_le.trans_eq hδm_eq) hms.le hs_eff heff_LBar

/-- Lower bound `1 / 4 ≤ accRate z < 1` for all `2 < z`. -/
theorem accRate_two_mul_ge_quarter {z : ℝ} (hz : 2 < z) :
    1 / 4 ≤ accRate z ∧ accRate z < 1 := by
  have hz0 : 0 < z := by linarith
  have hsq2_lt : Real.sqrt 2 < Real.sqrt z := Real.sqrt_lt_sqrt zero_le_two hz
  have hsq_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz0
  have h4_lt : (4 : ℝ) < 3 * Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4),
      ← Real.sqrt_sq (show 0 ≤ 3 * Real.sqrt 2 by positivity)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num)
  rw [accRate_apply, div_le_div_iff₀ (by norm_num) hsq_pos, div_lt_one hsq_pos]
  exact ⟨by linarith, by linarith⟩

/-- Strict rate-perturbation inequality `(1 + 1 / (4 * √z)) * accRate z < accRate (2 * z)` for
`0 < z`. -/
theorem one_add_quarter_inv_sqrt_mul_le_accRate_two_mul {z : ℝ} (hz0 : 0 < z) :
    (1 + 1 / (4 * Real.sqrt z)) * accRate z < accRate (2 * z) := by
  set s := Real.sqrt z
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hz0
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have h3sq2 : 4 ≤ 3 * Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4),
      ← Real.sqrt_sq (show 0 ≤ 3 * Real.sqrt 2 by positivity)]
    exact Real.sqrt_le_sqrt (by rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num)
  rw [accRate_apply, accRate_apply, Real.sqrt_mul zero_le_two]
  have hprod_eq : (1 + 1 / (4 * s)) * ((s - 1) / s) = 1 - 3 / (4 * s) - 1 / (4 * s ^ 2) := by
    field_simp [hs_pos.ne']; ring
  have hr₂_eq : (Real.sqrt 2 * s - 1) / (Real.sqrt 2 * s) = 1 - 1 / (Real.sqrt 2 * s) := by
    field_simp [(mul_pos hsq2_pos hs_pos).ne']
  have hdiv_le : 1 / (Real.sqrt 2 * s) ≤ 3 / (4 * s) := by
    rw [div_le_div_iff₀ (mul_pos hsq2_pos hs_pos) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right h3sq2 hs_pos.le]
  change (1 + 1 / (4 * s)) * ((s - 1) / s) < (Real.sqrt 2 * s - 1) / (Real.sqrt 2 * s)
  rw [hprod_eq, hr₂_eq]
  have hpos_term : 0 < 1 / (4 * s ^ 2) := by positivity
  linarith

/-- Reusable final-regime Lyapunov contraction starting from any constant segment `[T_s, t + 1)`
with `m / \gamma ≤ mEst T_s ≤ min ((1 + \delta_m) m) L`, `2 ≤ L / m`, `L < LBar`, `\gamma > 1`. -/
theorem quadratic_local_acceleration_final_regime {d : ℕ} [NeZero d]
    {L m LBar γ δm δu : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (hq : IsQuadraticObjective f)
    (hκ : 2 ≤ L / m) (hLLBar : L < LBar) (hγ : 1 < γ) (hδm : 0 < δm)
    {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ}
    (hy_step : ∀ t, y (t + 1) = nagFreeDescentStep f LBar (x t))
    (hx_step : ∀ t, x (t + 1) = nagFreeExtrapStep LBar (mEst t) (y (t + 1)) (y t))
    {T_s t : ℕ} (hTs1 : 1 ≤ T_s) (hTs_le : T_s ≤ t + 1)
    (hconst : ∀ k ∈ Finset.Ico T_s (t + 1), mEst k = mEst T_s)
    (hm_lo : m / γ ≤ mEst T_s) (hm_hi : mEst T_s ≤ (1 + δm) * m) (hm_L : mEst T_s ≤ L) :
    let κBar := LBar / m
    let σ := quadSigma γ δm δu κBar
    let δσ := 1 / (4 * Real.sqrt (σ * κBar))
    ‖x (t + 1) - minimizer f‖ ≤
      (1312 / δσ ^ 3) * accRate (2 * σ * κBar) ^ (t + 1 - T_s) *
        Real.sqrt (∑ i : Fin d, modeNormSq (modeState f (minimizer f) x i T_s)) := by
  intro κBar σ δσ
  have hm := hf.strong_pos
  have hκBar_gt2 : 2 < κBar := hκ.trans_lt (div_lt_div_of_pos_right hLLBar hm)
  have hγ_le_σ : γ ≤ σ := by dsimp [σ]; rw [quadSigma_def]; exact le_max_left _ _
  have hσ_gt1 : 1 < σ := hγ.trans_le hγ_le_σ
  have hσκ_gt2 : 2 < σ * κBar := by
    calc (2 : ℝ) = 1 * 2 := by norm_num
      _ < σ * κBar := mul_lt_mul' hσ_gt1.le hκBar_gt2 (by norm_num) (by linarith)
  have hs_pos : 0 < Real.sqrt (σ * κBar) := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨hr_quarter, hr_lt1⟩ := accRate_two_mul_ge_quarter hσκ_gt2
  have hδσ_pos : 0 < δσ := div_pos zero_lt_one (by positivity)
  have hδσ_le1 : δσ ≤ 1 := by
    dsimp [δσ]; rw [div_le_one (by positivity)]
    have hsq2 : (1 : ℝ) < Real.sqrt (σ * κBar) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
    linarith
  have hr₁_le_r₂ : (1 + δσ) * accRate (σ * κBar) ≤ accRate (2 * σ * κBar) :=
    (one_add_quarter_inv_sqrt_mul_le_accRate_two_mul (by linarith : 0 < σ * κBar)).le.trans_eq
      (by ring_nf)
  have hr₂_nn : 0 ≤ accRate (2 * σ * κBar) := by nlinarith
  set xStar := minimizer f
  have hSym := hq.isSymmetric_hessianOp_at xStar
  have hgrad_eq := hq.grad_eq_hessianOp_sub hf
  have heig_mem : ∀ i : Fin d, hessianEigenvalues f xStar i ∈ Icc m L :=
    fun i ↦ hf.hessianEigenvalues_mem_Icc (hq.differentiable_grad xStar) i
  have hmode : ∀ i : Fin d,
      modeNormSq (modeState f xStar x i (t + 1)) ≤
        (1312 / δσ ^ 3) ^ 2 * (accRate (2 * σ * κBar) ^ 2) ^ (t + 1 - T_s) *
          modeNormSq (modeState f xStar x i T_s) := fun i ↦ by
    have hseg := modeState_lyap_const_seg_of_quarter_le hr_quarter hr_lt1.le hδσ_pos hδσ_le1
      hTs_le
      (fun k hk ↦ modeState_succ_eq_companionMat hSym hgrad_eq LBar hy_step hx_step i
        (hTs1.trans (Finset.mem_Ico.mp hk).1))
      hconst
      (fun _ ↦ nagSpectralRadius_le_quadSigma_rate_of_one_lt hm hf.le_smooth hLLBar hγ hδm
        hm_lo hm_hi hm_L (heig_mem i))
    have hcoef_le : (1312 / δσ ^ 3) ≤ (1312 / δσ ^ 3) ^ 2 := by
      have h1 : 1 ≤ 1312 / δσ ^ 3 := by
        rw [one_le_div (pow_pos hδσ_pos 3)]
        have : δσ ^ 3 ≤ 1 := pow_le_one₀ hδσ_pos.le hδσ_le1
        linarith
      rw [sq]; exact le_mul_of_one_le_left (by positivity) h1
    have hpow_le : (((1 + δσ) * accRate (σ * κBar)) ^ 2) ^ (t + 1 - T_s) ≤
        (accRate (2 * σ * κBar) ^ 2) ^ (t + 1 - T_s) :=
      pow_le_pow_left₀ (sq_nonneg _)
        (pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) hr₁_le_r₂ 2) _
    exact hseg.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hcoef_le hpow_le (pow_nonneg (sq_nonneg _) _) (by positivity))
      (modeNormSq_nonneg _))
  have hsum_ub := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hmode i)
  rw [← Finset.mul_sum, sum_modeNormSq_modeState_succ] at hsum_ub
  have hnorm_sq : ‖x (t + 1) - xStar‖ ^ 2 ≤
      ((1312 / δσ ^ 3) * accRate (2 * σ * κBar) ^ (t + 1 - T_s) *
        Real.sqrt (∑ i : Fin d, modeNormSq (modeState f xStar x i T_s))) ^ 2 := by
    have hS_nn : 0 ≤ ∑ i : Fin d, modeNormSq (modeState f xStar x i T_s) :=
      Finset.sum_nonneg fun _ _ ↦ modeNormSq_nonneg _
    rw [mul_pow, mul_pow, Real.sq_sqrt hS_nn, ← pow_mul, mul_comm (t + 1 - T_s) 2, pow_mul]
    linarith [sq_nonneg ‖x t - xStar‖]
  have hrhs_nn : 0 ≤ (1312 / δσ ^ 3) * accRate (2 * σ * κBar) ^ (t + 1 - T_s) *
      Real.sqrt (∑ i : Fin d, modeNormSq (modeState f xStar x i T_s)) :=
    mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hr₂_nn _)) (Real.sqrt_nonneg _)
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    ((Real.sqrt_le_sqrt hnorm_sq).trans_eq (Real.sqrt_sq hrhs_nn))

end

end Papers.arxiv_2506_13033
