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

public import Papers.arxiv_2506_13033.QuadraticSecant

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases

/-!
# Local Acceleration of NAG-Free on Strongly Convex Quadratic Objectives

Formalization of the quadratic local acceleration analysis (`app_local_acceleration.tex`,
lines 1608–2144) of *Adaptive Acceleration Without Strong Convexity Priors Or Restarts*
(`arXiv:2506.13033v3`), and top-level export for the quadratic acceleration theory
(`QuadraticModes`, `QuadraticSecant`, and `QuadraticAcceleration`):

- `modeLyapVal` and `modeLyapVal_properties`: transparent `2 × 2` discrete Lyapunov quadratic form
  and norm subadditivity on `Fin 2 → ℝ` (`\label{la:lem:lyap-eps}`, lines 1614–1835).
- `quadSigma`, `accRate_mono_right`, and `nagSpectralRadius_le_quadSigma_rate`: effective
  condition-number multiplier `\sigma = \max\{\gamma, \sigma_m, \sigma_\phi\}` and unified
  spectral radius bound on `[m / \gamma, (1 + \delta_m) m]`.
- `quadratic_local_acceleration_uniform`, `quadratic_local_acceleration`, and
  `nagFreeGeom_quadratic_local_acceleration` (`\label{la:prop:main-quad}`, lines 1837–2144).
-/

public section

namespace Papers.arxiv_2506_13033

noncomputable section

open Filter InnerProductSpace Set Topology Finset
open scoped Gradient RealInnerProductSpace Matrix BigOperators

/-! ### Transparent Discrete Mode Lyapunov Quadratic Form -/

/-- Discrete mode Lyapunov quadratic form
`V(v) = \sum_{k=0}^\infty (((1 + \delta) r)^2)^{-k} \Vert G^k v \Vert_2^2` on `Fin 2 → ℝ`. -/
def modeLyapVal (LBar s ℓ r δ : ℝ) (v : Fin 2 → ℝ) : ℝ :=
  ∑' k : ℕ, (((1 + δ) * r) ^ 2)⁻¹ ^ k * modeNormSq ((companionMat LBar s ℓ ^ k) *ᵥ v)

theorem modeLyapVal_def (LBar s ℓ r δ : ℝ) (v : Fin 2 → ℝ) :
    modeLyapVal LBar s ℓ r δ v =
      ∑' k : ℕ, (((1 + δ) * r) ^ 2)⁻¹ ^ k * modeNormSq ((companionMat LBar s ℓ ^ k) *ᵥ v) := by
  rfl

private lemma modeNormSq_companionMat_pow_le_r {LBar s ℓ r : ℝ}
    (hr_lo : nagSpectralRadius LBar s ℓ ≤ r) (hr_half : 1 / 2 ≤ r) (hr_one : r ≤ 1)
    (k : ℕ) (v : Fin 2 → ℝ) :
    modeNormSq ((companionMat LBar s ℓ ^ k) *ᵥ v) ≤
      26 * (k + 1 : ℝ) ^ 2 * r ^ (2 * k) * modeNormSq v := by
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
  have hu_bd : ∀ n : ℕ, ‖u n‖ ≤ (2 * (n : ℝ) + 1) * r ^ n * S := fun n ↦ by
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
      have h1 : ‖ζ‖ * ‖u n‖ ≤ (2 * (n : ℝ) + 1) * r ^ (n + 1) * S := by
        calc
          ‖ζ‖ * ‖u n‖ ≤ r * ((2 * (n : ℝ) + 1) * r ^ n * S) :=
            mul_le_mul hζ_r ih (norm_nonneg _) hr0
          _ = (2 * (n : ℝ) + 1) * r ^ (n + 1) * S := by rw [pow_succ' r n]; ring
      have h2 : r ^ n * S ≤ 2 * r ^ (n + 1) * S := by
        rw [pow_succ' r n]
        have : 1 * (r ^ n * S) ≤ (2 * r) * (r ^ n * S) :=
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
  have huk_le : ‖u k‖ ≤ 2 * (k + 1 : ℝ) * r ^ k * S :=
    (hu_bd k).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr0 k)) hS_nn)
  have huk1_le : ‖u (k + 1)‖ ≤ 3 * (k + 1 : ℝ) * r ^ k * S := by
    have hb := hu_bd (k + 1)
    have hr_pow_le : r ^ (k + 1) ≤ r ^ k := pow_le_pow_of_le_one hr0 hr_one (Nat.le_succ k)
    push_cast at hb
    calc
      ‖u (k + 1)‖ ≤ (2 * ((k : ℝ) + 1) + 1) * r ^ (k + 1) * S := hb
      _ ≤ (3 * ((k : ℝ) + 1)) * r ^ k * S :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (by linarith) hr_pow_le (pow_nonneg hr0 _) (by positivity)) hS_nn
  have hS_sq : S ^ 2 ≤ 2 * modeNormSq v := by
    dsimp [S]; rw [modeNormSq_apply]
    nlinarith [sq_abs (v 0), sq_abs (v 1), sq_nonneg (|v 0| - |v 1|)]
  rw [hnorm_eq]
  have hsum_u : ‖u k‖ ^ 2 + ‖u (k + 1)‖ ^ 2 ≤
      13 * (k + 1 : ℝ) ^ 2 * r ^ (2 * k) * S ^ 2 := by
    have hk_sq := pow_le_pow_left₀ (norm_nonneg _) huk_le 2
    have hk1_sq := pow_le_pow_left₀ (norm_nonneg _) huk1_le 2
    have hpow2 : (r ^ k) ^ 2 = r ^ (2 * k) := by rw [← pow_mul, mul_comm]
    linarith [show (2 * (k + 1 : ℝ) * r ^ k * S) ^ 2 + (3 * (k + 1 : ℝ) * r ^ k * S) ^ 2 =
      13 * (k + 1 : ℝ) ^ 2 * (r ^ k) ^ 2 * S ^ 2 by ring,
      show 13 * (k + 1 : ℝ) ^ 2 * (r ^ k) ^ 2 * S ^ 2 =
        13 * (k + 1 : ℝ) ^ 2 * r ^ (2 * k) * S ^ 2 by rw [hpow2]]
  exact hsum_u.trans ((mul_le_mul_of_nonneg_left hS_sq (by positivity)).trans_eq (by ring))

private lemma hasSum_succ_sq_geom {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    HasSum (fun k : ℕ ↦ (k + 1 : ℝ) ^ 2 * α ^ k) ((1 + α) / (1 - α) ^ 3) := by
  have hshift := (hasSum_nat_add_iff' 1).mpr (hasSum_sq_mul_geometric_of_norm_lt_one (𝕜 := ℝ)
    (by rw [Real.norm_of_nonneg hα0.le]; exact hα1))
  simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul, sub_zero, Nat.cast_add, Nat.cast_one] at hshift
  have hmul := hshift.mul_left α⁻¹
  rw [show α⁻¹ * (α * (1 + α) / (1 - α) ^ 3) = (1 + α) / (1 - α) ^ 3 by field_simp] at hmul
  refine hmul.congr_fun fun k ↦ ?_; rw [pow_succ']; field_simp; ring

/-- Complete coercivity, upper-bound, one-step contraction, and norm-triangle properties of
`modeLyapVal`. -/
theorem modeLyapVal_properties {LBar s ℓ r δ : ℝ}
    (hr_lo : nagSpectralRadius LBar s ℓ ≤ r) (hr_half : 1 / 2 ≤ r) (hr_one : r ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (∀ v : Fin 2 → ℝ, modeNormSq v ≤ modeLyapVal LBar s ℓ r δ v) ∧
      (∀ v : Fin 2 → ℝ, modeLyapVal LBar s ℓ r δ v ≤ (416 / δ ^ 3) * modeNormSq v) ∧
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
        26 * ((k + 1 : ℝ) ^ 2 * α ^ k) * modeNormSq v := fun k v ↦ by
    have h1 := modeNormSq_companionMat_pow_le_r hr_lo hr_half hr_one k v
    have hcoeff : (ν ^ 2)⁻¹ ^ k * r ^ (2 * k) = α ^ k := by
      rw [pow_mul r 2 k, ← mul_pow]
      congr 1
      dsimp [ν, α, q]
      field_simp [hr0.ne', (zero_lt_one.trans h1δ).ne']
    calc
      (ν ^ 2)⁻¹ ^ k * modeNormSq ((G ^ k) *ᵥ v) ≤
          (ν ^ 2)⁻¹ ^ k * (26 * (k + 1 : ℝ) ^ 2 * r ^ (2 * k) * modeNormSq v) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 26 * (k + 1 : ℝ) ^ 2 * ((ν ^ 2)⁻¹ ^ k * r ^ (2 * k)) * modeNormSq v := by ring
      _ = 26 * ((k + 1 : ℝ) ^ 2 * α ^ k) * modeNormSq v := by rw [hcoeff]; ring
  have hsum_maj : ∀ v : Fin 2 → ℝ,
      HasSum (fun k : ℕ ↦ 26 * ((k + 1 : ℝ) ^ 2 * α ^ k) * modeNormSq v)
        (26 * ((1 + α) / (1 - α) ^ 3) * modeNormSq v) := fun v ↦ by
    simpa [mul_assoc] using ((hasSum_succ_sq_geom hα0 hα1).mul_left 26).mul_right (modeNormSq v)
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
  have hub : ∀ v : Fin 2 → ℝ, modeLyapVal LBar s ℓ r δ v ≤ (416 / δ ^ 3) * modeNormSq v :=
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
      have hcoef : 26 * ((1 + α) / (1 - α) ^ 3) ≤ 416 / δ ^ 3 := by
        have hnum : 1 + α ≤ 2 := by linarith
        have hden : (δ / 2) ^ 3 ≤ (1 - α) ^ 3 := pow_le_pow_left₀ (by positivity) h1mα 3
        calc
          26 * ((1 + α) / (1 - α) ^ 3) ≤ 26 * (2 / (δ / 2) ^ 3) :=
            mul_le_mul_of_nonneg_left
              (div_le_div₀ zero_le_two hnum (pow_pos (half_pos hδ0) 3) hden) (by norm_num)
          _ = 416 / δ ^ 3 := by ring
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

/-! ### Quadratic Local Acceleration -/

/-- Effective condition-number multiplier `\sigma = \max\{\gamma, \sigma_m, \sigma_\phi\}` in
the quadratic local acceleration bound. -/
def quadSigma (γ δm δu κBar : ℝ) : ℝ :=
  max γ (max (1 + 2 * δm + 2 * Real.sqrt (δm * (1 + δm)))
    (sigmaPhi δu ((1 + δm) / (1 + δu) - 1) κBar))

theorem quadSigma_def (γ δm δu κBar : ℝ) :
    quadSigma γ δm δu κBar =
      max γ (max (1 + 2 * δm + 2 * Real.sqrt (δm * (1 + δm)))
        (sigmaPhi δu ((1 + δm) / (1 + δu) - 1) κBar)) := by rfl

/-- Monotonicity of `accRate` for arguments bounded above by a value `≥ 1`. -/
theorem accRate_mono_right {z w : ℝ} (hzw : z ≤ w) (hw1 : 1 ≤ w) :
    accRate z ≤ accRate w := by
  have hsqw1 : 1 ≤ Real.sqrt w := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hw1
  have hsqw0 : 0 < Real.sqrt w := zero_lt_one.trans_le hsqw1
  rcases le_or_gt z 0 with hz0 | hz_pos
  · rw [accRate_apply, Real.sqrt_eq_zero_of_nonpos hz0, zero_sub, div_zero, accRate_apply]
    exact div_nonneg (sub_nonneg.mpr hsqw1) hsqw0.le
  · have hsqz0 : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz_pos
    rw [accRate_apply, accRate_apply, sub_div, sub_div, div_self hsqz0.ne', div_self hsqw0.ne']
    linarith [one_div_le_one_div_of_le hsqz0 (Real.sqrt_le_sqrt hzw)]

/-- Unified spectral radius bound across the neighborhood `s ∈ [m / \gamma, (1 + \delta_m) m]`
and spectrum `\ell ∈ [m, L]`. -/
theorem nagSpectralRadius_le_quadSigma_rate {LBar L m γ δm δu s ℓ : ℝ}
    (hm : 0 < m) (hmL : m ≤ L) (hLLBar : L < LBar) (hγ : 2 ≤ γ) (hδm : 0 < δm)
    (hs_lo : m / γ ≤ s) (hs_hi : s ≤ (1 + δm) * m) (hs_L : s ≤ L) (hℓ : ℓ ∈ Icc m L) :
    nagSpectralRadius LBar s ℓ ≤ accRate (quadSigma γ δm δu (LBar / m) * (LBar / m)) := by
  have hLBar : 0 < LBar := (hm.trans_le hmL).trans hLLBar
  have hγ1 : 1 < γ := by linarith
  have hγ0 : 0 < γ := by linarith
  have hs0 : 0 < s := (div_pos hm hγ0).trans_le hs_lo
  have hs_LBar : s ≤ LBar := hs_L.trans hLLBar.le
  set κBar := LBar / m
  have hκBar_gt1 : 1 < κBar := (one_lt_div hm).mpr (hmL.trans_lt hLLBar)
  set σ := quadSigma γ δm δu κBar
  have hγ_le_σ : γ ≤ σ := le_max_left _ _
  have hσκ_ge1 : 1 ≤ σ * κBar := by nlinarith
  have hle_m : nagSpectralRadius LBar s ℓ ≤ nagSpectralRadius LBar s m :=
    nagSpectralRadius_le_of_le ⟨hs0, hs_LBar⟩ hm.le hℓ.1 (hℓ.2.trans hLLBar.le)
  refine hle_m.trans ?_
  rcases le_or_gt s m with hsm | hms
  · have hmγ0 : 0 < m / γ := div_pos hm hγ0
    have hmγ_m : m / γ ≤ m := div_le_self hm.le hγ1.le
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
    have hσ_m_le : σ_m ≤ σ := (le_max_left _ _).trans (le_max_right _ _)
    have hδm_eq : δm = (σ_m - 1) ^ 2 / (4 * σ_m) := by
      rw [eq_div_iff (by positivity)]
      dsimp [σ_m]
      nlinarith [Real.sq_sqrt (show 0 ≤ δm * (1 + δm) by positivity)]
    exact nagSpectralRadius_le_accRate_of_sigma hm hσ_m_gt1 hσ_m_le hδ_eff_nn
      (hδ_eff_le.trans_eq hδm_eq) hms.le hs_eff heff_LBar

private lemma modeState_lyap_const_seg {d : ℕ} {LBar ℓ r δ : ℝ}
    {fBasis : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ} {i : Fin d}
    (hr_half : 1 / 2 ≤ r) (hr_one : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {p q : ℕ} (hpq : p ≤ q)
    (hstep : ∀ k ∈ Finset.Ico p q,
      modeState fBasis xStar x i (k + 1) =
        companionMat LBar (mEst k) ℓ *ᵥ modeState fBasis xStar x i k)
    (hconst : ∀ k ∈ Finset.Ico p q, mEst k = mEst p)
    (hρ : p < q → nagSpectralRadius LBar (mEst p) ℓ ≤ r) :
    modeNormSq (modeState fBasis xStar x i q) ≤
      (416 / δ ^ 3) * (((1 + δ) * r) ^ 2) ^ (q - p) *
        modeNormSq (modeState fBasis xStar x i p) := by
  have hcoef_ge1 : 1 ≤ 416 / δ ^ 3 := by
    rw [one_le_div (pow_pos hδ0 3)]
    have : δ ^ 3 ≤ 1 := pow_le_one₀ hδ0.le hδ1
    linarith
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · simp only [Nat.sub_self, pow_zero, mul_one]
    exact le_mul_of_one_le_left (modeNormSq_nonneg _) hcoef_ge1
  · obtain ⟨hlb, hub, _, hcontr, _⟩ :=
      modeLyapVal_properties (hρ hlt) hr_half hr_one hδ0 hδ1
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
      _ ≤ (((1 + δ) * r) ^ 2) ^ (q - p) * ((416 / δ ^ 3) *
            modeNormSq (modeState fBasis xStar x i p)) :=
          mul_le_mul_of_nonneg_left (hub _) (pow_nonneg (sq_nonneg _) _)
      _ = (416 / δ ^ 3) * (((1 + δ) * r) ^ 2) ^ (q - p) *
            modeNormSq (modeState fBasis xStar x i p) := by ring

private lemma modeState_lyap_at_most_one_switch {d : ℕ} {LBar ℓ r δ : ℝ}
    {fBasis : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ} {i : Fin d}
    (hant : Antitone mEst)
    (hr_half : 1 / 2 ≤ r) (hr_one : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {a b : ℕ} (hab : a ≤ b)
    (hstep : ∀ k ∈ Finset.Ico a b,
      modeState fBasis xStar x i (k + 1) =
        companionMat LBar (mEst k) ℓ *ᵥ modeState fBasis xStar x i k)
    (hρ : ∀ k ∈ Finset.Ico a b, nagSpectralRadius LBar (mEst k) ℓ ≤ r)
    (hone_sw : ∀ k₁ k₂ : ℕ, a ≤ k₁ → k₁ < k₂ →
      mEst (k₁ + 1) < mEst k₁ → ¬ (mEst (k₂ + 1) < mEst k₂)) :
    modeNormSq (modeState fBasis xStar x i b) ≤
      (416 / δ ^ 3) ^ 2 * (((1 + δ) * r) ^ 2) ^ (b - a) *
        modeNormSq (modeState fBasis xStar x i a) := by
  classical
  have hcoef_ge1 : 1 ≤ 416 / δ ^ 3 := by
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
    have hseg1 := modeState_lyap_const_seg hr_half hr_one hδ0 hδ1 (by omega : a ≤ s + 1)
      (fun k hk ↦ hstep k (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1,
        by have := (Finset.mem_Ico.mp hk).2; omega⟩))
      hconst1 (fun _ ↦ hρ a (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))
    have hseg2 := modeState_lyap_const_seg hr_half hr_one hδ0 hδ1 (by omega : s + 1 ≤ b)
      (fun k hk ↦ hstep k (Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hk).1; omega,
        (Finset.mem_Ico.mp hk).2⟩))
      hconst2 (fun _ ↦ hρ (s + 1) (Finset.mem_Ico.mpr ⟨by omega, hs1_lt_b⟩))
    have hpow_split : (((1 + δ) * r) ^ 2) ^ (b - (s + 1)) *
        (((1 + δ) * r) ^ 2) ^ (s + 1 - a) = (((1 + δ) * r) ^ 2) ^ (b - a) := by
      rw [← pow_add]; congr 1; omega
    calc
      modeNormSq (modeState fBasis xStar x i b) ≤
          (416 / δ ^ 3) * (((1 + δ) * r) ^ 2) ^ (b - (s + 1)) *
            ((416 / δ ^ 3) * (((1 + δ) * r) ^ 2) ^ (s + 1 - a) *
              modeNormSq (modeState fBasis xStar x i a)) :=
        hseg2.trans (mul_le_mul_of_nonneg_left hseg1 (by positivity))
      _ = (416 / δ ^ 3) ^ 2 *
            ((((1 + δ) * r) ^ 2) ^ (b - (s + 1)) * (((1 + δ) * r) ^ 2) ^ (s + 1 - a)) *
            modeNormSq (modeState fBasis xStar x i a) := by ring
      _ = (416 / δ ^ 3) ^ 2 * (((1 + δ) * r) ^ 2) ^ (b - a) *
            modeNormSq (modeState fBasis xStar x i a) := by rw [hpow_split]
  · rw [Finset.not_nonempty_iff_eq_empty] at hSw
    have hconst : ∀ k ∈ Finset.Ico a b, mEst k = mEst a := by
      refine hno_sw_const a b hab fun k hk hk1 hlt ↦ ?_
      have hk_in : k ∈ Sw := Finset.mem_filter.mpr ⟨hk, ⟨hk1, hlt⟩⟩
      rw [hSw] at hk_in; exact Finset.notMem_empty k hk_in
    have hseg := modeState_lyap_const_seg hr_half hr_one hδ0 hδ1 hab hstep hconst
      (fun hlt ↦ hρ a (Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩))
    have hsq_coef : 416 / δ ^ 3 ≤ (416 / δ ^ 3) ^ 2 := by
      rw [sq]; exact le_mul_of_one_le_left (by linarith) hcoef_ge1
    exact hseg.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsq_coef (pow_nonneg (sq_nonneg _) _)) (modeNormSq_nonneg _))

/-- Quadratic local acceleration (`\label{la:prop:main-quad}`, uniform-in-trajectory form): on
any quadratic objective `f ∈ \mathcal{S}(L, m)` with `L / m ≥ 4`, `\bar{L} > L`, `\gamma ≥ 2`,
`0 < \delta_u < \min\{\delta_m, 1 / 2\}`, and `\delta_m ≤ \gamma - 1`, for any separation
`\delta_\lambda` and initial mode parameter `\omega`, there exist `C > 0` and `\nu > 0` such
that every NAG-free trajectory satisfying geometric decay (`\label{alg:nag-free}`, `2 ≤ \gamma`),
eigenvalue separation, and initial mode lower bound converges linearly at rate
`r_{\mathrm{acc}}(2 \sigma \bar{\kappa})`. -/
theorem quadratic_local_acceleration_uniform {d : ℕ} [NeZero d]
    {L m LBar γ δm δu δLam ω : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (hq : IsQuadraticObjective f)
    (hκ : 4 ≤ L / m) (hLLBar : L < LBar) (hγ : 2 ≤ γ)
    (hδu : 0 < δu) (hδu_lt : δu < min δm (1 / 2)) (hδm_le : δm ≤ γ - 1) :
    ∃ C > (0 : ℝ), ∃ ν > (0 : ℝ),
      ∀ {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ},
        IsNagFreeTrajectory L f LBar x y mEst →
        SatisfiesGeometricUpdate m γ mEst →
        HasEigenvalueSeparation δLam L m f (minimizer f) mEst →
        HasInitialModeBound ω f (minimizer f) (x 0) →
        ∀ t : ℕ,
          ‖x (t + 1) - minimizer f‖ ≤
            C * (LBar / m) ^ (2 * (1 + ν)) *
              accRate (2 * quadSigma γ δm δu (LBar / m) * (LBar / m)) ^ t *
              ‖x 0 - minimizer f‖ := by
  classical
  have hm : 0 < m := hf.strong_pos; have hL : 0 < L := hf.smooth_pos
  have hmL : m ≤ L := hf.le_smooth; have hLBar : 0 < LBar := hL.trans hLLBar
  have hδm_gt : δu < δm := lt_of_lt_of_le hδu_lt (min_le_left _ _)
  have hδm_pos : 0 < δm := hδu.trans hδm_gt
  have hγ0 : 0 < γ := by linarith
  have hγ1 : 1 < γ := by linarith
  set κBar := LBar / m
  have hκ_lt_κBar : L / m < κBar := div_lt_div_of_pos_right hLLBar hm
  have hκBar_gt4 : 4 < κBar := hκ.trans_lt hκ_lt_κBar
  have hκBar_pos : 0 < κBar := by linarith
  set δl := (1 + δm) / (1 + δu) - 1
  have hδl_pos : 0 < δl := by
    dsimp [δl]; rw [sub_pos, lt_div_iff₀ (by linarith)]; linarith
  set σ := quadSigma γ δm δu κBar
  have hσ_ge_γ : γ ≤ σ := le_max_left _ _
  have hσ_ge2 : 2 ≤ σ := hγ.trans hσ_ge_γ
  have hσκ_gt8 : 8 < σ * κBar := by
    calc (8 : ℝ) = 2 * 4 := by norm_num
      _ < σ * κBar := mul_lt_mul' hσ_ge2 hκBar_gt4 (by norm_num) (by linarith)
  set s_σκ := Real.sqrt (σ * κBar)
  have hs_gt2 : 2 < s_σκ := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hs_pos : 0 < s_σκ := by linarith
  set r := accRate (σ * κBar)
  have hr_half : 1 / 2 ≤ r := by
    dsimp [r]; rw [accRate_apply, div_le_div_iff₀ zero_lt_two hs_pos]
    dsimp [s_σκ] at hs_gt2 ⊢; linarith
  have hr_lt1 : r < 1 := by
    dsimp [r]; rw [accRate_apply, div_lt_one hs_pos]; linarith
  set δσ := 1 / (4 * s_σκ)
  have hδσ_pos : 0 < δσ := div_pos zero_lt_one (by positivity)
  have hδσ_le1 : δσ ≤ 1 := by
    dsimp [δσ]; rw [div_le_one (by positivity)]; linarith
  set r₁ := (1 + δσ) * r
  have hr₁_ge_half : 1 / 2 ≤ r₁ := hr_half.trans (le_mul_of_one_le_left (by linarith) (by linarith))
  have hr₁_pos : 0 < r₁ := by linarith
  set r₂ := accRate (2 * σ * κBar)
  have hr₁_le_r₂ : r₁ ≤ r₂ := by
    dsimp [r₁, δσ, r, r₂]
    rw [accRate_apply, accRate_apply, show 2 * σ * κBar = 2 * (σ * κBar) by ring,
      Real.sqrt_mul zero_le_two]
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have h3sq2 : 4 ≤ 3 * Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4),
        ← Real.sqrt_sq (show 0 ≤ 3 * Real.sqrt 2 by positivity)]
      exact Real.sqrt_le_sqrt (by rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num)
    have hprod_eq : (1 + 1 / (4 * s_σκ)) * ((s_σκ - 1) / s_σκ) =
        1 - 3 / (4 * s_σκ) - 1 / (4 * s_σκ ^ 2) := by
      field_simp [hs_pos.ne']; ring
    have hr₂_eq : (Real.sqrt 2 * s_σκ - 1) / (Real.sqrt 2 * s_σκ) =
        1 - 1 / (Real.sqrt 2 * s_σκ) := by
      field_simp [(mul_pos hsq2_pos hs_pos).ne']
    have hdiv_le : 1 / (Real.sqrt 2 * s_σκ) ≤ 3 / (4 * s_σκ) := by
      rw [div_le_div_iff₀ (mul_pos hsq2_pos hs_pos) (by positivity)]
      linarith [mul_le_mul_of_nonneg_right h3sq2 hs_pos.le]
    change (1 + 1 / (4 * s_σκ)) * ((s_σκ - 1) / s_σκ) ≤
      (Real.sqrt 2 * s_σκ - 1) / (Real.sqrt 2 * s_σκ)
    rw [hprod_eq, hr₂_eq]
    have : 0 ≤ 1 / (4 * s_σκ ^ 2) := by positivity
    linarith
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans_le hr₁_le_r₂
  have hr₂_lt1 : r₂ < 1 := by
    dsimp [r₂]; rw [accRate_apply]
    have hpos : 0 < Real.sqrt (2 * σ * κBar) := Real.sqrt_pos.mpr (by positivity)
    rw [div_lt_one hpos]; linarith
  have hr₁_lt1 : r₁ < 1 := hr₁_le_r₂.trans_lt hr₂_lt1
  have hr₀_le_r₁ : accRate (sigmaPhi δu δl κBar * κBar) ≤ r₁ := by
    have hsig_le : sigmaPhi δu δl κBar ≤ σ := (le_max_right _ _).trans (le_max_right _ _)
    have h1 : accRate (sigmaPhi δu δl κBar * κBar) ≤ r :=
      accRate_mono_right (mul_le_mul_of_nonneg_right hsig_le hκBar_pos.le) (by linarith)
    exact h1.trans (le_mul_of_one_le_left (by linarith) (by linarith))
  obtain ⟨M₁, hM₁_pos, αPhi, hαPhi_pos, hreach⟩ :=
    quadratic_reach_neighborhood (δLam := δLam) hf hq hLLBar hδu hδm_gt hγ
  set ν := 1 + γ / (αPhi * m * (γ - 1))
  have hν_pos : 0 < ν := by dsimp [ν]; positivity
  set B_arg := max 2 (4 * M₁ * ω / δu)
  have hB_ge2 : 2 ≤ B_arg := le_max_left _ _
  have hB_pos : 0 < B_arg := by linarith
  set A_arg := B_arg * κBar ^ 2
  have hA_gt2 : 2 < A_arg := by
    have hκ2_gt1 : 1 < κBar ^ 2 := one_lt_pow₀ (by linarith) two_ne_zero
    exact lt_of_le_of_lt hB_ge2 (lt_mul_of_one_lt_right hB_pos hκ2_gt1)
  have hlr₁_neg : Real.log r₁ < 0 := Real.log_neg hr₁_pos hr₁_lt1
  have hnlr₁ : 0 < -Real.log r₁ := neg_pos.mpr hlr₁_neg
  have hlogA_pos : 0 < Real.log A_arg := Real.log_pos (by linarith)
  set τ_up := (Real.log A_arg / (-Real.log r₁)) * ν
  have hτ_up_pos : 0 < τ_up := mul_pos (div_pos hlogA_pos hnlr₁) hν_pos
  set T₀ : ℕ := Nat.ceil τ_up
  have hT₀_ge1 : 1 ≤ T₀ := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hτ_up_pos)
  have hT₀_le : (T₀ : ℝ) ≤ τ_up + 1 := (Nat.ceil_lt_add_one hτ_up_pos.le).le
  have hr₁_T₀_inv : (r₁ ^ T₀)⁻¹ ≤ 2 * B_arg ^ ν * κBar ^ (2 * ν) := by
    have hnlr₁_le : -Real.log r₁ ≤ Real.log 2 := by
      have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hr₁_ge_half
      rw [one_div, Real.log_inv] at hlog; linarith
    have hlog_inv : Real.log ((r₁ ^ T₀)⁻¹) ≤ Real.log (2 * A_arg ^ ν) := by
      rw [Real.log_inv, Real.log_pow,
        Real.log_mul two_ne_zero (Real.rpow_pos_of_pos (by linarith) ν).ne',
        Real.rpow_def_of_pos (by linarith : 0 < A_arg), Real.log_exp]
      calc
        -((T₀ : ℝ) * Real.log r₁) = (T₀ : ℝ) * (-Real.log r₁) := by ring
        _ ≤ (τ_up + 1) * (-Real.log r₁) := mul_le_mul_of_nonneg_right hT₀_le hnlr₁.le
        _ = Real.log A_arg * ν + (-Real.log r₁) := by
          dsimp [τ_up]; field_simp [hlr₁_neg.ne]; ring
        _ ≤ Real.log 2 + Real.log A_arg * ν := by linarith
    have hinv_le : (r₁ ^ T₀)⁻¹ ≤ 2 * A_arg ^ ν := by
      rw [← Real.exp_log (inv_pos.mpr (pow_pos hr₁_pos T₀)),
        ← Real.exp_log (mul_pos zero_lt_two (Real.rpow_pos_of_pos (by linarith) ν))]
      exact Real.exp_le_exp.mpr hlog_inv
    have hA_pow : A_arg ^ ν = B_arg ^ ν * κBar ^ (2 * ν) := by
      dsimp [A_arg]
      rw [Real.rpow_def_of_pos (mul_pos hB_pos (sq_pos_of_pos hκBar_pos)),
        Real.rpow_def_of_pos hB_pos, Real.rpow_def_of_pos hκBar_pos,
        Real.log_mul hB_pos.ne' (sq_pos_of_pos hκBar_pos).ne', Real.log_pow,
        add_mul, Real.exp_add]
      congr 2; push_cast; ring
    rw [hA_pow] at hinv_le; exact (hinv_le.trans_eq (by ring))
  set C_lyap := (416 : ℝ) * 64 * Real.sqrt σ ^ 3
  have hC_lyap_pos : 0 < C_lyap := by dsimp [C_lyap]; positivity
  set C := 24 * C_lyap * B_arg ^ ν
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, ν, hν_pos, ?_⟩
  intro x y mEst htraj hgeom hsep hinit t
  set xStar := minimizer f
  by_cases hx0 : x 0 = xStar
  · have hzero_all : ∀ k : ℕ, x k = xStar ∧ y k = xStar := by
      obtain ⟨hy0, hy_step, hx_step, _, _, _, _, _⟩ :=
        (isNagFreeTrajectory_def L f LBar x y mEst).mp htraj
      intro k; induction k with
      | zero => exact ⟨hx0, hy0.trans hx0⟩
      | succ k ih =>
        have hyk1 : y (k + 1) = xStar := by
          rw [hy_step k, nagFreeDescentStep_apply, ih.1, hf.gradient_minimizer, smul_zero, sub_zero]
        have hxk1 : x (k + 1) = xStar := by
          rw [hx_step k, nagFreeExtrapStep_apply, hyk1, ih.2, sub_self, smul_zero, add_zero]
        exact ⟨hxk1, hyk1⟩
    rw [(hzero_all (t + 1)).1, hx0, sub_self, norm_zero, mul_zero]
  · obtain ⟨hy0, hy_step, hx_step, hant, hm0_le, hm_pos_all, hm_drop, _⟩ :=
      (isNagFreeTrajectory_def L f LBar x y mEst).mp htraj
    obtain ⟨_, hm_lb, hm_dec⟩ := satisfiesGeometricUpdate_iff.mp hgeom
    obtain ⟨hω, _⟩ := (hasInitialModeBound_def ω f xStar (x 0)).mp hinit
    have hSym := hq.isSymmetric_hessianOp_at xStar
    have hgrad_eq := hq.grad_eq_hessianOp_sub hf
    have heig_mem : ∀ i : Fin d, hessianEigenvalues f xStar i ∈ Icc m L :=
      fun i ↦ hf.hessianEigenvalues_mem_Icc (hq.differentiable_grad xStar) i
    have hone_sw_after : ∀ T_s : ℕ, mEst T_s ≤ (1 + δm) * m →
        ∀ k₁ k₂ : ℕ, T_s ≤ k₁ → k₁ < k₂ →
          mEst (k₁ + 1) < mEst k₁ → ¬ (mEst (k₂ + 1) < mEst k₂) := by
      intro T_s hTs k₁ k₂ hk₁ hk₁₂ hlt₁ hlt₂
      have hk₁_ub : mEst k₁ ≤ γ * m :=
        (hant hk₁).trans (hTs.trans (mul_le_mul_of_nonneg_right (by linarith) hm.le))
      have hk₁1_le_m : mEst (k₁ + 1) ≤ m := by
        have := (hm_dec k₁ hlt₁).2
        calc mEst (k₁ + 1) ≤ mEst k₁ / γ := this
          _ ≤ (γ * m) / γ := div_le_div_of_nonneg_right hk₁_ub hγ0.le
          _ = m := mul_div_cancel_left₀ m hγ0.ne'
      have hk₂_le_m : mEst k₂ ≤ m := (hant (by omega : k₁ + 1 ≤ k₂)).trans hk₁1_le_m
      obtain ⟨hne₂, hclt₂, _⟩ := hm_drop k₂ hlt₂
      linarith [(hf.effectiveCurvature_mem_Icc hne₂).1]
    have hlyap_from : ∀ T_s : ℕ, 1 ≤ T_s → T_s ≤ t + 1 → mEst T_s ≤ (1 + δm) * m →
        ‖x (t + 1) - xStar‖ ≤
          (416 / δσ ^ 3) * r₁ ^ (t + 1 - T_s) *
            Real.sqrt (∑ i : Fin d, modeNormSq (modeState f xStar x i T_s)) := by
      intro T_s hTs1 hTs_le hTs_m
      have hmode : ∀ i : Fin d,
          modeNormSq (modeState f xStar x i (t + 1)) ≤
            (416 / δσ ^ 3) ^ 2 * (r₁ ^ 2) ^ (t + 1 - T_s) *
              modeNormSq (modeState f xStar x i T_s) := fun i ↦
        modeState_lyap_at_most_one_switch hant hr_half hr_lt1.le hδσ_pos hδσ_le1 hTs_le
          (fun k hk ↦ modeState_succ_eq_companionMat hSym hgrad_eq LBar hy_step hx_step i
            (hTs1.trans (Finset.mem_Ico.mp hk).1))
          (fun k hk ↦ nagSpectralRadius_le_quadSigma_rate hm hmL hLLBar hγ hδm_pos (hm_lb k)
            ((hant (Finset.mem_Ico.mp hk).1).trans hTs_m) ((hant (Nat.zero_le k)).trans hm0_le)
            (heig_mem i))
          (hone_sw_after T_s hTs_m)
      have hsum_ub := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hmode i)
      rw [← Finset.mul_sum, sum_modeNormSq_modeState_succ] at hsum_ub
      have hnorm_sq : ‖x (t + 1) - xStar‖ ^ 2 ≤
          ((416 / δσ ^ 3) * r₁ ^ (t + 1 - T_s) *
            Real.sqrt (∑ i : Fin d, modeNormSq (modeState f xStar x i T_s))) ^ 2 := by
        have hS_nn : 0 ≤ ∑ i : Fin d, modeNormSq (modeState f xStar x i T_s) :=
          Finset.sum_nonneg fun _ _ ↦ modeNormSq_nonneg _
        rw [mul_pow, mul_pow, Real.sq_sqrt hS_nn, ← pow_mul, mul_comm (t + 1 - T_s) 2, pow_mul]
        linarith [sq_nonneg ‖x t - xStar‖]
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
        ((Real.sqrt_le_sqrt hnorm_sq).trans_eq (Real.sqrt_sq (by positivity)))
    have hM3_κ : (416 / δσ ^ 3) * Real.sqrt κBar = C_lyap * κBar ^ 2 := by
      have h416 : 416 / δσ ^ 3 = 416 * 64 * s_σκ ^ 3 := by
        dsimp [δσ]; field_simp [hs_pos.ne']; ring
      have hs3 : s_σκ ^ 3 * Real.sqrt κBar = Real.sqrt σ ^ 3 * κBar ^ 2 := by
        dsimp [s_σκ]; rw [Real.sqrt_mul (show 0 ≤ σ by linarith), mul_pow]
        calc Real.sqrt σ ^ 3 * Real.sqrt κBar ^ 3 * Real.sqrt κBar =
            Real.sqrt σ ^ 3 * (Real.sqrt κBar ^ 2) ^ 2 := by ring
          _ = Real.sqrt σ ^ 3 * κBar ^ 2 := by rw [Real.sq_sqrt hκBar_pos.le]
      rw [h416]; dsimp [C_lyap]; linear_combination 416 * 64 * hs3
    have hκ_comb : κBar ^ 2 * κBar ^ (2 * ν) = κBar ^ (2 * (1 + ν)) := by
      rw [Real.rpow_def_of_pos hκBar_pos, Real.rpow_def_of_pos hκBar_pos,
        ← Real.exp_log (sq_pos_of_pos hκBar_pos), Real.log_pow, ← Real.exp_add]
      congr 1; push_cast; ring
    by_cases hm0_small : mEst 0 ≤ (1 + δm) * m
    · have hl := hlyap_from 1 le_rfl (by omega) ((hant (Nat.zero_le 1)).trans hm0_small)
      have hX1_sum : ∑ i : Fin d, modeNormSq (modeState f xStar x i 1) ≤
          2 * ‖x 0 - xStar‖ ^ 2 := by
        have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
          modeNormSq_modeState_one_le hSym hgrad_eq hLBar hy0 hy_step hx_step
            ⟨hm_pos_all 0, hm0_le.trans hLLBar.le⟩
            ⟨hm.le.trans (heig_mem i).1, (heig_mem i).2.trans hLLBar.le⟩
        rwa [← Finset.mul_sum, sum_eigenCoord_sq_eq_norm_sq] at h1
      have hX1_sqrt : Real.sqrt (∑ i : Fin d, modeNormSq (modeState f xStar x i 1)) ≤
          2 * Real.sqrt κBar * ‖x 0 - xStar‖ := by
        have hle4 : 2 * ‖x 0 - xStar‖ ^ 2 ≤ (2 * Real.sqrt κBar * ‖x 0 - xStar‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hκBar_pos.le]
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        exact (Real.sqrt_le_sqrt (hX1_sum.trans hle4)).trans_eq (Real.sqrt_sq (by positivity))
      rw [Nat.add_sub_cancel] at hl
      have hr_pow : r₁ ^ t ≤ r₂ ^ t := pow_le_pow_left₀ hr₁_pos.le hr₁_le_r₂ t
      have hBν_ge1 : 1 ≤ B_arg ^ ν := by
        rw [Real.rpow_def_of_pos hB_pos]
        exact Real.one_le_exp (mul_nonneg (Real.log_nonneg (by linarith)) hν_pos.le)
      have hκ_ν_ge1 : 1 ≤ κBar ^ (2 * ν) := by
        rw [Real.rpow_def_of_pos hκBar_pos]
        exact Real.one_le_exp (mul_nonneg (Real.log_nonneg (by linarith)) (by positivity))
      calc
        ‖x (t + 1) - xStar‖ ≤
            (416 / δσ ^ 3) * r₂ ^ t * (2 * Real.sqrt κBar * ‖x 0 - xStar‖) :=
          hl.trans (mul_le_mul (mul_le_mul_of_nonneg_left hr_pow (by positivity))
            hX1_sqrt (Real.sqrt_nonneg _) (by positivity))
        _ = 2 * ((416 / δσ ^ 3) * Real.sqrt κBar) * r₂ ^ t * ‖x 0 - xStar‖ := by ring
        _ = 2 * C_lyap * κBar ^ 2 * r₂ ^ t * ‖x 0 - xStar‖ := by rw [hM3_κ]; ring
        _ ≤ C * κBar ^ (2 * (1 + ν)) * r₂ ^ t * ‖x 0 - xStar‖ := by
          rw [← hκ_comb]
          have hcoef_le : 2 * C_lyap * κBar ^ 2 ≤
              (24 * C_lyap * B_arg ^ ν) * (κBar ^ 2 * κBar ^ (2 * ν)) := by
            have h1 : 2 ≤ 24 * B_arg ^ ν * κBar ^ (2 * ν) := by
              calc (2 : ℝ) ≤ 24 * 1 * 1 := by norm_num
                _ ≤ 24 * B_arg ^ ν * κBar ^ (2 * ν) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hBν_ge1 (by norm_num))
                    hκ_ν_ge1 zero_le_one (by positivity)
            linarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg hC_lyap_pos.le (sq_nonneg κBar))]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcoef_le (pow_nonneg hr₂_pos.le t)) (norm_nonneg _)
    · push Not at hm0_small
      have hmEst_T₀ : mEst T₀ ≤ (1 + δm) * m := by
        have harg_le : 4 * (L / m) ^ 2 * M₁ * ω / δu ≤ A_arg := by
          dsimp [A_arg]
          have h4_le_B : 4 * M₁ * ω / δu ≤ B_arg := le_max_right _ _
          have hκ_sq : (L / m) ^ 2 ≤ κBar ^ 2 :=
            pow_le_pow_left₀ (div_nonneg hL.le hm.le) hκ_lt_κBar.le 2
          calc
            4 * (L / m) ^ 2 * M₁ * ω / δu = (4 * M₁ * ω / δu) * (L / m) ^ 2 := by ring
            _ ≤ B_arg * κBar ^ 2 :=
              mul_le_mul h4_le_B hκ_sq (sq_nonneg _) hB_pos.le
        have hsum_le_ν : ∑ j ∈ Finset.range (Nat.floor (Real.logb γ ((L / m) / (1 + δm))) + 1),
            1 / (1 + αPhi * m * (1 + δl) * (γ ^ j - 1)) ≤ ν :=
          quadratic_tau_bound hγ (mul_pos hαPhi_pos hm)
            (le_mul_of_one_le_right (mul_nonneg hαPhi_pos.le hm.le) (by linarith)) _
        have hτ_le_T₀ : (-Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r₁) *
            (∑ j ∈ Finset.range (Nat.floor (Real.logb γ ((L / m) / (1 + δm))) + 1),
              1 / (1 + αPhi * m * (1 + δl) * (γ ^ j - 1))) ≤ (T₀ : ℝ) := by
          by_cases harg1 : 4 * (L / m) ^ 2 * M₁ * ω / δu ≤ 1
          · have hlog_np : Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) ≤ 0 :=
              Real.log_nonpos (by positivity) harg1
            have h1_np : -Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r₁ ≤ 0 := by
              rw [show -Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r₁ =
                Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) / (-Real.log r₁) by ring]
              exact div_nonpos_of_nonpos_of_nonneg hlog_np hnlr₁.le
            have hsum_nn : 0 ≤ ∑ j ∈ Finset.range
                (Nat.floor (Real.logb γ ((L / m) / (1 + δm))) + 1),
                1 / (1 + αPhi * m * (1 + δl) * (γ ^ j - 1)) :=
              Finset.sum_nonneg fun j _ ↦ div_nonneg zero_le_one
                (by have : 1 ≤ γ ^ j := one_le_pow₀ hγ1.le; positivity)
            exact (mul_nonpos_of_nonpos_of_nonneg h1_np hsum_nn).trans (Nat.cast_nonneg T₀)
          · push Not at harg1
            have hlog_le := Real.log_le_log (by linarith) harg_le
            have hc_le : -Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r₁ ≤
                Real.log A_arg / (-Real.log r₁) := by
              rw [show -Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r₁ =
                Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) / (-Real.log r₁) by ring]
              exact div_le_div_of_nonneg_right hlog_le hnlr₁.le
            have hsum_nn : 0 ≤ ∑ j ∈ Finset.range
                (Nat.floor (Real.logb γ ((L / m) / (1 + δm))) + 1),
                1 / (1 + αPhi * m * (1 + δl) * (γ ^ j - 1)) :=
              Finset.sum_nonneg fun j _ ↦ div_nonneg zero_le_one
                (by have : 1 ≤ γ ^ j := one_le_pow₀ hγ1.le; positivity)
            exact (mul_le_mul hc_le hsum_le_ν hsum_nn (div_pos hlogA_pos hnlr₁).le).trans
              (Nat.le_ceil τ_up)
        exact (hreach hr₀_le_r₁ hr₁_lt1 htraj hgeom hsep hinit hx0 T₀ hτ_le_T₀).2
      set HitSet := (Finset.range (T₀ + 1)).filter (fun k ↦ mEst k ≤ (1 + δm) * m)
      have hHit_ne : HitSet.Nonempty :=
        ⟨T₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self T₀), hmEst_T₀⟩⟩
      set Th := HitSet.min' hHit_ne
      have hTh_mem : Th ∈ HitSet := Finset.min'_mem HitSet hHit_ne
      have hTh_le_T₀ : Th ≤ T₀ := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hTh_mem).1; omega
      have hTh_m : mEst Th ≤ (1 + δm) * m := (Finset.mem_filter.mp hTh_mem).2
      have hTh_ge1 : 1 ≤ Th := by
        by_contra h0; have hEq0 : Th = 0 := by omega
        rw [hEq0] at hTh_m; linarith
      have hbefore_Th : ∀ k < Th, m ≤ mEst k := fun k hk ↦ by
        have hk_not : k ∉ HitSet := fun hin ↦ by
          have := Finset.min'_le HitSet k hin; omega
        have hk_gt : (1 + δm) * m < mEst k := by
          by_contra hle; push Not at hle
          exact hk_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩)
        exact (by linarith [mul_pos hδm_pos hm] : m ≤ (1 + δm) * m).trans hk_gt.le
      have hxk_before : ∀ k ≤ Th, ‖x k - xStar‖ ≤ 6 * Real.sqrt κBar * ‖x 0 - xStar‖ := by
        intro k hk
        rcases k with _ | j
        · have h1le : 1 ≤ 6 * Real.sqrt κBar := by
            have : 1 ≤ Real.sqrt κBar := by
              rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
            linarith
          exact le_mul_of_one_le_left (norm_nonneg _) h1le
        · have hyj := norm_y_sub_minimizer_sq_le hf hLLBar.le htraj j
            (fun u hu ↦ hbefore_Th u (by omega))
          have hyj1 := norm_y_sub_minimizer_sq_le hf hLLBar.le htraj (j + 1)
            (fun u hu ↦ hbefore_Th u (by omega))
          have hgd_le1 : gdRate κBar ≤ 1 := by
            rw [gdRate_apply]; exact (div_le_one hκBar_pos).mpr (by linarith)
          have hgd_nn : 0 ≤ gdRate κBar := by
            rw [gdRate_apply]; exact div_nonneg (by linarith) hκBar_pos.le
          have hy_ub : ∀ n : ℕ, ‖y n - xStar‖ ^ 2 ≤
              4 * κBar * gdRate κBar ^ n * ‖x 0 - xStar‖ ^ 2 →
              ‖y n - xStar‖ ≤ 2 * Real.sqrt κBar * ‖x 0 - xStar‖ := fun n hn ↦ by
            have hp1 : gdRate κBar ^ n ≤ 1 := pow_le_one₀ hgd_nn hgd_le1
            have h1 : ‖y n - xStar‖ ^ 2 ≤ (2 * Real.sqrt κBar * ‖x 0 - xStar‖) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hκBar_pos.le]
              calc ‖y n - xStar‖ ^ 2 ≤ 4 * κBar * gdRate κBar ^ n * ‖x 0 - xStar‖ ^ 2 := hn
                _ ≤ 4 * κBar * 1 * ‖x 0 - xStar‖ ^ 2 :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hp1 (by positivity)) (sq_nonneg _)
                _ = 2 ^ 2 * κBar * ‖x 0 - xStar‖ ^ 2 := by ring
            exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
              ((Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity)))
          have hyj_b := hy_ub j hyj
          have hyj1_b := hy_ub (j + 1) hyj1
          rw [hx_step j, nagFreeExtrapStep_apply,
            show y (j + 1) + nagFreeMomentum LBar (mEst j) • (y (j + 1) - y j) - xStar =
              (1 + nagFreeMomentum LBar (mEst j)) • (y (j + 1) - xStar) -
                nagFreeMomentum LBar (mEst j) • (y j - xStar) by module]
          have hβ0 := nagFreeMomentum_nonneg ((hant (Nat.zero_le j)).trans (hm0_le.trans hLLBar.le))
          have hβ1 := (nagFreeMomentum_lt_one LBar (hm_pos_all j)).le
          have htri := (norm_sub_le _ _).trans (add_le_add
            (by rw [norm_smul, Real.norm_of_nonneg (by linarith)]
                exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg (y (j + 1) - xStar)) :
              ‖(1 + nagFreeMomentum LBar (mEst j)) • (y (j + 1) - xStar)‖ ≤
                2 * ‖y (j + 1) - xStar‖)
            (by rw [norm_smul, Real.norm_of_nonneg hβ0]
                exact mul_le_mul_of_nonneg_right hβ1 (norm_nonneg (y j - xStar)) :
              ‖nagFreeMomentum LBar (mEst j) • (y j - xStar)‖ ≤ 1 * ‖y j - xStar‖))
          linarith
      by_cases ht_before : t + 1 ≤ Th
      · have hxt1 := hxk_before (t + 1) ht_before
        have hr_t_T₀ : (r₁ ^ t)⁻¹ ≤ (r₁ ^ T₀)⁻¹ :=
          inv_anti₀ (pow_pos hr₁_pos T₀)
            (pow_le_pow_of_le_one hr₁_pos.le hr₁_lt1.le (by omega : t ≤ T₀))
        have hr_cancel : 1 = (r₁ ^ t)⁻¹ * r₁ ^ t := (inv_mul_cancel₀ (pow_pos hr₁_pos t).ne').symm
        have hr_pow : r₁ ^ t ≤ r₂ ^ t := pow_le_pow_left₀ hr₁_pos.le hr₁_le_r₂ t
        have hsqrt_le : Real.sqrt κBar ≤ C_lyap * κBar ^ 2 := by
          have hsq1 : Real.sqrt κBar ≤ κBar ^ 2 := by
            have h1 : 1 ≤ Real.sqrt κBar := by
              rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
            have hsq_le_k : Real.sqrt κBar ≤ κBar := by
              calc Real.sqrt κBar = 1 * Real.sqrt κBar := (one_mul _).symm
                _ ≤ Real.sqrt κBar * Real.sqrt κBar :=
                  mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
                _ = κBar := Real.mul_self_sqrt hκBar_pos.le
            exact hsq_le_k.trans
              (by rw [sq]; exact le_mul_of_one_le_left hκBar_pos.le (by linarith))
          have hc1 : 1 ≤ C_lyap := by
            dsimp [C_lyap]
            have : 1 ≤ Real.sqrt σ ^ 3 := one_le_pow₀
              (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith))
            linarith
          exact hsq1.trans (le_mul_of_one_le_left (sq_nonneg _) hc1)
        calc
          ‖x (t + 1) - xStar‖ ≤ 6 * Real.sqrt κBar * 1 * ‖x 0 - xStar‖ := by linarith
          _ = 6 * Real.sqrt κBar * (r₁ ^ t)⁻¹ * r₁ ^ t * ‖x 0 - xStar‖ := by
            rw [hr_cancel]; ring
          _ ≤ 6 * (C_lyap * κBar ^ 2) * (2 * B_arg ^ ν * κBar ^ (2 * ν)) *
                r₂ ^ t * ‖x 0 - xStar‖ := by
            have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left (a := (6 : ℝ)) hsqrt_le (by norm_num))
              (hr_t_T₀.trans hr₁_T₀_inv) (inv_nonneg.mpr (pow_nonneg hr₁_pos.le t)) (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hm1 hr_pow (pow_nonneg hr₁_pos.le t) (by positivity)) (norm_nonneg _)
          _ = 12 * C_lyap * B_arg ^ ν * (κBar ^ 2 * κBar ^ (2 * ν)) *
                r₂ ^ t * ‖x 0 - xStar‖ := by ring
          _ ≤ C * κBar ^ (2 * (1 + ν)) * r₂ ^ t * ‖x 0 - xStar‖ := by
            rw [hκ_comb]; dsimp [C]
            have hnn : 0 ≤ C_lyap * B_arg ^ ν * κBar ^ (2 * (1 + ν)) *
                r₂ ^ t * ‖x 0 - xStar‖ := by positivity
            linarith
      · push Not at ht_before
        have hl := hlyap_from Th hTh_ge1 ht_before.le hTh_m
        have hXTh_sqrt : Real.sqrt (∑ i : Fin d, modeNormSq (modeState f xStar x i Th)) ≤
            12 * Real.sqrt κBar * ‖x 0 - xStar‖ := by
          obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hTh_ge1
          rw [hj, sum_modeNormSq_modeState_succ]
          have h1 := hxk_before j (by omega)
          have h2 := hxk_before (j + 1) (by omega)
          have hsq : ‖x j - xStar‖ ^ 2 + ‖x (j + 1) - xStar‖ ^ 2 ≤
              (12 * Real.sqrt κBar * ‖x 0 - xStar‖) ^ 2 := by
            have hs1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
            have hs2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
            linarith [sq_nonneg (6 * Real.sqrt κBar * ‖x 0 - xStar‖)]
          exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
        have hr_split : r₁ ^ (t + 1 - Th) ≤ (r₁ ^ T₀)⁻¹ * r₂ ^ t := by
          have h1 : r₁ ^ (t + 1 - Th) = (r₁ ^ Th)⁻¹ * r₁ ^ (t + 1) := by
            rw [show r₁ ^ (t + 1) = r₁ ^ Th * r₁ ^ (t + 1 - Th) by
              rw [← pow_add, Nat.add_sub_of_le ht_before.le],
              inv_mul_cancel_left₀ (pow_pos hr₁_pos Th).ne']
          have hinv_le : (r₁ ^ Th)⁻¹ ≤ (r₁ ^ T₀)⁻¹ :=
            inv_anti₀ (pow_pos hr₁_pos T₀) (pow_le_pow_of_le_one hr₁_pos.le hr₁_lt1.le hTh_le_T₀)
          have hp_le : r₁ ^ (t + 1) ≤ r₂ ^ t :=
            (pow_le_pow_of_le_one hr₁_pos.le hr₁_lt1.le (Nat.le_succ t)).trans
              (pow_le_pow_left₀ hr₁_pos.le hr₁_le_r₂ t)
          rw [h1]
          exact mul_le_mul hinv_le hp_le (pow_nonneg hr₁_pos.le _)
            (inv_nonneg.mpr (pow_nonneg hr₁_pos.le T₀))
        calc
          ‖x (t + 1) - xStar‖ ≤
              (416 / δσ ^ 3) * ((r₁ ^ T₀)⁻¹ * r₂ ^ t) *
                (12 * Real.sqrt κBar * ‖x 0 - xStar‖) :=
            hl.trans (mul_le_mul (mul_le_mul_of_nonneg_left hr_split (by positivity))
              hXTh_sqrt (Real.sqrt_nonneg _) (by positivity))
          _ = 12 * ((416 / δσ ^ 3) * Real.sqrt κBar) * (r₁ ^ T₀)⁻¹ *
                r₂ ^ t * ‖x 0 - xStar‖ := by ring
          _ ≤ 12 * (C_lyap * κBar ^ 2) * (2 * B_arg ^ ν * κBar ^ (2 * ν)) *
                r₂ ^ t * ‖x 0 - xStar‖ := by
            rw [hM3_κ]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hr₁_T₀_inv (by positivity))
                (pow_nonneg hr₂_pos.le t))
              (norm_nonneg _)
          _ = C * (κBar ^ 2 * κBar ^ (2 * ν)) * r₂ ^ t * ‖x 0 - xStar‖ := by
            dsimp [C]; ring
          _ = C * κBar ^ (2 * (1 + ν)) * r₂ ^ t * ‖x 0 - xStar‖ := by rw [hκ_comb]

/-- Quadratic local acceleration: accelerated iterate convergence
of NAG-free on strongly convex quadratic objectives `f ∈ \mathcal{S}(L, m)` for `L / m ≥ 4` and
`\gamma ≥ 2`. -/
theorem quadratic_local_acceleration {d : ℕ} [NeZero d]
    {L m LBar γ δm δu : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (hq : IsQuadraticObjective f)
    (hκ : 4 ≤ L / m) (hLLBar : L < LBar) (hγ : 2 ≤ γ)
    (hδu : 0 < δu) (hδu_lt : δu < min δm (1 / 2)) (hδm_le : δm ≤ γ - 1)
    {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ}
    (htraj : IsNagFreeTrajectory L f LBar x y mEst)
    (hgeom : SatisfiesGeometricUpdate m γ mEst)
    (hsep : SatisfiesEigenvalueSeparation L m f (minimizer f) mEst)
    (hinit : SatisfiesInitialModeBound f (minimizer f) (x 0)) :
    ∃ C > (0 : ℝ), ∃ ν > (0 : ℝ), ∀ t : ℕ,
      ‖x (t + 1) - minimizer f‖ ≤
        C * (LBar / m) ^ (2 * (1 + ν)) *
          accRate (2 * quadSigma γ δm δu (LBar / m) * (LBar / m)) ^ t *
          ‖x 0 - minimizer f‖ := by
  obtain ⟨δLam, hδLam_sep⟩ :=
    (satisfiesEigenvalueSeparation_def L m f (minimizer f) mEst).mp hsep
  obtain ⟨ω, hω_init⟩ := (satisfiesInitialModeBound_def f (minimizer f) (x 0)).mp hinit
  obtain ⟨C, hC, ν, hν, hmain⟩ :=
    quadratic_local_acceleration_uniform (δLam := δLam) (ω := ω)
      hf hq hκ hLLBar hγ hδu hδu_lt hδm_le
  exact ⟨C, hC, ν, hν, hmain htraj hgeom hδLam_sep hω_init⟩

/-- Quadratic local acceleration specialized to the geometric-decay
variant `nagFreeGeomX` for `L / m ≥ 4` and `\gamma ≥ 2`. -/
theorem nagFreeGeom_quadratic_local_acceleration {d : ℕ} [NeZero d]
    {L m LBar γ δm δu m₀ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (hq : IsQuadraticObjective f)
    (hκ : 4 ≤ L / m) (hLLBar : L < LBar) (hγ : 2 ≤ γ)
    (hδu : 0 < δu) (hδu_lt : δu < min δm (1 / 2)) (hδm_le : δm ≤ γ - 1)
    (x₀ : EuclideanSpace ℝ (Fin d)) (hm₀ : m₀ ∈ Icc m L)
    (hsep : SatisfiesEigenvalueSeparation L m f (minimizer f) (nagFreeGeomM f LBar γ x₀ m₀))
    (hinit : SatisfiesInitialModeBound f (minimizer f) x₀) :
    ∃ C > (0 : ℝ), ∃ ν > (0 : ℝ), ∀ t : ℕ,
      ‖nagFreeGeomX f LBar γ x₀ m₀ (t + 1) - minimizer f‖ ≤
        C * (LBar / m) ^ (2 * (1 + ν)) *
          accRate (2 * quadSigma γ δm δu (LBar / m) * (LBar / m)) ^ t *
          ‖x₀ - minimizer f‖ := by
  have htraj := (hf.nagFreeGeom_trajectory_and_update LBar (by linarith : 1 < γ) x₀ hm₀).1
  have hgeom := hf.satisfiesGeometricUpdate_nagFreeGeom LBar hγ x₀ hm₀
  have hinit' : SatisfiesInitialModeBound f (minimizer f) (nagFreeGeomX f LBar γ x₀ m₀ 0) := by
    rwa [nagFreeGeomX_zero]
  obtain ⟨C, hC, ν, hν, hmain⟩ :=
    quadratic_local_acceleration hf hq hκ hLLBar hγ hδu hδu_lt hδm_le htraj hgeom hsep hinit'
  refine ⟨C, hC, ν, hν, fun t ↦ ?_⟩
  simpa only [nagFreeGeomX_zero] using hmain t

end

end Papers.arxiv_2506_13033
