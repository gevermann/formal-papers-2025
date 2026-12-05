module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "An iterative approach
   toward hypergeometric accelerations", arXiv:2505.14392, https://arxiv.org/abs/2505.14392.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2505_14392.Defs
public import Papers.arxiv_2505_14392.GammaKernel
public import Papers.arxiv_2505_14392.PochhammerBridge
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.PSeries
import Papers.arxiv_2505_14392.GammaBounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic


/-!
# Section 5 Hypergeometric Accelerations (Part 1: Families 5.1, 5.2, and 5.5)

This module proves under standard Lean axioms the convergence-rate-`4/27` hypergeometric
Wilf–Zeilberger series accelerations and explicit Pochhammer-series specializations for the
first, second, and fifth input families of Section 5 of John M. Campbell,
*An iterative approach toward hypergeometric accelerations* (`arXiv:2505.14392v1`).

## Main declarations

* `Papers.arxiv_2505_14392.sec51KernelPoly`, `Papers.arxiv_2505_14392.sec5_1_acceleration`,
  `Papers.arxiv_2505_14392.sec5_1_hasSum_of_term_eq`: rational-denominator bivariate acceleration
  of convergence rate `4/27` (`sec5Input1`).
* `Papers.arxiv_2505_14392.sec52KernelPoly`, `Papers.arxiv_2505_14392.sec5_2_acceleration`,
  `Papers.arxiv_2505_14392.sec5_2_hasSum_of_term_eq`: mixed-sign upper-parameter acceleration of
  convergence rate `4/27` (`sec5Input2`).
* `Papers.arxiv_2505_14392.sec5_5_acceleration`,
  `Papers.arxiv_2505_14392.sec5_5_hasSum_of_term_eq`: unshifted-first-denominator acceleration of
  convergence rate `4/27` (`sec5Input5`).

## Source correspondence

* Section 5 (`IterativeV227.tex`, lines 2415–2450, 2480–2493): `sec5_1_acceleration`,
  `sec5_2_acceleration`, `sec5_5_acceleration` and their Pochhammer specializations
  (supporting Examples 95, 96, and 99).
-/

public section

namespace Papers.arxiv_2505_14392

open Filter Topology

/-! ### Internal trajectory, polynomial-growth, and Pochhammer helpers -/

private theorem ne_neg_nat_of_add_ne_zero {x : ℝ} (hx : ∀ m : ℕ, x + m ≠ 0) :
    ∀ m : ℕ, x ≠ -m := fun m hm ↦ hx m (by linarith)

private theorem shift_add_ne_zero {x : ℝ} (hx : ∀ m : ℕ, x + m ≠ 0) (i : ℕ) :
    ∀ m : ℕ, x + i + m ≠ 0 := fun m ↦ by
  simpa [Nat.cast_add, add_assoc] using hx (i + m)

private theorem sub_nat_add_ne_zero_of_ne_int {x : ℝ} (hx : ∀ z : ℤ, x ≠ z) (i m : ℕ) :
    x - i + m ≠ 0 := fun h0 ↦
  hx ((i : ℤ) - (m : ℤ)) (by push_cast; linarith)

private theorem sub_one_sub_nat_add_ne_zero_of_ne_int {x : ℝ} (hx : ∀ z : ℤ, x ≠ z) (i m : ℕ) :
    x - i - 1 + m ≠ 0 := fun h0 ↦
  hx ((i : ℤ) + 1 - (m : ℤ)) (by push_cast; linarith)

private theorem two_sub_add_ne_zero_of_ne_int {x : ℝ} (hx : ∀ z : ℤ, x ≠ z) (m : ℕ) :
    1 - (x - 1) + m ≠ 0 := fun h0 ↦
  hx ((2 : ℤ) + (m : ℤ)) (by push_cast; linarith)

private theorem prod_lin (α β : ℝ) (hα : α ≠ 0) (j : ℕ) :
    (∏ i ∈ Finset.range j, (β + α * (i : ℝ))) = α ^ j * pochhammer (β / α) j := by
  simpa [add_comm β] using prod_range_linear_eq_pow_mul_pochhammer β hα j

private theorem prod_lin1 (β : ℝ) (j : ℕ) :
    (∏ i ∈ Finset.range j, (β + (i : ℝ))) = pochhammer β j := by
  simpa using prod_lin 1 β one_ne_zero j

private theorem gamma_div_ne_zero {z₁ z₂ x₁ x₂ : ℝ}
    (hz₁ : ∀ m : ℕ, z₁ + m ≠ 0) (hz₂ : ∀ m : ℕ, z₂ + m ≠ 0)
    (hx₁ : ∀ m : ℕ, x₁ + m ≠ 0) (hx₂ : ∀ m : ℕ, x₂ + m ≠ 0) :
    Real.Gamma z₁ * Real.Gamma z₂ / (Real.Gamma x₁ * Real.Gamma x₂) ≠ 0 :=
  div_ne_zero
    (mul_ne_zero (Real.Gamma_ne_zero (ne_neg_nat_of_add_ne_zero hz₁))
      (Real.Gamma_ne_zero (ne_neg_nat_of_add_ne_zero hz₂)))
    (mul_ne_zero (Real.Gamma_ne_zero (ne_neg_nat_of_add_ne_zero hx₁))
      (Real.Gamma_ne_zero (ne_neg_nat_of_add_ne_zero hx₂)))

private theorem gammaKernelTerm_zero_ne_zero {u₁ u₂ l₁ l₂ : ℝ}
    (hu₁ : ∀ m : ℕ, u₁ + m ≠ 0) (hu₂ : ∀ m : ℕ, u₂ + m ≠ 0)
    (hl₁ : ∀ m : ℕ, l₁ + m ≠ 0) (hl₂ : ∀ m : ℕ, l₂ + m ≠ 0) :
    gammaKernelTerm u₁ u₂ l₁ l₂ 0 ≠ 0 := by
  rw [gammaKernelTerm_def]
  simp only [Nat.cast_zero, add_zero]
  exact mul_ne_zero
    (mul_ne_zero
      (mul_ne_zero (Real.Gamma_ne_zero (ne_neg_nat_of_add_ne_zero hu₁))
        (Real.Gamma_ne_zero (ne_neg_nat_of_add_ne_zero hu₂)))
      (inv_ne_zero (Real.Gamma_ne_zero (ne_neg_nat_of_add_ne_zero hl₁))))
    (inv_ne_zero (Real.Gamma_ne_zero (ne_neg_nat_of_add_ne_zero hl₂)))

private theorem val_eq_div_gammaKernelTerm_zero {u₁ u₂ l₁ l₂ K B : ℝ}
    (hu₁ : ∀ m : ℕ, u₁ + m ≠ 0) (hu₂ : ∀ m : ℕ, u₂ + m ≠ 0)
    (hl₁ : ∀ m : ℕ, l₁ + m ≠ 0) (hl₂ : ∀ m : ℕ, l₂ + m ≠ 0) :
    K * (Real.Gamma l₁ * Real.Gamma l₂ / (Real.Gamma u₁ * Real.Gamma u₂) * B) =
      K * (B / gammaKernelTerm u₁ u₂ l₁ l₂ 0) := by
  have gu₁ := Real.Gamma_ne_zero (ne_neg_nat_of_add_ne_zero hu₁)
  have gu₂ := Real.Gamma_ne_zero (ne_neg_nat_of_add_ne_zero hu₂)
  have gl₁ := Real.Gamma_ne_zero (ne_neg_nat_of_add_ne_zero hl₁)
  have gl₂ := Real.Gamma_ne_zero (ne_neg_nat_of_add_ne_zero hl₂)
  rw [gammaKernelTerm_def]
  simp only [Nat.cast_zero, add_zero]
  field_simp [gu₁, gu₂, gl₁, gl₂]

private theorem eventually_gammaKernelTerm_zero_ne_zero {u₁ u₂ : ℕ → ℝ} (l₁ l₂ : ℝ)
    {dl₁ dl₂ : ℕ} (hdl₁ : 1 ≤ dl₁) (hdl₂ : 1 ≤ dl₂)
    (hu₁ : ∀ i m : ℕ, u₁ i + m ≠ 0) (hu₂ : ∀ i m : ℕ, u₂ i + m ≠ 0) :
    ∀ᶠ i : ℕ in atTop,
      gammaKernelTerm (u₁ i) (u₂ i) (l₁ + dl₁ * i) (l₂ + dl₂ * i) 0 ≠ 0 := by
  obtain ⟨M, hM⟩ := exists_nat_gt (max (1 - l₁) (1 - l₂))
  filter_upwards [eventually_ge_atTop M] with i hi
  have hi' : (M : ℝ) ≤ i := by exact_mod_cast hi
  have hd1 : (1 : ℝ) ≤ dl₁ := by exact_mod_cast hdl₁
  have hd2 : (1 : ℝ) ≤ dl₂ := by exact_mod_cast hdl₂
  have hm1 : (i : ℝ) ≤ dl₁ * i := by nlinarith
  have hm2 : (i : ℝ) ≤ dl₂ * i := by nlinarith
  have h1 : 1 - l₁ < i := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hM hi')
  have h2 : 1 - l₂ < i := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hM hi')
  exact gammaKernelTerm_zero_ne_zero (hu₁ i) (hu₂ i)
    (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
    (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])

private def EventualPolyBound (f : ℕ → ℝ) : Prop :=
  ∃ D : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop, |f j| ≤ C * (1 + (j : ℝ)) ^ D

private theorem EventualPolyBound.congr {f g : ℕ → ℝ} (hf : EventualPolyBound f)
    (heq : ∀ j : ℕ, g j = f j) : EventualPolyBound g := by
  rcases hf with ⟨D, C, hC, hf⟩
  exact ⟨D, C, hC, hf.mono fun j hj ↦ by rwa [heq j]⟩

private theorem epb_const (c : ℝ) : EventualPolyBound (fun _ ↦ c) :=
  ⟨0, |c|, abs_nonneg c, Eventually.of_forall fun _ ↦ by simp⟩

private theorem epb_nat : EventualPolyBound (fun j : ℕ ↦ (j : ℝ)) :=
  ⟨1, 1, zero_le_one, Eventually.of_forall fun j ↦ by
    rw [abs_of_nonneg (Nat.cast_nonneg j)]; linarith⟩

private theorem EventualPolyBound.add {f g : ℕ → ℝ}
    (hf : EventualPolyBound f) (hg : EventualPolyBound g) :
    EventualPolyBound (fun j ↦ f j + g j) := by
  rcases hf with ⟨D₁, C₁, hC₁, hf⟩
  rcases hg with ⟨D₂, C₂, hC₂, hg⟩
  refine ⟨max D₁ D₂, C₁ + C₂, by positivity, ?_⟩
  filter_upwards [hf, hg] with j hj1 hj2
  have h1 : (1 + (j : ℝ)) ^ D₁ ≤ (1 + (j : ℝ)) ^ max D₁ D₂ :=
    pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) (le_max_left _ _)
  have h2 : (1 + (j : ℝ)) ^ D₂ ≤ (1 + (j : ℝ)) ^ max D₁ D₂ :=
    pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) (le_max_right _ _)
  calc |f j + g j| ≤ |f j| + |g j| := abs_add_le _ _
    _ ≤ C₁ * (1 + (j : ℝ)) ^ D₁ + C₂ * (1 + (j : ℝ)) ^ D₂ := add_le_add hj1 hj2
    _ ≤ C₁ * (1 + (j : ℝ)) ^ max D₁ D₂ + C₂ * (1 + (j : ℝ)) ^ max D₁ D₂ := by gcongr
    _ = (C₁ + C₂) * (1 + (j : ℝ)) ^ max D₁ D₂ := by ring

private theorem EventualPolyBound.neg {f : ℕ → ℝ} (hf : EventualPolyBound f) :
    EventualPolyBound (fun j ↦ -f j) := by
  rcases hf with ⟨D, C, hC, hf⟩
  exact ⟨D, C, hC, hf.mono fun j hj ↦ by rwa [abs_neg]⟩

private theorem EventualPolyBound.sub {f g : ℕ → ℝ}
    (hf : EventualPolyBound f) (hg : EventualPolyBound g) :
    EventualPolyBound (fun j ↦ f j - g j) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

private theorem EventualPolyBound.mul {f g : ℕ → ℝ}
    (hf : EventualPolyBound f) (hg : EventualPolyBound g) :
    EventualPolyBound (fun j ↦ f j * g j) := by
  rcases hf with ⟨D₁, C₁, hC₁, hf⟩
  rcases hg with ⟨D₂, C₂, hC₂, hg⟩
  refine ⟨D₁ + D₂, C₁ * C₂, by positivity, ?_⟩
  filter_upwards [hf, hg] with j hj1 hj2
  rw [abs_mul, pow_add]
  calc |f j| * |g j|
      ≤ (C₁ * (1 + (j : ℝ)) ^ D₁) * (C₂ * (1 + (j : ℝ)) ^ D₂) :=
        mul_le_mul hj1 hj2 (abs_nonneg _) (by positivity)
    _ = C₁ * C₂ * ((1 + (j : ℝ)) ^ D₁ * (1 + (j : ℝ)) ^ D₂) := by ring

private theorem EventualPolyBound.pow {f : ℕ → ℝ} (hf : EventualPolyBound f) (k : ℕ) :
    EventualPolyBound (fun j ↦ f j ^ k) := by
  induction k with
  | zero => simpa using epb_const 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

private theorem epb_lin (β α : ℝ) : EventualPolyBound (fun j : ℕ ↦ β + α * (j : ℝ)) :=
  (epb_const β).add ((epb_const α).mul epb_nat)

private theorem epb_inv_lin (β α : ℝ) (hα : α ≠ 0) :
    EventualPolyBound (fun j : ℕ ↦ (β + α * (j : ℝ))⁻¹) :=
  ⟨0, 2 / |α|, by positivity, (eventually_abs_inv_linear_le β hα).mono fun j hj ↦ by
    simpa [add_comm] using hj⟩

private theorem eventually_abs_mul_le_of_epb {R Q v w : ℕ → ℝ}
    (hw : ∀ᶠ j in atTop, w j ≠ 0) (hQ : ∀ j : ℕ, w j = Q j * v j)
    (hR : EventualPolyBound R) (hQinv : EventualPolyBound (fun j ↦ (Q j)⁻¹)) :
    ∃ D : ℕ, ∃ C : ℝ, ∀ᶠ j in atTop, |R j * v j| ≤ C * (1 + (j : ℝ)) ^ D * |w j| := by
  rcases hR.mul hQinv with ⟨D, C, _, hRQ⟩
  refine ⟨D, C, ?_⟩
  filter_upwards [hw, hRQ] with j hwj hRQj
  have hQne : Q j ≠ 0 := fun h0 ↦ hwj (by rw [hQ j, h0, zero_mul])
  have heq : R j * v j = (R j * (Q j)⁻¹) * w j := by rw [hQ j]; field_simp [hQne]
  rw [heq, abs_mul]
  exact mul_le_mul_of_nonneg_right hRQj (abs_nonneg _)

private theorem hasSum_of_step_and_gauge {S A B w : ℕ → ℝ} {r C₁ C₂ : ℝ} (D₁ D₂ : ℕ)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hrec : ∀ i : ℕ, S i = A i + B i * S (i + 1))
    (hw : ∀ᶠ i in atTop, w i ≠ 0)
    (hratio : Tendsto (fun i : ℕ ↦ |B i * (w (i + 1) / w i)|) atTop (𝓝 r))
    (hS : ∀ᶠ m in atTop, |S m| ≤ C₁ * (1 + (m : ℝ)) ^ D₁ * |w m|)
    (hA : ∀ᶠ j in atTop, |A j| ≤ C₂ * (1 + (j : ℝ)) ^ D₂ * |w j|) :
    HasSum (fun j : ℕ ↦ (∏ i ∈ Finset.range j, B i) * A j) (S 0) := by
  have hit : ∀ k : ℕ, (Nat.succ^[k]) 0 = k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]
  have h1 := tendsto_prod_mul_of_ratio_lt_one hr0 hr1 D₁ hw hratio hS
  have h2 := summable_prod_mul_of_ratio_lt_one hr0 hr1 D₂ hw hratio hA
  simpa only [hit] using hasSum_iterated_recurrence_traj S A B Nat.succ 0
    (fun i ↦ by simp only [Function.iterate_succ_apply', hit]; exact hrec i)
    (by simpa only [hit] using h1) (by simpa only [hit] using h2)

private theorem hasSum_pochhammer_of_accel {accelTerm targetTerm coreTerm : ℕ → ℝ}
    {inputVal P₀ G₀ B K targetVal : ℝ}
    (haccel : HasSum accelTerm inputVal)
    (hP₀ : P₀ ≠ 0) (hG₀ : G₀ ≠ 0)
    (hf₀ : inputVal = P₀ * B)
    (hval : targetVal = K * (B / G₀))
    (hlink : ∀ j : ℕ, accelTerm j = P₀ * (G₀ * coreTerm j))
    (hterm : ∀ j : ℕ, targetTerm j = K * coreTerm j) :
    HasSum targetTerm targetVal := by
  have hsum : (K / (P₀ * G₀)) * inputVal = targetVal := by
    rw [hf₀, hval]; field_simp [hP₀, hG₀]
  rw [← hsum]
  refine (haccel.mul_left (K / (P₀ * G₀))).congr_fun fun j ↦ ?_
  rw [hlink j, hterm j]
  field_simp [hP₀, hG₀]

private theorem exists_quad_bound_gammaKernelSum (u₁ u₂ l₁ l₂ : ℝ) {dl₁ dl₂ : ℕ}
    (hdl₁ : 2 ≤ dl₁) (hl₂ : ∀ᶠ m : ℕ in atTop, u₂ + m ≤ l₂ + dl₂ * m) :
    ∃ C : ℝ, ∀ᶠ m : ℕ in atTop,
      |gammaKernelSum (u₁ + m) (u₂ + m) (l₁ + dl₁ * m) (l₂ + dl₂ * m)| ≤
        C * (1 + (m : ℝ)) ^ 2 *
          |gammaKernelTerm (u₁ + m) (u₂ + m) (l₁ + dl₁ * m) (l₂ + dl₂ * m) 0| := by
  let S₂ : ℝ := ∑' k : ℕ, (1 : ℝ) / (1 + k) ^ 2
  have hS₂ : 0 ≤ S₂ := tsum_nonneg fun k ↦ by positivity
  refine ⟨(|u₁ + 2| + 1) ^ 2 * S₂, ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (max (max (1 - u₁) (1 - u₂)) (u₁ + 2 - l₁))
  filter_upwards [eventually_ge_atTop M, hl₂] with m hm hm_l₂
  have hm' : (M : ℝ) ≤ m := by exact_mod_cast hm
  have hd1 : (2 : ℝ) ≤ dl₁ := by exact_mod_cast hdl₁
  have hm1 : 2 * (m : ℝ) ≤ dl₁ * m := by nlinarith
  have h1 : 1 - u₁ < m := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _))
    (lt_of_lt_of_le hM hm')
  have h2 : 1 - u₂ < m := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _))
    (lt_of_lt_of_le hM hm')
  have h3 : u₁ + 2 - l₁ < m := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hM hm')
  have hquad := abs_gammaKernelSum_le_quad_of_pos (u₁ := u₁ + m) (u₂ := u₂ + m)
    (l₁ := l₁ + dl₁ * m) (l₂ := l₂ + dl₂ * m) (by linarith) (by linarith) (by linarith) hm_l₂
  have hu_le : (u₁ + (m : ℝ) + 2) ^ 2 ≤ (|u₁ + 2| + 1) ^ 2 * (1 + (m : ℝ)) ^ 2 := by
    have hle0 := abs_linear_le_one_add 1 (u₁ + 2) m
    have hle1 : |u₁ + (m : ℝ) + 2| ≤ (|u₁ + 2| + 1) * (1 + (m : ℝ)) := by
      have heq1 : (1 : ℝ) * (m : ℝ) + (u₁ + 2) = u₁ + (m : ℝ) + 2 := by ring
      have heq2 : |(1 : ℝ)| + |u₁ + 2| = |u₁ + 2| + 1 := by norm_num; ring
      rwa [heq1, heq2] at hle0
    rw [← sq_abs (u₁ + m + 2), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hle1 2
  refine hquad.trans ?_
  calc ((u₁ + m + 2) ^ 2 * S₂) *
        |gammaKernelTerm (u₁ + m) (u₂ + m) (l₁ + dl₁ * m) (l₂ + dl₂ * m) 0|
      ≤ (((|u₁ + 2| + 1) ^ 2 * (1 + (m : ℝ)) ^ 2) * S₂) *
          |gammaKernelTerm (u₁ + m) (u₂ + m) (l₁ + dl₁ * m) (l₂ + dl₂ * m) 0| := by gcongr
    _ = ((|u₁ + 2| + 1) ^ 2 * S₂) * (1 + (m : ℝ)) ^ 2 *
          |gammaKernelTerm (u₁ + m) (u₂ + m) (l₁ + dl₁ * m) (l₂ + dl₂ * m) 0| := by ring

/-! ### Section 5.1 rational-denominator acceleration (`sec5Input1`, rate `4/27`) -/

/-- Numerator polynomial along `(u₁ + j, u₂ + j, l₁ + 3j, u₂ + 1 + j)` for `sec5Input1`. -/
def sec51KernelPoly (u₁ u₂ l₁ : ℝ) (j : ℕ) : ℝ :=
  (u₂ + 1 + j) *
    ((l₁ + 1 + 3 * j) *
        ((l₁ + 3 * j) ^ 2 * (l₁ + 1 - u₁ + 2 * j) -
          (l₁ - u₂ + 2 * j) * (u₁ + j)) -
      (l₁ - u₂ + 2 * j) * (l₁ - u₁ + 2 * j) * (l₁ + 1 - u₂ + 2 * j) * (u₁ + j))

/-- Unfolding identity for `sec51KernelPoly`. -/
theorem sec51KernelPoly_def (u₁ u₂ l₁ : ℝ) (j : ℕ) :
    sec51KernelPoly u₁ u₂ l₁ j =
      (u₂ + 1 + j) *
        ((l₁ + 1 + 3 * j) *
            ((l₁ + 3 * j) ^ 2 * (l₁ + 1 - u₁ + 2 * j) -
              (l₁ - u₂ + 2 * j) * (u₁ + j)) -
          (l₁ - u₂ + 2 * j) * (l₁ - u₁ + 2 * j) * (l₁ + 1 - u₂ + 2 * j) * (u₁ + j)) := by rfl

private theorem sec51_eq_kernel {a b c d e f n : ℝ}
    (hu₂ : ∀ m : ℕ, (n + b) / 2 + m ≠ 0) :
    inputSum (sec5Input1 b c d e f) n a =
      ((1 / 2) * Real.Gamma (n + a + f) / Real.Gamma (a + e)) *
        gammaKernelSum (a + e + d) ((n + b) / 2) (n + a + f + c) ((n + b) / 2 + 1) := by
  rw [inputSum_def, gammaKernelSum_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  let y := (n + b) / 2 + k
  have hy0 : y ≠ 0 := hu₂ k
  have hΓy : Real.Gamma y ≠ 0 := Real.Gamma_ne_zero (ne_neg_nat_of_add_ne_zero fun m ↦ by
    simpa [y, add_assoc, ← Nat.cast_add] using hu₂ (k + m))
  have hden : (n + 2 * (k : ℝ) + b)⁻¹ = (1 / 2) * (Real.Gamma y * (Real.Gamma (y + 1))⁻¹) := by
    have h2y : n + 2 * (k : ℝ) + b = 2 * y := by dsimp [y]; ring
    rw [h2y, Real.Gamma_add_one hy0]
    field_simp [hy0, hΓy]
  rw [sec5Input1_def, div_eq_mul_inv, mul_inv, shiftedPochhammer_def, inv_shiftedPochhammer_eq,
    hden, gammaKernelTerm_def, show a + e + ((k : ℝ) + d) = a + e + d + k by ring,
    show n + a + f + ((k : ℝ) + c) = n + a + f + c + k by ring,
    show y + 1 = (n + b) / 2 + 1 + k by dsimp [y]; ring]
  dsimp only [y]
  simp only [div_eq_mul_inv]
  ring

private theorem sec51_poly_fact (a b c d d' e g f : ℝ) :
    a * b * (c * c * d - e * f) - e * g * d' * b * f =
      b * (a * (c ^ 2 * d - e * f) - e * g * d' * f) := by ring

private theorem sec51_mul4_perm (a b c d : ℝ) : a * b * c * d = (a * c) * (b * d) := by ring

private theorem sec51_rec {u₁ u₂ l₁ : ℝ} (hs : 1 < l₁ + 1 - u₁)
    (hu₁ : ∀ m : ℕ, u₁ + m ≠ 0) (hu₂ : ∀ m : ℕ, u₂ + m ≠ 0) (i : ℕ) :
    gammaKernelSum (u₁ + i) (u₂ + i) (l₁ + 3 * i) (u₂ + 1 + i) =
      (sec51KernelPoly u₁ u₂ l₁ i / ((l₁ - u₁ + 2 * i) * (l₁ + 1 - u₁ + 2 * i))) *
        gammaKernelTerm (u₁ + i) (u₂ + i) (l₁ + 2 + 3 * i) (u₂ + 2 + i) 0 +
      ((l₁ - u₂ + 2 * i) * (l₁ + 1 - u₂ + 2 * i)) *
        gammaKernelSum (u₁ + (i + 1 : ℕ)) (u₂ + (i + 1 : ℕ)) (l₁ + 3 * (i + 1 : ℕ))
          (u₂ + 1 + (i + 1 : ℕ)) := by
  have hstep := gammaKernelSum_step_sec51 (u₁ := u₁ + i) (u₂ := u₂ + i) (l₁ := l₁ + 3 * i)
    (by linarith) (shift_add_ne_zero hu₁ i) (shift_add_ne_zero hu₂ i)
  have hs1 : l₁ - u₁ + 2 * (i : ℝ) ≠ 0 := by linarith
  have hs0 : l₁ + 1 - u₁ + 2 * (i : ℝ) ≠ 0 := by linarith
  rw [sec51KernelPoly_def, Nat.cast_succ,
    show u₁ + ((i : ℝ) + 1) = u₁ + i + 1 by ring,
    show u₂ + ((i : ℝ) + 1) = u₂ + i + 1 by ring,
    show l₁ + 3 * ((i : ℝ) + 1) = l₁ + 3 * i + 3 by ring,
    show u₂ + 1 + ((i : ℝ) + 1) = u₂ + i + 2 by ring,
    show u₂ + 1 + (i : ℝ) = u₂ + i + 1 by ring,
    show l₁ + 2 + 3 * (i : ℝ) = l₁ + 3 * i + 2 by ring,
    show u₂ + 2 + (i : ℝ) = u₂ + i + 2 by ring,
    hstep,
    show l₁ + 3 * (i : ℝ) + 1 - (u₁ + i) = l₁ + 1 - u₁ + 2 * i by ring,
    show l₁ + 3 * (i : ℝ) + 1 - (u₂ + i) = l₁ + 1 - u₂ + 2 * i by ring,
    show l₁ + 3 * (i : ℝ) + 1 = l₁ + 1 + 3 * i by ring,
    show l₁ + 3 * (i : ℝ) - (u₁ + i) = l₁ - u₁ + 2 * i by ring,
    show l₁ + 3 * (i : ℝ) - (u₂ + i) = l₁ - u₂ + 2 * i by ring,
    show u₂ + (i : ℝ) + 1 = u₂ + 1 + i by ring]
  congr 1
  · congr 1
    rw [sec51_poly_fact]
  · congr 1
    rw [sec51_mul4_perm, mul_div_cancel_right₀ _ (mul_ne_zero hs1 hs0)]

private theorem sec51_w_eq (u₁ u₂ l₁ : ℝ) (j : ℕ) :
    gammaKernelTerm (u₁ + j) (u₂ + j) (l₁ + 3 * j) (u₂ + 1 + j) 0 =
      ((l₁ + 3 * j) * (l₁ + 1 + 3 * j) * (u₂ + 1 + j)) *
        gammaKernelTerm (u₁ + j) (u₂ + j) (l₁ + 2 + 3 * j) (u₂ + 2 + j) 0 := by
  rw [← mul_gammaKernelTerm_add_l2 (u₁ + j) (u₂ + j) (l₁ + 3 * j) (u₂ + 1 + j) 0,
    ← mul_gammaKernelTerm_add_l1 (u₁ + j) (u₂ + j) (l₁ + 3 * j) (u₂ + 1 + j + 1) 0,
    ← mul_gammaKernelTerm_add_l1 (u₁ + j) (u₂ + j) (l₁ + 3 * j + 1) (u₂ + 1 + j + 1) 0]
  simp only [Nat.cast_zero, add_zero,
    show l₁ + 3 * (j : ℝ) + 1 + 1 = l₁ + 2 + 3 * j by ring,
    show u₂ + 1 + (j : ℝ) + 1 = u₂ + 2 + j by ring]
  ring

private theorem sec51_ratio {u₁ u₂ l₁ : ℝ} (hu₁ : ∀ m : ℕ, u₁ + m ≠ 0)
    (hu₂ : ∀ m : ℕ, u₂ + m ≠ 0)
    (hw : ∀ᶠ i : ℕ in atTop,
      gammaKernelTerm (u₁ + i) (u₂ + i) (l₁ + 3 * i) (u₂ + 1 + i) 0 ≠ 0) :
    Tendsto (fun i : ℕ ↦
      |((l₁ - u₂ + 2 * i) * (l₁ + 1 - u₂ + 2 * i)) *
        (gammaKernelTerm (u₁ + (i + 1 : ℕ)) (u₂ + (i + 1 : ℕ))
            (l₁ + 3 * (i + 1 : ℕ)) (u₂ + 1 + (i + 1 : ℕ)) 0 /
          gammaKernelTerm (u₁ + i) (u₂ + i) (l₁ + 3 * i) (u₂ + 1 + i) 0)|)
      atTop (𝓝 (4 / 27 : ℝ)) := by
  have hlim := ((((tendsto_linear_div_linear 2 (l₁ - u₂) 3 l₁ (by norm_num)).mul
    (tendsto_linear_div_linear 2 (l₁ + 1 - u₂) 3 (l₁ + 1) (by norm_num))).mul
    (tendsto_linear_div_linear 1 u₁ 3 (l₁ + 2) (by norm_num))).mul
    (tendsto_linear_div_linear 1 u₂ 1 (u₂ + 1) (by norm_num))).abs
  rw [show |((2 / 3 * (2 / 3) * (1 / 3) * (1 / 1)) : ℝ)| = 4 / 27 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [hw] with i hwi
  congr 1
  have hw1 : gammaKernelTerm (u₁ + (i + 1 : ℕ)) (u₂ + (i + 1 : ℕ))
        (l₁ + 3 * (i + 1 : ℕ)) (u₂ + 1 + (i + 1 : ℕ)) 0 =
      ((u₁ + i) * (u₂ + i)) *
        gammaKernelTerm (u₁ + i) (u₂ + i) (l₁ + 3 * i + 3) (u₂ + 2 + i) 0 := by
    rw [Nat.cast_succ, show u₁ + ((i : ℝ) + 1) = (u₁ + i) + 1 by ring,
      show u₂ + ((i : ℝ) + 1) = (u₂ + i) + 1 by ring,
      show l₁ + 3 * ((i : ℝ) + 1) = l₁ + 3 * i + 3 by ring,
      show u₂ + 1 + ((i : ℝ) + 1) = u₂ + 2 + i by ring,
      gammaKernelTerm_add_u1 (shift_add_ne_zero hu₁ i 0),
      gammaKernelTerm_add_u2 (shift_add_ne_zero hu₂ i 0)]
    simp only [Nat.cast_zero, add_zero]; ring
  have hv_step : gammaKernelTerm (u₁ + i) (u₂ + i) (l₁ + 2 + 3 * i) (u₂ + 2 + i) 0 =
      (l₁ + 2 + 3 * i) *
        gammaKernelTerm (u₁ + i) (u₂ + i) (l₁ + 3 * i + 3) (u₂ + 2 + i) 0 := by
    rw [← mul_gammaKernelTerm_add_l1 (u₁ + i) (u₂ + i) (l₁ + 2 + 3 * i) (u₂ + 2 + i) 0,
      show l₁ + 2 + 3 * (i : ℝ) + 1 = l₁ + 3 * i + 3 by ring]
    simp only [Nat.cast_zero, add_zero]
  let v' := gammaKernelTerm (u₁ + i) (u₂ + i) (l₁ + 3 * i + 3) (u₂ + 2 + i) 0
  have hv' : v' ≠ 0 := fun h0 ↦
    hwi (by rw [sec51_w_eq, hv_step]; dsimp [v'] at h0; rw [h0]; ring)
  have hw_eq : gammaKernelTerm (u₁ + i) (u₂ + i) (l₁ + 3 * i) (u₂ + 1 + i) 0 =
      ((l₁ + 3 * i) * (l₁ + 1 + 3 * i) * (l₁ + 2 + 3 * i) * (u₂ + 1 + i)) * v' := by
    rw [sec51_w_eq, hv_step]; dsimp [v']; ring
  have hratio_eq : ∀ a₁ a₂ a₃ a₄ d₁ d₂ d₃ d₄ : ℝ,
      (a₁ / d₁) * (a₂ / d₂) * (a₃ / d₃) * (a₄ / d₄) =
        (a₁ * a₂) * ((a₃ * a₄) / (d₁ * d₂ * d₃ * d₄)) := fun _ _ _ _ _ _ _ _ ↦ by ring
  rw [hw1, hw_eq]
  change _ = ((l₁ - u₂ + 2 * i) * (l₁ + 1 - u₂ + 2 * i)) * (((u₁ + i) * (u₂ + i)) * v' /
      (((l₁ + 3 * i) * (l₁ + 1 + 3 * i) * (l₁ + 2 + 3 * i) * (u₂ + 1 + i)) * v'))
  rw [mul_div_mul_right _ _ hv',
    show (2 : ℝ) * i + (l₁ - u₂) = l₁ - u₂ + 2 * i by ring,
    show (2 : ℝ) * i + (l₁ + 1 - u₂) = l₁ + 1 - u₂ + 2 * i by ring,
    show (1 : ℝ) * i + u₁ = u₁ + i by ring,
    show (1 : ℝ) * i + u₂ = u₂ + i by ring,
    show (3 : ℝ) * i + l₁ = l₁ + 3 * i by ring,
    show (3 : ℝ) * i + (l₁ + 1) = l₁ + 1 + 3 * i by ring,
    show (3 : ℝ) * i + (l₁ + 2) = l₁ + 2 + 3 * i by ring,
    show (1 : ℝ) * i + (u₂ + 1) = u₂ + 1 + i by ring]
  exact hratio_eq _ _ _ _ _ _ _ _

private theorem sec51_kernelPoly_epb (u₁ u₂ l₁ : ℝ) :
    EventualPolyBound (fun j ↦ sec51KernelPoly u₁ u₂ l₁ j) := by
  have p1 := epb_lin (u₂ + 1) 1
  have p2 := (epb_lin (l₁ + 1) 3).mul
    ((((epb_lin l₁ 3).pow 2).mul (epb_lin (l₁ + 1 - u₁) 2)).sub
      ((epb_lin (l₁ - u₂) 2).mul (epb_lin u₁ 1)))
  have p3 := (((epb_lin (l₁ - u₂) 2).mul (epb_lin (l₁ - u₁) 2)).mul
    (epb_lin (l₁ + 1 - u₂) 2)).mul (epb_lin u₁ 1)
  exact (p1.mul (p2.sub p3)).congr fun j ↦ by rw [sec51KernelPoly_def]; simp only [one_mul]

private theorem gammaKernelSum_hasSum_sec51 {u₁ u₂ l₁ : ℝ} (hs : 1 < l₁ + 1 - u₁)
    (hu₁ : ∀ m : ℕ, u₁ + m ≠ 0) (hu₂ : ∀ m : ℕ, u₂ + m ≠ 0) :
    HasSum
      (fun j : ℕ ↦
        (∏ i ∈ Finset.range j, (l₁ - u₂ + 2 * i) * (l₁ + 1 - u₂ + 2 * i)) *
          ((sec51KernelPoly u₁ u₂ l₁ j /
              ((l₁ - u₁ + 2 * j) * (l₁ + 1 - u₁ + 2 * j))) *
            gammaKernelTerm (u₁ + j) (u₂ + j) (l₁ + 2 + 3 * j) (u₂ + 2 + j) 0))
      (gammaKernelSum u₁ u₂ l₁ (u₂ + 1)) := by
  have hw : ∀ᶠ i : ℕ in atTop,
      gammaKernelTerm (u₁ + i) (u₂ + i) (l₁ + 3 * i) (u₂ + 1 + i) 0 ≠ 0 := by
    simpa [one_mul] using eventually_gammaKernelTerm_zero_ne_zero (u₁ := fun i ↦ u₁ + i)
      (u₂ := fun i ↦ u₂ + i) l₁ (u₂ + 1) (dl₁ := 3) (dl₂ := 1) (by omega) (by omega)
      (fun i ↦ shift_add_ne_zero hu₁ i) (fun i ↦ shift_add_ne_zero hu₂ i)
  obtain ⟨C₁, hS⟩ := exists_quad_bound_gammaKernelSum u₁ u₂ l₁ (u₂ + 1) (dl₁ := 3) (dl₂ := 1)
    (by omega) (Eventually.of_forall fun m ↦ by push_cast; linarith)
  have hS' : ∀ᶠ m : ℕ in atTop,
      |gammaKernelSum (u₁ + m) (u₂ + m) (l₁ + 3 * m) (u₂ + 1 + m)| ≤
        C₁ * (1 + (m : ℝ)) ^ 2 *
          |gammaKernelTerm (u₁ + m) (u₂ + m) (l₁ + 3 * m) (u₂ + 1 + m) 0| := by
    simpa only [Nat.cast_ofNat, Nat.cast_one, one_mul] using hS
  have hR_epb : EventualPolyBound (fun j : ℕ ↦
      sec51KernelPoly u₁ u₂ l₁ j / ((l₁ - u₁ + 2 * j) * (l₁ + 1 - u₁ + 2 * j))) :=
    ((sec51_kernelPoly_epb u₁ u₂ l₁).mul ((epb_inv_lin (l₁ - u₁) 2 (by norm_num)).mul
      (epb_inv_lin (l₁ + 1 - u₁) 2 (by norm_num)))).congr fun j ↦ by
      simp only [div_eq_mul_inv, mul_inv]
  have hQinv : EventualPolyBound
      (fun j : ℕ ↦ ((l₁ + 3 * j) * (l₁ + 1 + 3 * j) * (u₂ + 1 + j))⁻¹) :=
    (((epb_inv_lin l₁ 3 (by norm_num)).mul (epb_inv_lin (l₁ + 1) 3 (by norm_num))).mul
      (epb_inv_lin (u₂ + 1) 1 (by norm_num))).congr fun j ↦ by simp only [mul_inv, one_mul]
  obtain ⟨D₂, C₂, hA⟩ := eventually_abs_mul_le_of_epb hw (sec51_w_eq u₁ u₂ l₁) hR_epb hQinv
  simpa only [Nat.cast_zero, mul_zero, add_zero] using
    hasSum_of_step_and_gauge 2 D₂ (by norm_num) (by norm_num) (sec51_rec hs hu₁ hu₂) hw
      (sec51_ratio hu₁ hu₂ hw) hS' hA

/-- Pattern `(2, 1)` rational-denominator acceleration for `sec5Input1` with rate `4/27`. -/
theorem sec5_1_acceleration {a b c d e f n : ℝ}
    (hs : 1 < n + f + c + 1 - e - d)
    (hu₁ : ∀ m : ℕ, a + e + d + m ≠ 0) (hu₂ : ∀ m : ℕ, (n + b) / 2 + m ≠ 0) :
    HasSum
      (fun j : ℕ ↦
        ((1 / 2) * Real.Gamma (n + a + f) / Real.Gamma (a + e)) *
          ((∏ i ∈ Finset.range j,
              ((n + 2 * a + 2 * f + 2 * c - b) / 2 + 2 * i) *
                ((n + 2 * a + 2 * f + 2 * c - b + 2) / 2 + 2 * i)) *
            ((sec51KernelPoly (a + e + d) ((n + b) / 2) (n + a + f + c) j /
                ((n + f + c - e - d + 2 * j) * (n + f + c - e - d + 1 + 2 * j))) *
              gammaKernelTerm (a + e + d + j) ((n + b) / 2 + j)
                (n + a + f + c + 2 + 3 * j) ((n + b) / 2 + 2 + j) 0)))
      (inputSum (sec5Input1 b c d e f) n a) := by
  rw [sec51_eq_kernel hu₂]
  refine ((gammaKernelSum_hasSum_sec51 (u₁ := a + e + d) (u₂ := (n + b) / 2)
    (l₁ := n + a + f + c) (by linarith) hu₁ hu₂).mul_left _).congr_fun fun j ↦ ?_
  congr 1; congr 1
  · exact Finset.prod_congr rfl fun i _ ↦ by ring
  · congr 1; congr 1; ring

private theorem rearrange_sec51_poch
    (q1 q2 p0a p0b p1 p2 d1 d2 d3 d4 G₀ kp dl : ℝ) :
    (q1 * (p1 * p2)) *
        ((kp / dl) * (G₀ * q2 * (p0a * p0b / (d1 * d2 * d3 * d4)))) =
      G₀ * ((q1 * q2) * (p0a * p0b * p1 * p2 / (d1 * d2 * d3 * d4)) * (kp / dl)) := by
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Explicit Pochhammer-series specialization of `sec5_1_acceleration` (supporting `l₁ = 0` as in
Example 95). -/
theorem sec5_1_hasSum_of_term_eq {a b c d e f n B K targetVal : ℝ} {targetTerm : ℕ → ℝ}
    (hs : 1 < n + f + c + 1 - e - d)
    (hae : ∀ m : ℕ, a + e + m ≠ 0) (hnaf : ∀ m : ℕ, n + a + f + m ≠ 0)
    (hu₁ : ∀ m : ℕ, a + e + d + m ≠ 0) (hu₂ : ∀ m : ℕ, (n + b) / 2 + m ≠ 0)
    (hl₁ : ∀ m : ℕ, n + a + f + c + 2 + m ≠ 0)
    (hbase : gammaKernelSum (a + e + d) ((n + b) / 2) (n + a + f + c) ((n + b) / 2 + 1) = B)
    (hval : targetVal =
      K * (Real.Gamma (n + a + f + c + 2) * Real.Gamma ((n + b) / 2 + 2) /
        (Real.Gamma (a + e + d) * Real.Gamma ((n + b) / 2)) * B))
    (hterm : ∀ j : ℕ, targetTerm j =
      K * ((4 / 27 : ℝ) ^ j *
        (pochhammer (a + e + d) j * pochhammer ((n + b) / 2) j *
          pochhammer ((n + 2 * a + 2 * f + 2 * c - b) / 4) j *
          pochhammer ((n + 2 * a + 2 * f + 2 * c - b + 2) / 4) j /
          (pochhammer ((n + a + f + c + 2) / 3) j *
            pochhammer ((n + a + f + c + 3) / 3) j *
            pochhammer ((n + a + f + c + 4) / 3) j *
            pochhammer ((n + b) / 2 + 2) j)) *
        (sec51KernelPoly (a + e + d) ((n + b) / 2) (n + a + f + c) j /
          ((n + f + c - e - d + 2 * j) * (n + f + c - e - d + 1 + 2 * j))))) :
    HasSum targetTerm targetVal := by
  let G₀ := gammaKernelTerm (a + e + d) ((n + b) / 2) (n + a + f + c + 2) ((n + b) / 2 + 2) 0
  have hl₂ : ∀ m : ℕ, (n + b) / 2 + 2 + m ≠ 0 := by simpa using shift_add_ne_zero hu₂ 2
  have hP₀ : (1 / 2) * Real.Gamma (n + a + f) / Real.Gamma (a + e) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (Real.Gamma_ne_zero (ne_neg_nat_of_add_ne_zero hnaf)))
      (Real.Gamma_ne_zero (ne_neg_nat_of_add_ne_zero hae))
  refine hasSum_pochhammer_of_accel (sec5_1_acceleration hs hu₁ hu₂)
    hP₀ (gammaKernelTerm_zero_ne_zero hu₁ hu₂ hl₁ hl₂)
    (by rw [sec51_eq_kernel hu₂, hbase])
    (hval.trans (val_eq_div_gammaKernelTerm_zero hu₁ hu₂ hl₁ hl₂)) (fun j ↦ ?_) hterm
  congr 1
  have hpB :
      (∏ i ∈ Finset.range j,
        ((n + 2 * a + 2 * f + 2 * c - b) / 2 + 2 * (i : ℝ)) *
          ((n + 2 * a + 2 * f + 2 * c - b + 2) / 2 + 2 * i)) =
        (4 : ℝ) ^ j *
          (pochhammer ((n + 2 * a + 2 * f + 2 * c - b) / 4) j *
            pochhammer ((n + 2 * a + 2 * f + 2 * c - b + 2) / 4) j) := by
    simp_rw [Finset.prod_mul_distrib,
      prod_lin 2 ((n + 2 * a + 2 * f + 2 * c - b) / 2) (by norm_num),
      prod_lin 2 ((n + 2 * a + 2 * f + 2 * c - b + 2) / 2) (by norm_num)]
    have h4 : (2 : ℝ) ^ j * (2 : ℝ) ^ j = (4 : ℝ) ^ j := by rw [← mul_pow]; norm_num
    rw [show (n + 2 * a + 2 * f + 2 * c - b) / 2 / 2 =
          (n + 2 * a + 2 * f + 2 * c - b) / 4 by ring,
      show (n + 2 * a + 2 * f + 2 * c - b + 2) / 2 / 2 =
          (n + 2 * a + 2 * f + 2 * c - b + 2) / 4 by ring]
    rw [← h4]; ring
  have hTj : gammaKernelTerm (a + e + d + j) ((n + b) / 2 + j)
      (n + a + f + c + 2 + 3 * j) ((n + b) / 2 + 2 + j) 0 =
      G₀ * (1 / 27 : ℝ) ^ j *
        (pochhammer (a + e + d) j * pochhammer ((n + b) / 2) j /
          (pochhammer ((n + a + f + c + 2) / 3) j * pochhammer ((n + a + f + c + 3) / 3) j *
            pochhammer ((n + a + f + c + 4) / 3) j * pochhammer ((n + b) / 2 + 2) j)) := by
    dsimp only [G₀]; rw [gammaKernelTerm_def, gammaKernelTerm_def]
    simp only [Nat.cast_zero, add_zero]
    rw [Gamma_add_nat_eq_mul_pochhammer hu₁ j, Gamma_add_nat_eq_mul_pochhammer hu₂ j,
      inv_Gamma_add_three_mul_nat_eq hl₁ j, inv_Gamma_add_nat_eq hl₂ j,
      show n + a + f + c + 2 + 1 = n + a + f + c + 3 by ring,
      show n + a + f + c + 2 + 2 = n + a + f + c + 4 by ring, one_div_pow]
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hpB, hTj, rearrange_sec51_poch]
  rw [← mul_pow, show (4 : ℝ) * (1 / 27) = 4 / 27 by norm_num]

/-! ### Sections 5.2 and 5.5 accelerations (`sec5Input2` and `sec5Input5`, rate `4/27`) -/

/-- Shared numerator polynomial along `(u₁, u₂, l₁ + 2j, l₂ + j)` for Sections 5.2 and 5.5. -/
def sec52KernelPoly (u₁ u₂ l₁ l₂ : ℝ) (j : ℕ) : ℝ :=
  (l₂ + j) * (l₁ + 1 + 2 * j) *
    ((l₁ + 2 * j) * (l₂ - 1 + j) *
        (l₁ + l₂ - u₁ - u₂ + 3 * j) * (l₁ + l₂ - u₁ - u₂ + 1 + 3 * j) +
      (l₁ - u₁ + 2 * j) * (l₁ - u₂ + 2 * j) *
        ((l₂ - 1 + j) * (l₁ + l₂ - u₁ - u₂ + 1 + 3 * j) +
          (l₁ + 1 - u₁ + 2 * j) * (l₁ + 1 - u₂ + 2 * j)))

/-- Unfolding identity for `sec52KernelPoly`. -/
theorem sec52KernelPoly_def (u₁ u₂ l₁ l₂ : ℝ) (j : ℕ) :
    sec52KernelPoly u₁ u₂ l₁ l₂ j =
      (l₂ + j) * (l₁ + 1 + 2 * j) *
        ((l₁ + 2 * j) * (l₂ - 1 + j) *
            (l₁ + l₂ - u₁ - u₂ + 3 * j) * (l₁ + l₂ - u₁ - u₂ + 1 + 3 * j) +
          (l₁ - u₁ + 2 * j) * (l₁ - u₂ + 2 * j) *
            ((l₂ - 1 + j) * (l₁ + l₂ - u₁ - u₂ + 1 + 3 * j) +
              (l₁ + 1 - u₁ + 2 * j) * (l₁ + 1 - u₂ + 2 * j))) := by rfl

private theorem sec52_rec {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (hu₁ : ∀ m : ℕ, u₁ + m ≠ 0) (hu₂ : ∀ m : ℕ, u₂ + m ≠ 0) (i : ℕ) :
    gammaKernelSum u₁ u₂ (l₁ + 2 * i) (l₂ + i) =
      (sec52KernelPoly u₁ u₂ l₁ l₂ i /
          ((l₁ + l₂ - u₁ - u₂ - 1 + 3 * i) * (l₁ + l₂ - u₁ - u₂ + 3 * i) *
            (l₁ + l₂ - u₁ - u₂ + 1 + 3 * i))) *
        gammaKernelTerm u₁ u₂ (l₁ + 2 + 2 * i) (l₂ + 1 + i) 0 +
      ((l₁ - u₁ + 2 * i) * (l₁ - u₂ + 2 * i) * (l₁ + 1 - u₁ + 2 * i) *
          (l₁ + 1 - u₂ + 2 * i) * (l₂ - u₁ + i) * (l₂ - u₂ + i) /
        ((l₁ + l₂ - u₁ - u₂ - 1 + 3 * i) * (l₁ + l₂ - u₁ - u₂ + 3 * i) *
          (l₁ + l₂ - u₁ - u₂ + 1 + 3 * i))) *
        gammaKernelSum u₁ u₂ (l₁ + 2 * (i + 1 : ℕ)) (l₂ + (i + 1 : ℕ)) := by
  let s := l₁ + l₂ - u₁ - u₂
  have hstep := gammaKernelSum_step_sec52 (u₁ := u₁) (u₂ := u₂) (l₁ := l₁ + 2 * i)
    (l₂ := l₂ + i) (by linarith) hu₁ hu₂
  have hd2 : (l₁ + 2 * i) + (l₂ + i) - u₁ - u₂ + 1 = s + 1 + 3 * i := by dsimp [s]; ring
  have hd1 : (l₁ + 2 * i) + (l₂ + i) - u₁ - u₂ - 1 = s - 1 + 3 * i := by dsimp [s]; ring
  have hd0 : (l₁ + 2 * i) + (l₂ + i) - u₁ - u₂ = s + 3 * i := by dsimp [s]; ring
  rw [hd2, hd1, hd0] at hstep
  rw [sec52KernelPoly_def, Nat.cast_succ,
    show l₁ + 2 * ((i : ℝ) + 1) = l₁ + 2 * i + 2 by ring,
    show l₂ + ((i : ℝ) + 1) = l₂ + i + 1 by ring,
    show l₁ + 2 + 2 * (i : ℝ) = l₁ + 2 * i + 2 by ring,
    show l₂ + 1 + (i : ℝ) = l₂ + i + 1 by ring,
    show l₁ + l₂ - u₁ - u₂ = s from rfl, hstep,
    show l₁ + 2 * (i : ℝ) + 1 - u₁ = l₁ + 1 - u₁ + 2 * i by ring,
    show l₁ + 2 * (i : ℝ) + 1 - u₂ = l₁ + 1 - u₂ + 2 * i by ring,
    show l₁ + 2 * (i : ℝ) + 1 = l₁ + 1 + 2 * i by ring,
    show l₂ + (i : ℝ) - 1 = l₂ - 1 + i by ring,
    show l₁ + 2 * (i : ℝ) - u₁ = l₁ - u₁ + 2 * i by ring,
    show l₁ + 2 * (i : ℝ) - u₂ = l₁ - u₂ + 2 * i by ring,
    show l₂ + (i : ℝ) - u₁ = l₂ - u₁ + i by ring,
    show l₂ + (i : ℝ) - u₂ = l₂ - u₂ + i by ring]

private theorem sec52_w_eq (u₁ u₂ l₁ l₂ : ℝ) (j : ℕ) :
    gammaKernelTerm u₁ u₂ (l₁ + 2 * j) (l₂ + j) 0 =
      ((l₁ + 2 * j) * (l₁ + 1 + 2 * j) * (l₂ + j)) *
        gammaKernelTerm u₁ u₂ (l₁ + 2 + 2 * j) (l₂ + 1 + j) 0 := by
  rw [← mul_gammaKernelTerm_add_l2 u₁ u₂ (l₁ + 2 * j) (l₂ + j) 0,
    ← mul_gammaKernelTerm_add_l1 u₁ u₂ (l₁ + 2 * j) (l₂ + j + 1) 0,
    ← mul_gammaKernelTerm_add_l1 u₁ u₂ (l₁ + 2 * j + 1) (l₂ + j + 1) 0]
  simp only [Nat.cast_zero, add_zero,
    show l₁ + 2 * (j : ℝ) + 1 + 1 = l₁ + 2 + 2 * j by ring,
    show l₂ + (j : ℝ) + 1 = l₂ + 1 + j by ring]
  ring

private theorem sec52_ratio (u₁ u₂ l₁ l₂ : ℝ)
    (hw : ∀ᶠ i : ℕ in atTop, gammaKernelTerm u₁ u₂ (l₁ + 2 * i) (l₂ + i) 0 ≠ 0) :
    Tendsto (fun i : ℕ ↦
      |((l₁ - u₁ + 2 * i) * (l₁ - u₂ + 2 * i) * (l₁ + 1 - u₁ + 2 * i) *
          (l₁ + 1 - u₂ + 2 * i) * (l₂ - u₁ + i) * (l₂ - u₂ + i) /
        ((l₁ + l₂ - u₁ - u₂ - 1 + 3 * i) * (l₁ + l₂ - u₁ - u₂ + 3 * i) *
          (l₁ + l₂ - u₁ - u₂ + 1 + 3 * i))) *
        (gammaKernelTerm u₁ u₂ (l₁ + 2 * (i + 1 : ℕ)) (l₂ + (i + 1 : ℕ)) 0 /
          gammaKernelTerm u₁ u₂ (l₁ + 2 * i) (l₂ + i) 0)|)
      atTop (𝓝 (4 / 27 : ℝ)) := by
  let s := l₁ + l₂ - u₁ - u₂
  have hlim := ((((((tendsto_linear_div_linear 2 (l₁ - u₁) 3 (s - 1) (by norm_num)).mul
    (tendsto_linear_div_linear 2 (l₁ - u₂) 3 s (by norm_num))).mul
    (tendsto_linear_div_linear 2 (l₁ + 1 - u₁) 3 (s + 1) (by norm_num))).mul
    (tendsto_linear_div_linear 2 (l₁ + 1 - u₂) 2 l₁ (by norm_num))).mul
    (tendsto_linear_div_linear 1 (l₂ - u₁) 2 (l₁ + 1) (by norm_num))).mul
    (tendsto_linear_div_linear 1 (l₂ - u₂) 1 l₂ (by norm_num))).abs
  rw [show |((2 / 3 * (2 / 3) * (2 / 3) * (2 / 2) * (1 / 2) * (1 / 1)) : ℝ)| =
    4 / 27 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [hw] with i hwi
  congr 1
  have hw1 : gammaKernelTerm u₁ u₂ (l₁ + 2 * (i + 1 : ℕ)) (l₂ + (i + 1 : ℕ)) 0 =
      gammaKernelTerm u₁ u₂ (l₁ + 2 + 2 * i) (l₂ + 1 + i) 0 := by
    rw [Nat.cast_succ,
      show l₁ + 2 * ((i : ℝ) + 1) = l₁ + 2 + 2 * i by ring,
      show l₂ + ((i : ℝ) + 1) = l₂ + 1 + i by ring]
  have hvi : gammaKernelTerm u₁ u₂ (l₁ + 2 + 2 * i) (l₂ + 1 + i) 0 ≠ 0 :=
    fun h0 ↦ hwi (by rw [sec52_w_eq, h0, mul_zero])
  have hvdiv : gammaKernelTerm u₁ u₂ (l₁ + 2 + 2 * i) (l₂ + 1 + i) 0 /
        (((l₁ + 2 * i) * (l₁ + 1 + 2 * i) * (l₂ + i)) *
          gammaKernelTerm u₁ u₂ (l₁ + 2 + 2 * i) (l₂ + 1 + i) 0) =
      1 / ((l₁ + 2 * i) * (l₁ + 1 + 2 * i) * (l₂ + i)) := by
    simpa using mul_div_mul_right (1 : ℝ) ((l₁ + 2 * i) * (l₁ + 1 + 2 * i) * (l₂ + i)) hvi
  have hratio_eq : ∀ a₁ a₂ a₃ a₄ a₅ a₆ d₁ d₂ d₃ d₄ d₅ d₆ : ℝ,
      (a₁ / d₁) * (a₂ / d₂) * (a₃ / d₃) * (a₄ / d₄) * (a₅ / d₅) * (a₆ / d₆) =
        (a₁ * a₂ * a₃ * a₄ * a₅ * a₆ / (d₁ * d₂ * d₃)) * (1 / (d₄ * d₅ * d₆)) :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ by ring
  rw [hw1, sec52_w_eq u₁ u₂ l₁ l₂ i, hvdiv]
  dsimp only [s]
  rw [show (2 : ℝ) * i + (l₁ - u₁) = l₁ - u₁ + 2 * i by ring,
    show (2 : ℝ) * i + (l₁ - u₂) = l₁ - u₂ + 2 * i by ring,
    show (2 : ℝ) * i + (l₁ + 1 - u₁) = l₁ + 1 - u₁ + 2 * i by ring,
    show (2 : ℝ) * i + (l₁ + 1 - u₂) = l₁ + 1 - u₂ + 2 * i by ring,
    show (1 : ℝ) * i + (l₂ - u₁) = l₂ - u₁ + i by ring,
    show (1 : ℝ) * i + (l₂ - u₂) = l₂ - u₂ + i by ring,
    show (3 : ℝ) * i + (l₁ + l₂ - u₁ - u₂ - 1) = l₁ + l₂ - u₁ - u₂ - 1 + 3 * i by ring,
    show (3 : ℝ) * i + (l₁ + l₂ - u₁ - u₂) = l₁ + l₂ - u₁ - u₂ + 3 * i by ring,
    show (3 : ℝ) * i + (l₁ + l₂ - u₁ - u₂ + 1) = l₁ + l₂ - u₁ - u₂ + 1 + 3 * i by ring,
    show (2 : ℝ) * i + l₁ = l₁ + 2 * i by ring,
    show (2 : ℝ) * i + (l₁ + 1) = l₁ + 1 + 2 * i by ring,
    show (1 : ℝ) * i + l₂ = l₂ + i by ring]
  exact hratio_eq _ _ _ _ _ _ _ _ _ _ _ _

private theorem sec52_kernelPoly_epb (u₁ u₂ l₁ l₂ : ℝ) :
    EventualPolyBound (fun j ↦ sec52KernelPoly u₁ u₂ l₁ l₂ j) := by
  let s := l₁ + l₂ - u₁ - u₂
  have p1 := (epb_lin l₂ 1).mul (epb_lin (l₁ + 1) 2)
  have p2 := (((epb_lin l₁ 2).mul (epb_lin (l₂ - 1) 1)).mul (epb_lin s 3)).mul
    (epb_lin (s + 1) 3)
  have p3 := ((epb_lin (l₁ - u₁) 2).mul (epb_lin (l₁ - u₂) 2)).mul
    (((epb_lin (l₂ - 1) 1).mul (epb_lin (s + 1) 3)).add
      ((epb_lin (l₁ + 1 - u₁) 2).mul (epb_lin (l₁ + 1 - u₂) 2)))
  exact (p1.mul (p2.add p3)).congr fun j ↦ by
    rw [sec52KernelPoly_def, show l₁ + l₂ - u₁ - u₂ = s from rfl]
    simp only [one_mul]

private theorem gammaKernelSum_hasSum_sec52 {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (hu₁ : ∀ m : ℕ, u₁ + m ≠ 0) (hu₂ : ∀ m : ℕ, u₂ + m ≠ 0) :
    HasSum
      (fun j : ℕ ↦
        (∏ i ∈ Finset.range j,
          (l₁ - u₁ + 2 * i) * (l₁ - u₂ + 2 * i) * (l₁ + 1 - u₁ + 2 * i) *
            (l₁ + 1 - u₂ + 2 * i) * (l₂ - u₁ + i) * (l₂ - u₂ + i) /
            ((l₁ + l₂ - u₁ - u₂ - 1 + 3 * i) * (l₁ + l₂ - u₁ - u₂ + 3 * i) *
              (l₁ + l₂ - u₁ - u₂ + 1 + 3 * i))) *
          ((sec52KernelPoly u₁ u₂ l₁ l₂ j /
              ((l₁ + l₂ - u₁ - u₂ - 1 + 3 * j) * (l₁ + l₂ - u₁ - u₂ + 3 * j) *
                (l₁ + l₂ - u₁ - u₂ + 1 + 3 * j))) *
            gammaKernelTerm u₁ u₂ (l₁ + 2 + 2 * j) (l₂ + 1 + j) 0))
      (gammaKernelSum u₁ u₂ l₁ l₂) := by
  have hw : ∀ᶠ i : ℕ in atTop, gammaKernelTerm u₁ u₂ (l₁ + 2 * i) (l₂ + i) 0 ≠ 0 := by
    simpa [one_mul] using eventually_gammaKernelTerm_zero_ne_zero (u₁ := fun _ ↦ u₁)
      (u₂ := fun _ ↦ u₂) l₁ l₂ (dl₁ := 2) (dl₂ := 1) (by omega) (by omega)
      (fun _ ↦ hu₁) (fun _ ↦ hu₂)
  obtain ⟨M₀, C₁, _, hC₁⟩ := exists_uniform_abs_gammaKernelSum_le u₁ u₂ l₁ l₂
    (du₁ := 0) (dl₁ := 2) (dl₂ := 1) (by omega) (by omega) (by omega) hu₂ (fun _ ↦ hu₁)
  have hS : ∀ᶠ m : ℕ in atTop,
      |gammaKernelSum u₁ u₂ (l₁ + 2 * m) (l₂ + m)| ≤
        C₁ * (1 + (m : ℝ)) ^ 0 * |gammaKernelTerm u₁ u₂ (l₁ + 2 * m) (l₂ + m) 0| := by
    filter_upwards [eventually_ge_atTop M₀] with m hm
    simpa [one_mul] using hC₁ m hm
  have hR_epb : EventualPolyBound (fun j : ℕ ↦
      sec52KernelPoly u₁ u₂ l₁ l₂ j /
        ((l₁ + l₂ - u₁ - u₂ - 1 + 3 * j) * (l₁ + l₂ - u₁ - u₂ + 3 * j) *
          (l₁ + l₂ - u₁ - u₂ + 1 + 3 * j))) :=
    ((sec52_kernelPoly_epb u₁ u₂ l₁ l₂).mul
      (((epb_inv_lin (l₁ + l₂ - u₁ - u₂ - 1) 3 (by norm_num)).mul
        (epb_inv_lin (l₁ + l₂ - u₁ - u₂) 3 (by norm_num))).mul
        (epb_inv_lin (l₁ + l₂ - u₁ - u₂ + 1) 3 (by norm_num)))).congr fun j ↦ by
      simp only [div_eq_mul_inv, mul_inv]
  have hQinv : EventualPolyBound (fun j : ℕ ↦ ((l₁ + 2 * j) * (l₁ + 1 + 2 * j) * (l₂ + j))⁻¹) :=
    (((epb_inv_lin l₁ 2 (by norm_num)).mul (epb_inv_lin (l₁ + 1) 2 (by norm_num))).mul
      (epb_inv_lin l₂ 1 (by norm_num))).congr fun j ↦ by simp only [mul_inv, one_mul]
  obtain ⟨D₂, C₂, hA⟩ := eventually_abs_mul_le_of_epb hw (sec52_w_eq u₁ u₂ l₁ l₂) hR_epb hQinv
  simpa only [Nat.cast_zero, mul_zero, add_zero] using
    hasSum_of_step_and_gauge 0 D₂ (by norm_num) (by norm_num) (sec52_rec hs hu₁ hu₂) hw
      (sec52_ratio u₁ u₂ l₁ l₂ hw) hS hA

private theorem rearrange_sec52_poch
    (q1 q2 p1 p2 p3 p4 p5 p6 d1 d2 d3 d4 d5 d6 G₀ kp dl : ℝ) :
    (q1 * (p1 * p2 * p3 * p4 * p5 * p6 / (d1 * d2 * d3))) *
        ((kp / dl) * (G₀ * q2 / (d4 * d5 * d6))) =
      G₀ * ((q1 * q2) *
        (p1 * p2 * p3 * p4 * p5 * p6 / (d1 * d2 * d3 * d4 * d5 * d6)) * (kp / dl)) := by
  simp only [div_eq_mul_inv, mul_inv]; ring

private theorem sec52_prod_poch_norm
    (c1 c2 p1 p2 p3 p4 p5 p6 d1 d2 d3 : ℝ) :
    (c1 * p1 * (c1 * p3) * (c1 * p2) * (c1 * p4) * p5 * p6) /
        ((c2 * d1) * (c2 * d2) * (c2 * d3)) =
      (c1 ^ 4 / c2 ^ 3) * (p1 * p2 * p3 * p4 * p5 * p6 / (d1 * d2 * d3)) := by
  ring

private theorem sec52_gamma_poch_norm
    (U G1 G2 c p1 p2 p3 : ℝ) :
    U * (G1 * (c * p1 * p2)⁻¹) * (G2 * p3⁻¹) =
      U * G1 * G2 * (1 * c⁻¹) * (p1 * p2 * p3)⁻¹ := by
  simp only [mul_inv]; ring

private theorem sec52_kernel_term_eq_poch {u₁ u₂ l₁ l₂ : ℝ}
    (hl₁ : ∀ m : ℕ, l₁ + 2 + m ≠ 0) (hl₂ : ∀ m : ℕ, l₂ + 1 + m ≠ 0) (j : ℕ) :
    (∏ i ∈ Finset.range j,
      (l₁ - u₁ + 2 * (i : ℝ)) * (l₁ - u₂ + 2 * i) * (l₁ + 1 - u₁ + 2 * i) *
        (l₁ + 1 - u₂ + 2 * i) * (l₂ - u₁ + i) * (l₂ - u₂ + i) /
        ((l₁ + l₂ - u₁ - u₂ - 1 + 3 * i) * (l₁ + l₂ - u₁ - u₂ + 3 * i) *
          (l₁ + l₂ - u₁ - u₂ + 1 + 3 * i))) *
      ((sec52KernelPoly u₁ u₂ l₁ l₂ j /
          ((l₁ + l₂ - u₁ - u₂ - 1 + 3 * j) * (l₁ + l₂ - u₁ - u₂ + 3 * j) *
            (l₁ + l₂ - u₁ - u₂ + 1 + 3 * j))) *
        gammaKernelTerm u₁ u₂ (l₁ + 2 + 2 * j) (l₂ + 1 + j) 0) =
    gammaKernelTerm u₁ u₂ (l₁ + 2) (l₂ + 1) 0 *
      ((4 / 27 : ℝ) ^ j *
        (pochhammer ((l₁ - u₁) / 2) j * pochhammer ((l₁ + 1 - u₁) / 2) j *
          pochhammer ((l₁ - u₂) / 2) j * pochhammer ((l₁ + 1 - u₂) / 2) j *
          pochhammer (l₂ - u₁) j * pochhammer (l₂ - u₂) j /
          (pochhammer ((l₁ + l₂ - u₁ - u₂ - 1) / 3) j *
            pochhammer ((l₁ + l₂ - u₁ - u₂) / 3) j *
            pochhammer ((l₁ + l₂ - u₁ - u₂ + 1) / 3) j *
            pochhammer ((l₁ + 2) / 2) j * pochhammer ((l₁ + 3) / 2) j *
            pochhammer (l₂ + 1) j)) *
        (sec52KernelPoly u₁ u₂ l₁ l₂ j /
          ((l₁ + l₂ - u₁ - u₂ - 1 + 3 * j) * (l₁ + l₂ - u₁ - u₂ + 3 * j) *
            (l₁ + l₂ - u₁ - u₂ + 1 + 3 * j)))) := by
  let s := l₁ + l₂ - u₁ - u₂
  let G₀ := gammaKernelTerm u₁ u₂ (l₁ + 2) (l₂ + 1) 0
  have hpB :
      (∏ i ∈ Finset.range j,
        (l₁ - u₁ + 2 * (i : ℝ)) * (l₁ - u₂ + 2 * i) * (l₁ + 1 - u₁ + 2 * i) *
          (l₁ + 1 - u₂ + 2 * i) * (l₂ - u₁ + i) * (l₂ - u₂ + i) /
          ((s - 1 + 3 * i) * (s + 3 * i) * (s + 1 + 3 * i))) =
        (16 / 27 : ℝ) ^ j *
          (pochhammer ((l₁ - u₁) / 2) j * pochhammer ((l₁ + 1 - u₁) / 2) j *
            pochhammer ((l₁ - u₂) / 2) j * pochhammer ((l₁ + 1 - u₂) / 2) j *
            pochhammer (l₂ - u₁) j * pochhammer (l₂ - u₂) j /
            (pochhammer ((s - 1) / 3) j * pochhammer (s / 3) j * pochhammer ((s + 1) / 3) j)) := by
    simp_rw [Finset.prod_div_distrib, Finset.prod_mul_distrib,
      prod_lin 2 (l₁ - u₁) (by norm_num), prod_lin 2 (l₁ - u₂) (by norm_num),
      prod_lin 2 (l₁ + 1 - u₁) (by norm_num), prod_lin 2 (l₁ + 1 - u₂) (by norm_num),
      prod_lin1 (l₂ - u₁), prod_lin1 (l₂ - u₂),
      prod_lin 3 (s - 1) (by norm_num), prod_lin 3 s (by norm_num),
      prod_lin 3 (s + 1) (by norm_num)]
    have hpow : ((2 : ℝ) ^ j) ^ 4 / ((3 : ℝ) ^ j) ^ 3 = (16 / 27 : ℝ) ^ j := by
      rw [← pow_mul, ← pow_mul, mul_comm j 4, mul_comm j 3, pow_mul, pow_mul, ← div_pow]
      norm_num
    rw [sec52_prod_poch_norm ((2 : ℝ) ^ j) ((3 : ℝ) ^ j)
      (pochhammer ((l₁ - u₁) / 2) j) (pochhammer ((l₁ + 1 - u₁) / 2) j)
      (pochhammer ((l₁ - u₂) / 2) j) (pochhammer ((l₁ + 1 - u₂) / 2) j)
      (pochhammer (l₂ - u₁) j) (pochhammer (l₂ - u₂) j)
      (pochhammer ((s - 1) / 3) j) (pochhammer (s / 3) j) (pochhammer ((s + 1) / 3) j), hpow]
  have hTj : gammaKernelTerm u₁ u₂ (l₁ + 2 + 2 * j) (l₂ + 1 + j) 0 =
      G₀ * (1 / 4 : ℝ) ^ j /
        (pochhammer ((l₁ + 2) / 2) j * pochhammer ((l₁ + 3) / 2) j * pochhammer (l₂ + 1) j) := by
    dsimp only [G₀]; rw [gammaKernelTerm_def, gammaKernelTerm_def]
    simp only [Nat.cast_zero, add_zero]
    rw [inv_Gamma_add_two_mul_nat_eq hl₁ j, inv_Gamma_add_nat_eq hl₂ j,
      show l₁ + 2 + 1 = l₁ + 3 by ring, one_div_pow]
    simp only [div_eq_mul_inv]
    exact sec52_gamma_poch_norm _ _ _ ((4 : ℝ) ^ j) _ _ _
  dsimp only [s] at hpB
  rw [hpB, hTj, rearrange_sec52_poch, ← mul_pow,
    show (16 / 27 : ℝ) * (1 / 4) = 4 / 27 by norm_num]

private theorem sec52_eq_kernel {a b c d e f n : ℝ}
    (han : ∀ m : ℕ, a - n + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0)
    (hnd : ∀ m : ℕ, n + d + m ≠ 0) (hn : ∀ m : ℕ, n + m ≠ 0) :
    inputSum (sec5Input2 b c d e f) n a =
      (Real.Gamma (n + d) * Real.Gamma n / (Real.Gamma (a - n) * Real.Gamma b)) *
        gammaKernelSum (a - n + f) (b + e) (n + d + a) (n + c) := by
  rw [inputSum_def]; simp_rw [sec5Input2_def]
  exact tsum_shiftedPochhammer_quot_eq_gammaKernelSum f e a c
    (ne_neg_nat_of_add_ne_zero han) (ne_neg_nat_of_add_ne_zero hb)
    (ne_neg_nat_of_add_ne_zero hnd) (ne_neg_nat_of_add_ne_zero hn)

/-- Pattern `(1, 1)` mixed-sign upper acceleration for `sec5Input2` with rate `4/27`. -/
theorem sec5_2_acceleration {a b c d e f n : ℝ}
    (hs : 1 < 3 * n + c + d - b - e - f)
    (han : ∀ m : ℕ, a - n + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0)
    (hnd : ∀ m : ℕ, n + d + m ≠ 0) (hn : ∀ m : ℕ, n + m ≠ 0)
    (hu₁ : ∀ m : ℕ, a - n + f + m ≠ 0) (hu₂ : ∀ m : ℕ, b + e + m ≠ 0) :
    HasSum
      (fun j : ℕ ↦
        (Real.Gamma (n + d) * Real.Gamma n / (Real.Gamma (a - n) * Real.Gamma b)) *
          ((∏ i ∈ Finset.range j,
              (2 * n + d - f + 2 * i) * (n + d + a - b - e + 2 * i) *
                (2 * n + d - f + 1 + 2 * i) * (n + d + a - b - e + 1 + 2 * i) *
                (2 * n - a + c - f + i) * (n + c - b - e + i) /
                ((3 * n + c + d - b - e - f - 1 + 3 * i) *
                  (3 * n + c + d - b - e - f + 3 * i) *
                  (3 * n + c + d - b - e - f + 1 + 3 * i))) *
            ((sec52KernelPoly (a - n + f) (b + e) (n + d + a) (n + c) j /
                ((3 * n + c + d - b - e - f - 1 + 3 * j) *
                  (3 * n + c + d - b - e - f + 3 * j) *
                  (3 * n + c + d - b - e - f + 1 + 3 * j))) *
              gammaKernelTerm (a - n + f) (b + e) (n + d + a + 2 + 2 * j) (n + c + 1 + j) 0)))
      (inputSum (sec5Input2 b c d e f) n a) := by
  rw [sec52_eq_kernel han hb hnd hn]
  refine ((gammaKernelSum_hasSum_sec52 (u₁ := a - n + f) (u₂ := b + e)
    (l₁ := n + d + a) (l₂ := n + c) (by linarith) hu₁ hu₂).mul_left _).congr_fun fun j ↦ ?_
  congr 1; congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show n + d + a - (a - n + f) + 2 * (i : ℝ) = 2 * n + d - f + 2 * i by ring,
      show n + d + a - (b + e) + 2 * (i : ℝ) = n + d + a - b - e + 2 * i by ring,
      show n + d + a + 1 - (a - n + f) + 2 * (i : ℝ) = 2 * n + d - f + 1 + 2 * i by ring,
      show n + d + a + 1 - (b + e) + 2 * (i : ℝ) = n + d + a - b - e + 1 + 2 * i by ring,
      show n + c - (a - n + f) + (i : ℝ) = 2 * n - a + c - f + i by ring,
      show n + c - (b + e) + (i : ℝ) = n + c - b - e + i by ring,
      show n + d + a + (n + c) - (a - n + f) - (b + e) - 1 + 3 * (i : ℝ) =
        3 * n + c + d - b - e - f - 1 + 3 * i by ring,
      show n + d + a + (n + c) - (a - n + f) - (b + e) + 3 * (i : ℝ) =
        3 * n + c + d - b - e - f + 3 * i by ring,
      show n + d + a + (n + c) - (a - n + f) - (b + e) + 1 + 3 * (i : ℝ) =
        3 * n + c + d - b - e - f + 1 + 3 * i by ring]
  · rw [show n + d + a + (n + c) - (a - n + f) - (b + e) - 1 + 3 * (j : ℝ) =
        3 * n + c + d - b - e - f - 1 + 3 * j by ring,
      show n + d + a + (n + c) - (a - n + f) - (b + e) + 3 * (j : ℝ) =
        3 * n + c + d - b - e - f + 3 * j by ring,
      show n + d + a + (n + c) - (a - n + f) - (b + e) + 1 + 3 * (j : ℝ) =
        3 * n + c + d - b - e - f + 1 + 3 * j by ring]

/-- Explicit Pochhammer-series specialization of `sec5_2_acceleration`. -/
theorem sec5_2_hasSum_of_term_eq {a b c d e f n B K targetVal : ℝ} {targetTerm : ℕ → ℝ}
    (hs : 1 < 3 * n + c + d - b - e - f)
    (han : ∀ m : ℕ, a - n + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0)
    (hnd : ∀ m : ℕ, n + d + m ≠ 0) (hn : ∀ m : ℕ, n + m ≠ 0)
    (hu₁ : ∀ m : ℕ, a - n + f + m ≠ 0) (hu₂ : ∀ m : ℕ, b + e + m ≠ 0)
    (hl₁ : ∀ m : ℕ, n + d + a + 2 + m ≠ 0) (hl₂ : ∀ m : ℕ, n + c + 1 + m ≠ 0)
    (hbase : gammaKernelSum (a - n + f) (b + e) (n + d + a) (n + c) = B)
    (hval : targetVal =
      K * (Real.Gamma (n + d + a + 2) * Real.Gamma (n + c + 1) /
        (Real.Gamma (a - n + f) * Real.Gamma (b + e)) * B))
    (hterm : ∀ j : ℕ, targetTerm j =
      K * ((4 / 27 : ℝ) ^ j *
        (pochhammer ((2 * n + d - f) / 2) j * pochhammer ((2 * n + d - f + 1) / 2) j *
          pochhammer ((n + d + a - b - e) / 2) j * pochhammer ((n + d + a - b - e + 1) / 2) j *
          pochhammer (2 * n - a + c - f) j * pochhammer (n + c - b - e) j /
          (pochhammer ((3 * n + c + d - b - e - f - 1) / 3) j *
            pochhammer ((3 * n + c + d - b - e - f) / 3) j *
            pochhammer ((3 * n + c + d - b - e - f + 1) / 3) j *
            pochhammer ((n + d + a + 2) / 2) j * pochhammer ((n + d + a + 3) / 2) j *
            pochhammer (n + c + 1) j)) *
        (sec52KernelPoly (a - n + f) (b + e) (n + d + a) (n + c) j /
          ((3 * n + c + d - b - e - f - 1 + 3 * j) *
            (3 * n + c + d - b - e - f + 3 * j) *
            (3 * n + c + d - b - e - f + 1 + 3 * j))))) :
    HasSum targetTerm targetVal := by
  refine hasSum_pochhammer_of_accel (sec5_2_acceleration hs han hb hnd hn hu₁ hu₂)
    (gamma_div_ne_zero hnd hn han hb) (gammaKernelTerm_zero_ne_zero hu₁ hu₂ hl₁ hl₂)
    (by rw [sec52_eq_kernel han hb hnd hn, hbase])
    (hval.trans (val_eq_div_gammaKernelTerm_zero hu₁ hu₂ hl₁ hl₂)) (fun j ↦ ?_) hterm
  congr 1
  have h := sec52_kernel_term_eq_poch (u₁ := a - n + f) (u₂ := b + e)
    (l₁ := n + d + a) (l₂ := n + c) hl₁ hl₂ j
  refine Eq.trans ?_ (Eq.trans h ?_)
  · congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [show 2 * n + d - f + 2 * (i : ℝ) = n + d + a - (a - n + f) + 2 * i by ring,
        show n + d + a - b - e + 2 * (i : ℝ) = n + d + a - (b + e) + 2 * i by ring,
        show 2 * n + d - f + 1 + 2 * (i : ℝ) = n + d + a + 1 - (a - n + f) + 2 * i by ring,
        show n + d + a - b - e + 1 + 2 * (i : ℝ) = n + d + a + 1 - (b + e) + 2 * i by ring,
        show 2 * n - a + c - f + (i : ℝ) = n + c - (a - n + f) + i by ring,
        show n + c - b - e + (i : ℝ) = n + c - (b + e) + i by ring,
        show 3 * n + c + d - b - e - f - 1 + 3 * (i : ℝ) =
          n + d + a + (n + c) - (a - n + f) - (b + e) - 1 + 3 * i by ring,
        show 3 * n + c + d - b - e - f + 3 * (i : ℝ) =
          n + d + a + (n + c) - (a - n + f) - (b + e) + 3 * i by ring,
        show 3 * n + c + d - b - e - f + 1 + 3 * (i : ℝ) =
          n + d + a + (n + c) - (a - n + f) - (b + e) + 1 + 3 * i by ring]
    · rw [show 3 * n + c + d - b - e - f - 1 + 3 * (j : ℝ) =
          n + d + a + (n + c) - (a - n + f) - (b + e) - 1 + 3 * j by ring,
        show 3 * n + c + d - b - e - f + 3 * (j : ℝ) =
          n + d + a + (n + c) - (a - n + f) - (b + e) + 3 * j by ring,
        show 3 * n + c + d - b - e - f + 1 + 3 * (j : ℝ) =
          n + d + a + (n + c) - (a - n + f) - (b + e) + 1 + 3 * j by ring]
  · congr 1
    rw [show (n + d + a - (a - n + f)) / 2 = (2 * n + d - f) / 2 by ring,
      show (n + d + a + 1 - (a - n + f)) / 2 = (2 * n + d - f + 1) / 2 by ring,
      show (n + d + a - (b + e)) / 2 = (n + d + a - b - e) / 2 by ring,
      show (n + d + a + 1 - (b + e)) / 2 = (n + d + a - b - e + 1) / 2 by ring,
      show n + c - (a - n + f) = 2 * n - a + c - f by ring,
      show n + c - (b + e) = n + c - b - e by ring,
      show (n + d + a + (n + c) - (a - n + f) - (b + e) - 1) / 3 =
        (3 * n + c + d - b - e - f - 1) / 3 by ring,
      show (n + d + a + (n + c) - (a - n + f) - (b + e)) / 3 =
        (3 * n + c + d - b - e - f) / 3 by ring,
      show (n + d + a + (n + c) - (a - n + f) - (b + e) + 1) / 3 =
        (3 * n + c + d - b - e - f + 1) / 3 by ring,
      show n + d + a + (n + c) - (a - n + f) - (b + e) - 1 + 3 * (j : ℝ) =
        3 * n + c + d - b - e - f - 1 + 3 * j by ring,
      show n + d + a + (n + c) - (a - n + f) - (b + e) + 3 * (j : ℝ) =
        3 * n + c + d - b - e - f + 3 * j by ring,
      show n + d + a + (n + c) - (a - n + f) - (b + e) + 1 + 3 * (j : ℝ) =
        3 * n + c + d - b - e - f + 1 + 3 * j by ring]

private theorem sec55_eq_kernel {a b c d e f n : ℝ}
    (hd : ∀ m : ℕ, d + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0)
    (hna : ∀ m : ℕ, n + a + m ≠ 0) (hn : ∀ m : ℕ, n + m ≠ 0) :
    inputSum (sec5Input5 b c d e f) n a =
      (Real.Gamma (n + a) * Real.Gamma n / (Real.Gamma d * Real.Gamma b)) *
        gammaKernelSum (d + f) (b + e) (n + a) (n + c) := by
  rw [inputSum_def]
  have heq : ∀ k : ℕ, sec5Input5 b c d e f n k a =
      shiftedPochhammer d (k + f) * shiftedPochhammer b (k + e) /
        (shiftedPochhammer (n + a) (k + 0) * shiftedPochhammer n (k + c)) := by
    intro k; rw [sec5Input5_def, add_zero]
  simp_rw [heq]
  simpa only [add_zero] using tsum_shiftedPochhammer_quot_eq_gammaKernelSum f e 0 c
    (ne_neg_nat_of_add_ne_zero hd) (ne_neg_nat_of_add_ne_zero hb)
    (ne_neg_nat_of_add_ne_zero hna) (ne_neg_nat_of_add_ne_zero hn)

/-- Pattern `(1, 1)` unshifted-first-denominator acceleration for `sec5Input5` with rate `4/27`. -/
theorem sec5_5_acceleration {a b c d e f n : ℝ}
    (hs : 1 < 2 * n + a + c - b - d - e - f)
    (hd : ∀ m : ℕ, d + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0)
    (hna : ∀ m : ℕ, n + a + m ≠ 0) (hn : ∀ m : ℕ, n + m ≠ 0)
    (hu₁ : ∀ m : ℕ, d + f + m ≠ 0) (hu₂ : ∀ m : ℕ, b + e + m ≠ 0) :
    HasSum
      (fun j : ℕ ↦
        (Real.Gamma (n + a) * Real.Gamma n / (Real.Gamma d * Real.Gamma b)) *
          ((∏ i ∈ Finset.range j,
              (n + a - d - f + 2 * i) * (n + a - b - e + 2 * i) *
                (n + a - d - f + 1 + 2 * i) * (n + a - b - e + 1 + 2 * i) *
                (n + c - d - f + i) * (n + c - b - e + i) /
                ((2 * n + a + c - b - d - e - f - 1 + 3 * i) *
                  (2 * n + a + c - b - d - e - f + 3 * i) *
                  (2 * n + a + c - b - d - e - f + 1 + 3 * i))) *
            ((sec52KernelPoly (d + f) (b + e) (n + a) (n + c) j /
                ((2 * n + a + c - b - d - e - f - 1 + 3 * j) *
                  (2 * n + a + c - b - d - e - f + 3 * j) *
                  (2 * n + a + c - b - d - e - f + 1 + 3 * j))) *
              gammaKernelTerm (d + f) (b + e) (n + a + 2 + 2 * j) (n + c + 1 + j) 0)))
      (inputSum (sec5Input5 b c d e f) n a) := by
  rw [sec55_eq_kernel hd hb hna hn]
  refine ((gammaKernelSum_hasSum_sec52 (u₁ := d + f) (u₂ := b + e)
    (l₁ := n + a) (l₂ := n + c) (by linarith) hu₁ hu₂).mul_left _).congr_fun fun j ↦ ?_
  congr 1; congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show n + a - (d + f) + 2 * (i : ℝ) = n + a - d - f + 2 * i by ring,
      show n + a - (b + e) + 2 * (i : ℝ) = n + a - b - e + 2 * i by ring,
      show n + a + 1 - (d + f) + 2 * (i : ℝ) = n + a - d - f + 1 + 2 * i by ring,
      show n + a + 1 - (b + e) + 2 * (i : ℝ) = n + a - b - e + 1 + 2 * i by ring,
      show n + c - (d + f) + (i : ℝ) = n + c - d - f + i by ring,
      show n + c - (b + e) + (i : ℝ) = n + c - b - e + i by ring,
      show n + a + (n + c) - (d + f) - (b + e) - 1 + 3 * (i : ℝ) =
        2 * n + a + c - b - d - e - f - 1 + 3 * i by ring,
      show n + a + (n + c) - (d + f) - (b + e) + 3 * (i : ℝ) =
        2 * n + a + c - b - d - e - f + 3 * i by ring,
      show n + a + (n + c) - (d + f) - (b + e) + 1 + 3 * (i : ℝ) =
        2 * n + a + c - b - d - e - f + 1 + 3 * i by ring]
  · rw [show n + a + (n + c) - (d + f) - (b + e) - 1 + 3 * (j : ℝ) =
        2 * n + a + c - b - d - e - f - 1 + 3 * j by ring,
      show n + a + (n + c) - (d + f) - (b + e) + 3 * (j : ℝ) =
        2 * n + a + c - b - d - e - f + 3 * j by ring,
      show n + a + (n + c) - (d + f) - (b + e) + 1 + 3 * (j : ℝ) =
        2 * n + a + c - b - d - e - f + 1 + 3 * j by ring]

/-- Explicit Pochhammer-series specialization of `sec5_5_acceleration`. -/
theorem sec5_5_hasSum_of_term_eq {a b c d e f n B K targetVal : ℝ} {targetTerm : ℕ → ℝ}
    (hs : 1 < 2 * n + a + c - b - d - e - f)
    (hd : ∀ m : ℕ, d + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0)
    (hna : ∀ m : ℕ, n + a + m ≠ 0) (hn : ∀ m : ℕ, n + m ≠ 0)
    (hu₁ : ∀ m : ℕ, d + f + m ≠ 0) (hu₂ : ∀ m : ℕ, b + e + m ≠ 0)
    (hl₁ : ∀ m : ℕ, n + a + 2 + m ≠ 0) (hl₂ : ∀ m : ℕ, n + c + 1 + m ≠ 0)
    (hbase : gammaKernelSum (d + f) (b + e) (n + a) (n + c) = B)
    (hval : targetVal =
      K * (Real.Gamma (n + a + 2) * Real.Gamma (n + c + 1) /
        (Real.Gamma (d + f) * Real.Gamma (b + e)) * B))
    (hterm : ∀ j : ℕ, targetTerm j =
      K * ((4 / 27 : ℝ) ^ j *
        (pochhammer ((n + a - d - f) / 2) j * pochhammer ((n + a - d - f + 1) / 2) j *
          pochhammer ((n + a - b - e) / 2) j * pochhammer ((n + a - b - e + 1) / 2) j *
          pochhammer (n + c - d - f) j * pochhammer (n + c - b - e) j /
          (pochhammer ((2 * n + a + c - b - d - e - f - 1) / 3) j *
            pochhammer ((2 * n + a + c - b - d - e - f) / 3) j *
            pochhammer ((2 * n + a + c - b - d - e - f + 1) / 3) j *
            pochhammer ((n + a + 2) / 2) j * pochhammer ((n + a + 3) / 2) j *
            pochhammer (n + c + 1) j)) *
        (sec52KernelPoly (d + f) (b + e) (n + a) (n + c) j /
          ((2 * n + a + c - b - d - e - f - 1 + 3 * j) *
            (2 * n + a + c - b - d - e - f + 3 * j) *
            (2 * n + a + c - b - d - e - f + 1 + 3 * j))))) :
    HasSum targetTerm targetVal := by
  refine hasSum_pochhammer_of_accel (sec5_5_acceleration hs hd hb hna hn hu₁ hu₂)
    (gamma_div_ne_zero hna hn hd hb) (gammaKernelTerm_zero_ne_zero hu₁ hu₂ hl₁ hl₂)
    (by rw [sec55_eq_kernel hd hb hna hn, hbase])
    (hval.trans (val_eq_div_gammaKernelTerm_zero hu₁ hu₂ hl₁ hl₂)) (fun j ↦ ?_) hterm
  congr 1
  have h := sec52_kernel_term_eq_poch (u₁ := d + f) (u₂ := b + e)
    (l₁ := n + a) (l₂ := n + c) hl₁ hl₂ j
  refine Eq.trans ?_ (Eq.trans h ?_)
  · congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [show n + a - d - f + 2 * (i : ℝ) = n + a - (d + f) + 2 * i by ring,
        show n + a - b - e + 2 * (i : ℝ) = n + a - (b + e) + 2 * i by ring,
        show n + a - d - f + 1 + 2 * (i : ℝ) = n + a + 1 - (d + f) + 2 * i by ring,
        show n + a - b - e + 1 + 2 * (i : ℝ) = n + a + 1 - (b + e) + 2 * i by ring,
        show n + c - d - f + (i : ℝ) = n + c - (d + f) + i by ring,
        show n + c - b - e + (i : ℝ) = n + c - (b + e) + i by ring,
        show 2 * n + a + c - b - d - e - f - 1 + 3 * (i : ℝ) =
          n + a + (n + c) - (d + f) - (b + e) - 1 + 3 * i by ring,
        show 2 * n + a + c - b - d - e - f + 3 * (i : ℝ) =
          n + a + (n + c) - (d + f) - (b + e) + 3 * i by ring,
        show 2 * n + a + c - b - d - e - f + 1 + 3 * (i : ℝ) =
          n + a + (n + c) - (d + f) - (b + e) + 1 + 3 * i by ring]
    · rw [show 2 * n + a + c - b - d - e - f - 1 + 3 * (j : ℝ) =
          n + a + (n + c) - (d + f) - (b + e) - 1 + 3 * j by ring,
        show 2 * n + a + c - b - d - e - f + 3 * (j : ℝ) =
          n + a + (n + c) - (d + f) - (b + e) + 3 * j by ring,
        show 2 * n + a + c - b - d - e - f + 1 + 3 * (j : ℝ) =
          n + a + (n + c) - (d + f) - (b + e) + 1 + 3 * j by ring]
  · congr 1
    rw [show (n + a - (d + f)) / 2 = (n + a - d - f) / 2 by ring,
      show (n + a + 1 - (d + f)) / 2 = (n + a - d - f + 1) / 2 by ring,
      show (n + a - (b + e)) / 2 = (n + a - b - e) / 2 by ring,
      show (n + a + 1 - (b + e)) / 2 = (n + a - b - e + 1) / 2 by ring,
      show n + c - (d + f) = n + c - d - f by ring,
      show n + c - (b + e) = n + c - b - e by ring,
      show (n + a + (n + c) - (d + f) - (b + e) - 1) / 3 =
        (2 * n + a + c - b - d - e - f - 1) / 3 by ring,
      show (n + a + (n + c) - (d + f) - (b + e)) / 3 =
        (2 * n + a + c - b - d - e - f) / 3 by ring,
      show (n + a + (n + c) - (d + f) - (b + e) + 1) / 3 =
        (2 * n + a + c - b - d - e - f + 1) / 3 by ring,
      show n + a + (n + c) - (d + f) - (b + e) - 1 + 3 * (j : ℝ) =
        2 * n + a + c - b - d - e - f - 1 + 3 * j by ring,
      show n + a + (n + c) - (d + f) - (b + e) + 3 * (j : ℝ) =
        2 * n + a + c - b - d - e - f + 3 * j by ring,
      show n + a + (n + c) - (d + f) - (b + e) + 1 + 3 * (j : ℝ) =
        2 * n + a + c - b - d - e - f + 1 + 3 * j by ring]

end Papers.arxiv_2505_14392
