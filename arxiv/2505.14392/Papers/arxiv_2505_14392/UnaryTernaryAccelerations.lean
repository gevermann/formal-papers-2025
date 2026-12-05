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
# Second Unary and Ternary Hypergeometric Accelerations

This module proves under standard Lean axioms the second unary (`z = 16/27`) and ternary
(`z = 1/64`) hypergeometric Wilf–Zeilberger series accelerations and their explicit
Pochhammer-series specializations from Sections 4.3 and 4.4 of John M. Campbell,
*An iterative approach toward hypergeometric accelerations* (`arXiv:2505.14392v1`).

## Main declarations

* `Papers.arxiv_2505_14392.unary2KernelPoly`, `Papers.arxiv_2505_14392.unary2_acceleration`,
  `Papers.arxiv_2505_14392.unary2_hasSum_of_term_eq`: second unary acceleration of convergence
  rate `16/27` (`unary2Input`).
* `Papers.arxiv_2505_14392.ternaryKernelPoly`, `Papers.arxiv_2505_14392.ternary_acceleration`,
  `Papers.arxiv_2505_14392.ternary_hasSum_of_term_eq`: pattern `(1, 1, 1)` ternary acceleration
  of convergence rate `1/64` (`ternaryInput`).

## Source correspondence

* Section 4.3 (`IterativeV227.tex`, lines 2299–2388): `unary2_acceleration`,
  `unary2_hasSum_of_term_eq` (supporting Examples 87–93).
* Section 4.4 (`IterativeV227.tex`, lines 2390–2413): `ternary_acceleration`,
  `ternary_hasSum_of_term_eq` (supporting Example 94).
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

/-! ### Second unary acceleration (`unary2Input`, rate `16/27`) -/

/-- Numerator polynomial along `(u₁ - j, u₂, l₁ + j, l₂ + j)` for the second unary iteration. -/
def unary2KernelPoly (u₁ u₂ l₁ l₂ : ℝ) (j : ℕ) : ℝ :=
  (l₁ + j) * (l₂ + j) *
    (((l₂ - 1 + j) * (l₁ + l₂ - u₁ - u₂ + 3 * j) +
        (l₁ - u₁ + 2 * j) * (l₁ - u₂ + j)) *
      (u₁ - 1 - j) * (l₁ + l₂ - u₁ - u₂ + 1 + 3 * j) +
      (l₁ - u₁ + 2 * j) * (l₁ - u₂ + j) * (l₂ - u₁ + 2 * j) * (l₂ - u₂ + j))

/-- Unfolding identity for `unary2KernelPoly`. -/
theorem unary2KernelPoly_def (u₁ u₂ l₁ l₂ : ℝ) (j : ℕ) :
    unary2KernelPoly u₁ u₂ l₁ l₂ j =
      (l₁ + j) * (l₂ + j) *
        (((l₂ - 1 + j) * (l₁ + l₂ - u₁ - u₂ + 3 * j) +
            (l₁ - u₁ + 2 * j) * (l₁ - u₂ + j)) *
          (u₁ - 1 - j) * (l₁ + l₂ - u₁ - u₂ + 1 + 3 * j) +
          (l₁ - u₁ + 2 * j) * (l₁ - u₂ + j) * (l₂ - u₁ + 2 * j) * (l₂ - u₂ + j)) := by rfl

private theorem unary2_rec {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (hu₁ : ∀ z : ℤ, u₁ ≠ z) (hu₂ : ∀ m : ℕ, u₂ + m ≠ 0) (i : ℕ) :
    gammaKernelSum (u₁ - i) u₂ (l₁ + i) (l₂ + i) =
      (unary2KernelPoly u₁ u₂ l₁ l₂ i /
          ((l₁ + l₂ - u₁ - u₂ - 1 + 3 * i) * (l₁ + l₂ - u₁ - u₂ + 3 * i) *
            (l₁ + l₂ - u₁ - u₂ + 1 + 3 * i))) *
        gammaKernelTerm (u₁ - 1 - i) u₂ (l₁ + 1 + i) (l₂ + 1 + i) 0 +
      -((l₁ - u₁ + 2 * i) * (l₁ - u₂ + i) * (l₂ - u₁ + 2 * i) * (l₂ - u₂ + i) *
          (l₁ + 1 - u₁ + 2 * i) * (l₂ + 1 - u₁ + 2 * i) /
        ((l₁ + l₂ - u₁ - u₂ - 1 + 3 * i) * (l₁ + l₂ - u₁ - u₂ + 3 * i) *
          (l₁ + l₂ - u₁ - u₂ + 1 + 3 * i))) *
        gammaKernelSum (u₁ - (i + 1 : ℕ)) u₂ (l₁ + (i + 1 : ℕ)) (l₂ + (i + 1 : ℕ)) := by
  let s := l₁ + l₂ - u₁ - u₂
  have hstep := gammaKernelSum_step_unary2 (u₁ := u₁ - i) (u₂ := u₂) (l₁ := l₁ + i)
    (l₂ := l₂ + i) (by linarith) (sub_one_sub_nat_add_ne_zero_of_ne_int hu₁ i) hu₂
  have hs1 : s - 1 + 3 * (i : ℝ) ≠ 0 := by dsimp [s]; linarith
  have hs0 : s + 3 * (i : ℝ) ≠ 0 := by dsimp [s]; linarith
  have hs2 : s + 1 + 3 * (i : ℝ) ≠ 0 := by dsimp [s]; linarith
  have hd1 : (l₁ + i) + (l₂ + i) - (u₁ - i) - u₂ - 1 = s - 1 + 3 * i := by dsimp [s]; ring
  have hd0 : (l₁ + i) + (l₂ + i) - (u₁ - i) - u₂ = s + 3 * i := by dsimp [s]; ring
  have hd2 : (l₁ + i) + (l₂ + i) - (u₁ - i) - u₂ + 1 = s + 1 + 3 * i := by dsimp [s]; ring
  rw [hd2, hd1, hd0] at hstep
  rw [unary2KernelPoly_def, Nat.cast_succ,
    show u₁ - ((i : ℝ) + 1) = u₁ - i - 1 by ring,
    show u₁ - 1 - (i : ℝ) = u₁ - i - 1 by ring,
    show l₁ + ((i : ℝ) + 1) = l₁ + i + 1 by ring,
    show l₂ + ((i : ℝ) + 1) = l₂ + i + 1 by ring,
    show l₁ + 1 + (i : ℝ) = l₁ + i + 1 by ring,
    show l₂ + 1 + (i : ℝ) = l₂ + i + 1 by ring,
    show l₁ + l₂ - u₁ - u₂ = s from rfl, hstep, sub_eq_add_neg, ← neg_mul,
    show l₁ + i - (u₁ - i) = l₁ - u₁ + 2 * i by ring,
    show l₁ + i - u₂ = l₁ - u₂ + i by ring,
    show l₂ + i - (u₁ - i) = l₂ - u₁ + 2 * i by ring,
    show l₂ + i - u₂ = l₂ - u₂ + i by ring,
    show l₂ + i - 1 = l₂ - 1 + i by ring,
    show l₁ + i + 1 - (u₁ - i) = l₁ + 1 - u₁ + 2 * i by ring,
    show l₂ + i + 1 - (u₁ - i) = l₂ + 1 - u₁ + 2 * i by ring]
  congr 1
  congr 1
  have hcomb : ∀ (P Q C D₁ D₂ : ℝ), D₁ ≠ 0 → D₂ ≠ 0 →
      P * Q / D₁ * (u₁ - i - 1) + C / D₁ * (P / D₂) =
        P * (Q * (u₁ - i - 1) * D₂ + C) / (D₁ * D₂) := fun P Q C D₁ D₂ h1 h2 ↦ by
    field_simp [h1, h2]
  exact hcomb ((l₁ + i) * (l₂ + i)) _ _ _ _ (mul_ne_zero hs1 hs0) hs2

private theorem unary2_w_eq {u₁ u₂ l₁ l₂ : ℝ} (hu₁ : ∀ z : ℤ, u₁ ≠ z) (j : ℕ) :
    gammaKernelTerm (u₁ - j) u₂ (l₁ + j) (l₂ + j) 0 =
      ((u₁ - 1 - j) * (l₁ + j) * (l₂ + j)) *
        gammaKernelTerm (u₁ - 1 - j) u₂ (l₁ + 1 + j) (l₂ + 1 + j) 0 := by
  have hu_j : (u₁ - 1 - j) + ((0 : ℕ) : ℝ) ≠ 0 := by
    simpa [sub_sub, add_comm] using sub_one_sub_nat_add_ne_zero_of_ne_int hu₁ j 0
  have hgu := gammaKernelTerm_add_u1 (u₁ := u₁ - 1 - j) (u₂ := u₂)
    (l₁ := l₁ + 1 + j) (l₂ := l₂ + 1 + j) hu_j
  rw [← mul_gammaKernelTerm_add_l2 (u₁ - j) u₂ (l₁ + j) (l₂ + j) 0,
    ← mul_gammaKernelTerm_add_l1 (u₁ - j) u₂ (l₁ + j) (l₂ + j + 1) 0,
    show u₁ - (j : ℝ) = (u₁ - 1 - j) + 1 by ring,
    show l₁ + (j : ℝ) + 1 = l₁ + 1 + j by ring,
    show l₂ + (j : ℝ) + 1 = l₂ + 1 + j by ring, hgu]
  simp only [Nat.cast_zero, add_zero]
  ring

private theorem unary2_ratio {u₁ u₂ l₁ l₂ : ℝ} (hu₁ : ∀ z : ℤ, u₁ ≠ z)
    (hw : ∀ᶠ i : ℕ in atTop, gammaKernelTerm (u₁ - i) u₂ (l₁ + i) (l₂ + i) 0 ≠ 0) :
    Tendsto (fun i : ℕ ↦
      |-((l₁ - u₁ + 2 * i) * (l₁ - u₂ + i) * (l₂ - u₁ + 2 * i) * (l₂ - u₂ + i) *
          (l₁ + 1 - u₁ + 2 * i) * (l₂ + 1 - u₁ + 2 * i) /
        ((l₁ + l₂ - u₁ - u₂ - 1 + 3 * i) * (l₁ + l₂ - u₁ - u₂ + 3 * i) *
          (l₁ + l₂ - u₁ - u₂ + 1 + 3 * i))) *
        (gammaKernelTerm (u₁ - (i + 1 : ℕ)) u₂ (l₁ + (i + 1 : ℕ)) (l₂ + (i + 1 : ℕ)) 0 /
          gammaKernelTerm (u₁ - i) u₂ (l₁ + i) (l₂ + i) 0)|)
      atTop (𝓝 (16 / 27 : ℝ)) := by
  let s := l₁ + l₂ - u₁ - u₂
  have hlim := ((((((tendsto_linear_div_linear 2 (l₁ - u₁) 3 (s - 1) (by norm_num)).mul
    (tendsto_linear_div_linear 1 (l₁ - u₂) 3 s (by norm_num))).mul
    (tendsto_linear_div_linear 2 (l₂ - u₁) 3 (s + 1) (by norm_num))).mul
    (tendsto_linear_div_linear 1 (l₂ - u₂) (-1) (u₁ - 1) (by norm_num))).mul
    (tendsto_linear_div_linear 2 (l₁ + 1 - u₁) 1 l₁ (by norm_num))).mul
    (tendsto_linear_div_linear 2 (l₂ + 1 - u₁) 1 l₂ (by norm_num))).neg.abs
  rw [show |-((2 / 3 * (1 / 3) * (2 / 3) * (1 / -1) * (2 / 1) * (2 / 1)) : ℝ)| =
    16 / 27 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [hw] with i hwi
  congr 1
  have hw1 : gammaKernelTerm (u₁ - (i + 1 : ℕ)) u₂ (l₁ + (i + 1 : ℕ)) (l₂ + (i + 1 : ℕ)) 0 =
      gammaKernelTerm (u₁ - 1 - i) u₂ (l₁ + 1 + i) (l₂ + 1 + i) 0 := by
    rw [Nat.cast_succ,
      show u₁ - ((i : ℝ) + 1) = u₁ - 1 - i by ring,
      show l₁ + ((i : ℝ) + 1) = l₁ + 1 + i by ring,
      show l₂ + ((i : ℝ) + 1) = l₂ + 1 + i by ring]
  have hvi : gammaKernelTerm (u₁ - 1 - i) u₂ (l₁ + 1 + i) (l₂ + 1 + i) 0 ≠ 0 :=
    fun h0 ↦ hwi (by rw [unary2_w_eq hu₁ i, h0, mul_zero])
  have hvdiv : gammaKernelTerm (u₁ - 1 - i) u₂ (l₁ + 1 + i) (l₂ + 1 + i) 0 /
        (((u₁ - 1 - i) * (l₁ + i) * (l₂ + i)) *
          gammaKernelTerm (u₁ - 1 - i) u₂ (l₁ + 1 + i) (l₂ + 1 + i) 0) =
      1 / ((u₁ - 1 - i) * (l₁ + i) * (l₂ + i)) := by
    simpa using mul_div_mul_right (1 : ℝ) ((u₁ - 1 - i) * (l₁ + i) * (l₂ + i)) hvi
  have hratio_eq : ∀ a₁ a₂ a₃ a₄ a₅ a₆ d₁ d₂ d₃ d₄ d₅ d₆ : ℝ,
      -((a₁ / d₁) * (a₂ / d₂) * (a₃ / d₃) * (a₄ / d₄) * (a₅ / d₅) * (a₆ / d₆)) =
        -(a₁ * a₂ * a₃ * a₄ * a₅ * a₆ / (d₁ * d₂ * d₃)) * (1 / (d₄ * d₅ * d₆)) :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ by ring
  rw [hw1, unary2_w_eq hu₁ i, hvdiv]
  dsimp only [s]
  rw [show (2 : ℝ) * i + (l₁ - u₁) = l₁ - u₁ + 2 * i by ring,
    show (1 : ℝ) * i + (l₁ - u₂) = l₁ - u₂ + i by ring,
    show (2 : ℝ) * i + (l₂ - u₁) = l₂ - u₁ + 2 * i by ring,
    show (1 : ℝ) * i + (l₂ - u₂) = l₂ - u₂ + i by ring,
    show (2 : ℝ) * i + (l₁ + 1 - u₁) = l₁ + 1 - u₁ + 2 * i by ring,
    show (2 : ℝ) * i + (l₂ + 1 - u₁) = l₂ + 1 - u₁ + 2 * i by ring,
    show (3 : ℝ) * i + (l₁ + l₂ - u₁ - u₂ - 1) = l₁ + l₂ - u₁ - u₂ - 1 + 3 * i by ring,
    show (3 : ℝ) * i + (l₁ + l₂ - u₁ - u₂) = l₁ + l₂ - u₁ - u₂ + 3 * i by ring,
    show (3 : ℝ) * i + (l₁ + l₂ - u₁ - u₂ + 1) = l₁ + l₂ - u₁ - u₂ + 1 + 3 * i by ring,
    show (-1 : ℝ) * i + (u₁ - 1) = u₁ - 1 - i by ring,
    show (1 : ℝ) * i + l₁ = l₁ + i by ring,
    show (1 : ℝ) * i + l₂ = l₂ + i by ring]
  exact hratio_eq _ _ _ _ _ _ _ _ _ _ _ _

private theorem unary2_kernelPoly_epb (u₁ u₂ l₁ l₂ : ℝ) :
    EventualPolyBound (fun j ↦ unary2KernelPoly u₁ u₂ l₁ l₂ j) := by
  let s := l₁ + l₂ - u₁ - u₂
  have p1 := (epb_lin l₁ 1).mul (epb_lin l₂ 1)
  have p2 := ((epb_lin (l₂ - 1) 1).mul (epb_lin s 3)).add
    ((epb_lin (l₁ - u₁) 2).mul (epb_lin (l₁ - u₂) 1))
  have p3 := (p2.mul (epb_lin (u₁ - 1) (-1))).mul (epb_lin (s + 1) 3)
  have p4 := (((epb_lin (l₁ - u₁) 2).mul (epb_lin (l₁ - u₂) 1)).mul
    (epb_lin (l₂ - u₁) 2)).mul (epb_lin (l₂ - u₂) 1)
  exact (p1.mul (p3.add p4)).congr fun j ↦ by
    rw [unary2KernelPoly_def, show l₁ + l₂ - u₁ - u₂ = s from rfl]
    simp only [one_mul, neg_mul, ← sub_eq_add_neg]

private theorem gammaKernelSum_hasSum_unary2 {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (hu₁ : ∀ z : ℤ, u₁ ≠ z) (hu₂ : ∀ m : ℕ, u₂ + m ≠ 0) :
    HasSum
      (fun j : ℕ ↦
        (∏ i ∈ Finset.range j,
          -((l₁ - u₁ + 2 * i) * (l₁ - u₂ + i) * (l₂ - u₁ + 2 * i) * (l₂ - u₂ + i) *
              (l₁ + 1 - u₁ + 2 * i) * (l₂ + 1 - u₁ + 2 * i) /
            ((l₁ + l₂ - u₁ - u₂ - 1 + 3 * i) * (l₁ + l₂ - u₁ - u₂ + 3 * i) *
              (l₁ + l₂ - u₁ - u₂ + 1 + 3 * i)))) *
          ((unary2KernelPoly u₁ u₂ l₁ l₂ j /
              ((l₁ + l₂ - u₁ - u₂ - 1 + 3 * j) * (l₁ + l₂ - u₁ - u₂ + 3 * j) *
                (l₁ + l₂ - u₁ - u₂ + 1 + 3 * j))) *
            gammaKernelTerm (u₁ - 1 - j) u₂ (l₁ + 1 + j) (l₂ + 1 + j) 0))
      (gammaKernelSum u₁ u₂ l₁ l₂) := by
  have hw : ∀ᶠ i : ℕ in atTop, gammaKernelTerm (u₁ - i) u₂ (l₁ + i) (l₂ + i) 0 ≠ 0 := by
    simpa [one_mul] using eventually_gammaKernelTerm_zero_ne_zero (u₁ := fun i ↦ u₁ - i)
      (u₂ := fun _ ↦ u₂) l₁ l₂ (dl₁ := 1) (dl₂ := 1) (by omega) (by omega)
      (fun i ↦ sub_nat_add_ne_zero_of_ne_int hu₁ i) (fun _ ↦ hu₂)
  obtain ⟨M₀, C₁, _, hC₁⟩ := exists_uniform_abs_gammaKernelSum_le_neg u₁ u₂ l₁ l₂
    (dl₁ := 1) (dl₂ := 1) (by omega) (by omega)
    (fun m k ↦ sub_nat_add_ne_zero_of_ne_int hu₁ m k) hu₂
  have hS : ∀ᶠ m : ℕ in atTop,
      |gammaKernelSum (u₁ - m) u₂ (l₁ + m) (l₂ + m)| ≤
        C₁ * (1 + (m : ℝ)) ^ 0 * |gammaKernelTerm (u₁ - m) u₂ (l₁ + m) (l₂ + m) 0| := by
    filter_upwards [eventually_ge_atTop M₀] with m hm
    simpa [one_mul] using hC₁ m hm
  have hR_epb : EventualPolyBound (fun j : ℕ ↦
      unary2KernelPoly u₁ u₂ l₁ l₂ j /
        ((l₁ + l₂ - u₁ - u₂ - 1 + 3 * j) * (l₁ + l₂ - u₁ - u₂ + 3 * j) *
          (l₁ + l₂ - u₁ - u₂ + 1 + 3 * j))) :=
    ((unary2_kernelPoly_epb u₁ u₂ l₁ l₂).mul
      (((epb_inv_lin (l₁ + l₂ - u₁ - u₂ - 1) 3 (by norm_num)).mul
        (epb_inv_lin (l₁ + l₂ - u₁ - u₂) 3 (by norm_num))).mul
        (epb_inv_lin (l₁ + l₂ - u₁ - u₂ + 1) 3 (by norm_num)))).congr fun j ↦ by
      simp only [div_eq_mul_inv, mul_inv]
  have hQinv : EventualPolyBound (fun j : ℕ ↦ ((u₁ - 1 - j) * (l₁ + j) * (l₂ + j))⁻¹) :=
    (((epb_inv_lin (u₁ - 1) (-1) (by norm_num)).mul
      (epb_inv_lin l₁ 1 (by norm_num))).mul (epb_inv_lin l₂ 1 (by norm_num))).congr fun j ↦ by
      simp only [mul_inv, one_mul, neg_mul, ← sub_eq_add_neg]
  obtain ⟨D₂, C₂, hA⟩ := eventually_abs_mul_le_of_epb hw (unary2_w_eq hu₁) hR_epb hQinv
  simpa only [Nat.cast_zero, sub_zero, add_zero] using
    hasSum_of_step_and_gauge 0 D₂ (by norm_num) (by norm_num) (unary2_rec hs hu₁ hu₂) hw
      (unary2_ratio hu₁ hw) hS hA

private theorem unary2_eq_kernel {a b c d e f n : ℝ}
    (han : ∀ m : ℕ, a - n + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0)
    (hna : ∀ m : ℕ, n + a + m ≠ 0) (hn : ∀ m : ℕ, n + m ≠ 0) :
    unaryInputSum (unary2Input a b c d e f) n =
      (Real.Gamma (n + a) * Real.Gamma n / (Real.Gamma (a - n) * Real.Gamma b)) *
        gammaKernelSum (a - n + f) (b + e) (n + a + d) (n + c) := by
  rw [unaryInputSum_def]; simp_rw [unary2Input_def]
  exact tsum_shiftedPochhammer_quot_eq_gammaKernelSum f e d c
    (ne_neg_nat_of_add_ne_zero han) (ne_neg_nat_of_add_ne_zero hb)
    (ne_neg_nat_of_add_ne_zero hna) (ne_neg_nat_of_add_ne_zero hn)

/-- Second unary WZ series acceleration for `unary2Input` with convergence rate `16/27`. -/
theorem unary2_acceleration {a b c d e f n : ℝ}
    (hs : 1 < 3 * n + c + d - b - e - f)
    (han : ∀ m : ℕ, a - n + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0)
    (hna : ∀ m : ℕ, n + a + m ≠ 0) (hn : ∀ m : ℕ, n + m ≠ 0)
    (hu₁ : ∀ z : ℤ, a - n + f ≠ z) (hu₂ : ∀ m : ℕ, b + e + m ≠ 0) :
    HasSum
      (fun j : ℕ ↦
        (Real.Gamma (n + a) * Real.Gamma n / (Real.Gamma (a - n) * Real.Gamma b)) *
          ((∏ i ∈ Finset.range j,
              -((2 * n + d - f + 2 * i) * (n + a + d - b - e + i) *
                  (2 * n - a + c - f + 2 * i) * (n + c - b - e + i) *
                  (2 * n + d - f + 1 + 2 * i) * (2 * n - a + c - f + 1 + 2 * i) /
                ((3 * n + c + d - b - e - f - 1 + 3 * i) *
                  (3 * n + c + d - b - e - f + 3 * i) *
                  (3 * n + c + d - b - e - f + 1 + 3 * i)))) *
            ((unary2KernelPoly (a - n + f) (b + e) (n + a + d) (n + c) j /
                ((3 * n + c + d - b - e - f - 1 + 3 * j) *
                  (3 * n + c + d - b - e - f + 3 * j) *
                  (3 * n + c + d - b - e - f + 1 + 3 * j))) *
              gammaKernelTerm (a - n + f - 1 - j) (b + e)
                (n + a + d + 1 + j) (n + c + 1 + j) 0)))
      (unaryInputSum (unary2Input a b c d e f) n) := by
  rw [unary2_eq_kernel han hb hna hn]
  refine ((gammaKernelSum_hasSum_unary2 (u₁ := a - n + f) (u₂ := b + e)
    (l₁ := n + a + d) (l₂ := n + c) (by linarith) hu₁ hu₂).mul_left _).congr_fun fun j ↦ ?_
  congr 1; congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show n + a + d - (a - n + f) + 2 * (i : ℝ) = 2 * n + d - f + 2 * i by ring,
      show n + a + d - (b + e) + (i : ℝ) = n + a + d - b - e + i by ring,
      show n + c - (a - n + f) + 2 * (i : ℝ) = 2 * n - a + c - f + 2 * i by ring,
      show n + c - (b + e) + (i : ℝ) = n + c - b - e + i by ring,
      show n + a + d + 1 - (a - n + f) + 2 * (i : ℝ) = 2 * n + d - f + 1 + 2 * i by ring,
      show n + c + 1 - (a - n + f) + 2 * (i : ℝ) = 2 * n - a + c - f + 1 + 2 * i by ring,
      show n + a + d + (n + c) - (a - n + f) - (b + e) - 1 + 3 * (i : ℝ) =
        3 * n + c + d - b - e - f - 1 + 3 * i by ring,
      show n + a + d + (n + c) - (a - n + f) - (b + e) + 3 * (i : ℝ) =
        3 * n + c + d - b - e - f + 3 * i by ring,
      show n + a + d + (n + c) - (a - n + f) - (b + e) + 1 + 3 * (i : ℝ) =
        3 * n + c + d - b - e - f + 1 + 3 * i by ring]
  · rw [show n + a + d + (n + c) - (a - n + f) - (b + e) - 1 + 3 * (j : ℝ) =
        3 * n + c + d - b - e - f - 1 + 3 * j by ring,
      show n + a + d + (n + c) - (a - n + f) - (b + e) + 3 * (j : ℝ) =
        3 * n + c + d - b - e - f + 3 * j by ring,
      show n + a + d + (n + c) - (a - n + f) - (b + e) + 1 + 3 * (j : ℝ) =
        3 * n + c + d - b - e - f + 1 + 3 * j by ring]

private theorem unary2_prod_poch_norm
    (sgn c1 c2 p1 p2 p3 p4 p5 p6 d1 d2 d3 : ℝ) :
    sgn * ((c1 * p1 * p5 * (c1 * p3) * p6 * (c1 * p2) * (c1 * p4)) /
        ((c2 * d1) * (c2 * d2) * (c2 * d3))) =
      sgn * (c1 ^ 4 / c2 ^ 3) * (p1 * p2 * p3 * p4 * p5 * p6 / (d1 * d2 * d3)) := by
  ring

private theorem unary2_gamma_poch_norm
    (sgn U1 U2 G1 G2 p1 p2 p3 : ℝ) :
    (U1 * sgn * p1⁻¹) * U2 * (G1 * p2⁻¹) * (G2 * p3⁻¹) =
      U1 * U2 * G1 * G2 * sgn * (p1 * p2 * p3)⁻¹ := by
  simp only [mul_inv]; ring

private theorem rearrange_unary2_poch
    (sgn1 sgn2 q p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 G₀ kp dl : ℝ) :
    (sgn1 * q * (p1 * p2 * p3 * p4 * p5 * p6 / (q1 * q2 * q3))) *
        ((kp / dl) * (G₀ * sgn2 / (q4 * q5 * q6))) =
      G₀ * ((sgn1 * sgn2 * q) *
        (p1 * p2 * p3 * p4 * p5 * p6 / (q1 * q2 * q3 * q4 * q5 * q6)) * (kp / dl)) := by
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Explicit Pochhammer-series specialization of `unary2_acceleration`. -/
theorem unary2_hasSum_of_term_eq {a b c d e f n B K targetVal : ℝ} {targetTerm : ℕ → ℝ}
    (hs : 1 < 3 * n + c + d - b - e - f)
    (han : ∀ m : ℕ, a - n + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0)
    (hna : ∀ m : ℕ, n + a + m ≠ 0) (hn : ∀ m : ℕ, n + m ≠ 0)
    (hu₁ : ∀ z : ℤ, a - n + f ≠ z) (hu₂ : ∀ m : ℕ, b + e + m ≠ 0)
    (hl₁ : ∀ m : ℕ, n + a + d + 1 + m ≠ 0) (hl₂ : ∀ m : ℕ, n + c + 1 + m ≠ 0)
    (hbase : gammaKernelSum (a - n + f) (b + e) (n + a + d) (n + c) = B)
    (hval : targetVal =
      K * (Real.Gamma (n + a + d + 1) * Real.Gamma (n + c + 1) /
        (Real.Gamma (a - n + f - 1) * Real.Gamma (b + e)) * B))
    (hterm : ∀ j : ℕ, targetTerm j =
      K * ((16 / 27 : ℝ) ^ j *
        (pochhammer ((2 * n + d - f) / 2) j * pochhammer ((2 * n + d - f + 1) / 2) j *
          pochhammer ((2 * n - a + c - f) / 2) j * pochhammer ((2 * n - a + c - f + 1) / 2) j *
          pochhammer (n + a + d - b - e) j * pochhammer (n + c - b - e) j /
          (pochhammer ((3 * n + c + d - b - e - f - 1) / 3) j *
            pochhammer ((3 * n + c + d - b - e - f) / 3) j *
            pochhammer ((3 * n + c + d - b - e - f + 1) / 3) j *
            pochhammer (n - a - f + 2) j *
            pochhammer (n + a + d + 1) j * pochhammer (n + c + 1) j)) *
        (unary2KernelPoly (a - n + f) (b + e) (n + a + d) (n + c) j /
          ((3 * n + c + d - b - e - f - 1 + 3 * j) *
            (3 * n + c + d - b - e - f + 3 * j) *
            (3 * n + c + d - b - e - f + 1 + 3 * j))))) :
    HasSum targetTerm targetVal := by
  let s := 3 * n + c + d - b - e - f
  let G₀ := gammaKernelTerm (a - n + f - 1) (b + e) (n + a + d + 1) (n + c + 1) 0
  have hu₁_sub : ∀ m : ℕ, a - n + f - 1 + m ≠ 0 :=
    fun m ↦ by simpa using sub_one_sub_nat_add_ne_zero_of_ne_int hu₁ 0 m
  refine hasSum_pochhammer_of_accel (unary2_acceleration hs han hb hna hn hu₁ hu₂)
    (gamma_div_ne_zero hna hn han hb) (gammaKernelTerm_zero_ne_zero hu₁_sub hu₂ hl₁ hl₂)
    (by rw [unary2_eq_kernel han hb hna hn, hbase])
    (hval.trans (val_eq_div_gammaKernelTerm_zero hu₁_sub hu₂ hl₁ hl₂)) (fun j ↦ ?_) hterm
  congr 1
  have hpB :
      (∏ i ∈ Finset.range j,
        -((2 * n + d - f + 2 * (i : ℝ)) * (n + a + d - b - e + i) *
            (2 * n - a + c - f + 2 * i) * (n + c - b - e + i) *
            (2 * n + d - f + 1 + 2 * i) * (2 * n - a + c - f + 1 + 2 * i) /
          ((s - 1 + 3 * i) * (s + 3 * i) * (s + 1 + 3 * i)))) =
        (-1 : ℝ) ^ j * (16 / 27 : ℝ) ^ j *
          (pochhammer ((2 * n + d - f) / 2) j * pochhammer ((2 * n + d - f + 1) / 2) j *
            pochhammer ((2 * n - a + c - f) / 2) j * pochhammer ((2 * n - a + c - f + 1) / 2) j *
            pochhammer (n + a + d - b - e) j * pochhammer (n + c - b - e) j /
            (pochhammer ((s - 1) / 3) j * pochhammer (s / 3) j * pochhammer ((s + 1) / 3) j)) := by
    simp_rw [Finset.prod_neg, Finset.card_range, Finset.prod_div_distrib,
      Finset.prod_mul_distrib, prod_lin 2 (2 * n + d - f) (by norm_num),
      prod_lin1 (n + a + d - b - e), prod_lin 2 (2 * n - a + c - f) (by norm_num),
      prod_lin1 (n + c - b - e), prod_lin 2 (2 * n + d - f + 1) (by norm_num),
      prod_lin 2 (2 * n - a + c - f + 1) (by norm_num),
      prod_lin 3 (s - 1) (by norm_num), prod_lin 3 s (by norm_num),
      prod_lin 3 (s + 1) (by norm_num)]
    have hpow : ((2 : ℝ) ^ j) ^ 4 / ((3 : ℝ) ^ j) ^ 3 = (16 / 27 : ℝ) ^ j := by
      rw [← pow_mul, ← pow_mul, mul_comm j 4, mul_comm j 3, pow_mul, pow_mul, ← div_pow]
      norm_num
    rw [unary2_prod_poch_norm ((-1 : ℝ) ^ j) ((2 : ℝ) ^ j) ((3 : ℝ) ^ j)
      (pochhammer ((2 * n + d - f) / 2) j) (pochhammer ((2 * n + d - f + 1) / 2) j)
      (pochhammer ((2 * n - a + c - f) / 2) j) (pochhammer ((2 * n - a + c - f + 1) / 2) j)
      (pochhammer (n + a + d - b - e) j) (pochhammer (n + c - b - e) j)
      (pochhammer ((s - 1) / 3) j) (pochhammer (s / 3) j) (pochhammer ((s + 1) / 3) j), hpow]
  have hTj : gammaKernelTerm (a - n + f - 1 - j) (b + e) (n + a + d + 1 + j) (n + c + 1 + j) 0 =
      G₀ * (-1 : ℝ) ^ j /
        (pochhammer (n - a - f + 2) j * pochhammer (n + a + d + 1) j *
          pochhammer (n + c + 1) j) := by
    dsimp only [G₀]; rw [gammaKernelTerm_def, gammaKernelTerm_def]
    simp only [Nat.cast_zero, add_zero]
    rw [Gamma_sub_nat_eq_div_pochhammer (two_sub_add_ne_zero_of_ne_int hu₁) j,
      inv_Gamma_add_nat_eq hl₁ j, inv_Gamma_add_nat_eq hl₂ j,
      show 1 - (a - n + f - 1) = n - a - f + 2 by ring]
    simp only [div_eq_mul_inv]
    exact unary2_gamma_poch_norm _ _ _ _ _ _ _ _
  dsimp only [s] at hpB
  rw [hpB, hTj, rearrange_unary2_poch]
  rw [← mul_pow (-1) (-1), show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, one_mul]

/-! ### Ternary acceleration (`ternaryInput`, rate `1/64`) -/

/-- Numerator polynomial along `(u₁ + j, u₂ + j, l₁ + 2j, l₂ + 2j)` for the ternary iteration. -/
def ternaryKernelPoly (u₁ u₂ l₁ l₂ : ℝ) (j : ℕ) : ℝ :=
  (l₁ + 1 + 2 * j) * (l₂ + 1 + 2 * j) *
    ((l₁ + 2 * j) * (l₂ + 2 * j) * (l₁ + l₂ - u₂ - 1 + 3 * j) *
        (l₁ + l₂ - u₁ - u₂ + 2 * j) -
      (l₁ - u₂ + j) * (l₂ - u₂ + j) * (l₁ + l₂ - u₁ + 3 * j) * (u₁ + j))

/-- Unfolding identity for `ternaryKernelPoly`. -/
theorem ternaryKernelPoly_def (u₁ u₂ l₁ l₂ : ℝ) (j : ℕ) :
    ternaryKernelPoly u₁ u₂ l₁ l₂ j =
      (l₁ + 1 + 2 * j) * (l₂ + 1 + 2 * j) *
        ((l₁ + 2 * j) * (l₂ + 2 * j) * (l₁ + l₂ - u₂ - 1 + 3 * j) *
            (l₁ + l₂ - u₁ - u₂ + 2 * j) -
          (l₁ - u₂ + j) * (l₂ - u₂ + j) * (l₁ + l₂ - u₁ + 3 * j) * (u₁ + j)) := by rfl

private theorem ternary_step_comb {L₁ L₂ L₁' L₂' S₁ S₂ U₁ A₁ A₂ B₁ B₂ d₀ d₁ v T₂ : ℝ}
    (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0) :
    ((L₁ * L₂ * S₁ / d₀) * L₁' * L₂' - (A₁ * A₂ / d₀) * (L₁' * L₂' * S₂ / d₁) * U₁) * v +
        (B₁ * A₁ * B₂ * A₂ / (d₀ * d₁)) * T₂ =
      (L₁' * L₂' * (L₁ * L₂ * S₁ * d₁ - A₁ * A₂ * S₂ * U₁) / (d₀ * d₁)) * v +
        (B₁ * A₁ * B₂ * A₂ / (d₀ * d₁)) * T₂ := by
  congr 2
  field_simp [hd₀, hd₁]

private theorem ternary_rec {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (hu₁ : ∀ m : ℕ, u₁ + m ≠ 0) (hu₂ : ∀ m : ℕ, u₂ + m ≠ 0) (i : ℕ) :
    gammaKernelSum (u₁ + i) (u₂ + i) (l₁ + 2 * i) (l₂ + 2 * i) =
      (ternaryKernelPoly u₁ u₂ l₁ l₂ i /
          ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * i) * (l₁ + l₂ - u₁ - u₂ + 2 * i))) *
        gammaKernelTerm (u₁ + i) (u₂ + i) (l₁ + 2 + 2 * i) (l₂ + 2 + 2 * i) 0 +
      ((l₁ - u₁ + i) * (l₁ - u₂ + i) * (l₂ - u₁ + i) * (l₂ - u₂ + i) /
          ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * i) * (l₁ + l₂ - u₁ - u₂ + 2 * i))) *
        gammaKernelSum (u₁ + (i + 1 : ℕ)) (u₂ + (i + 1 : ℕ))
          (l₁ + 2 * (i + 1 : ℕ)) (l₂ + 2 * (i + 1 : ℕ)) := by
  let s := l₁ + l₂ - u₁ - u₂
  have hstep := gammaKernelSum_step_ternary (u₁ := u₁ + i) (u₂ := u₂ + i) (l₁ := l₁ + 2 * i)
    (l₂ := l₂ + 2 * i) (by linarith) (shift_add_ne_zero hu₁ i) (shift_add_ne_zero hu₂ i)
  have hs1 : s - 1 + 2 * (i : ℝ) ≠ 0 := by dsimp [s]; linarith
  have hs0 : s + 2 * (i : ℝ) ≠ 0 := by dsimp [s]; linarith
  have hd1 : (l₁ + 2 * i) + (l₂ + 2 * i) - (u₁ + i) - (u₂ + i) - 1 = s - 1 + 2 * i := by
    dsimp [s]; ring
  have hd0 : (l₁ + 2 * i) + (l₂ + 2 * i) - (u₁ + i) - (u₂ + i) = s + 2 * i := by
    dsimp [s]; ring
  rw [hd1, hd0] at hstep
  rw [ternaryKernelPoly_def, Nat.cast_succ,
    show u₁ + ((i : ℝ) + 1) = u₁ + i + 1 by ring,
    show u₂ + ((i : ℝ) + 1) = u₂ + i + 1 by ring,
    show l₁ + 2 * ((i : ℝ) + 1) = l₁ + 2 * i + 2 by ring,
    show l₂ + 2 * ((i : ℝ) + 1) = l₂ + 2 * i + 2 by ring,
    show l₁ + 2 + 2 * (i : ℝ) = l₁ + 2 * i + 2 by ring,
    show l₂ + 2 + 2 * (i : ℝ) = l₂ + 2 * i + 2 by ring,
    show l₁ + l₂ - u₁ - u₂ = s from rfl, hstep,
    show l₁ + 2 * (i : ℝ) + 1 = l₁ + 1 + 2 * i by ring,
    show l₂ + 2 * (i : ℝ) + 1 = l₂ + 1 + 2 * i by ring,
    show l₁ + 2 * (i : ℝ) + (l₂ + 2 * i) - (u₂ + i) - 1 = l₁ + l₂ - u₂ - 1 + 3 * i by ring,
    show l₁ + 2 * (i : ℝ) + (l₂ + 2 * i) - (u₁ + i) = l₁ + l₂ - u₁ + 3 * i by ring,
    show l₁ + 2 * (i : ℝ) - (u₁ + i) = l₁ - u₁ + i by ring,
    show l₁ + 2 * (i : ℝ) - (u₂ + i) = l₁ - u₂ + i by ring,
    show l₂ + 2 * (i : ℝ) - (u₁ + i) = l₂ - u₁ + i by ring,
    show l₂ + 2 * (i : ℝ) - (u₂ + i) = l₂ - u₂ + i by ring]
  exact ternary_step_comb hs1 hs0

private theorem ternary_w_eq (u₁ u₂ l₁ l₂ : ℝ) (j : ℕ) :
    gammaKernelTerm (u₁ + j) (u₂ + j) (l₁ + 2 * j) (l₂ + 2 * j) 0 =
      ((l₁ + 2 * j) * (l₁ + 1 + 2 * j) * (l₂ + 2 * j) * (l₂ + 1 + 2 * j)) *
        gammaKernelTerm (u₁ + j) (u₂ + j) (l₁ + 2 + 2 * j) (l₂ + 2 + 2 * j) 0 := by
  rw [← mul_gammaKernelTerm_add_l2 (u₁ + j) (u₂ + j) (l₁ + 2 * j) (l₂ + 2 * j) 0,
    ← mul_gammaKernelTerm_add_l2 (u₁ + j) (u₂ + j) (l₁ + 2 * j) (l₂ + 2 * j + 1) 0,
    ← mul_gammaKernelTerm_add_l1 (u₁ + j) (u₂ + j) (l₁ + 2 * j) (l₂ + 2 * j + 1 + 1) 0,
    ← mul_gammaKernelTerm_add_l1 (u₁ + j) (u₂ + j) (l₁ + 2 * j + 1) (l₂ + 2 * j + 1 + 1) 0]
  simp only [Nat.cast_zero, add_zero,
    show l₁ + 2 * (j : ℝ) + 1 + 1 = l₁ + 2 + 2 * j by ring,
    show l₂ + 2 * (j : ℝ) + 1 + 1 = l₂ + 2 + 2 * j by ring]
  ring

private theorem ternary_ratio {u₁ u₂ l₁ l₂ : ℝ} (hu₁ : ∀ m : ℕ, u₁ + m ≠ 0)
    (hu₂ : ∀ m : ℕ, u₂ + m ≠ 0)
    (hw : ∀ᶠ i : ℕ in atTop,
      gammaKernelTerm (u₁ + i) (u₂ + i) (l₁ + 2 * i) (l₂ + 2 * i) 0 ≠ 0) :
    Tendsto (fun i : ℕ ↦
      |((l₁ - u₁ + i) * (l₁ - u₂ + i) * (l₂ - u₁ + i) * (l₂ - u₂ + i) /
          ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * i) * (l₁ + l₂ - u₁ - u₂ + 2 * i))) *
        (gammaKernelTerm (u₁ + (i + 1 : ℕ)) (u₂ + (i + 1 : ℕ))
            (l₁ + 2 * (i + 1 : ℕ)) (l₂ + 2 * (i + 1 : ℕ)) 0 /
          gammaKernelTerm (u₁ + i) (u₂ + i) (l₁ + 2 * i) (l₂ + 2 * i) 0)|)
      atTop (𝓝 (1 / 64 : ℝ)) := by
  let s := l₁ + l₂ - u₁ - u₂
  have hlim := ((((((tendsto_linear_div_linear 1 (l₁ - u₁) 2 (s - 1) (by norm_num)).mul
    (tendsto_linear_div_linear 1 (l₁ - u₂) 2 s (by norm_num))).mul
    (tendsto_linear_div_linear 1 (l₂ - u₁) 2 l₁ (by norm_num))).mul
    (tendsto_linear_div_linear 1 (l₂ - u₂) 2 (l₁ + 1) (by norm_num))).mul
    (tendsto_linear_div_linear 1 u₁ 2 l₂ (by norm_num))).mul
    (tendsto_linear_div_linear 1 u₂ 2 (l₂ + 1) (by norm_num))).abs
  rw [show |((1 / 2 * (1 / 2) * (1 / 2) * (1 / 2) * (1 / 2) * (1 / 2)) : ℝ)| =
    1 / 64 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [hw] with i hwi
  congr 1
  have hw1 : gammaKernelTerm (u₁ + (i + 1 : ℕ)) (u₂ + (i + 1 : ℕ))
        (l₁ + 2 * (i + 1 : ℕ)) (l₂ + 2 * (i + 1 : ℕ)) 0 =
      ((u₁ + i) * (u₂ + i)) *
        gammaKernelTerm (u₁ + i) (u₂ + i) (l₁ + 2 + 2 * i) (l₂ + 2 + 2 * i) 0 := by
    rw [Nat.cast_succ, show u₁ + ((i : ℝ) + 1) = (u₁ + i) + 1 by ring,
      show u₂ + ((i : ℝ) + 1) = (u₂ + i) + 1 by ring,
      show l₁ + 2 * ((i : ℝ) + 1) = l₁ + 2 + 2 * i by ring,
      show l₂ + 2 * ((i : ℝ) + 1) = l₂ + 2 + 2 * i by ring,
      gammaKernelTerm_add_u1 (shift_add_ne_zero hu₁ i 0),
      gammaKernelTerm_add_u2 (shift_add_ne_zero hu₂ i 0)]
    simp only [Nat.cast_zero, add_zero]; ring
  have hvi : gammaKernelTerm (u₁ + i) (u₂ + i) (l₁ + 2 + 2 * i) (l₂ + 2 + 2 * i) 0 ≠ 0 :=
    fun h0 ↦ hwi (by rw [ternary_w_eq, h0, mul_zero])
  have hratio_eq : ∀ a₁ a₂ a₃ a₄ a₅ a₆ d₁ d₂ d₃ d₄ d₅ d₆ : ℝ,
      (a₁ / d₁) * (a₂ / d₂) * (a₃ / d₃) * (a₄ / d₄) * (a₅ / d₅) * (a₆ / d₆) =
        (a₁ * a₂ * a₃ * a₄ / (d₁ * d₂)) * ((a₅ * a₆) / (d₃ * d₄ * d₅ * d₆)) :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ by ring
  rw [hw1, ternary_w_eq u₁ u₂ l₁ l₂ i, mul_div_mul_right _ _ hvi]
  dsimp only [s]
  rw [show (1 : ℝ) * i + (l₁ - u₁) = l₁ - u₁ + i by ring,
    show (1 : ℝ) * i + (l₁ - u₂) = l₁ - u₂ + i by ring,
    show (1 : ℝ) * i + (l₂ - u₁) = l₂ - u₁ + i by ring,
    show (1 : ℝ) * i + (l₂ - u₂) = l₂ - u₂ + i by ring,
    show (1 : ℝ) * i + u₁ = u₁ + i by ring,
    show (1 : ℝ) * i + u₂ = u₂ + i by ring,
    show (2 : ℝ) * i + (l₁ + l₂ - u₁ - u₂ - 1) = l₁ + l₂ - u₁ - u₂ - 1 + 2 * i by ring,
    show (2 : ℝ) * i + (l₁ + l₂ - u₁ - u₂) = l₁ + l₂ - u₁ - u₂ + 2 * i by ring,
    show (2 : ℝ) * i + l₁ = l₁ + 2 * i by ring,
    show (2 : ℝ) * i + (l₁ + 1) = l₁ + 1 + 2 * i by ring,
    show (2 : ℝ) * i + l₂ = l₂ + 2 * i by ring,
    show (2 : ℝ) * i + (l₂ + 1) = l₂ + 1 + 2 * i by ring]
  exact hratio_eq _ _ _ _ _ _ _ _ _ _ _ _

private theorem ternary_kernelPoly_epb (u₁ u₂ l₁ l₂ : ℝ) :
    EventualPolyBound (fun j ↦ ternaryKernelPoly u₁ u₂ l₁ l₂ j) := by
  let s := l₁ + l₂ - u₁ - u₂
  have p1 := (epb_lin (l₁ + 1) 2).mul (epb_lin (l₂ + 1) 2)
  have p2 := (((epb_lin l₁ 2).mul (epb_lin l₂ 2)).mul
    (epb_lin (l₁ + l₂ - u₂ - 1) 3)).mul (epb_lin s 2)
  have p3 := (((epb_lin (l₁ - u₂) 1).mul (epb_lin (l₂ - u₂) 1)).mul
    (epb_lin (l₁ + l₂ - u₁) 3)).mul (epb_lin u₁ 1)
  exact (p1.mul (p2.sub p3)).congr fun j ↦ by
    rw [ternaryKernelPoly_def, show l₁ + l₂ - u₁ - u₂ = s from rfl]
    simp only [one_mul]

private theorem gammaKernelSum_hasSum_ternary {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (hu₁ : ∀ m : ℕ, u₁ + m ≠ 0) (hu₂ : ∀ m : ℕ, u₂ + m ≠ 0) :
    HasSum
      (fun j : ℕ ↦
        (∏ i ∈ Finset.range j,
          (l₁ - u₁ + i) * (l₁ - u₂ + i) * (l₂ - u₁ + i) * (l₂ - u₂ + i) /
            ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * i) * (l₁ + l₂ - u₁ - u₂ + 2 * i))) *
          ((ternaryKernelPoly u₁ u₂ l₁ l₂ j /
              ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * j) * (l₁ + l₂ - u₁ - u₂ + 2 * j))) *
            gammaKernelTerm (u₁ + j) (u₂ + j) (l₁ + 2 + 2 * j) (l₂ + 2 + 2 * j) 0))
      (gammaKernelSum u₁ u₂ l₁ l₂) := by
  have hw : ∀ᶠ i : ℕ in atTop,
      gammaKernelTerm (u₁ + i) (u₂ + i) (l₁ + 2 * i) (l₂ + 2 * i) 0 ≠ 0 := by
    simpa [one_mul] using eventually_gammaKernelTerm_zero_ne_zero (u₁ := fun i ↦ u₁ + i)
      (u₂ := fun i ↦ u₂ + i) l₁ l₂ (dl₁ := 2) (dl₂ := 2) (by omega) (by omega)
      (fun i ↦ shift_add_ne_zero hu₁ i) (fun i ↦ shift_add_ne_zero hu₂ i)
  have hl₂_ev : ∀ᶠ m : ℕ in atTop, u₂ + m ≤ l₂ + (2 : ℕ) * m := by
    obtain ⟨M, hM⟩ := exists_nat_gt (u₂ - l₂)
    filter_upwards [eventually_ge_atTop M] with m hm
    have hm' : (M : ℝ) ≤ m := by exact_mod_cast hm
    push_cast; linarith
  obtain ⟨C₁, hS⟩ := exists_quad_bound_gammaKernelSum u₁ u₂ l₁ l₂ (dl₁ := 2) (dl₂ := 2)
    (by omega) hl₂_ev
  have hS' : ∀ᶠ m : ℕ in atTop,
      |gammaKernelSum (u₁ + m) (u₂ + m) (l₁ + 2 * m) (l₂ + 2 * m)| ≤
        C₁ * (1 + (m : ℝ)) ^ 2 *
          |gammaKernelTerm (u₁ + m) (u₂ + m) (l₁ + 2 * m) (l₂ + 2 * m) 0| := by
    simpa only [Nat.cast_ofNat] using hS
  have hR_epb : EventualPolyBound (fun j : ℕ ↦
      ternaryKernelPoly u₁ u₂ l₁ l₂ j /
        ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * j) * (l₁ + l₂ - u₁ - u₂ + 2 * j))) :=
    ((ternary_kernelPoly_epb u₁ u₂ l₁ l₂).mul
      ((epb_inv_lin (l₁ + l₂ - u₁ - u₂ - 1) 2 (by norm_num)).mul
        (epb_inv_lin (l₁ + l₂ - u₁ - u₂) 2 (by norm_num)))).congr fun j ↦ by
      simp only [div_eq_mul_inv, mul_inv]
  have hQinv : EventualPolyBound
      (fun j : ℕ ↦ ((l₁ + 2 * j) * (l₁ + 1 + 2 * j) * (l₂ + 2 * j) * (l₂ + 1 + 2 * j))⁻¹) :=
    ((((epb_inv_lin l₁ 2 (by norm_num)).mul (epb_inv_lin (l₁ + 1) 2 (by norm_num))).mul
      (epb_inv_lin l₂ 2 (by norm_num))).mul (epb_inv_lin (l₂ + 1) 2 (by norm_num))).congr
      fun j ↦ by simp only [mul_inv]
  obtain ⟨D₂, C₂, hA⟩ := eventually_abs_mul_le_of_epb hw (ternary_w_eq u₁ u₂ l₁ l₂) hR_epb hQinv
  simpa only [Nat.cast_zero, mul_zero, add_zero] using
    hasSum_of_step_and_gauge 2 D₂ (by norm_num) (by norm_num) (ternary_rec hs hu₁ hu₂) hw
      (ternary_ratio hu₁ hu₂ hw) hS' hA

private theorem ternary_eq_kernel {a b c d e f n : ℝ}
    (ha : ∀ m : ℕ, a + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0)
    (hna : ∀ m : ℕ, n + a + m ≠ 0) (hnb : ∀ m : ℕ, n + b + m ≠ 0) :
    ternaryInputSum (ternaryInput c d e f) n a b =
      (Real.Gamma (n + a) * Real.Gamma (n + b) / (Real.Gamma a * Real.Gamma b)) *
        gammaKernelSum (a + f) (b + e) (n + a + d) (n + b + c) := by
  rw [ternaryInputSum_def]; simp_rw [ternaryInput_def]
  exact tsum_shiftedPochhammer_quot_eq_gammaKernelSum f e d c
    (ne_neg_nat_of_add_ne_zero ha) (ne_neg_nat_of_add_ne_zero hb)
    (ne_neg_nat_of_add_ne_zero hna) (ne_neg_nat_of_add_ne_zero hnb)

/-- Pattern `(1, 1, 1)` ternary WZ series acceleration for `ternaryInput` with rate `1/64`. -/
theorem ternary_acceleration {a b c d e f n : ℝ}
    (hs : 1 < 2 * n + c + d - e - f)
    (ha : ∀ m : ℕ, a + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0)
    (hna : ∀ m : ℕ, n + a + m ≠ 0) (hnb : ∀ m : ℕ, n + b + m ≠ 0)
    (hu₁ : ∀ m : ℕ, a + f + m ≠ 0) (hu₂ : ∀ m : ℕ, b + e + m ≠ 0) :
    HasSum
      (fun j : ℕ ↦
        (Real.Gamma (n + a) * Real.Gamma (n + b) / (Real.Gamma a * Real.Gamma b)) *
          ((∏ i ∈ Finset.range j,
              (n + d - f + i) * (n + a - b + d - e + i) *
                (n + b - a + c - f + i) * (n + c - e + i) /
                ((2 * n + c + d - e - f - 1 + 2 * i) * (2 * n + c + d - e - f + 2 * i))) *
            ((ternaryKernelPoly (a + f) (b + e) (n + a + d) (n + b + c) j /
                ((2 * n + c + d - e - f - 1 + 2 * j) * (2 * n + c + d - e - f + 2 * j))) *
              gammaKernelTerm (a + f + j) (b + e + j)
                (n + a + d + 2 + 2 * j) (n + b + c + 2 + 2 * j) 0)))
      (ternaryInputSum (ternaryInput c d e f) n a b) := by
  rw [ternary_eq_kernel ha hb hna hnb]
  refine ((gammaKernelSum_hasSum_ternary (u₁ := a + f) (u₂ := b + e)
    (l₁ := n + a + d) (l₂ := n + b + c) (by linarith) hu₁ hu₂).mul_left _).congr_fun fun j ↦ ?_
  congr 1; congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show n + a + d - (a + f) + (i : ℝ) = n + d - f + i by ring,
      show n + a + d - (b + e) + (i : ℝ) = n + a - b + d - e + i by ring,
      show n + b + c - (a + f) + (i : ℝ) = n + b - a + c - f + i by ring,
      show n + b + c - (b + e) + (i : ℝ) = n + c - e + i by ring,
      show n + a + d + (n + b + c) - (a + f) - (b + e) - 1 + 2 * (i : ℝ) =
        2 * n + c + d - e - f - 1 + 2 * i by ring,
      show n + a + d + (n + b + c) - (a + f) - (b + e) + 2 * (i : ℝ) =
        2 * n + c + d - e - f + 2 * i by ring]
  · rw [show n + a + d + (n + b + c) - (a + f) - (b + e) - 1 + 2 * (j : ℝ) =
        2 * n + c + d - e - f - 1 + 2 * j by ring,
      show n + a + d + (n + b + c) - (a + f) - (b + e) + 2 * (j : ℝ) =
        2 * n + c + d - e - f + 2 * j by ring]

private theorem rearrange_ternary_poch
    (q1 q2 p0a p0b p1 p2 p3 p4 d1 d2 d3 d4 d5 d6 G₀ kp dl : ℝ) :
    (q1 * (p1 * p2 * p3 * p4 / (d1 * d2))) *
        ((kp / dl) * (G₀ * q2 * (p0a * p0b / (d3 * d4 * d5 * d6)))) =
      G₀ * ((q1 * q2) *
        (p0a * p0b * p1 * p2 * p3 * p4 / (d1 * d2 * d3 * d4 * d5 * d6)) * (kp / dl)) := by
  simp only [div_eq_mul_inv, mul_inv]; ring

private theorem ternary_prod_poch_norm
    (c p1 p2 p3 p4 d1 d2 : ℝ) :
    (p1 * p2 * p3 * p4) / ((c * d1) * (c * d2)) =
      (1 / c ^ 2) * (p1 * p2 * p3 * p4 / (d1 * d2)) := by
  ring

private theorem ternary_gamma_poch_norm
    (U1 U2 G1 G2 c p1 p2 q1 q2 q3 q4 : ℝ) :
    (U1 * p1) * (U2 * p2) * (G1 * (c * q1 * q2)⁻¹) * (G2 * (c * q3 * q4)⁻¹) =
      U1 * U2 * G1 * G2 * (1 * (c ^ 2)⁻¹) * (p1 * p2 * (q1 * q2 * q3 * q4)⁻¹) := by
  simp only [mul_inv]; ring

/-- Explicit Pochhammer-series specialization of `ternary_acceleration`. -/
theorem ternary_hasSum_of_term_eq {a b c d e f n B K targetVal : ℝ} {targetTerm : ℕ → ℝ}
    (hs : 1 < 2 * n + c + d - e - f)
    (ha : ∀ m : ℕ, a + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0)
    (hna : ∀ m : ℕ, n + a + m ≠ 0) (hnb : ∀ m : ℕ, n + b + m ≠ 0)
    (hu₁ : ∀ m : ℕ, a + f + m ≠ 0) (hu₂ : ∀ m : ℕ, b + e + m ≠ 0)
    (hl₁ : ∀ m : ℕ, n + a + d + 2 + m ≠ 0) (hl₂ : ∀ m : ℕ, n + b + c + 2 + m ≠ 0)
    (hbase : gammaKernelSum (a + f) (b + e) (n + a + d) (n + b + c) = B)
    (hval : targetVal =
      K * (Real.Gamma (n + a + d + 2) * Real.Gamma (n + b + c + 2) /
        (Real.Gamma (a + f) * Real.Gamma (b + e)) * B))
    (hterm : ∀ j : ℕ, targetTerm j =
      K * ((1 / 64 : ℝ) ^ j *
        (pochhammer (a + f) j * pochhammer (b + e) j *
          pochhammer (n + d - f) j * pochhammer (n + a - b + d - e) j *
          pochhammer (n + b - a + c - f) j * pochhammer (n + c - e) j /
          (pochhammer ((2 * n + c + d - e - f - 1) / 2) j *
            pochhammer ((2 * n + c + d - e - f) / 2) j *
            pochhammer ((n + a + d + 2) / 2) j * pochhammer ((n + a + d + 3) / 2) j *
            pochhammer ((n + b + c + 2) / 2) j * pochhammer ((n + b + c + 3) / 2) j)) *
        (ternaryKernelPoly (a + f) (b + e) (n + a + d) (n + b + c) j /
          ((2 * n + c + d - e - f - 1 + 2 * j) * (2 * n + c + d - e - f + 2 * j))))) :
    HasSum targetTerm targetVal := by
  let s := 2 * n + c + d - e - f
  let G₀ := gammaKernelTerm (a + f) (b + e) (n + a + d + 2) (n + b + c + 2) 0
  refine hasSum_pochhammer_of_accel (ternary_acceleration hs ha hb hna hnb hu₁ hu₂)
    (gamma_div_ne_zero hna hnb ha hb) (gammaKernelTerm_zero_ne_zero hu₁ hu₂ hl₁ hl₂)
    (by rw [ternary_eq_kernel ha hb hna hnb, hbase])
    (hval.trans (val_eq_div_gammaKernelTerm_zero hu₁ hu₂ hl₁ hl₂)) (fun j ↦ ?_) hterm
  congr 1
  have hpB :
      (∏ i ∈ Finset.range j,
        (n + d - f + (i : ℝ)) * (n + a - b + d - e + i) *
          (n + b - a + c - f + i) * (n + c - e + i) /
          ((s - 1 + 2 * i) * (s + 2 * i))) =
        (1 / 4 : ℝ) ^ j *
          (pochhammer (n + d - f) j * pochhammer (n + a - b + d - e) j *
            pochhammer (n + b - a + c - f) j * pochhammer (n + c - e) j /
            (pochhammer ((s - 1) / 2) j * pochhammer (s / 2) j)) := by
    simp_rw [Finset.prod_div_distrib, Finset.prod_mul_distrib,
      prod_lin1 (n + d - f), prod_lin1 (n + a - b + d - e),
      prod_lin1 (n + b - a + c - f), prod_lin1 (n + c - e),
      prod_lin 2 (s - 1) (by norm_num), prod_lin 2 s (by norm_num)]
    have h4 : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
      rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
    rw [one_div_pow, ternary_prod_poch_norm ((2 : ℝ) ^ j) _ _ _ _ _ _, h4]
  have hTj : gammaKernelTerm (a + f + j) (b + e + j)
      (n + a + d + 2 + 2 * j) (n + b + c + 2 + 2 * j) 0 =
      G₀ * (1 / 16 : ℝ) ^ j *
        (pochhammer (a + f) j * pochhammer (b + e) j /
          (pochhammer ((n + a + d + 2) / 2) j * pochhammer ((n + a + d + 3) / 2) j *
            pochhammer ((n + b + c + 2) / 2) j * pochhammer ((n + b + c + 3) / 2) j)) := by
    dsimp only [G₀]; rw [gammaKernelTerm_def, gammaKernelTerm_def]
    simp only [Nat.cast_zero, add_zero]
    rw [Gamma_add_nat_eq_mul_pochhammer hu₁ j, Gamma_add_nat_eq_mul_pochhammer hu₂ j,
      inv_Gamma_add_two_mul_nat_eq hl₁ j, inv_Gamma_add_two_mul_nat_eq hl₂ j,
      show n + a + d + 2 + 1 = n + a + d + 3 by ring,
      show n + b + c + 2 + 1 = n + b + c + 3 by ring, one_div_pow]
    have h16 : ((4 : ℝ) ^ j) ^ 2 = (16 : ℝ) ^ j := by
      rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
    simp only [div_eq_mul_inv]
    rw [← h16]
    exact ternary_gamma_poch_norm _ _ _ _ ((4 : ℝ) ^ j) _ _ _ _ _ _
  dsimp only [s] at hpB
  rw [hpB, hTj, rearrange_ternary_poch]
  rw [← mul_pow, show (1 / 4 : ℝ) * (1 / 16) = 1 / 64 by norm_num]


end Papers.arxiv_2505_14392
