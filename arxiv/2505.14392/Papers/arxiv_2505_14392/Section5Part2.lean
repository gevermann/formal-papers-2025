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
# Section 5 Hypergeometric Accelerations (Part 2: Families 5.3, 5.4, and 5.6)

This module proves under standard Lean axioms the remaining three Section 5 hypergeometric
Wilf–Zeilberger series accelerations and explicit Pochhammer-series specializations for the
third (`27/64`), fourth (`-1/27`), and sixth (`4/729`) input families of John M. Campbell,
*An iterative approach toward hypergeometric accelerations* (`arXiv:2505.14392v1`).

## Main declarations

* `Papers.arxiv_2505_14392.sec53KernelPoly`, `Papers.arxiv_2505_14392.sec53KernelPoly_def`,
  `Papers.arxiv_2505_14392.sec5_3_acceleration`,
  `Papers.arxiv_2505_14392.sec5_3_hasSum_of_term_eq`: negated-upper-argument acceleration of
  convergence rate `27/64` (`sec5Input3`).
* `Papers.arxiv_2505_14392.sec54KernelPoly`, `Papers.arxiv_2505_14392.sec54KernelPoly_def`,
  `Papers.arxiv_2505_14392.sec5_4_acceleration`,
  `Papers.arxiv_2505_14392.sec5_4_hasSum_of_term_eq`: paired-lower-argument acceleration of
  convergence rate `-1/27` (`sec5Input4`).
* `Papers.arxiv_2505_14392.sec56KernelPoly`, `Papers.arxiv_2505_14392.sec56KernelPoly_def`,
  `Papers.arxiv_2505_14392.sec5_6_acceleration`,
  `Papers.arxiv_2505_14392.sec5_6_hasSum_of_term_eq`: alternating squared-Pochhammer
  acceleration of convergence rate `4/729` (`sec5Input6`).

## Source correspondence

* Section 5 (`IterativeV227.tex`, lines 2452–2478, 2495–2508): `sec5_3_acceleration`,
  `sec5_4_acceleration`, `sec5_6_acceleration` and their Pochhammer specializations.

## Formalization Notes

None.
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

private theorem altKernelTerm_zero_ne_zero {u l : ℝ}
    (hu : ∀ m : ℕ, u + m ≠ 0) (hl : ∀ m : ℕ, l + m ≠ 0) :
    altKernelTerm u l 0 ≠ 0 := by
  rw [altKernelTerm_def, pow_zero, one_mul]
  exact gammaKernelTerm_zero_ne_zero hu hu hl hl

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

private theorem val_eq_div_altKernelTerm_zero {u l K B : ℝ}
    (hu : ∀ m : ℕ, u + m ≠ 0) (hl : ∀ m : ℕ, l + m ≠ 0) :
    K * (Real.Gamma l ^ 2 / Real.Gamma u ^ 2 * B) =
      K * (B / altKernelTerm u l 0) := by
  have gu := Real.Gamma_ne_zero (ne_neg_nat_of_add_ne_zero hu)
  have gl := Real.Gamma_ne_zero (ne_neg_nat_of_add_ne_zero hl)
  rw [altKernelTerm_def, pow_zero, one_mul, gammaKernelTerm_def]
  simp only [Nat.cast_zero, add_zero]
  field_simp [gu, gl]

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

private theorem epb_add_nat (β : ℝ) : EventualPolyBound (fun j : ℕ ↦ β + (j : ℝ)) :=
  (epb_const β).add epb_nat

private theorem epb_sub_nat (β : ℝ) : EventualPolyBound (fun j : ℕ ↦ β - (j : ℝ)) :=
  (epb_const β).sub epb_nat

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

/-! ### Section 5.3 negated-upper acceleration (`sec5Input3`, rate `27/64`) -/

/-- Numerator polynomial along `(u₁ - j, u₂, l₁ + 2j, l₂ + j)` for `sec5Input3`. -/
def sec53KernelPoly (u₁ u₂ l₁ l₂ : ℝ) (j : ℕ) : ℝ :=
  (l₂ + j) * (l₁ + 1 + 2 * j) *
    (((l₁ + 2 * j) * (l₂ - 1 + j) *
          (l₁ + l₂ - u₁ - u₂ + 4 * j) * (l₁ + l₂ - u₁ - u₂ + 1 + 4 * j) +
        (l₁ - u₁ + 3 * j) * (l₁ - u₂ + 2 * j) *
          ((l₂ - 1 + j) * (l₁ + l₂ - u₁ - u₂ + 1 + 4 * j) +
            (l₁ + 1 - u₁ + 3 * j) * (l₁ + 1 - u₂ + 2 * j))) *
        (u₁ - 1 - j) * (l₁ + l₂ - u₁ - u₂ + 2 + 4 * j) +
      (l₁ - u₁ + 3 * j) * (l₁ - u₂ + 2 * j) * (l₁ + 1 - u₁ + 3 * j) *
        (l₁ + 1 - u₂ + 2 * j) * (l₂ - u₁ + 2 * j) * (l₂ - u₂ + j))

/-- Unfolding identity for `sec53KernelPoly`. -/
theorem sec53KernelPoly_def (u₁ u₂ l₁ l₂ : ℝ) (j : ℕ) :
    sec53KernelPoly u₁ u₂ l₁ l₂ j =
      (l₂ + j) * (l₁ + 1 + 2 * j) *
        (((l₁ + 2 * j) * (l₂ - 1 + j) *
              (l₁ + l₂ - u₁ - u₂ + 4 * j) * (l₁ + l₂ - u₁ - u₂ + 1 + 4 * j) +
            (l₁ - u₁ + 3 * j) * (l₁ - u₂ + 2 * j) *
              ((l₂ - 1 + j) * (l₁ + l₂ - u₁ - u₂ + 1 + 4 * j) +
                (l₁ + 1 - u₁ + 3 * j) * (l₁ + 1 - u₂ + 2 * j))) *
            (u₁ - 1 - j) * (l₁ + l₂ - u₁ - u₂ + 2 + 4 * j) +
          (l₁ - u₁ + 3 * j) * (l₁ - u₂ + 2 * j) * (l₁ + 1 - u₁ + 3 * j) *
            (l₁ + 1 - u₂ + 2 * j) * (l₂ - u₁ + 2 * j) * (l₂ - u₂ + j)) := by rfl

private theorem sec53_rec {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (hu₁ : ∀ z : ℤ, u₁ ≠ z) (hu₂ : ∀ m : ℕ, u₂ + m ≠ 0) (i : ℕ) :
    gammaKernelSum (u₁ - i) u₂ (l₁ + 2 * i) (l₂ + i) =
      (sec53KernelPoly u₁ u₂ l₁ l₂ i /
          ((l₁ + l₂ - u₁ - u₂ - 1 + 4 * i) * (l₁ + l₂ - u₁ - u₂ + 4 * i) *
            (l₁ + l₂ - u₁ - u₂ + 1 + 4 * i) * (l₁ + l₂ - u₁ - u₂ + 2 + 4 * i))) *
        gammaKernelTerm (u₁ - 1 - i) u₂ (l₁ + 2 + 2 * i) (l₂ + 1 + i) 0 +
      -((l₁ - u₁ + 3 * i) * (l₁ + 1 - u₁ + 3 * i) * (l₁ + 2 - u₁ + 3 * i) *
          (l₁ - u₂ + 2 * i) * (l₁ + 1 - u₂ + 2 * i) *
          (l₂ - u₁ + 2 * i) * (l₂ + 1 - u₁ + 2 * i) * (l₂ - u₂ + i) /
        ((l₁ + l₂ - u₁ - u₂ - 1 + 4 * i) * (l₁ + l₂ - u₁ - u₂ + 4 * i) *
          (l₁ + l₂ - u₁ - u₂ + 1 + 4 * i) * (l₁ + l₂ - u₁ - u₂ + 2 + 4 * i))) *
        gammaKernelSum (u₁ - (i + 1 : ℕ)) u₂ (l₁ + 2 * (i + 1 : ℕ)) (l₂ + (i + 1 : ℕ)) := by
  let s := l₁ + l₂ - u₁ - u₂
  have hstep := gammaKernelSum_step_sec53 (u₁ := u₁ - i) (u₂ := u₂) (l₁ := l₁ + 2 * i)
    (l₂ := l₂ + i) (by linarith) (sub_one_sub_nat_add_ne_zero_of_ne_int hu₁ i) hu₂
  have hs1 : s - 1 + 4 * (i : ℝ) ≠ 0 := by dsimp [s]; linarith
  have hs0 : s + 4 * (i : ℝ) ≠ 0 := by dsimp [s]; linarith
  have hs2 : s + 1 + 4 * (i : ℝ) ≠ 0 := by dsimp [s]; linarith
  have hs3 : s + 2 + 4 * (i : ℝ) ≠ 0 := by dsimp [s]; linarith
  have hd1 : (l₁ + 2 * i) + (l₂ + i) - (u₁ - i) - u₂ - 1 = s - 1 + 4 * i := by dsimp [s]; ring
  have hd0 : (l₁ + 2 * i) + (l₂ + i) - (u₁ - i) - u₂ = s + 4 * i := by dsimp [s]; ring
  have hd2 : (l₁ + 2 * i) + (l₂ + i) - (u₁ - i) - u₂ + 1 = s + 1 + 4 * i := by dsimp [s]; ring
  have hd3 : (l₁ + 2 * i) + (l₂ + i) - (u₁ - i) - u₂ + 2 = s + 2 + 4 * i := by dsimp [s]; ring
  rw [hd3, hd2, hd1, hd0] at hstep
  rw [sec53KernelPoly_def, Nat.cast_succ,
    show u₁ - ((i : ℝ) + 1) = u₁ - i - 1 by ring,
    show u₁ - 1 - (i : ℝ) = u₁ - i - 1 by ring,
    show l₁ + 2 * ((i : ℝ) + 1) = l₁ + 2 * i + 2 by ring,
    show l₂ + ((i : ℝ) + 1) = l₂ + i + 1 by ring,
    show l₁ + 2 + 2 * (i : ℝ) = l₁ + 2 * i + 2 by ring,
    show l₂ + 1 + (i : ℝ) = l₂ + i + 1 by ring,
    show l₁ + l₂ - u₁ - u₂ = s from rfl, hstep, sub_eq_add_neg, ← neg_mul]
  congr 1
  · congr 1
    rw [show l₁ + 2 * (i : ℝ) - (u₁ - i) = l₁ - u₁ + 3 * i by ring,
      show l₁ + 2 * (i : ℝ) - u₂ = l₁ - u₂ + 2 * i by ring,
      show l₁ + 2 * (i : ℝ) + 1 - (u₁ - i) = l₁ + 1 - u₁ + 3 * i by ring,
      show l₁ + 2 * (i : ℝ) + 1 - u₂ = l₁ + 1 - u₂ + 2 * i by ring,
      show l₂ + (i : ℝ) - (u₁ - i) = l₂ - u₁ + 2 * i by ring,
      show l₂ + (i : ℝ) - u₂ = l₂ - u₂ + i by ring,
      show l₂ + (i : ℝ) - 1 = l₂ - 1 + i by ring,
      show (l₁ + 2 * (i : ℝ) + 1) * (l₂ + i) = (l₂ + i) * (l₁ + 1 + 2 * i) by ring]
    have hcomb : ∀ (P Q C D₁ D₂ : ℝ), D₁ ≠ 0 → D₂ ≠ 0 →
        P * Q / D₁ * (u₁ - i - 1) + C / D₁ * (P / D₂) =
          P * (Q * (u₁ - i - 1) * D₂ + C) / (D₁ * D₂) := fun P Q C D₁ D₂ h1 h2 ↦ by
      field_simp [h1, h2]
    rw [show l₁ + 2 * (i : ℝ) + 1 = l₁ + 1 + 2 * i by ring]
    exact hcomb ((l₂ + i) * (l₁ + 1 + 2 * i)) _ _ _ _
      (mul_ne_zero (mul_ne_zero hs1 hs0) hs2) hs3
  · congr 1; congr 1
    rw [show l₁ + 2 * (i : ℝ) - (u₁ - i) = l₁ - u₁ + 3 * i by ring,
      show l₁ + 2 * (i : ℝ) - u₂ = l₁ - u₂ + 2 * i by ring,
      show l₁ + 2 * (i : ℝ) + 1 - (u₁ - i) = l₁ + 1 - u₁ + 3 * i by ring,
      show l₁ + 2 * (i : ℝ) + 1 - u₂ = l₁ + 1 - u₂ + 2 * i by ring,
      show l₂ + (i : ℝ) - (u₁ - i) = l₂ - u₁ + 2 * i by ring,
      show l₂ + (i : ℝ) - u₂ = l₂ - u₂ + i by ring,
      show l₁ + 2 * (i : ℝ) + 2 - (u₁ - i) = l₁ + 2 - u₁ + 3 * i by ring,
      show l₂ + (i : ℝ) + 1 - (u₁ - i) = l₂ + 1 - u₁ + 2 * i by ring]
    have hperm : ∀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : ℝ,
        x₁ * x₂ * x₃ * x₄ * x₅ * x₆ * x₇ * x₈ = x₁ * x₃ * x₇ * x₂ * x₄ * x₅ * x₈ * x₆ :=
      fun _ _ _ _ _ _ _ _ ↦ by ring
    exact congrArg (· / _) (hperm _ _ _ _ _ _ _ _)

private theorem sec53_w_eq {u₁ u₂ l₁ l₂ : ℝ} (hu₁ : ∀ z : ℤ, u₁ ≠ z) (j : ℕ) :
    gammaKernelTerm (u₁ - j) u₂ (l₁ + 2 * j) (l₂ + j) 0 =
      ((u₁ - 1 - j) * (l₁ + 2 * j) * (l₁ + 1 + 2 * j) * (l₂ + j)) *
        gammaKernelTerm (u₁ - 1 - j) u₂ (l₁ + 2 + 2 * j) (l₂ + 1 + j) 0 := by
  have hu_j : (u₁ - 1 - j) + ((0 : ℕ) : ℝ) ≠ 0 := by
    simpa [sub_sub, add_comm] using sub_one_sub_nat_add_ne_zero_of_ne_int hu₁ j 0
  have hgu := gammaKernelTerm_add_u1 (u₁ := u₁ - 1 - j) (u₂ := u₂)
    (l₁ := l₁ + 2 + 2 * j) (l₂ := l₂ + 1 + j) hu_j
  rw [← mul_gammaKernelTerm_add_l2 (u₁ - j) u₂ (l₁ + 2 * j) (l₂ + j) 0,
    ← mul_gammaKernelTerm_add_l1 (u₁ - j) u₂ (l₁ + 2 * j) (l₂ + j + 1) 0,
    ← mul_gammaKernelTerm_add_l1 (u₁ - j) u₂ (l₁ + 2 * j + 1) (l₂ + j + 1) 0,
    show u₁ - (j : ℝ) = (u₁ - 1 - j) + 1 by ring,
    show l₁ + 2 * (j : ℝ) + 1 + 1 = l₁ + 2 + 2 * j by ring,
    show l₂ + (j : ℝ) + 1 = l₂ + 1 + j by ring, hgu]
  simp only [Nat.cast_zero, add_zero]
  ring

private theorem sec53_ratio {u₁ u₂ l₁ l₂ : ℝ} (hu₁ : ∀ z : ℤ, u₁ ≠ z)
    (hw : ∀ᶠ i : ℕ in atTop, gammaKernelTerm (u₁ - i) u₂ (l₁ + 2 * i) (l₂ + i) 0 ≠ 0) :
    Tendsto (fun i : ℕ ↦
      |-((l₁ - u₁ + 3 * i) * (l₁ + 1 - u₁ + 3 * i) * (l₁ + 2 - u₁ + 3 * i) *
          (l₁ - u₂ + 2 * i) * (l₁ + 1 - u₂ + 2 * i) *
          (l₂ - u₁ + 2 * i) * (l₂ + 1 - u₁ + 2 * i) * (l₂ - u₂ + i) /
        ((l₁ + l₂ - u₁ - u₂ - 1 + 4 * i) * (l₁ + l₂ - u₁ - u₂ + 4 * i) *
          (l₁ + l₂ - u₁ - u₂ + 1 + 4 * i) * (l₁ + l₂ - u₁ - u₂ + 2 + 4 * i))) *
        (gammaKernelTerm (u₁ - (i + 1 : ℕ)) u₂ (l₁ + 2 * (i + 1 : ℕ)) (l₂ + (i + 1 : ℕ)) 0 /
          gammaKernelTerm (u₁ - i) u₂ (l₁ + 2 * i) (l₂ + i) 0)|)
      atTop (𝓝 (27 / 64 : ℝ)) := by
  let s := l₁ + l₂ - u₁ - u₂
  have hlim := ((((((((tendsto_linear_div_linear 3 (l₁ - u₁) 4 (s - 1) (by norm_num)).mul
    (tendsto_linear_div_linear 3 (l₁ + 1 - u₁) 4 s (by norm_num))).mul
    (tendsto_linear_div_linear 3 (l₁ + 2 - u₁) 4 (s + 1) (by norm_num))).mul
    (tendsto_linear_div_linear 2 (l₁ - u₂) 4 (s + 2) (by norm_num))).mul
    (tendsto_linear_div_linear 2 (l₁ + 1 - u₂) (-1) (u₁ - 1) (by norm_num))).mul
    (tendsto_linear_div_linear 2 (l₂ - u₁) 2 l₁ (by norm_num))).mul
    (tendsto_linear_div_linear 2 (l₂ + 1 - u₁) 2 (l₁ + 1) (by norm_num))).mul
    (tendsto_linear_div_linear 1 (l₂ - u₂) 1 l₂ (by norm_num))).neg.abs
  rw [show |-((3 / 4 * (3 / 4) * (3 / 4) * (2 / 4) * (2 / -1) * (2 / 2) * (2 / 2) *
    (1 / 1)) : ℝ)| = 27 / 64 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [hw] with i hwi
  congr 1
  have hw1 : gammaKernelTerm (u₁ - (i + 1 : ℕ)) u₂ (l₁ + 2 * (i + 1 : ℕ)) (l₂ + (i + 1 : ℕ)) 0 =
      gammaKernelTerm (u₁ - 1 - i) u₂ (l₁ + 2 + 2 * i) (l₂ + 1 + i) 0 := by
    rw [Nat.cast_succ, show u₁ - ((i : ℝ) + 1) = u₁ - 1 - i by ring,
      show l₁ + 2 * ((i : ℝ) + 1) = l₁ + 2 + 2 * i by ring,
      show l₂ + ((i : ℝ) + 1) = l₂ + 1 + i by ring]
  have hvi : gammaKernelTerm (u₁ - 1 - i) u₂ (l₁ + 2 + 2 * i) (l₂ + 1 + i) 0 ≠ 0 :=
    fun h0 ↦ hwi (by rw [sec53_w_eq hu₁ i, h0, mul_zero])
  have hvdiv : gammaKernelTerm (u₁ - 1 - i) u₂ (l₁ + 2 + 2 * i) (l₂ + 1 + i) 0 /
        (((u₁ - 1 - i) * (l₁ + 2 * i) * (l₁ + 1 + 2 * i) * (l₂ + i)) *
          gammaKernelTerm (u₁ - 1 - i) u₂ (l₁ + 2 + 2 * i) (l₂ + 1 + i) 0) =
      1 / ((u₁ - 1 - i) * (l₁ + 2 * i) * (l₁ + 1 + 2 * i) * (l₂ + i)) := by
    simpa using mul_div_mul_right (1 : ℝ)
      ((u₁ - 1 - i) * (l₁ + 2 * i) * (l₁ + 1 + 2 * i) * (l₂ + i)) hvi
  have hratio_eq : ∀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ : ℝ,
      -((a₁ / d₁) * (a₂ / d₂) * (a₃ / d₃) * (a₄ / d₄) *
          (a₅ / d₅) * (a₆ / d₆) * (a₇ / d₇) * (a₈ / d₈)) =
        -(a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ / (d₁ * d₂ * d₃ * d₄)) *
          (1 / (d₅ * d₆ * d₇ * d₈)) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by ring
  rw [hw1, sec53_w_eq hu₁ i, hvdiv]
  dsimp only [s]
  rw [show (3 : ℝ) * i + (l₁ - u₁) = l₁ - u₁ + 3 * i by ring,
    show (3 : ℝ) * i + (l₁ + 1 - u₁) = l₁ + 1 - u₁ + 3 * i by ring,
    show (3 : ℝ) * i + (l₁ + 2 - u₁) = l₁ + 2 - u₁ + 3 * i by ring,
    show (2 : ℝ) * i + (l₁ - u₂) = l₁ - u₂ + 2 * i by ring,
    show (2 : ℝ) * i + (l₁ + 1 - u₂) = l₁ + 1 - u₂ + 2 * i by ring,
    show (2 : ℝ) * i + (l₂ - u₁) = l₂ - u₁ + 2 * i by ring,
    show (2 : ℝ) * i + (l₂ + 1 - u₁) = l₂ + 1 - u₁ + 2 * i by ring,
    show (1 : ℝ) * i + (l₂ - u₂) = l₂ - u₂ + i by ring,
    show (4 : ℝ) * i + (l₁ + l₂ - u₁ - u₂ - 1) = l₁ + l₂ - u₁ - u₂ - 1 + 4 * i by ring,
    show (4 : ℝ) * i + (l₁ + l₂ - u₁ - u₂) = l₁ + l₂ - u₁ - u₂ + 4 * i by ring,
    show (4 : ℝ) * i + (l₁ + l₂ - u₁ - u₂ + 1) = l₁ + l₂ - u₁ - u₂ + 1 + 4 * i by ring,
    show (4 : ℝ) * i + (l₁ + l₂ - u₁ - u₂ + 2) = l₁ + l₂ - u₁ - u₂ + 2 + 4 * i by ring,
    show (-1 : ℝ) * i + (u₁ - 1) = u₁ - 1 - i by ring,
    show (2 : ℝ) * i + l₁ = l₁ + 2 * i by ring,
    show (2 : ℝ) * i + (l₁ + 1) = l₁ + 1 + 2 * i by ring,
    show (1 : ℝ) * i + l₂ = l₂ + i by ring]
  exact hratio_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem sec53_kernelPoly_epb (u₁ u₂ l₁ l₂ : ℝ) :
    EventualPolyBound (fun j ↦ sec53KernelPoly u₁ u₂ l₁ l₂ j) := by
  have p1 := (epb_add_nat l₂).mul (epb_lin (l₁ + 1) 2)
  have p2 := (((epb_lin l₁ 2).mul (epb_add_nat (l₂ - 1))).mul
    (epb_lin (l₁ + l₂ - u₁ - u₂) 4)).mul (epb_lin (l₁ + l₂ - u₁ - u₂ + 1) 4)
  have p3 := ((epb_lin (l₁ - u₁) 3).mul (epb_lin (l₁ - u₂) 2)).mul
    (((epb_add_nat (l₂ - 1)).mul (epb_lin (l₁ + l₂ - u₁ - u₂ + 1) 4)).add
      ((epb_lin (l₁ + 1 - u₁) 3).mul (epb_lin (l₁ + 1 - u₂) 2)))
  have p4 := (((p2.add p3).mul (epb_sub_nat (u₁ - 1))).mul
    (epb_lin (l₁ + l₂ - u₁ - u₂ + 2) 4)).add
    ((((((epb_lin (l₁ - u₁) 3).mul (epb_lin (l₁ - u₂) 2)).mul
      (epb_lin (l₁ + 1 - u₁) 3)).mul (epb_lin (l₁ + 1 - u₂) 2)).mul
      (epb_lin (l₂ - u₁) 2)).mul (epb_add_nat (l₂ - u₂)))
  exact (p1.mul p4).congr fun j ↦ (sec53KernelPoly_def u₁ u₂ l₁ l₂ j).symm

private theorem gammaKernelSum_hasSum_sec53 {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (hu₁ : ∀ z : ℤ, u₁ ≠ z) (hu₂ : ∀ m : ℕ, u₂ + m ≠ 0) :
    HasSum
      (fun j : ℕ ↦
        (∏ i ∈ Finset.range j,
          -((l₁ - u₁ + 3 * i) * (l₁ + 1 - u₁ + 3 * i) * (l₁ + 2 - u₁ + 3 * i) *
              (l₁ - u₂ + 2 * i) * (l₁ + 1 - u₂ + 2 * i) *
              (l₂ - u₁ + 2 * i) * (l₂ + 1 - u₁ + 2 * i) * (l₂ - u₂ + i) /
            ((l₁ + l₂ - u₁ - u₂ - 1 + 4 * i) * (l₁ + l₂ - u₁ - u₂ + 4 * i) *
              (l₁ + l₂ - u₁ - u₂ + 1 + 4 * i) * (l₁ + l₂ - u₁ - u₂ + 2 + 4 * i)))) *
          ((sec53KernelPoly u₁ u₂ l₁ l₂ j /
              ((l₁ + l₂ - u₁ - u₂ - 1 + 4 * j) * (l₁ + l₂ - u₁ - u₂ + 4 * j) *
                (l₁ + l₂ - u₁ - u₂ + 1 + 4 * j) * (l₁ + l₂ - u₁ - u₂ + 2 + 4 * j))) *
            gammaKernelTerm (u₁ - 1 - j) u₂ (l₁ + 2 + 2 * j) (l₂ + 1 + j) 0))
      (gammaKernelSum u₁ u₂ l₁ l₂) := by
  have hw : ∀ᶠ i : ℕ in atTop,
      gammaKernelTerm (u₁ - i) u₂ (l₁ + 2 * i) (l₂ + i) 0 ≠ 0 := by
    simpa [one_mul] using eventually_gammaKernelTerm_zero_ne_zero (u₁ := fun i ↦ u₁ - i)
      (u₂ := fun _ ↦ u₂) l₁ l₂ (dl₁ := 2) (dl₂ := 1) (by omega) (by omega)
      (fun i ↦ sub_nat_add_ne_zero_of_ne_int hu₁ i) (fun _ ↦ hu₂)
  obtain ⟨M₀, C₁, _, hC₁⟩ := exists_uniform_abs_gammaKernelSum_le_neg u₁ u₂ l₁ l₂
    (dl₁ := 2) (dl₂ := 1) (by omega) (by omega)
    (fun m k ↦ sub_nat_add_ne_zero_of_ne_int hu₁ m k) hu₂
  have hS : ∀ᶠ m : ℕ in atTop,
      |gammaKernelSum (u₁ - m) u₂ (l₁ + 2 * m) (l₂ + m)| ≤
        C₁ * (1 + (m : ℝ)) ^ 0 *
          |gammaKernelTerm (u₁ - m) u₂ (l₁ + 2 * m) (l₂ + m) 0| := by
    filter_upwards [eventually_ge_atTop M₀] with m hm
    simpa [one_mul] using hC₁ m hm
  have hR_epb : EventualPolyBound (fun j : ℕ ↦
      sec53KernelPoly u₁ u₂ l₁ l₂ j /
        ((l₁ + l₂ - u₁ - u₂ - 1 + 4 * j) * (l₁ + l₂ - u₁ - u₂ + 4 * j) *
          (l₁ + l₂ - u₁ - u₂ + 1 + 4 * j) * (l₁ + l₂ - u₁ - u₂ + 2 + 4 * j))) :=
    ((sec53_kernelPoly_epb u₁ u₂ l₁ l₂).mul
      ((((epb_inv_lin (l₁ + l₂ - u₁ - u₂ - 1) 4 (by norm_num)).mul
        (epb_inv_lin (l₁ + l₂ - u₁ - u₂) 4 (by norm_num))).mul
        (epb_inv_lin (l₁ + l₂ - u₁ - u₂ + 1) 4 (by norm_num))).mul
        (epb_inv_lin (l₁ + l₂ - u₁ - u₂ + 2) 4 (by norm_num)))).congr fun j ↦ by
      simp only [div_eq_mul_inv, mul_inv]
  have hQinv : EventualPolyBound
      (fun j : ℕ ↦ ((u₁ - 1 - j) * (l₁ + 2 * j) * (l₁ + 1 + 2 * j) * (l₂ + j))⁻¹) :=
    ((((epb_inv_lin (u₁ - 1) (-1) (by norm_num)).mul
      (epb_inv_lin l₁ 2 (by norm_num))).mul (epb_inv_lin (l₁ + 1) 2 (by norm_num))).mul
      (epb_inv_lin l₂ 1 (by norm_num))).congr fun j ↦ by simp only [mul_inv]; ring
  obtain ⟨D₂, C₂, hA⟩ := eventually_abs_mul_le_of_epb hw (sec53_w_eq hu₁) hR_epb hQinv
  simpa only [Nat.cast_zero, mul_zero, sub_zero, add_zero] using
    hasSum_of_step_and_gauge 0 D₂ (by norm_num) (by norm_num) (sec53_rec hs hu₁ hu₂) hw
      (sec53_ratio hu₁ hw) hS hA

private theorem sec53_eq_kernel {a b c d e f n : ℝ}
    (hneg_a : ∀ m : ℕ, -a + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0)
    (hna : ∀ m : ℕ, n + a + m ≠ 0) (hn : ∀ m : ℕ, n + m ≠ 0) :
    inputSum (sec5Input3 b c d e f) n a =
      (Real.Gamma (n + a) * Real.Gamma n / (Real.Gamma (-a) * Real.Gamma b)) *
        gammaKernelSum (-a + f) (b + e) (n + a + d) (n + c) := by
  rw [inputSum_def]; simp_rw [sec5Input3_def]
  exact tsum_shiftedPochhammer_quot_eq_gammaKernelSum f e d c
    (ne_neg_nat_of_add_ne_zero hneg_a) (ne_neg_nat_of_add_ne_zero hb)
    (ne_neg_nat_of_add_ne_zero hna) (ne_neg_nat_of_add_ne_zero hn)

/-- Pattern `(1, 1)` negated-upper-argument acceleration for `sec5Input3` with rate `27/64`. -/
theorem sec5_3_acceleration {a b c d e f n : ℝ}
    (hs : 1 < 2 * n + 2 * a + c + d - b - e - f)
    (hneg_a : ∀ m : ℕ, -a + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0)
    (hna : ∀ m : ℕ, n + a + m ≠ 0) (hn : ∀ m : ℕ, n + m ≠ 0)
    (hu₁ : ∀ z : ℤ, -a + f ≠ z) (hu₂ : ∀ m : ℕ, b + e + m ≠ 0) :
    HasSum
      (fun j : ℕ ↦
        (Real.Gamma (n + a) * Real.Gamma n / (Real.Gamma (-a) * Real.Gamma b)) *
          ((∏ i ∈ Finset.range j,
              -((n + 2 * a + d - f + 3 * i) * (n + 2 * a + d - f + 1 + 3 * i) *
                  (n + 2 * a + d - f + 2 + 3 * i) *
                  (n + a + d - b - e + 2 * i) * (n + a + d - b - e + 1 + 2 * i) *
                  (n + a + c - f + 2 * i) * (n + a + c - f + 1 + 2 * i) *
                  (n + c - b - e + i) /
                ((2 * n + 2 * a + c + d - b - e - f - 1 + 4 * i) *
                  (2 * n + 2 * a + c + d - b - e - f + 4 * i) *
                  (2 * n + 2 * a + c + d - b - e - f + 1 + 4 * i) *
                  (2 * n + 2 * a + c + d - b - e - f + 2 + 4 * i)))) *
            ((sec53KernelPoly (-a + f) (b + e) (n + a + d) (n + c) j /
                ((2 * n + 2 * a + c + d - b - e - f - 1 + 4 * j) *
                  (2 * n + 2 * a + c + d - b - e - f + 4 * j) *
                  (2 * n + 2 * a + c + d - b - e - f + 1 + 4 * j) *
                  (2 * n + 2 * a + c + d - b - e - f + 2 + 4 * j))) *
              gammaKernelTerm (-a + f - 1 - j) (b + e)
                (n + a + d + 2 + 2 * j) (n + c + 1 + j) 0)))
      (inputSum (sec5Input3 b c d e f) n a) := by
  rw [sec53_eq_kernel hneg_a hb hna hn]
  refine ((gammaKernelSum_hasSum_sec53 (u₁ := -a + f) (u₂ := b + e)
    (l₁ := n + a + d) (l₂ := n + c) (by linarith) hu₁ hu₂).mul_left _).congr_fun fun j ↦ ?_
  congr 1; congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show n + a + d - (-a + f) = n + 2 * a + d - f by ring,
      show n + a + d + 1 - (-a + f) = n + 2 * a + d - f + 1 by ring,
      show n + a + d + 2 - (-a + f) = n + 2 * a + d - f + 2 by ring,
      show n + a + d - (b + e) = n + a + d - b - e by ring,
      show n + a + d + 1 - (b + e) = n + a + d - b - e + 1 by ring,
      show n + c - (-a + f) = n + a + c - f by ring,
      show n + c + 1 - (-a + f) = n + a + c - f + 1 by ring,
      show n + c - (b + e) = n + c - b - e by ring,
      show n + a + d + (n + c) - (-a + f) - (b + e) - 1 =
        2 * n + 2 * a + c + d - b - e - f - 1 by ring,
      show n + a + d + (n + c) - (-a + f) - (b + e) =
        2 * n + 2 * a + c + d - b - e - f by ring]
  · congr 1; congr 1
    rw [show n + a + d + (n + c) - (-a + f) - (b + e) - 1 =
        2 * n + 2 * a + c + d - b - e - f - 1 by ring,
      show n + a + d + (n + c) - (-a + f) - (b + e) =
        2 * n + 2 * a + c + d - b - e - f by ring]

private theorem rearrange_sec53_poch
    (sgn1 sgn2 q p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 q7 q8 G₀ kp dl : ℝ) :
    (sgn1 * q * (p1 * p2 * p3 * p4 * p5 * p6 * p7 * p8 / (q1 * q2 * q3 * q4))) *
        ((kp / dl) * (G₀ * sgn2 / (q5 * q6 * q7 * q8))) =
      G₀ * ((sgn1 * sgn2 * q) *
        (p1 * p2 * p3 * p4 * p5 * p6 * p7 * p8 /
          (q1 * q2 * q3 * q4 * q5 * q6 * q7 * q8)) * (kp / dl)) := by
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Explicit Pochhammer-series specialization of `sec5_3_acceleration`. -/
theorem sec5_3_hasSum_of_term_eq {a b c d e f n B K targetVal : ℝ} {targetTerm : ℕ → ℝ}
    (hs : 1 < 2 * n + 2 * a + c + d - b - e - f)
    (hneg_a : ∀ m : ℕ, -a + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0)
    (hna : ∀ m : ℕ, n + a + m ≠ 0) (hn : ∀ m : ℕ, n + m ≠ 0)
    (hu₁ : ∀ z : ℤ, -a + f ≠ z) (hu₂ : ∀ m : ℕ, b + e + m ≠ 0)
    (hl₁ : ∀ m : ℕ, n + a + d + 2 + m ≠ 0) (hl₂ : ∀ m : ℕ, n + c + 1 + m ≠ 0)
    (hbase : gammaKernelSum (-a + f) (b + e) (n + a + d) (n + c) = B)
    (hval : targetVal =
      K * (Real.Gamma (n + a + d + 2) * Real.Gamma (n + c + 1) /
        (Real.Gamma (-a + f - 1) * Real.Gamma (b + e)) * B))
    (hterm : ∀ j : ℕ, targetTerm j =
      K * ((27 / 64 : ℝ) ^ j *
        (pochhammer ((n + 2 * a + d - f) / 3) j *
          pochhammer ((n + 2 * a + d - f + 1) / 3) j *
          pochhammer ((n + 2 * a + d - f + 2) / 3) j *
          pochhammer ((n + a + d - b - e) / 2) j *
          pochhammer ((n + a + d - b - e + 1) / 2) j *
          pochhammer ((n + a + c - f) / 2) j *
          pochhammer ((n + a + c - f + 1) / 2) j *
          pochhammer (n + c - b - e) j /
          (pochhammer ((2 * n + 2 * a + c + d - b - e - f - 1) / 4) j *
            pochhammer ((2 * n + 2 * a + c + d - b - e - f) / 4) j *
            pochhammer ((2 * n + 2 * a + c + d - b - e - f + 1) / 4) j *
            pochhammer ((2 * n + 2 * a + c + d - b - e - f + 2) / 4) j *
            pochhammer (a - f + 2) j *
            pochhammer ((n + a + d + 2) / 2) j * pochhammer ((n + a + d + 3) / 2) j *
            pochhammer (n + c + 1) j)) *
        (sec53KernelPoly (-a + f) (b + e) (n + a + d) (n + c) j /
          ((2 * n + 2 * a + c + d - b - e - f - 1 + 4 * j) *
            (2 * n + 2 * a + c + d - b - e - f + 4 * j) *
            (2 * n + 2 * a + c + d - b - e - f + 1 + 4 * j) *
            (2 * n + 2 * a + c + d - b - e - f + 2 + 4 * j))))) :
    HasSum targetTerm targetVal := by
  let s := 2 * n + 2 * a + c + d - b - e - f
  let G₀ := gammaKernelTerm (-a + f - 1) (b + e) (n + a + d + 2) (n + c + 1) 0
  have hu₁_sub : ∀ m : ℕ, -a + f - 1 + m ≠ 0 :=
    fun m ↦ by simpa using sub_one_sub_nat_add_ne_zero_of_ne_int hu₁ 0 m
  refine hasSum_pochhammer_of_accel (sec5_3_acceleration hs hneg_a hb hna hn hu₁ hu₂)
    (gamma_div_ne_zero hna hn hneg_a hb) (gammaKernelTerm_zero_ne_zero hu₁_sub hu₂ hl₁ hl₂)
    (by rw [sec53_eq_kernel hneg_a hb hna hn, hbase])
    (hval.trans (val_eq_div_gammaKernelTerm_zero hu₁_sub hu₂ hl₁ hl₂)) (fun j ↦ ?_) hterm
  congr 1
  have hpB :
      (∏ i ∈ Finset.range j,
        -((n + 2 * a + d - f + 3 * (i : ℝ)) * (n + 2 * a + d - f + 1 + 3 * i) *
            (n + 2 * a + d - f + 2 + 3 * i) *
            (n + a + d - b - e + 2 * i) * (n + a + d - b - e + 1 + 2 * i) *
            (n + a + c - f + 2 * i) * (n + a + c - f + 1 + 2 * i) *
            (n + c - b - e + i) /
          ((s - 1 + 4 * i) * (s + 4 * i) * (s + 1 + 4 * i) * (s + 2 + 4 * i)))) =
        (-1 : ℝ) ^ j * (27 / 16 : ℝ) ^ j *
          (pochhammer ((n + 2 * a + d - f) / 3) j *
            pochhammer ((n + 2 * a + d - f + 1) / 3) j *
            pochhammer ((n + 2 * a + d - f + 2) / 3) j *
            pochhammer ((n + a + d - b - e) / 2) j *
            pochhammer ((n + a + d - b - e + 1) / 2) j *
            pochhammer ((n + a + c - f) / 2) j *
            pochhammer ((n + a + c - f + 1) / 2) j *
            pochhammer (n + c - b - e) j /
            (pochhammer ((s - 1) / 4) j * pochhammer (s / 4) j *
              pochhammer ((s + 1) / 4) j * pochhammer ((s + 2) / 4) j)) := by
    simp_rw [Finset.prod_neg, Finset.card_range, Finset.prod_div_distrib,
      Finset.prod_mul_distrib, prod_lin 3 (n + 2 * a + d - f) (by norm_num),
      prod_lin 3 (n + 2 * a + d - f + 1) (by norm_num),
      prod_lin 3 (n + 2 * a + d - f + 2) (by norm_num),
      prod_lin 2 (n + a + d - b - e) (by norm_num),
      prod_lin 2 (n + a + d - b - e + 1) (by norm_num),
      prod_lin 2 (n + a + c - f) (by norm_num),
      prod_lin 2 (n + a + c - f + 1) (by norm_num),
      prod_lin1 (n + c - b - e), prod_lin 4 (s - 1) (by norm_num),
      prod_lin 4 s (by norm_num), prod_lin 4 (s + 1) (by norm_num),
      prod_lin 4 (s + 2) (by norm_num)]
    have h432 : (3 : ℝ) ^ j * (3 : ℝ) ^ j * (3 : ℝ) ^ j *
        (2 : ℝ) ^ j * (2 : ℝ) ^ j * (2 : ℝ) ^ j * (2 : ℝ) ^ j = (432 : ℝ) ^ j := by
      rw [← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]; norm_num
    have h256 : (4 : ℝ) ^ j * (4 : ℝ) ^ j * (4 : ℝ) ^ j * (4 : ℝ) ^ j = (256 : ℝ) ^ j := by
      rw [← mul_pow, ← mul_pow, ← mul_pow]; norm_num
    have h2716 : (432 : ℝ) ^ j / (256 : ℝ) ^ j = (27 / 16 : ℝ) ^ j := by
      rw [← div_pow]; norm_num
    rw [← h2716, ← h432, ← h256]
    simp only [div_eq_mul_inv, mul_inv]; ring
  have hTj : gammaKernelTerm (-a + f - 1 - j) (b + e)
      (n + a + d + 2 + 2 * j) (n + c + 1 + j) 0 =
      G₀ * (-1 : ℝ) ^ j * (1 / 4 : ℝ) ^ j /
        (pochhammer (a - f + 2) j *
          pochhammer ((n + a + d + 2) / 2) j * pochhammer ((n + a + d + 3) / 2) j *
          pochhammer (n + c + 1) j) := by
    dsimp only [G₀]; rw [gammaKernelTerm_def, gammaKernelTerm_def]
    simp only [Nat.cast_zero, add_zero]
    rw [Gamma_sub_nat_eq_div_pochhammer (two_sub_add_ne_zero_of_ne_int hu₁) j,
      inv_Gamma_add_two_mul_nat_eq hl₁ j, inv_Gamma_add_nat_eq hl₂ j,
      show 1 - (-a + f - 1) = a - f + 2 by ring,
      show n + a + d + 2 + 1 = n + a + d + 3 by ring, one_div_pow]
    simp only [div_eq_mul_inv, mul_inv]; ring
  dsimp only [s] at hpB
  have hTj' : gammaKernelTerm (-a + f - 1 - j) (b + e)
      (n + a + d + 2 + 2 * j) (n + c + 1 + j) 0 =
      G₀ * ((-1 : ℝ) ^ j * (1 / 4 : ℝ) ^ j) /
        (pochhammer (a - f + 2) j *
          pochhammer ((n + a + d + 2) / 2) j * pochhammer ((n + a + d + 3) / 2) j *
          pochhammer (n + c + 1) j) := by
    simpa [mul_assoc] using hTj
  rw [hpB, hTj', rearrange_sec53_poch]
  have hconst : (-1 : ℝ) ^ j * ((-1 : ℝ) ^ j * (1 / 4 : ℝ) ^ j) * (27 / 16 : ℝ) ^ j =
      (27 / 64 : ℝ) ^ j := by
    rw [← mul_assoc, ← mul_pow (-1) (-1), show (-1 : ℝ) * -1 = 1 by norm_num, one_pow,
      one_mul, ← mul_pow, show (1 / 4 : ℝ) * (27 / 16) = 27 / 64 by norm_num]
  rw [hconst]

/-! ### Section 5.4 paired-lower acceleration (`sec5Input4`, rate `-1/27`) -/

/-- Numerator polynomial along `(u₁ + j, u₂, l₁ + 2j, l₂ + 2j)` for `sec5Input4`. -/
def sec54KernelPoly (u₁ u₂ l₁ l₂ : ℝ) (j : ℕ) : ℝ :=
  (l₁ + 1 + 2 * j) * (l₂ + 1 + 2 * j) *
    ((l₁ + 2 * j) * (l₂ + 2 * j) *
        ((l₂ - 1 + 2 * j) * (l₁ + l₂ - u₁ - u₂ + 3 * j) +
          (l₁ - u₁ + j) * (l₁ - u₂ + 2 * j)) *
        (l₁ + l₂ - u₁ - u₂ + 1 + 3 * j) +
      (l₁ - u₁ + j) * (l₁ - u₂ + 2 * j) * (l₂ - u₁ + j) * (l₂ - u₂ + 2 * j) *
        (l₁ + l₂ + 1 - u₂ + 4 * j))

/-- Unfolding identity for `sec54KernelPoly`. -/
theorem sec54KernelPoly_def (u₁ u₂ l₁ l₂ : ℝ) (j : ℕ) :
    sec54KernelPoly u₁ u₂ l₁ l₂ j =
      (l₁ + 1 + 2 * j) * (l₂ + 1 + 2 * j) *
        ((l₁ + 2 * j) * (l₂ + 2 * j) *
            ((l₂ - 1 + 2 * j) * (l₁ + l₂ - u₁ - u₂ + 3 * j) +
              (l₁ - u₁ + j) * (l₁ - u₂ + 2 * j)) *
            (l₁ + l₂ - u₁ - u₂ + 1 + 3 * j) +
          (l₁ - u₁ + j) * (l₁ - u₂ + 2 * j) * (l₂ - u₁ + j) * (l₂ - u₂ + 2 * j) *
            (l₁ + l₂ + 1 - u₂ + 4 * j)) := by rfl

private theorem sec54_rec {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (hu₁ : ∀ m : ℕ, u₁ + m ≠ 0) (hu₂ : ∀ m : ℕ, u₂ + m ≠ 0) (i : ℕ) :
    gammaKernelSum (u₁ + i) u₂ (l₁ + 2 * i) (l₂ + 2 * i) =
      (sec54KernelPoly u₁ u₂ l₁ l₂ i /
          ((l₁ + l₂ - u₁ - u₂ - 1 + 3 * i) * (l₁ + l₂ - u₁ - u₂ + 3 * i) *
            (l₁ + l₂ - u₁ - u₂ + 1 + 3 * i))) *
        gammaKernelTerm (u₁ + i) u₂ (l₁ + 2 + 2 * i) (l₂ + 2 + 2 * i) 0 +
      -((l₁ - u₁ + i) * (l₁ - u₂ + 2 * i) * (l₁ + 1 - u₂ + 2 * i) *
          (l₂ - u₁ + i) * (l₂ - u₂ + 2 * i) * (l₂ + 1 - u₂ + 2 * i) /
        ((l₁ + l₂ - u₁ - u₂ - 1 + 3 * i) * (l₁ + l₂ - u₁ - u₂ + 3 * i) *
          (l₁ + l₂ - u₁ - u₂ + 1 + 3 * i))) *
        gammaKernelSum (u₁ + (i + 1 : ℕ)) u₂ (l₁ + 2 * (i + 1 : ℕ)) (l₂ + 2 * (i + 1 : ℕ)) := by
  let s := l₁ + l₂ - u₁ - u₂
  have hstep := gammaKernelSum_step_sec54 (u₁ := u₁ + i) (u₂ := u₂) (l₁ := l₁ + 2 * i)
    (l₂ := l₂ + 2 * i) (by linarith) (shift_add_ne_zero hu₁ i) hu₂
  have hs1 : s - 1 + 3 * (i : ℝ) ≠ 0 := by dsimp [s]; linarith
  have hs0 : s + 3 * (i : ℝ) ≠ 0 := by dsimp [s]; linarith
  have hs2 : s + 1 + 3 * (i : ℝ) ≠ 0 := by dsimp [s]; linarith
  have hd1 : (l₁ + 2 * i) + (l₂ + 2 * i) - (u₁ + i) - u₂ - 1 = s - 1 + 3 * i := by dsimp [s]; ring
  have hd0 : (l₁ + 2 * i) + (l₂ + 2 * i) - (u₁ + i) - u₂ = s + 3 * i := by dsimp [s]; ring
  have hd2 : (l₁ + 2 * i) + (l₂ + 2 * i) - (u₁ + i) - u₂ + 1 = s + 1 + 3 * i := by dsimp [s]; ring
  rw [hd2, hd1, hd0] at hstep
  rw [sec54KernelPoly_def, Nat.cast_succ,
    show u₁ + ((i : ℝ) + 1) = u₁ + i + 1 by ring,
    show l₁ + 2 * ((i : ℝ) + 1) = l₁ + 2 * i + 2 by ring,
    show l₂ + 2 * ((i : ℝ) + 1) = l₂ + 2 * i + 2 by ring,
    show l₁ + 2 + 2 * (i : ℝ) = l₁ + 2 * i + 2 by ring,
    show l₂ + 2 + 2 * (i : ℝ) = l₂ + 2 * i + 2 by ring,
    show l₁ + l₂ - u₁ - u₂ = s from rfl, hstep, sub_eq_add_neg, ← neg_mul]
  congr 1
  · congr 1
    rw [show l₁ + 2 * (i : ℝ) - (u₁ + i) = l₁ - u₁ + i by ring,
      show l₁ + 2 * (i : ℝ) - u₂ = l₁ - u₂ + 2 * i by ring,
      show l₂ + 2 * (i : ℝ) - (u₁ + i) = l₂ - u₁ + i by ring,
      show l₂ + 2 * (i : ℝ) - u₂ = l₂ - u₂ + 2 * i by ring,
      show l₂ + 2 * (i : ℝ) - 1 = l₂ - 1 + 2 * i by ring,
      show l₁ + 2 * (i : ℝ) + (l₂ + 2 * i) + 1 - u₂ = l₁ + l₂ + 1 - u₂ + 4 * i by ring]
    have hcomb : ∀ (P₁ P₂ A C E D₁ D₂ : ℝ), D₁ ≠ 0 → D₂ ≠ 0 →
        A / D₁ * P₁ * P₂ + C / D₁ * (P₁ * P₂ * E / D₂) =
          P₁ * P₂ * (A * D₂ + C * E) / (D₁ * D₂) := fun P₁ P₂ A C E D₁ D₂ h1 h2 ↦ by
      field_simp [h1, h2]
    rw [show l₁ + 2 * (i : ℝ) + 1 = l₁ + 1 + 2 * i by ring,
      show l₂ + 2 * (i : ℝ) + 1 = l₂ + 1 + 2 * i by ring]
    exact hcomb (l₁ + 1 + 2 * i) (l₂ + 1 + 2 * i) _ _ _ _ _ (mul_ne_zero hs1 hs0) hs2
  · congr 1; congr 1
    rw [show l₁ + 2 * (i : ℝ) - (u₁ + i) = l₁ - u₁ + i by ring,
      show l₁ + 2 * (i : ℝ) - u₂ = l₁ - u₂ + 2 * i by ring,
      show l₁ + 2 * (i : ℝ) + 1 - u₂ = l₁ + 1 - u₂ + 2 * i by ring,
      show l₂ + 2 * (i : ℝ) - (u₁ + i) = l₂ - u₁ + i by ring,
      show l₂ + 2 * (i : ℝ) - u₂ = l₂ - u₂ + 2 * i by ring,
      show l₂ + 2 * (i : ℝ) + 1 - u₂ = l₂ + 1 - u₂ + 2 * i by ring]

private theorem sec54_w_eq (u₁ u₂ l₁ l₂ : ℝ) (j : ℕ) :
    gammaKernelTerm (u₁ + j) u₂ (l₁ + 2 * j) (l₂ + 2 * j) 0 =
      ((l₁ + 2 * j) * (l₁ + 1 + 2 * j) * (l₂ + 2 * j) * (l₂ + 1 + 2 * j)) *
        gammaKernelTerm (u₁ + j) u₂ (l₁ + 2 + 2 * j) (l₂ + 2 + 2 * j) 0 := by
  rw [← mul_gammaKernelTerm_add_l2 (u₁ + j) u₂ (l₁ + 2 * j) (l₂ + 2 * j) 0,
    ← mul_gammaKernelTerm_add_l2 (u₁ + j) u₂ (l₁ + 2 * j) (l₂ + 2 * j + 1) 0,
    ← mul_gammaKernelTerm_add_l1 (u₁ + j) u₂ (l₁ + 2 * j) (l₂ + 2 * j + 1 + 1) 0,
    ← mul_gammaKernelTerm_add_l1 (u₁ + j) u₂ (l₁ + 2 * j + 1) (l₂ + 2 * j + 1 + 1) 0]
  simp only [Nat.cast_zero, add_zero,
    show l₁ + 2 * (j : ℝ) + 1 + 1 = l₁ + 2 + 2 * j by ring,
    show l₂ + 2 * (j : ℝ) + 1 + 1 = l₂ + 2 + 2 * j by ring]
  ring

private theorem sec54_ratio {u₁ u₂ l₁ l₂ : ℝ} (hu₁ : ∀ m : ℕ, u₁ + m ≠ 0)
    (hw : ∀ᶠ i : ℕ in atTop, gammaKernelTerm (u₁ + i) u₂ (l₁ + 2 * i) (l₂ + 2 * i) 0 ≠ 0) :
    Tendsto (fun i : ℕ ↦
      |-((l₁ - u₁ + i) * (l₁ - u₂ + 2 * i) * (l₁ + 1 - u₂ + 2 * i) *
          (l₂ - u₁ + i) * (l₂ - u₂ + 2 * i) * (l₂ + 1 - u₂ + 2 * i) /
        ((l₁ + l₂ - u₁ - u₂ - 1 + 3 * i) * (l₁ + l₂ - u₁ - u₂ + 3 * i) *
          (l₁ + l₂ - u₁ - u₂ + 1 + 3 * i))) *
        (gammaKernelTerm (u₁ + (i + 1 : ℕ)) u₂ (l₁ + 2 * (i + 1 : ℕ)) (l₂ + 2 * (i + 1 : ℕ)) 0 /
          gammaKernelTerm (u₁ + i) u₂ (l₁ + 2 * i) (l₂ + 2 * i) 0)|)
      atTop (𝓝 (1 / 27 : ℝ)) := by
  let s := l₁ + l₂ - u₁ - u₂
  have hlim := (((((((tendsto_linear_div_linear 1 (l₁ - u₁) 3 (s - 1) (by norm_num)).mul
    (tendsto_linear_div_linear 2 (l₁ - u₂) 3 s (by norm_num))).mul
    (tendsto_linear_div_linear 2 (l₁ + 1 - u₂) 3 (s + 1) (by norm_num))).mul
    (tendsto_linear_div_linear 1 (l₂ - u₁) 2 l₁ (by norm_num))).mul
    (tendsto_linear_div_linear 2 (l₂ - u₂) 2 (l₁ + 1) (by norm_num))).mul
    (tendsto_linear_div_linear 2 (l₂ + 1 - u₂) 2 l₂ (by norm_num))).mul
    (tendsto_linear_div_linear 1 u₁ 2 (l₂ + 1) (by norm_num))).neg.abs
  rw [show |-((1 / 3 * (2 / 3) * (2 / 3) * (1 / 2) * (2 / 2) * (2 / 2) * (1 / 2)) : ℝ)| =
    1 / 27 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [hw] with i hwi
  congr 1
  have hw1 : gammaKernelTerm (u₁ + (i + 1 : ℕ)) u₂ (l₁ + 2 * (i + 1 : ℕ)) (l₂ + 2 * (i + 1 : ℕ)) 0 =
      (u₁ + i) * gammaKernelTerm (u₁ + i) u₂ (l₁ + 2 + 2 * i) (l₂ + 2 + 2 * i) 0 := by
    rw [Nat.cast_succ, show u₁ + ((i : ℝ) + 1) = (u₁ + i) + 1 by ring,
      show l₁ + 2 * ((i : ℝ) + 1) = l₁ + 2 + 2 * i by ring,
      show l₂ + 2 * ((i : ℝ) + 1) = l₂ + 2 + 2 * i by ring,
      gammaKernelTerm_add_u1 (shift_add_ne_zero hu₁ i 0)]
    simp only [Nat.cast_zero, add_zero]
  have hvi : gammaKernelTerm (u₁ + i) u₂ (l₁ + 2 + 2 * i) (l₂ + 2 + 2 * i) 0 ≠ 0 :=
    fun h0 ↦ hwi (by rw [sec54_w_eq u₁ u₂ l₁ l₂ i, h0, mul_zero])
  have hvdiv : (u₁ + i) * gammaKernelTerm (u₁ + i) u₂ (l₁ + 2 + 2 * i) (l₂ + 2 + 2 * i) 0 /
        (((l₁ + 2 * i) * (l₁ + 1 + 2 * i) * (l₂ + 2 * i) * (l₂ + 1 + 2 * i)) *
          gammaKernelTerm (u₁ + i) u₂ (l₁ + 2 + 2 * i) (l₂ + 2 + 2 * i) 0) =
      (u₁ + i) / ((l₁ + 2 * i) * (l₁ + 1 + 2 * i) * (l₂ + 2 * i) * (l₂ + 1 + 2 * i)) :=
    mul_div_mul_right (u₁ + i)
      ((l₁ + 2 * i) * (l₁ + 1 + 2 * i) * (l₂ + 2 * i) * (l₂ + 1 + 2 * i)) hvi
  have hratio_eq : ∀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ d₁ d₂ d₃ d₄ d₅ d₆ d₇ : ℝ,
      -((a₁ / d₁) * (a₂ / d₂) * (a₃ / d₃) * (a₄ / d₄) *
          (a₅ / d₅) * (a₆ / d₆) * (a₇ / d₇)) =
        -(a₁ * a₂ * a₃ * a₄ * a₅ * a₆ / (d₁ * d₂ * d₃)) *
          (a₇ / (d₄ * d₅ * d₆ * d₇)) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by ring
  rw [hw1, sec54_w_eq u₁ u₂ l₁ l₂ i, hvdiv]
  dsimp only [s]
  rw [show (1 : ℝ) * i + (l₁ - u₁) = l₁ - u₁ + i by ring,
    show (2 : ℝ) * i + (l₁ - u₂) = l₁ - u₂ + 2 * i by ring,
    show (2 : ℝ) * i + (l₁ + 1 - u₂) = l₁ + 1 - u₂ + 2 * i by ring,
    show (1 : ℝ) * i + (l₂ - u₁) = l₂ - u₁ + i by ring,
    show (2 : ℝ) * i + (l₂ - u₂) = l₂ - u₂ + 2 * i by ring,
    show (2 : ℝ) * i + (l₂ + 1 - u₂) = l₂ + 1 - u₂ + 2 * i by ring,
    show (1 : ℝ) * i + u₁ = u₁ + i by ring,
    show (3 : ℝ) * i + (l₁ + l₂ - u₁ - u₂ - 1) = l₁ + l₂ - u₁ - u₂ - 1 + 3 * i by ring,
    show (3 : ℝ) * i + (l₁ + l₂ - u₁ - u₂) = l₁ + l₂ - u₁ - u₂ + 3 * i by ring,
    show (3 : ℝ) * i + (l₁ + l₂ - u₁ - u₂ + 1) = l₁ + l₂ - u₁ - u₂ + 1 + 3 * i by ring,
    show (2 : ℝ) * i + l₁ = l₁ + 2 * i by ring,
    show (2 : ℝ) * i + (l₁ + 1) = l₁ + 1 + 2 * i by ring,
    show (2 : ℝ) * i + l₂ = l₂ + 2 * i by ring,
    show (2 : ℝ) * i + (l₂ + 1) = l₂ + 1 + 2 * i by ring]
  exact hratio_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem sec54_kernelPoly_epb (u₁ u₂ l₁ l₂ : ℝ) :
    EventualPolyBound (fun j ↦ sec54KernelPoly u₁ u₂ l₁ l₂ j) := by
  have p1 := (epb_lin (l₁ + 1) 2).mul (epb_lin (l₂ + 1) 2)
  have p2 := (((epb_lin l₁ 2).mul (epb_lin l₂ 2)).mul
    (((epb_lin (l₂ - 1) 2).mul (epb_lin (l₁ + l₂ - u₁ - u₂) 3)).add
      ((epb_add_nat (l₁ - u₁)).mul (epb_lin (l₁ - u₂) 2)))).mul
    (epb_lin (l₁ + l₂ - u₁ - u₂ + 1) 3)
  have p3 := ((((epb_add_nat (l₁ - u₁)).mul (epb_lin (l₁ - u₂) 2)).mul
    (epb_add_nat (l₂ - u₁))).mul (epb_lin (l₂ - u₂) 2)).mul
    (epb_lin (l₁ + l₂ + 1 - u₂) 4)
  exact (p1.mul (p2.add p3)).congr fun j ↦ (sec54KernelPoly_def u₁ u₂ l₁ l₂ j).symm

private theorem gammaKernelSum_hasSum_sec54 {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (hu₁ : ∀ m : ℕ, u₁ + m ≠ 0) (hu₂ : ∀ m : ℕ, u₂ + m ≠ 0) :
    HasSum
      (fun j : ℕ ↦
        (∏ i ∈ Finset.range j,
          -((l₁ - u₁ + i) * (l₁ - u₂ + 2 * i) * (l₁ + 1 - u₂ + 2 * i) *
              (l₂ - u₁ + i) * (l₂ - u₂ + 2 * i) * (l₂ + 1 - u₂ + 2 * i) /
            ((l₁ + l₂ - u₁ - u₂ - 1 + 3 * i) * (l₁ + l₂ - u₁ - u₂ + 3 * i) *
              (l₁ + l₂ - u₁ - u₂ + 1 + 3 * i)))) *
          ((sec54KernelPoly u₁ u₂ l₁ l₂ j /
              ((l₁ + l₂ - u₁ - u₂ - 1 + 3 * j) * (l₁ + l₂ - u₁ - u₂ + 3 * j) *
                (l₁ + l₂ - u₁ - u₂ + 1 + 3 * j))) *
            gammaKernelTerm (u₁ + j) u₂ (l₁ + 2 + 2 * j) (l₂ + 2 + 2 * j) 0))
      (gammaKernelSum u₁ u₂ l₁ l₂) := by
  have hw : ∀ᶠ i : ℕ in atTop,
      gammaKernelTerm (u₁ + i) u₂ (l₁ + 2 * i) (l₂ + 2 * i) 0 ≠ 0 := by
    simpa [one_mul] using eventually_gammaKernelTerm_zero_ne_zero (u₁ := fun i ↦ u₁ + i)
      (u₂ := fun _ ↦ u₂) l₁ l₂ (dl₁ := 2) (dl₂ := 2) (by omega) (by omega)
      (fun i ↦ shift_add_ne_zero hu₁ i) (fun _ ↦ hu₂)
  obtain ⟨M₀, C₁, _, hC₁⟩ := exists_uniform_abs_gammaKernelSum_le u₁ u₂ l₁ l₂
    (du₁ := 1) (dl₁ := 2) (dl₂ := 2) (by omega) (by omega) (by omega) hu₂ (fun h ↦ by omega)
  have hS : ∀ᶠ m : ℕ in atTop,
      |gammaKernelSum (u₁ + m) u₂ (l₁ + 2 * m) (l₂ + 2 * m)| ≤
        C₁ * (1 + (m : ℝ)) ^ 0 *
          |gammaKernelTerm (u₁ + m) u₂ (l₁ + 2 * m) (l₂ + 2 * m) 0| := by
    filter_upwards [eventually_ge_atTop M₀] with m hm
    simpa [one_mul] using hC₁ m hm
  have hR_epb : EventualPolyBound (fun j : ℕ ↦
      sec54KernelPoly u₁ u₂ l₁ l₂ j /
        ((l₁ + l₂ - u₁ - u₂ - 1 + 3 * j) * (l₁ + l₂ - u₁ - u₂ + 3 * j) *
          (l₁ + l₂ - u₁ - u₂ + 1 + 3 * j))) :=
    ((sec54_kernelPoly_epb u₁ u₂ l₁ l₂).mul
      (((epb_inv_lin (l₁ + l₂ - u₁ - u₂ - 1) 3 (by norm_num)).mul
        (epb_inv_lin (l₁ + l₂ - u₁ - u₂) 3 (by norm_num))).mul
        (epb_inv_lin (l₁ + l₂ - u₁ - u₂ + 1) 3 (by norm_num)))).congr fun j ↦ by
      simp only [div_eq_mul_inv, mul_inv]
  have hQinv : EventualPolyBound
      (fun j : ℕ ↦ ((l₁ + 2 * j) * (l₁ + 1 + 2 * j) * (l₂ + 2 * j) * (l₂ + 1 + 2 * j))⁻¹) :=
    ((((epb_inv_lin l₁ 2 (by norm_num)).mul (epb_inv_lin (l₁ + 1) 2 (by norm_num))).mul
      (epb_inv_lin l₂ 2 (by norm_num))).mul (epb_inv_lin (l₂ + 1) 2 (by norm_num))).congr
      fun j ↦ by simp only [mul_inv]
  obtain ⟨D₂, C₂, hA⟩ := eventually_abs_mul_le_of_epb hw (sec54_w_eq u₁ u₂ l₁ l₂) hR_epb hQinv
  simpa only [Nat.cast_zero, mul_zero, add_zero] using
    hasSum_of_step_and_gauge 0 D₂ (by norm_num) (by norm_num) (sec54_rec hs hu₁ hu₂) hw
      (sec54_ratio hu₁ hw) hS hA

private theorem sec54_eq_kernel {a b c d e f n : ℝ}
    (ha : ∀ m : ℕ, a + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0) (hna : ∀ m : ℕ, n + a + m ≠ 0) :
    inputSum (sec5Input4 b c d e f) n a =
      (Real.Gamma (n + a) * Real.Gamma (n + a) / (Real.Gamma a * Real.Gamma b)) *
        gammaKernelSum (a + f) (b + e) (n + a + c) (n + a + d) := by
  rw [inputSum_def]; simp_rw [sec5Input4_def]
  exact tsum_shiftedPochhammer_quot_eq_gammaKernelSum f e c d
    (ne_neg_nat_of_add_ne_zero ha) (ne_neg_nat_of_add_ne_zero hb)
    (ne_neg_nat_of_add_ne_zero hna) (ne_neg_nat_of_add_ne_zero hna)

/-- Pattern `(1, 1)` paired-lower-argument acceleration for `sec5Input4` with rate `-1/27`. -/
theorem sec5_4_acceleration {a b c d e f n : ℝ}
    (hs : 1 < 2 * n + a + c + d - b - e - f)
    (ha : ∀ m : ℕ, a + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0) (hna : ∀ m : ℕ, n + a + m ≠ 0)
    (hu₁ : ∀ m : ℕ, a + f + m ≠ 0) (hu₂ : ∀ m : ℕ, b + e + m ≠ 0) :
    HasSum
      (fun j : ℕ ↦
        (Real.Gamma (n + a) * Real.Gamma (n + a) / (Real.Gamma a * Real.Gamma b)) *
          ((∏ i ∈ Finset.range j,
              -((n + c - f + i) * (n + a + c - b - e + 2 * i) *
                  (n + a + c - b - e + 1 + 2 * i) * (n + d - f + i) *
                  (n + a + d - b - e + 2 * i) * (n + a + d - b - e + 1 + 2 * i) /
                ((2 * n + a + c + d - b - e - f - 1 + 3 * i) *
                  (2 * n + a + c + d - b - e - f + 3 * i) *
                  (2 * n + a + c + d - b - e - f + 1 + 3 * i)))) *
            ((sec54KernelPoly (a + f) (b + e) (n + a + c) (n + a + d) j /
                ((2 * n + a + c + d - b - e - f - 1 + 3 * j) *
                  (2 * n + a + c + d - b - e - f + 3 * j) *
                  (2 * n + a + c + d - b - e - f + 1 + 3 * j))) *
              gammaKernelTerm (a + f + j) (b + e)
                (n + a + c + 2 + 2 * j) (n + a + d + 2 + 2 * j) 0)))
      (inputSum (sec5Input4 b c d e f) n a) := by
  rw [sec54_eq_kernel ha hb hna]
  refine ((gammaKernelSum_hasSum_sec54 (u₁ := a + f) (u₂ := b + e)
    (l₁ := n + a + c) (l₂ := n + a + d) (by linarith) hu₁ hu₂).mul_left _).congr_fun fun j ↦ ?_
  congr 1; congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show n + a + c - (a + f) = n + c - f by ring,
      show n + a + c - (b + e) = n + a + c - b - e by ring,
      show n + a + c + 1 - (b + e) = n + a + c - b - e + 1 by ring,
      show n + a + d - (a + f) = n + d - f by ring,
      show n + a + d - (b + e) = n + a + d - b - e by ring,
      show n + a + d + 1 - (b + e) = n + a + d - b - e + 1 by ring,
      show n + a + c + (n + a + d) - (a + f) - (b + e) - 1 =
        2 * n + a + c + d - b - e - f - 1 by ring,
      show n + a + c + (n + a + d) - (a + f) - (b + e) =
        2 * n + a + c + d - b - e - f by ring]
  · congr 1; congr 1
    rw [show n + a + c + (n + a + d) - (a + f) - (b + e) - 1 =
        2 * n + a + c + d - b - e - f - 1 by ring,
      show n + a + c + (n + a + d) - (a + f) - (b + e) =
        2 * n + a + c + d - b - e - f by ring]

private theorem rearrange_sec54_poch
    (sgn q1 q2 p0 p1 p2 p3 p4 p5 p6 d1 d2 d3 d4 d5 d6 d7 G₀ kp dl : ℝ) :
    (sgn * q1 * (p1 * p2 * p3 * p4 * p5 * p6 / (d1 * d2 * d3))) *
        ((kp / dl) * (G₀ * q2 * (p0 / (d4 * d5 * d6 * d7)))) =
      G₀ * ((sgn * q1 * q2) *
        (p0 * p1 * p2 * p3 * p4 * p5 * p6 / (d1 * d2 * d3 * d4 * d5 * d6 * d7)) * (kp / dl)) := by
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Explicit Pochhammer-series specialization of `sec5_4_acceleration`. -/
theorem sec5_4_hasSum_of_term_eq {a b c d e f n B K targetVal : ℝ} {targetTerm : ℕ → ℝ}
    (hs : 1 < 2 * n + a + c + d - b - e - f)
    (ha : ∀ m : ℕ, a + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0) (hna : ∀ m : ℕ, n + a + m ≠ 0)
    (hu₁ : ∀ m : ℕ, a + f + m ≠ 0) (hu₂ : ∀ m : ℕ, b + e + m ≠ 0)
    (hl₁ : ∀ m : ℕ, n + a + c + 2 + m ≠ 0) (hl₂ : ∀ m : ℕ, n + a + d + 2 + m ≠ 0)
    (hbase : gammaKernelSum (a + f) (b + e) (n + a + c) (n + a + d) = B)
    (hval : targetVal =
      K * (Real.Gamma (n + a + c + 2) * Real.Gamma (n + a + d + 2) /
        (Real.Gamma (a + f) * Real.Gamma (b + e)) * B))
    (hterm : ∀ j : ℕ, targetTerm j =
      K * ((-1 / 27 : ℝ) ^ j *
        (pochhammer (a + f) j * pochhammer (n + c - f) j *
          pochhammer ((n + a + c - b - e) / 2) j *
          pochhammer ((n + a + c - b - e + 1) / 2) j *
          pochhammer (n + d - f) j *
          pochhammer ((n + a + d - b - e) / 2) j *
          pochhammer ((n + a + d - b - e + 1) / 2) j /
          (pochhammer ((2 * n + a + c + d - b - e - f - 1) / 3) j *
            pochhammer ((2 * n + a + c + d - b - e - f) / 3) j *
            pochhammer ((2 * n + a + c + d - b - e - f + 1) / 3) j *
            pochhammer ((n + a + c + 2) / 2) j * pochhammer ((n + a + c + 3) / 2) j *
            pochhammer ((n + a + d + 2) / 2) j * pochhammer ((n + a + d + 3) / 2) j)) *
        (sec54KernelPoly (a + f) (b + e) (n + a + c) (n + a + d) j /
          ((2 * n + a + c + d - b - e - f - 1 + 3 * j) *
            (2 * n + a + c + d - b - e - f + 3 * j) *
            (2 * n + a + c + d - b - e - f + 1 + 3 * j))))) :
    HasSum targetTerm targetVal := by
  let s := 2 * n + a + c + d - b - e - f
  let G₀ := gammaKernelTerm (a + f) (b + e) (n + a + c + 2) (n + a + d + 2) 0
  refine hasSum_pochhammer_of_accel (sec5_4_acceleration hs ha hb hna hu₁ hu₂)
    (gamma_div_ne_zero hna hna ha hb) (gammaKernelTerm_zero_ne_zero hu₁ hu₂ hl₁ hl₂)
    (by rw [sec54_eq_kernel ha hb hna, hbase])
    (hval.trans (val_eq_div_gammaKernelTerm_zero hu₁ hu₂ hl₁ hl₂)) (fun j ↦ ?_) hterm
  congr 1
  have hpB :
      (∏ i ∈ Finset.range j,
        -((n + c - f + (i : ℝ)) * (n + a + c - b - e + 2 * i) *
            (n + a + c - b - e + 1 + 2 * i) * (n + d - f + i) *
            (n + a + d - b - e + 2 * i) * (n + a + d - b - e + 1 + 2 * i) /
          ((s - 1 + 3 * i) * (s + 3 * i) * (s + 1 + 3 * i)))) =
        (-1 : ℝ) ^ j * (16 / 27 : ℝ) ^ j *
          (pochhammer (n + c - f) j *
            pochhammer ((n + a + c - b - e) / 2) j *
            pochhammer ((n + a + c - b - e + 1) / 2) j *
            pochhammer (n + d - f) j *
            pochhammer ((n + a + d - b - e) / 2) j *
            pochhammer ((n + a + d - b - e + 1) / 2) j /
            (pochhammer ((s - 1) / 3) j * pochhammer (s / 3) j * pochhammer ((s + 1) / 3) j)) := by
    simp_rw [Finset.prod_neg, Finset.card_range, Finset.prod_div_distrib,
      Finset.prod_mul_distrib, prod_lin1 (n + c - f),
      prod_lin 2 (n + a + c - b - e) (by norm_num),
      prod_lin 2 (n + a + c - b - e + 1) (by norm_num),
      prod_lin1 (n + d - f),
      prod_lin 2 (n + a + d - b - e) (by norm_num),
      prod_lin 2 (n + a + d - b - e + 1) (by norm_num),
      prod_lin 3 (s - 1) (by norm_num), prod_lin 3 s (by norm_num),
      prod_lin 3 (s + 1) (by norm_num)]
    have h16 : (2 : ℝ) ^ j * (2 : ℝ) ^ j * (2 : ℝ) ^ j * (2 : ℝ) ^ j = (16 : ℝ) ^ j := by
      rw [← mul_pow, ← mul_pow, ← mul_pow]; norm_num
    have h27 : (3 : ℝ) ^ j * (3 : ℝ) ^ j * (3 : ℝ) ^ j = (27 : ℝ) ^ j := by
      rw [← mul_pow, ← mul_pow]; norm_num
    rw [div_pow, ← h16, ← h27]
    simp only [div_eq_mul_inv, mul_inv]; ring
  have hTj : gammaKernelTerm (a + f + j) (b + e)
      (n + a + c + 2 + 2 * j) (n + a + d + 2 + 2 * j) 0 =
      G₀ * (1 / 16 : ℝ) ^ j *
        (pochhammer (a + f) j /
          (pochhammer ((n + a + c + 2) / 2) j * pochhammer ((n + a + c + 3) / 2) j *
            pochhammer ((n + a + d + 2) / 2) j * pochhammer ((n + a + d + 3) / 2) j)) := by
    dsimp only [G₀]; rw [gammaKernelTerm_def, gammaKernelTerm_def]
    simp only [Nat.cast_zero, add_zero]
    rw [Gamma_add_nat_eq_mul_pochhammer hu₁ j,
      inv_Gamma_add_two_mul_nat_eq hl₁ j, inv_Gamma_add_two_mul_nat_eq hl₂ j,
      show n + a + c + 2 + 1 = n + a + c + 3 by ring,
      show n + a + d + 2 + 1 = n + a + d + 3 by ring, one_div_pow]
    have h16 : (4 : ℝ) ^ j * (4 : ℝ) ^ j = (16 : ℝ) ^ j := by rw [← mul_pow]; norm_num
    simp only [div_eq_mul_inv, mul_inv]; rw [← h16, mul_inv]; ring
  dsimp only [s] at hpB
  rw [hpB, hTj, rearrange_sec54_poch, ← mul_pow, ← mul_pow,
    show (-1 : ℝ) * (16 / 27) * (1 / 16) = -1 / 27 by norm_num]

/-! ### Section 5.6 alternating squared-Pochhammer acceleration (`sec5Input6`, rate `4/729`) -/

/-- Numerator polynomial along `(u + j, l + 3j)` for `sec5Input6`. -/
def sec56KernelPoly (u l : ℝ) (j : ℕ) : ℝ :=
  ((u + j) ^ 2 - (u + j) - 4 * (u + j) * (l + 3 * j) +
      5 * (l + 3 * j) ^ 2 + (l + 3 * j)) *
    (l + 1 + 3 * j) ^ 2 - (l - u + 2 * j) * (l - u + 1 + 2 * j) ^ 3

/-- Unfolding identity for `sec56KernelPoly`. -/
theorem sec56KernelPoly_def (u l : ℝ) (j : ℕ) :
    sec56KernelPoly u l j =
      ((u + j) ^ 2 - (u + j) - 4 * (u + j) * (l + 3 * j) +
          5 * (l + 3 * j) ^ 2 + (l + 3 * j)) *
        (l + 1 + 3 * j) ^ 2 - (l - u + 2 * j) * (l - u + 1 + 2 * j) ^ 3 := by rfl

private theorem altKernelSum_hasSum_sec56 {u l : ℝ} (hs : 1 / 2 < l - u)
    (hu : ∀ m : ℕ, u + m ≠ 0) :
    HasSum
      (fun j : ℕ ↦
        (∏ i ∈ Finset.range j, (l - u + 2 * i) * (l - u + 1 + 2 * i) ^ 3 / 4) *
          ((sec56KernelPoly u l j / 4) * altKernelTerm (u + j) (l + 2 + 3 * j) 0))
      (altKernelSum u l) := by
  let S : ℕ → ℝ := fun m ↦ altKernelSum (u + m) (l + 3 * m)
  let w : ℕ → ℝ := fun m ↦ altKernelTerm (u + m) (l + 3 * m) 0
  let v : ℕ → ℝ := fun j ↦ altKernelTerm (u + j) (l + 2 + 3 * j) 0
  let R : ℕ → ℝ := fun j ↦ sec56KernelPoly u l j / 4
  let B : ℕ → ℝ := fun i ↦ (l - u + 2 * i) * (l - u + 1 + 2 * i) ^ 3 / 4
  have hrec : ∀ i : ℕ, S i = R i * v i + B i * S (i + 1) := by
    intro i
    have hstep := altKernelSum_step_sec56 (u := u + i) (l := l + 3 * i) (by linarith)
      (shift_add_ne_zero hu i)
    dsimp only [S, R, v, B]
    rw [sec56KernelPoly_def, Nat.cast_succ,
      show u + ((i : ℝ) + 1) = u + i + 1 by ring,
      show l + 3 * ((i : ℝ) + 1) = l + 3 * i + 3 by ring,
      show l + 2 + 3 * (i : ℝ) = l + 3 * i + 2 by ring, hstep]
    congr 1
    · congr 1; congr 1; ring
    · congr 1; congr 1
      rw [show l + 3 * (i : ℝ) - (u + i) = l - u + 2 * i by ring,
        show l - u + 2 * (i : ℝ) + 1 = l - u + 1 + 2 * i by ring]
  have hw : ∀ᶠ i : ℕ in atTop, w i ≠ 0 := by
    have h0 := eventually_gammaKernelTerm_zero_ne_zero (u₁ := fun i ↦ u + i)
      (u₂ := fun i ↦ u + i) l l (dl₁ := 3) (dl₂ := 3) (by omega) (by omega)
      (fun i ↦ shift_add_ne_zero hu i) (fun i ↦ shift_add_ne_zero hu i)
    filter_upwards [h0] with i hi
    simpa [w, altKernelTerm_def, Nat.cast_ofNat] using hi
  have hQ : ∀ j : ℕ, w j = ((l + 3 * j) ^ 2 * (l + 1 + 3 * j) ^ 2) * v j := by
    intro j
    dsimp only [w, v]
    rw [altKernelTerm_def, altKernelTerm_def, pow_zero, one_mul, one_mul,
      ← mul_gammaKernelTerm_add_l2 (u + j) (u + j) (l + 3 * j) (l + 3 * j) 0,
      ← mul_gammaKernelTerm_add_l1 (u + j) (u + j) (l + 3 * j) (l + 3 * j + 1) 0,
      ← mul_gammaKernelTerm_add_l2 (u + j) (u + j) (l + 3 * j + 1) (l + 3 * j + 1) 0,
      ← mul_gammaKernelTerm_add_l1 (u + j) (u + j) (l + 3 * j + 1) (l + 3 * j + 1 + 1) 0]
    simp only [Nat.cast_zero, add_zero,
      show l + 3 * (j : ℝ) + 1 + 1 = l + 2 + 3 * j by ring]
    ring
  have hratio : Tendsto (fun i : ℕ ↦ |B i * (w (i + 1) / w i)|) atTop (𝓝 (4 / 729 : ℝ)) := by
    have hlim := ((tendsto_const_nhds (x := (1 / 4 : ℝ))).mul
      ((((((tendsto_linear_div_linear 2 (l - u) 3 l (by norm_num)).mul
        (tendsto_linear_div_linear 2 (l - u + 1) 3 (l + 1) (by norm_num))).mul
        (tendsto_linear_div_linear 2 (l - u + 1) 3 (l + 1) (by norm_num))).mul
        (tendsto_linear_div_linear 2 (l - u + 1) 3 (l + 2) (by norm_num))).mul
        (tendsto_linear_div_linear 1 u 3 l (by norm_num))).mul
        (tendsto_linear_div_linear 1 u 3 (l + 2) (by norm_num)))).abs
    rw [show |((1 / 4 * (2 / 3 * (2 / 3) * (2 / 3) * (2 / 3) * (1 / 3) * (1 / 3))) : ℝ)| =
      4 / 729 by norm_num] at hlim
    refine hlim.congr' ?_
    filter_upwards [hw] with i hwi
    congr 1
    let v' := gammaKernelTerm (u + i) (u + i) (l + 3 * i + 3) (l + 3 * i + 3) 0
    have hw1 : w (i + 1) = (u + i) ^ 2 * v' := by
      dsimp only [w, v']
      rw [altKernelTerm_def, pow_zero, one_mul, Nat.cast_succ,
        show u + ((i : ℝ) + 1) = (u + i) + 1 by ring,
        show l + 3 * ((i : ℝ) + 1) = l + 3 * i + 3 by ring,
        gammaKernelTerm_add_u1 (shift_add_ne_zero hu i 0),
        gammaKernelTerm_add_u2 (shift_add_ne_zero hu i 0)]
      simp only [Nat.cast_zero, add_zero]; ring
    have hv_step : v i = (l + 2 + 3 * i) ^ 2 * v' := by
      dsimp only [v, v']
      rw [altKernelTerm_def, pow_zero, one_mul,
        ← mul_gammaKernelTerm_add_l2 (u + i) (u + i) (l + 2 + 3 * i) (l + 2 + 3 * i) 0,
        ← mul_gammaKernelTerm_add_l1 (u + i) (u + i) (l + 2 + 3 * i) (l + 2 + 3 * i + 1) 0,
        show l + 2 + 3 * (i : ℝ) + 1 = l + 3 * i + 3 by ring]
      simp only [Nat.cast_zero, add_zero]; ring
    have hv' : v' ≠ 0 := fun h0 ↦ hwi (by rw [hQ i, hv_step, h0, mul_zero, mul_zero])
    have hw_eq : w i = ((l + 3 * i) ^ 2 * (l + 1 + 3 * i) ^ 2 * (l + 2 + 3 * i) ^ 2) * v' := by
      rw [hQ i, hv_step]; ring
    have hratio_eq : ∀ a b c d₁ d₂ d₃ : ℝ,
        (1 / 4 : ℝ) * ((a / d₁) * (b / d₂) * (b / d₂) * (b / d₃) * (c / d₁) * (c / d₃)) =
          (a * b ^ 3 / 4) * (c ^ 2 / (d₁ ^ 2 * d₂ ^ 2 * d₃ ^ 2)) :=
      fun _ _ _ _ _ _ ↦ by ring
    rw [hw1, hw_eq]
    change _ = B i * (((u + i) ^ 2 * v') /
        (((l + 3 * i) ^ 2 * (l + 1 + 3 * i) ^ 2 * (l + 2 + 3 * i) ^ 2) * v'))
    rw [mul_div_mul_right _ _ hv']
    dsimp only [B]
    rw [show (2 : ℝ) * i + (l - u) = l - u + 2 * i by ring,
      show (2 : ℝ) * i + (l - u + 1) = l - u + 1 + 2 * i by ring,
      show (1 : ℝ) * i + u = u + i by ring,
      show (3 : ℝ) * i + l = l + 3 * i by ring,
      show (3 : ℝ) * i + (l + 1) = l + 1 + 3 * i by ring,
      show (3 : ℝ) * i + (l + 2) = l + 2 + 3 * i by ring]
    exact hratio_eq _ _ _ _ _ _
  have hl_ev : ∀ᶠ m : ℕ in atTop, u + m ≤ l + (3 : ℕ) * m := by
    obtain ⟨M, hM⟩ := exists_nat_gt (u - l)
    filter_upwards [eventually_ge_atTop M] with m hm
    have hm' : (M : ℝ) ≤ m := by exact_mod_cast hm
    push_cast; linarith
  obtain ⟨C₁, hquad⟩ := exists_quad_bound_gammaKernelSum u u l l (dl₁ := 3) (dl₂ := 3)
    (by omega) hl_ev
  have hS : ∀ᶠ m : ℕ in atTop, |S m| ≤ C₁ * (1 + (m : ℝ)) ^ 2 * |w m| := by
    filter_upwards [hquad] with m hm
    simp only [Nat.cast_ofNat] at hm
    have hs_m : 1 / 2 < (l + 3 * m) - (u + m) := by linarith
    have hsum_a := summable_altKernelTerm hs_m
    have hsum_g := summable_gammaKernelTerm (u₁ := u + m) (u₂ := u + m)
      (l₁ := l + 3 * m) (l₂ := l + 3 * m) (by linarith)
    have hle := abs_tsum_le_mul_tsum hsum_a hsum_g zero_le_one (fun k ↦ by
      rw [one_mul, abs_altKernelTerm_eq])
    rw [one_mul] at hle
    have hS_le : |S m| ≤ |gammaKernelSum (u + m) (u + m) (l + 3 * m) (l + 3 * m)| := by
      dsimp only [S]
      rw [← altKernelSum_def, ← gammaKernelSum_def] at hle
      exact hle.trans (le_abs_self _)
    refine hS_le.trans (hm.trans_eq ?_)
    dsimp only [w]
    rw [altKernelTerm_def, pow_zero, one_mul]
  have hKpoly : EventualPolyBound (fun j ↦ sec56KernelPoly u l j) := by
    have pu := epb_add_nat u
    have pl := epb_lin l 3
    have p1 := ((((pu.pow 2).sub pu).sub (((epb_const 4).mul pu).mul pl)).add
      ((epb_const 5).mul (pl.pow 2))).add pl
    have p2 := (epb_lin (l + 1) 3).pow 2
    have p3 := (epb_lin (l - u) 2).mul ((epb_lin (l - u + 1) 2).pow 3)
    exact ((p1.mul p2).sub p3).congr fun j ↦ (sec56KernelPoly_def u l j).symm
  have hR_epb : EventualPolyBound R :=
    (hKpoly.mul (epb_const (1 / 4 : ℝ))).congr fun j ↦ by dsimp [R]; ring
  have hQinv : EventualPolyBound (fun j : ℕ ↦ ((l + 3 * j) ^ 2 * (l + 1 + 3 * j) ^ 2)⁻¹) :=
    (((epb_inv_lin l 3 (by norm_num)).pow 2).mul
      ((epb_inv_lin (l + 1) 3 (by norm_num)).pow 2)).congr fun j ↦ by
      simp only [inv_pow, mul_inv]
  obtain ⟨D₂, C₂, hA⟩ := eventually_abs_mul_le_of_epb hw hQ hR_epb hQinv
  simpa only [S, R, v, B, Nat.cast_zero, mul_zero, add_zero] using
    hasSum_of_step_and_gauge 2 D₂ (by norm_num) (by norm_num) hrec hw hratio hS hA

private theorem sec56_eq_kernel {a b c d e n : ℝ}
    (hae : ∀ m : ℕ, a + e + m ≠ 0) (hnad : ∀ m : ℕ, n + a + d + m ≠ 0) :
    inputSum (sec5Input6 b c d e) n a =
      (Real.Gamma (n + a + d) ^ 2 / Real.Gamma (a + e) ^ 2) *
        altKernelSum (a + e + c) (n + a + d + b) := by
  rw [inputSum_def, altKernelSum_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hq := shiftedPochhammer_quot_eq_gammaKernelTerm (x₁ := a + e) (x₂ := a + e)
    (z₁ := n + a + d) (z₂ := n + a + d) c c b b
    (ne_neg_nat_of_add_ne_zero hae) (ne_neg_nat_of_add_ne_zero hae)
    (ne_neg_nat_of_add_ne_zero hnad) (ne_neg_nat_of_add_ne_zero hnad) k
  rw [sec5Input6_def, altKernelTerm_def]
  have hpow : (-1 : ℝ) ^ k * shiftedPochhammer (a + e) (k + c) ^ 2 /
        shiftedPochhammer (n + a + d) (k + b) ^ 2 =
      (-1 : ℝ) ^ k * (shiftedPochhammer (a + e) (k + c) * shiftedPochhammer (a + e) (k + c) /
        (shiftedPochhammer (n + a + d) (k + b) * shiftedPochhammer (n + a + d) (k + b))) := by
    ring
  rw [hpow, hq]
  ring

/-- Pattern `(2, 1)` alternating squared-Pochhammer acceleration for `sec5Input6` with rate
`4/729`. -/
theorem sec5_6_acceleration {a b c d e n : ℝ}
    (hs : 1 / 2 < n + b + d - c - e)
    (hae : ∀ m : ℕ, a + e + m ≠ 0) (hnad : ∀ m : ℕ, n + a + d + m ≠ 0)
    (hu : ∀ m : ℕ, a + e + c + m ≠ 0) :
    HasSum
      (fun j : ℕ ↦
        (Real.Gamma (n + a + d) ^ 2 / Real.Gamma (a + e) ^ 2) *
          ((∏ i ∈ Finset.range j,
              (n + b + d - c - e + 2 * i) * (n + b + d - c - e + 1 + 2 * i) ^ 3 / 4) *
            ((sec56KernelPoly (a + e + c) (n + a + d + b) j / 4) *
              altKernelTerm (a + e + c + j) (n + a + d + b + 2 + 3 * j) 0)))
      (inputSum (sec5Input6 b c d e) n a) := by
  rw [sec56_eq_kernel hae hnad]
  refine ((altKernelSum_hasSum_sec56 (u := a + e + c) (l := n + a + d + b)
    (by linarith) hu).mul_left _).congr_fun fun j ↦ ?_
  congr 1; congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [show n + a + d + b - (a + e + c) = n + b + d - c - e by ring]

private theorem rearrange_sec56_poch (q1 q2 p0 p1 p2 d1 d2 d3 G₀ kp4 : ℝ) :
    (q1 * (p1 * p2)) * (kp4 * (G₀ * q2 * (p0 / (d1 * d2 * d3)))) =
      G₀ * ((q1 * q2) * (p0 * p1 * p2 / (d1 * d2 * d3)) * kp4) := by
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Explicit Pochhammer-series specialization of `sec5_6_acceleration`. -/
theorem sec5_6_hasSum_of_term_eq {a b c d e n B K targetVal : ℝ} {targetTerm : ℕ → ℝ}
    (hs : 1 / 2 < n + b + d - c - e)
    (hae : ∀ m : ℕ, a + e + m ≠ 0) (hnad : ∀ m : ℕ, n + a + d + m ≠ 0)
    (hu : ∀ m : ℕ, a + e + c + m ≠ 0) (hl : ∀ m : ℕ, n + a + d + b + 2 + m ≠ 0)
    (hbase : altKernelSum (a + e + c) (n + a + d + b) = B)
    (hval : targetVal =
      K * (Real.Gamma (n + a + d + b + 2) ^ 2 / Real.Gamma (a + e + c) ^ 2 * B))
    (hterm : ∀ j : ℕ, targetTerm j =
      K * ((4 / 729 : ℝ) ^ j *
        (pochhammer (a + e + c) j ^ 2 *
          pochhammer ((n + b + d - c - e) / 2) j *
          pochhammer ((n + b + d - c - e + 1) / 2) j ^ 3 /
          (pochhammer ((n + a + d + b + 2) / 3) j ^ 2 *
            pochhammer ((n + a + d + b + 3) / 3) j ^ 2 *
            pochhammer ((n + a + d + b + 4) / 3) j ^ 2)) *
        (sec56KernelPoly (a + e + c) (n + a + d + b) j / 4))) :
    HasSum targetTerm targetVal := by
  let G₀ := altKernelTerm (a + e + c) (n + a + d + b + 2) 0
  have hP₀ : Real.Gamma (n + a + d) ^ 2 / Real.Gamma (a + e) ^ 2 ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 (Real.Gamma_ne_zero (ne_neg_nat_of_add_ne_zero hnad)))
      (pow_ne_zero 2 (Real.Gamma_ne_zero (ne_neg_nat_of_add_ne_zero hae)))
  refine hasSum_pochhammer_of_accel (sec5_6_acceleration hs hae hnad hu)
    hP₀ (altKernelTerm_zero_ne_zero hu hl)
    (by rw [sec56_eq_kernel hae hnad, hbase])
    (hval.trans (val_eq_div_altKernelTerm_zero hu hl)) (fun j ↦ ?_) hterm
  congr 1
  have hpB :
      (∏ i ∈ Finset.range j,
        (n + b + d - c - e + 2 * (i : ℝ)) * (n + b + d - c - e + 1 + 2 * i) ^ 3 / 4) =
        (4 : ℝ) ^ j *
          (pochhammer ((n + b + d - c - e) / 2) j *
            pochhammer ((n + b + d - c - e + 1) / 2) j ^ 3) := by
    simp_rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow,
      Finset.prod_const, Finset.card_range,
      prod_lin 2 (n + b + d - c - e) (by norm_num),
      prod_lin 2 (n + b + d - c - e + 1) (by norm_num), mul_pow]
    have h2 : (2 : ℝ) ^ j * ((2 : ℝ) ^ j) ^ 3 = (16 : ℝ) ^ j := by
      rw [← pow_mul, mul_comm j 3, pow_mul, ← mul_pow]; norm_num
    have h4 : (16 : ℝ) ^ j / (4 : ℝ) ^ j = (4 : ℝ) ^ j := by rw [← div_pow]; norm_num
    calc (2 : ℝ) ^ j * pochhammer ((n + b + d - c - e) / 2) j *
          (((2 : ℝ) ^ j) ^ 3 * pochhammer ((n + b + d - c - e + 1) / 2) j ^ 3) / (4 : ℝ) ^ j
        = ((2 : ℝ) ^ j * ((2 : ℝ) ^ j) ^ 3 / (4 : ℝ) ^ j) *
            (pochhammer ((n + b + d - c - e) / 2) j *
              pochhammer ((n + b + d - c - e + 1) / 2) j ^ 3) := by ring
      _ = (4 : ℝ) ^ j *
            (pochhammer ((n + b + d - c - e) / 2) j *
              pochhammer ((n + b + d - c - e + 1) / 2) j ^ 3) := by rw [h2, h4]
  have hTj : altKernelTerm (a + e + c + j) (n + a + d + b + 2 + 3 * j) 0 =
      G₀ * (1 / 729 : ℝ) ^ j *
        (pochhammer (a + e + c) j ^ 2 /
          (pochhammer ((n + a + d + b + 2) / 3) j ^ 2 *
            pochhammer ((n + a + d + b + 3) / 3) j ^ 2 *
            pochhammer ((n + a + d + b + 4) / 3) j ^ 2)) := by
    dsimp only [G₀]; rw [altKernelTerm_def, altKernelTerm_def, pow_zero, one_mul, one_mul,
      gammaKernelTerm_def, gammaKernelTerm_def]
    simp only [Nat.cast_zero, add_zero]
    have hterm_eq : ∀ g₀ g₁ p₀ a b c d : ℝ,
        (g₀ * p₀) * (g₀ * p₀) * (g₁ / (a * b * c * d)) * (g₁ / (a * b * c * d)) =
          (g₀ * g₀ * g₁ * g₁) * (a ^ 2)⁻¹ * (p₀ ^ 2 / (b ^ 2 * c ^ 2 * d ^ 2)) :=
      fun _ _ _ _ _ _ _ ↦ by ring
    have h729 : ((27 : ℝ) ^ j) ^ 2 = (729 : ℝ) ^ j := by
      rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
    rw [Gamma_add_nat_eq_mul_pochhammer hu j, inv_Gamma_add_three_mul_nat_eq hl j,
      show n + a + d + b + 2 + 1 = n + a + d + b + 3 by ring,
      show n + a + d + b + 2 + 2 = n + a + d + b + 4 by ring,
      hterm_eq, h729, inv_eq_one_div ((729 : ℝ) ^ j), one_div_pow]
  rw [hpB, hTj, rearrange_sec56_poch, ← mul_pow,
    show (4 : ℝ) * (1 / 729) = 4 / 729 by norm_num]

end Papers.arxiv_2505_14392
