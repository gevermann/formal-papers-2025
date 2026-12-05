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
# First Unary Hypergeometric Wilf–Zeilberger Acceleration

This module proves under standard Lean axioms the unary Wilf–Zeilberger recurrence operators,
first-order Zeilberger difference equation, and rate `-1/4` series acceleration for `unary1Input`
from Section 4.3 of John M. Campbell, *An iterative approach toward hypergeometric accelerations*
(`arXiv:2505.14392v1`), together with an explicit Pochhammer-series specialization theorem.

## Main declarations

* `Papers.arxiv_2505_14392.unaryG1`, `Papers.arxiv_2505_14392.unaryG2`: inhomogeneous and
  homogeneous rational recursion coefficients of a unary WZ difference equation.
* `Papers.arxiv_2505_14392.unary1KernelPoly`, `Papers.arxiv_2505_14392.unary1_wz`,
  `Papers.arxiv_2505_14392.unary1_acceleration`,
  `Papers.arxiv_2505_14392.unary1_hasSum_of_term_eq`: exact Zeilberger difference equation and
  rate `-1/4` unary acceleration for `unary1Input` (supporting Examples 84–86).

## Source correspondence

* Section 4.3 (`IterativeV227.tex`, lines 2249–2298): `unaryG1`, `unaryG2`, `unary1_wz`,
  `unary1_acceleration`, `unary1_hasSum_of_term_eq`.
-/

public section

namespace Papers.arxiv_2505_14392

open Filter Topology

/-! ### Internal trajectory, gauge, and product-scaling helpers -/

private theorem ne_neg_nat_of_add_ne_zero {x : ℝ} (hx : ∀ m : ℕ, x + m ≠ 0) :
    ∀ m : ℕ, x ≠ -m := fun m hm ↦ hx m (by linarith)

private theorem shift_add_ne_zero {x : ℝ} (hx : ∀ m : ℕ, x + m ≠ 0) (i : ℕ) :
    ∀ m : ℕ, x + i + m ≠ 0 := fun m ↦ by
  simpa [Nat.cast_add, add_assoc] using hx (i + m)

private theorem sub_nat_add_ne_zero_of_ne_int {x : ℝ} (hx : ∀ z : ℤ, x ≠ z) (i m : ℕ) :
    x - i + m ≠ 0 := by
  intro h0
  exact hx ((i : ℤ) - (m : ℤ)) (by push_cast; linarith)

private theorem two_sub_add_ne_zero_of_ne_int {x : ℝ} (hx : ∀ z : ℤ, x ≠ z) (m : ℕ) :
    1 - (x - 1) + m ≠ 0 := by
  intro h0
  exact hx ((2 : ℤ) + (m : ℤ)) (by push_cast; linarith)

private theorem prod_lin (α β : ℝ) (hα : α ≠ 0) (j : ℕ) :
    (∏ i ∈ Finset.range j, (β + α * (i : ℝ))) = α ^ j * pochhammer (β / α) j := by
  simpa [add_comm β] using prod_range_linear_eq_pow_mul_pochhammer β hα j

private theorem prod_lin1 (β : ℝ) (j : ℕ) :
    (∏ i ∈ Finset.range j, (β + (i : ℝ))) = pochhammer β j := by
  simpa using prod_lin 1 β one_ne_zero j

private theorem div_pow_one_add_eq {N D : ℝ} (j M : ℕ) :
    N / D = (N / (1 + (j : ℝ)) ^ M) / (D / (1 + (j : ℝ)) ^ M) := by
  have h : (1 + (j : ℝ)) ^ M ≠ 0 := by positivity
  rw [div_div_div_cancel_right₀ h]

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

private theorem tendsto_lin (α β : ℝ) :
    Tendsto (fun j : ℕ ↦ (α * (j : ℝ) + β) / (1 + (j : ℝ))) atTop (𝓝 α) := by
  simpa [add_comm (1 : ℝ), div_one] using tendsto_linear_div_linear α β 1 1 one_ne_zero

private theorem eventually_abs_mul_le_of_tendsto {R Q v w : ℕ → ℝ} {c : ℝ} (D : ℕ)
    (hw : ∀ᶠ j in atTop, w j ≠ 0) (hQ : ∀ j : ℕ, w j = Q j * v j)
    (hlim : Tendsto (fun j : ℕ ↦ R j / ((1 + (j : ℝ)) ^ D * Q j)) atTop (𝓝 c)) :
    ∃ C : ℝ, ∀ᶠ j in atTop, |R j * v j| ≤ C * (1 + (j : ℝ)) ^ D * |w j| := by
  refine ⟨|c| + 1, ?_⟩
  have hlt := (tendsto_order.mp hlim.abs).2 (|c| + 1) (by linarith)
  filter_upwards [hw, hlt] with j hwj hcj
  have hQne : Q j ≠ 0 := fun h0 ↦ hwj (by rw [hQ j, h0, zero_mul])
  have hpos : (0 : ℝ) < (1 + (j : ℝ)) ^ D := by positivity
  have heq : R j * v j =
      (R j / ((1 + (j : ℝ)) ^ D * Q j)) * ((1 + (j : ℝ)) ^ D * w j) := by
    rw [hQ j]; field_simp [hpos.ne', hQne]
  rw [heq, abs_mul, abs_mul, abs_of_pos hpos, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcj.le hpos.le) (abs_nonneg _)

private theorem hasSum_of_step_and_gauge {S A B w : ℕ → ℝ} {r C₁ C₂ : ℝ} (D₁ D₂ : ℕ)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hrec : ∀ i : ℕ, S i = A i + B i * S (i + 1))
    (hw : ∀ᶠ i in atTop, w i ≠ 0)
    (hratio : Tendsto (fun i : ℕ ↦ |B i * (w (i + 1) / w i)|) atTop (𝓝 r))
    (hS : ∀ᶠ m in atTop, |S m| ≤ C₁ * (1 + (m : ℝ)) ^ D₁ * |w m|)
    (hA : ∀ᶠ j in atTop, |A j| ≤ C₂ * (1 + (j : ℝ)) ^ D₂ * |w j|) :
    HasSum (fun j : ℕ ↦ (∏ i ∈ Finset.range j, B i) * A j) (S 0) := by
  have hit : ∀ k : ℕ, (Nat.succ^[k]) 0 = k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]
  have h1 := tendsto_prod_mul_of_ratio_lt_one hr0 hr1 D₁ hw hratio hS
  have h2 := summable_prod_mul_of_ratio_lt_one hr0 hr1 D₂ hw hratio hA
  simpa only [hit] using hasSum_iterated_recurrence_traj S A B Nat.succ 0
    (fun i ↦ by simp only [Function.iterate_succ_apply', hit]; exact hrec i)
    (by simpa only [hit] using h1) (by simpa only [hit] using h2)

private theorem prod_div_succ_mul {P : ℕ → ℝ} (hP : ∀ i : ℕ, P i ≠ 0) (j : ℕ) :
    (∏ i ∈ Finset.range j, P i / P (i + 1)) * P j = P 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, mul_assoc, div_mul_cancel₀ _ (hP (j + 1)), ih]

private theorem scale_traj_term_eq {A B A' B' P : ℕ → ℝ}
    (hP : ∀ i : ℕ, P i ≠ 0)
    (hB : ∀ i : ℕ, B' i = (P i / P (i + 1)) * B i)
    (hA : ∀ j : ℕ, A' j = P j * A j) (j : ℕ) :
    (∏ i ∈ Finset.range j, B' i) * A' j = P 0 * ((∏ i ∈ Finset.range j, B i) * A j) := by
  simp_rw [hB, hA, Finset.prod_mul_distrib]
  calc ((∏ i ∈ Finset.range j, P i / P (i + 1)) * ∏ i ∈ Finset.range j, B i) * (P j * A j)
      = ((∏ i ∈ Finset.range j, P i / P (i + 1)) * P j) *
          ((∏ i ∈ Finset.range j, B i) * A j) := by ring
    _ = P 0 * ((∏ i ∈ Finset.range j, B i) * A j) := by rw [prod_div_succ_mul hP j]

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

/-! ### First unary iteration (`unary1Input`, rate `-1/4`) -/

/-- Inhomogeneous coefficient `g₁(n) = -G₀(n) / p₂(n)` of a unary WZ recurrence. -/
noncomputable def unaryG1 (p₂ G₀ : ℝ → ℝ) (n : ℝ) : ℝ :=
  -G₀ n / p₂ n

/-- Unfolding identity for `unaryG1`. -/
theorem unaryG1_def (p₂ G₀ : ℝ → ℝ) (n : ℝ) :
    unaryG1 p₂ G₀ n = -G₀ n / p₂ n := by rfl

/-- Homogeneous coefficient `g₂(n) = -p₁(n) / p₂(n)` of a unary WZ recurrence. -/
noncomputable def unaryG2 (p₁ p₂ : ℝ → ℝ) (n : ℝ) : ℝ :=
  -p₁ n / p₂ n

/-- Unfolding identity for `unaryG2`. -/
theorem unaryG2_def (p₁ p₂ : ℝ → ℝ) (n : ℝ) :
    unaryG2 p₁ p₂ n = -p₁ n / p₂ n := by rfl

/-- Numerator polynomial along `(u₁ + j, u₂, l₁ + 2j, l₂ + j)` for the first unary iteration. -/
def unary1KernelPoly (u₁ u₂ l₁ l₂ : ℝ) (j : ℕ) : ℝ :=
  (l₁ + 2 * j + 1) * (l₂ + j) *
    ((l₁ + 2 * j) * (l₁ + l₂ - u₂ - 1 + 3 * j) * (l₁ + l₂ - u₁ - u₂ + 2 * j) -
      (l₁ - u₂ + 2 * j) * (l₂ - u₂ + j) * (u₁ + j))

/-- Unfolding identity for `unary1KernelPoly`. -/
theorem unary1KernelPoly_def (u₁ u₂ l₁ l₂ : ℝ) (j : ℕ) :
    unary1KernelPoly u₁ u₂ l₁ l₂ j =
      (l₁ + 2 * j + 1) * (l₂ + j) *
        ((l₁ + 2 * j) * (l₁ + l₂ - u₂ - 1 + 3 * j) * (l₁ + l₂ - u₁ - u₂ + 2 * j) -
          (l₁ - u₂ + 2 * j) * (l₂ - u₂ + j) * (u₁ + j)) := by rfl

private def unary1KernelRPoly (u₁ u₂ l₁ l₂ kr : ℝ) : ℝ :=
  (l₁ + kr) * (l₁ + l₂ - u₂ - 1 + kr) * (l₁ + l₂ - u₁ - u₂) -
    (l₁ - u₂) * (l₂ - u₂) * (u₁ + kr)

private theorem unary1RPoly_eq (a b c d e f n : ℝ) (k : ℕ) :
    unary1RPoly a b c d e f n k =
      unary1KernelRPoly (n - a + f) (b + e) (2 * n + c) (n + a + d) k := by
  rw [unary1RPoly_def, unary1KernelRPoly]
  ring

private theorem unary1_g5_poly (u₁ u₂ l₁ l₂ : ℝ) (m : ℕ) :
    (l₁ + 2 * m + 1) * (l₂ + m) *
        unary1KernelRPoly (u₁ + m) u₂ (l₁ + 2 * m) (l₂ + m) 0 =
      unary1KernelPoly u₁ u₂ l₁ l₂ m := by
  rw [unary1KernelRPoly, unary1KernelPoly_def]
  simp only [add_zero]
  rw [show l₁ + 2 * (m : ℝ) + (l₂ + m) - u₂ - 1 = l₁ + l₂ - u₂ - 1 + 3 * m by ring,
    show l₁ + 2 * (m : ℝ) + (l₂ + m) - (u₁ + m) - u₂ = l₁ + l₂ - u₁ - u₂ + 2 * m by ring,
    show l₁ + 2 * (m : ℝ) - u₂ = l₁ - u₂ + 2 * m by ring,
    show l₂ + (m : ℝ) - u₂ = l₂ - u₂ + m by ring,
    show l₁ + 2 * (m : ℝ) + 1 = l₁ + 2 * m + 1 by ring]

private theorem unary1_g1_cancel {R L0 L1 L2 C RP Km P T P2 ds : ℝ}
    (hC : C ≠ 0)
    (hR : R * L0 = C * RP)
    (hP : L1 * L2 * RP = Km)
    (hP2 : P2 = -(C * ds)) :
    -(R * (L0 * L1 * L2 * P * T)) / P2 = P * ((Km / ds) * T) := by
  have hnum : R * (L0 * L1 * L2 * P * T) = C * (P * Km * T) := by
    calc R * (L0 * L1 * L2 * P * T)
        = (R * L0) * (L1 * L2) * P * T := by ring
      _ = C * (L1 * L2 * RP) * P * T := by rw [hR]; ring
      _ = C * (P * Km * T) := by rw [hP]; ring
  rw [hnum, hP2, neg_div_neg_eq, mul_div_mul_left _ _ hC]
  ring

private theorem unary1_wz_poly (u₁ u₂ l₁ l₂ kr : ℝ) :
    -(u₂ - l₁ - 1) * (u₂ - l₁) * (l₂ - u₂) * (l₁ - u₁) * (u₁ + kr) +
        -(l₁ + l₂ - u₁ - u₂ - 1) * (l₁ + l₂ - u₁ - u₂) * (l₂ + kr) * (l₁ + kr) * (l₁ + 1 + kr) =
      unary1KernelRPoly u₁ u₂ l₁ l₂ (kr + 1) * (u₁ + kr) * (u₂ + kr) -
        unary1KernelRPoly u₁ u₂ l₁ l₂ kr * (l₂ + kr) * (l₁ + 1 + kr) := by
  simp only [unary1KernelRPoly]
  ring

private theorem unary1_wz_combine {P1 F1 P2 F0 R1 Fk1 R0 cn PT A1 A2 B1 B2 : ℝ}
    (h1 : P1 * F1 = cn * A1 * PT)
    (h2 : P2 * F0 = cn * A2 * PT)
    (h3 : R1 * Fk1 = cn * B1 * PT)
    (h4 : R0 * F0 = cn * B2 * PT)
    (hpoly : A1 + A2 = B1 - B2) :
    P1 * F1 + P2 * F0 = R1 * Fk1 - R0 * F0 := by
  rw [h1, h2, h3, h4]
  linear_combination cn * PT * hpoly

private theorem unary1_wz_h1 (A B C D x y z U PT : ℝ) :
    -(A * B * C * D * x * y * z) * U * PT =
      (z * y * x) * (-(A) * B * C * D * U) * PT := by ring

private theorem unary1_wz_h2 (n y x s1 s2 L2 L1 L1p PT : ℝ) :
    (-2 * n * y * x * s1 * s2) * (L2 * L1 * L1p * PT) =
      (2 * n * y * x) * (-s1 * s2 * L2 * L1 * L1p) * PT := by ring

private theorem unary1_wz_h3 {R U1 U2 L1p PT cn RP : ℝ}
    (hR : R * L1p = cn * RP) :
    R * (U1 * U2 * L1p * PT) = cn * (RP * U1 * U2) * PT := by
  calc R * (U1 * U2 * L1p * PT) = (R * L1p) * U1 * U2 * PT := by ring
    _ = cn * (RP * U1 * U2) * PT := by rw [hR]; ring

private theorem unary1_wz_h4 {R L2 L1 L1p PT cn RP : ℝ}
    (hR : R * L1 = cn * RP) :
    R * (L2 * L1 * L1p * PT) = cn * (RP * L2 * L1p) * PT := by
  calc R * (L2 * L1 * L1p * PT) = (R * L1) * L2 * L1p * PT := by ring
    _ = cn * (RP * L2 * L1p) * PT := by rw [hR]; ring

/-- Exact first-order Zeilberger difference equation for `unary1Input`. -/
theorem unary1_wz {a b c d e f n : ℝ} {k : ℕ}
    (hna : ∀ m : ℕ, n - a + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0)
    (hnpa : ∀ m : ℕ, n + a + m ≠ 0) (h2n : ∀ m : ℕ, 2 * n + m ≠ 0)
    (hu₁ : n - a + f + k ≠ 0) (hu₂ : b + e + k ≠ 0)
    (hc0 : 2 * n + c + k ≠ 0) (hc1 : 2 * n + c + k + 1 ≠ 0) :
    unary1P1 a b c d e f n * unary1Input a b c d e f (n + 1) k +
        unary1P2 a b c d e f n * unary1Input a b c d e f n k =
      unary1R a b c d e f n (k + 1) * unary1Input a b c d e f n (k + 1) -
        unary1R a b c d e f n k * unary1Input a b c d e f n k := by
  have hna' := ne_neg_nat_of_add_ne_zero hna
  have hb' := ne_neg_nat_of_add_ne_zero hb
  have hnpa' := ne_neg_nat_of_add_ne_zero hnpa
  have h2n' := ne_neg_nat_of_add_ne_zero h2n
  have hna1 : ∀ m : ℕ, n + 1 - a ≠ -m := ne_neg_nat_of_add_ne_zero fun m ↦ by
    have heq : n + 1 - a + m = n - a + ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [heq]; exact hna (m + 1)
  have hnpa1 : ∀ m : ℕ, n + 1 + a ≠ -m := ne_neg_nat_of_add_ne_zero fun m ↦ by
    have heq : n + 1 + a + m = n + a + ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [heq]; exact hnpa (m + 1)
  have h2n1 : ∀ m : ℕ, 2 * (n + 1) ≠ -m := ne_neg_nat_of_add_ne_zero fun m ↦ by
    have heq : 2 * (n + 1) + m = 2 * n + ((m + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [heq]; exact h2n (m + 2)
  let P := Real.Gamma (n + a) * Real.Gamma (2 * n) / (Real.Gamma (n - a) * Real.Gamma b)
  let T := gammaKernelTerm (n - a + f) (b + e) (n + a + d + 1) (2 * n + c + 2) k
  have hF_n1 : unary1Input a b c d e f (n + 1) k =
      ((n + a) * (2 * n + 1) * (2 * n) / (n - a)) * (n - a + f + k) * (P * T) := by
    rw [unary1Input_def, shiftedPochhammer_quot_eq_gammaKernelTerm f e d c hna1 hb' hnpa1 h2n1 k,
      show n + 1 - a = (n - a) + 1 by ring, Real.Gamma_add_one (by simpa using hna 0),
      show n + 1 + a = (n + a) + 1 by ring, Real.Gamma_add_one (by simpa using hnpa 0),
      show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Real.Gamma_add_one (by simpa using h2n 1),
      Real.Gamma_add_one (by simpa using h2n 0),
      show (n - a) + 1 + f = (n - a + f) + 1 by ring,
      show (n + a) + 1 + d = n + a + d + 1 by ring,
      show (2 * n + 1) + 1 + c = 2 * n + c + 2 by ring, gammaKernelTerm_add_u1 hu₁]
    have hna0 : n - a ≠ 0 := by simpa using hna 0
    have g1 := Real.Gamma_ne_zero hna'
    have g2 := Real.Gamma_ne_zero hb'
    dsimp only [P, T]; field_simp [hna0, g1, g2]
  have hF_n0 : unary1Input a b c d e f n k =
      (n + a + d + k) * (2 * n + c + k) * (2 * n + c + 1 + k) * (P * T) := by
    rw [unary1Input_def, shiftedPochhammer_quot_eq_gammaKernelTerm f e d c hna' hb' hnpa' h2n' k,
      ← mul_gammaKernelTerm_add_l1 (n - a + f) (b + e) (n + a + d) (2 * n + c) k,
      ← mul_gammaKernelTerm_add_l2 (n - a + f) (b + e) (n + a + d + 1) (2 * n + c) k,
      ← mul_gammaKernelTerm_add_l2 (n - a + f) (b + e) (n + a + d + 1) (2 * n + c + 1) k,
      show 2 * n + c + 1 + 1 = 2 * n + c + 2 by ring]
    dsimp only [P, T]; ring
  have hF_nk1 : unary1Input a b c d e f n (k + 1) =
      (n - a + f + k) * (b + e + k) * (2 * n + c + 1 + k) * (P * T) := by
    rw [unary1Input_def,
      shiftedPochhammer_quot_eq_gammaKernelTerm f e d c hna' hb' hnpa' h2n' (k + 1),
      gammaKernelTerm_succ hu₁ hu₂,
      ← mul_gammaKernelTerm_add_l2 (n - a + f) (b + e) (n + a + d + 1) (2 * n + c + 1) k,
      show 2 * n + c + 1 + 1 = 2 * n + c + 2 by ring]
    dsimp only [P, T]; ring
  have hp1_div : unary1P1 a b c d e f n * ((n + a) * (2 * n + 1) * (2 * n) / (n - a)) =
      -((-1 + b - c + e - 2 * n) * (b - c + e - 2 * n) * (a - b + d - e + n) *
        (a + c - f + n) * (n + a) * (2 * n + 1) * (2 * n)) := by
    rw [unary1P1_def]
    have hna0 : n - a ≠ 0 := by simpa using hna 0
    field_simp [hna0]; ring
  have hR0 : unary1R a b c d e f n k * (2 * n + c + k) =
      2 * n * (2 * n + 1) * (a + n) * unary1KernelRPoly (n - a + f) (b + e) (2 * n + c)
        (n + a + d) k := by
    rw [unary1R_def, unary1RPoly_eq]
    have hc0' : c + (k : ℝ) + 2 * n ≠ 0 := fun h ↦ hc0 (by linarith)
    field_simp [hc0']; ring
  have hR1 : unary1R a b c d e f n (k + 1) * (2 * n + c + 1 + k) =
      2 * n * (2 * n + 1) * (a + n) * unary1KernelRPoly (n - a + f) (b + e) (2 * n + c)
        (n + a + d) (k + 1) := by
    rw [unary1R_def, unary1RPoly_eq, Nat.cast_succ]
    have hc1' : c + ((k : ℝ) + 1) + 2 * n ≠ 0 := fun h ↦ hc1 (by linarith)
    field_simp [hc1']; ring
  let u₁ := n - a + f
  let u₂ := b + e
  let l₁ := 2 * n + c
  let l₂ := n + a + d
  refine unary1_wz_combine (cn := 2 * n * (2 * n + 1) * (a + n)) (PT := P * T)
    (h1 := by
      rw [hF_n1, ← mul_assoc _ _ (P * T), ← mul_assoc (unary1P1 a b c d e f n), hp1_div,
        show -1 + b - c + e - 2 * n = u₂ - l₁ - 1 by dsimp [u₂, l₁]; ring,
        show b - c + e - 2 * n = u₂ - l₁ by dsimp [u₂, l₁]; ring,
        show a - b + d - e + n = l₂ - u₂ by dsimp [l₂, u₂]; ring,
        show a + c - f + n = l₁ - u₁ by dsimp [l₁, u₁]; ring,
        show n + a = a + n by ring]
      exact unary1_wz_h1 _ _ _ _ _ _ _ _ _)
    (h2 := by
      rw [hF_n0, unary1P2_def,
        show 2 * a - b + c + d - e - f + 2 * n = l₁ + l₂ - u₁ - u₂ by
          dsimp [u₁, u₂, l₁, l₂]; ring]
      exact unary1_wz_h2 _ _ _ _ _ _ _ _ _)
    (h3 := by
      rw [hF_nk1]
      exact unary1_wz_h3 hR1)
    (h4 := by
      rw [hF_n0]
      exact unary1_wz_h4 hR0)
    (hpoly := unary1_wz_poly u₁ u₂ l₁ l₂ k)

private theorem gammaKernelSum_hasSum_unary1 {u₁ u₂ l₁ l₂ : ℝ} (hs : 1 < l₁ + l₂ - u₁ - u₂)
    (hu₁ : ∀ m : ℕ, u₁ + m ≠ 0) (hu₂ : ∀ m : ℕ, u₂ + m ≠ 0) :
    HasSum
      (fun j : ℕ ↦
        (∏ i ∈ Finset.range j,
          -((l₁ - u₂ + 2 * i) * (l₂ - u₂ + i) * (l₁ - u₁ + i) * (l₁ + 1 - u₂ + 2 * i) /
            ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * i) * (l₁ + l₂ - u₁ - u₂ + 2 * i)))) *
          ((unary1KernelPoly u₁ u₂ l₁ l₂ j /
              ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * j) * (l₁ + l₂ - u₁ - u₂ + 2 * j))) *
            gammaKernelTerm (u₁ + j) u₂ (l₁ + 2 + 2 * j) (l₂ + 1 + j) 0))
      (gammaKernelSum u₁ u₂ l₁ l₂) := by
  let s := l₁ + l₂ - u₁ - u₂
  let S : ℕ → ℝ := fun m ↦ gammaKernelSum (u₁ + m) u₂ (l₁ + 2 * m) (l₂ + m)
  let w : ℕ → ℝ := fun m ↦ gammaKernelTerm (u₁ + m) u₂ (l₁ + 2 * m) (l₂ + m) 0
  let v : ℕ → ℝ := fun j ↦ gammaKernelTerm (u₁ + j) u₂ (l₁ + 2 + 2 * j) (l₂ + 1 + j) 0
  let R : ℕ → ℝ := fun j ↦ unary1KernelPoly u₁ u₂ l₁ l₂ j / ((s - 1 + 2 * j) * (s + 2 * j))
  let B : ℕ → ℝ := fun i ↦
    -((l₁ - u₂ + 2 * i) * (l₂ - u₂ + i) * (l₁ - u₁ + i) * (l₁ + 1 - u₂ + 2 * i) /
      ((s - 1 + 2 * i) * (s + 2 * i)))
  have hrec : ∀ i : ℕ, S i = R i * v i + B i * S (i + 1) := by
    intro i
    have hstep := gammaKernelSum_step_thm1 (u₁ := u₁ + i) (u₂ := u₂) (l₁ := l₁ + 2 * i)
      (l₂ := l₂ + i) (by linarith) (shift_add_ne_zero hu₁ i) hu₂
    dsimp only [S, R, v, B, s]
    rw [unary1KernelPoly_def, Nat.cast_succ,
      show u₁ + ((i : ℝ) + 1) = u₁ + i + 1 by ring,
      show l₁ + 2 * ((i : ℝ) + 1) = l₁ + 2 * i + 2 by ring,
      show l₂ + ((i : ℝ) + 1) = l₂ + i + 1 by ring,
      show l₁ + 2 + 2 * (i : ℝ) = l₁ + 2 * i + 2 by ring,
      show l₂ + 1 + (i : ℝ) = l₂ + i + 1 by ring, hstep]
    ring
  have hw : ∀ᶠ i : ℕ in atTop, w i ≠ 0 := by
    simpa [w] using eventually_gammaKernelTerm_zero_ne_zero (u₁ := fun i ↦ u₁ + i)
      (u₂ := fun _ ↦ u₂) l₁ l₂ (dl₁ := 2) (dl₂ := 1) (by omega) (by omega)
      (fun i ↦ shift_add_ne_zero hu₁ i) (fun _ ↦ hu₂)
  have hQ : ∀ j : ℕ, w j = ((l₁ + 2 * j) * (l₁ + 1 + 2 * j) * (l₂ + j)) * v j := by
    intro j
    dsimp only [w, v]
    rw [← mul_gammaKernelTerm_add_l2 (u₁ + j) u₂ (l₁ + 2 * j) (l₂ + j) 0,
      ← mul_gammaKernelTerm_add_l1 (u₁ + j) u₂ (l₁ + 2 * j) (l₂ + j + 1) 0,
      ← mul_gammaKernelTerm_add_l1 (u₁ + j) u₂ (l₁ + 2 * j + 1) (l₂ + j + 1) 0]
    simp only [Nat.cast_zero, add_zero, show l₁ + 2 * (j : ℝ) + 1 + 1 = l₁ + 2 + 2 * j by ring,
      show l₂ + (j : ℝ) + 1 = l₂ + 1 + j by ring]
    ring
  have hratio : Tendsto (fun i : ℕ ↦ |B i * (w (i + 1) / w i)|) atTop (𝓝 (1 / 4 : ℝ)) := by
    have hlim := (((((tendsto_linear_div_linear 2 (l₁ - u₂) 2 (s - 1) (by norm_num)).mul
      (tendsto_linear_div_linear 2 (l₁ + 1 - u₂) 2 s (by norm_num))).mul
      (tendsto_linear_div_linear 1 (l₂ - u₂) 2 l₁ (by norm_num))).mul
      (tendsto_linear_div_linear 1 (l₁ - u₁) 2 (l₁ + 1) (by norm_num))).mul
      (tendsto_linear_div_linear 1 u₁ 1 l₂ (by norm_num))).neg.abs
    have hval : |-((2 / 2 * (2 / 2) * (1 / 2) * (1 / 2) * (1 / 1)) : ℝ)| = 1 / 4 := by norm_num
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [hw] with i hwi
    congr 1
    have hw1 : w (i + 1) = (u₁ + i) * v i := by
      dsimp only [w, v]
      rw [Nat.cast_succ, show u₁ + ((i : ℝ) + 1) = (u₁ + i) + 1 by ring,
        show l₁ + 2 * ((i : ℝ) + 1) = l₁ + 2 + 2 * i by ring,
        show l₂ + ((i : ℝ) + 1) = l₂ + 1 + i by ring]
      simpa using gammaKernelTerm_add_u1 (u₁ := u₁ + i) (u₂ := u₂)
        (l₁ := l₁ + 2 + 2 * i) (l₂ := l₂ + 1 + i) (k := 0) (shift_add_ne_zero hu₁ i 0)
    have hvi : v i ≠ 0 := fun h0 ↦ hwi (by rw [hQ i, h0, mul_zero])
    rw [hw1, hQ i, mul_div_mul_right _ _ hvi]
    dsimp only [B]
    simp only [div_mul_div_comm, neg_mul]
    congr 1; congr 1 <;> ring
  obtain ⟨M₀, C₁, _, hC₁⟩ := exists_uniform_abs_gammaKernelSum_le u₁ u₂ l₁ l₂
    (du₁ := 1) (dl₁ := 2) (dl₂ := 1) (by omega) (by omega) (by omega) hu₂ (by simp)
  have hS : ∀ᶠ m : ℕ in atTop, |S m| ≤ C₁ * (1 + (m : ℝ)) ^ 0 * |w m| := by
    filter_upwards [eventually_ge_atTop M₀] with m hm
    simpa [S, w] using hC₁ m hm
  have hRlim : Tendsto (fun j : ℕ ↦ R j / ((1 + (j : ℝ)) ^ 0 *
      ((l₁ + 2 * j) * (l₁ + 1 + 2 * j) * (l₂ + j)))) atTop
      (𝓝 ((2 * 1 * (2 * 3 * 2 - 2 * 1 * 1)) / (2 * 2 * 2 * 2 * 1) : ℝ)) := by
    have hnum := ((tendsto_lin 2 (l₁ + 1)).mul (tendsto_lin 1 l₂)).mul
      ((((tendsto_lin 2 l₁).mul (tendsto_lin 3 (l₁ + l₂ - u₂ - 1))).mul (tendsto_lin 2 s)).sub
        (((tendsto_lin 2 (l₁ - u₂)).mul (tendsto_lin 1 (l₂ - u₂))).mul (tendsto_lin 1 u₁)))
    have hden := ((((tendsto_lin 2 (s - 1)).mul (tendsto_lin 2 s)).mul
      (tendsto_lin 2 l₁)).mul (tendsto_lin 2 (l₁ + 1))).mul (tendsto_lin 1 l₂)
    refine (hnum.div hden (by norm_num)).congr' (Eventually.of_forall fun j ↦ ?_)
    dsimp only [R]
    simp only [Pi.div_apply]
    conv_rhs => rw [unary1KernelPoly_def, pow_zero, one_mul, div_div, div_pow_one_add_eq j 5]
    congr 1
    · simp only [div_mul_div_comm, ← sub_div]
      congr 1
      · dsimp [s]; ring
      · ring
    · simp only [div_mul_div_comm]
      congr 1 <;> ring
  obtain ⟨C₂, hA⟩ := eventually_abs_mul_le_of_tendsto 0 hw hQ hRlim
  simpa [S, Nat.cast_zero, mul_zero, add_zero] using
    hasSum_of_step_and_gauge 0 0 (by norm_num) (by norm_num) hrec hw hratio hS hA

private theorem unary1_term_eq_kernel {a b c d e f n : ℝ}
    (_hs : 1 < 2 * n + 2 * a + c + d - b - e - f)
    (hna : ∀ m : ℕ, n - a + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0)
    (hnpa : ∀ m : ℕ, n + a + m ≠ 0) (h2n : ∀ m : ℕ, 2 * n + m ≠ 0)
    (hc : ∀ i : ℕ, 2 * (n + i) + c ≠ 0) (j : ℕ) :
    (∏ i ∈ Finset.range j,
        unaryG2 (unary1P1 a b c d e f) (unary1P2 a b c d e f) (n + i)) *
      unaryG1 (unary1P2 a b c d e f)
        (fun m ↦ unary1R a b c d e f m 0 * unary1Input a b c d e f m 0) (n + j) =
    (Real.Gamma (2 * n) * Real.Gamma (n + a) / (Real.Gamma (n - a) * Real.Gamma b)) *
      ((∏ i ∈ Finset.range j,
          -((2 * n + c - (b + e) + 2 * i) * (n + a + d - (b + e) + i) *
              (2 * n + c - (n - a + f) + i) * (2 * n + c + 1 - (b + e) + 2 * i) /
            ((2 * n + c + (n + a + d) - (n - a + f) - (b + e) - 1 + 2 * i) *
              (2 * n + c + (n + a + d) - (n - a + f) - (b + e) + 2 * i)))) *
        ((unary1KernelPoly (n - a + f) (b + e) (2 * n + c) (n + a + d) j /
            ((2 * n + c + (n + a + d) - (n - a + f) - (b + e) - 1 + 2 * j) *
              (2 * n + c + (n + a + d) - (n - a + f) - (b + e) + 2 * j))) *
          gammaKernelTerm (n - a + f + j) (b + e) (2 * n + c + 2 + 2 * j)
            (n + a + d + 1 + j) 0)) := by
  let P : ℕ → ℝ := fun i ↦
    Real.Gamma (2 * (n + i)) * Real.Gamma (n + i + a) /
      (Real.Gamma (n + i - a) * Real.Gamma b)
  have hP0 : P 0 = Real.Gamma (2 * n) * Real.Gamma (n + a) /
      (Real.Gamma (n - a) * Real.Gamma b) := by simp [P]
  rw [← hP0]
  have hP_ne : ∀ i : ℕ, P i ≠ 0 := by
    intro i
    have h1 := Real.Gamma_ne_zero (ne_neg_nat_of_add_ne_zero fun m ↦ by
      have heq : 2 * (n + (i : ℝ)) + m = 2 * n + ((2 * i + m : ℕ) : ℝ) := by push_cast; ring
      rw [heq]; exact h2n (2 * i + m))
    have h2 := Real.Gamma_ne_zero (ne_neg_nat_of_add_ne_zero fun m ↦ by
      have heq : n + (i : ℝ) + a + m = n + a + ((i + m : ℕ) : ℝ) := by push_cast; ring
      rw [heq]; exact hnpa (i + m))
    have h3 := Real.Gamma_ne_zero (ne_neg_nat_of_add_ne_zero fun m ↦ by
      have heq : n + (i : ℝ) - a + m = n - a + ((i + m : ℕ) : ℝ) := by push_cast; ring
      rw [heq]; exact hna (i + m))
    have h4 := Real.Gamma_ne_zero (ne_neg_nat_of_add_ne_zero hb)
    exact div_ne_zero (mul_ne_zero h1 h2) (mul_ne_zero h3 h4)
  refine scale_traj_term_eq
    (A := fun m ↦ (unary1KernelPoly (n - a + f) (b + e) (2 * n + c) (n + a + d) m /
        ((2 * n + c + (n + a + d) - (n - a + f) - (b + e) - 1 + 2 * m) *
          (2 * n + c + (n + a + d) - (n - a + f) - (b + e) + 2 * m))) *
      gammaKernelTerm (n - a + f + m) (b + e) (2 * n + c + 2 + 2 * m) (n + a + d + 1 + m) 0)
    (B := fun i ↦ -((2 * n + c - (b + e) + 2 * i) * (n + a + d - (b + e) + i) *
        (2 * n + c - (n - a + f) + i) * (2 * n + c + 1 - (b + e) + 2 * i) /
      ((2 * n + c + (n + a + d) - (n - a + f) - (b + e) - 1 + 2 * i) *
        (2 * n + c + (n + a + d) - (n - a + f) - (b + e) + 2 * i))))
    (A' := fun m ↦ unaryG1 (unary1P2 a b c d e f)
      (fun r ↦ unary1R a b c d e f r 0 * unary1Input a b c d e f r 0) (n + m))
    (B' := fun i ↦ unaryG2 (unary1P1 a b c d e f) (unary1P2 a b c d e f) (n + i))
    hP_ne (fun i ↦ ?_) (fun m ↦ ?_) j
  · have hna_i : n + (i : ℝ) - a ≠ 0 := by
      have heq : n + (i : ℝ) - a = n - a + i := by ring
      rw [heq]; exact hna i
    have hnpa_i : n + (i : ℝ) + a ≠ 0 := by
      have heq : n + (i : ℝ) + a = n + a + i := by ring
      rw [heq]; exact hnpa i
    have h2n_i0 : 2 * (n + (i : ℝ)) ≠ 0 := by
      have heq : 2 * (n + (i : ℝ)) = 2 * n + ((2 * i : ℕ) : ℝ) := by push_cast; ring
      rw [heq]; exact h2n (2 * i)
    have h2n_i1 : 2 * (n + (i : ℝ)) + 1 ≠ 0 := by
      have heq : 2 * (n + (i : ℝ)) + 1 = 2 * n + ((2 * i + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [heq]; exact h2n (2 * i + 1)
    have hPi := hP_ne i
    have hP_ratio : P i / P (i + 1) =
        (n + i - a) / ((2 * (n + i)) * (2 * (n + i) + 1) * (n + i + a)) := by
      dsimp only [P]
      rw [Nat.cast_succ, show 2 * (n + ((i : ℝ) + 1)) = (2 * (n + i) + 1) + 1 by ring,
        show n + ((i : ℝ) + 1) + a = (n + i + a) + 1 by ring,
        show n + ((i : ℝ) + 1) - a = (n + i - a) + 1 by ring,
        Real.Gamma_add_one h2n_i1, Real.Gamma_add_one h2n_i0,
        Real.Gamma_add_one hnpa_i, Real.Gamma_add_one hna_i]
      have g1 : Real.Gamma (2 * (n + i)) ≠ 0 := fun h0 ↦ hPi (by dsimp [P]; rw [h0]; simp)
      have g2 : Real.Gamma (n + i + a) ≠ 0 := fun h0 ↦ hPi (by dsimp [P]; rw [h0]; simp)
      have g3 : Real.Gamma (n + i - a) ≠ 0 := fun h0 ↦ hPi (by dsimp [P]; rw [h0]; simp)
      have g4 : Real.Gamma b ≠ 0 := Real.Gamma_ne_zero (ne_neg_nat_of_add_ne_zero hb)
      field_simp [hna_i, hnpa_i, h2n_i0, h2n_i1, g1, g2, g3, g4]
    let den := 2 * (n + (i : ℝ)) * (2 * (n + i) + 1) * (n + i + a) *
      ((2 * n + c + (n + a + d) - (n - a + f) - (b + e) - 1 + 2 * i) *
        (2 * n + c + (n + a + d) - (n - a + f) - (b + e) + 2 * i))
    have hp2_eq : unary1P2 a b c d e f (n + i) = -den := by
      rw [unary1P2_def]; dsimp only [den]; ring
    have hp1_eq : -unary1P1 a b c d e f (n + i) =
        (n + i - a) * ((2 * n + c - (b + e) + 2 * i) * (n + a + d - (b + e) + i) *
          (2 * n + c - (n - a + f) + i) * (2 * n + c + 1 - (b + e) + 2 * i)) := by
      rw [unary1P1_def]; ring
    rw [unaryG2_def, hp1_eq, hp2_eq, hP_ratio, div_neg, mul_neg, div_mul_div_comm]
  · have hsh := shiftedPochhammer_quot_eq_gammaKernelTerm (x₁ := n + m - a) (x₂ := b)
      (z₁ := 2 * (n + m)) (z₂ := n + m + a) f e c d
      (ne_neg_nat_of_add_ne_zero fun q ↦ by
        have heq : n + (m : ℝ) - a + q = n - a + ((m + q : ℕ) : ℝ) := by push_cast; ring
        rw [heq]; exact hna (m + q))
      (ne_neg_nat_of_add_ne_zero hb)
      (ne_neg_nat_of_add_ne_zero fun q ↦ by
        have heq : 2 * (n + (m : ℝ)) + q = 2 * n + ((2 * m + q : ℕ) : ℝ) := by push_cast; ring
        rw [heq]; exact h2n (2 * m + q))
      (ne_neg_nat_of_add_ne_zero fun q ↦ by
        have heq : n + (m : ℝ) + a + q = n + a + ((m + q : ℕ) : ℝ) := by push_cast; ring
        rw [heq]; exact hnpa (m + q)) 0
    let Tm := gammaKernelTerm (n - a + f + m) (b + e) (2 * n + c + 2 + 2 * m)
      (n + a + d + 1 + m) 0
    let Km := unary1KernelPoly (n - a + f) (b + e) (2 * n + c) (n + a + d) m
    have hInp0 : unary1Input a b c d e f (n + m) 0 =
        (2 * (n + m) + c) * (2 * n + c + 2 * m + 1) * (n + a + d + m) * P m * Tm := by
      rw [unary1Input_def, mul_comm (shiftedPochhammer (n + m + a) ((0 : ℕ) + d)), hsh,
        show n + (m : ℝ) - a + f = n - a + f + m by ring,
        show n + (m : ℝ) + a + d = n + a + d + m by ring,
        ← mul_gammaKernelTerm_add_l2 (n - a + f + m) (b + e) (2 * (n + m) + c)
          (n + a + d + m) 0,
        ← mul_gammaKernelTerm_add_l1 (n - a + f + m) (b + e) (2 * (n + m) + c)
          (n + a + d + m + 1) 0,
        ← mul_gammaKernelTerm_add_l1 (n - a + f + m) (b + e) (2 * (n + m) + c + 1)
          (n + a + d + m + 1) 0]
      dsimp only [P, Tm]
      simp only [Nat.cast_zero, add_zero]
      rw [show 2 * (n + (m : ℝ)) + c + 1 + 1 = 2 * n + c + 2 + 2 * m by ring,
        show n + a + d + (m : ℝ) + 1 = n + a + d + 1 + m by ring]
      ring
    have hRm : unary1R a b c d e f (n + m) 0 * (2 * (n + m) + c) =
        2 * (n + m) * (2 * (n + m) + 1) * (a + (n + m)) *
          unary1RPoly a b c d e f (n + m) 0 := by
      rw [unary1R_def]
      have hcm : c + ((0 : ℕ) : ℝ) + 2 * (n + m) ≠ 0 := by
        have heq : c + ((0 : ℕ) : ℝ) + 2 * (n + m) = 2 * (n + m) + c := by simp; ring
        rw [heq]; exact hc m
      field_simp [hcm]
      simp only [Nat.cast_zero]
      ring
    have hpoly0 : (2 * n + c + 2 * (m : ℝ) + 1) * (n + a + d + m) *
        unary1RPoly a b c d e f (n + m) 0 = Km := by
      dsimp only [Km]
      rw [unary1RPoly_eq, Nat.cast_zero,
        show n + (m : ℝ) - a + f = n - a + f + m by ring,
        show 2 * (n + (m : ℝ)) + c = 2 * n + c + 2 * m by ring,
        show n + (m : ℝ) + a + d = n + a + d + m by ring]
      exact unary1_g5_poly (n - a + f) (b + e) (2 * n + c) (n + a + d) m
    have h2n_m0 : 2 * (n + (m : ℝ)) ≠ 0 := by
      have heq : 2 * (n + (m : ℝ)) = 2 * n + ((2 * m : ℕ) : ℝ) := by push_cast; ring
      rw [heq]; exact h2n (2 * m)
    have h2n_m1 : 2 * (n + (m : ℝ)) + 1 ≠ 0 := by
      have heq : 2 * (n + (m : ℝ)) + 1 = 2 * n + ((2 * m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [heq]; exact h2n (2 * m + 1)
    have hnpa_m : a + (n + (m : ℝ)) ≠ 0 := by
      have heq : a + (n + (m : ℝ)) = n + a + m := by ring
      rw [heq]; exact hnpa m
    let cm := 2 * (n + (m : ℝ)) * (2 * (n + m) + 1) * (a + (n + m))
    let ds := (2 * n + c + (n + a + d) - (n - a + f) - (b + e) - 1 + 2 * (m : ℝ)) *
      (2 * n + c + (n + a + d) - (n - a + f) - (b + e) + 2 * m)
    have hcm_ne : cm ≠ 0 := mul_ne_zero (mul_ne_zero h2n_m0 h2n_m1) hnpa_m
    have hp2_m : unary1P2 a b c d e f (n + m) = -(cm * ds) := by
      rw [unary1P2_def]
      dsimp only [cm, ds]
      rw [show 2 * a - b + c + d - e - f + 2 * (n + (m : ℝ)) - 1 =
            2 * n + c + (n + a + d) - (n - a + f) - (b + e) - 1 + 2 * m by ring,
        show 2 * a - b + c + d - e - f + 2 * (n + (m : ℝ)) =
            2 * n + c + (n + a + d) - (n - a + f) - (b + e) + 2 * m by ring]
      ring
    rw [unaryG1_def, hInp0]
    exact unary1_g1_cancel hcm_ne hRm hpoly0 hp2_m

/-- Unary WZ series acceleration for `unary1Input` with convergence rate `-1/4`. -/
theorem unary1_acceleration {a b c d e f n : ℝ}
    (hs : 1 < 2 * n + 2 * a + c + d - b - e - f)
    (hna : ∀ m : ℕ, n - a + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0)
    (hnpa : ∀ m : ℕ, n + a + m ≠ 0) (h2n : ∀ m : ℕ, 2 * n + m ≠ 0)
    (hu₁ : ∀ m : ℕ, n - a + f + m ≠ 0) (hu₂ : ∀ m : ℕ, b + e + m ≠ 0)
    (hc : ∀ i : ℕ, 2 * (n + i) + c ≠ 0) :
    HasSum
      (fun j : ℕ ↦
        (∏ i ∈ Finset.range j,
          unaryG2 (unary1P1 a b c d e f) (unary1P2 a b c d e f) (n + i)) *
          unaryG1 (unary1P2 a b c d e f)
            (fun m ↦ unary1R a b c d e f m 0 * unary1Input a b c d e f m 0) (n + j))
      (unaryInputSum (unary1Input a b c d e f) n) := by
  have hf₀ : unaryInputSum (unary1Input a b c d e f) n =
      (Real.Gamma (2 * n) * Real.Gamma (n + a) / (Real.Gamma (n - a) * Real.Gamma b)) *
        gammaKernelSum (n - a + f) (b + e) (2 * n + c) (n + a + d) := by
    rw [unaryInputSum_def]
    have heq : ∀ k : ℕ, unary1Input a b c d e f n k =
        shiftedPochhammer (n - a) (k + f) * shiftedPochhammer b (k + e) /
          (shiftedPochhammer (2 * n) (k + c) * shiftedPochhammer (n + a) (k + d)) := by
      intro k; rw [unary1Input_def, mul_comm (shiftedPochhammer (2 * n) (k + c))]
    simp_rw [heq]
    exact tsum_shiftedPochhammer_quot_eq_gammaKernelSum f e c d
      (ne_neg_nat_of_add_ne_zero hna) (ne_neg_nat_of_add_ne_zero hb)
      (ne_neg_nat_of_add_ne_zero h2n) (ne_neg_nat_of_add_ne_zero hnpa)
  rw [hf₀]
  exact ((gammaKernelSum_hasSum_unary1 (u₁ := n - a + f) (u₂ := b + e)
    (l₁ := 2 * n + c) (l₂ := n + a + d) (by linarith) hu₁ hu₂).mul_left _).congr_fun
    fun j ↦ unary1_term_eq_kernel hs hna hb hnpa h2n hc j

private theorem rearrange_unary1_poch
    (sgn q p0 p1 p2 p3 p4 q1 q2 q3 q4 q5 G₀ kp dl : ℝ) :
    (sgn * (p1 * p2 * p3 * p4 / (q1 * q2))) *
        ((kp / dl) * (G₀ * q * (p0 / (q3 * q4 * q5)))) =
      G₀ * ((sgn * q) * (p0 * p1 * p4 * p2 * p3 / (q1 * q2 * q3 * q4 * q5)) * (kp / dl)) := by
  simp only [div_eq_mul_inv, mul_inv]
  ring

private theorem unary1_prod_poch_norm
    (sgn c p1 p2 p3 p4 d1 d2 : ℝ) (hc : c ≠ 0) :
    sgn * ((c * p1 * p2 * p3 * (c * p4)) / ((c * d1) * (c * d2))) =
      sgn * (p1 * p2 * p3 * p4 / (d1 * d2)) := by
  field_simp [hc]

private theorem unary1_gamma_poch_norm
    (U1 U2 G1 G2 c p1 q1 q2 q3 : ℝ) :
    (U1 * p1) * U2 * (G1 * (c * q1 * q2)⁻¹) * (G2 * q3⁻¹) =
      U1 * U2 * G1 * G2 * (1 * c⁻¹) * (p1 * (q1 * q2 * q3)⁻¹) := by
  simp only [mul_inv]; ring

/-- Explicit Pochhammer-series specialization of `unary1_acceleration`. -/
theorem unary1_hasSum_of_term_eq {a b c d e f n B K targetVal : ℝ} {targetTerm : ℕ → ℝ}
    (hs : 1 < 2 * n + 2 * a + c + d - b - e - f)
    (hna : ∀ m : ℕ, n - a + m ≠ 0) (hb : ∀ m : ℕ, b + m ≠ 0)
    (hnpa : ∀ m : ℕ, n + a + m ≠ 0) (h2n : ∀ m : ℕ, 2 * n + m ≠ 0)
    (hu₁ : ∀ m : ℕ, n - a + f + m ≠ 0) (hu₂ : ∀ m : ℕ, b + e + m ≠ 0)
    (hc : ∀ i : ℕ, 2 * (n + i) + c ≠ 0)
    (hl₁ : ∀ m : ℕ, 2 * n + c + 2 + m ≠ 0) (hl₂ : ∀ m : ℕ, n + a + d + 1 + m ≠ 0)
    (hbase : gammaKernelSum (n - a + f) (b + e) (2 * n + c) (n + a + d) = B)
    (hval : targetVal =
      K * (Real.Gamma (2 * n + c + 2) * Real.Gamma (n + a + d + 1) /
        (Real.Gamma (n - a + f) * Real.Gamma (b + e)) * B))
    (hterm : ∀ j : ℕ, targetTerm j =
      K * ((-1 / 4 : ℝ) ^ j *
        (pochhammer (n - a + f) j * pochhammer ((2 * n + c - b - e) / 2) j *
          pochhammer ((2 * n + c + 1 - b - e) / 2) j * pochhammer (n + a + d - b - e) j *
          pochhammer (n + a + c - f) j /
          (pochhammer ((2 * n + 2 * a + c + d - b - e - f - 1) / 2) j *
            pochhammer ((2 * n + 2 * a + c + d - b - e - f) / 2) j *
            pochhammer ((2 * n + c + 2) / 2) j * pochhammer ((2 * n + c + 3) / 2) j *
            pochhammer (n + a + d + 1) j)) *
        (unary1KernelPoly (n - a + f) (b + e) (2 * n + c) (n + a + d) j /
          ((2 * n + 2 * a + c + d - b - e - f - 1 + 2 * j) *
            (2 * n + 2 * a + c + d - b - e - f + 2 * j))))) :
    HasSum targetTerm targetVal := by
  let u₁ := n - a + f
  let u₂ := b + e
  let l₁ := 2 * n + c
  let l₂ := n + a + d
  let s := 2 * n + 2 * a + c + d - b - e - f
  let P₀ := Real.Gamma (2 * n) * Real.Gamma (n + a) / (Real.Gamma (n - a) * Real.Gamma b)
  let G₀ := gammaKernelTerm u₁ u₂ (l₁ + 2) (l₂ + 1) 0
  have hP₀ : P₀ ≠ 0 := div_ne_zero
    (mul_ne_zero (Real.Gamma_ne_zero (ne_neg_nat_of_add_ne_zero h2n))
      (Real.Gamma_ne_zero (ne_neg_nat_of_add_ne_zero hnpa)))
    (mul_ne_zero (Real.Gamma_ne_zero (ne_neg_nat_of_add_ne_zero hna))
      (Real.Gamma_ne_zero (ne_neg_nat_of_add_ne_zero hb)))
  have hG₀ : G₀ ≠ 0 := gammaKernelTerm_zero_ne_zero hu₁ hu₂ hl₁ hl₂
  have hf₀ : unaryInputSum (unary1Input a b c d e f) n = P₀ * B := by
    rw [unaryInputSum_def]
    have heq : ∀ k : ℕ, unary1Input a b c d e f n k =
        shiftedPochhammer (n - a) (k + f) * shiftedPochhammer b (k + e) /
          (shiftedPochhammer (2 * n) (k + c) * shiftedPochhammer (n + a) (k + d)) := by
      intro k; rw [unary1Input_def, mul_comm (shiftedPochhammer (2 * n) (k + c))]
    simp_rw [heq]
    rw [tsum_shiftedPochhammer_quot_eq_gammaKernelSum f e c d
      (ne_neg_nat_of_add_ne_zero hna) (ne_neg_nat_of_add_ne_zero hb)
      (ne_neg_nat_of_add_ne_zero h2n) (ne_neg_nat_of_add_ne_zero hnpa), hbase]
  have hval' : targetVal = K * (B / G₀) := by
    rw [hval]
    have gu₁ := Real.Gamma_ne_zero (ne_neg_nat_of_add_ne_zero hu₁)
    have gu₂ := Real.Gamma_ne_zero (ne_neg_nat_of_add_ne_zero hu₂)
    have gl₁ := Real.Gamma_ne_zero (ne_neg_nat_of_add_ne_zero hl₁)
    have gl₂ := Real.Gamma_ne_zero (ne_neg_nat_of_add_ne_zero hl₂)
    dsimp only [G₀, u₁, u₂, l₁, l₂]
    rw [gammaKernelTerm_def]
    simp only [Nat.cast_zero, add_zero]
    field_simp [gu₁, gu₂, gl₁, gl₂]
  refine hasSum_pochhammer_of_accel (unary1_acceleration hs hna hb hnpa h2n hu₁ hu₂ hc)
    hP₀ hG₀ hf₀ hval' (fun j ↦ ?_) hterm
  rw [unary1_term_eq_kernel hs hna hb hnpa h2n hc j]
  congr 1
  have hs_i1 : ∀ i : ℕ, l₁ + l₂ - u₁ - u₂ - 1 + 2 * (i : ℝ) = s - 1 + 2 * i :=
    fun _ ↦ by dsimp [u₁, u₂, l₁, l₂, s]; ring
  have hs_i2 : ∀ i : ℕ, l₁ + l₂ - u₁ - u₂ + 2 * (i : ℝ) = s + 2 * i :=
    fun _ ↦ by dsimp [u₁, u₂, l₁, l₂, s]; ring
  change (∏ i ∈ Finset.range j,
      -((l₁ - u₂ + 2 * i) * (l₂ - u₂ + i) * (l₁ - u₁ + i) * (l₁ + 1 - u₂ + 2 * i) /
        ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * i) * (l₁ + l₂ - u₁ - u₂ + 2 * i)))) *
      ((unary1KernelPoly u₁ u₂ l₁ l₂ j /
          ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * j) * (l₁ + l₂ - u₁ - u₂ + 2 * j))) *
        gammaKernelTerm (u₁ + j) u₂ (l₁ + 2 + 2 * j) (l₂ + 1 + j) 0) = _
  have hpB :
      (∏ i ∈ Finset.range j,
        -((l₁ - u₂ + 2 * i) * (l₂ - u₂ + i) * (l₁ - u₁ + i) * (l₁ + 1 - u₂ + 2 * i) /
          ((l₁ + l₂ - u₁ - u₂ - 1 + 2 * i) * (l₁ + l₂ - u₁ - u₂ + 2 * i)))) =
        (-1 : ℝ) ^ j *
          (pochhammer ((l₁ - u₂) / 2) j * pochhammer (l₂ - u₂) j * pochhammer (l₁ - u₁) j *
            pochhammer ((l₁ + 1 - u₂) / 2) j /
            (pochhammer ((s - 1) / 2) j * pochhammer (s / 2) j)) := by
    simp_rw [hs_i1, hs_i2, Finset.prod_neg, Finset.card_range, Finset.prod_div_distrib,
      Finset.prod_mul_distrib, prod_lin 2 (l₁ - u₂) (by norm_num), prod_lin1 (l₂ - u₂),
      prod_lin1 (l₁ - u₁), prod_lin 2 (l₁ + 1 - u₂) (by norm_num),
      prod_lin 2 (s - 1) (by norm_num), prod_lin 2 s (by norm_num)]
    exact unary1_prod_poch_norm _ ((2 : ℝ) ^ j) _ _ _ _ _ _ (pow_ne_zero j (by norm_num))
  have hTj : gammaKernelTerm (u₁ + j) u₂ (l₁ + 2 + 2 * j) (l₂ + 1 + j) 0 =
      G₀ * (1 / 4 : ℝ) ^ j *
        (pochhammer u₁ j /
          (pochhammer ((l₁ + 2) / 2) j * pochhammer ((l₁ + 3) / 2) j * pochhammer (l₂ + 1) j)) := by
    dsimp only [G₀, u₁, u₂, l₁, l₂]
    rw [gammaKernelTerm_def, gammaKernelTerm_def]
    simp only [Nat.cast_zero, add_zero]
    rw [Gamma_add_nat_eq_mul_pochhammer hu₁ j, inv_Gamma_add_two_mul_nat_eq hl₁ j,
      inv_Gamma_add_nat_eq hl₂ j, show 2 * n + c + 2 + 1 = 2 * n + c + 3 by ring, one_div_pow]
    simp only [div_eq_mul_inv]
    exact unary1_gamma_poch_norm _ _ _ _ ((4 : ℝ) ^ j) _ _ _ _
  rw [hpB, hTj, hs_i1 j, hs_i2 j,
    show (l₁ - u₂) / 2 = (2 * n + c - b - e) / 2 by dsimp [l₁, u₂]; ring,
    show (l₁ + 1 - u₂) / 2 = (2 * n + c + 1 - b - e) / 2 by dsimp [l₁, u₂]; ring,
    show l₂ - u₂ = n + a + d - b - e by dsimp [l₂, u₂]; ring,
    show l₁ - u₁ = n + a + c - f by dsimp [l₁, u₁]; ring]
  have hneg : (-1 : ℝ) ^ j * (1 / 4 : ℝ) ^ j = (-1 / 4 : ℝ) ^ j := by
    rw [← mul_pow]; norm_num
  rw [rearrange_unary1_poch, hneg]

end Papers.arxiv_2505_14392
