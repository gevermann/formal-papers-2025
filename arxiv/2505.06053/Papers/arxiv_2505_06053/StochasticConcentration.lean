module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rustem Islamov, Yarden As, Ilyas Fatkhullin,
   "Safe-EF: Error Feedback for Nonsmooth Constrained Optimization", arXiv:2505.06053 (v1),
   https://arxiv.org/abs/2505.06053v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2505_06053.SubGaussianMartingale

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Gorbunov et al. (2019) Hilbert-Space Martingale Concentration

Hilbert-space and scalar martingale exponential concentration inequalities for the high-probability
analysis of stochastic `Safe-EF` (`arXiv:2505.06053v1`, Section 5 and Appendix F Lemma F.1),
building on `SubGaussianMartingale`:

- `pinelis_cosh_ineq`: Pinelis's hyperbolic-cosine differential inequality in real inner product
  spaces.
- `integral_norm_sum_sq_le`: $L^2$ orthogonality bound for bounded sub-Gaussian martingale
  differences.
- `integral_cosh_norm_sum_le` and `integral_exp_mul_sum_le`: Hilbert-space $\cosh$-norm and
  scalar exponential martingale MGF bounds.
- `concentration_lemma` and `concentration_lemma_real`: Gorbunov et al. (2019) Lemma C.3
  high-probability martingale concentration bounds.

All declarations live in `namespace Papers.arxiv_2505_06053` under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2505_06053

/-! ### 1. Gorbunov et al. (2019) martingale concentration -/

section GorbunovConcentration

private theorem monotoneOn_Ici_zero {f f' : ℝ → ℝ} (hf : ∀ u : ℝ, HasDerivAt f (f' u) u)
    (hf' : ∀ u : ℝ, 0 ≤ u → 0 ≤ f' u) (x : ℝ) (hx : 0 ≤ x) : f 0 ≤ f x :=
  (monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun u _ ↦ (hf u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hf u).differentiableAt.differentiableWithinAt)
    fun u hu ↦ by rw [(hf u).deriv]; exact hf' u (interior_Ici (a := (0 : ℝ)) ▸ hu).le)
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx

private theorem abs_sinh_le_cosh (s : ℝ) : |Real.sinh s| ≤ Real.cosh s := by
  rw [abs_le, Real.cosh_eq, Real.sinh_eq]
  constructor <;> linarith [Real.exp_pos s, Real.exp_pos (-s)]

/-- **Pinelis's hyperbolic-cosine differential inequality** in a real inner product space. -/
theorem pinelis_cosh_ineq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c l : ℝ} (hc : 0 < c) (hl : 0 ≤ l) (x y : E) :
    Real.cosh (l * Real.sqrt (c ^ 2 + ‖x + y‖ ^ 2)) ≤
      Real.cosh (l * Real.sqrt (c ^ 2 + ‖x‖ ^ 2)) * (Real.exp (l * ‖y‖) - l * ‖y‖) +
        (l * Real.sinh (l * Real.sqrt (c ^ 2 + ‖x‖ ^ 2)) / Real.sqrt (c ^ 2 + ‖x‖ ^ 2)) *
          ⟪x, y⟫_ℝ := by
  set k : ℝ := l * ‖y‖; have hk_nonneg : 0 ≤ k := mul_nonneg hl (norm_nonneg y)
  rcases eq_or_lt_of_le hk_nonneg with hk0 | hk_pos
  · rcases mul_eq_zero.mp hk0.symm with hl0 | hy0
    · simp [hl0, hk0.symm]
    · have hy_zero : y = 0 := norm_eq_zero.mp hy0
      simp [hy_zero, hk0.symm]
  · let u : ℝ → ℝ := fun t ↦ c ^ 2 + ‖x‖ ^ 2 + 2 * ⟪x, y⟫_ℝ * t + ‖y‖ ^ 2 * t ^ 2
    have hu_eq : ∀ t : ℝ, u t = c ^ 2 + ‖x + t • y‖ ^ 2 := fun t ↦ by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      dsimp [u]; ring
    have hu_pos : ∀ t : ℝ, 0 < u t := fun t ↦ by rw [hu_eq t]; positivity
    let r : ℝ → ℝ := fun t ↦ Real.sqrt (u t)
    have hr_pos : ∀ t : ℝ, 0 < r t := fun t ↦ Real.sqrt_pos.mpr (hu_pos t)
    let A : ℝ → ℝ := fun t ↦ ⟪x, y⟫_ℝ + ‖y‖ ^ 2 * t
    have hA_eq : ∀ t : ℝ, A t = ⟪x + t • y, y⟫_ℝ := fun t ↦ by
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; dsimp [A]; ring
    have hr_deriv : ∀ t : ℝ, HasDerivAt r (A t / r t) t := fun t ↦ by
      have hu_d : HasDerivAt u (2 * A t) t :=
        (((hasDerivAt_const t (c ^ 2 + ‖x‖ ^ 2)).add
          ((hasDerivAt_id' t).const_mul (2 * ⟪x, y⟫_ℝ))).add
          ((hasDerivAt_pow 2 t).const_mul (‖y‖ ^ 2))).congr_deriv (by dsimp [A]; ring)
      exact (hu_d.sqrt (hu_pos t).ne').congr_deriv (by dsimp [r]; ring)
    let g : ℝ → ℝ := fun t ↦ Real.cosh (l * r t)
    let g1 : ℝ → ℝ := fun t ↦ l * (Real.sinh (l * r t) / r t) * A t
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (g1 t) t := fun t ↦
      (((hr_deriv t).const_mul l).cosh).congr_deriv (by dsimp [g1]; ring)
    have hg1_deriv : ∀ t : ℝ, HasDerivAt g1
        (l * (Real.sinh (l * r t) / r t) * ‖y‖ ^ 2 +
          l * (l * r t * Real.cosh (l * r t) - Real.sinh (l * r t)) * (A t) ^ 2 / (r t) ^ 3) t :=
      fun t ↦ by
        have hq := (((hr_deriv t).const_mul l).sinh).div (hr_deriv t) (hr_pos t).ne'
        have hA_d : HasDerivAt A (‖y‖ ^ 2) t :=
          ((hasDerivAt_const t ⟪x, y⟫_ℝ).add
            ((hasDerivAt_id' t).const_mul (‖y‖ ^ 2))).congr_deriv (by ring)
        exact ((hq.const_mul l).mul hA_d).congr_deriv
          (by simp only [Pi.div_apply]; field_simp [(hr_pos t).ne']; ring)
    have hg1_bound : ∀ t : ℝ, deriv g1 t ≤ k ^ 2 * g t := fun t ↦ by
      rw [(hg1_deriv t).deriv]
      have hcs : (A t) ^ 2 ≤ (r t) ^ 2 * ‖y‖ ^ 2 := by
        rw [hA_eq t]
        have h1 : ⟪x + t • y, y⟫_ℝ ^ 2 ≤ ‖x + t • y‖ ^ 2 * ‖y‖ ^ 2 := by
          simpa only [sq_abs, mul_pow] using
            pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
        have h2 : ‖x + t • y‖ ^ 2 ≤ (r t) ^ 2 := by
          rw [Real.sq_sqrt (hu_pos t).le, hu_eq t]; linarith [sq_nonneg c]
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
      have hsl : 0 ≤ l * r t * Real.cosh (l * r t) - Real.sinh (l * r t) := by
        have h := monotoneOn_Ici_zero (f := fun v ↦ v * Real.cosh v - Real.sinh v)
          (fun v ↦ (((hasDerivAt_id' v).mul (Real.hasDerivAt_cosh v)).sub
            (Real.hasDerivAt_sinh v)).congr_deriv (by ring))
          (fun v hv ↦ mul_nonneg hv (Real.sinh_nonneg_iff.mpr hv))
          (l * r t) (mul_nonneg hl (hr_pos t).le)
        simpa using h
      have hterm := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcs (mul_nonneg hl hsl)) (pow_pos (hr_pos t) 3).le
      have halg : l * (Real.sinh (l * r t) / r t) * ‖y‖ ^ 2 +
          l * (l * r t * Real.cosh (l * r t) - Real.sinh (l * r t)) * ((r t) ^ 2 * ‖y‖ ^ 2) /
          (r t) ^ 3 = k ^ 2 * g t := by dsimp [k, g]; field_simp [(hr_pos t).ne']; ring
      linarith
    let h : ℝ → ℝ := fun t ↦ g 0 * Real.cosh (k * t) + (g1 0 / k) * Real.sinh (k * t)
    let h1 : ℝ → ℝ := fun t ↦ k * g 0 * Real.sinh (k * t) + g1 0 * Real.cosh (k * t)
    have hh_deriv : ∀ t : ℝ, HasDerivAt h (h1 t) t := fun t ↦
      (((((hasDerivAt_id' t).const_mul k).cosh).const_mul (g 0)).add
        ((((hasDerivAt_id' t).const_mul k).sinh).const_mul (g1 0 / k))).congr_deriv
        (by dsimp [h1]; field_simp [hk_pos.ne'])
    have hh1_deriv : ∀ t : ℝ, HasDerivAt h1 (k ^ 2 * h t) t := fun t ↦
      (((((hasDerivAt_id' t).const_mul k).sinh).const_mul (k * g 0)).add
        ((((hasDerivAt_id' t).const_mul k).cosh).const_mul (g1 0))).congr_deriv
        (by dsimp [h]; field_simp [hk_pos.ne'])
    let D : ℝ → ℝ := fun t ↦ h t - g t; let D1 : ℝ → ℝ := fun t ↦ h1 t - g1 t
    have hD_deriv : ∀ t : ℝ, HasDerivAt D (D1 t) t := fun t ↦ (hh_deriv t).sub (hg_deriv t)
    have hW_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ (D1 s + k * D s) * Real.exp (-k * s))
        ((k ^ 2 * g t - deriv g1 t) * Real.exp (-k * t)) t := fun t ↦ by
      have hD1 := (hh1_deriv t).sub (hg1_deriv t).differentiableAt.hasDerivAt
      exact ((hD1.add ((hD_deriv t).const_mul k)).mul
        (((hasDerivAt_id' t).const_mul (-k)).exp)).congr_deriv (by dsimp [D, D1]; ring)
    have hD1_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ D1 t + k * D t := fun t ht ↦ by
      have h0 := monotoneOn_Ici_zero hW_deriv
        (fun s _ ↦ mul_nonneg (sub_nonneg.mpr (hg1_bound s)) (Real.exp_pos _).le) t ht
      have hW0 : (D1 0 + k * D 0) * Real.exp (-k * 0) = 0 := by simp [D, D1, h, h1]
      exact nonneg_of_mul_nonneg_left (hW0 ▸ h0) (Real.exp_pos _)
    have hV : D 0 * Real.exp (k * 0) ≤ D 1 * Real.exp (k * 1) :=
      monotoneOn_Ici_zero
        (fun t ↦ ((hD_deriv t).mul (((hasDerivAt_id' t).const_mul k).exp)).congr_deriv (by ring))
        (fun t ht ↦ mul_nonneg (hD1_nonneg t ht) (Real.exp_pos _).le) 1 zero_le_one
    have hg1_le_h1 : g 1 ≤ h 1 :=
      sub_nonneg.mp (nonneg_of_mul_nonneg_left
        ((by simp [D, h] : D 0 * Real.exp (k * 0) = 0) ▸ hV) (Real.exp_pos _))
    have hg1_0_le : g1 0 ≤ k * g 0 := by
      have hcs0 : |A 0| ≤ r 0 * ‖y‖ := by
        rw [hA_eq 0, zero_smul, add_zero]
        refine (abs_real_inner_le_norm x y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg y))
        rw [← Real.sqrt_sq (norm_nonneg x)]
        exact Real.sqrt_le_sqrt (by rw [hu_eq 0, zero_smul, add_zero]; linarith [sq_nonneg c])
      refine (le_abs_self _).trans ?_
      dsimp [g1]; rw [abs_mul, abs_mul, abs_of_nonneg hl, abs_div, abs_of_pos (hr_pos 0)]
      calc l * (|Real.sinh (l * r 0)| / r 0) * |A 0|
          ≤ l * (g 0 / r 0) * (r 0 * ‖y‖) := mul_le_mul (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (abs_sinh_le_cosh _) (hr_pos 0).le) hl) hcs0
              (abs_nonneg _) (by positivity)
        _ = k * g 0 := by dsimp [k]; field_simp [(hr_pos 0).ne']
    have hh1_le : h 1 ≤ g 0 * (Real.exp k - k) + g1 0 := by
      have hk_sinh : k ≤ Real.sinh k := by
        simpa using monotoneOn_Ici_zero (f := fun v ↦ Real.sinh v - v)
          (fun v ↦ (Real.hasDerivAt_sinh v).sub (hasDerivAt_id' v))
          (fun v _ ↦ by linarith [Real.one_le_cosh v]) k hk_nonneg
      have hk_div : 1 ≤ Real.sinh k / k := (le_div_iff₀ hk_pos).mpr (by linarith)
      have hprod := mul_nonneg (sub_nonneg.mpr hk_div) (sub_nonneg.mpr hg1_0_le)
      have hexp_k : Real.cosh k + Real.sinh k = Real.exp k := by
        rw [Real.cosh_eq, Real.sinh_eq]; ring
      have hdiff_id : g 0 * (Real.exp k - k) + g1 0 - h 1 =
          (Real.sinh k / k - 1) * (k * g 0 - g1 0) := by
        dsimp [h]; rw [mul_one, ← hexp_k]; field_simp [hk_pos.ne']; ring
      linarith
    have hg1_final := hg1_le_h1.trans hh1_le
    have hg1_eq : g 1 = Real.cosh (l * Real.sqrt (c ^ 2 + ‖x + y‖ ^ 2)) := by
      dsimp [g, r]; rw [hu_eq 1, one_smul]
    have hg0_eq : g 0 = Real.cosh (l * Real.sqrt (c ^ 2 + ‖x‖ ^ 2)) := by
      dsimp [g, r]; rw [hu_eq 0, zero_smul, add_zero]
    have hg10_eq : g1 0 =
        (l * Real.sinh (l * Real.sqrt (c ^ 2 + ‖x‖ ^ 2)) / Real.sqrt (c ^ 2 + ‖x‖ ^ 2)) *
          ⟪x, y⟫_ℝ := by
      dsimp [g1, r, A]; rw [hu_eq 0, zero_smul, add_zero]; ring
    rwa [hg1_eq, hg0_eq, hg10_eq] at hg1_final

private theorem sq_div_le_exp_sub_one {E : Type*} [NormedAddCommGroup E] {v : E} {σ : ℝ}
    (hσ : 0 < σ) : ‖v‖ ^ 2 ≤ σ ^ 2 * Real.exp (-1) * Real.exp (‖v‖ ^ 2 / σ ^ 2) := by
  have h1 : ‖v‖ ^ 2 / σ ^ 2 ≤ Real.exp (-1) * Real.exp (‖v‖ ^ 2 / σ ^ 2) := by
    have h2 := Real.add_one_le_exp (‖v‖ ^ 2 / σ ^ 2 - 1)
    have h3 : Real.exp (‖v‖ ^ 2 / σ ^ 2 - 1) =
        Real.exp (-1) * Real.exp (‖v‖ ^ 2 / σ ^ 2) := by rw [← Real.exp_add]; ring_nf
    linarith
  have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg σ)
  rwa [mul_div_cancel₀ _ (sq_pos_of_pos hσ).ne', ← mul_assoc] at h3

private theorem memLp_two_and_integral_sq_le {Ω E : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (hm : m ≤ mΩ) [NormedAddCommGroup E] {ξ : Ω → E} {σ : ℝ} (hσ : 0 < σ)
    (hξ_meas : StronglyMeasurable[m] ξ)
    (hξ_int : Integrable (fun ω ↦ Real.exp (‖ξ ω‖ ^ 2 / σ ^ 2)) P) :
    MemLp ξ 2 P ∧ Integrable (fun ω ↦ ‖ξ ω‖ ^ 2) P := by
  have hmeas : AEStronglyMeasurable ξ P := (hξ_meas.mono hm).aestronglyMeasurable
  have hsq_int : Integrable (fun ω ↦ ‖ξ ω‖ ^ 2) P :=
    (hξ_int.const_mul (σ ^ 2 * Real.exp (-1))).mono' (hmeas.norm.pow 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact sq_div_le_exp_sub_one hσ)
  exact ⟨(memLp_two_iff_integrable_sq_norm hmeas).mpr hsq_int, hsq_int⟩

/-- **Martingale $L^2$ orthogonality bound:**
$\mathbb{E}[\|\sum_{k=0}^{N-1} \xi_k\|^2] \le \sum_{k=0}^{N-1} \sigma_k^2$. -/
theorem integral_norm_sum_sq_le {Ω E : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} (N : ℕ) {ξ : ℕ → Ω → E} {σ : ℕ → ℝ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (hξ_meas : ∀ k < N, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_cond : ∀ k < N, P[ξ k | ℱ k] =ᵐ[P] 0) (hσ_pos : ∀ k < N, 0 < σ k)
    (hξ_int : ∀ k < N, Integrable (fun ω ↦ Real.exp (‖ξ k ω‖ ^ 2 / (σ k) ^ 2)) P)
    (hξ_sg : ∀ k < N, P[fun ω ↦ Real.exp (‖ξ k ω‖ ^ 2 / (σ k) ^ 2) | ℱ k] ≤ᵐ[P]
      fun _ ↦ Real.exp 1) :
    MemLp (fun ω ↦ ∑ k ∈ Finset.range N, ξ k ω) 2 P ∧
      ∫ ω, ‖∑ k ∈ Finset.range N, ξ k ω‖ ^ 2 ∂P ≤ ∑ k ∈ Finset.range N, (σ k) ^ 2 := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, integral_zero, le_refl, and_true]
    exact MemLp.zero
  | succ N ih =>
    have hih := ih (fun k hk ↦ hξ_meas k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hξ_cond k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hσ_pos k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hξ_int k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hξ_sg k (Nat.lt_succ_of_lt hk))
    have hξN := memLp_two_and_integral_sq_le (ℱ.le (N + 1)) (hσ_pos N (Nat.lt_succ_self N))
      (hξ_meas N (Nat.lt_succ_self N)) (hξ_int N (Nat.lt_succ_self N))
    let S : Ω → E := fun ω ↦ ∑ k ∈ Finset.range N, ξ k ω
    have hS_meas : StronglyMeasurable[ℱ N] S := Finset.stronglyMeasurable_fun_sum _ fun k hk ↦
      (hξ_meas k (Nat.lt_succ_of_lt (Finset.mem_range.mp hk))).mono
        (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
    have hS_sq_int : Integrable (fun ω ↦ ‖S ω‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm hih.1.aestronglyMeasurable).mp hih.1
    have hsum_mem : MemLp (fun ω ↦ ∑ k ∈ Finset.range (N + 1), ξ k ω) 2 P := by
      simp_rw [Finset.sum_range_succ]; exact hih.1.add hξN.1
    obtain ⟨hinner_int, hinner_eq0⟩ := integral_inner_eq_zero_of_memLp (ℱ.le N)
      hS_meas.aestronglyMeasurable hih.1 hξN.1 (hξ_cond N (Nat.lt_succ_self N))
    have hce_le : P[fun ω ↦ ‖ξ N ω‖ ^ 2 | ℱ N] ≤ᵐ[P] fun _ ↦ (σ N) ^ 2 := by
      have hce := condExp_le_add_mul_of_condExp_le (ℱ.le N) hξN.2 (hξ_int N (Nat.lt_succ_self N))
        (by positivity : 0 ≤ (σ N) ^ 2 * Real.exp (-1))
        (fun ω ↦ (sq_div_le_exp_sub_one (hσ_pos N (Nat.lt_succ_self N))).trans_eq
          (by rw [zero_add])) (hξ_sg N (Nat.lt_succ_self N))
      have he1 : Real.exp (-1) * Real.exp 1 = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have halg : 0 + (σ N) ^ 2 * Real.exp (-1) * Real.exp 1 = (σ N) ^ 2 := by
        rw [zero_add, mul_assoc, he1, mul_one]
      exact hce.trans (Filter.Eventually.of_forall fun _ ↦ halg.le)
    have hξN_sq_le : ∫ ω, ‖ξ N ω‖ ^ 2 ∂P ≤ (σ N) ^ 2 := by
      calc ∫ ω, ‖ξ N ω‖ ^ 2 ∂P = ∫ ω, P[fun ω ↦ ‖ξ N ω‖ ^ 2 | ℱ N] ω ∂P :=
            (integral_condExp (ℱ.le N)).symm
        _ ≤ ∫ _ω : Ω, (σ N) ^ 2 ∂P :=
            integral_mono_ae integrable_condExp (integrable_const _) hce_le
        _ = (σ N) ^ 2 := by simp
    have hint_eq : ∫ ω, ‖∑ k ∈ Finset.range (N + 1), ξ k ω‖ ^ 2 ∂P =
        ∫ ω, (‖S ω‖ ^ 2 + 2 * ⟪S ω, ξ N ω⟫_ℝ) + ‖ξ N ω‖ ^ 2 ∂P :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only; rw [Finset.sum_range_succ, norm_add_sq_real])
    have hint1 : Integrable (fun ω ↦ ‖S ω‖ ^ 2 + 2 * ⟪S ω, ξ N ω⟫_ℝ) P :=
      hS_sq_int.add (hinner_int.const_mul 2)
    refine ⟨hsum_mem, ?_⟩
    rw [hint_eq, integral_add hint1 hξN.2, integral_add hS_sq_int (hinner_int.const_mul 2),
      integral_const_mul, hinner_eq0, mul_zero, add_zero, Finset.sum_range_succ]
    exact add_le_add hih.2 hξN_sq_le

private theorem integrable_prod_exp_norm {Ω E : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} (N : ℕ) {ξ : ℕ → Ω → E} {σ : ℕ → ℝ}
    [NormedAddCommGroup E]
    (hξ_meas : ∀ k < N, StronglyMeasurable[ℱ (k + 1)] (ξ k)) (hσ_pos : ∀ k < N, 0 < σ k)
    (hξ_int : ∀ k < N, Integrable (fun ω ↦ Real.exp (‖ξ k ω‖ ^ 2 / (σ k) ^ 2)) P)
    (hξ_sg : ∀ k < N, P[fun ω ↦ Real.exp (‖ξ k ω‖ ^ 2 / (σ k) ^ 2) | ℱ k] ≤ᵐ[P]
      fun _ ↦ Real.exp 1)
    (l : ℝ) : Integrable (fun ω ↦ ∏ k ∈ Finset.range N, Real.exp (l * ‖ξ k ω‖)) P := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hih := ih (fun k hk ↦ hξ_meas k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hσ_pos k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hξ_int k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hξ_sg k (Nat.lt_succ_of_lt hk))
    have hprod_meas : StronglyMeasurable[ℱ N]
        (fun ω ↦ ∏ k ∈ Finset.range N, Real.exp (l * ‖ξ k ω‖)) :=
      Finset.stronglyMeasurable_fun_prod _ fun k hk ↦
        Real.continuous_exp.comp_stronglyMeasurable (((hξ_meas k (Nat.lt_succ_of_lt
          (Finset.mem_range.mp hk))).mono
          (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))).norm.const_mul l)
    have hW_meas : AEMeasurable (fun ω ↦ ‖ξ N ω‖) P :=
      ((hξ_meas N (Nat.lt_succ_self N)).mono (ℱ.le (N + 1))).norm.measurable.aemeasurable
    obtain ⟨hexp_int, hexp_ce⟩ := condExp_exp_mul_le_half_add_half_of_condExp_exp_sq_le
      (ℱ.le N) (hσ_pos N (Nat.lt_succ_self N)) hW_meas (hξ_int N (Nat.lt_succ_self N))
      (hξ_sg N (Nat.lt_succ_self N)) l
    simp_rw [Finset.prod_range_succ]
    exact integrable_mul_of_condExp_le_const (ℱ.le N) hprod_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      hih (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hexp_int hexp_ce

private theorem integral_cosh_sqrt_sum_le {Ω E : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} (N : ℕ) {ξ : ℕ → Ω → E} {σ : ℕ → ℝ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (hξ_meas : ∀ k < N, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_cond : ∀ k < N, P[ξ k | ℱ k] =ᵐ[P] 0) (hσ_pos : ∀ k < N, 0 < σ k)
    (hξ_int : ∀ k < N, Integrable (fun ω ↦ Real.exp (‖ξ k ω‖ ^ 2 / (σ k) ^ 2)) P)
    (hξ_sg : ∀ k < N, P[fun ω ↦ Real.exp (‖ξ k ω‖ ^ 2 / (σ k) ^ 2) | ℱ k] ≤ᵐ[P]
      fun _ ↦ Real.exp 1)
    {l c : ℝ} (hl : 0 ≤ l) (hc : 0 < c) :
    Integrable (fun ω ↦ Real.cosh (l * Real.sqrt (c ^ 2 + ‖∑ k ∈ Finset.range N, ξ k ω‖ ^ 2))) P ∧
      ∫ ω, Real.cosh (l * Real.sqrt (c ^ 2 + ‖∑ k ∈ Finset.range N, ξ k ω‖ ^ 2)) ∂P ≤
        Real.cosh (l * c) * Real.exp (l ^ 2 * ∑ k ∈ Finset.range N, (σ k) ^ 2) := by
  let Φ : ℕ → Ω → ℝ := fun k ω ↦
    Real.cosh (l * Real.sqrt (c ^ 2 + ‖∑ j ∈ Finset.range k, ξ j ω‖ ^ 2))
  have hΦ_cont : Continuous (fun r : ℝ ↦ Real.cosh (l * Real.sqrt (c ^ 2 + r ^ 2))) :=
    Real.continuous_cosh.comp
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))))
  have hΦ_bd_of : ∀ (J : ℕ) (ω : Ω),
      Φ J ω ≤ Real.exp (l * c) * ∏ j ∈ Finset.range J, Real.exp (l * ‖ξ j ω‖) := fun J ω ↦ by
    have hsqrt_le : Real.sqrt (c ^ 2 + ‖∑ j ∈ Finset.range J, ξ j ω‖ ^ 2) ≤
        c + ‖∑ j ∈ Finset.range J, ξ j ω‖ := Real.sqrt_le_iff.mpr
      ⟨by positivity, by nlinarith [norm_nonneg (∑ j ∈ Finset.range J, ξ j ω)]⟩
    have hneg : Real.exp (-(l * Real.sqrt (c ^ 2 + ‖∑ j ∈ Finset.range J, ξ j ω‖ ^ 2))) ≤
        Real.exp (l * Real.sqrt (c ^ 2 + ‖∑ j ∈ Finset.range J, ξ j ω‖ ^ 2)) :=
      Real.exp_le_exp.mpr (by
        have : 0 ≤ l * Real.sqrt (c ^ 2 + ‖∑ j ∈ Finset.range J, ξ j ω‖ ^ 2) := by positivity
        linarith)
    have hcosh0 : Φ J ω ≤
        Real.exp (l * Real.sqrt (c ^ 2 + ‖∑ j ∈ Finset.range J, ξ j ω‖ ^ 2)) := by
      dsimp [Φ]; rw [Real.cosh_eq]; linarith
    calc Φ J ω
        ≤ Real.exp (l * (c + ‖∑ j ∈ Finset.range J, ξ j ω‖)) :=
          hcosh0.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsqrt_le hl))
      _ ≤ Real.exp (l * c + l * ∑ j ∈ Finset.range J, ‖ξ j ω‖) :=
          Real.exp_le_exp.mpr (by nlinarith [norm_sum_le (Finset.range J) (fun j ↦ ξ j ω)])
      _ = Real.exp (l * c) * ∏ j ∈ Finset.range J, Real.exp (l * ‖ξ j ω‖) := by
          rw [Real.exp_add, Finset.mul_sum, Real.exp_sum]
  have hMain : ∀ M ≤ N, Integrable (Φ M) P ∧
      ∫ ω, Φ M ω ∂P ≤ Real.cosh (l * c) * Real.exp (l ^ 2 * ∑ k ∈ Finset.range M, (σ k) ^ 2) := by
    intro M hMN
    induction M with
    | zero =>
      have heq : Φ 0 = fun _ ↦ Real.cosh (l * c) := by
        ext ω; dsimp [Φ]; simp [Real.sqrt_sq hc.le]
      rw [heq]; simp
    | succ M ih =>
      have hih := ih (Nat.le_of_succ_le hMN); have hMN_lt : M < N := hMN
      let S : Ω → E := fun ω ↦ ∑ k ∈ Finset.range M, ξ k ω
      have hS_meas : StronglyMeasurable[ℱ M] S := Finset.stronglyMeasurable_fun_sum _ fun k hk ↦
        (hξ_meas k ((Finset.mem_range.mp hk).trans hMN_lt)).mono
          (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
      have hS1_meas : StronglyMeasurable[ℱ (M + 1)] (fun ω ↦ ∑ j ∈ Finset.range (M + 1), ξ j ω) :=
        Finset.stronglyMeasurable_fun_sum _ fun k hk ↦
          (hξ_meas k ((Finset.mem_range.mp hk).trans_le hMN)).mono
            (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
      have hprod_M1 := integrable_prod_exp_norm (M + 1) (fun k hk ↦ hξ_meas k (hk.trans_le hMN))
        (fun k hk ↦ hσ_pos k (hk.trans_le hMN)) (fun k hk ↦ hξ_int k (hk.trans_le hMN))
        (fun k hk ↦ hξ_sg k (hk.trans_le hMN)) l
      have hΦ1_meas : AEStronglyMeasurable (Φ (M + 1)) P :=
        ((hΦ_cont.comp_stronglyMeasurable hS1_meas.norm).mono
          (ℱ.le (M + 1))).aestronglyMeasurable
      have hΦ1_int : Integrable (Φ (M + 1)) P :=
        (hprod_M1.const_mul (Real.exp (l * c))).mono' hΦ1_meas
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.cosh_pos _).le]; exact hΦ_bd_of (M + 1) ω)
      have hW_meas : AEMeasurable (fun ω ↦ ‖ξ M ω‖) P :=
        ((hξ_meas M hMN_lt).mono (ℱ.le (M + 1))).norm.measurable.aemeasurable
      obtain ⟨hg_int, hg_ce⟩ := condExp_exp_mul_sub_mul_le_of_condExp_exp_sq_le (ℱ.le M)
        (hσ_pos M hMN_lt) hW_meas (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hξ_int M hMN_lt) (hξ_sg M hMN_lt) hl
      have hΦ_meas : AEStronglyMeasurable[ℱ M] (Φ M) P :=
        (hΦ_cont.comp_stronglyMeasurable hS_meas.norm).aestronglyMeasurable
      have hg_nn : ∀ᵐ ω ∂P, 0 ≤ Real.exp (l * ‖ξ M ω‖) - l * ‖ξ M ω‖ :=
        Filter.Eventually.of_forall fun ω ↦ by linarith [Real.add_one_le_exp (l * ‖ξ M ω‖)]
      have hΦ_nn : ∀ᵐ ω ∂P, 0 ≤ Φ M ω := Filter.Eventually.of_forall fun _ ↦ (Real.cosh_pos _).le
      have hprod_le := integral_mul_le_of_condExp_le_const (ℱ.le M) hΦ_meas hΦ_nn hih.1 hg_nn
        hg_int hg_ce
      have hΦg_int := integrable_mul_of_condExp_le_const (ℱ.le M) hΦ_meas hΦ_nn hih.1 hg_nn
        hg_int hg_ce
      let aM : Ω → E := fun ω ↦
        (l * Real.sinh (l * Real.sqrt (c ^ 2 + ‖S ω‖ ^ 2)) / Real.sqrt (c ^ 2 + ‖S ω‖ ^ 2)) • S ω
      have hcoeff_cont : Continuous (fun r : ℝ ↦
          l * Real.sinh (l * Real.sqrt (c ^ 2 + r ^ 2)) / Real.sqrt (c ^ 2 + r ^ 2)) :=
        (continuous_const.mul (Real.continuous_sinh.comp (continuous_const.mul
          (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2)))))).div
          (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2)))
          (fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
      have haM_meas : StronglyMeasurable[ℱ M] aM :=
        (hcoeff_cont.comp_stronglyMeasurable hS_meas.norm).smul hS_meas
      have hprod_M2 := integrable_prod_exp_norm M (fun k hk ↦ hξ_meas k (hk.trans hMN_lt))
        (fun k hk ↦ hσ_pos k (hk.trans hMN_lt)) (fun k hk ↦ hξ_int k (hk.trans hMN_lt))
        (fun k hk ↦ hξ_sg k (hk.trans hMN_lt)) (2 * l)
      have haM_sq_int : Integrable (fun ω ↦ ‖aM ω‖ ^ 2) P :=
        (hprod_M2.const_mul (l ^ 2 * Real.exp (2 * l * c))).mono'
          ((haM_meas.mono (ℱ.le M)).aestronglyMeasurable.norm.pow 2)
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have hr_pos : 0 < Real.sqrt (c ^ 2 + ‖S ω‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
            have hSr : ‖S ω‖ / Real.sqrt (c ^ 2 + ‖S ω‖ ^ 2) ≤ 1 := by
              rw [div_le_one hr_pos, Real.le_sqrt (norm_nonneg _) (by positivity)]
              linarith [sq_nonneg c]
            have haM_le : ‖aM ω‖ ≤ l * Φ M ω := by
              dsimp [aM, Φ, S]
              rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hl,
                abs_of_pos hr_pos]
              calc l * |Real.sinh (l * Real.sqrt (c ^ 2 + ‖S ω‖ ^ 2))| /
                    Real.sqrt (c ^ 2 + ‖S ω‖ ^ 2) * ‖S ω‖
                  = l * |Real.sinh (l * Real.sqrt (c ^ 2 + ‖S ω‖ ^ 2))| *
                      (‖S ω‖ / Real.sqrt (c ^ 2 + ‖S ω‖ ^ 2)) := by ring
                _ ≤ l * Φ M ω * 1 := mul_le_mul
                    (mul_le_mul_of_nonneg_left (abs_sinh_le_cosh _) hl) hSr (by positivity)
                    (by positivity)
                _ = l * Φ M ω := mul_one _
            have hsq1 : ‖aM ω‖ ^ 2 ≤ l ^ 2 * (Φ M ω) ^ 2 := by
              simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) haM_le 2
            have hsq2 : (Φ M ω) ^ 2 ≤
                Real.exp (2 * l * c) * ∏ j ∈ Finset.range M, Real.exp ((2 * l) * ‖ξ j ω‖) := by
              calc (Φ M ω) ^ 2
                  ≤ (Real.exp (l * c) * ∏ j ∈ Finset.range M, Real.exp (l * ‖ξ j ω‖)) ^ 2 :=
                    pow_le_pow_left₀ (Real.cosh_pos _).le (hΦ_bd_of M ω) 2
                _ = Real.exp (2 * l * c) *
                      ∏ j ∈ Finset.range M, Real.exp ((2 * l) * ‖ξ j ω‖) := by
                    rw [mul_pow, ← Finset.prod_pow]; congr 1
                    · rw [sq, ← Real.exp_add]; ring_nf
                    · exact Finset.prod_congr rfl fun j _ ↦ by rw [sq, ← Real.exp_add]; ring_nf
            nlinarith [sq_nonneg l])
      have haM_mem : MemLp aM 2 P :=
        (memLp_two_iff_integrable_sq_norm (haM_meas.mono (ℱ.le M)).aestronglyMeasurable).mpr
          haM_sq_int
      have hξM := memLp_two_and_integral_sq_le (ℱ.le (M + 1)) (hσ_pos M hMN_lt)
        (hξ_meas M hMN_lt) (hξ_int M hMN_lt)
      obtain ⟨hinner_int, hinner_eq0⟩ := integral_inner_eq_zero_of_memLp (ℱ.le M)
        haM_meas.aestronglyMeasurable haM_mem hξM.1 (hξ_cond M hMN_lt)
      have hint_le := integral_mono hΦ1_int (hΦg_int.add hinner_int) (fun ω ↦ by
        have hp := pinelis_cosh_ineq hc hl (S ω) (ξ M ω)
        dsimp [Φ, aM, S] at hp ⊢; rwa [Finset.sum_range_succ, real_inner_smul_left])
      have hadd_int : ∫ ω, (Φ M ω * (Real.exp (l * ‖ξ M ω‖) - l * ‖ξ M ω‖) + ⟪aM ω, ξ M ω⟫_ℝ) ∂P =
          ∫ ω, Φ M ω * (Real.exp (l * ‖ξ M ω‖) - l * ‖ξ M ω‖) ∂P := by
        rw [integral_add hΦg_int hinner_int, hinner_eq0, add_zero]
      refine ⟨hΦ1_int, (hint_le.trans_eq hadd_int).trans ?_⟩
      calc ∫ ω, Φ M ω * (Real.exp (l * ‖ξ M ω‖) - l * ‖ξ M ω‖) ∂P
          ≤ Real.exp (l ^ 2 * (σ M) ^ 2) * ∫ ω, Φ M ω ∂P := hprod_le
        _ ≤ Real.exp (l ^ 2 * (σ M) ^ 2) *
              (Real.cosh (l * c) * Real.exp (l ^ 2 * ∑ k ∈ Finset.range M, (σ k) ^ 2)) :=
            mul_le_mul_of_nonneg_left hih.2 (Real.exp_pos _).le
        _ = Real.cosh (l * c) * Real.exp (l ^ 2 * ∑ k ∈ Finset.range (M + 1), (σ k) ^ 2) := by
            rw [Finset.sum_range_succ, mul_add, Real.exp_add]; ring
  exact hMain N le_rfl

/-- **Hilbert-space exponential-$\cosh$ martingale moment bound.** -/
theorem integral_cosh_norm_sum_le {Ω E : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} (N : ℕ) {ξ : ℕ → Ω → E} {σ : ℕ → ℝ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (hξ_meas : ∀ k < N, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_cond : ∀ k < N, P[ξ k | ℱ k] =ᵐ[P] 0) (hσ_pos : ∀ k < N, 0 < σ k)
    (hξ_int : ∀ k < N, Integrable (fun ω ↦ Real.exp (‖ξ k ω‖ ^ 2 / (σ k) ^ 2)) P)
    (hξ_sg : ∀ k < N, P[fun ω ↦ Real.exp (‖ξ k ω‖ ^ 2 / (σ k) ^ 2) | ℱ k] ≤ᵐ[P]
      fun _ ↦ Real.exp 1)
    {l : ℝ} (hl : 0 ≤ l) :
    Integrable (fun ω ↦ Real.cosh (l * ‖∑ k ∈ Finset.range N, ξ k ω‖)) P ∧
      ∫ ω, Real.cosh (l * ‖∑ k ∈ Finset.range N, ξ k ω‖) ∂P ≤
        Real.exp (l ^ 2 * ∑ k ∈ Finset.range N, (σ k) ^ 2) := by
  have hS_meas : StronglyMeasurable (fun ω ↦ ∑ k ∈ Finset.range N, ξ k ω) :=
    Finset.stronglyMeasurable_fun_sum _ fun k hk ↦
      (hξ_meas k (Finset.mem_range.mp hk)).mono (ℱ.le (k + 1))
  have hpt_le : ∀ {c : ℝ} (ω : Ω), Real.cosh (l * ‖∑ k ∈ Finset.range N, ξ k ω‖) ≤
      Real.cosh (l * Real.sqrt (c ^ 2 + ‖∑ k ∈ Finset.range N, ξ k ω‖ ^ 2)) := fun {c} ω ↦ by
    rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hl (norm_nonneg _)),
      abs_of_nonneg (mul_nonneg hl (Real.sqrt_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ hl
    conv_lhs => rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg c])
  obtain ⟨hΦ_one_int, _⟩ :=
    integral_cosh_sqrt_sum_le N hξ_meas hξ_cond hσ_pos hξ_int hξ_sg hl zero_lt_one
  have hcosh_int : Integrable (fun ω ↦ Real.cosh (l * ‖∑ k ∈ Finset.range N, ξ k ω‖)) P :=
    hΦ_one_int.mono' (Real.continuous_cosh.comp_stronglyMeasurable
      (hS_meas.norm.const_mul l)).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.cosh_pos _).le]; exact hpt_le ω)
  have htend : Tendsto (fun c : ℝ ↦
      Real.cosh (l * c) * Real.exp (l ^ 2 * ∑ k ∈ Finset.range N, (σ k) ^ 2))
      (𝓝[>] 0) (𝓝 (Real.exp (l ^ 2 * ∑ k ∈ Finset.range N, (σ k) ^ 2))) := by
    have hc_tend : Tendsto (fun c : ℝ ↦ Real.cosh (l * c)) (𝓝 0) (𝓝 (Real.cosh (l * 0))) :=
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).tendsto 0
    rw [mul_zero, Real.cosh_zero] at hc_tend
    simpa only [one_mul] using (hc_tend.mono_left nhdsWithin_le_nhds).mul_const
      (Real.exp (l ^ 2 * ∑ k ∈ Finset.range N, (σ k) ^ 2))
  have hfreq : ∀ᶠ c : ℝ in 𝓝[>] 0, ∫ ω, Real.cosh (l * ‖∑ k ∈ Finset.range N, ξ k ω‖) ∂P ≤
      Real.cosh (l * c) * Real.exp (l ^ 2 * ∑ k ∈ Finset.range N, (σ k) ^ 2) :=
    eventually_nhdsWithin_of_forall fun c hc ↦ by
      obtain ⟨hΦ_c_int, hΦ_c_le⟩ :=
        integral_cosh_sqrt_sum_le N hξ_meas hξ_cond hσ_pos hξ_int hξ_sg hl hc
      exact (integral_mono hcosh_int hΦ_c_int (fun ω ↦ hpt_le (c := c) ω)).trans hΦ_c_le
  exact ⟨hcosh_int, ge_of_tendsto htend hfreq⟩

/-- **Scalar exponential martingale MGF bound.** -/
theorem integral_exp_mul_sum_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} (N : ℕ) {ξ : ℕ → Ω → ℝ} {σ : ℕ → ℝ}
    (hξ_meas : ∀ k < N, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_cond : ∀ k < N, P[ξ k | ℱ k] =ᵐ[P] 0) (hσ_pos : ∀ k < N, 0 < σ k)
    (hξ_int : ∀ k < N, Integrable (fun ω ↦ Real.exp ((ξ k ω) ^ 2 / (σ k) ^ 2)) P)
    (hξ_sg : ∀ k < N, P[fun ω ↦ Real.exp ((ξ k ω) ^ 2 / (σ k) ^ 2) | ℱ k] ≤ᵐ[P]
      fun _ ↦ Real.exp 1)
    (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * ∑ k ∈ Finset.range N, ξ k ω)) P ∧
      ∫ ω, Real.exp (t * ∑ k ∈ Finset.range N, ξ k ω) ∂P ≤
        Real.exp (t ^ 2 * ∑ k ∈ Finset.range N, (σ k) ^ 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hih := ih (fun k hk ↦ hξ_meas k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hξ_cond k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hσ_pos k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hξ_int k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hξ_sg k (Nat.lt_succ_of_lt hk))
    let f : Ω → ℝ := fun ω ↦ Real.exp (t * ∑ k ∈ Finset.range N, ξ k ω)
    have hf_meas : StronglyMeasurable[ℱ N] f :=
      Real.continuous_exp.comp_stronglyMeasurable ((Finset.stronglyMeasurable_fun_sum _ fun k hk ↦
        (hξ_meas k (Nat.lt_succ_of_lt (Finset.mem_range.mp hk))).mono
          (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))).const_mul t)
    have hξN_meas : AEMeasurable (ξ N) P :=
      ((hξ_meas N (Nat.lt_succ_self N)).mono (ℱ.le (N + 1))).measurable.aemeasurable
    obtain ⟨hg_int, hg_ce⟩ := condExp_exp_mul_le_of_condExp_exp_sq_le (ℱ.le N)
      (hσ_pos N (Nat.lt_succ_self N)) hξN_meas (hξ_cond N (Nat.lt_succ_self N))
      (hξ_int N (Nat.lt_succ_self N)) (hξ_sg N (Nat.lt_succ_self N)) t
    have hprod_eq : (fun ω ↦ Real.exp (t * ∑ k ∈ Finset.range (N + 1), ξ k ω)) =
        fun ω ↦ f ω * Real.exp (t * ξ N ω) := by
      ext ω; rw [Finset.sum_range_succ, mul_add, Real.exp_add]
    rw [hprod_eq]
    have hf_nn : ∀ᵐ ω ∂P, 0 ≤ f ω := Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le
    have hg_nn : ∀ᵐ ω ∂P, 0 ≤ Real.exp (t * ξ N ω) :=
      Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le
    refine ⟨integrable_mul_of_condExp_le_const (ℱ.le N) hf_meas.aestronglyMeasurable
      hf_nn hih.1 hg_nn hg_int hg_ce, ?_⟩
    have hle := integral_mul_le_of_condExp_le_const (ℱ.le N) hf_meas.aestronglyMeasurable
      hf_nn hih.1 hg_nn hg_int hg_ce
    calc ∫ ω, f ω * Real.exp (t * ξ N ω) ∂P
        ≤ Real.exp (t ^ 2 * (σ N) ^ 2) * ∫ ω, f ω ∂P := hle
      _ ≤ Real.exp (t ^ 2 * (σ N) ^ 2) * Real.exp (t ^ 2 * ∑ k ∈ Finset.range N, (σ k) ^ 2) :=
          mul_le_mul_of_nonneg_left hih.2 (Real.exp_pos _).le
      _ = Real.exp (t ^ 2 * ∑ k ∈ Finset.range (N + 1), (σ k) ^ 2) := by
          rw [Finset.sum_range_succ, mul_add, ← Real.exp_add]; ring_nf

/-- **Gorbunov et al. (2019) martingale concentration inequality** in a real Hilbert space $E$:
for $N \ge 1$ and $b \ge 0$,
$\mathbb{P}(\|\sum_{k=0}^{N-1} \xi_k\| \ge (\sqrt{2} + \sqrt{2} b)\sqrt{\sum \sigma_k^2})
  \le \exp(-b^2/3)$. -/
theorem concentration_lemma {Ω E : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {N : ℕ} (hN : 0 < N)
    {ξ : ℕ → Ω → E} {σ : ℕ → ℝ} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (hξ_meas : ∀ k < N, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_cond : ∀ k < N, P[ξ k | ℱ k] =ᵐ[P] 0) (hσ_pos : ∀ k < N, 0 < σ k)
    (hξ_int : ∀ k < N, Integrable (fun ω ↦ Real.exp (‖ξ k ω‖ ^ 2 / (σ k) ^ 2)) P)
    (hξ_sg : ∀ k < N, P[fun ω ↦ Real.exp (‖ξ k ω‖ ^ 2 / (σ k) ^ 2) | ℱ k] ≤ᵐ[P]
      fun _ ↦ Real.exp 1)
    {b : ℝ} (hb : 0 ≤ b) :
    P.real {ω | (Real.sqrt 2 + Real.sqrt 2 * b) * Real.sqrt (∑ k ∈ Finset.range N, (σ k) ^ 2) ≤
        ‖∑ k ∈ Finset.range N, ξ k ω‖} ≤ Real.exp (-b ^ 2 / 3) := by
  set V : ℝ := ∑ k ∈ Finset.range N, (σ k) ^ 2
  have hV_pos : 0 < V := Finset.sum_pos' (fun k _ ↦ sq_nonneg (σ k))
    ⟨0, Finset.mem_range.mpr hN, sq_pos_of_pos (hσ_pos 0 hN)⟩
  set ε : ℝ := (Real.sqrt 2 + Real.sqrt 2 * b) * Real.sqrt V
  have hε_nn : 0 ≤ ε := by positivity
  have hε_sq : ε ^ 2 = 2 * (1 + b) ^ 2 * V := by
    dsimp [ε]
    have hrt : (Real.sqrt 2 + Real.sqrt 2 * b) ^ 2 = 2 * (1 + b) ^ 2 := by
      have : Real.sqrt 2 + Real.sqrt 2 * b = Real.sqrt 2 * (1 + b) := by ring
      rw [this, mul_pow, Real.sq_sqrt zero_le_two]
    rw [mul_pow, Real.sq_sqrt hV_pos.le, hrt]
  rcases le_total b 1 with hb1 | hb1
  · obtain ⟨hS_mem, hS_sq_le⟩ := integral_norm_sum_sq_le N hξ_meas hξ_cond hσ_pos hξ_int hξ_sg
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun _ ↦
      sq_nonneg _) ((memLp_two_iff_integrable_sq_norm hS_mem.aestronglyMeasurable).mp hS_mem)
      (ε ^ 2)
    have hmono : P.real {ω | ε ≤ ‖∑ k ∈ Finset.range N, ξ k ω‖} ≤
        P.real {ω | ε ^ 2 ≤ ‖∑ k ∈ Finset.range N, ξ k ω‖ ^ 2} :=
      measureReal_mono fun _ hω ↦ pow_le_pow_left₀ hε_nn hω 2
    have hε_sq_pos : 0 < ε ^ 2 := by rw [hε_sq]; positivity
    have hprob_half : P.real {ω | ε ≤ ‖∑ k ∈ Finset.range N, ξ k ω‖} ≤ 1 / 2 :=
      ((le_div_iff₀' hε_sq_pos).mpr ((mul_le_mul_of_nonneg_left hmono hε_sq_pos.le).trans
        (hmarkov.trans hS_sq_le))).trans (by
          rw [hε_sq, div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg b])
    have hexp_cube : Real.exp (1 / 3 : ℝ) ^ 3 ≤ 2 ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num; exact Real.exp_one_lt_d9.le.trans (by norm_num)
    have hexp_le2 : Real.exp (1 / 3 : ℝ) ≤ 2 := by
      by_contra hlt; have : (2 : ℝ) ^ 3 < Real.exp (1 / 3 : ℝ) ^ 3 := by
        gcongr; exact lt_of_not_ge hlt
      linarith
    have hhalf_le : (1 / 2 : ℝ) ≤ Real.exp (-1 / 3) := by
      rw [show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by ring, Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) hexp_le2
    exact hprob_half.trans (hhalf_le.trans (Real.exp_le_exp.mpr (by nlinarith)))
  · set l : ℝ := ε / (2 * V); have hl : 0 ≤ l := by positivity
    obtain ⟨hcosh_int, hcosh_le⟩ :=
      integral_cosh_norm_sum_le N hξ_meas hξ_cond hσ_pos hξ_int hξ_sg hl
    have hS_meas : StronglyMeasurable (fun ω ↦ ∑ k ∈ Finset.range N, ξ k ω) :=
      Finset.stronglyMeasurable_fun_sum _ fun k hk ↦
        (hξ_meas k (Finset.mem_range.mp hk)).mono (ℱ.le (k + 1))
    have hexp_le_2cosh : ∀ ω, Real.exp (l * ‖∑ k ∈ Finset.range N, ξ k ω‖) ≤
        2 * Real.cosh (l * ‖∑ k ∈ Finset.range N, ξ k ω‖) := fun ω ↦ by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-(l * ‖∑ k ∈ Finset.range N, ξ k ω‖))]
    have hexp_int : Integrable (fun ω ↦ Real.exp (l * ‖∑ k ∈ Finset.range N, ξ k ω‖)) P :=
      (hcosh_int.const_mul 2).mono' (Real.continuous_exp.comp_stronglyMeasurable
        (hS_meas.norm.const_mul l)).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hexp_le_2cosh ω)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun _ ↦
      (Real.exp_pos _).le) hexp_int (Real.exp (l * ε))
    have hmono : P.real {ω | ε ≤ ‖∑ k ∈ Finset.range N, ξ k ω‖} ≤
        P.real {ω | Real.exp (l * ε) ≤ Real.exp (l * ‖∑ k ∈ Finset.range N, ξ k ω‖)} :=
      measureReal_mono fun _ hω ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hl)
    have hexp_int_le : ∫ ω, Real.exp (l * ‖∑ k ∈ Finset.range N, ξ k ω‖) ∂P ≤
        2 * Real.exp (l ^ 2 * V) :=
      (integral_mono hexp_int (hcosh_int.const_mul 2) hexp_le_2cosh).trans_eq
        (integral_const_mul _ _) |>.trans (mul_le_mul_of_nonneg_left hcosh_le zero_le_two)
    have hprob_2exp : P.real {ω | ε ≤ ‖∑ k ∈ Finset.range N, ξ k ω‖} ≤
        2 * Real.exp (-(1 + b) ^ 2 / 2) := by
      have h2 := (le_div_iff₀' (Real.exp_pos (l * ε))).mpr
        ((mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le).trans
          (hmarkov.trans hexp_int_le))
      have halg : l ^ 2 * V - l * ε = -(1 + b) ^ 2 / 2 := by
        dsimp [l]
        have h1' : (ε / (2 * V)) ^ 2 * V - ε / (2 * V) * ε = -(ε ^ 2) / (4 * V) := by
          field_simp [hV_pos.ne']; ring
        rw [h1', hε_sq]; field_simp [hV_pos.ne']; ring
      rwa [mul_div_assoc, ← Real.exp_sub, halg] at h2
    have h2_le : (2 : ℝ) ≤ Real.exp ((1 + b) ^ 2 / 2 - b ^ 2 / 3) :=
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
        (Real.exp_le_exp.mpr (by nlinarith))
    have hmul := mul_le_mul_of_nonneg_right h2_le (Real.exp_pos (-(1 + b) ^ 2 / 2)).le
    have hexp_sum : Real.exp ((1 + b) ^ 2 / 2 - b ^ 2 / 3) * Real.exp (-(1 + b) ^ 2 / 2) =
        Real.exp (-b ^ 2 / 3) := by rw [← Real.exp_add]; congr 1; ring
    linarith

/-- **Real specialization of Gorbunov et al. (2019) martingale concentration inequality.** -/
theorem concentration_lemma_real {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {N : ℕ} (hN : 0 < N)
    {ξ : ℕ → Ω → ℝ} {σ : ℕ → ℝ} (hξ_meas : ∀ k < N, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_cond : ∀ k < N, P[ξ k | ℱ k] =ᵐ[P] 0) (hσ_pos : ∀ k < N, 0 < σ k)
    (hξ_int : ∀ k < N, Integrable (fun ω ↦ Real.exp ((ξ k ω) ^ 2 / (σ k) ^ 2)) P)
    (hξ_sg : ∀ k < N, P[fun ω ↦ Real.exp ((ξ k ω) ^ 2 / (σ k) ^ 2) | ℱ k] ≤ᵐ[P]
      fun _ ↦ Real.exp 1)
    {b : ℝ} (hb : 0 ≤ b) :
    P.real {ω | (Real.sqrt 2 + Real.sqrt 2 * b) * Real.sqrt (∑ k ∈ Finset.range N, (σ k) ^ 2) ≤
        |∑ k ∈ Finset.range N, ξ k ω|} ≤ Real.exp (-b ^ 2 / 3) := by
  have hξ_int' : ∀ k < N, Integrable (fun ω ↦ Real.exp (‖ξ k ω‖ ^ 2 / (σ k) ^ 2)) P := by
    simpa only [Real.norm_eq_abs, sq_abs] using hξ_int
  have hξ_sg' : ∀ k < N, P[fun ω ↦ Real.exp (‖ξ k ω‖ ^ 2 / (σ k) ^ 2) | ℱ k] ≤ᵐ[P]
      fun _ ↦ Real.exp 1 := by
    simpa only [Real.norm_eq_abs, sq_abs] using hξ_sg
  simpa only [Real.norm_eq_abs] using
    concentration_lemma (E := ℝ) hN hξ_meas hξ_cond hσ_pos hξ_int' hξ_sg' hb

end GorbunovConcentration

end Papers.arxiv_2505_06053
