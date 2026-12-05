module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R.S. Khasyanov, "Area functional and
   majorant series estimates in the class of bounded functions in the disk", arXiv:2503.16313,
   https://arxiv.org/abs/2503.16313, DOI: https://doi.org/10.1016/j.jmaa.2024.129049. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_16313.HadamardMajorization
public import Papers.arxiv_2503_16313.DerivativeEquation

/-!
# Classical Bohr Evaluations and Derivative Bohr Bounds (`arXiv:2503.16313`)

Formalizes the classical Bohr--Bombieri evaluations and Section 4B derivative Bohr radius
estimates from R. S. Khasyanov, *Area functional and majorant series estimates in the class of
bounded functions in the disk* (`arXiv:2503.16313v1`):

- Shared derivative-majorant and binomial convolution-kernel infrastructure
  (`derivKernel`, `differentiableOn_derivKernel`, `taylorCoeffZero_derivKernel`,
  `isAnalyticOrderOnDisc_derivKernel`, `derivKernel_ofReal_re`, `weightRatioInf_choose`,
  `hasSum_iteratedDeriv_majorantFun`, `summable_choose_norm_taylorCoeffZero_mul_pow`,
  `norm_iteratedDeriv_majorantFun_ofReal_eq`, `norm_deriv_majorantFun_ofReal_eq`,
  `mono_norm_iteratedDeriv_majorantFun_ofReal`, `mono_norm_deriv_majorantFun_ofReal`,
  `hasSum_choose_add_mul_pow`, `deriv_norm_le_one_div_one_sub_sq_mul`).
- E. Bombieri (1962) `R_{id₁} = 1 / √2` (`bohrRadius_id_one_eq`, `main.tex:561`).
- E. Bombieri and D. Ricci (1962) `m_{id₀}(r) = (3 - √(8(1 - r²))) / r` for
  `r ∈ [1 / 3, 1 / √2]` (`bohrBombieriFun_id_zero_eq`, `main.tex:571-572`).
- Classical bounds on `R_{id₁ → ∂}(a)` (`derivBohrLowerBound_le_bohrRadiusInit`,
  `bohrRadiusInit_le_derivBohrUpperBound`, `bohrRadiusInit_id_one_deriv_zero_le_half`,
  `bohrRadiusInit_id_one_deriv_one_eq`, `not_bohrRadiusInit_deriv_eq_upperBound_at_one`,
  `main.tex:697-701, 717`).
- G. Goluzin (1945) `R_{id₁ → ∂} = 1 - √(2 / 3)` (`bohrRadius_id_one_deriv_eq`) together with the
  literal `id₀` subscript-omission disproof (`bohrRadius_id_zero_deriv_eq_zero`,
  `not_bohrRadius_id_zero_deriv_eq`, `main.tex:695`).
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2503_16313

/-! ### 1. Binomial Convolution Kernels and Majorant-Derivative Realizations -/

section MajorantDerivatives

/-- Hadamard convolution kernel `w ↦ w ^ m / (1 - w) ^ (m + 1)` realizing `∂^m / m!`. -/
noncomputable def derivKernel (m : ℕ) (w : ℂ) : ℂ := w ^ m / (1 - w) ^ (m + 1)

theorem derivKernel_def (m : ℕ) :
    derivKernel m = fun w : ℂ ↦ w ^ m / (1 - w) ^ (m + 1) := by funext w; rw [derivKernel]

@[simp, grind =]
theorem derivKernel_apply (m : ℕ) (w : ℂ) :
    derivKernel m w = w ^ m / (1 - w) ^ (m + 1) := by rw [derivKernel]

private lemma ascPochhammer_div_factorial_eq_choose (m k : ℕ) :
    (ascPochhammer ℝ k).eval ((m + 1 : ℕ) : ℝ) / (k.factorial : ℝ) =
      ((Nat.choose (m + k) m : ℕ) : ℝ) := by
  have hpoch : (ascPochhammer ℝ k).eval ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) =
      ((m + k).factorial : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, mul_right_comm, ih, show m + (k + 1) = m + k + 1 by omega,
        Nat.factorial_succ (m + k)]
      push_cast; ring
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m k)
  rw [show m + k - m = k by omega] at hch
  have hch_r : ((Nat.choose (m + k) m : ℕ) : ℝ) * (m.factorial : ℝ) * (k.factorial : ℝ) =
      ((m + k).factorial : ℝ) := by exact_mod_cast hch
  rw [div_eq_iff hk_ne]; exact mul_right_cancel₀ hm_ne (by linarith)

theorem differentiableOn_derivKernel (m : ℕ) :
    DifferentiableOn ℂ (derivKernel m) (Metric.ball (0 : ℂ) 1) := by
  rw [derivKernel_def]
  refine (differentiableOn_id.pow m).div ((differentiableOn_const 1 |>.sub
    differentiableOn_id).pow (m + 1)) fun w hw heq ↦ ?_
  rw [mem_ball_zero_iff] at hw
  have h0 : 1 - w = 0 := eq_zero_of_pow_eq_zero heq
  linarith [congrArg norm (sub_eq_zero.mp h0), norm_one (α := ℂ)]

theorem taylorCoeffZero_derivKernel (m n : ℕ) :
    taylorCoeffZero (derivKernel m) n = if m ≤ n then (Nat.choose n m : ℂ) else 0 := by
  refine taylorCoeffZero_eq_of_hasSum_on_ball (f := derivKernel m)
    (a := fun k : ℕ ↦ if m ≤ k then (Nat.choose k m : ℂ) else 0) (fun w hw ↦ ?_) n
  have hpow : (1 - w) ^ (-(((m + 1 : ℕ) : ℝ) : ℂ)) = ((1 - w) ^ (m + 1))⁻¹ := by
    rw [cpow_neg, ofReal_natCast, cpow_natCast]
  have hmul := (hasSum_one_sub_cpow_neg ((m + 1 : ℕ) : ℝ) hw).mul_left (w ^ m)
  rw [hpow, show w ^ m * ((1 - w) ^ (m + 1))⁻¹ = derivKernel m w by
    rw [derivKernel_apply, div_eq_mul_inv]] at hmul
  rw [← hasSum_nat_add_iff' m, Finset.sum_eq_zero fun k hk ↦ by
    simp [show ¬ m ≤ k from (Finset.mem_range.mp hk).not_ge], sub_zero]
  refine hmul.congr_fun fun k ↦ ?_
  have hch := ascPochhammer_div_factorial_eq_choose m k
  rw [show m + k = k + m by omega] at hch
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_left m k) h, pow_add]
  rw [show (((ascPochhammer ℝ k).eval ((m + 1 : ℕ) : ℝ) / (k.factorial : ℝ) : ℝ) : ℂ) =
    ((Nat.choose (k + m) m : ℕ) : ℂ) by exact_mod_cast hch]
  ring

theorem isAnalyticOrderOnDisc_derivKernel (m : ℕ) :
    IsAnalyticOrderOnDisc m 1 (derivKernel m) :=
  isAnalyticOrderOnDisc_iff.mpr ⟨differentiableOn_derivKernel m, fun k hk ↦ by
    rw [taylorCoeffZero_derivKernel, ite_eq_right_iff.mpr (by omega)]⟩

theorem derivKernel_ofReal_re (m : ℕ) {u : ℝ} :
    (derivKernel m (u : ℂ)).re = u ^ m / (1 - u) ^ (m + 1) := by
  have heq : derivKernel m (u : ℂ) = ((u ^ m / (1 - u) ^ (m + 1) : ℝ) : ℂ) := by
    rw [derivKernel_apply]; push_cast; rfl
  rw [heq, ofReal_re]

theorem weightRatioInf_choose (m : ℕ) :
    weightRatioInf (fun n : ℕ ↦ (Nat.choose n m : ℝ)) (m + 1) = 2 / ((m : ℝ) + 2) := by
  have hmono : MonotoneOn (fun n : ℕ ↦ (Nat.choose n m : ℝ) / (Nat.choose (n + 1) m : ℝ))
      (Set.Ici (m + 1)) := by
    intro a ha b hb hab
    have ha1 : m + 1 ≤ a := Set.mem_Ici.mp ha
    have hb1 : m + 1 ≤ b := Set.mem_Ici.mp hb
    have hEq : ∀ n, m + 1 ≤ n →
        (Nat.choose n m : ℝ) / (Nat.choose (n + 1) m : ℝ) = 1 - (m : ℝ) / ((n : ℝ) + 1) := by
      intro n hn
      have hA := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ n)
      have hB := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ n + 1)
      have hsub : (n + 1 - m).factorial = (n + 1 - m) * (n - m).factorial := by
        rw [show n + 1 - m = (n - m) + 1 by omega, Nat.factorial_succ]
      have hn1 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
      have hfac : ((n + 1 - m) * Nat.choose (n + 1) m) * m.factorial * (n - m).factorial =
          ((n + 1) * Nat.choose n m) * m.factorial * (n - m).factorial := by
        calc ((n + 1 - m) * Nat.choose (n + 1) m) * m.factorial * (n - m).factorial
            = (Nat.choose (n + 1) m * m.factorial) * ((n + 1 - m) * (n - m).factorial) := by ring
          _ = (Nat.choose (n + 1) m * m.factorial) * (n + 1 - m).factorial := by rw [← hsub]
          _ = (n + 1).factorial := hB
          _ = (n + 1) * n.factorial := hn1
          _ = (n + 1) * (Nat.choose n m * m.factorial * (n - m).factorial) := by rw [← hA]
          _ = ((n + 1) * Nat.choose n m) * m.factorial * (n - m).factorial := by ring
      have hch1 : ((n + 1 - m) * Nat.choose (n + 1) m) * m.factorial =
          ((n + 1) * Nat.choose n m) * m.factorial :=
        Nat.mul_right_cancel (Nat.factorial_pos (n - m)) hfac
      have hch : (n + 1 - m) * Nat.choose (n + 1) m = (n + 1) * Nat.choose n m :=
        Nat.mul_right_cancel (Nat.factorial_pos m) hch1
      have hpos : (0 : ℝ) < Nat.choose (n + 1) m := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hcast : ((n + 1 - m : ℕ) : ℝ) * (Nat.choose (n + 1) m : ℝ) =
          ((n : ℝ) + 1) * (Nat.choose n m : ℝ) := by exact_mod_cast hch
      have hsub_r : ((n + 1 - m : ℕ) : ℝ) = (n : ℝ) + 1 - (m : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hsub_r] at hcast
      rw [div_eq_iff hpos.ne', show (1 - (m : ℝ) / ((n : ℝ) + 1)) * (Nat.choose (n + 1) m : ℝ) =
        ((n + 1 - m) * (Nat.choose (n + 1) m : ℝ)) / ((n : ℝ) + 1) by field_simp [hn1_pos.ne']]
      rw [eq_div_iff hn1_pos.ne']; linarith
    dsimp only
    rw [hEq a ha1, hEq b hb1]
    have hle : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hab
    gcongr
  rw [weightRatioInf_eq_div_of_monotoneOn hmono]
  have h1 : Nat.choose (m + 1) m = m + 1 := Nat.choose_succ_self_right m
  have h2 : Nat.choose (m + 2) m = (m + 2) * (m + 1) / 2 := by
    rw [← Nat.choose_symm (by omega : m ≤ m + 2), show m + 2 - m = 2 by omega,
      Nat.choose_two_right, show m + 2 - 1 = m + 1 by omega]
  have h2_real : (Nat.choose (m + 2) m : ℝ) = ((m : ℝ) + 2) * ((m : ℝ) + 1) / 2 := by
    have hdvd : 2 ∣ (m + 2) * (m + 1) := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
      · exact ⟨(2 * k + 3) * (k + 1), by ring⟩
    rw [h2, Nat.cast_div hdvd (by norm_num)]; push_cast; ring
  rw [h1, h2_real]; push_cast; field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]

theorem hasSum_iteratedDeriv_majorantFun (m : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((m.factorial : ℂ) * (Nat.choose (n + m) m : ℂ) *
        (‖taylorCoeffZero f (n + m)‖ : ℂ)) * z ^ n)
      (iteratedDeriv m (majorantFun f) z) := by
  have hm_diff := differentiableOn_majorantFun one_pos hf
  have hd_diff : DifferentiableOn ℂ (iteratedDeriv m (majorantFun f)) (Metric.ball (0 : ℂ) 1) := by
    have key : ∀ (n : ℕ) (g : ℂ → ℂ), DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) →
        DifferentiableOn ℂ (iteratedDeriv n g) (Metric.ball (0 : ℂ) 1) := by
      intro n
      induction n with
      | zero => intro g hg; simpa using hg
      | succ n ih => intro g hg; rw [iteratedDeriv_succ']; exact ih _ (hg.deriv isOpen_ball)
    exact key m (majorantFun f) hm_diff
  refine (hasSum_taylorCoeffZero_mul_pow hd_diff hz).congr_fun fun k ↦ ?_
  have hid : iteratedDeriv k (iteratedDeriv m (majorantFun f)) 0 =
      iteratedDeriv (k + m) (majorantFun f) 0 := by
    simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]
  have hfac : ((k + m).factorial : ℂ) =
      (m.factorial : ℂ) * (k.factorial : ℂ) * (Nat.choose (k + m) m : ℂ) := by
    have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m k)
    rw [show k + m - m = k by omega] at hc
    have hcr : ((Nat.choose (k + m) m : ℕ) : ℂ) * (m.factorial : ℂ) * (k.factorial : ℂ) =
        ((k + m).factorial : ℂ) := by exact_mod_cast hc
    linear_combination -hcr
  have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hf_fac : ((k + m).factorial : ℂ) * taylorCoeffZero (majorantFun f) (k + m) =
      iteratedDeriv (k + m) (majorantFun f) 0 := by
    rw [taylorCoeffZero_def,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + m)))]
  rw [taylorCoeffZero_def (iteratedDeriv m (majorantFun f)) k, hid, ← hf_fac, hfac,
    taylorCoeffZero_majorantFun one_pos hf (k + m)]
  congr 1; field_simp [hk_ne]

theorem summable_choose_norm_taylorCoeffZero_mul_pow (m : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ (m.factorial : ℝ) * (Nat.choose (n + m) m : ℝ) *
      ‖taylorCoeffZero f (n + m)‖ * r ^ n) := by
  have hmem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr0]; exact hr1
  refine (hasSum_iteratedDeriv_majorantFun m hf hmem).summable.norm.congr fun n ↦ ?_
  rw [← ofReal_natCast (m.factorial), ← ofReal_natCast (Nat.choose (n + m) m),
    ← ofReal_pow, ← ofReal_mul, ← ofReal_mul, ← ofReal_mul, norm_real, Real.norm_of_nonneg
      (by positivity)]

theorem norm_iteratedDeriv_majorantFun_ofReal_eq (m : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖iteratedDeriv m (majorantFun f) (r : ℂ)‖ =
      ∑' n : ℕ, (m.factorial : ℝ) * (Nat.choose (n + m) m : ℝ) *
        ‖taylorCoeffZero f (n + m)‖ * r ^ n := by
  have hmem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr0]; exact hr1
  have hs_real : HasSum (fun n : ℕ ↦ (m.factorial : ℝ) * (Nat.choose (n + m) m : ℝ) *
      ‖taylorCoeffZero f (n + m)‖ * r ^ n)
      (∑' n : ℕ, (m.factorial : ℝ) * (Nat.choose (n + m) m : ℝ) *
        ‖taylorCoeffZero f (n + m)‖ * r ^ n) :=
    (summable_choose_norm_taylorCoeffZero_mul_pow m hf hr0 hr1).hasSum
  have hs_complex : HasSum (fun n : ℕ ↦ (((m.factorial : ℝ) * (Nat.choose (n + m) m : ℝ) *
      ‖taylorCoeffZero f (n + m)‖ * r ^ n : ℝ) : ℂ))
      (iteratedDeriv m (majorantFun f) (r : ℂ)) :=
    (hasSum_iteratedDeriv_majorantFun m hf hmem).congr_fun fun n ↦ by push_cast; rfl
  rw [hs_complex.unique (Complex.hasSum_ofReal.mpr hs_real), norm_real,
    Real.norm_of_nonneg (tsum_nonneg fun _ ↦ by positivity)]

theorem norm_deriv_majorantFun_ofReal_eq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖deriv (majorantFun f) (r : ℂ)‖ =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ * r ^ n := by
  simpa [Nat.choose_one_right] using norm_iteratedDeriv_majorantFun_ofReal_eq 1 hf hr0 hr1

theorem mono_norm_iteratedDeriv_majorantFun_ofReal (m : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hr : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    ‖iteratedDeriv m (majorantFun f) (r₁ : ℂ)‖ ≤
      ‖iteratedDeriv m (majorantFun f) (r₂ : ℂ)‖ := by
  rw [norm_iteratedDeriv_majorantFun_ofReal_eq m hf hr₁ (hr.trans_lt hr₂),
    norm_iteratedDeriv_majorantFun_ofReal_eq m hf (hr₁.trans hr) hr₂]
  exact (summable_choose_norm_taylorCoeffZero_mul_pow m hf hr₁ (hr.trans_lt hr₂)).tsum_le_tsum
    (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁ hr n) (by positivity))
    (summable_choose_norm_taylorCoeffZero_mul_pow m hf (hr₁.trans hr) hr₂)

theorem mono_norm_deriv_majorantFun_ofReal {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hr : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    ‖deriv (majorantFun f) (r₁ : ℂ)‖ ≤ ‖deriv (majorantFun f) (r₂ : ℂ)‖ := by
  simpa only [iteratedDeriv_one] using mono_norm_iteratedDeriv_majorantFun_ofReal 1 hf hr₁ hr hr₂

/-- Real binomial series `∑' k, Nat.choose (k + m) m * x ^ k = 1 / (1 - x) ^ (m + 1)` for
`0 ≤ x < 1`. -/
theorem hasSum_choose_add_mul_pow (m : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun k : ℕ ↦ (Nat.choose (k + m) m : ℝ) * x ^ k) (1 / (1 - x) ^ (m + 1)) := by
  have hx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hx0]; exact hx1
  have hre := Complex.reCLM.hasSum (hasSum_one_sub_cpow_neg ((m + 1 : ℕ) : ℝ) hx_ball)
  have hpow : Complex.reCLM ((1 - (x : ℂ)) ^ (-(((m + 1 : ℕ) : ℝ) : ℂ))) =
      1 / (1 - x) ^ (m + 1) := by
    rw [cpow_neg, ofReal_natCast, cpow_natCast]
    have hc : ((1 - (x : ℂ)) ^ (m + 1))⁻¹ = ((1 / (1 - x) ^ (m + 1) : ℝ) : ℂ) := by
      push_cast; rw [one_div]
    rw [hc, Complex.reCLM_apply, ofReal_re]
  rw [hpow] at hre
  refine hre.congr_fun fun n ↦ ?_
  have hch := ascPochhammer_div_factorial_eq_choose m n
  rw [show m + n = n + m by omega] at hch
  rw [Complex.reCLM_apply, ← ofReal_pow, ← ofReal_mul, ofReal_re, hch]

private lemma hasSum_add_one_mul_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * x ^ n) (1 / (1 - x) ^ 2) := by
  simpa [Nat.choose_one_right] using hasSum_choose_add_mul_pow 1 hx0 hx1

theorem deriv_norm_le_one_div_one_sub_sq_mul {f : ℂ → ℂ}
    (hf : IsAnalyticOrderOnDisc 1 1 f) (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖deriv (majorantFun f) (r : ℂ)‖ ≤
      ‖taylorCoeffZero f 1‖ + (1 / (1 - r) ^ 2 - 1) * (1 - ‖taylorCoeffZero f 1‖ ^ 2) := by
  obtain ⟨hg_diff, hg_coeff, hg_le⟩ := shiftOp_neg_self_isAnalyticOnDisc_and_norm_le hf hb
  let g := shiftOp 1 (-((1 : ℕ) : ℤ)) f
  have hmaps : Set.MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) :=
    fun z hz ↦ mem_closedBall_zero_iff.mpr (hg_le z hz)
  have hgn : ∀ k : ℕ, 1 ≤ k → ‖taylorCoeffZero g k‖ ≤ 1 - ‖taylorCoeffZero f 1‖ ^ 2 := by
    intro k hk
    have hg0 : ‖taylorCoeffZero g 0‖ = ‖taylorCoeffZero f 1‖ := by
      dsimp only [g]; rw [hg_coeff 0, zero_add]
    rw [← hg0, taylorCoeffZero_zero g]
    exact norm_taylorCoeffZero_le_one_sub_norm_sq hg_diff hmaps hk
  have hderiv_geom := hasSum_add_one_mul_pow hr0 hr1
  have htail : HasSum (fun k : ℕ ↦ (((k + 2 : ℕ) : ℝ) * r ^ (k + 1)))
      (1 / (1 - r) ^ 2 - 1) := by
    have hs := (hasSum_nat_add_iff' 1).mpr hderiv_geom
    simpa only [Finset.sum_range_one, Nat.zero_add, Nat.cast_one, pow_zero, mul_one] using hs
  have hsum_f : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ *
      r ^ n) := by
    simpa [Nat.choose_one_right] using
      summable_choose_norm_taylorCoeffZero_mul_pow 1 hf.differentiableOn hr0 hr1
  rw [norm_deriv_majorantFun_ofReal_eq hf.differentiableOn hr0 hr1, hsum_f.tsum_eq_zero_add,
    Nat.zero_add, Nat.cast_one, one_mul, pow_zero, mul_one, add_le_add_iff_left,
    ← (htail.mul_right (1 - ‖taylorCoeffZero f 1‖ ^ 2)).tsum_eq]
  refine ((summable_nat_add_iff 1).mpr hsum_f).tsum_le_tsum (fun k ↦ ?_)
    (htail.mul_right _).summable
  have hc_k : ‖taylorCoeffZero f (k + 2)‖ ≤ 1 - ‖taylorCoeffZero f 1‖ ^ 2 := by
    rw [show k + 2 = k + 1 + 1 by omega, ← hg_coeff (k + 1)]
    exact hgn (k + 1) (Nat.succ_pos k)
  calc ((k + 1 + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (k + 1 + 1)‖ * r ^ (k + 1)
      ≤ ((k + 2 : ℕ) : ℝ) * (1 - ‖taylorCoeffZero f 1‖ ^ 2) * r ^ (k + 1) := by
        rw [show k + 1 + 1 = k + 2 by omega]; gcongr
    _ = ((k + 2 : ℕ) : ℝ) * r ^ (k + 1) * (1 - ‖taylorCoeffZero f 1‖ ^ 2) := by ring

end MajorantDerivatives

/-! ### 2. Classical Evaluations: Bombieri `R_{id₁}` and Bombieri--Ricci `m_{id₀}(r)` -/

section BombieriClassical

private lemma norm_taylorCoeffZero_sq_sum_le_of_isAnalyticOrderOnDisc_one {f : ℂ → ℂ}
    (hf : IsAnalyticOrderOnDisc 1 1 f) (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) :
    Summable (fun k : ℕ ↦ ‖taylorCoeffZero f (k + 1)‖ ^ 2) ∧
      (∑' k : ℕ, ‖taylorCoeffZero f (k + 1)‖ ^ 2) ≤ 1 := by
  obtain ⟨hg_diff, hg_coeff, hg_le⟩ := shiftOp_neg_self_isAnalyticOnDisc_and_norm_le hf hb
  have hsum := (summable_norm_taylorCoeffZero_sq_of_norm_le hg_diff hg_le).congr fun k ↦ by
    rw [hg_coeff k]
  have htsum := tsum_norm_taylorCoeffZero_sq_le_of_norm_le hg_diff hg_le
  refine ⟨hsum, ?_⟩
  calc (∑' k : ℕ, ‖taylorCoeffZero f (k + 1)‖ ^ 2)
      = ∑' k : ℕ, ‖taylorCoeffZero (shiftOp 1 (-(1 : ℤ)) f) k‖ ^ 2 :=
        tsum_congr fun k ↦ by rw [show (-(1 : ℤ)) = -((1 : ℕ) : ℤ) from rfl, hg_coeff k]
    _ ≤ 1 := by simpa using htsum

private lemma majorantSeries_le_two_mul_sq_of_order_one {f : ℂ → ℂ}
    (hf : IsAnalyticOrderOnDisc 1 1 f) (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    majorantSeries r f ≤ r / Real.sqrt (1 - r ^ 2) := by
  have hr2 : r ^ 2 < 1 := by nlinarith
  have hsum_geom := hasSum_geometric_of_lt_one (r := r ^ 2) (sq_nonneg r) hr2
  have hsum_v : HasSum (fun k : ℕ ↦ (r ^ (k + 1)) ^ 2) (r ^ 2 / (1 - r ^ 2)) := by
    have hmul := hsum_geom.mul_left (r ^ 2)
    rw [show r ^ 2 * (1 - r ^ 2)⁻¹ = r ^ 2 / (1 - r ^ 2) by ring] at hmul
    refine hmul.congr_fun fun k ↦ ?_
    ring
  obtain ⟨hsum_u, hle_u⟩ := norm_taylorCoeffZero_sq_sum_le_of_isAnalyticOrderOnDisc_one hf hb
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, ‖taylorCoeffZero f (k + 1)‖ * r ^ (k + 1) ≤
      Real.sqrt (r ^ 2 / (1 - r ^ 2)) := fun N ↦ by
    refine Real.le_sqrt_of_sq_le <| (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun k ↦ ‖taylorCoeffZero f (k + 1)‖) (fun k ↦ r ^ (k + 1))).trans ?_
    calc (∑ k ∈ Finset.range N, ‖taylorCoeffZero f (k + 1)‖ ^ 2) *
          ∑ k ∈ Finset.range N, (r ^ (k + 1)) ^ 2
        ≤ (∑' k : ℕ, ‖taylorCoeffZero f (k + 1)‖ ^ 2) *
            ∑' k : ℕ, (r ^ (k + 1)) ^ 2 :=
          mul_le_mul (hsum_u.sum_le_tsum _ fun _ _ ↦ sq_nonneg _)
            (hsum_v.summable.sum_le_tsum _ fun _ _ ↦ sq_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _)
      _ ≤ 1 * (r ^ 2 / (1 - r ^ 2)) :=
          mul_le_mul hle_u hsum_v.tsum_eq.le (tsum_nonneg fun _ ↦ sq_nonneg _) zero_le_one
      _ = r ^ 2 / (1 - r ^ 2) := one_mul _
  have hsum_maj := summable_norm_taylorCoeffZero_mul_pow_of_nonneg hf.differentiableOn hr0 hr1
  rw [majorantSeries_def, hsum_maj.tsum_eq_zero_add, hf.taylorCoeffZero_eq_zero zero_lt_one,
    norm_zero, zero_mul, zero_add]
  have hcs : (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ * r ^ (n + 1)) ≤
      Real.sqrt (r ^ 2 / (1 - r ^ 2)) :=
    ((summable_nat_add_iff 1).mpr hsum_maj).tsum_le_of_sum_range_le hpart
  have hsq : Real.sqrt (r ^ 2 / (1 - r ^ 2)) = r / Real.sqrt (1 - r ^ 2) := by
    rw [Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr0]
  exact hcs.trans_eq hsq

/-- **Bombieri (1962), `main.tex:561`**: `bohrRadius id id 1 1 1 = 1 / Real.sqrt 2`. -/
theorem bohrRadius_id_one_eq : bohrRadius id id 1 1 1 = 1 / Real.sqrt 2 := by
  rw [bohrRadius_def]
  have hrt_pos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  have hrt_sq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hrt_lt1 : 1 / Real.sqrt 2 < 1 := by
    rw [← sq_lt_sq₀ hrt_pos.le zero_le_one, hrt_sq]; norm_num
  set S : Set ℝ := { R : ℝ | R ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ r ∈ Set.Icc (0 : ℝ) R, ∀ f : ℂ → ℂ,
    IsAnalyticOrderOnDisc 1 1 f → (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) →
    ‖majorantFun f (r : ℂ)‖ ≤ 1 }
  have hmem : 1 / Real.sqrt 2 ∈ S := by
    refine ⟨⟨hrt_pos.le, hrt_lt1⟩, fun r hr f hf hb ↦ ?_⟩
    have hr1 : r < 1 := hr.2.trans_lt hrt_lt1
    have hle := majorantSeries_le_two_mul_sq_of_order_one hf hb hr.1 hr1
    rw [norm_majorantFun_ofReal_eq f hr.1]
    refine hle.trans ?_
    have hr2 : r ^ 2 ≤ 1 / 2 := by
      calc r ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := pow_le_pow_left₀ hr.1 hr.2 2
        _ = 1 / 2 := hrt_sq
    have hden_pos : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    rw [div_le_one hden_pos, ← sq_le_sq₀ hr.1 hden_pos.le, Real.sq_sqrt (by nlinarith)]
    linarith
  have hub : ∀ R ∈ S, R ≤ 1 / Real.sqrt 2 := fun R ⟨⟨hR0, hR1⟩, hcond⟩ ↦ by
    by_contra hgt; push Not at hgt
    obtain ⟨f, hf, hbdd, hsup, hfm, hfn⟩ :=
      exists_isAnalyticOrderOnDisc_extremal_moebius 1 ⟨hR0, hR1⟩
    have hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1 := fun z hz ↦
      (norm_le_discSupNorm hbdd hz).trans hsup.le
    have hle := hcond R ⟨hR0, le_rfl⟩ f hf hb
    rw [norm_majorantFun_ofReal_eq f hR0, majorantSeries_def] at hle
    have hsum_f := summable_norm_taylorCoeffZero_mul_pow_of_nonneg hf.differentiableOn hR0 hR1
    have hgeom : HasSum (fun k : ℕ ↦ ((1 - R ^ 2) * R ^ 2) * (R ^ 2) ^ k)
        (((1 - R ^ 2) * R ^ 2) / (1 - R ^ 2)) := by
      have hg := (hasSum_geometric_of_lt_one (sq_nonneg R) (by nlinarith)).mul_left
        ((1 - R ^ 2) * R ^ 2)
      simpa [div_eq_mul_inv] using hg
    have htail : HasSum (fun n : ℕ ↦ ‖taylorCoeffZero f (n + 2)‖ * R ^ (n + 2)) (R ^ 2) := by
      have h1R2 : 1 - R ^ 2 ≠ 0 := by nlinarith
      rw [mul_div_cancel_left₀ _ h1R2] at hgeom
      refine hgeom.congr_fun fun k ↦ ?_
      have hk := hfn k
      rw [show k + 1 + 1 = k + 2 by omega] at hk
      rw [hk, pow_add R k 2, ← pow_mul R 2 k, mul_comm 2 k]; ring
    rw [hsum_f.tsum_eq_zero_add, hf.taylorCoeffZero_eq_zero zero_lt_one, norm_zero, zero_mul,
      zero_add, ((summable_nat_add_iff 1).mpr hsum_f).tsum_eq_zero_add, hfm, norm_real,
      Real.norm_of_nonneg hR0, pow_one,
      (htail.congr_fun fun k ↦ by rw [show k + 1 + 1 = k + 2 by omega]).tsum_eq] at hle
    have hR_sq : 1 / 2 < R ^ 2 := by
      calc (1 / 2 : ℝ) = (1 / Real.sqrt 2) ^ 2 := hrt_sq.symm
        _ < R ^ 2 := pow_lt_pow_left₀ hgt hrt_pos.le (by norm_num)
    linarith
  exact le_antisymm (csSup_le ⟨1 / Real.sqrt 2, hmem⟩ hub) (le_csSup ⟨1 / Real.sqrt 2, hub⟩ hmem)

private lemma bohrBombieriFun_id_zero_mem_le {r : ℝ}
    (hr : r ∈ Set.Icc (1 / 3 : ℝ) (1 / Real.sqrt 2))
    {f : ℂ → ℂ} (hf : IsAnalyticOrderOnDisc 0 1 f)
    (hbdd : BddAbove (norm '' (f '' Metric.ball (0 : ℂ) 1))) (hpos : 0 < discSupNorm f) :
    ‖majorantFun f (r : ℂ)‖ / discSupNorm f ≤ (3 - Real.sqrt (8 * (1 - r ^ 2))) / r := by
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
  have hr_sq_le : r ^ 2 ≤ 1 / 2 := by
    calc r ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := pow_le_pow_left₀ hr_pos.le hr.2 2
      _ = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hr_lt1 : r < 1 := by nlinarith
  set q : ℝ := Real.sqrt ((1 - r ^ 2) / 2)
  have hq_nn : 0 ≤ q := Real.sqrt_nonneg _
  have hq_sq : q ^ 2 = (1 - r ^ 2) / 2 := Real.sq_sqrt (by nlinarith)
  have h4q : Real.sqrt (8 * (1 - r ^ 2)) = 4 * q := by
    rw [show 8 * (1 - r ^ 2) = 4 ^ 2 * ((1 - r ^ 2) / 2) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  let g : ℂ → ℂ := fun z ↦ (discSupNorm f : ℂ)⁻¹ * f z
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) :=
    (isAnalyticOrderOnDisc_zero.mp hf).const_mul _
  have hg_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ 1 := fun z hz ↦ by
    dsimp only [g]
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hpos.le, inv_mul_le_iff₀ hpos, mul_one]
    exact norm_le_discSupNorm hbdd hz
  have hmaj_eq : ‖majorantFun f (r : ℂ)‖ / discSupNorm f = majorantSeries r g := by
    rw [norm_majorantFun_ofReal_eq f hr_pos.le, majorantSeries_const_mul, norm_inv, norm_real,
      Real.norm_of_nonneg hpos.le, inv_mul_eq_div]
  rw [hmaj_eq]
  set a : ℝ := ‖g 0‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha1 : a ≤ 1 := hg_le 0 (mem_ball_self one_pos)
  by_cases hra : r < a
  · have hbb_val : majorantSeries r g ≤ bohrBombieriInit id id 0 1 r a := by
      rw [bohrBombieriInit_eq_sSup_unit (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)]
      have hbdd_g := bddAbove_norm_image_ball_of_forall_norm_le hg_le
      have hsup_g : discSupNorm g = 1 := by
        dsimp only [g]
        rw [discSupNorm_const_mul, norm_inv, norm_real, Real.norm_of_nonneg hpos.le,
          inv_mul_cancel₀ hpos.ne']
      refine le_csSup ⟨(1 - r)⁻¹, ?_⟩ ⟨g, isAnalyticOrderOnDisc_zero.mpr hg_diff, hbdd_g,
        hsup_g, by rw [taylorCoeffZero_zero],
        by dsimp only [id_eq]; rw [norm_majorantFun_ofReal_eq g hr_pos.le]⟩
      rintro _ ⟨ψ, hψ, hbdd_ψ, hsup_ψ, _, rfl⟩
      dsimp only [id_eq] at hbdd_ψ hsup_ψ ⊢
      rw [norm_majorantFun_ofReal_eq ψ hr_pos.le]
      have hsum_ψ := summable_norm_taylorCoeffZero_mul_pow_of_nonneg
        (isAnalyticOrderOnDisc_zero.mp hψ) hr_pos.le hr_lt1
      have hmaps : Set.MapsTo ψ (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) :=
        fun z hz ↦ mem_closedBall_zero_iff.mpr ((norm_le_discSupNorm hbdd_ψ hz).trans hsup_ψ.le)
      rw [majorantSeries_def, ← (hasSum_geometric_of_lt_one hr_pos.le hr_lt1).tsum_eq]
      refine hsum_ψ.tsum_le_tsum (fun n ↦ ?_) (hasSum_geometric_of_lt_one hr_pos.le hr_lt1).summable
      have hcn : ‖taylorCoeffZero ψ n‖ ≤ 1 := by
        rcases n with _ | k
        · rw [taylorCoeffZero_zero]
          exact (norm_le_discSupNorm hbdd_ψ (mem_ball_self one_pos)).trans hsup_ψ.le
        · exact (norm_taylorCoeffZero_le_one_sub_norm_sq (isAnalyticOrderOnDisc_zero.mp hψ) hmaps
            (Nat.succ_pos k)).trans (sub_le_self 1 (sq_nonneg _))
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hcn (pow_nonneg hr_pos.le n)
    rw [bohrBombieriInit_id_zero hr_pos.le hra ha1] at hbb_val
    refine hbb_val.trans ?_
    have h1ar : 0 < 1 - a * r := by nlinarith
    rw [le_div_iff₀ hr_pos]
    change (a + (1 - a ^ 2) * r / (1 - a * r)) * r ≤ 3 - Real.sqrt (8 * (1 - r ^ 2))
    rw [h4q]
    have hquad : ((3 - 4 * q) - (a + (1 - a ^ 2) * r / (1 - a * r)) * r) * (1 - a * r) =
        2 * (a * r - (1 - q)) ^ 2 := by
      have hr2_q : r ^ 2 = 1 - 2 * q ^ 2 := by linarith [hq_sq]
      field_simp [h1ar.ne']
      linear_combination -hr2_q
    have hge0 : 0 ≤ (3 - 4 * q) - (a + (1 - a ^ 2) * r / (1 - a * r)) * r := by
      have hpos_prod : 0 ≤ ((3 - 4 * q) - (a + (1 - a ^ 2) * r / (1 - a * r)) * r) * (1 - a * r) :=
        by rw [hquad]; positivity
      exact nonneg_of_mul_nonneg_left hpos_prod h1ar
    linarith
  · have ha_le_r : a ≤ r := not_lt.mp hra
    have hpar := tsum_norm_taylorCoeffZero_sq_le_of_norm_le hg_diff hg_le
    have hsum_g2 := summable_norm_taylorCoeffZero_sq_of_norm_le hg_diff hg_le
    rw [hsum_g2.tsum_eq_zero_add, taylorCoeffZero_zero] at hpar
    have hsum_tail_g : Summable (fun k : ℕ ↦ ‖taylorCoeffZero g (k + 1)‖ ^ 2) :=
      (summable_nat_add_iff 1).mpr hsum_g2
    have htail_le : (∑' k : ℕ, ‖taylorCoeffZero g (k + 1)‖ ^ 2) ≤ 1 - a ^ 2 := by linarith
    have hsum_v : HasSum (fun k : ℕ ↦ (r ^ (k + 1)) ^ 2) (r ^ 2 / (1 - r ^ 2)) := by
      have hg := (hasSum_geometric_of_lt_one (sq_nonneg r) (by nlinarith)).mul_left (r ^ 2)
      rw [show r ^ 2 * (1 - r ^ 2)⁻¹ = r ^ 2 / (1 - r ^ 2) by ring] at hg
      refine hg.congr_fun fun k ↦ ?_; ring
    have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, ‖taylorCoeffZero g (k + 1)‖ * r ^ (k + 1) ≤
        Real.sqrt (1 - a ^ 2) * (r / Real.sqrt (1 - r ^ 2)) := fun N ↦ by
      have hsq_eq : Real.sqrt (1 - a ^ 2) * (r / Real.sqrt (1 - r ^ 2)) =
          Real.sqrt ((1 - a ^ 2) * (r ^ 2 / (1 - r ^ 2))) := by
        rw [Real.sqrt_mul (by nlinarith), Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr_pos.le]
      rw [hsq_eq]
      refine Real.le_sqrt_of_sq_le <| (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
        (fun k ↦ ‖taylorCoeffZero g (k + 1)‖) (fun k ↦ r ^ (k + 1))).trans ?_
      exact mul_le_mul ((hsum_tail_g.sum_le_tsum _ fun _ _ ↦ sq_nonneg _).trans htail_le)
        ((hsum_v.summable.sum_le_tsum _ fun _ _ ↦ sq_nonneg _).trans hsum_v.tsum_eq.le)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by nlinarith)
    have hsum_maj := summable_norm_taylorCoeffZero_mul_pow_of_nonneg hg_diff hr_pos.le hr_lt1
    have hmaj_le :
        majorantSeries r g ≤ a + Real.sqrt (1 - a ^ 2) * (r / Real.sqrt (1 - r ^ 2)) := by
      rw [majorantSeries_def, hsum_maj.tsum_eq_zero_add, taylorCoeffZero_zero, pow_zero, mul_one]
      exact add_le_add_right (((summable_nat_add_iff 1).mpr hsum_maj).tsum_le_of_sum_range_le
        hpart) a
    have h2r : a + Real.sqrt (1 - a ^ 2) * (r / Real.sqrt (1 - r ^ 2)) ≤ 2 * r := by
      have hden : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
      have hsum_pos : 0 < Real.sqrt (1 - r ^ 2) + Real.sqrt (1 - a ^ 2) := by positivity
      have hden_prod :
          0 < Real.sqrt (1 - r ^ 2) * (Real.sqrt (1 - r ^ 2) + Real.sqrt (1 - a ^ 2)) :=
        mul_pos hden hsum_pos
      have hsqrt_diff : Real.sqrt (1 - r ^ 2) - Real.sqrt (1 - a ^ 2) =
          -(r ^ 2 - a ^ 2) / (Real.sqrt (1 - r ^ 2) + Real.sqrt (1 - a ^ 2)) := by
        rw [eq_div_iff hsum_pos.ne',
          show (Real.sqrt (1 - r ^ 2) - Real.sqrt (1 - a ^ 2)) *
            (Real.sqrt (1 - r ^ 2) + Real.sqrt (1 - a ^ 2)) =
            (Real.sqrt (1 - r ^ 2)) ^ 2 - (Real.sqrt (1 - a ^ 2)) ^ 2 by ring,
          Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith)]
        ring
      have hdiff_id : 2 * r - (a + Real.sqrt (1 - a ^ 2) * (r / Real.sqrt (1 - r ^ 2))) =
          (r - a) * (1 - r * (r + a) / (Real.sqrt (1 - r ^ 2) *
            (Real.sqrt (1 - r ^ 2) + Real.sqrt (1 - a ^ 2)))) := by
        have h1 : 2 * r - (a + Real.sqrt (1 - a ^ 2) * (r / Real.sqrt (1 - r ^ 2))) =
            (r - a) + (r / Real.sqrt (1 - r ^ 2)) *
              (Real.sqrt (1 - r ^ 2) - Real.sqrt (1 - a ^ 2)) := by
          field_simp [hden.ne']; ring
        rw [h1, hsqrt_diff]
        field_simp [hden.ne', hsum_pos.ne']
        ring
      rw [← sub_nonneg, hdiff_id]
      refine mul_nonneg (sub_nonneg.mpr ha_le_r) (sub_nonneg.mpr ?_)
      rw [div_le_one hden_prod]
      have hrr : r * (r + a) ≤ 2 * r ^ 2 := by nlinarith
      have hsq_r : 1 - r ^ 2 ≤ Real.sqrt (1 - r ^ 2) * Real.sqrt (1 - a ^ 2) := by
        have hsq1 : (1 - r ^ 2) ^ 2 ≤ (1 - r ^ 2) * (1 - a ^ 2) := by nlinarith
        have hsq2 : 1 - r ^ 2 ≤ Real.sqrt ((1 - r ^ 2) * (1 - a ^ 2)) :=
          Real.le_sqrt_of_sq_le hsq1
        rwa [Real.sqrt_mul (by nlinarith)] at hsq2
      have hsq_self : 1 - r ^ 2 = Real.sqrt (1 - r ^ 2) ^ 2 := (Real.sq_sqrt (by nlinarith)).symm
      nlinarith [Real.sq_sqrt (by nlinarith : 0 ≤ 1 - r ^ 2)]
    have h2r_le_B : 2 * r ≤ (3 - Real.sqrt (8 * (1 - r ^ 2))) / r := by
      rw [h4q, le_div_iff₀ hr_pos]
      nlinarith [sq_nonneg (2 * q - 1), hq_sq]
    exact hmaj_le.trans (h2r.trans h2r_le_B)

private lemma exists_bohrBombieriFun_id_zero_eq {r : ℝ}
    (hr : r ∈ Set.Icc (1 / 3 : ℝ) (1 / Real.sqrt 2)) :
    ∃ f : ℂ → ℂ, IsAnalyticOrderOnDisc 0 1 f ∧
      BddAbove (norm '' (f '' Metric.ball (0 : ℂ) 1)) ∧ 0 < discSupNorm f ∧
      ‖majorantFun f (r : ℂ)‖ / discSupNorm f = (3 - Real.sqrt (8 * (1 - r ^ 2))) / r := by
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
  have hr_sq_le : r ^ 2 ≤ 1 / 2 := by
    calc r ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := pow_le_pow_left₀ hr_pos.le hr.2 2
      _ = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hr_lt1 : r < 1 := by nlinarith
  rcases eq_or_lt_of_le hr.1 with rfl | hr_gt
  · refine ⟨fun _ ↦ 1, isAnalyticOrderOnDisc_zero.mpr (differentiableOn_const 1),
      bddAbove_norm_image_ball_of_forall_norm_le (M := 1) fun _ _ ↦ by norm_num,
      by rw [discSupNorm_const]; norm_num, ?_⟩
    have hlhs : ‖majorantFun (fun _ : ℂ ↦ (1 : ℂ)) ((1 / 3 : ℝ) : ℂ)‖ /
        discSupNorm (fun _ : ℂ ↦ (1 : ℂ)) = 1 := by
      rw [discSupNorm_const, norm_one, div_one, norm_majorantFun_ofReal_eq _ hr_pos.le,
        majorantSeries_def, tsum_eq_single 0 fun n hn ↦ by
          simp [taylorCoeffZero_def, iteratedDeriv_const, hn]]
      simp
    have hrhs : (3 - Real.sqrt (8 * (1 - (1 / 3 : ℝ) ^ 2))) / (1 / 3) = 1 := by
      rw [show 8 * (1 - (1 / 3 : ℝ) ^ 2) = (8 / 3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [hlhs, hrhs]
  · set q : ℝ := Real.sqrt ((1 - r ^ 2) / 2)
    have hq_nn : 0 ≤ q := Real.sqrt_nonneg _
    have hq_sq : q ^ 2 = (1 - r ^ 2) / 2 := Real.sq_sqrt (by nlinarith)
    have h4q : Real.sqrt (8 * (1 - r ^ 2)) = 4 * q := by
      rw [show 8 * (1 - r ^ 2) = 4 ^ 2 * ((1 - r ^ 2) / 2) by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have hq_gt : 1 / 2 ≤ q := by
      have hq2_ge : (1 / 2 : ℝ) ^ 2 ≤ q ^ 2 := by rw [hq_sq]; linarith
      nlinarith [hq_nn]
    have hq_lt : q < 2 / 3 := by
      have hq2_lt : q ^ 2 < (2 / 3) ^ 2 := by
        rw [hq_sq]; nlinarith [show (1 / 3 : ℝ) ^ 2 < r ^ 2 by nlinarith]
      nlinarith [hq_nn]
    have ha_nn : 0 ≤ (1 - q) / r := div_nonneg (by linarith [hq_lt]) hr_pos.le
    have ha_lt : (1 - q) / r < 1 := by
      rw [div_lt_one hr_pos]
      have hlt_sq : (1 - r) ^ 2 < q ^ 2 := by rw [hq_sq]; nlinarith [hr_gt, hr_lt1]
      nlinarith [hq_nn]
    set astar : ℝ := (1 - q) / r
    obtain ⟨f, hf, hbdd, hsup, hfm, hfn⟩ :=
      exists_isAnalyticOrderOnDisc_extremal_moebius 0 ⟨ha_nn, ha_lt⟩
    have hpos_f : 0 < discSupNorm f := by rw [hsup]; exact zero_lt_one
    have hfm_norm : ‖taylorCoeffZero f 0‖ = astar := by
      rw [hfm, norm_real, Real.norm_of_nonneg ha_nn]
    refine ⟨f, hf, hbdd, hpos_f, ?_⟩
    rw [hsup, div_one, norm_majorantFun_ofReal_eq f hr_pos.le, majorantSeries_def]
    have hsum_f := summable_norm_taylorCoeffZero_mul_pow_of_nonneg
      (isAnalyticOrderOnDisc_zero.mp hf) hr_pos.le hr_lt1
    have hgeom : HasSum (fun k : ℕ ↦ ((1 - astar ^ 2) * r) * (astar * r) ^ k)
        (((1 - astar ^ 2) * r) / (1 - astar * r)) := by
      have har1 : astar * r < 1 := by
        rw [show astar * r = 1 - q by dsimp only [astar]; field_simp [hr_pos.ne']]
        linarith [hq_gt]
      have hg := (hasSum_geometric_of_lt_one (mul_nonneg ha_nn hr_pos.le) har1).mul_left
        ((1 - astar ^ 2) * r)
      simpa [div_eq_mul_inv] using hg
    have hsum_eq : ‖taylorCoeffZero f 0‖ * r ^ 0 +
        ∑' k : ℕ, ‖taylorCoeffZero f (k + 1)‖ * r ^ (k + 1) =
        astar + (1 - astar ^ 2) * r / (1 - astar * r) := by
      rw [hfm_norm, pow_zero, mul_one]; congr 1
      refine (hgeom.congr_fun fun k ↦ ?_).tsum_eq
      have hk := hfn k; rw [Nat.add_zero] at hk
      rw [hk, pow_succ', mul_pow]; ring
    rw [hsum_f.tsum_eq_zero_add, hsum_eq]
    have h1ar : 1 - astar * r = q := by dsimp only [astar]; field_simp [hr_pos.ne']; ring
    have hq_pos : 0 < q := by linarith [hq_gt]
    rw [h4q, h1ar]
    have hnum : (1 - q) * q + (r ^ 2 - (1 - q) ^ 2) = (3 - 4 * q) * q := by
      have hr2_q : r ^ 2 = 1 - 2 * q ^ 2 := by linarith [hq_sq]
      rw [hr2_q]; ring
    dsimp only [astar]
    rw [eq_div_iff hr_pos.ne', add_mul, div_mul_cancel₀ _ hr_pos.ne', div_mul_eq_mul_div,
      ← eq_sub_iff_add_eq', div_eq_iff hq_pos.ne',
      show (1 - ((1 - q) / r) ^ 2) * r * r = r ^ 2 - (1 - q) ^ 2 by field_simp [hr_pos.ne']]
    linarith [hnum]

/-- **Bombieri--Ricci (1962), `main.tex:571-572`**: for `r ∈ [1 / 3, 1 / √2]`,
`bohrBombieriFun id id 0 1 r = (3 - √(8 * (1 - r²))) / r`. -/
theorem bohrBombieriFun_id_zero_eq {r : ℝ} (hr : r ∈ Set.Icc (1 / 3 : ℝ) (1 / Real.sqrt 2)) :
    bohrBombieriFun id id 0 1 r = (3 - Real.sqrt (8 * (1 - r ^ 2))) / r := by
  rw [bohrBombieriFun_def]; simp only [id_eq]
  obtain ⟨f, hf, hbdd, hpos, hval⟩ := exists_bohrBombieriFun_id_zero_eq hr
  have hub : ∀ q ∈ { q : ℝ | ∃ f : ℂ → ℂ, IsAnalyticOrderOnDisc 0 1 f ∧
      BddAbove (norm '' ((fun a ↦ f a) '' Metric.ball (0 : ℂ) 1)) ∧ 0 < discSupNorm f ∧
      q = ‖majorantFun f (r : ℂ)‖ / discSupNorm f },
      q ≤ (3 - Real.sqrt (8 * (1 - r ^ 2))) / r := by
    rintro _ ⟨g, hg, hbg, hpg, rfl⟩
    exact bohrBombieriFun_id_zero_mem_le hr hg hbg hpg
  exact le_antisymm (csSup_le ⟨_, ⟨f, hf, hbdd, hpos, rfl⟩⟩ hub)
    (le_csSup ⟨_, hub⟩ ⟨f, hf, hbdd, hpos, hval.symm⟩)

end BombieriClassical

/-! ### 3. Derivative Bohr Bounds (`main.tex:695-701`) and `id_0` Subscript Erratum -/

section DerivativeBohrClassical

/-- **Classical lower bound (`main.tex:697-701`)**:
`1 - √((1 + a) / (2 + a)) ≤ R_{id₁ → ∂}(a)` for all `a ∈ [0, 1)`. -/
theorem derivBohrLowerBound_le_bohrRadiusInit {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1) :
    derivBohrLowerBound a ≤ bohrRadiusInit id deriv 1 1 1 a := by
  have hR_nn : 0 ≤ derivBohrLowerBound a := derivBohrLowerBound_nonneg ⟨ha.1, ha.2.le⟩
  have hR_lt : derivBohrLowerBound a < 1 := derivBohrLowerBound_lt_one ⟨ha.1, ha.2.le⟩
  refine le_bohrRadiusInit_of_bohrBombieriInit_le id deriv 1 1 1 a (derivBohrLowerBound a)
    ⟨hR_nn, hR_lt⟩ fun r hr f hf hfb hpos ha_eq ↦ ?_
  dsimp only [id_eq] at hfb hpos ha_eq ⊢
  let g : ℂ → ℂ := fun z ↦ (discSupNorm f : ℂ)⁻¹ * f z
  have hg_diff : IsAnalyticOrderOnDisc 1 1 g := hf.const_mul _
  have hg_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ 1 := fun z hz ↦ by
    dsimp only [g]
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hpos.le, inv_mul_le_iff₀ hpos, mul_one]
    exact norm_le_discSupNorm hfb hz
  have hg1 : ‖taylorCoeffZero g 1‖ = a := by
    dsimp only [g]
    rw [taylorCoeffZero_const_mul, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hpos.le,
      ha_eq, mul_comm a (discSupNorm f), inv_mul_cancel_left₀ hpos.ne']
  have hmaj_scale : majorantFun g = fun z ↦ ((discSupNorm f : ℝ)⁻¹ : ℂ) * majorantFun f z := by
    ext z; dsimp only [g]
    rw [majorantFun_const_mul, norm_inv, norm_real, Real.norm_of_nonneg hpos.le, ofReal_inv]
  have hderiv_eq : ‖deriv (majorantFun f) (r : ℂ)‖ / discSupNorm f =
      ‖deriv (majorantFun g) (r : ℂ)‖ := by
    rw [hmaj_scale, deriv_const_mul_field, norm_mul, norm_inv, norm_real,
      Real.norm_of_nonneg hpos.le, inv_mul_eq_div]
  rw [hderiv_eq]
  have hbound := deriv_norm_le_one_div_one_sub_sq_mul hg_diff hg_le hr.1 (hr.2.trans_lt hR_lt)
  rw [hg1] at hbound
  exact hbound.trans (add_one_sub_sq_mul_le_one_of_le_derivBohrLowerBound ha hr.2)

private lemma deriv_majorantFun_extremal_moebius_eq {a r : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (har : a * r < 1) :
    ∃ f : ℂ → ℂ, IsAnalyticOrderOnDisc 1 1 f ∧
      BddAbove (norm '' (id f '' Metric.ball (0 : ℂ) 1)) ∧ discSupNorm (id f) = 1 ∧
      ‖taylorCoeffZero f 1‖ = a ∧
      ‖deriv (majorantFun f) (r : ℂ)‖ = a + (1 - a ^ 2) * r * (2 - a * r) / (1 - a * r) ^ 2 := by
  obtain ⟨f, hf, hbdd, hsup, hfm, hfn⟩ := exists_isAnalyticOrderOnDisc_extremal_moebius 1 ha
  have hfm_norm : ‖taylorCoeffZero f 1‖ = a := by
    rw [hfm, norm_real, Real.norm_of_nonneg ha.1]
  refine ⟨f, hf, hbdd, hsup, hfm_norm, ?_⟩
  rw [norm_deriv_majorantFun_ofReal_eq hf.differentiableOn hr0 hr1]
  have hsum_f :
      Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ * r ^ n) := by
    simpa [Nat.choose_one_right] using
      summable_choose_norm_taylorCoeffZero_mul_pow 1 hf.differentiableOn hr0 hr1
  have hderiv_geom := hasSum_add_one_mul_pow (mul_nonneg ha.1 hr0) har
  have h1ar : 1 - a * r ≠ 0 := sub_ne_zero.mpr har.ne'
  have htail_geom : HasSum (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * (a * r) ^ (k + 1))
      (1 / (1 - a * r) ^ 2 - 1) := by
    have hs := (hasSum_nat_add_iff' 1).mpr hderiv_geom
    simpa only [Finset.sum_range_one, Nat.zero_add, Nat.cast_one, pow_zero, mul_one] using hs
  have htail :
      HasSum (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * ‖taylorCoeffZero f (k + 2)‖ * r ^ (k + 1))
        ((1 - a ^ 2) * r * (2 - a * r) / (1 - a * r) ^ 2) := by
    rcases eq_or_lt_of_le ha.1 with rfl | ha_pos
    · have hsing :
          HasSum (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * ‖taylorCoeffZero f (k + 2)‖ * r ^ (k + 1))
            (2 * r) := by
        have hs := hasSum_ite_eq (0 : ℕ) (2 * r)
        refine hs.congr_fun fun k ↦ ?_
        have hk := hfn k; rw [show k + 1 + 1 = k + 2 by omega] at hk
        rcases k with _ | k
        · simp [hk]
        · simp [hk, zero_pow (Nat.succ_ne_zero k)]
      simpa [mul_comm] using hsing
    · have hmul := htail_geom.mul_left ((1 - a ^ 2) / a)
      have hid : ((1 - a ^ 2) / a) * (1 / (1 - a * r) ^ 2 - 1) =
          (1 - a ^ 2) * r * (2 - a * r) / (1 - a * r) ^ 2 := by
        field_simp [ha_pos.ne', h1ar]; ring
      rw [hid] at hmul
      refine hmul.congr_fun fun k ↦ ?_
      have hk := hfn k; rw [show k + 1 + 1 = k + 2 by omega] at hk
      rw [hk, mul_pow, pow_succ a k, pow_succ r k]
      field_simp [ha_pos.ne']
  rw [hsum_f.tsum_eq_zero_add, Nat.zero_add, Nat.cast_one, one_mul, hfm_norm, pow_zero, mul_one,
    (htail.congr_fun fun k ↦ by rw [show k + 1 + 1 = k + 2 by omega]).tsum_eq]

/-- **Classical upper bound (`main.tex:697, 701`)**: for `a ∈ (0, 1)`,
`R_{id₁ → ∂}(a) ≤ (1 - √((1 + a) / (1 + 2a))) / a`, attained via the repaired witness
`f_a(z) = z * (z + a) / (1 + a z)` (fixing the missing `z` factor at `main.tex:701`). -/
theorem bohrRadiusInit_le_derivBohrUpperBound {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    bohrRadiusInit id deriv 1 1 1 a ≤ derivBohrUpperBound a := by
  have hub_pos : 0 < derivBohrUpperBound a := derivBohrUpperBound_pos ha.1
  have hub_lt1 : derivBohrUpperBound a < 1 := by
    rw [derivBohrUpperBound_apply, div_lt_one ha.1]
    have h1 : (1 - a) ^ 2 < (1 + a) / (1 + 2 * a) := by
      rw [lt_div_iff₀ (by linarith [ha.1])]
      have hdiff : (1 + a) - (1 - a) ^ 2 * (1 + 2 * a) = a ^ 2 * (3 - 2 * a) + a := by ring
      have hpos : 0 < a ^ 2 * (3 - 2 * a) + a := by nlinarith [ha.1, ha.2]
      linarith
    linarith [Real.lt_sqrt_of_sq_lt h1]
  have ha_ub_lt : a * derivBohrUpperBound a < 1 := by
    rw [← derivBohrRadiusFormula_one]; exact mul_derivBohrRadiusFormula_lt_one 1 ha.1
  have hmin_gt : derivBohrUpperBound a < min 1 (1 / a) :=
    lt_min hub_lt1 ((lt_div_iff₀' ha.1).mpr ha_ub_lt)
  refine ge_of_tendsto (continuous_id.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] derivBohrUpperBound a ≤ 𝓝 (derivBohrUpperBound a))) ?_
  filter_upwards [Ioo_mem_nhdsGT hmin_gt] with r ⟨hr_lo, hr_hi⟩
  have hr0 : 0 ≤ r := hub_pos.le.trans hr_lo.le
  have hr1 : r < 1 := hr_hi.trans_le (min_le_left _ _)
  have har : a * r < 1 := (lt_div_iff₀' ha.1).mp (hr_hi.trans_le (min_le_right _ _))
  obtain ⟨f, hf, hbdd, hsup, hfm, hval⟩ :=
    deriv_majorantFun_extremal_moebius_eq ⟨ha.1.le, ha.2⟩ hr0 hr1 har
  have h1ar : 1 - a * r ≠ 0 := sub_ne_zero.mpr har.ne'
  have hexpr : a + (1 - a ^ 2) * r * (2 - a * r) / (1 - a * r) ^ 2 =
      a + (1 / a - a) * (1 / (1 - a * r) ^ 2 - 1) := by
    field_simp [ha.1.ne', h1ar]; ring
  rw [hexpr] at hval
  have hlt1 : 1 < ‖deriv (majorantFun f) (r : ℂ)‖ := by
    rw [hval, one_lt_derivBohrMajorantExpr_iff (m := 1) ha.1 ha.2 har,
      derivBohrRadiusFormula_one]
    exact hr_lo
  rw [bohrRadiusInit_def]
  refine Real.sSup_le (fun R hR ↦ ?_) hr0
  by_contra hltR; push Not at hltR
  have hbad := hR.2 r ⟨hr0, hltR.le⟩ f hf hbdd (by rw [hsup]; exact zero_lt_one)
    (by rw [hfm, hsup, mul_one])
  rw [hsup] at hbad; linarith

private lemma taylorCoeffZero_pow_two (n : ℕ) :
    taylorCoeffZero (fun z : ℂ ↦ z ^ 2) n = if n = 2 then 1 else 0 :=
  taylorCoeffZero_eq_of_hasSum_on_ball (f := fun z ↦ z ^ 2)
    (a := fun k ↦ if k = 2 then (1 : ℂ) else 0) (fun z _ ↦ by
      simpa only [one_mul] using (hasSum_ite_eq 2 (z ^ 2)).congr_fun fun k ↦ by
        by_cases h : k = 2 <;> simp [h]) n

/-- At `a = 0`, `z ^ 2` witnesses `R_{id₁ → ∂}(0) ≤ 1 / 2`. -/
theorem bohrRadiusInit_id_one_deriv_zero_le_half :
    bohrRadiusInit id deriv 1 1 1 0 ≤ 1 / 2 := by
  let f : ℂ → ℂ := fun z ↦ z ^ 2
  have hf : IsAnalyticOrderOnDisc 1 1 f := isAnalyticOrderOnDisc_iff.mpr
    ⟨differentiableOn_id.pow 2, fun k hk ↦ by
      obtain rfl : k = 0 := by omega
      rw [taylorCoeffZero_pow_two]; simp⟩
  have hbdd : BddAbove (norm '' (id f '' Metric.ball (0 : ℂ) 1)) :=
    bddAbove_norm_image_ball_pow 2
  have hsup : discSupNorm (id f) = 1 := discSupNorm_pow_eq_one 2
  have hfm : ‖taylorCoeffZero f 1‖ = 0 * discSupNorm (id f) := by
    rw [taylorCoeffZero_pow_two]; simp
  refine ge_of_tendsto (continuous_id.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (1 / 2 : ℝ) ≤ 𝓝 (1 / 2))) ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1)] with r ⟨hr_lo, hr_hi⟩
  have hr0 : 0 ≤ r := by linarith
  have hnorm : ‖deriv (majorantFun f) (r : ℂ)‖ = 2 * r := by
    rw [norm_deriv_majorantFun_ofReal_eq hf.differentiableOn hr0 hr_hi, tsum_eq_single 1
      fun n hn ↦ by
        rw [taylorCoeffZero_pow_two, ite_eq_right_iff.mpr (by omega), norm_zero, mul_zero,
          zero_mul]]
    rw [taylorCoeffZero_pow_two]; simp
  rw [bohrRadiusInit_def]
  refine Real.sSup_le (fun R hR ↦ ?_) hr0
  by_contra hltR; push Not at hltR
  have hbad := hR.2 r ⟨hr0, hltR.le⟩ f hf hbdd (by rw [hsup]; exact zero_lt_one) hfm
  rw [hsup] at hbad; linarith

/-- At `a = 1`, `bohrRadiusInit id deriv 1 1 1 1 = 1` (since Parseval forces `f(z) = c * z`). -/
theorem bohrRadiusInit_id_one_deriv_one_eq : bohrRadiusInit id deriv 1 1 1 1 = 1 := by
  have hhi : bohrRadiusInit id deriv 1 1 1 1 ≤ 1 := by
    rw [bohrRadiusInit_def]; exact Real.sSup_le (fun _ h ↦ h.1.2.le) zero_le_one
  refine le_antisymm hhi (le_of_tendsto
    (continuous_id.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)) ?_)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with R ⟨hR0, hR1⟩
  refine le_bohrRadiusInit_of_bohrBombieriInit_le id deriv 1 1 1 1 R ⟨hR0.le, hR1⟩
    fun r hr f hf hfb hpos hfm ↦ (div_le_one hpos).mpr ?_
  dsimp only [id_eq] at hfb hpos hfm ⊢
  let g : ℂ → ℂ := fun z ↦ (discSupNorm f : ℂ)⁻¹ * f z
  have hg_diff : IsAnalyticOrderOnDisc 1 1 g := hf.const_mul _
  have hg_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ 1 := fun z hz ↦ by
    dsimp only [g]
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hpos.le, inv_mul_le_iff₀ hpos, mul_one]
    exact norm_le_discSupNorm hfb hz
  have hg1 : ‖taylorCoeffZero g 1‖ = 1 := by
    dsimp only [g]
    rw [taylorCoeffZero_const_mul, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hpos.le,
      hfm, one_mul, inv_mul_cancel₀ hpos.ne']
  have hmaj_scale : majorantFun g = fun z ↦ ((discSupNorm f : ℝ)⁻¹ : ℂ) * majorantFun f z := by
    ext z; dsimp only [g]
    rw [majorantFun_const_mul, norm_inv, norm_real, Real.norm_of_nonneg hpos.le, ofReal_inv]
  have hbound := deriv_norm_le_one_div_one_sub_sq_mul hg_diff hg_le hr.1 (hr.2.trans_lt hR1)
  rw [hg1, one_pow, sub_self, mul_zero, add_zero, hmaj_scale, deriv_const_mul_field, norm_mul,
    norm_inv, norm_real, Real.norm_of_nonneg hpos.le, inv_mul_le_iff₀ hpos, mul_one] at hbound
  exact hbound

/-- Disproof of the `a = 1` endpoint in `main.tex:717`: `R_{id₁ → ∂}(1) = 1 ≠ 1 - √(2 / 3)`. -/
theorem not_bohrRadiusInit_deriv_eq_upperBound_at_one :
    bohrRadiusInit id deriv 1 1 1 1 ≠ derivBohrUpperBound 1 := by
  rw [bohrRadiusInit_id_one_deriv_one_eq, derivBohrUpperBound_one]
  have hsqrt : 0 < Real.sqrt (2 / 3) := Real.sqrt_pos.mpr (by norm_num)
  linarith

private lemma bohrRadius_id_one_deriv_le_bohrRadiusInit (a : ℝ) :
    bohrRadius id deriv 1 1 1 ≤ bohrRadiusInit id deriv 1 1 1 a := by
  rw [bohrRadius_def, bohrRadiusInit_def]
  have hsub : { R : ℝ | R ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ r ∈ Set.Icc (0 : ℝ) R, ∀ f : ℂ → ℂ,
      IsAnalyticOrderOnDisc 1 1 f → (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) →
      ‖deriv (majorantFun f) (r : ℂ)‖ ≤ 1 } ⊆
    { R : ℝ | R ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ r ∈ Set.Icc (0 : ℝ) R, ∀ f : ℂ → ℂ,
      IsAnalyticOrderOnDisc 1 1 f → BddAbove (norm '' (id f '' Metric.ball (0 : ℂ) 1)) →
      0 < discSupNorm (id f) → ‖taylorCoeffZero f 1‖ = a * discSupNorm (id f) →
      ‖deriv (majorantFun f) (r : ℂ)‖ ≤ discSupNorm (id f) } := by
    rintro R ⟨hR, hcond⟩
    refine ⟨hR, fun r hr f hf hfb hpos _ ↦ ?_⟩
    dsimp only [id_eq] at hfb hpos ⊢
    let g : ℂ → ℂ := fun z ↦ (discSupNorm f : ℂ)⁻¹ * f z
    have hg_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ 1 := fun z hz ↦ by
      dsimp only [g]
      rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hpos.le, inv_mul_le_iff₀ hpos, mul_one]
      exact norm_le_discSupNorm hfb hz
    have hmaj : majorantFun g = fun z ↦ ((discSupNorm f : ℝ)⁻¹ : ℂ) * majorantFun f z := by
      ext z; dsimp only [g]
      rw [majorantFun_const_mul, norm_inv, norm_real, Real.norm_of_nonneg hpos.le, ofReal_inv]
    have hg_bound := hcond r hr g (hf.const_mul _) hg_le
    rwa [hmaj, deriv_const_mul_field, norm_mul, norm_inv, norm_real,
      Real.norm_of_nonneg hpos.le, inv_mul_le_iff₀ hpos, mul_one] at hg_bound
  have hne : ({ R : ℝ | R ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ r ∈ Set.Icc (0 : ℝ) R, ∀ f : ℂ → ℂ,
      IsAnalyticOrderOnDisc 1 1 f → (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) →
      ‖deriv (majorantFun f) (r : ℂ)‖ ≤ 1 } : Set ℝ).Nonempty :=
    ⟨0, ⟨le_rfl, zero_lt_one⟩, fun r hr f hf hb ↦ by
      obtain rfl : r = 0 := le_antisymm hr.2 hr.1
      simpa using deriv_norm_le_one_div_one_sub_sq_mul hf hb le_rfl zero_lt_one |>.trans <| by
        have h0 : ‖taylorCoeffZero f 1‖ ≤ 1 := by
          obtain ⟨_, hg_coeff, hg_le⟩ := shiftOp_neg_self_isAnalyticOnDisc_and_norm_le hf hb
          have h0_le : ‖shiftOp 1 (-(1 : ℤ)) f 0‖ ≤ 1 := hg_le 0 (mem_ball_self one_pos)
          have hc0 := hg_coeff 0
          rw [Nat.zero_add] at hc0
          rw [← taylorCoeffZero_zero (shiftOp 1 (-(1 : ℤ)) f),
            show (-(1 : ℤ)) = -((1 : ℕ) : ℤ) from rfl, hc0] at h0_le
          exact h0_le
        simpa using h0⟩
  exact csSup_le_csSup ⟨1, fun _ h ↦ h.1.2.le⟩ hne hsub

/-- **Goluzin (1945), `main.tex:695`**: `bohrRadius id deriv 1 1 1 = 1 - Real.sqrt (2 / 3)`. -/
theorem bohrRadius_id_one_deriv_eq : bohrRadius id deriv 1 1 1 = 1 - Real.sqrt (2 / 3) := by
  set R0 : ℝ := 1 - Real.sqrt (2 / 3)
  have hR0_pos : 0 < R0 := by
    dsimp only [R0]
    linarith [(Real.sqrt_lt' one_pos).mpr (by norm_num : (2 / 3 : ℝ) < 1 ^ 2)]
  have hR0_lt : R0 < 1 := by
    dsimp only [R0]; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2 / 3)]
  have hlo : R0 ≤ bohrRadius id deriv 1 1 1 := by
    rw [bohrRadius_def]
    refine le_csSup ⟨1, fun _ h ↦ h.1.2.le⟩ ⟨⟨hR0_pos.le, hR0_lt⟩, fun r hr f hf hb ↦ ?_⟩
    set a : ℝ := ‖taylorCoeffZero f 1‖
    have ha1 : a ≤ 1 := by
      obtain ⟨_, hg_coeff, hg_le⟩ := shiftOp_neg_self_isAnalyticOnDisc_and_norm_le hf hb
      have h0_le : ‖shiftOp 1 (-(1 : ℤ)) f 0‖ ≤ 1 := hg_le 0 (mem_ball_self one_pos)
      have hc0 := hg_coeff 0
      rw [Nat.zero_add] at hc0
      rw [← taylorCoeffZero_zero (shiftOp 1 (-(1 : ℤ)) f),
        show (-(1 : ℤ)) = -((1 : ℕ) : ℤ) from rfl, hc0] at h0_le
      exact h0_le
    rcases eq_or_lt_of_le ha1 with ha_eq | ha_lt
    · have hbd := deriv_norm_le_one_div_one_sub_sq_mul hf hb hr.1 (hr.2.trans_lt hR0_lt)
      change ‖deriv (majorantFun f) (r : ℂ)‖ ≤
        a + (1 / (1 - r) ^ 2 - 1) * (1 - a ^ 2) at hbd
      simpa [ha_eq] using hbd
    · have hr_le : r ≤ derivBohrLowerBound a :=
        hr.2.trans (derivBohrLowerBound_gt_one_sub_sqrt_two_thirds ⟨norm_nonneg _, ha_lt⟩).le
      exact (deriv_norm_le_one_div_one_sub_sq_mul hf hb hr.1 (hr.2.trans_lt hR0_lt)).trans
        (add_one_sub_sq_mul_le_one_of_le_derivBohrLowerBound ⟨norm_nonneg _, ha_lt⟩ hr_le)
  have hhi : bohrRadius id deriv 1 1 1 ≤ R0 := by
    have hc : ContinuousAt (fun x : ℝ ↦ (1 - Real.sqrt ((1 + x) / (1 + 2 * x))) / x) 1 := by
      have hsub : ContinuousAt (fun x : ℝ ↦ (1 + x) / (1 + 2 * x)) 1 :=
        (continuousAt_const.add continuousAt_id).div
          (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) (by norm_num)
      have hsqrt : ContinuousAt (fun x : ℝ ↦ Real.sqrt ((1 + x) / (1 + 2 * x))) 1 :=
        Real.continuous_sqrt.continuousAt.comp hsub
      exact (continuousAt_const.sub hsqrt).div continuousAt_id one_ne_zero
    have htend : Tendsto derivBohrUpperBound (𝓝[<] (1 : ℝ)) (𝓝 R0) := by
      rw [derivBohrUpperBound_def]
      have hev : (1 - Real.sqrt ((1 + (1 : ℝ)) / (1 + 2 * 1))) / 1 = R0 := by norm_num [R0]
      simpa only [hev] using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with a ha
    exact (bohrRadius_id_one_deriv_le_bohrRadiusInit a).trans
      (bohrRadiusInit_le_derivBohrUpperBound ha)
  exact le_antisymm hhi hlo

/-- **Subscript-omission erratum (`main.tex:695`)**: on `H_0(𝔻)` (`id_0`),
`bohrRadius id deriv 0 1 1 = 0`. -/
theorem bohrRadius_id_zero_deriv_eq_zero : bohrRadius id deriv 0 1 1 = 0 := by
  rw [bohrRadius_def]
  have hle0 : ∀ R ∈ { R : ℝ | R ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ r ∈ Set.Icc (0 : ℝ) R, ∀ f : ℂ → ℂ,
      IsAnalyticOrderOnDisc 0 1 f → (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) →
      ‖deriv (majorantFun f) (r : ℂ)‖ ≤ 1 }, R ≤ 0 := by
    rintro R ⟨⟨hR0, hR1⟩, hcond⟩
    by_contra hR_pos; push Not at hR_pos
    obtain ⟨f, hf, hbdd, hsup, _, hfn⟩ :=
      exists_isAnalyticOrderOnDisc_extremal_moebius 0 ⟨hR0, hR1⟩
    have hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1 := fun z hz ↦
      (norm_le_discSupNorm hbdd hz).trans hsup.le
    have hle := hcond R ⟨hR0, le_rfl⟩ f hf hb
    rw [norm_deriv_majorantFun_ofReal_eq (isAnalyticOrderOnDisc_zero.mp hf) hR0 hR1] at hle
    have hR2_lt : R ^ 2 < 1 := by nlinarith
    have hgeom := hasSum_add_one_mul_pow (sq_nonneg R) hR2_lt
    have hval : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ * R ^ n)
        ((1 - R ^ 2)⁻¹) := by
      have hmul := hgeom.mul_left (1 - R ^ 2)
      have h1R2 : 1 - R ^ 2 ≠ 0 := by nlinarith
      rw [show (1 - R ^ 2) * (1 / (1 - R ^ 2) ^ 2) = (1 - R ^ 2)⁻¹ by field_simp [h1R2]] at hmul
      refine hmul.congr_fun fun n ↦ ?_
      have hn := hfn n; rw [Nat.add_zero] at hn
      rw [hn, ← pow_mul R 2 n, mul_comm 2 n]; ring
    rw [hval.tsum_eq, inv_le_one_iff₀] at hle
    rcases hle with hle | hle <;> nlinarith
  exact le_antisymm (Real.sSup_le hle0 le_rfl) (Real.sSup_nonneg fun _ h ↦ h.1.1)

/-- Literal `id_0` reading of `main.tex:695` (`R_{id → ∂} = 1 - √(2 / 3)`) fails because
`bohrRadius id deriv 0 1 1 = 0`. -/
theorem not_bohrRadius_id_zero_deriv_eq :
    bohrRadius id deriv 0 1 1 ≠ 1 - Real.sqrt (2 / 3) := by
  rw [bohrRadius_id_zero_deriv_eq_zero]
  have hlt : Real.sqrt (2 / 3) < 1 := (Real.sqrt_lt' one_pos).mpr (by norm_num)
  linarith

end DerivativeBohrClassical

end Papers.arxiv_2503_16313
