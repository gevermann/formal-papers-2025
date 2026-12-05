module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Volkov, Oleksandr Volkov, Nataliia
   Voinalovych, "Mixed exponential statistical structures and their approximation operators",
   arXiv:2512.07870, https://arxiv.org/abs/2512.07870. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Statistical Structures B (Section 2 of arXiv:2512.07870)

Formalizes Section 2 ("Statistical Structures B") of Volkov, Volkov, and Voinalovych (2025):
- differential definition of statistical structure **B** (`StatisticalStructureB`, eq. `(1)`),
- impossibility of covariance characteristics `b(x) = 1` on `ℝ` and `b(x) = x ^ 2` on `(0, ∞)`,
- power-series generator construction (`PowerSeriesGeneratorB`, eqs. `(2)-(3)`),
- Fisher information `I(x) = n / b(x)` (`fisherInformationB_eq`),
- central-moment recurrence `β_{m+1}(x) = b(x) (β_m'(x) + n m β_{m-1}(x))` (`centralMomentB_succ`),
- leading-order asymptotic expansion of `β_m(x)` (`centralMomentB_asymptotic_even`, `_odd`).

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2512_07870

@[expose] public section

/-- Statistical structure **B** with parameter domain `domain`, probabilities `prob n k x`
(`b_{n,k}(x)`), derivatives `probDeriv n k x`, and covariance characteristic `covChar x` (`b(x)`),
satisfying `b(x) d/dx b_{n,k}(x) = (k - n x) b_{n,k}(x)` (`matstud__6_.tex:103-107`, eq. `(1)`). -/
structure StatisticalStructureB where
  /-- Parameter domain `X ⊆ ℝ` on which the discrete probabilities are defined. -/
  domain : Set ℝ
  domain_nonempty : domain.Nonempty
  domain_open : IsOpen domain
  /-- Discrete probability masses `b_{n,k}(x)` indexed by `(n, k, x)`. -/
  prob : ℕ → ℕ → ℝ → ℝ
  /-- Partial derivative `d/dx b_{n,k}(x)` on `domain`. -/
  probDeriv : ℕ → ℕ → ℝ → ℝ
  /-- Nonnegative covariance characteristic `b(x)` on `domain`. -/
  covChar : ℝ → ℝ
  covChar_nonneg : ∀ {x}, x ∈ domain → 0 ≤ covChar x
  prob_nonneg : ∀ {n k x}, 1 ≤ n → x ∈ domain → 0 ≤ prob n k x
  hasSum_prob_one : ∀ {n x}, 1 ≤ n → x ∈ domain → HasSum (fun k ↦ prob n k x) 1
  hasDerivAt_prob : ∀ {n k x}, 1 ≤ n → x ∈ domain →
    HasDerivAt (fun x' ↦ prob n k x') (probDeriv n k x) x
  ode_eq : ∀ {n k x}, 1 ≤ n → x ∈ domain →
    covChar x * probDeriv n k x = ((k : ℝ) - (n : ℝ) * x) * prob n k x
  summable_moment : ∀ {n x}, 1 ≤ n → x ∈ domain → ∀ m : ℕ,
    Summable (fun k ↦ prob n k x * ((k : ℝ) - (n : ℝ) * x) ^ m)
  hasDerivAt_centralMoment : ∀ {n x}, 1 ≤ n → x ∈ domain → ∀ m : ℕ,
    HasDerivAt (fun x' ↦ ∑' k, prob n k x' * ((k : ℝ) - (n : ℝ) * x') ^ m)
      (∑' k, (probDeriv n k x * ((k : ℝ) - (n : ℝ) * x) ^ m -
        prob n k x * ((m : ℝ) * (n : ℝ) * ((k : ℝ) - (n : ℝ) * x) ^ (m - 1)))) x

/-- Power-series generator data for a statistical structure **B** via
`b_{n,k}(x) = b_k (y(x))^k / (ω(y(x)))^n`, `x = y ω'(y) / ω(y)`, and `b(x) = y(x) / y'(x)`
(`matstud__6_.tex:113-149`, eqs. `(2)-(3)`). -/
structure PowerSeriesGeneratorB where
  /-- Parameter domain `X ⊆ ℝ` on which the inverse parameter `y(x)` is defined. -/
  domain : Set ℝ
  /-- Nonnegative Maclaurin series coefficients `c_k` of `ω(y)`. -/
  coeff : ℕ → ℝ
  coeff_nonneg : ∀ k, 0 ≤ coeff k
  /-- Generating power series `ω(y) = ∑_{k=0}^∞ c_k y^k`. -/
  omega : ℝ → ℝ
  /-- Derivative `ω'(y)` evaluated along `y(x)`. -/
  omegaDeriv : ℝ → ℝ
  /-- Inverse-parameter map `y(x)` solving `y ω'(y) / ω(y) = x`. -/
  invParam : ℝ → ℝ
  /-- Derivative `y'(x)` on `domain`. -/
  invParamDeriv : ℝ → ℝ
  invParam_pos : ∀ {x}, x ∈ domain → 0 < invParam x
  invParamDeriv_ne_zero : ∀ {x}, x ∈ domain → invParamDeriv x ≠ 0
  hasSum_omega : ∀ {x}, x ∈ domain →
    HasSum (fun k ↦ coeff k * (invParam x) ^ k) (omega (invParam x))
  omega_pos : ∀ {x}, x ∈ domain → 0 < omega (invParam x)
  hasDerivAt_omega : ∀ {x}, x ∈ domain →
    HasDerivAt omega (omegaDeriv (invParam x)) (invParam x)
  hasDerivAt_invParam : ∀ {x}, x ∈ domain → HasDerivAt invParam (invParamDeriv x) x
  inv_eq : ∀ {x}, x ∈ domain → invParam x * (omegaDeriv (invParam x) / omega (invParam x)) = x

/-- `k`-th coefficient `b_k` of `(ω(y))^n` (`matstud__6_.tex:123`). -/
def PowerSeriesGeneratorB.nCoeff (G : PowerSeriesGeneratorB) : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => ∑ p ∈ Finset.antidiagonal k, G.nCoeff n p.1 * G.coeff p.2

end

public section

/-- Every probability mass `b_{n,k}(x)` of a statistical structure **B** is bounded above by `1`. -/
theorem StatisticalStructureB.prob_le_one (S : StatisticalStructureB) {n k : ℕ} {x : ℝ}
    (hn : 1 ≤ n) (hx : x ∈ S.domain) : S.prob n k x ≤ 1 := by
  have hs := S.hasSum_prob_one hn hx
  exact (hs.summable.le_tsum k fun j _ ↦ S.prob_nonneg hn hx).trans hs.tsum_eq.le

/-! ### Impossibility Remark (`matstud__6_.tex:110-112`) -/

private theorem not_exists_structureB_of_decay (S : StatisticalStructureB) {x₁ x₀ c : ℝ}
    (hx₁ : x₁ ∈ S.domain) (hx₀ : x₀ ∈ S.domain) (hc : c < 1)
    (hpoint : ∀ k : ℕ, S.prob 1 k x₁ ≤ S.prob 1 k x₀ * c) : False := by
  have hs₁ := S.hasSum_prob_one (le_refl 1) hx₁
  have hs₀ := (S.hasSum_prob_one (le_refl 1) hx₀).mul_right c
  have hle := hs₁.summable.tsum_le_tsum hpoint hs₀.summable
  rw [hs₁.tsum_eq, hs₀.tsum_eq] at hle; linarith

/-- `b(x) = 1` on `ℝ` cannot be the covariance characteristic of a statistical structure **B**
(`matstud__6_.tex:110-112`). -/
theorem not_exists_structureB_const_one :
    ¬ ∃ S : StatisticalStructureB, S.domain = Set.univ ∧ ∀ x, S.covChar x = 1 := by
  rintro ⟨S, hdom, hb⟩
  refine not_exists_structureB_of_decay S (x₁ := -1) (x₀ := 0)
    (by rw [hdom]; trivial) (by rw [hdom]; trivial)
    (Real.exp_lt_one_iff.mpr (by norm_num : -(1 / 2 : ℝ) < 0)) fun k ↦ ?_
  let g : ℝ → ℝ := fun x ↦ S.prob 1 k x * Real.exp (x ^ 2 / 2 - (k : ℝ) * x)
  have hderiv : ∀ x : ℝ, HasDerivAt g 0 x := by
    intro x
    have hx : x ∈ S.domain := by rw [hdom]; trivial
    have harg : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - (k : ℝ) * t) (x - (k : ℝ)) x := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (((2 : ℕ) : ℝ) * x ^ 1 / 2) x :=
        (hasDerivAt_pow 2 x).div_const 2
      have hlin : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * t) ((k : ℝ) * 1) x :=
        (hasDerivAt_id x).const_mul (k : ℝ)
      convert hsq.sub hlin using 1; ring
    have hode : S.probDeriv 1 k x = ((k : ℝ) - x) * S.prob 1 k x := by
      simpa [hb x] using S.ode_eq (le_refl 1) hx (k := k)
    convert (S.hasDerivAt_prob (le_refl 1) hx).mul harg.exp using 1; rw [hode]; ring
  have hconst : g (-1) = g 0 := is_const_of_deriv_eq_zero
    (fun x ↦ (hderiv x).differentiableAt) (fun x ↦ (hderiv x).deriv) (-1) 0
  dsimp [g] at hconst; norm_num at hconst
  rw [show S.prob 1 k (-1) = S.prob 1 k 0 * Real.exp (-(1 / 2 + (k : ℝ))) by
    rw [Real.exp_neg, ← div_eq_mul_inv, eq_div_iff (Real.exp_ne_zero _), hconst]]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]))
    (S.prob_nonneg (le_refl 1) (by rw [hdom]; trivial))

/-- `b(x) = x ^ 2` on `(0, ∞)` cannot be the covariance characteristic of a statistical structure
**B** (`matstud__6_.tex:110-112`). -/
theorem not_exists_structureB_sq :
    ¬ ∃ S : StatisticalStructureB, S.domain = Set.Ioi 0 ∧
      ∀ x ∈ Set.Ioi 0, S.covChar x = x ^ 2 := by
  rintro ⟨S, hdom, hb⟩
  have hconst_pos : ∀ (k : ℕ) {x y : ℝ}, 0 < x → 0 < y →
      S.prob 1 k x * x * Real.exp ((k : ℝ) / x) = S.prob 1 k y * y * Real.exp ((k : ℝ) / y) := by
    intro k x y hx hy
    let h : ℝ → ℝ := fun t ↦ S.prob 1 k t * (t * Real.exp ((k : ℝ) / t))
    have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt h 0 t := by
      intro t ht
      have ht_ne : t ≠ 0 := ht.ne'
      have ht_dom : t ∈ S.domain := by rw [hdom]; exact ht
      have harg : HasDerivAt (fun t' : ℝ ↦ (k : ℝ) / t') (-(k : ℝ) / t ^ 2) t := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id t).inv ht_ne).const_mul (k : ℝ)
      have hfac : HasDerivAt (fun t' : ℝ ↦ t' * Real.exp ((k : ℝ) / t'))
          (1 * Real.exp ((k : ℝ) / t) + t * (Real.exp ((k : ℝ) / t) * (-(k : ℝ) / t ^ 2))) t :=
        (hasDerivAt_id t).mul harg.exp
      have hode : S.probDeriv 1 k t = ((k : ℝ) - t) * S.prob 1 k t / t ^ 2 := by
        have h1 := S.ode_eq (le_refl 1) ht_dom (k := k)
        rw [hb t ht, Nat.cast_one, one_mul] at h1
        field_simp [pow_ne_zero 2 ht_ne] at h1 ⊢; linarith
      convert (S.hasDerivAt_prob (le_refl 1) ht_dom).mul hfac using 1
      rw [hode]; field_simp [ht_ne]; ring
    have heq := Convex.is_const_of_fderivWithin_eq_zero (convex_Ioi (0 : ℝ))
      (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hderiv t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (isOpen_Ioi.uniqueDiffWithinAt ht)]
        simp) hx hy
    dsimp [h] at heq
    linarith [mul_assoc (S.prob 1 k x) x (Real.exp ((k : ℝ) / x)),
      mul_assoc (S.prob 1 k y) y (Real.exp ((k : ℝ) / y))]
  have hp0_one : S.prob 1 0 1 = 0 := by
    by_contra hne
    have hpos : 0 < S.prob 1 0 1 := lt_of_le_of_ne
      (S.prob_nonneg (le_refl 1) (by rw [hdom]; exact zero_lt_one)) (Ne.symm hne)
    have hrel := hconst_pos 0 (half_pos hpos) zero_lt_one
    simp only [Nat.cast_zero, zero_div, Real.exp_zero, mul_one] at hrel
    have hle := S.prob_le_one (k := 0) (le_refl 1) (by rw [hdom]; exact half_pos hpos)
    have heq2 : S.prob 1 0 (S.prob 1 0 1 / 2) = 2 := by
      field_simp [hpos.ne'] at hrel ⊢; linarith
    linarith
  refine not_exists_structureB_of_decay S
    (by rw [hdom]; exact (by norm_num : (0 : ℝ) < 1 / 10))
    (by rw [hdom]; exact zero_lt_one) (by norm_num : (1 / 2 : ℝ) < 1) fun k ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hrel := hconst_pos 0 (by norm_num : (0 : ℝ) < 1 / 10) zero_lt_one
    simp only [Nat.cast_zero, zero_div, Real.exp_zero, mul_one, hp0_one] at hrel
    rw [hp0_one]; linarith
  · have hrel := hconst_pos k (by norm_num : (0 : ℝ) < 1 / 10) zero_lt_one
    rw [show Real.exp ((k : ℝ) / 1) =
        Real.exp ((k : ℝ) / (1 / 10 : ℝ)) * Real.exp (-9 * (k : ℝ)) by
      rw [← Real.exp_add]; congr 1; ring] at hrel
    rw [show S.prob 1 k (1 / 10) = S.prob 1 k 1 * (10 * Real.exp (-9 * (k : ℝ))) by
      field_simp [Real.exp_ne_zero _] at hrel ⊢; linarith]
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hexp3 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
    have hexp9 : (64 : ℝ) ≤ Real.exp 9 := by
      rw [show (9 : ℝ) = (3 : ℕ) * 3 by norm_num, Real.exp_nat_mul]
      calc (64 : ℝ) = (4 : ℝ) ^ 2 * 4 := by norm_num
        _ ≤ Real.exp 3 ^ 2 * Real.exp 3 := by nlinarith [Real.exp_pos (3 : ℝ)]
        _ = Real.exp 3 ^ 3 := by ring
    have h1 : Real.exp (-9 * (k : ℝ)) ≤ (Real.exp 9)⁻¹ := by
      rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith)
    have h2 : (Real.exp 9)⁻¹ ≤ 1 / 64 := by
      rw [inv_le_comm₀ (Real.exp_pos 9) (by norm_num)]; linarith
    exact mul_le_mul_of_nonneg_left (by linarith)
      (S.prob_nonneg (le_refl 1) (by rw [hdom]; exact zero_lt_one))

/-! ### Power-Series Construction (`matstud__6_.tex:113-149`, eqs. `(2)-(3)`) -/

@[simp] theorem PowerSeriesGeneratorB.nCoeff_zero (G : PowerSeriesGeneratorB) (k : ℕ) :
    G.nCoeff 0 k = if k = 0 then 1 else 0 := rfl

@[simp] theorem PowerSeriesGeneratorB.nCoeff_succ (G : PowerSeriesGeneratorB) (n k : ℕ) :
    G.nCoeff (n + 1) k = ∑ p ∈ Finset.antidiagonal k, G.nCoeff n p.1 * G.coeff p.2 := rfl

/-- The power-series coefficients `b_k` of `(ω(y))^n` are non-negative. -/
theorem PowerSeriesGeneratorB.nCoeff_nonneg (G : PowerSeriesGeneratorB) (n k : ℕ) :
    0 ≤ G.nCoeff n k := by
  induction n generalizing k with
  | zero => simp only [nCoeff_zero]; split_ifs <;> norm_num
  | succ n ih => exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (ih p.1) (G.coeff_nonneg p.2)

/-- Power-series identity `∑_{k=0}^∞ b_k (y(x))^k = (ω(y(x)))^n` (`matstud__6_.tex:123`). -/
theorem PowerSeriesGeneratorB.hasSum_nCoeff (G : PowerSeriesGeneratorB) {n : ℕ} {x : ℝ}
    (hx : x ∈ G.domain) :
    HasSum (fun k ↦ G.nCoeff n k * (G.invParam x) ^ k) ((G.omega (G.invParam x)) ^ n) := by
  induction n with
  | zero =>
    simp only [nCoeff_zero, pow_zero]
    convert hasSum_ite_eq 0 (1 : ℝ) using 2 with k
    split_ifs with hk <;> simp [hk]
  | succ n ih =>
    have hy := (G.invParam_pos hx).le
    have hprod := Summable.mul_of_nonneg ih.summable (G.hasSum_omega hx).summable
      (fun k ↦ mul_nonneg (G.nCoeff_nonneg n k) (pow_nonneg hy k))
      (fun k ↦ mul_nonneg (G.coeff_nonneg k) (pow_nonneg hy k))
    let e : (Σ k : ℕ, Finset.antidiagonal k) ≃ ℕ × ℕ :=
      { toFun := fun p ↦ p.2.1
        invFun := fun q ↦ ⟨q.1 + q.2, ⟨q, Finset.mem_antidiagonal.mpr rfl⟩⟩
        left_inv := by rintro ⟨k, ⟨⟨a, b⟩, h⟩⟩; obtain rfl := Finset.mem_antidiagonal.mp h; rfl
        right_inv := fun _ ↦ rfl }
    have hanti := ((Equiv.hasSum_iff e).mpr (ih.mul (G.hasSum_omega hx) hprod)).sigma
      fun k ↦ hasSum_fintype _
    rw [← pow_succ] at hanti
    convert hanti using 1
    ext k
    rw [nCoeff_succ, Finset.sum_mul, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hpow : G.invParam x ^ k = G.invParam x ^ (p.1.1 + p.1.2) :=
      congrArg (G.invParam x ^ ·) (Finset.mem_antidiagonal.mp p.2).symm
    dsimp [e]; rw [hpow, pow_add]; ring

/-- Probability mass `b_{n,k}(x) = b_k (y(x))^k / (ω(y(x)))^n`
(`matstud__6_.tex:138`, eq. `(2)`). -/
@[expose] noncomputable def PowerSeriesGeneratorB.prob (G : PowerSeriesGeneratorB) (n k : ℕ)
    (x : ℝ) : ℝ :=
  G.nCoeff n k * (G.invParam x) ^ k / (G.omega (G.invParam x)) ^ n

/-- Covariance characteristic `b(x) = y(x) / y'(x)` (`matstud__6_.tex:134`). -/
@[expose] noncomputable def PowerSeriesGeneratorB.covChar (G : PowerSeriesGeneratorB) (x : ℝ) : ℝ :=
  G.invParam x / G.invParamDeriv x

/-- `x`-derivative `d/dx b_{n,k}(x)` of the power-series probabilities (`matstud__6_.tex:147`). -/
@[expose] noncomputable def PowerSeriesGeneratorB.probDeriv (G : PowerSeriesGeneratorB) (n k : ℕ)
    (x : ℝ) : ℝ :=
  G.nCoeff n k *
    ((k : ℝ) * (G.invParam x) ^ (k - 1) * G.invParamDeriv x * (G.omega (G.invParam x)) ^ n -
      (G.invParam x) ^ k * ((n : ℝ) * (G.omega (G.invParam x)) ^ (n - 1) *
        (G.omegaDeriv (G.invParam x) * G.invParamDeriv x))) /
    ((G.omega (G.invParam x)) ^ n) ^ 2

/-- Definitional unfolding of `PowerSeriesGeneratorB.prob`. -/
theorem PowerSeriesGeneratorB.prob_def (G : PowerSeriesGeneratorB) (n k : ℕ) (x : ℝ) :
    G.prob n k x = G.nCoeff n k * (G.invParam x) ^ k / (G.omega (G.invParam x)) ^ n := rfl

/-- Definitional unfolding of `PowerSeriesGeneratorB.covChar`. -/
theorem PowerSeriesGeneratorB.covChar_def (G : PowerSeriesGeneratorB) (x : ℝ) :
    G.covChar x = G.invParam x / G.invParamDeriv x := rfl

/-- Definitional unfolding of `PowerSeriesGeneratorB.probDeriv`. -/
theorem PowerSeriesGeneratorB.probDeriv_def (G : PowerSeriesGeneratorB) (n k : ℕ) (x : ℝ) :
    G.probDeriv n k x =
      G.nCoeff n k *
        ((k : ℝ) * (G.invParam x) ^ (k - 1) * G.invParamDeriv x * (G.omega (G.invParam x)) ^ n -
          (G.invParam x) ^ k * ((n : ℝ) * (G.omega (G.invParam x)) ^ (n - 1) *
            (G.omegaDeriv (G.invParam x) * G.invParamDeriv x))) /
        ((G.omega (G.invParam x)) ^ n) ^ 2 := rfl

/-- Non-negativity of `PowerSeriesGeneratorB.prob` on `domain`. -/
theorem PowerSeriesGeneratorB.prob_nonneg (G : PowerSeriesGeneratorB) (n k : ℕ) {x : ℝ}
    (hx : x ∈ G.domain) : 0 ≤ G.prob n k x :=
  div_nonneg (mul_nonneg (G.nCoeff_nonneg n k) (pow_nonneg (G.invParam_pos hx).le k))
    (pow_nonneg (G.omega_pos hx).le n)

/-- Normalization `∑_{k=0}^∞ b_{n,k}(x) = 1` (`matstud__6_.tex:121-138`). -/
theorem PowerSeriesGeneratorB.hasSum_prob_one (G : PowerSeriesGeneratorB) (n : ℕ) {x : ℝ}
    (hx : x ∈ G.domain) : HasSum (fun k ↦ G.prob n k x) 1 := by
  have h := (G.hasSum_nCoeff (n := n) hx).div_const ((G.omega (G.invParam x)) ^ n)
  rwa [div_self (pow_ne_zero n (G.omega_pos hx).ne')] at h

/-- Differentiability of `x ↦ b_{n,k}(x)` for the power-series construction. -/
theorem PowerSeriesGeneratorB.hasDerivAt_prob (G : PowerSeriesGeneratorB) (n k : ℕ) {x : ℝ}
    (hx : x ∈ G.domain) : HasDerivAt (fun x' ↦ G.prob n k x') (G.probDeriv n k x) x := by
  have hy := G.hasDerivAt_invParam hx
  have hom := (G.hasDerivAt_omega hx).comp x hy
  convert ((hy.pow k).const_mul (G.nCoeff n k)).div (hom.pow n)
    (pow_ne_zero n (G.omega_pos hx).ne') using 1
  · rfl
  · rw [PowerSeriesGeneratorB.probDeriv.eq_def]; dsimp; ring

/-- Verification of `b(x) b'_{n,k}(x) = (k - n x) b_{n,k}(x)` via the logarithmic derivative
identity (`matstud__6_.tex:140-149`, eq. `(1)`). -/
theorem PowerSeriesGeneratorB.ode_eq (G : PowerSeriesGeneratorB) (n k : ℕ) {x : ℝ}
    (hx : x ∈ G.domain) :
    G.covChar x * G.probDeriv n k x = ((k : ℝ) - (n : ℝ) * x) * G.prob n k x := by
  by_cases hc : G.nCoeff n k = 0
  · rw [PowerSeriesGeneratorB.prob, PowerSeriesGeneratorB.probDeriv, hc]; simp
  · have hc_pos : 0 < G.nCoeff n k := lt_of_le_of_ne (G.nCoeff_nonneg n k) (Ne.symm hc)
    have hy_pos := G.invParam_pos hx
    have hom_pos := G.omega_pos hx
    have hprob_pos : 0 < G.prob n k x :=
      div_pos (mul_pos hc_pos (pow_pos hy_pos k)) (pow_pos hom_pos n)
    have hy_deriv : HasDerivAt G.invParam (G.invParamDeriv x) x := G.hasDerivAt_invParam hx
    have hom_deriv : HasDerivAt (fun x' ↦ G.omega (G.invParam x'))
        (G.omegaDeriv (G.invParam x) * G.invParamDeriv x) x :=
      (G.hasDerivAt_omega hx).comp x hy_deriv
    let L : ℝ → ℝ := fun x' ↦
      Real.log (G.nCoeff n k) + (k : ℝ) * Real.log (G.invParam x') -
        (n : ℝ) * Real.log (G.omega (G.invParam x'))
    have hlog_rhs : HasDerivAt L
        ((k : ℝ) * (G.invParamDeriv x / G.invParam x) -
          (n : ℝ) * (G.omegaDeriv (G.invParam x) * G.invParamDeriv x /
            G.omega (G.invParam x))) x := by
      convert ((hasDerivAt_const x (Real.log (G.nCoeff n k))).add
        ((hy_deriv.log hy_pos.ne').const_mul (k : ℝ))).sub
        ((hom_deriv.log hom_pos.ne').const_mul (n : ℝ)) using 1; ring
    have hev : (fun x' ↦ Real.log (G.prob n k x')) =ᶠ[nhds x] L := by
      filter_upwards [hy_deriv.continuousAt.eventually (Ioi_mem_nhds hy_pos),
        hom_deriv.continuousAt.eventually (Ioi_mem_nhds hom_pos)] with x' hy' hom'
      rw [PowerSeriesGeneratorB.prob]; dsimp [L]
      rw [Real.log_div (mul_pos hc_pos (pow_pos hy' k)).ne' (pow_pos hom' n).ne',
        Real.log_mul hc_pos.ne' (pow_pos hy' k).ne', Real.log_pow, Real.log_pow]
    have hlog_eq :=
      (((G.hasDerivAt_prob n k hx).log hprob_pos.ne').congr_of_eventuallyEq hev.symm).unique
        hlog_rhs
    have hyd_ne := G.invParamDeriv_ne_zero hx
    rw [PowerSeriesGeneratorB.covChar]
    calc G.invParam x / G.invParamDeriv x * G.probDeriv n k x
        = (G.invParam x / G.invParamDeriv x) * (G.probDeriv n k x / G.prob n k x) *
            G.prob n k x := by field_simp [hyd_ne, hprob_pos.ne']
      _ = ((k : ℝ) - (n : ℝ) *
            (G.invParam x * (G.omegaDeriv (G.invParam x) / G.omega (G.invParam x)))) *
            G.prob n k x := by rw [hlog_eq]; field_simp [hyd_ne, hy_pos.ne', hom_pos.ne']
      _ = ((k : ℝ) - (n : ℝ) * x) * G.prob n k x := by rw [G.inv_eq hx]

/-! ### Lemma 2: Central-Moment Recurrence (`matstud__6_.tex:165-181`, eq. `(4)`) -/

/-- `m`-th central moment `β_m(x) = ∑_{k=0}^∞ b_{n,k}(x) (k - n x)^m`
(`matstud__6_.tex:165-172`). -/
@[expose] noncomputable def centralMomentB (S : StatisticalStructureB) (n m : ℕ) (x : ℝ) : ℝ :=
  ∑' k, S.prob n k x * ((k : ℝ) - (n : ℝ) * x) ^ m

/-- Definitional unfolding of `centralMomentB`. -/
theorem centralMomentB_def (S : StatisticalStructureB) (n m : ℕ) (x : ℝ) :
    centralMomentB S n m x = ∑' k, S.prob n k x * ((k : ℝ) - (n : ℝ) * x) ^ m := rfl

/-- Zeroth central moment `β_0(x) = 1` (`matstud__6_.tex:167`). -/
theorem centralMomentB_zero (S : StatisticalStructureB) {n : ℕ} {x : ℝ}
    (hn : 1 ≤ n) (hx : x ∈ S.domain) : centralMomentB S n 0 x = 1 := by
  simp only [centralMomentB, pow_zero, mul_one]; exact (S.hasSum_prob_one hn hx).tsum_eq

/-- First central moment `β_1(x) = 0` (`matstud__6_.tex:167`). -/
theorem centralMomentB_one (S : StatisticalStructureB) {n : ℕ} {x : ℝ}
    (hn : 1 ≤ n) (hx : x ∈ S.domain) : centralMomentB S n 1 x = 0 := by
  have hev : (fun x' ↦ ∑' k, S.prob n k x' * ((k : ℝ) - (n : ℝ) * x') ^ 0) =ᶠ[nhds x]
      fun _ : ℝ ↦ (1 : ℝ) := by
    filter_upwards [S.domain_open.mem_nhds hx] with x' hx'; exact centralMomentB_zero S hn hx'
  have hsum_deriv : (∑' k, S.probDeriv n k x) = 0 := by
    simpa using ((S.hasDerivAt_centralMoment hn hx 0).congr_of_eventuallyEq hev.symm).unique
      (hasDerivAt_const x (1 : ℝ))
  have hterm : (fun k : ℕ ↦ S.prob n k x * ((k : ℝ) - (n : ℝ) * x) ^ 1) =
      fun k : ℕ ↦ S.covChar x * S.probDeriv n k x := by
    ext k; rw [pow_one, mul_comm, ← S.ode_eq hn hx]
  rw [centralMomentB, hterm, tsum_mul_left, hsum_deriv, mul_zero]

/-- Central-moment recurrence `β_{m+1}(x) = b(x) (dβ_m(x)/dx + n m β_{m-1}(x))`
(`matstud__6_.tex:166-181`, eq. `(4)`). -/
theorem centralMomentB_succ (S : StatisticalStructureB) {n : ℕ} {x : ℝ}
    (hn : 1 ≤ n) (hx : x ∈ S.domain) (m : ℕ) :
    centralMomentB S n (m + 1) x =
      S.covChar x *
        (deriv (centralMomentB S n m) x + (n : ℝ) * (m : ℝ) * centralMomentB S n (m - 1) x) := by
  by_cases hb : S.covChar x = 0
  · rw [hb, zero_mul, centralMomentB]
    have hzero : (fun k : ℕ ↦ S.prob n k x * ((k : ℝ) - (n : ℝ) * x) ^ (m + 1)) =
        fun _ : ℕ ↦ (0 : ℝ) := by
      ext k
      have hode : ((k : ℝ) - (n : ℝ) * x) * S.prob n k x = 0 := by
        rw [← S.ode_eq hn hx, hb, zero_mul]
      calc S.prob n k x * ((k : ℝ) - (n : ℝ) * x) ^ (m + 1)
          = (((k : ℝ) - (n : ℝ) * x) * S.prob n k x) * ((k : ℝ) - (n : ℝ) * x) ^ m := by
            rw [pow_succ']; ring
        _ = 0 := by rw [hode, zero_mul]
    rw [hzero, tsum_zero]
  · have hderiv_eq : deriv (centralMomentB S n m) x =
        ∑' k, (S.probDeriv n k x * ((k : ℝ) - (n : ℝ) * x) ^ m -
          S.prob n k x * ((m : ℝ) * (n : ℝ) * ((k : ℝ) - (n : ℝ) * x) ^ (m - 1))) :=
      (S.hasDerivAt_centralMoment hn hx m).deriv
    let a : ℕ → ℝ := fun k ↦ S.probDeriv n k x * ((k : ℝ) - (n : ℝ) * x) ^ m
    let b : ℕ → ℝ := fun k ↦
      S.prob n k x * ((m : ℝ) * (n : ℝ) * ((k : ℝ) - (n : ℝ) * x) ^ (m - 1))
    have ha_eq : a = fun k ↦
        (S.covChar x)⁻¹ * (S.prob n k x * ((k : ℝ) - (n : ℝ) * x) ^ (m + 1)) := by
      ext k; dsimp [a]
      have hp : S.probDeriv n k x =
          (S.covChar x)⁻¹ * (((k : ℝ) - (n : ℝ) * x) * S.prob n k x) := by
        rw [← S.ode_eq hn hx, inv_mul_cancel_left₀ hb]
      rw [hp, pow_succ']; ring
    have hb_eq : b = fun k ↦
        ((n : ℝ) * (m : ℝ)) * (S.prob n k x * ((k : ℝ) - (n : ℝ) * x) ^ (m - 1)) := by
      ext k; dsimp [b]; ring
    rw [hderiv_eq,
      (by rw [ha_eq]; exact (S.summable_moment hn hx (m + 1)).mul_left _ : Summable a).tsum_sub
      (by rw [hb_eq]; exact (S.summable_moment hn hx (m - 1)).mul_left _ : Summable b),
      ha_eq, hb_eq, tsum_mul_left, tsum_mul_left]
    simp only [centralMomentB]
    have hcancel := mul_inv_cancel_left₀ hb
      (∑' k, S.prob n k x * ((k : ℝ) - (n : ℝ) * x) ^ (m + 1))
    linarith

/-- Second central moment `β_2(x) = n b(x)` (`matstud__6_.tex:135, 162`). -/
theorem centralMomentB_two (S : StatisticalStructureB) {n : ℕ} {x : ℝ}
    (hn : 1 ≤ n) (hx : x ∈ S.domain) : centralMomentB S n 2 x = (n : ℝ) * S.covChar x := by
  have h := centralMomentB_succ S hn hx 1
  have hev : centralMomentB S n 1 =ᶠ[nhds x] fun _ : ℝ ↦ (0 : ℝ) := by
    filter_upwards [S.domain_open.mem_nhds hx] with x' hx'; exact centralMomentB_one S hn hx'
  rw [hev.deriv_eq, deriv_const, Nat.cast_one, Nat.sub_self, centralMomentB_zero S hn hx] at h
  linarith

/-- Summability of `k * b_{n,k}(x)` for a statistical structure **B**. -/
theorem StatisticalStructureB.summable_mul_prob (S : StatisticalStructureB) {n : ℕ} {x : ℝ}
    (hn : 1 ≤ n) (hx : x ∈ S.domain) :
    Summable (fun k : ℕ ↦ (k : ℝ) * S.prob n k x) := by
  have h1 := S.summable_moment hn hx 1
  have h0 := (S.hasSum_prob_one hn hx).summable.mul_left ((n : ℝ) * x)
  refine (h1.add h0).congr fun k ↦ ?_
  ring

/-- First moment `∑_{k=0}^∞ k b_{n,k}(x) = n x` (`matstud__6_.tex:134`). -/
theorem StatisticalStructureB.tsum_mul_prob (S : StatisticalStructureB) {n : ℕ} {x : ℝ}
    (hn : 1 ≤ n) (hx : x ∈ S.domain) :
    (∑' k : ℕ, (k : ℝ) * S.prob n k x) = (n : ℝ) * x := by
  have h1 : (∑' k : ℕ, S.prob n k x * ((k : ℝ) - (n : ℝ) * x)) = 0 := by
    simpa [centralMomentB_def] using centralMomentB_one S hn hx
  have hsum : Summable (fun k : ℕ ↦ S.prob n k x * ((k : ℝ) - (n : ℝ) * x)) := by
    simpa using S.summable_moment hn hx 1
  have h0 := (S.hasSum_prob_one hn hx).summable.mul_left ((n : ℝ) * x)
  have hfn : (fun k : ℕ ↦ (k : ℝ) * S.prob n k x) =
      fun k ↦ S.prob n k x * ((k : ℝ) - (n : ℝ) * x) + (n : ℝ) * x * S.prob n k x := by
    ext k; ring
  rw [hfn, hsum.tsum_add h0, h1, zero_add, tsum_mul_left, (S.hasSum_prob_one hn hx).tsum_eq,
    mul_one]

/-- Vanishing centered linear sum `∑_{k=0}^∞ (k - n x) b_{n,k}(x) = 0` (`matstud__6_.tex:397`). -/
theorem StatisticalStructureB.tsum_sub_mul_prob (S : StatisticalStructureB) {n : ℕ} {x : ℝ}
    (hn : 1 ≤ n) (hx : x ∈ S.domain) :
    (∑' k : ℕ, ((k : ℝ) - (n : ℝ) * x) * S.prob n k x) = 0 := by
  have h1 := centralMomentB_one S hn hx
  rw [centralMomentB_def] at h1
  simpa only [pow_one, mul_comm] using h1

/-! ### Lemma 1: Fisher Information (`matstud__6_.tex:151-163`) -/

/-- Fisher information `I(x) = ∑_{k=0}^∞ (d/dx log b_{n,k}(x))^2 b_{n,k}(x)`
(`matstud__6_.tex:152-161`). -/
@[expose] noncomputable def fisherInformationB (S : StatisticalStructureB) (n : ℕ) (x : ℝ) : ℝ :=
  ∑' k, if S.prob n k x = 0 then 0 else (S.probDeriv n k x / S.prob n k x) ^ 2 * S.prob n k x

/-- Definitional unfolding of `fisherInformationB`. -/
theorem fisherInformationB_def (S : StatisticalStructureB) (n : ℕ) (x : ℝ) :
    fisherInformationB S n x =
      ∑' k, if S.prob n k x = 0 then 0 else
        (S.probDeriv n k x / S.prob n k x) ^ 2 * S.prob n k x := rfl

/-- Lemma 1: For `1 ≤ n`, `x ∈ S.domain`, and `0 < b(x)`, `I(x) = n / b(x)`
(`matstud__6_.tex:151-163`). -/
theorem fisherInformationB_eq (S : StatisticalStructureB) {n : ℕ} {x : ℝ}
    (hn : 1 ≤ n) (hx : x ∈ S.domain) (hb : 0 < S.covChar x) :
    fisherInformationB S n x = (n : ℝ) / S.covChar x := by
  have hb_ne := hb.ne'
  have hterm : (fun k : ℕ ↦
      if S.prob n k x = 0 then 0 else (S.probDeriv n k x / S.prob n k x) ^ 2 * S.prob n k x) =
      fun k : ℕ ↦ (S.covChar x)⁻¹ ^ 2 * (S.prob n k x * ((k : ℝ) - (n : ℝ) * x) ^ 2) := by
    ext k; split_ifs with hp
    · simp [hp]
    · have hode := S.ode_eq hn hx (k := k)
      have hdiv : S.probDeriv n k x / S.prob n k x = ((k : ℝ) - (n : ℝ) * x) / S.covChar x := by
        field_simp [hb_ne, hp] at hode ⊢; linarith
      rw [hdiv]; field_simp [hb_ne]
  rw [fisherInformationB, hterm, tsum_mul_left]
  change (S.covChar x)⁻¹ ^ 2 * centralMomentB S n 2 x = (n : ℝ) / S.covChar x
  rw [centralMomentB_two S hn hx]; field_simp [hb_ne]

/-! ### Corollary 1: Asymptotic Expansion of Central Moments (`matstud__6_.tex:183-198`) -/

/-- Leading asymptotic coefficient `c_m` of the `m`-th central moment
(`matstud__6_.tex:192-196`). -/
noncomputable def leadingCoeffB (m : ℕ) : ℝ :=
  if Even m then ((m - 1).doubleFactorial : ℝ)
  else (1 / 2 : ℝ) * ((2 * (m / 2)).doubleFactorial : ℝ) *
    ∑ i ∈ Finset.range (m / 2),
      (((2 * i + 1).doubleFactorial : ℝ) / ((2 * i).doubleFactorial : ℝ))

@[simp] theorem leadingCoeffB_even (r : ℕ) :
    leadingCoeffB (2 * r) = ((2 * r - 1).doubleFactorial : ℝ) := by simp [leadingCoeffB]

@[simp] theorem leadingCoeffB_odd (r : ℕ) :
    leadingCoeffB (2 * r + 1) = (1 / 2 : ℝ) * ((2 * r).doubleFactorial : ℝ) *
      ∑ i ∈ Finset.range r,
        (((2 * i + 1).doubleFactorial : ℝ) / ((2 * i).doubleFactorial : ℝ)) := by
  simp [leadingCoeffB, Nat.not_even_two_mul_add_one r, show (2 * r + 1) / 2 = r by omega]

private theorem leadingCoeffB_even_succ (r : ℕ) :
    leadingCoeffB (2 * (r + 1)) = ((2 * r + 1 : ℝ) * leadingCoeffB (2 * r)) := by
  rw [leadingCoeffB_even, leadingCoeffB_even]
  rcases r with _ | r
  · norm_num
  · rw [show 2 * (r + 1 + 1) - 1 = (2 * r + 1) + 2 by omega,
      show 2 * (r + 1) - 1 = 2 * r + 1 by omega, Nat.doubleFactorial_add_two]; push_cast; ring

private theorem leadingCoeffB_odd_succ (r : ℕ) :
    leadingCoeffB (2 * (r + 1) + 1) =
      (r + 1 : ℝ) * leadingCoeffB (2 * (r + 1)) +
        (2 * (r + 1) : ℝ) * leadingCoeffB (2 * r + 1) := by
  rw [leadingCoeffB_odd, leadingCoeffB_even, leadingCoeffB_odd, Finset.sum_range_succ,
    show 2 * (r + 1) - 1 = 2 * r + 1 by omega,
    show (((2 * (r + 1)).doubleFactorial : ℝ)) =
      (2 * r + 2 : ℝ) * ((2 * r).doubleFactorial : ℝ) by
      rw [show 2 * (r + 1) = 2 * r + 2 by omega, Nat.doubleFactorial_add_two]; push_cast; ring]
  field_simp [Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos (2 * r)).ne']; ring

/-- Polynomial coefficient `P_{m,j}(x)` of `n^j` in `β_m(x) = ∑_{j=0}^{⌊m/2⌋} n^j P_{m,j}(x)`. -/
noncomputable def momentPolyCoeffB (S : StatisticalStructureB) : ℕ → ℕ → ℝ → ℝ
  | 0, j, _ => if j = 0 then 1 else 0
  | 1, _, _ => 0
  | m + 2, j, x =>
    S.covChar x *
      (deriv (momentPolyCoeffB S (m + 1) j) x +
        if 1 ≤ j then (m + 1 : ℝ) * momentPolyCoeffB S m (j - 1) x else 0)

private theorem contDiffOn_momentPolyCoeffB (S : StatisticalStructureB)
    (hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) S.covChar S.domain) :
    ∀ m j : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (momentPolyCoeffB S m j) S.domain := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro j
    rcases m with _ | _ | m
    · rw [show momentPolyCoeffB S 0 j = fun _ ↦ if j = 0 then 1 else 0 by
        ext x; rw [momentPolyCoeffB.eq_def]]
      split_ifs <;> exact contDiffOn_const
    · rw [show momentPolyCoeffB S 1 j = fun _ ↦ 0 by ext x; rw [momentPolyCoeffB.eq_def]]
      exact contDiffOn_const
    · have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (deriv (momentPolyCoeffB S (m + 1) j)) S.domain :=
        ContDiffOn.deriv_of_isOpen (ih (m + 1) (by omega) j) S.domain_open (by simp)
      have h2 : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun x ↦ if 1 ≤ j then (m + 1 : ℝ) * momentPolyCoeffB S m (j - 1) x else 0)
          S.domain := by
        split_ifs
        · exact contDiffOn_const.mul (ih m (by omega) (j - 1))
        · exact contDiffOn_const
      exact hsmooth.mul (h1.add h2)

private theorem momentPolyCoeffB_eq_zero_of_gt (S : StatisticalStructureB) :
    ∀ m j : ℕ, m / 2 < j → momentPolyCoeffB S m j = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro j hj
    rcases m with _ | _ | m
    · ext x; rw [momentPolyCoeffB]; simp [show j ≠ 0 by omega]
    · ext x; rw [momentPolyCoeffB]; rfl
    · ext x; rw [momentPolyCoeffB]
      rw [ih (m + 1) (by omega) j (by omega), Pi.zero_def, deriv_const, zero_add]
      split_ifs with h1
      · rw [ih m (by omega) (j - 1) (by omega)]; simp
      · simp

/-- Exact polynomial expansion `β_m(x) = ∑_{j=0}^{⌊m/2⌋} n^j P_{m,j}(x)` in `n`. -/
theorem centralMomentB_eq_sum_momentPolyCoeffB (S : StatisticalStructureB)
    (hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) S.covChar S.domain) :
    ∀ (m : ℕ) {n : ℕ} {x : ℝ}, 1 ≤ n → x ∈ S.domain →
      centralMomentB S n m x =
        ∑ j ∈ Finset.range (m / 2 + 1), (n : ℝ) ^ j * momentPolyCoeffB S m j x := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro n x hn hx
    rcases m with _ | _ | m
    · rw [centralMomentB_zero S hn hx]; simp [momentPolyCoeffB]
    · rw [centralMomentB_one S hn hx]; simp [momentPolyCoeffB]
    · rw [centralMomentB_succ S hn hx (m + 1)]
      have hev : centralMomentB S n (m + 1) =ᶠ[nhds x]
          fun x' ↦ ∑ j ∈ Finset.range ((m + 1) / 2 + 1),
            (n : ℝ) ^ j * momentPolyCoeffB S (m + 1) j x' := by
        filter_upwards [S.domain_open.mem_nhds hx] with x' hx'; exact ih (m + 1) (by omega) hn hx'
      have hdiff : ∀ j ∈ Finset.range ((m + 1) / 2 + 1),
          DifferentiableAt ℝ (fun x' ↦ (n : ℝ) ^ j * momentPolyCoeffB S (m + 1) j x') x :=
        fun j _ ↦ ((contDiffOn_momentPolyCoeffB S hsmooth (m + 1) j).differentiableOn
          (by simp) x hx |>.differentiableAt (S.domain_open.mem_nhds hx)).const_mul _
      rw [hev.deriv_eq, deriv_fun_sum hdiff]
      have hderiv_sum :
          (∑ j ∈ Finset.range ((m + 1) / 2 + 1),
            deriv (fun x' ↦ (n : ℝ) ^ j * momentPolyCoeffB S (m + 1) j x') x) =
          ∑ j ∈ Finset.range ((m + 2) / 2 + 1),
            (n : ℝ) ^ j * deriv (momentPolyCoeffB S (m + 1) j) x := by
        rw [Finset.sum_congr rfl fun j _ ↦ by rw [deriv_const_mul_field]]
        by_cases hle : (m + 1) / 2 + 1 = (m + 2) / 2 + 1
        · rw [hle]
        · symm
          rw [show (m + 2) / 2 + 1 = ((m + 1) / 2 + 1) + 1 by omega, Finset.sum_range_succ,
            momentPolyCoeffB_eq_zero_of_gt S (m + 1) ((m + 1) / 2 + 1) (by omega),
            Pi.zero_def, deriv_const, mul_zero, add_zero]
      rw [hderiv_sum, Nat.add_sub_cancel, ih m (by omega) hn hx]
      have hshift : (n : ℝ) * ((m + 1 : ℕ) : ℝ) *
          (∑ j ∈ Finset.range (m / 2 + 1), (n : ℝ) ^ j * momentPolyCoeffB S m j x) =
          ∑ j ∈ Finset.range ((m + 2) / 2 + 1),
            (n : ℝ) ^ j *
              (if 1 ≤ j then (m + 1 : ℝ) * momentPolyCoeffB S m (j - 1) x else 0) := by
        symm
        rw [show (m + 2) / 2 + 1 = (m / 2 + 1) + 1 by omega, Finset.sum_range_succ',
          show (n : ℝ) ^ 0 *
            (if 1 ≤ (0 : ℕ) then (m + 1 : ℝ) * momentPolyCoeffB S m (0 - 1) x else 0) = 0 by
            simp, add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]; rw [pow_succ']; push_cast; ring
      rw [hshift, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [momentPolyCoeffB]; ring

private theorem momentPolyCoeffB_even_odd (S : StatisticalStructureB)
    (hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) S.covChar S.domain) :
    ∀ r : ℕ,
      (∀ x ∈ S.domain,
        momentPolyCoeffB S (2 * r) r x = leadingCoeffB (2 * r) * (S.covChar x) ^ r) ∧
      (∀ x ∈ S.domain,
        momentPolyCoeffB S (2 * r + 1) r x =
          leadingCoeffB (2 * r + 1) * (S.covChar x) ^ r * deriv S.covChar x) := by
  intro r
  induction r with
  | zero =>
    refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_⟩
    · simp [momentPolyCoeffB, show leadingCoeffB 0 = 1 by simpa using leadingCoeffB_even 0]
    · simp [momentPolyCoeffB, show leadingCoeffB 1 = 0 by simpa using leadingCoeffB_odd 0]
  | succ r ih =>
    rcases ih with ⟨ih_even, ih_odd⟩
    have heven_next : ∀ x ∈ S.domain,
        momentPolyCoeffB S (2 * (r + 1)) (r + 1) x =
          leadingCoeffB (2 * (r + 1)) * (S.covChar x) ^ (r + 1) := by
      intro x hx
      have hidx : 2 * (r + 1) = (2 * r) + 2 := by omega
      rw [hidx, momentPolyCoeffB,
        momentPolyCoeffB_eq_zero_of_gt S (2 * r + 1) (r + 1) (by omega),
        Pi.zero_def, deriv_const, zero_add]
      simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
      rw [ih_even x hx, ← hidx, leadingCoeffB_even_succ]; push_cast; rw [pow_succ]; ring
    refine ⟨heven_next, fun x hx ↦ ?_⟩
    have hidx : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by omega
    rw [hidx, momentPolyCoeffB, show (2 * r + 1) + 1 = 2 * (r + 1) by omega]
    have hev : momentPolyCoeffB S (2 * (r + 1)) (r + 1) =ᶠ[nhds x]
        fun x' ↦ leadingCoeffB (2 * (r + 1)) * (S.covChar x') ^ (r + 1) := by
      filter_upwards [S.domain_open.mem_nhds hx] with x' hx'; exact heven_next x' hx'
    have hdiff_b : DifferentiableAt ℝ S.covChar x :=
      hsmooth.differentiableOn (by simp) x hx |>.differentiableAt (S.domain_open.mem_nhds hx)
    rw [hev.deriv_eq, deriv_const_mul_field,
      show deriv (fun x' ↦ S.covChar x' ^ (r + 1)) x =
        ((r + 1 : ℕ) : ℝ) * S.covChar x ^ r * deriv S.covChar x from
        ((hdiff_b.hasDerivAt).pow (r + 1)).deriv]
    simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
    rw [ih_odd x hx, ← hidx, leadingCoeffB_odd_succ]; push_cast; rw [pow_succ]; ring

/-- Polynomial decomposition of even central moments `β_{2r}(x)` in `n` (Section 2). -/
theorem centralMomentB_poly_even (S : StatisticalStructureB)
    (hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) S.covChar S.domain)
    {n : ℕ} {x : ℝ} (hn : 1 ≤ n) (hx : x ∈ S.domain) (r : ℕ) :
    centralMomentB S n (2 * r) x =
      leadingCoeffB (2 * r) * (S.covChar x) ^ r * (n : ℝ) ^ r +
        ∑ j ∈ Finset.range r, (n : ℝ) ^ j * momentPolyCoeffB S (2 * r) j x := by
  rw [centralMomentB_eq_sum_momentPolyCoeffB S hsmooth (2 * r) hn hx,
    show (2 * r) / 2 + 1 = r + 1 by omega, Finset.sum_range_succ,
    (momentPolyCoeffB_even_odd S hsmooth r).1 x hx]; ring

/-- Polynomial decomposition of odd central moments `β_{2r+1}(x)` in `n` (Section 2). -/
theorem centralMomentB_poly_odd (S : StatisticalStructureB)
    (hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) S.covChar S.domain)
    {n : ℕ} {x : ℝ} (hn : 1 ≤ n) (hx : x ∈ S.domain) (r : ℕ) :
    centralMomentB S n (2 * r + 1) x =
      leadingCoeffB (2 * r + 1) * (S.covChar x) ^ r * deriv S.covChar x * (n : ℝ) ^ r +
        ∑ j ∈ Finset.range r, (n : ℝ) ^ j * momentPolyCoeffB S (2 * r + 1) j x := by
  rw [centralMomentB_eq_sum_momentPolyCoeffB S hsmooth (2 * r + 1) hn hx,
    show (2 * r + 1) / 2 + 1 = r + 1 by omega, Finset.sum_range_succ,
    (momentPolyCoeffB_even_odd S hsmooth r).2 x hx]; ring

private theorem isBigO_poly_tail (P : ℕ → ℝ) (r : ℕ) :
    (fun n : ℕ ↦ ∑ j ∈ Finset.range r, (n : ℝ) ^ j * P j) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (r - 1) := by
  rcases r with _ | r
  · simp only [Finset.range_zero, Finset.sum_empty]; exact Asymptotics.isBigO_zero _ _
  · refine Asymptotics.IsBigO.of_bound (∑ j ∈ Finset.range (r + 1), |P j|) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hn0 _)]
    calc |∑ j ∈ Finset.range (r + 1), (n : ℝ) ^ j * P j|
        ≤ ∑ j ∈ Finset.range (r + 1), |(n : ℝ) ^ j * P j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (r + 1), |P j| * (n : ℝ) ^ r := Finset.sum_le_sum fun j hj ↦ by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hn0 j), mul_comm]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (Nat.one_le_cast.mpr hn)
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (abs_nonneg _)
      _ = (∑ j ∈ Finset.range (r + 1), |P j|) * (n : ℝ) ^ (r + 1 - 1) := by
          rw [← Finset.sum_mul, Nat.add_sub_cancel]

/-- Corollary 1 (even): `β_{2r}(x) = c_{2r} n^r (b(x))^r + O(n^{r-1})` as `n → ∞`. -/
theorem centralMomentB_asymptotic_even (S : StatisticalStructureB)
    (hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) S.covChar S.domain)
    {x : ℝ} (hx : x ∈ S.domain) (r : ℕ) :
    (fun n : ℕ ↦ centralMomentB S n (2 * r) x -
      leadingCoeffB (2 * r) * (S.covChar x) ^ r * (n : ℝ) ^ r) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (r - 1) :=
  (isBigO_poly_tail (fun j ↦ momentPolyCoeffB S (2 * r) j x) r).congr'
    (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        rw [centralMomentB_poly_even S hsmooth hn hx r]; ring) .rfl

/-- Corollary 1 (odd): `β_{2r+1}(x) = c_{2r+1} n^r (b(x))^r b'(x) + O(n^{r-1})` as `n → ∞`. -/
theorem centralMomentB_asymptotic_odd (S : StatisticalStructureB)
    (hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) S.covChar S.domain)
    {x : ℝ} (hx : x ∈ S.domain) (r : ℕ) :
    (fun n : ℕ ↦ centralMomentB S n (2 * r + 1) x -
      leadingCoeffB (2 * r + 1) * (S.covChar x) ^ r * deriv S.covChar x * (n : ℝ) ^ r)
      =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ (r - 1) :=
  (isBigO_poly_tail (fun j ↦ momentPolyCoeffB S (2 * r + 1) j x) r).congr'
    (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        rw [centralMomentB_poly_odd S hsmooth hn hx r]; ring) .rfl

end

end Papers.arxiv_2512_07870
