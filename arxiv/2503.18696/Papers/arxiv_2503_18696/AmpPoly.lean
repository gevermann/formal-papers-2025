module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "Quantum Advantage in
   Testing (Local) Convexity and Monotonicity of Function", arXiv:2503.18696,
   https://arxiv.org/abs/2503.18696. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2503_18696.FejerRiesz
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd Amplification Polynomial Approximation (`arXiv:2503.18696`)

Self-contained, elementary construction under standard Lean axioms of the odd linear-amplification
polynomial used by Lemma 12 (`lemma: amp_amp`, `main.tex:324-340`, Gilyén–Su–Low–Wiebe 2019
Theorem 30). We convolve the truncated Chebyshev expansion of the Landau kernel `(1 - t² / 4)^N`
with the indicator of `[-(1 - δ/2)/γ, (1 - δ/2)/γ]` using explicit odd polynomial antiderivatives,
bound the truncation tail via a binomial Chernoff bound plus `4 / k` oscillatory cancellation, and
multiply by `(1 - ε / 2) * γ * x`.

## Main results

* `Papers.«arxiv-2503.18696».exists_odd_amp_polynomial`: elementary existence of an odd polynomial
  `P` of degree `m ≤ 203 * (γ / δ) * Real.log (γ / ε)` with `|P(x)| ≤ 1` on `[-1, 1]` and
  `|P(x) - γ x| ≤ ε γ x` on `[0, (1 - δ) / γ]`.
-/

public section

namespace Papers.arxiv_2503_18696

open Polynomial Complex Finset MeasureTheory
open scoped Real

/-! ### Elementary Polynomial Approximation for Uniform Singular Value Amplification -/

private theorem cosh_le_exp_half_sq {t : ℝ} (ht : 0 ≤ t) :
    (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) := by
  let g : ℝ → ℝ := fun x ↦
    (Real.exp x - Real.exp (-x)) / 2 - x * ((Real.exp x + Real.exp (-x)) / 2)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (-x * ((Real.exp x - Real.exp (-x)) / 2)) x := by
    intro x
    have he1 := Real.hasDerivAt_exp x
    have he2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x :=
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
    have h1 : HasDerivAt (fun y : ℝ ↦ (Real.exp y - Real.exp (-y)) / 2)
        ((Real.exp x + Real.exp (-x)) / 2) x :=
      ((he1.sub he2).div_const 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y : ℝ ↦ (Real.exp y + Real.exp (-y)) / 2)
        ((Real.exp x - Real.exp (-x)) / 2) x :=
      ((he1.add he2).div_const 2).congr_deriv (by ring)
    exact (h1.sub ((hasDerivAt_id x).mul h2)).congr_deriv (by simp only [id_eq]; ring)
  have hg_nonpos : ∀ x : ℝ, 0 ≤ x → g x ≤ 0 := by
    have hanti : AntitoneOn g (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hg_deriv x).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [(hg_deriv x).deriv]
          have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
          have hexp : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
          nlinarith)
    intro x hx
    have h0 : g 0 = 0 := by simp [g]
    simpa [h0] using hanti (le_refl (0 : ℝ)) hx hx
  let f : ℝ → ℝ := fun x ↦ Real.exp (-(x ^ 2 / 2)) * ((Real.exp x + Real.exp (-x)) / 2)
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (Real.exp (-(x ^ 2 / 2)) * g x) x := by
    intro x
    have hsq : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / 2)) (-x) x :=
      (((hasDerivAt_pow 2 x).div_const 2).neg).congr_deriv (by ring)
    have he : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2)))
        (Real.exp (-(x ^ 2 / 2)) * -x) x := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_exp (-(x ^ 2 / 2))).comp x hsq
    have he1 := Real.hasDerivAt_exp x
    have he2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x :=
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
    have hch : HasDerivAt (fun y : ℝ ↦ (Real.exp y + Real.exp (-y)) / 2)
        ((Real.exp x - Real.exp (-x)) / 2) x :=
      ((he1.add he2).div_const 2).congr_deriv (by ring)
    exact (he.mul hch).congr_deriv (by dsimp only [g]; ring)
  have hf_le1 : f t ≤ 1 := by
    have hanti : AntitoneOn f (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun x _ ↦ (hf_deriv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hf_deriv x).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [(hf_deriv x).deriv]
          have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hg_nonpos x hx0))
    have h0 : f 0 = 1 := by simp [f]
    simpa [h0] using hanti (le_refl (0 : ℝ)) ht ht
  have hpos : 0 < Real.exp (t ^ 2 / 2) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hf_le1 hpos.le
  simp only [f, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
    mul_one] at hmul
  exact hmul

/-- Chebyshev coefficient `c_k` of the Landau kernel `(1 - t² / 4)^N`. -/
private noncomputable def landauCoeff (N k : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(2 * N : ℤ)) *
    if k = 0 then (Nat.choose (2 * N) N : ℝ) else 2 * (Nat.choose (2 * N) (N + k) : ℝ)

private theorem landauCoeff_nonneg (N k : ℕ) : 0 ≤ landauCoeff N k := by
  dsimp [landauCoeff]
  split_ifs <;> positivity

/-- Binomial Chernoff tail bound for the Landau-kernel Chebyshev coefficients. -/
private theorem landauCoeff_tail_le {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d) :
    ∑ k ∈ Finset.Icc (d + 1) N, landauCoeff N k ≤
      2 * Real.exp (-((d : ℝ) ^ 2) / (4 * (N : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  let lam : ℝ := (d : ℝ) / (2 * (N : ℝ))
  have hlam_nn : 0 ≤ lam := by positivity
  have hstep1 :
      Real.exp (lam * (d : ℝ)) * (∑ k ∈ Finset.Icc (d + 1) N, landauCoeff N k) ≤
        2 * (2 : ℝ) ^ (-(2 * N : ℤ)) *
          ∑ j ∈ Finset.range (2 * N + 1),
            (Nat.choose (2 * N) j : ℝ) * Real.exp (lam * ((j : ℝ) - (N : ℝ))) := by
    rw [Finset.mul_sum]
    calc
      ∑ k ∈ Finset.Icc (d + 1) N, Real.exp (lam * (d : ℝ)) * landauCoeff N k
          ≤ ∑ k ∈ Finset.Icc (d + 1) N, Real.exp (lam * (k : ℝ)) * landauCoeff N k := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hdk : (d : ℝ) ≤ (k : ℝ) := by
              have := (Finset.mem_Icc.mp hk).1
              exact_mod_cast (by omega : d ≤ k)
            exact mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdk hlam_nn))
              (landauCoeff_nonneg N k)
      _ = 2 * (2 : ℝ) ^ (-(2 * N : ℤ)) *
            ∑ k ∈ Finset.Icc (d + 1) N,
              (Nat.choose (2 * N) (N + k) : ℝ) * Real.exp (lam * (k : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
            simp only [landauCoeff, hk0, ↓reduceIte]
            ring
      _ = 2 * (2 : ℝ) ^ (-(2 * N : ℤ)) *
            ∑ j ∈ (Finset.Icc (d + 1) N).image (fun k ↦ N + k),
              (Nat.choose (2 * N) j : ℝ) * Real.exp (lam * ((j : ℝ) - (N : ℝ))) := by
            congr 1
            rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            push_cast; ring_nf
      _ ≤ 2 * (2 : ℝ) ^ (-(2 * N : ℤ)) *
            ∑ j ∈ Finset.range (2 * N + 1),
              (Nat.choose (2 * N) j : ℝ) * Real.exp (lam * ((j : ℝ) - (N : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ ↦ by positivity)
            intro j hj
            rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
            have hk2 := (Finset.mem_Icc.mp hk).2
            exact Finset.mem_range.mpr (by omega)
  have hbinom :
      (2 : ℝ) ^ (-(2 * N : ℤ)) *
        (∑ j ∈ Finset.range (2 * N + 1),
          (Nat.choose (2 * N) j : ℝ) * Real.exp (lam * ((j : ℝ) - (N : ℝ)))) =
        ((Real.exp (lam / 2) + Real.exp (-(lam / 2))) / 2) ^ (2 * N) := by
    have hpow := add_pow (Real.exp (lam / 2)) (Real.exp (-(lam / 2))) (2 * N)
    have h2pow : (2 : ℝ) ^ (-(2 * N : ℤ)) = ((2 : ℝ) ^ (2 * N))⁻¹ := by
      rw [zpow_neg, show (2 * N : ℤ) = ((2 * N : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    rw [h2pow, div_pow, hpow, inv_mul_eq_div]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ 2 * N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, mul_comm (Nat.choose (2 * N) j : ℝ)]
    congr 2
    have hsub : ((2 * N - j : ℕ) : ℝ) = 2 * (N : ℝ) - (j : ℝ) := by
      rw [Nat.cast_sub hj_le]; push_cast; ring
    rw [hsub]
    ring
  have hcosh : ((Real.exp (lam / 2) + Real.exp (-(lam / 2))) / 2) ^ (2 * N) ≤
      Real.exp ((N : ℝ) * lam ^ 2 / 4) := by
    calc
      ((Real.exp (lam / 2) + Real.exp (-(lam / 2))) / 2) ^ (2 * N)
          ≤ (Real.exp ((lam / 2) ^ 2 / 2)) ^ (2 * N) :=
            pow_le_pow_left₀ (by positivity) (cosh_le_exp_half_sq (by positivity)) (2 * N)
      _ = Real.exp ((2 * N : ℕ) * ((lam / 2) ^ 2 / 2)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp ((N : ℝ) * lam ^ 2 / 4) := by congr 1; push_cast; ring
  have hprod : Real.exp (lam * (d : ℝ)) * (∑ k ∈ Finset.Icc (d + 1) N, landauCoeff N k) ≤
      2 * Real.exp ((N : ℝ) * lam ^ 2 / 4) := by
    calc
      _ ≤ 2 * ((2 : ℝ) ^ (-(2 * N : ℤ)) *
            ∑ j ∈ Finset.range (2 * N + 1),
              (Nat.choose (2 * N) j : ℝ) * Real.exp (lam * ((j : ℝ) - (N : ℝ)))) := by
            simpa [mul_assoc] using hstep1
      _ = 2 * ((Real.exp (lam / 2) + Real.exp (-(lam / 2))) / 2) ^ (2 * N) := by rw [hbinom]
      _ ≤ 2 * Real.exp ((N : ℝ) * lam ^ 2 / 4) := by linarith
  have hdiv : ∑ k ∈ Finset.Icc (d + 1) N, landauCoeff N k ≤
      2 * Real.exp ((N : ℝ) * lam ^ 2 / 4 - lam * (d : ℝ)) := by
    have hpos := Real.exp_pos (lam * (d : ℝ))
    have hle := (le_div_iff₀' hpos).mpr hprod
    rwa [mul_div_assoc, ← Real.exp_sub] at hle
  refine hdiv.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  dsimp only [lam]
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hcalc : (N : ℝ) * ((d : ℝ) / (2 * (N : ℝ))) ^ 2 / 4 -
      (d : ℝ) / (2 * (N : ℝ)) * (d : ℝ) = -7 * (d : ℝ) ^ 2 / (16 * (N : ℝ)) := by
    field_simp [hNne]; ring
  rw [hcalc]
  have hdiff : -((d : ℝ) ^ 2) / (4 * (N : ℝ)) - (-7 * (d : ℝ) ^ 2 / (16 * (N : ℝ))) =
      3 * (d : ℝ) ^ 2 / (16 * (N : ℝ)) := by
    field_simp [hNne]; ring
  have hnn : 0 ≤ 3 * (d : ℝ) ^ 2 / (16 * (N : ℝ)) := by positivity
  linarith

/-- Exact Chebyshev expansion of `(1 - t² / 4)^N` on `[-2, 2]`. -/
private theorem landauKernel_eq_sum_chebyshev (N : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-2) 2) :
    (1 - t ^ 2 / 4) ^ N =
      ∑ k ∈ Finset.range (N + 1),
        landauCoeff N k * (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (1 - t ^ 2 / 2) := by
  have ht2 : t ^ 2 ≤ 4 := by nlinarith [ht.1, ht.2]
  have hu_mem : 1 - t ^ 2 / 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by nlinarith⟩
  set θ : ℝ := Real.arccos (1 - t ^ 2 / 2)
  have hcosθ : Real.cos θ = 1 - t ^ 2 / 2 := Real.cos_arccos hu_mem.1 hu_mem.2
  have hhalf : 1 - t ^ 2 / 4 = Real.cos (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (θ / 2)
    have h2' : 2 * (θ / 2) = θ := by ring
    rw [h2', hcosθ] at h2
    linarith
  rw [hhalf, ← pow_mul]
  have hcosC : (Real.cos (θ / 2) : ℂ) =
      (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) +
        Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    congr 1; congr 1
    · congr 1; ring
    · congr 1; ring
  have hexp_pow : ((Real.cos (θ / 2) : ℂ) ^ (2 * N)) =
      ((2 : ℂ) ^ (-(2 * N : ℤ))) *
        ∑ j ∈ Finset.range (2 * N + 1),
          (Nat.choose (2 * N) j : ℂ) *
            Complex.exp (Complex.I * ((((j : ℤ) - (N : ℤ) : ℤ) : ℂ) * (θ : ℂ))) := by
    have h2powC : (2 : ℂ) ^ (-(2 * N : ℤ)) = ((2 : ℂ) ^ (2 * N))⁻¹ := by
      rw [zpow_neg, show (2 * N : ℤ) = ((2 * N : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    rw [hcosC, div_pow, add_pow, h2powC, inv_mul_eq_div]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ 2 * N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
      mul_comm (Nat.choose (2 * N) j : ℂ)]
    congr 2
    have hsub : ((2 * N - j : ℕ) : ℂ) = 2 * (N : ℂ) - (j : ℂ) := by
      rw [Nat.cast_sub hj_le]; push_cast; ring
    rw [hsub]; push_cast; ring
  have hre := congr_arg Complex.re hexp_pow
  have hlhs : ((Real.cos (θ / 2) : ℂ) ^ (2 * N)).re = Real.cos (θ / 2) ^ (2 * N) := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hlhs] at hre
  have hrhs_re : (((2 : ℂ) ^ (-(2 * N : ℤ))) *
      ∑ j ∈ Finset.range (2 * N + 1),
        (Nat.choose (2 * N) j : ℂ) *
          Complex.exp (Complex.I * ((((j : ℤ) - (N : ℤ) : ℤ) : ℂ) * (θ : ℂ)))).re =
      (2 : ℝ) ^ (-(2 * N : ℤ)) *
        ∑ j ∈ Finset.range (2 * N + 1),
          (Nat.choose (2 * N) j : ℝ) * Real.cos ((((j : ℤ) - (N : ℤ) : ℤ) : ℝ) * θ) := by
    have h2c : ((2 : ℂ) ^ (-(2 * N : ℤ))) = (((2 : ℝ) ^ (-(2 * N : ℤ)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [h2c, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnat : (Nat.choose (2 * N) j : ℂ) = ((Nat.choose (2 * N) j : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hnat, Complex.re_ofReal_mul]
    congr 1
    have harg : Complex.I * ((((j : ℤ) - (N : ℤ) : ℤ) : ℂ) * (θ : ℂ)) =
        (((((j : ℤ) - (N : ℤ) : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  rw [hre, hrhs_re]
  -- Pair `j = N - k` and `j = N + k` for `1 ≤ k ≤ N`
  have hsplit : ∑ j ∈ Finset.range (2 * N + 1),
        (Nat.choose (2 * N) j : ℝ) * Real.cos ((((j : ℤ) - (N : ℤ) : ℤ) : ℝ) * θ) =
      (Nat.choose (2 * N) N : ℝ) +
        ∑ k ∈ Finset.Icc 1 N, 2 * (Nat.choose (2 * N) (N + k) : ℝ) * Real.cos ((k : ℝ) * θ) := by
    have hrange : Finset.range (2 * N + 1) =
        insert N ((Finset.Icc 1 N).image (fun k ↦ N - k) ∪
          (Finset.Icc 1 N).image (fun k ↦ N + k)) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_Icc]
      constructor
      · intro hj
        by_cases hjN : j = N
        · exact Or.inl hjN
        · right
          by_cases hlt : j < N
          · left; exact ⟨N - j, ⟨by omega, by omega⟩, by omega⟩
          · right; exact ⟨j - N, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨k, ⟨_, _⟩, rfl⟩ | ⟨k, ⟨_, _⟩, rfl⟩) <;> omega
    have hdisj1 : Disjoint ((Finset.Icc 1 N).image (fun k ↦ N - k))
        ((Finset.Icc 1 N).image (fun k ↦ N + k)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rcases Finset.mem_image.mp hj1 with ⟨k1, hk1, rfl⟩
      rcases Finset.mem_image.mp hj2 with ⟨k2, hk2, hEq⟩
      have := (Finset.mem_Icc.mp hk1).1
      have := (Finset.mem_Icc.mp hk2).1
      omega
    have hnotmem : N ∉ ((Finset.Icc 1 N).image (fun k ↦ N - k) ∪
        (Finset.Icc 1 N).image (fun k ↦ N + k)) := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
      rintro (⟨k, ⟨hk1, hk2⟩, hEq⟩ | ⟨k, ⟨hk1, hk2⟩, hEq⟩) <;> omega
    rw [hrange, Finset.sum_insert hnotmem, Finset.sum_union hdisj1]
    simp only [sub_self, Int.cast_zero, zero_mul, Real.cos_zero, mul_one]
    congr 1
    rw [Finset.sum_image (fun a ha b hb hab ↦ by
          have := (Finset.mem_Icc.mp ha).2; have := (Finset.mem_Icc.mp hb).2; omega),
        Finset.sum_image (fun a _ b _ hab ↦ by omega),
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk2 : k ≤ N := (Finset.mem_Icc.mp hk).2
    have hch : Nat.choose (2 * N) (N - k) = Nat.choose (2 * N) (N + k) := by
      have h1 := Nat.choose_symm (n := 2 * N) (k := N + k) (by omega)
      have h2 : 2 * N - (N + k) = N - k := by omega
      rwa [h2] at h1
    have hcos_neg : Real.cos ((((N - k : ℕ) : ℤ) - (N : ℤ) : ℤ) * θ) = Real.cos ((k : ℝ) * θ) := by
      have hsub : ((((N - k : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * θ = -((k : ℝ) * θ) := by
        have hnat : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := Nat.cast_sub hk2
        push_cast; rw [hnat]; ring
      rw [hsub, Real.cos_neg]
    have hcos_pos : Real.cos ((((N + k : ℕ) : ℤ) - (N : ℤ) : ℤ) * θ) = Real.cos ((k : ℝ) * θ) := by
      congr 1; push_cast; ring
    rw [hch, hcos_neg, hcos_pos]
    ring
  rw [hsplit]
  have hrange0 : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange0, Finset.sum_insert (by simp)]
  simp only [landauCoeff, ↓reduceIte, Nat.cast_zero, Polynomial.Chebyshev.T_zero,
    Polynomial.eval_one, mul_one, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
  simp only [hk0, ↓reduceIte, ← hcosθ, Polynomial.Chebyshev.T_real_cos]
  push_cast
  ring

private theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private theorem chebyshevT_hasParityDegree (n : ℕ) :
    HasParityDegree n (Polynomial.Chebyshev.T ℝ (n : ℤ)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      intro k hk
      rw [Nat.cast_zero, Polynomial.Chebyshev.T_zero] at hk
      have hk0 : k = 0 := by simpa [Polynomial.coeff_one] using hk
      subst hk0; exact ⟨rfl, le_rfl⟩
    | 1 =>
      intro k hk
      rw [Nat.cast_one, Polynomial.Chebyshev.T_one] at hk
      have hk1 : k = 1 := by
        by_contra hne; simp [Polynomial.coeff_X, Ne.symm hne] at hk
      subst hk1; exact ⟨rfl, le_rfl⟩
    | m + 2 =>
      have hrec : Polynomial.Chebyshev.T ℝ ((m + 2 : ℕ) : ℤ) =
          2 * X * Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ) -
            Polynomial.Chebyshev.T ℝ (m : ℤ) := by
        have h := Polynomial.Chebyshev.T_add_two ℝ (m : ℤ)
        push_cast at h ⊢
        simp [h]
      have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      intro k hk
      rw [hrec, Polynomial.coeff_sub] at hk
      have hX : (2 * X * Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).coeff k =
          if k = 0 then 0 else 2 * (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).coeff (k - 1) := by
        rw [show (2 : ℝ[X]) * X * Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ) =
            Polynomial.C 2 * (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ) * X) by
            rw [Polynomial.C_ofNat]; ring,
          Polynomial.coeff_C_mul]
        cases k with
        | zero => simp
        | succ k' => simp [Polynomial.coeff_mul_X]
      by_cases h1 : (2 * X * Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).coeff k ≠ 0
      · rw [hX] at h1
        have hk0 : k ≠ 0 := by intro hc; simp [hc] at h1
        simp only [hk0, ↓reduceIte] at h1
        have ⟨hpar, hle⟩ := ih1 (k - 1) (right_ne_zero_of_mul h1)
        exact ⟨by omega, by omega⟩
      · push Not at h1
        rw [h1, zero_sub, neg_ne_zero] at hk
        have ⟨hpar, hle⟩ := ih0 k hk
        exact ⟨by omega, by omega⟩

private theorem coeff_comp_C_mul_X (P : ℝ[X]) (a : ℝ) (k : ℕ) :
    (P.comp (Polynomial.C a * X)).coeff k = a ^ k * P.coeff k := by
  have h1 : P.comp (Polynomial.C a * X) =
      ∑ j ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff j * a ^ j) * X ^ j := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, mul_pow, ← Polynomial.C_pow,
      ← mul_assoc, ← Polynomial.C_mul]
  rw [h1, coeff_finset_sum]
  by_cases hk : k ≤ P.natDegree
  · rw [Finset.sum_eq_single k]
    · rw [Polynomial.coeff_C_mul_X_pow]; simp [mul_comm]
    · intro j _ hne; rw [Polynomial.coeff_C_mul_X_pow]; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h
  · push Not at hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk, mul_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j ≠ k := by have := Finset.mem_range.mp hj; omega
    rw [Polynomial.coeff_C_mul_X_pow]; simp [Ne.symm hjk]

private theorem hasParityDegree_comp_C_mul_X {d : ℕ} {P : ℝ[X]} (hP : HasParityDegree d P)
    (a : ℝ) : HasParityDegree d (P.comp (Polynomial.C a * X)) := by
  intro k hk
  rw [coeff_comp_C_mul_X] at hk
  exact hP k (right_ne_zero_of_mul hk)

/-- Explicit odd polynomial antiderivative `A_k` of `T_k(1 - t² / 2)` of degree `≤ 2k + 1`. -/
private noncomputable def chebQuadAntideriv (k : ℕ) : ℝ[X] :=
  if k = 0 then X
  else
    Polynomial.C ((-1 : ℝ) ^ k) *
      (Polynomial.C ((2 * (k : ℝ) + 1)⁻¹) *
        (Polynomial.Chebyshev.T ℝ ((2 * k + 1 : ℕ) : ℤ)).comp (Polynomial.C (1 / 2) * X) -
       Polynomial.C ((2 * (k : ℝ) - 1)⁻¹) *
        (Polynomial.Chebyshev.T ℝ ((2 * k - 1 : ℕ) : ℤ)).comp (Polynomial.C (1 / 2) * X))

private theorem chebQuadAntideriv_hasParityDegree (k : ℕ) :
    HasParityDegree (2 * k + 1) (chebQuadAntideriv k) := by
  dsimp only [chebQuadAntideriv]
  split_ifs with hk0
  · subst hk0
    intro j hj
    have hj1 : j = 1 := by by_contra hne; simp [Polynomial.coeff_X, Ne.symm hne] at hj
    subst hj1; exact ⟨rfl, le_rfl⟩
  · have h1 := hasParityDegree_comp_C_mul_X (chebyshevT_hasParityDegree (2 * k + 1)) (1 / 2)
    have h2 : HasParityDegree (2 * k + 1)
        ((Polynomial.Chebyshev.T ℝ ((2 * k - 1 : ℕ) : ℤ)).comp (Polynomial.C (1 / 2) * X)) := by
      have h2' := hasParityDegree_comp_C_mul_X (chebyshevT_hasParityDegree (2 * k - 1)) (1 / 2)
      intro j hj
      have ⟨hpar, hle⟩ := h2' j hj
      exact ⟨by omega, by omega⟩
    intro j hj
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_sub] at hj
    have hne := right_ne_zero_of_mul hj
    by_cases ha : (Polynomial.C ((2 * (k : ℝ) + 1)⁻¹) *
        (Polynomial.Chebyshev.T ℝ ((2 * k + 1 : ℕ) : ℤ)).comp (Polynomial.C (1 / 2) * X)).coeff j ≠
        0
    · rw [Polynomial.coeff_C_mul] at ha
      exact h1 j (right_ne_zero_of_mul ha)
    · push Not at ha
      rw [Polynomial.coeff_C_mul] at ha
      rw [ha, zero_sub, neg_ne_zero] at hne
      exact h2 j (right_ne_zero_of_mul hne)

private theorem chebQuadAntideriv_deriv (k : ℕ) :
    (chebQuadAntideriv k).derivative =
      (Polynomial.Chebyshev.T ℝ (k : ℤ)).comp (1 - Polynomial.C (1 / 2) * X ^ 2) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp [chebQuadAntideriv]
  · -- Verify pointwise equality on `t ∈ [-1, 1]` via `t = 2 * sin θ`, then apply
    -- `poly_eq_zero_of_eval_Icc`.
    have htrig : ∀ θ : ℝ,
        (chebQuadAntideriv k).eval (2 * Real.sin θ) =
          Real.sin ((2 * (k : ℝ) + 1) * θ) / (2 * (k : ℝ) + 1) +
            Real.sin ((2 * (k : ℝ) - 1) * θ) / (2 * (k : ℝ) - 1) := by
      intro θ
      have hsin_cos : Real.sin θ = Real.cos (π / 2 - θ) := (Real.cos_pi_div_two_sub θ).symm
      have hT_odd : ∀ m : ℕ,
          (Polynomial.Chebyshev.T ℝ ((2 * m + 1 : ℕ) : ℤ)).eval (Real.sin θ) =
            (-1 : ℝ) ^ m * Real.sin ((2 * (m : ℝ) + 1) * θ) := by
        intro m
        rw [hsin_cos, Polynomial.Chebyshev.T_real_cos]
        have harg : (((2 * m + 1 : ℕ) : ℤ) : ℝ) * (π / 2 - θ) =
            (m : ℝ) * π + (π / 2 - (2 * (m : ℝ) + 1) * θ) := by
          push_cast; ring
        rw [harg, Real.cos_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, zero_mul, sub_zero,
          Real.cos_pi_div_two_sub]
      have hk1 : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
      have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hk0), Nat.cast_one]
      have hsign1 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
        rw [← mul_pow]; norm_num
      have hsign2 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k - 1) = -1 := by
        rw [← pow_add, show k + (k - 1) = 2 * (k - 1) + 1 by omega, pow_succ, pow_mul]
        norm_num
      simp only [chebQuadAntideriv, hk0, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X,
        show (1 / 2 : ℝ) * (2 * Real.sin θ) = Real.sin θ by ring, hT_odd k, hk1, hT_odd (k - 1),
        hkm1]
      have harg2 : (2 * ((k : ℝ) - 1) + 1) * θ = (2 * (k : ℝ) - 1) * θ := by ring
      rw [harg2]
      calc
        (-1 : ℝ) ^ k *
            ((2 * (k : ℝ) + 1)⁻¹ * ((-1 : ℝ) ^ k * Real.sin ((2 * (k : ℝ) + 1) * θ)) -
             (2 * (k : ℝ) - 1)⁻¹ * ((-1 : ℝ) ^ (k - 1) * Real.sin ((2 * (k : ℝ) - 1) * θ)))
            = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
                (Real.sin ((2 * (k : ℝ) + 1) * θ) / (2 * (k : ℝ) + 1)) -
              ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (k - 1)) *
                (Real.sin ((2 * (k : ℝ) - 1) * θ) / (2 * (k : ℝ) - 1)) := by
              rw [div_eq_inv_mul, div_eq_inv_mul]; ring
        _ = Real.sin ((2 * (k : ℝ) + 1) * θ) / (2 * (k : ℝ) + 1) +
              Real.sin ((2 * (k : ℝ) - 1) * θ) / (2 * (k : ℝ) - 1) := by
              rw [hsign1, hsign2]; ring
    have hdiff_zero :
        ((chebQuadAntideriv k).derivative -
          (Polynomial.Chebyshev.T ℝ (k : ℤ)).comp (1 - Polynomial.C (1 / 2) * X ^ 2)) = 0 := by
      apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
      rw [Polynomial.map_zero]
      refine poly_eq_zero_of_eval_Icc _ fun t ht ↦ ?_
      rw [show (t : ℂ) = algebraMap ℝ ℂ t from rfl, Polynomial.eval_map_apply]
      suffices hval :
          ((chebQuadAntideriv k).derivative -
            (Polynomial.Chebyshev.T ℝ (k : ℤ)).comp
              (1 - Polynomial.C (1 / 2) * X ^ 2)).eval t = 0 by
        rw [hval, map_zero]
      have ht2 : t / 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      set θ : ℝ := Real.arcsin (t / 2)
      have h2sin : 2 * Real.sin θ = t := by
        rw [Real.sin_arcsin ht2.1 ht2.2]; ring
      have hcos_pos : 0 < Real.cos θ := by
        rw [Real.cos_arcsin]
        have hlt : (t / 2) ^ 2 < 1 := by nlinarith [ht.1, ht.2]
        exact Real.sqrt_pos.mpr (by linarith)
      have hd1 : HasDerivAt (fun α ↦ (chebQuadAntideriv k).eval (2 * Real.sin α))
          ((chebQuadAntideriv k).derivative.eval (2 * Real.sin θ) * (2 * Real.cos θ)) θ := by
        have hinner : HasDerivAt (fun α ↦ 2 * Real.sin α) (2 * Real.cos θ) θ :=
          (Real.hasDerivAt_sin θ).const_mul 2
        exact (Polynomial.hasDerivAt (chebQuadAntideriv k) (2 * Real.sin θ)).comp θ hinner
      have hd2 : HasDerivAt (fun α ↦ Real.sin ((2 * (k : ℝ) + 1) * α) / (2 * (k : ℝ) + 1) +
            Real.sin ((2 * (k : ℝ) - 1) * α) / (2 * (k : ℝ) - 1))
          (Real.cos ((2 * (k : ℝ) + 1) * θ) + Real.cos ((2 * (k : ℝ) - 1) * θ)) θ := by
        have hne1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
        have hne2 : (2 * (k : ℝ) - 1) ≠ 0 := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
          linarith
        have ha : HasDerivAt (fun α ↦ Real.sin ((2 * (k : ℝ) + 1) * α) / (2 * (k : ℝ) + 1))
            (Real.cos ((2 * (k : ℝ) + 1) * θ)) θ :=
          (((Real.hasDerivAt_sin ((2 * (k : ℝ) + 1) * θ)).comp θ
            ((hasDerivAt_id θ).const_mul (2 * (k : ℝ) + 1))).div_const
            (2 * (k : ℝ) + 1)).congr_deriv (by field_simp [hne1])
        have hb : HasDerivAt (fun α ↦ Real.sin ((2 * (k : ℝ) - 1) * α) / (2 * (k : ℝ) - 1))
            (Real.cos ((2 * (k : ℝ) - 1) * θ)) θ :=
          (((Real.hasDerivAt_sin ((2 * (k : ℝ) - 1) * θ)).comp θ
            ((hasDerivAt_id θ).const_mul (2 * (k : ℝ) - 1))).div_const
            (2 * (k : ℝ) - 1)).congr_deriv (by field_simp [hne2])
        exact ha.add hb
      have hd2' : HasDerivAt (fun α ↦ (chebQuadAntideriv k).eval (2 * Real.sin α))
          (Real.cos ((2 * (k : ℝ) + 1) * θ) + Real.cos ((2 * (k : ℝ) - 1) * θ)) θ :=
        hd2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun α ↦ htrig α)
      have heq := hd1.unique hd2'
      have hcos_sum : Real.cos ((2 * (k : ℝ) + 1) * θ) + Real.cos ((2 * (k : ℝ) - 1) * θ) =
          Real.cos ((k : ℝ) * (2 * θ)) * (2 * Real.cos θ) := by
        have h1 : (2 * (k : ℝ) + 1) * θ = (k : ℝ) * (2 * θ) + θ := by ring
        have h2 : (2 * (k : ℝ) - 1) * θ = (k : ℝ) * (2 * θ) - θ := by ring
        rw [h1, h2, Real.cos_add, Real.cos_sub]
        ring
      rw [hcos_sum] at heq
      have hcancel : (chebQuadAntideriv k).derivative.eval (2 * Real.sin θ) =
          Real.cos ((k : ℝ) * (2 * θ)) :=
        mul_right_cancel₀ (by linarith : 2 * Real.cos θ ≠ 0) heq
      have hT : (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (1 - t ^ 2 / 2) =
          Real.cos ((k : ℝ) * (2 * θ)) := by
        have hcos2 : 1 - t ^ 2 / 2 = Real.cos (2 * θ) := by
          rw [Real.cos_two_mul', ← h2sin]
          linarith [Real.cos_sq_add_sin_sq θ,
            show (2 * Real.sin θ) ^ 2 / 2 = 2 * Real.sin θ ^ 2 by ring]
        rw [hcos2, Polynomial.Chebyshev.T_real_cos]
        push_cast; rfl
      rw [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        show (1 : ℝ) - 1 / 2 * t ^ 2 = 1 - t ^ 2 / 2 by ring, ← h2sin, hcancel, h2sin, hT,
        sub_self]
    exact sub_eq_zero.mp hdiff_zero

private theorem chebQuadAntideriv_abs_le {k : ℕ} (hk : 1 ≤ k) {t : ℝ}
    (ht : t ∈ Set.Icc (-2) 2) :
    |(chebQuadAntideriv k).eval t| ≤ 2 / (k : ℝ) := by
  have hk0 : k ≠ 0 := by omega
  have hhalf : t / 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hT_le : ∀ m : ℤ, |(Polynomial.Chebyshev.T ℝ m).eval (t / 2)| ≤ 1 := by
    intro m
    rw [← Real.cos_arccos hhalf.1 hhalf.2, Polynomial.Chebyshev.T_real_cos]
    exact Real.abs_cos_le_one _
  simp only [chebQuadAntideriv, hk0, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X,
    show (1 / 2 : ℝ) * t = t / 2 by ring, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hp1 : 0 < 2 * (k : ℝ) + 1 := by linarith
  have hp2 : 0 < 2 * (k : ℝ) - 1 := by linarith
  calc
    |(2 * (k : ℝ) + 1)⁻¹ * (Polynomial.Chebyshev.T ℝ ((2 * k + 1 : ℕ) : ℤ)).eval (t / 2) -
        (2 * (k : ℝ) - 1)⁻¹ * (Polynomial.Chebyshev.T ℝ ((2 * k - 1 : ℕ) : ℤ)).eval (t / 2)|
        ≤ |(2 * (k : ℝ) + 1)⁻¹ * (Polynomial.Chebyshev.T ℝ ((2 * k + 1 : ℕ) : ℤ)).eval (t / 2)| +
          |(2 * (k : ℝ) - 1)⁻¹ * (Polynomial.Chebyshev.T ℝ ((2 * k - 1 : ℕ) : ℤ)).eval (t / 2)| :=
          abs_sub _ _
    _ = (2 * (k : ℝ) + 1)⁻¹ * |(Polynomial.Chebyshev.T ℝ ((2 * k + 1 : ℕ) : ℤ)).eval (t / 2)| +
        (2 * (k : ℝ) - 1)⁻¹ * |(Polynomial.Chebyshev.T ℝ ((2 * k - 1 : ℕ) : ℤ)).eval (t / 2)| := by
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hp1), abs_of_pos (inv_pos.mpr hp2)]
    _ ≤ (2 * (k : ℝ) + 1)⁻¹ * 1 + (2 * (k : ℝ) - 1)⁻¹ * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hT_le _) (inv_pos.mpr hp1).le)
            (mul_le_mul_of_nonneg_left (hT_le _) (inv_pos.mpr hp2).le)
    _ ≤ 2 / (k : ℝ) := by
          rw [mul_one, mul_one, inv_eq_one_div, inv_eq_one_div]
          have h1 : 1 / (2 * (k : ℝ) + 1) ≤ 1 / (k : ℝ) :=
            one_div_le_one_div_of_le (by linarith) (by linarith)
          have h2 : 1 / (2 * (k : ℝ) - 1) ≤ 1 / (k : ℝ) :=
            one_div_le_one_div_of_le (by linarith) (by linarith)
          have h3 : 1 / (k : ℝ) + 1 / (k : ℝ) = 2 / (k : ℝ) := by ring
          linarith

/-- For any odd polynomial `A` of degree `≤ 2k + 1`, the centered difference
`A(x + c) - A(x - c)` is an even polynomial of degree `≤ 2k`. -/
private theorem hasParityDegree_shift_sub {k : ℕ} {A : ℝ[X]}
    (hA : HasParityDegree (2 * k + 1) A) (c : ℝ) :
    HasParityDegree (2 * k) (A.comp (X + Polynomial.C c) - A.comp (X - Polynomial.C c)) := by
  let D : ℝ[X] := A.comp (X + Polynomial.C c) - A.comp (X - Polynomial.C c)
  have hnegX : (-X : ℝ[X]) = Polynomial.C (-1 : ℝ) * X := by simp
  have hA_odd : A.comp (-X) = -A := by
    ext j
    rw [hnegX, coeff_comp_C_mul_X, Polynomial.coeff_neg]
    by_cases hAj : A.coeff j = 0
    · simp [hAj]
    · have ⟨hpar, _⟩ := hA j hAj
      have hodd : Odd j := Nat.odd_iff.mpr (by omega)
      rw [hodd.neg_one_pow]; ring
  have hD_even : D.comp (-X) = D := by
    have h1 : (X + Polynomial.C c).comp (-X) = -(X - Polynomial.C c) := by
      simp [sub_eq_add_neg]; abel
    have h2 : (X - Polynomial.C c).comp (-X) = -(X + Polynomial.C c) := by
      simp [sub_eq_add_neg]; abel
    have hc1 : (A.comp (X + Polynomial.C c)).comp (-X) = -A.comp (X - Polynomial.C c) := by
      rw [Polynomial.comp_assoc, h1, show -(X - Polynomial.C c) = (-X).comp (X - Polynomial.C c)
        by simp, ← Polynomial.comp_assoc, hA_odd, Polynomial.neg_comp]
    have hc2 : (A.comp (X - Polynomial.C c)).comp (-X) = -A.comp (X + Polynomial.C c) := by
      rw [Polynomial.comp_assoc, h2, show -(X + Polynomial.C c) = (-X).comp (X + Polynomial.C c)
        by simp, ← Polynomial.comp_assoc, hA_odd, Polynomial.neg_comp]
    simp only [D, Polynomial.sub_comp, hc1, hc2]; abel
  have hdeg_le : D.natDegree ≤ 2 * k + 1 := by
    have hAdeg : A.natDegree ≤ 2 * k + 1 := hA.natDegree_le
    have h1 : (A.comp (X + Polynomial.C c)).natDegree ≤ 2 * k + 1 := by
      have h := Polynomial.natDegree_comp_le (p := A) (q := X + Polynomial.C c)
      have hxc : (X + Polynomial.C c).natDegree ≤ 1 := by
        exact (Polynomial.natDegree_add_le _ _).trans (by simp)
      nlinarith
    have h2 : (A.comp (X - Polynomial.C c)).natDegree ≤ 2 * k + 1 := by
      have h := Polynomial.natDegree_comp_le (p := A) (q := X - Polynomial.C c)
      have hxc : (X - Polynomial.C c).natDegree ≤ 1 := by
        exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
      nlinarith
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)
  intro j hj
  have hjeven : j % 2 = 0 := by
    have heq := congr_arg (fun p : ℝ[X] ↦ p.coeff j) hD_even
    rw [hnegX, coeff_comp_C_mul_X] at heq
    by_contra hodd
    have h1 : (-1 : ℝ) ^ j = -1 := (Nat.odd_iff.mpr (by omega)).neg_one_pow
    rw [h1] at heq
    exact hj (by linarith)
  have hjle : j ≤ 2 * k + 1 := (Polynomial.le_natDegree_of_ne_zero hj).trans hdeg_le
  exact ⟨by omega, by omega⟩

private theorem bernoulli_sub_le_pow {u : ℝ} (hu1 : u ≤ 1) (N : ℕ) :
    1 - (N : ℝ) * u ≤ (1 - u) ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : 0 ≤ 1 - u := by linarith
    calc
      1 - ((n : ℝ) + 1) * u ≤ (1 - (n : ℝ) * u) * (1 - u) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg u]
      _ ≤ (1 - u) ^ n * (1 - u) := mul_le_mul_of_nonneg_right ih h1

private theorem intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    have hsum_eq : (fun z ↦ ∑ i ∈ insert x t, f i z) = fun z ↦ f x z + ∑ i ∈ t, f i z := by
      ext z; exact Finset.sum_insert hx
    rw [hsum_eq]
    exact (hf x (Finset.mem_insert_self x t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    have hfx := hf x (Finset.mem_insert_self x t)
    have hft := intervalIntegrable_finset_sum t f a b fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_eq : (fun z ↦ ∑ i ∈ insert x t, f i z) = fun z ↦ f x z + ∑ i ∈ t, f i z := by
      ext z; exact Finset.sum_insert hx
    rw [hsum_eq, intervalIntegral.integral_add hfx hft, Finset.sum_insert hx,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem landauNorm_ge {N : ℕ} (hN : 1 ≤ N) :
    1 / Real.sqrt (N : ℝ) ≤ ∫ t in (-2 : ℝ)..2, (1 - t ^ 2 / 4) ^ N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  let a : ℝ := 1 / Real.sqrt (N : ℝ)
  have ha_pos : 0 < a := div_pos zero_lt_one hsq_pos
  have ha_le1 : a ≤ 1 := by
    have : 1 ≤ Real.sqrt (N : ℝ) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hN)
    exact (div_le_one hsq_pos).mpr this
  have hcont : Continuous fun t : ℝ ↦ (1 - t ^ 2 / 4) ^ N := by fun_prop
  have hnn : ∀ t ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ (1 - t ^ 2 / 4) ^ N := fun t ht ↦
    pow_nonneg (by nlinarith [ht.1, ht.2]) N
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (a := (-2 : ℝ)) (b := -a) (c := a)
    (hcont.intervalIntegrable (μ := volume) _ _) (hcont.intervalIntegrable (μ := volume) _ _)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (a := (-2 : ℝ)) (b := a) (c := 2)
    (hcont.intervalIntegrable (μ := volume) _ _) (hcont.intervalIntegrable (μ := volume) _ _)
  have hleft : 0 ≤ ∫ t in (-2 : ℝ)..(-a), (1 - t ^ 2 / 4) ^ N :=
    intervalIntegral.integral_nonneg (by linarith) fun t ht ↦
      hnn t ⟨ht.1, by linarith [ht.2]⟩
  have hright : 0 ≤ ∫ t in a..2, (1 - t ^ 2 / 4) ^ N :=
    intervalIntegral.integral_nonneg (by linarith) fun t ht ↦
      hnn t ⟨by linarith [ht.1], ht.2⟩
  have hmid : 1 / Real.sqrt (N : ℝ) ≤ ∫ t in (-a)..a, (1 - t ^ 2 / 4) ^ N := by
    have hconst : ∫ _ in (-a)..a, (1 / 2 : ℝ) = 1 / Real.sqrt (N : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [a]; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by linarith)
      (continuous_const.intervalIntegrable (μ := volume) _ _)
      (hcont.intervalIntegrable (μ := volume) _ _) fun t ht ↦ ?_
    have ht2 : t ^ 2 ≤ 1 / (N : ℝ) := by
      have habs : |t| ≤ a := abs_le.mpr ht
      have hsq : t ^ 2 ≤ a ^ 2 := by nlinarith [abs_nonneg t, sq_abs t]
      have ha2 : a ^ 2 = 1 / (N : ℝ) := by
        dsimp only [a]
        rw [div_pow, one_pow, Real.sq_sqrt hNpos.le]
      rwa [ha2] at hsq
    have hu1 : t ^ 2 / 4 ≤ 1 := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have : 1 / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr hN1
      linarith
    have hb := bernoulli_sub_le_pow hu1 N
    have hNu : (N : ℝ) * (t ^ 2 / 4) ≤ 1 / 4 := by
      calc (N : ℝ) * (t ^ 2 / 4) ≤ (N : ℝ) * ((1 / (N : ℝ)) / 4) := by nlinarith
        _ = 1 / 4 := by field_simp [hNpos.ne']
    linarith
  linarith

private theorem landauTail_le {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2) :
    ∫ t in r..2, (1 - t ^ 2 / 4) ^ N ≤
      (2 / ((N : ℝ) * r)) * Real.exp (-((N : ℝ) * r ^ 2 / 4)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hcont1 : Continuous fun t : ℝ ↦ (1 - t ^ 2 / 4) ^ N := by fun_prop
  have hcont2 : Continuous fun t : ℝ ↦ (t / r) * Real.exp (-((N : ℝ) * t ^ 2 / 4)) := by fun_prop
  have hmono : ∫ t in r..2, (1 - t ^ 2 / 4) ^ N ≤
      ∫ t in r..2, (t / r) * Real.exp (-((N : ℝ) * t ^ 2 / 4)) := by
    refine intervalIntegral.integral_mono_on hr2 (hcont1.intervalIntegrable (μ := volume) _ _)
      (hcont2.intervalIntegrable (μ := volume) _ _) fun t ht ↦ ?_
    have ht_nn : 0 ≤ 1 - t ^ 2 / 4 := by nlinarith [ht.1, ht.2]
    have h1 : (1 - t ^ 2 / 4) ^ N ≤ Real.exp (-((N : ℝ) * t ^ 2 / 4)) := by
      calc
        (1 - t ^ 2 / 4) ^ N ≤ (Real.exp (-(t ^ 2 / 4))) ^ N :=
          pow_le_pow_left₀ ht_nn (by linarith [Real.add_one_le_exp (-(t ^ 2 / 4))]) N
        _ = Real.exp ((N : ℝ) * (-(t ^ 2 / 4))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-((N : ℝ) * t ^ 2 / 4)) := by congr 1; ring
    have htr : 1 ≤ t / r := (one_le_div hr0).mpr ht.1
    calc
      (1 - t ^ 2 / 4) ^ N ≤ 1 * Real.exp (-((N : ℝ) * t ^ 2 / 4)) := by simpa using h1
      _ ≤ (t / r) * Real.exp (-((N : ℝ) * t ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_right htr (Real.exp_pos _).le
  let F : ℝ → ℝ := fun t ↦ -(2 / ((N : ℝ) * r)) * Real.exp (-((N : ℝ) * t ^ 2 / 4))
  have hF : ∀ t ∈ Set.uIcc r 2,
      HasDerivAt F ((t / r) * Real.exp (-((N : ℝ) * t ^ 2 / 4))) t := by
    intro t _
    have harg : HasDerivAt (fun s : ℝ ↦ -((N : ℝ) * s ^ 2 / 4)) (-((N : ℝ) * t / 2)) t :=
      ((((hasDerivAt_pow 2 t).const_mul (N : ℝ)).div_const 4).neg).congr_deriv (by ring)
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-((N : ℝ) * s ^ 2 / 4)))
        (Real.exp (-((N : ℝ) * t ^ 2 / 4)) * -((N : ℝ) * t / 2)) t := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_exp (-((N : ℝ) * t ^ 2 / 4))).comp t harg
    exact (he.const_mul (-(2 / ((N : ℝ) * r)))).congr_deriv (by
      field_simp [hNpos.ne', hr0.ne'])
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (hcont2.intervalIntegrable (μ := volume) _ _)
  rw [hftc] at hmono
  dsimp only [F] at hmono
  have h2pos : 0 ≤ (2 / ((N : ℝ) * r)) * Real.exp (-((N : ℝ) * 2 ^ 2 / 4)) := by positivity
  linarith

/-- Elementary odd polynomial approximation for uniform singular value amplification
(GSLW19 Lemma 10 / Theorem 30, `main.tex:324-340`): for any `γ > 1` and `δ, ε ∈ (0, 1/2)`,
there exists an odd `m ≤ 203 * (γ / δ) * Real.log (γ / ε)` and `P ∈ ℝ[X]` with
`HasParityDegree m P`, `|P(x)| ≤ 1` on `[-1, 1]`, and `|P(x) - γ x| ≤ ε γ x` on
`[0, (1 - δ) / γ]`. -/
theorem exists_odd_amp_polynomial {γ δ ε : ℝ} (hγ : 1 < γ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ (m : ℕ) (P : ℝ[X]),
      m % 2 = 1 ∧
      (m : ℝ) ≤ 203 * (γ / δ) * Real.log (γ / ε) ∧
      HasParityDegree m P ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) ((1 - δ) / γ), |P.eval x - γ * x| ≤ ε * (γ * x)) := by
  have hγpos : 0 < γ := by linarith
  have hratio_gt2 : 2 < γ / δ := by
    rw [lt_div_iff₀ hδ0]; linarith
  have hge_gt2 : 2 < γ / ε := by
    rw [lt_div_iff₀ hε0]; linarith
  -- Logarithm `L = log (16 γ / ε)` satisfies `L > 3` and `L ≤ 5 * log (γ / ε)`
  let L : ℝ := Real.log (16 * γ / ε)
  have hL_gt3 : 3 < L := by
    have h32 : Real.exp 3 < 16 * γ / ε := by
      have he3 : Real.exp 3 < 32 := by
        have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        calc Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
          _ < 3 ^ 3 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
          _ < 32 := by norm_num
      have hgt32 : 32 < 16 * γ / ε := by
        have : 16 * 2 < 16 * (γ / ε) := by linarith
        linarith [show 16 * (γ / ε) = 16 * γ / ε by ring]
      linarith
    calc (3 : ℝ) = Real.log (Real.exp 3) := (Real.log_exp 3).symm
      _ < Real.log (16 * γ / ε) := Real.log_lt_log (Real.exp_pos 3) h32
  have hlog_ge_gt : Real.log 2 < Real.log (γ / ε) :=
    Real.log_lt_log (by norm_num) hge_gt2
  have hL_le5 : L ≤ 5 * Real.log (γ / ε) := by
    have h16 : (16 * γ / ε : ℝ) = (2 : ℝ) ^ 4 * (γ / ε) := by ring
    rw [show L = Real.log (16 * γ / ε) from rfl, h16,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    linarith
  -- Choose `N = ⌈64 (γ/δ)² L⌉₊` and `d = ⌈20 (γ/δ) L⌉₊`
  let N : ℕ := Nat.ceil (64 * (γ / δ) ^ 2 * L)
  let d : ℕ := Nat.ceil (20 * (γ / δ) * L)
  have hN_ge : 64 * (γ / δ) ^ 2 * L ≤ (N : ℝ) := Nat.le_ceil _
  have hN_lt : (N : ℝ) < 64 * (γ / δ) ^ 2 * L + 1 := Nat.ceil_lt_add_one (by positivity)
  have hd_ge : 20 * (γ / δ) * L ≤ (d : ℝ) := Nat.le_ceil _
  have hd_lt : (d : ℝ) < 20 * (γ / δ) * L + 1 := Nat.ceil_lt_add_one (by positivity)
  have hN_ge1 : 1 ≤ N := by
    have : (1 : ℝ) < (N : ℝ) := by nlinarith only [hN_ge, hratio_gt2, hL_gt3]
    exact_mod_cast this.le
  have hd_ge1 : 1 ≤ d := by
    have : (1 : ℝ) < (d : ℝ) := by nlinarith only [hd_ge, hratio_gt2, hL_gt3]
    exact_mod_cast this.le
  have hd_le_N : d ≤ N := by
    have hlt : (d : ℝ) ≤ (N : ℝ) := by
      have hsq : 2 * (γ / δ) < (γ / δ) ^ 2 := by nlinarith only [hratio_gt2]
      have h1 : 20 * (γ / δ) * L + 1 ≤ 64 * (γ / δ) ^ 2 * L := by
        nlinarith only [hsq, hratio_gt2, hL_gt3]
      linarith only [hd_lt, hN_ge, h1]
    exact_mod_cast hlt
  -- Parameters `c = (1 - δ/2)/γ` and `r = δ/(4γ)`
  let c : ℝ := (1 - δ / 2) / γ
  let r : ℝ := δ / (4 * γ)
  have hc_pos : 0 < c := div_pos (by linarith only [hδ1]) hγpos
  have hc_lt1 : c < 1 := (div_lt_one hγpos).mpr (by linarith only [hδ0, hγ])
  have hr_pos : 0 < r := div_pos hδ0 (by positivity)
  have hr_le2 : r ≤ 2 := by
    have : δ / (4 * γ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hδ0, hδ1, hγ]
    linarith only [this]
  -- Normalization constant `I_N = ∫_{-2}^2 (1 - t²/4)^N dt ≥ 1 / √N`
  let IN : ℝ := ∫ t in (-2 : ℝ)..2, (1 - t ^ 2 / 4) ^ N
  have hIN_ge : 1 / Real.sqrt (N : ℝ) ≤ IN := landauNorm_ge hN_ge1
  have hIN_pos : 0 < IN := lt_of_lt_of_le (by positivity) hIN_ge
  -- Truncated bump polynomial `Q(x) = (1/I_N) ∑_{k=0}^d c_k (A_k(x + c) - A_k(x - c))`
  let Q : ℝ[X] := Polynomial.C IN⁻¹ *
    ∑ k ∈ Finset.range (d + 1),
      Polynomial.C (landauCoeff N k) *
        ((chebQuadAntideriv k).comp (X + Polynomial.C c) -
         (chebQuadAntideriv k).comp (X - Polynomial.C c))
  let P : ℝ[X] := Polynomial.C ((1 - ε / 2) * γ) * X * Q
  have hQ_par : HasParityDegree (2 * d) Q := by
    intro j hj
    simp only [Q, Polynomial.coeff_C_mul] at hj
    have hsum := right_ne_zero_of_mul hj
    rw [coeff_finset_sum] at hsum
    obtain ⟨k, hk, hkne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.coeff_C_mul] at hkne
    have ⟨hpar, hle⟩ :=
      hasParityDegree_shift_sub (chebQuadAntideriv_hasParityDegree k) c j
        (right_ne_zero_of_mul hkne)
    exact ⟨by omega, by omega⟩
  let Q0 : ℝ → ℝ := fun x ↦ IN⁻¹ * ∫ t in (x - c)..(x + c), (1 - t ^ 2 / 4) ^ N
  have hQ0_eq : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      Q0 x = IN⁻¹ * ∑ k ∈ Finset.range (N + 1),
        landauCoeff N k *
          ((chebQuadAntideriv k).eval (x + c) - (chebQuadAntideriv k).eval (x - c)) := by
    intro x hx
    dsimp only [Q0]
    congr 1
    have hcongr : ∫ t in (x - c)..(x + c), (1 - t ^ 2 / 4) ^ N =
        ∫ t in (x - c)..(x + c), ∑ k ∈ Finset.range (N + 1),
          landauCoeff N k * (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (1 - t ^ 2 / 2) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by linarith only [hc_pos] : x - c ≤ x + c)] at ht
      exact landauKernel_eq_sum_chebyshev N
        ⟨by linarith only [hx.1, ht.1, hc_lt1], by linarith only [hx.2, ht.2, hc_lt1]⟩
    rw [hcongr, intervalIntegral_finset_sum]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]
      congr 1
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t ↦ (chebQuadAntideriv k).eval t)
        (f' := fun t ↦ (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (1 - t ^ 2 / 2))
        (fun t _ ↦ by
          have h := Polynomial.hasDerivAt (chebQuadAntideriv k) t
          rw [chebQuadAntideriv_deriv k, Polynomial.eval_comp, Polynomial.eval_sub,
            Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_X, show (1 : ℝ) - 1 / 2 * t ^ 2 = 1 - t ^ 2 / 2 by ring] at h
          exact h)
        (((Polynomial.Chebyshev.T ℝ (k : ℤ)).continuous.comp
            (by fun_prop : Continuous fun t : ℝ ↦ 1 - t ^ 2 / 2))
          |>.intervalIntegrable (μ := volume) _ _)
    · intro k _
      exact (continuous_const.mul ((Polynomial.Chebyshev.T ℝ (k : ℤ)).continuous.comp
        (by fun_prop : Continuous fun t : ℝ ↦ 1 - t ^ 2 / 2))).intervalIntegrable (μ := volume)
        _ _
  have hIN_inv : IN⁻¹ ≤ Real.sqrt (N : ℝ) := by
    have h := inv_anti₀ (by positivity) hIN_ge
    simpa [one_div] using h
  have hN_le65 : (N : ℝ) ≤ 65 * (γ / δ) ^ 2 * L := by
    have h1 : (1 : ℝ) ≤ (γ / δ) ^ 2 * L := by
      have hsq : (4 : ℝ) < (γ / δ) ^ 2 := by
        have := pow_lt_pow_left₀ hratio_gt2 (by norm_num) (by norm_num : 2 ≠ 0)
        linarith only [this, show (2 : ℝ) ^ 2 = 4 by norm_num]
      have hmul : 4 * 3 ≤ (γ / δ) ^ 2 * L :=
        mul_le_mul hsq.le hL_gt3.le (by norm_num) (by positivity)
      linarith only [hmul]
    linarith only [hN_lt, h1]
  have hd2_ge : 400 * (γ / δ) ^ 2 * L ^ 2 ≤ (d : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 20 * (γ / δ) * L) hd_ge 2
    linarith only [hsq, show (20 * (γ / δ) * L) ^ 2 = 400 * (γ / δ) ^ 2 * L ^ 2 by ring]
  have htrunc : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Q.eval x - Q0 x| ≤ ε / (4 * γ) := by
    intro x hx
    rw [hQ0_eq x hx]
    have hQeval : Q.eval x = IN⁻¹ * ∑ k ∈ Finset.range (d + 1),
        landauCoeff N k *
          ((chebQuadAntideriv k).eval (x + c) - (chebQuadAntideriv k).eval (x - c)) := by
      dsimp only [Q]
      rw [Polynomial.eval_mul, Polynomial.eval_C]
      congr 1
      change (Polynomial.evalRingHom x) _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by simp
    rw [hQeval, ← mul_sub]
    have hsub_sum :
        (∑ k ∈ Finset.range (d + 1),
            landauCoeff N k *
              ((chebQuadAntideriv k).eval (x + c) - (chebQuadAntideriv k).eval (x - c))) -
        (∑ k ∈ Finset.range (N + 1),
            landauCoeff N k *
              ((chebQuadAntideriv k).eval (x + c) - (chebQuadAntideriv k).eval (x - c))) =
        -(∑ k ∈ Finset.Icc (d + 1) N,
            landauCoeff N k *
              ((chebQuadAntideriv k).eval (x + c) - (chebQuadAntideriv k).eval (x - c))) := by
      have hsplit : Finset.range (N + 1) = Finset.range (d + 1) ∪ Finset.Icc (d + 1) N := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.range (d + 1)) (Finset.Icc (d + 1) N) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        have := Finset.mem_range.mp hk1
        have := (Finset.mem_Icc.mp hk2).1
        omega
      rw [hsplit, Finset.sum_union hdisj]; ring
    rw [hsub_sum, mul_neg, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hIN_pos)]
    have hsum_abs :
        |∑ k ∈ Finset.Icc (d + 1) N,
            landauCoeff N k *
              ((chebQuadAntideriv k).eval (x + c) - (chebQuadAntideriv k).eval (x - c))| ≤
          (4 / (d : ℝ)) * ∑ k ∈ Finset.Icc (d + 1) N, landauCoeff N k := by
      calc
        _ ≤ ∑ k ∈ Finset.Icc (d + 1) N,
              |landauCoeff N k *
                ((chebQuadAntideriv k).eval (x + c) - (chebQuadAntideriv k).eval (x - c))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Icc (d + 1) N, (4 / (d : ℝ)) * landauCoeff N k := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
          have hdk : (d : ℝ) ≤ (k : ℝ) := by
            have := (Finset.mem_Icc.mp hk).1; exact_mod_cast (by omega : d ≤ k)
          rw [abs_mul, abs_of_nonneg (landauCoeff_nonneg N k)]
          have hA1 := chebQuadAntideriv_abs_le hk1 (t := x + c)
            ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have hA2 := chebQuadAntideriv_abs_le hk1 (t := x - c)
            ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have hdiff : |(chebQuadAntideriv k).eval (x + c) -
              (chebQuadAntideriv k).eval (x - c)| ≤ 4 / (d : ℝ) := by
            have h4k : |(chebQuadAntideriv k).eval (x + c) -
                (chebQuadAntideriv k).eval (x - c)| ≤ 4 / (k : ℝ) := by
              calc _ ≤ |(chebQuadAntideriv k).eval (x + c)| +
                      |(chebQuadAntideriv k).eval (x - c)| := abs_sub _ _
                _ ≤ 2 / (k : ℝ) + 2 / (k : ℝ) := add_le_add hA1 hA2
                _ = 4 / (k : ℝ) := by ring
            exact h4k.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hdk)
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hdiff (landauCoeff_nonneg N k)
        _ = (4 / (d : ℝ)) * ∑ k ∈ Finset.Icc (d + 1) N, landauCoeff N k :=
          (Finset.mul_sum _ _ _).symm
    have hsqN_le : Real.sqrt (N : ℝ) ≤ (d : ℝ) / 4 := by
      have hsq : (N : ℝ) ≤ ((d : ℝ) / 4) ^ 2 := by
        have hstep : 65 * (γ / δ) ^ 2 * L ≤ 25 * (γ / δ) ^ 2 * L ^ 2 := by
          have hL3 : (65 : ℝ) ≤ 25 * L := by linarith
          have hmul := mul_le_mul_of_nonneg_right hL3 (by positivity : 0 ≤ (γ / δ) ^ 2 * L)
          linarith [show 65 * ((γ / δ) ^ 2 * L) = 65 * (γ / δ) ^ 2 * L by ring,
            show 25 * L * ((γ / δ) ^ 2 * L) = 25 * (γ / δ) ^ 2 * L ^ 2 by ring]
        have hd16 : 25 * (γ / δ) ^ 2 * L ^ 2 ≤ ((d : ℝ) / 4) ^ 2 := by
          linarith [show ((d : ℝ) / 4) ^ 2 = (d : ℝ) ^ 2 / 16 by ring]
        linarith
      calc Real.sqrt (N : ℝ) ≤ Real.sqrt (((d : ℝ) / 4) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = (d : ℝ) / 4 := Real.sqrt_sq (by positivity)
    have hexp_d : Real.exp (-((d : ℝ) ^ 2) / (4 * (N : ℝ))) ≤ ε / (16 * γ) := by
      have hL_le : L ≤ (d : ℝ) ^ 2 / (4 * (N : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have h4N : 4 * (N : ℝ) ≤ 260 * (γ / δ) ^ 2 * L := by linarith
        have hmul : L * (4 * (N : ℝ)) ≤ L * (260 * (γ / δ) ^ 2 * L) :=
          mul_le_mul_of_nonneg_left h4N (by positivity)
        have h260 : L * (260 * (γ / δ) ^ 2 * L) ≤ 400 * (γ / δ) ^ 2 * L ^ 2 := by
          have hnn : 0 ≤ (γ / δ) ^ 2 * L ^ 2 := by positivity
          linarith [show L * (260 * (γ / δ) ^ 2 * L) = 260 * ((γ / δ) ^ 2 * L ^ 2) by ring,
            show 400 * (γ / δ) ^ 2 * L ^ 2 = 400 * ((γ / δ) ^ 2 * L ^ 2) by ring]
        linarith
      calc
        Real.exp (-((d : ℝ) ^ 2) / (4 * (N : ℝ)))
            ≤ Real.exp (-L) :=
              Real.exp_le_exp.mpr (by rw [neg_div]; linarith only [hL_le])
        _ = (16 * γ / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = ε / (16 * γ) := by field_simp [hγpos.ne', hε0.ne']
    calc
      IN⁻¹ * |∑ k ∈ Finset.Icc (d + 1) N,
          landauCoeff N k *
            ((chebQuadAntideriv k).eval (x + c) - (chebQuadAntideriv k).eval (x - c))|
          ≤ Real.sqrt (N : ℝ) *
              ((4 / (d : ℝ)) * (2 * Real.exp (-((d : ℝ) ^ 2) / (4 * (N : ℝ))))) :=
            mul_le_mul hIN_inv
              (hsum_abs.trans (mul_le_mul_of_nonneg_left (landauCoeff_tail_le hN_ge1 hd_ge1)
                (by positivity)))
              (abs_nonneg _) (Real.sqrt_nonneg _)
      _ = (8 * (Real.sqrt (N : ℝ) / (d : ℝ))) * Real.exp (-((d : ℝ) ^ 2) / (4 * (N : ℝ))) := by
            ring
      _ ≤ (8 * (1 / 4)) * (ε / (16 * γ)) := by
            have hratio : Real.sqrt (N : ℝ) / (d : ℝ) ≤ 1 / 4 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            exact mul_le_mul (by linarith) hexp_d (Real.exp_pos _).le (by norm_num)
      _ ≤ ε / (4 * γ) := by
            have : 0 < ε / (16 * γ) := by positivity
            linarith [show (8 * (1 / 4) : ℝ) * (ε / (16 * γ)) = ε / (8 * γ) by ring,
              show ε / (4 * γ) = 2 * (ε / (8 * γ)) by ring]
  have hNr2 : L ≤ (N : ℝ) * r ^ 2 / 4 := by
    have hr2_eq : r ^ 2 = δ ^ 2 / (16 * γ ^ 2) := by dsimp only [r]; ring
    rw [hr2_eq]
    have h1 : 64 * (γ / δ) ^ 2 * L * (δ ^ 2 / (16 * γ ^ 2)) / 4 = L := by
      field_simp [hδ0.ne', hγpos.ne']; ring
    have h2 : 64 * (γ / δ) ^ 2 * L * (δ ^ 2 / (16 * γ ^ 2)) / 4 ≤
        (N : ℝ) * (δ ^ 2 / (16 * γ ^ 2)) / 4 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hN_ge (by positivity)) (by norm_num)
    linarith
  have htail_bound : (2 / (r * Real.sqrt (N : ℝ))) * Real.exp (-((N : ℝ) * r ^ 2 / 4)) ≤
      ε / (16 * γ) := by
    have hr_sqN : 2 ≤ r * Real.sqrt (N : ℝ) := by
      have hsq : (4 : ℝ) ≤ r ^ 2 * (N : ℝ) := by linarith only [hNr2, hL_gt3]
      have hsqrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr_pos.le] at hsqrt
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith only [hsqrt, h4]
    have hcoeff : 2 / (r * Real.sqrt (N : ℝ)) ≤ 1 :=
      (div_le_one (by positivity)).mpr hr_sqN
    have hexp : Real.exp (-((N : ℝ) * r ^ 2 / 4)) ≤ ε / (16 * γ) := by
      calc Real.exp (-((N : ℝ) * r ^ 2 / 4)) ≤ Real.exp (-L) :=
            Real.exp_le_exp.mpr (by linarith only [hNr2])
        _ = ε / (16 * γ) := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp [hγpos.ne', hε0.ne']
    calc
      (2 / (r * Real.sqrt (N : ℝ))) * Real.exp (-((N : ℝ) * r ^ 2 / 4))
          ≤ 1 * (ε / (16 * γ)) := mul_le_mul hcoeff hexp (Real.exp_pos _).le zero_le_one
      _ = ε / (16 * γ) := one_mul _
  refine ⟨2 * d + 1, P, by omega, ?_, ?_, ?_, ?_⟩
  · -- Degree bound: `2d + 1 ≤ 203 * (γ / δ) * log (γ / ε)`
    have hlog2 : (1 / 2 : ℝ) < Real.log (γ / ε) := by
      have : (1 / 2 : ℝ) < Real.log 2 := by
        have h := Real.log_two_gt_d9
        linarith only [h]
      linarith only [this, hlog_ge_gt]
    have hprod_gt1 : 1 < (γ / δ) * Real.log (γ / ε) := by
      have hmul : 2 * (1 / 2 : ℝ) < (γ / δ) * Real.log (γ / ε) :=
        mul_lt_mul'' hratio_gt2 hlog2 (by norm_num) (by norm_num)
      linarith only [hmul]
    have hd_bound : (d : ℝ) ≤ 101 * (γ / δ) * Real.log (γ / ε) := by
      have h1 : 20 * (γ / δ) * L ≤ 20 * (γ / δ) * (5 * Real.log (γ / ε)) :=
        mul_le_mul_of_nonneg_left hL_le5 (by positivity)
      linarith only [hd_lt, h1, hprod_gt1,
        show 20 * (γ / δ) * (5 * Real.log (γ / ε)) = 100 * (γ / δ) * Real.log (γ / ε) by ring]
    push_cast
    linarith only [hd_bound, hprod_gt1]
  · -- Parity-degree `2d + 1` for `P = C ((1 - ε/2) γ) * X * Q`
    intro j hj
    rw [show P = Polynomial.C ((1 - ε / 2) * γ) * (Q * X) by simp [P]; ring,
      Polynomial.coeff_C_mul] at hj
    have hQX := right_ne_zero_of_mul hj
    cases j with
    | zero => simp at hQX
    | succ j' =>
      rw [Polynomial.coeff_mul_X] at hQX
      have ⟨hpar, hle⟩ := hQ_par j' hQX
      exact ⟨by omega, by omega⟩
  · -- Prove `|P.eval x| ≤ 1` for all `x ∈ [-1, 1]`
    have hQ_even : ∀ x : ℝ, Q.eval (-x) = Q.eval x := by
      intro x
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hQj : Q.coeff j = 0
      · simp [hQj]
      · have ⟨hpar, _⟩ := hQ_par j hQj
        have heven : Even j := Nat.even_iff.mpr (by omega)
        rw [heven.neg_pow]
    have hP_pos : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P.eval x| ≤ 1 := by
      intro x hx
      have hxIcc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith only [hx.1], hx.2⟩
      have htr := htrunc x hxIcc
      have hQ0_bounds : 0 ≤ Q0 x ∧ Q0 x ≤ 1 := by
        have hcont : Continuous fun t : ℝ ↦ (1 - t ^ 2 / 4) ^ N := by fun_prop
        have hnn : ∀ t ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ (1 - t ^ 2 / 4) ^ N := fun t ht ↦
          pow_nonneg (by nlinarith only [ht.1, ht.2]) N
        have h1 : 0 ≤ ∫ t in (x - c)..(x + c), (1 - t ^ 2 / 4) ^ N :=
          intervalIntegral.integral_nonneg (by linarith only [hc_pos]) fun t ht ↦
            hnn t ⟨by linarith only [hx.1, ht.1, hc_lt1], by linarith only [hx.2, ht.2, hc_lt1]⟩
        have h2 : ∫ t in (x - c)..(x + c), (1 - t ^ 2 / 4) ^ N ≤ IN := by
          have hs1 := intervalIntegral.integral_add_adjacent_intervals
            (a := (-2 : ℝ)) (b := x - c) (c := x + c)
            (hcont.intervalIntegrable (μ := volume) _ _)
            (hcont.intervalIntegrable (μ := volume) _ _)
          have hs2 := intervalIntegral.integral_add_adjacent_intervals
            (a := (-2 : ℝ)) (b := x + c) (c := 2)
            (hcont.intervalIntegrable (μ := volume) _ _)
            (hcont.intervalIntegrable (μ := volume) _ _)
          have hL : 0 ≤ ∫ t in (-2 : ℝ)..(x - c), (1 - t ^ 2 / 4) ^ N :=
            intervalIntegral.integral_nonneg (by linarith only [hx.1, hc_lt1]) fun t ht ↦
              hnn t ⟨ht.1, by linarith only [hx.2, ht.2, hc_pos]⟩
          have hR : 0 ≤ ∫ t in (x + c)..2, (1 - t ^ 2 / 4) ^ N :=
            intervalIntegral.integral_nonneg (by linarith only [hx.2, hc_lt1]) fun t ht ↦
              hnn t ⟨by linarith only [hx.1, ht.1, hc_pos], ht.2⟩
          dsimp only [IN]; linarith only [hs1, hs2, hL, hR]
        refine ⟨mul_nonneg (inv_pos.mpr hIN_pos).le h1, ?_⟩
        dsimp only [Q0]
        rw [inv_mul_le_iff₀ hIN_pos, mul_one]
        exact h2
      have hPeval : |P.eval x| = (1 - ε / 2) * (γ * x) * |Q.eval x| := by
        simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, abs_mul]
        rw [abs_of_pos (by linarith only [hε1] : 0 < 1 - ε / 2), abs_of_pos hγpos,
          abs_of_nonneg hx.1]
        ring
      rw [hPeval]
      by_cases hx_hi : x ≤ (1 - δ / 4) / γ
      · have hγx_le1 : γ * x ≤ 1 := by
          have := (le_div_iff₀ hγpos).mp hx_hi
          linarith only [this, hδ0]
        have hQ_le : |Q.eval x| ≤ 1 + ε / 4 := by
          have habs : |Q.eval x| ≤ Q0 x + |Q.eval x - Q0 x| := by
            have := abs_add_le (Q0 x) (Q.eval x - Q0 x)
            rw [add_sub_cancel, abs_of_nonneg hQ0_bounds.1] at this
            exact this
          have hdiv : ε / (4 * γ) ≤ ε / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hγ, hε0]
          linarith only [habs, hQ0_bounds.2, htr, hdiv]
        have hmul1 : (1 - ε / 2) * (γ * x) * |Q.eval x| ≤ (1 - ε / 2) * 1 * (1 + ε / 4) := by
          have h1 : (1 - ε / 2) * (γ * x) ≤ (1 - ε / 2) * 1 :=
            mul_le_mul_of_nonneg_left hγx_le1 (by linarith only [hε1])
          exact mul_le_mul h1 hQ_le (abs_nonneg _) (by linarith only [hε1])
        have hprod1 : (1 - ε / 2) * 1 * (1 + ε / 4) ≤ 1 := by nlinarith only [hε0, hε1]
        linarith only [hmul1, hprod1]
      · push Not at hx_hi
        have hxc_ge_r : r ≤ x - c := by
          have : (1 - δ / 4) / γ - (1 - δ / 2) / γ = δ / (4 * γ) := by
            field_simp [hγpos.ne']; ring
          dsimp only [r, c]; linarith only [hx_hi, this]
        have hQ0_small : Q0 x ≤ ε / (16 * γ) := by
          have hcont : Continuous fun t : ℝ ↦ (1 - t ^ 2 / 4) ^ N := by fun_prop
          have hnn : ∀ t ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ (1 - t ^ 2 / 4) ^ N := fun t ht ↦
            pow_nonneg (by nlinarith only [ht.1, ht.2]) N
          have hint_le : ∫ t in (x - c)..(x + c), (1 - t ^ 2 / 4) ^ N ≤
              ∫ t in r..2, (1 - t ^ 2 / 4) ^ N := by
            have hs1 := intervalIntegral.integral_add_adjacent_intervals
              (a := r) (b := x - c) (c := x + c)
              (hcont.intervalIntegrable (μ := volume) _ _)
              (hcont.intervalIntegrable (μ := volume) _ _)
            have hs2 := intervalIntegral.integral_add_adjacent_intervals
              (a := r) (b := x + c) (c := 2)
              (hcont.intervalIntegrable (μ := volume) _ _)
              (hcont.intervalIntegrable (μ := volume) _ _)
            have hL : 0 ≤ ∫ t in r..(x - c), (1 - t ^ 2 / 4) ^ N :=
              intervalIntegral.integral_nonneg hxc_ge_r fun t ht ↦
                hnn t ⟨by linarith only [ht.1, hr_pos], by linarith only [hx.2, ht.2, hc_pos]⟩
            have hR : 0 ≤ ∫ t in (x + c)..2, (1 - t ^ 2 / 4) ^ N :=
              intervalIntegral.integral_nonneg (by linarith only [hx.2, hc_lt1]) fun t ht ↦
                hnn t ⟨by linarith only [hx.1, ht.1, hc_pos], ht.2⟩
            linarith only [hs1, hs2, hL, hR]
          calc
            Q0 x ≤ Real.sqrt (N : ℝ) *
                ((2 / ((N : ℝ) * r)) * Real.exp (-((N : ℝ) * r ^ 2 / 4))) :=
              mul_le_mul hIN_inv (hint_le.trans (landauTail_le hN_ge1 hr_pos hr_le2))
                (intervalIntegral.integral_nonneg (by linarith only [hc_pos]) fun t ht ↦
                  hnn t ⟨by linarith only [hx.1, ht.1, hc_lt1],
                    by linarith only [hx.2, ht.2, hc_lt1]⟩)
                (Real.sqrt_nonneg _)
            _ = (2 / (r * Real.sqrt (N : ℝ))) * Real.exp (-((N : ℝ) * r ^ 2 / 4)) := by
              have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
                Real.mul_self_sqrt (by positivity)
              have hfrac : Real.sqrt (N : ℝ) * (2 / ((N : ℝ) * r)) =
                  2 / (r * Real.sqrt (N : ℝ)) := by
                rw [← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]
                linear_combination 2 * r * hsq
              rw [← mul_assoc, hfrac]
            _ ≤ ε / (16 * γ) := htail_bound
        have hQ_small : |Q.eval x| ≤ 5 * ε / (16 * γ) := by
          have habs : |Q.eval x| ≤ Q0 x + |Q.eval x - Q0 x| := by
            have := abs_add_le (Q0 x) (Q.eval x - Q0 x)
            rw [add_sub_cancel, abs_of_nonneg hQ0_bounds.1] at this
            exact this
          linarith only [habs, hQ0_small, htr,
            show ε / (16 * γ) + ε / (4 * γ) = 5 * ε / (16 * γ) by ring]
        have h1 : (1 - ε / 2) * (γ * x) * |Q.eval x| ≤ 1 * (γ * 1) * (5 * ε / (16 * γ)) := by
          have ha : (1 - ε / 2) * (γ * x) ≤ 1 * (γ * 1) := by
            have hγx : γ * x ≤ γ * 1 := mul_le_mul_of_nonneg_left hx.2 hγpos.le
            exact mul_le_mul (by linarith only [hε0]) hγx (mul_nonneg hγpos.le hx.1) zero_le_one
          exact mul_le_mul ha hQ_small (abs_nonneg _) (by positivity)
        have h2 : 1 * (γ * 1) * (5 * ε / (16 * γ)) = 5 * ε / 16 := by
          field_simp [hγpos.ne']
        linarith only [h1, h2, hε1]
    intro x hx
    by_cases hx0 : 0 ≤ x
    · exact hP_pos x ⟨hx0, hx.2⟩
    · have hnx : -x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith only [hx0], by linarith only [hx.1]⟩
      have hodd_eval : P.eval x = -P.eval (-x) := by
        simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hQ_even x]
        ring
      rw [hodd_eval, abs_neg]
      exact hP_pos (-x) hnx
  · -- Relative accuracy on `[0, (1 - δ) / γ]`: `|P(x) - γ x| ≤ ε * (γ x)`
    intro x hx
    have hx_le1 : x ≤ 1 := hx.2.trans ((div_le_one hγpos).mpr (by linarith only [hδ0, hγ]))
    have hxIcc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith only [hx.1], hx_le1⟩
    have htr : |Q.eval x - Q0 x| ≤ ε / 4 := by
      have hdiv : ε / (4 * γ) ≤ ε / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hγ, hε0]
      exact (htrunc x hxIcc).trans hdiv
    -- `|Q0 x - 1| ≤ ε / 4` since `[-r, r] ⊆ [x - c, x + c]`
    have hQ0_close : |Q0 x - 1| ≤ ε / 4 := by
      have hcont : Continuous fun t : ℝ ↦ (1 - t ^ 2 / 4) ^ N := by fun_prop
      have hnn : ∀ t ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ (1 - t ^ 2 / 4) ^ N := fun t ht ↦
        pow_nonneg (by nlinarith only [ht.1, ht.2]) N
      have hxm_le : x - c ≤ -r := by
        have h1 : (1 - δ) / γ - (1 - δ / 2) / γ = -(δ / (2 * γ)) := by
          field_simp [hγpos.ne']; ring
        have h2 : δ / (4 * γ) ≤ δ / (2 * γ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hδ0, hγpos]
        dsimp only [r, c]; linarith only [hx.2, h1, h2]
      have hxp_ge : r ≤ x + c := by
        have h1 : δ / (4 * γ) ≤ (1 - δ / 2) / γ := by
          rw [div_le_div_iff₀ (by positivity) hγpos]; nlinarith only [hδ0, hδ1, hγpos]
        dsimp only [r, c]; linarith only [hx.1, h1]
      have hs1 := intervalIntegral.integral_add_adjacent_intervals
        (a := (-2 : ℝ)) (b := x - c) (c := x + c)
        (hcont.intervalIntegrable (μ := volume) _ _) (hcont.intervalIntegrable (μ := volume) _ _)
      have hs2 := intervalIntegral.integral_add_adjacent_intervals
        (a := (-2 : ℝ)) (b := x + c) (c := 2)
        (hcont.intervalIntegrable (μ := volume) _ _) (hcont.intervalIntegrable (μ := volume) _ _)
      have htailL : ∫ t in (-2 : ℝ)..(x - c), (1 - t ^ 2 / 4) ^ N ≤
          ∫ t in r..2, (1 - t ^ 2 / 4) ^ N := by
        have hsub : ∫ t in (-2 : ℝ)..(x - c), (1 - t ^ 2 / 4) ^ N ≤
            ∫ t in (-2 : ℝ)..(-r), (1 - t ^ 2 / 4) ^ N := by
          have hs := intervalIntegral.integral_add_adjacent_intervals
            (a := (-2 : ℝ)) (b := x - c) (c := -r)
            (hcont.intervalIntegrable (μ := volume) _ _)
            (hcont.intervalIntegrable (μ := volume) _ _)
          have hmid : 0 ≤ ∫ t in (x - c)..(-r), (1 - t ^ 2 / 4) ^ N :=
            intervalIntegral.integral_nonneg hxm_le fun t ht ↦
              hnn t ⟨by linarith only [hx.1, ht.1, hc_lt1], by linarith only [ht.2, hr_pos]⟩
          linarith only [hs, hmid]
        have hsym : ∫ t in (-2 : ℝ)..(-r), (1 - t ^ 2 / 4) ^ N =
            ∫ t in r..2, (1 - t ^ 2 / 4) ^ N := by
          have h := intervalIntegral.integral_comp_neg (a := r) (b := 2)
            (f := fun t : ℝ ↦ (1 - t ^ 2 / 4) ^ N)
          simpa [neg_sq] using h.symm
        linarith only [hsub, hsym]
      have htailR : ∫ t in (x + c)..2, (1 - t ^ 2 / 4) ^ N ≤
          ∫ t in r..2, (1 - t ^ 2 / 4) ^ N := by
        have hs := intervalIntegral.integral_add_adjacent_intervals
          (a := r) (b := x + c) (c := 2)
          (hcont.intervalIntegrable (μ := volume) _ _) (hcont.intervalIntegrable (μ := volume) _ _)
        have hmid : 0 ≤ ∫ t in r..(x + c), (1 - t ^ 2 / 4) ^ N :=
          intervalIntegral.integral_nonneg hxp_ge fun t ht ↦
            hnn t ⟨by linarith only [ht.1, hr_pos], by linarith only [hx_le1, ht.2, hc_lt1]⟩
        linarith only [hs, hmid]
      have hdiff_nn : 0 ≤ 1 - Q0 x := by
        dsimp only [Q0]
        rw [sub_nonneg, inv_mul_le_iff₀ hIN_pos, mul_one]
        have hL : 0 ≤ ∫ t in (-2 : ℝ)..(x - c), (1 - t ^ 2 / 4) ^ N :=
          intervalIntegral.integral_nonneg (by linarith only [hx.1, hc_lt1]) fun t ht ↦
            hnn t ⟨ht.1, by linarith only [hx_le1, ht.2, hc_pos]⟩
        have hR : 0 ≤ ∫ t in (x + c)..2, (1 - t ^ 2 / 4) ^ N :=
          intervalIntegral.integral_nonneg (by linarith only [hx_le1, hc_lt1]) fun t ht ↦
            hnn t ⟨by linarith only [hx.1, ht.1, hc_pos], ht.2⟩
        dsimp only [IN]; linarith only [hs1, hs2, hL, hR]
      have hdiff_le : 1 - Q0 x ≤ ε / 4 := by
        have heq : 1 - Q0 x = IN⁻¹ *
            ((∫ t in (-2 : ℝ)..(x - c), (1 - t ^ 2 / 4) ^ N) +
             (∫ t in (x + c)..2, (1 - t ^ 2 / 4) ^ N)) := by
          dsimp only [Q0]
          have hsum : IN - ∫ t in (x - c)..(x + c), (1 - t ^ 2 / 4) ^ N =
              (∫ t in (-2 : ℝ)..(x - c), (1 - t ^ 2 / 4) ^ N) +
              (∫ t in (x + c)..2, (1 - t ^ 2 / 4) ^ N) := by
            dsimp only [IN]; linarith only [hs1, hs2]
          rw [← hsum, mul_sub, inv_mul_cancel₀ hIN_pos.ne']
        rw [heq]
        have h2tail : (∫ t in (-2 : ℝ)..(x - c), (1 - t ^ 2 / 4) ^ N) +
            (∫ t in (x + c)..2, (1 - t ^ 2 / 4) ^ N) ≤
            2 * ((2 / ((N : ℝ) * r)) * Real.exp (-((N : ℝ) * r ^ 2 / 4))) := by
          linarith only [htailL, htailR, landauTail_le hN_ge1 hr_pos hr_le2]
        have hnn_sum : 0 ≤ (∫ t in (-2 : ℝ)..(x - c), (1 - t ^ 2 / 4) ^ N) +
            (∫ t in (x + c)..2, (1 - t ^ 2 / 4) ^ N) := by
          refine add_nonneg
            (intervalIntegral.integral_nonneg (by linarith only [hx.1, hc_lt1]) fun t ht ↦
              hnn t ⟨ht.1, by linarith only [hx_le1, ht.2, hc_pos]⟩)
            (intervalIntegral.integral_nonneg (by linarith only [hx_le1, hc_lt1]) fun t ht ↦
              hnn t ⟨by linarith only [hx.1, ht.1, hc_pos], ht.2⟩)
        calc
          IN⁻¹ * ((∫ t in (-2 : ℝ)..(x - c), (1 - t ^ 2 / 4) ^ N) +
              (∫ t in (x + c)..2, (1 - t ^ 2 / 4) ^ N))
              ≤ Real.sqrt (N : ℝ) *
                  (2 * ((2 / ((N : ℝ) * r)) * Real.exp (-((N : ℝ) * r ^ 2 / 4)))) :=
                mul_le_mul hIN_inv h2tail hnn_sum (Real.sqrt_nonneg _)
          _ = 2 * ((2 / (r * Real.sqrt (N : ℝ))) * Real.exp (-((N : ℝ) * r ^ 2 / 4))) := by
                have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
                  Real.mul_self_sqrt (by positivity)
                have hfrac : Real.sqrt (N : ℝ) * (2 / ((N : ℝ) * r)) =
                    2 / (r * Real.sqrt (N : ℝ)) := by
                  rw [← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]
                  linear_combination 2 * r * hsq
                calc Real.sqrt (N : ℝ) *
                      (2 * ((2 / ((N : ℝ) * r)) * Real.exp (-((N : ℝ) * r ^ 2 / 4))))
                    = 2 * ((Real.sqrt (N : ℝ) * (2 / ((N : ℝ) * r))) *
                        Real.exp (-((N : ℝ) * r ^ 2 / 4))) := by ring
                  _ = 2 * ((2 / (r * Real.sqrt (N : ℝ))) *
                        Real.exp (-((N : ℝ) * r ^ 2 / 4))) := by rw [hfrac]
          _ ≤ 2 * (ε / (16 * γ)) := by linarith only [htail_bound]
          _ ≤ ε / 4 := by
                have hdiv : ε / (8 * γ) ≤ ε / 4 := by
                  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hγ, hε0]
                linarith only [hdiv, show 2 * (ε / (16 * γ)) = ε / (8 * γ) by ring]
      rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
      exact hdiff_le
    -- 3) Combine `|Q(x) - 1| ≤ ε / 2` with `P(x) - γ x = (γ x) * ((1 - ε/2) Q(x) - 1)`
    have hQ_close : |Q.eval x - 1| ≤ ε / 2 := by
      have := abs_add_le (Q.eval x - Q0 x) (Q0 x - 1)
      rw [sub_add_sub_cancel] at this
      linarith only [this, htr, hQ0_close]
    have hPeval_sub : P.eval x - γ * x = (γ * x) * ((1 - ε / 2) * (Q.eval x - 1) - ε / 2) := by
      simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
    rw [hPeval_sub, abs_mul, abs_of_nonneg (mul_nonneg hγpos.le hx.1), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hγpos.le hx.1)
    calc
      |(1 - ε / 2) * (Q.eval x - 1) - ε / 2|
          ≤ |(1 - ε / 2) * (Q.eval x - 1)| + |ε / 2| := abs_sub _ _
      _ = (1 - ε / 2) * |Q.eval x - 1| + ε / 2 := by
            rw [abs_mul, abs_of_pos (show 0 < 1 - ε / 2 by linarith only [hε1]),
              abs_of_pos (show 0 < ε / 2 by linarith only [hε0])]
      _ ≤ 1 * (ε / 2) + ε / 2 := by
            have h1 : (1 - ε / 2) * |Q.eval x - 1| ≤ 1 * (ε / 2) :=
              mul_le_mul (by linarith only [hε0]) hQ_close (abs_nonneg _) zero_le_one
            linarith only [h1]
      _ = ε := by ring


end Papers.arxiv_2503_18696
