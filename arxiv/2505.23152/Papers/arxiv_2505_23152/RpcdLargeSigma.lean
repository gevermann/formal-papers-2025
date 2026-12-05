module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghwa Kim, Jaewook Lee, Chulhee Yun,
   "Provable Benefit of Random Permutations over Uniform Sampling in Stochastic Coordinate
   Descent", arXiv:2505.23152, https://arxiv.org/abs/2505.23152. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2505_23152.RpcdPolynomials

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Case III Analytic Bounds for RPCD ($\sigma \in [4/5, 1]$)

Formalizes Case III ($\sigma \in [0.8, 1]$) of the RPCD upper bound (`thm:rpcdub`) in Appendix B
of `arXiv:2505.23152` (`secb.tex:1039-1360`), all under standard Lean axioms:

- Elementary logarithm inequalities (`lem:logineq1`--`lem:logineq3`).
- Bounds on $L s_n - n$ (`lem:gammaub1`), $r_n^2/(n(n-1)) \le e^{-2}$, and $\gamma/(n(n-1)) \le
  e^{-2}$ (`eq:gammaub`).
- Exponential bound $x^{x/(1-x)} - x^{1/(1-x)} \le e^{-(4\log 2)x}$ and $\delta/(n-1) \le
  \frac{n}{n-1}\frac{1}{8\log 2}$ (`eq:deltaub`).
- Upper and lower bounds on $\alpha/(n(n-1))$ (`eq:alphaub`, `eq:alphalb1`, `eq:alphalb`) via
  $(x/(x+1))^{x-1} - 1/x \le 1/e$, and the upper bound on $\beta$ (`eq:betaub`).
- Envelopes $U_1(n, \sigma), U_2(n, \sigma)$ and final Case III bounds `caseIII_T1_bound` and
  `caseIII_T2_bound` for all $2 \le k \le n$ and $\sigma \in [4/5, 1]$.

## Source correspondence

Case III (`secb.tex:1039-1360`, `lem:logineq1`--`lem:logineq3`, `lem:gammaub1`, `eq:gammaub`,
`eq:deltaub`, `eq:alphaub`, `eq:alphalb1`, `eq:alphalb`, `eq:betaub`) of `arXiv:2505.23152`.

## Formalization Notes

None.
-/

open scoped BigOperators

namespace Papers.arxiv_2505_23152

public section

private lemma mono_of_hasDeriv {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hc : ContinuousOn f D) (hd : ∀ t ∈ interior D, HasDerivAt f (f' t) t)
    (hnn : ∀ t ∈ interior D, 0 ≤ f' t) : MonotoneOn f D :=
  monotoneOn_of_deriv_nonneg hD hc
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hd t ht).deriv]; exact hnn t ht)

private lemma anti_of_hasDeriv {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hc : ContinuousOn f D) (hd : ∀ t ∈ interior D, HasDerivAt f (f' t) t)
    (hnp : ∀ t ∈ interior D, f' t ≤ 0) : AntitoneOn f D :=
  antitoneOn_of_deriv_nonpos hD hc
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hd t ht).deriv]; exact hnp t ht)

private lemma max_of_unimodal {a c b : ℝ} {f f' : ℝ → ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hd : ∀ t : ℝ, HasDerivAt f (f' t) t) (h1 : ∀ t ∈ Set.Icc a c, 0 ≤ f' t)
    (h2 : ∀ t ∈ Set.Icc c b, f' t ≤ 0) {s : ℝ} (hs : s ∈ Set.Icc a b) : f s ≤ f c := by
  rcases le_total s c with hsc | hcs
  · exact mono_of_hasDeriv (convex_Icc a c)
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
      (fun t ht => h1 t (interior_subset ht)) ⟨hs.1, hsc⟩ ⟨hac, le_rfl⟩ hsc
  · exact anti_of_hasDeriv (convex_Icc c b)
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
      (fun t ht => h2 t (interior_subset ht)) ⟨le_rfl, hcb⟩ ⟨hcs, hs.2⟩ hcs

private lemma log_div_add_one {t : ℝ} (ht : 0 < t) :
    Real.log (t / (t + 1)) = -Real.log (1 + 1 / t) := by
  rw [show t / (t + 1) = (1 + 1 / t)⁻¹ by field_simp [ht.ne', (by linarith : t + 1 ≠ 0)],
    Real.log_inv]

private lemma hasDerivAt_sub_one_mul_log_div {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => (s - 1) * Real.log (s / (s + 1)))
      (Real.log (t / (t + 1)) + (t - 1) / (t * (t + 1))) t := by
  have ht1 : t + 1 ≠ 0 := by linarith
  have hq : HasDerivAt (fun s : ℝ => s / (s + 1)) (1 / (t + 1) ^ 2) t := by
    convert (hasDerivAt_id t).div ((hasDerivAt_id t).add_const 1) ht1 using 1
    · ext s; simp
    · simp only [id_eq]; ring
  have hlog : HasDerivAt (fun s : ℝ => Real.log (s / (s + 1))) (1 / (t * (t + 1))) t := by
    convert hq.log (div_pos ht (by linarith)).ne' using 1; field_simp [ht.ne', ht1]
  convert ((hasDerivAt_id t).sub_const 1).mul hlog using 1
  · ext s; simp
  · simp only [id_eq]; ring

private lemma inv_one_add_le_five_ninths {σ : ℝ} (hσ : 4 / 5 ≤ σ) : 1 / (1 + σ) ≤ 5 / 9 := by
  rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 9)]; linarith

private lemma sSum_eq_sum (n : ℕ) (σ : ℝ) : sSum n σ = ∑ i : Fin n, σ ^ (i : ℕ) := sSum_def n σ
private lemma sSum_one (n : ℕ) : sSum n 1 = (n : ℝ) := by rw [sSum_eq_sum]; simp
private lemma tSum_eq_sum (n : ℕ) (σ : ℝ) : tSum n σ = ∑ i : Fin n, σ ^ (2 * (i : ℕ)) :=
  tSum_def n σ
private lemma maxEigPi_eq (n : ℕ) (σ : ℝ) : maxEigPi n σ = (n : ℝ) - ((n : ℝ) - 1) * σ :=
  maxEigPi_def n σ
private lemma gammaVal_eq (n : ℕ) (σ : ℝ) :
    gammaVal n σ = (∑ i : Fin n, (1 - maxEigPi n σ * σ ^ (i : ℕ))) ^ 2 := gammaVal_def n σ
private lemma deltaVal_eq (n : ℕ) (σ : ℝ) :
    deltaVal n σ = ∑ i : Fin n, (σ ^ n - σ ^ ((i : ℕ) + 1)) ^ 2 := deltaVal_def n σ
private lemma T1Val_eq (n : ℕ) (σ : ℝ) :
    T1Val n σ = (n : ℝ) * (betaVal n σ + deltaVal n σ) - (alphaVal n σ + gammaVal n σ) :=
  T1Val_def n σ
private lemma T2Val_eq (n : ℕ) (σ : ℝ) :
    T2Val n σ = (alphaVal n σ + gammaVal n σ) - (betaVal n σ + deltaVal n σ) := T2Val_def n σ

/-! ### Section 1: Elementary Logarithm Inequalities (`lem:logineq1`--`lem:logineq3`) -/

/-- `lem:logineq1` (`secb.tex:1044-1049`): $\frac{x}{1+x} \le \log(1+x)$ for $x > -1$. -/
theorem log_one_add_ge_div {x : ℝ} (hx : -1 < x) : x / (1 + x) ≤ Real.log (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  simpa [show 1 - (1 + x)⁻¹ = x / (1 + x) by field_simp [hpos.ne']; ring] using
    Real.one_sub_inv_le_log_of_pos hpos

/-- `lem:logineq2` (`secb.tex:1051-1058`): $\frac{2}{2+x} \le \frac{\log(1+x)}{x}$ for $x > -1$
with $x \ne 0$. -/
theorem log_one_add_div_ge {x : ℝ} (hx : -1 < x) (hx0 : x ≠ 0) :
    2 / (2 + x) ≤ Real.log (1 + x) / x := by
  let f : ℝ → ℝ := fun t => (2 + t) * Real.log (1 + t) - 2 * t
  have hderiv : ∀ t ∈ Set.Ioi (-1 : ℝ), HasDerivAt f (Real.log (1 + t) - t / (1 + t)) t := by
    intro t ht
    have ht1 : 1 + t ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
    have h1 : HasDerivAt (fun s : ℝ => 2 + s) 1 t := (hasDerivAt_id t).const_add 2
    have h2 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 + t)⁻¹ t := by
      simpa using ((hasDerivAt_id t).const_add 1).log ht1
    have h3 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    convert (h1.mul h2).sub h3 using 1; field_simp [ht1]; ring
  have hmono : MonotoneOn f (Set.Ioi (-1 : ℝ)) :=
    mono_of_hasDeriv (convex_Ioi (-1 : ℝ))
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => hderiv t (interior_subset ht))
      (fun t ht => by linarith [log_one_add_ge_div (Set.mem_Ioi.mp (interior_subset ht))])
  have h0 : f 0 = 0 := by simp [f]
  have h2x : 0 < 2 + x := by linarith
  rcases lt_or_gt_of_ne hx0 with hlt | hgt
  · have hfx : f x ≤ 0 := h0 ▸ hmono hx (by norm_num : (-1 : ℝ) < 0) hlt.le
    rw [div_le_iff₀ h2x, show Real.log (1 + x) / x * (2 + x) = ((2 + x) * Real.log (1 + x)) / x
        by ring, le_div_iff_of_neg hlt]
    dsimp [f] at hfx; linarith
  · have hfx : 0 ≤ f x := h0 ▸ hmono (by norm_num : (-1 : ℝ) < 0) hx hgt.le
    rw [div_le_div_iff₀ h2x hgt]; dsimp [f] at hfx; linarith

/-- `lem:logineq3` (`secb.tex:1060-1065`): $x - \frac{x^2}{2} \le \log(1+x)$ for $x \ge 0$. -/
theorem log_one_add_ge_sub_half_sq {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - t + t ^ 2 / 2
  have hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (t ^ 2 / (1 + t)) t := fun t ht => by
    have ht1 : 1 + t ≠ 0 := by linarith
    have h1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 + t)⁻¹ t := by
      simpa using ((hasDerivAt_id t).const_add 1).log ht1
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      simpa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using
        (by simpa using hasDerivAt_pow 2 t : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t).div_const 2
    convert (h1.sub (hasDerivAt_id t)).add h2 using 1
    · ext s; simp [f]
    · field_simp [ht1]; ring
  have hfx : f 0 ≤ f x := mono_of_hasDeriv (convex_Ici 0)
    (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht => hderiv t (interior_subset ht))
    (fun t ht => by have ht' : 0 ≤ t := interior_subset ht; positivity) le_rfl hx hx
  simp only [f, add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at hfx
  linarith

/-! ### Section 2: Upper Bound on $\gamma / (n(n-1))$ (`secb.tex:1067-1138`) -/

/-- Sequence $r_n = n \left(\frac{n}{n+1}\right)^{n-1} - 1$ (`secb.tex:1067`). -/
noncomputable def rnSeq (n : ℕ) : ℝ :=
  (n : ℝ) * ((n : ℝ) / ((n : ℝ) + 1)) ^ (n - 1) - 1

/-- `lem:gammaub1` (`secb.tex:1070-1099`): $0 \le L s_n - n \le r_n$ for $n \ge 2$ and
$\sigma \in [0, 1]$. -/
theorem maxEigPi_mul_sSum_sub_bounds {n : ℕ} (hn : 2 ≤ n) {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ maxEigPi n σ * sSum n σ - (n : ℝ) ∧
      maxEigPi n σ * sSum n σ - (n : ℝ) ≤ rnSeq n := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  let g : ℝ → ℝ := fun s =>
    ((n : ℝ) - 1) * s ^ (n + 1) - (n : ℝ) * s ^ n + s + rnSeq n * (s - 1)
  let h : ℝ → ℝ := fun s => (n : ℝ) ^ 2 * s ^ (n - 1) - ((n : ℝ) ^ 2 - 1) * s ^ n
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (1 + rnSeq n - h s) s := fun s => by
    convert ((((hasDerivAt_pow (n + 1) s).const_mul ((n : ℝ) - 1)).sub
      ((hasDerivAt_pow n s).const_mul (n : ℝ))).add (hasDerivAt_id s)).add
      (((hasDerivAt_id s).sub_const 1).const_mul (rnSeq n)) using 1
    · ext t; simp [g]
    · dsimp only [h]; push_cast; ring
  have hh_deriv : ∀ s : ℝ,
      HasDerivAt h ((n : ℝ) * ((n : ℝ) - 1) * s ^ (n - 2) * ((n : ℝ) - ((n : ℝ) + 1) * s)) s :=
    fun s => by
      convert ((hasDerivAt_pow (n - 1) s).const_mul ((n : ℝ) ^ 2)).sub
        ((hasDerivAt_pow n s).const_mul ((n : ℝ) ^ 2 - 1)) using 1
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, show n - 1 - 1 = n - 2 by omega,
        show s ^ (n - 1) = s ^ (n - 2) * s by rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]]
      ring
  set c : ℝ := (n : ℝ) / ((n : ℝ) + 1)
  have hhc : h c = 1 + rnSeq n := by
    simp only [h, rnSeq, c]
    rw [show ((n : ℝ) / ((n : ℝ) + 1)) ^ n =
        ((n : ℝ) / ((n : ℝ) + 1)) ^ (n - 1) * ((n : ℝ) / ((n : ℝ) + 1)) by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]]
    field_simp [hn1_pos.ne']; ring
  have hh_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, h s ≤ 1 + rnSeq n := fun s hs =>
    hhc ▸ max_of_unimodal (by positivity) ((div_le_one hn1_pos).mpr (by linarith)) hh_deriv
      (fun t ht => by
        have := (le_div_iff₀ hn1_pos).mp ht.2
        exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
          (pow_nonneg ht.1 _)) (by linarith))
      (fun t ht => by
        have := (div_le_iff₀ hn1_pos).mp ht.1
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (mul_nonneg (by linarith) (by linarith))
            (pow_nonneg ((by positivity : 0 ≤ c).trans ht.1) _)) (by linarith)) hs
  have hg_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, g s ≤ 0 := fun s hs => by
    rw [← (show g 1 = 0 by simp [g])]
    exact mono_of_hasDeriv (convex_Icc 0 1)
      (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt) (fun t _ => hg_deriv t)
      (fun t ht => by linarith [hh_le t (interior_subset ht)]) hs ⟨zero_le_one, le_rfl⟩ hs.2
  by_cases h1 : σ = 1
  · subst h1
    rw [maxEigPi_one, sSum_one, one_mul, sub_self]
    have hg0 := hg_le 0 ⟨le_rfl, zero_le_one⟩
    simp only [g, zero_pow (by omega : n + 1 ≠ 0), zero_pow (by omega : n ≠ 0), mul_zero, sub_zero,
      zero_add, zero_sub] at hg0
    exact ⟨le_rfl, by linarith⟩
  · have h1m : 0 < 1 - σ := sub_pos.mpr (lt_of_le_of_ne hσ.2 h1)
    constructor
    · have hid : (1 - σ) * (maxEigPi n σ * sSum n σ - (n : ℝ)) =
          σ * (1 - σ) * (∑ i : Fin (n - 1), (σ ^ (i : ℕ) - σ ^ (n - 1))) := by
        rw [sSum_eq_div n h1, maxEigPi_eq, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← sSum_eq_sum, sSum_eq_div (n - 1) h1,
          Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
          show σ ^ n = σ ^ (n - 1) * σ by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]]
        field_simp [h1m.ne']; ring
      have hnn : 0 ≤ ∑ i : Fin (n - 1), (σ ^ (i : ℕ) - σ ^ (n - 1)) :=
        Finset.sum_nonneg fun i _ => sub_nonneg.mpr (pow_le_pow_of_le_one hσ.1 hσ.2 (by omega))
      exact nonneg_of_mul_nonneg_right (hid ▸ mul_nonneg (mul_nonneg hσ.1 h1m.le) hnn) h1m
    · have hgeq : (1 - σ) * (maxEigPi n σ * sSum n σ - (n : ℝ) - rnSeq n) = g σ := by
        rw [sSum_eq_div n h1, maxEigPi_eq]; dsimp [g]; rw [pow_succ σ n]; field_simp [h1m.ne']
        ring
      linarith [nonpos_of_mul_nonpos_right (hgeq ▸ hg_le σ hσ) h1m]

private lemma rn_fun_sub_one_le {x : ℝ} (hx : 1 ≤ x) :
    x * (x / (x + 1)) ^ (x - 1) - 1 ≤ Real.exp (-1) * (x - 1) := by
  let f : ℝ → ℝ := fun t => t * Real.exp ((t - 1) * Real.log (t / (t + 1)))
  let F : ℝ → ℝ := fun t => f t - Real.exp (-1) * (t - 1)
  have hf_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt f (Real.exp ((t - 1) * Real.log (t / (t + 1))) *
        (2 * t / (t + 1) - t * Real.log (1 + 1 / t))) t := fun t ht => by
    convert (hasDerivAt_id t).mul (hasDerivAt_sub_one_mul_log_div ht).exp using 1
    · ext s; simp [f]
    · simp only [id_eq, log_div_add_one ht]; field_simp [ht.ne', (by linarith : t + 1 ≠ 0)]; ring
  have hf'_le : ∀ t : ℝ, 1 ≤ t →
      Real.exp ((t - 1) * Real.log (t / (t + 1))) *
        (2 * t / (t + 1) - t * Real.log (1 + 1 / t)) ≤ Real.exp (-1) := fun t ht => by
    have ht0 : 0 < t := by linarith
    have ht1 : 0 < t + 1 := by linarith
    have h2t1 : 0 < 2 * t + 1 := by linarith
    have hlog1 : 2 * t / (2 * t + 1) ≤ t * Real.log (1 + 1 / t) := by
      have h := log_one_add_div_ge (x := 1 / t) (by linarith [div_pos one_pos ht0]) (by positivity)
      rwa [show 2 / (2 + 1 / t) = 2 * t / (2 * t + 1) by field_simp [ht0.ne', h2t1.ne'],
        show Real.log (1 + 1 / t) / (1 / t) = t * Real.log (1 + 1 / t) by
          field_simp [ht0.ne']] at h
    have hstep1 : 2 * t / (t + 1) - t * Real.log (1 + 1 / t) ≤
        (2 * t / (2 * t + 1)) * (t / (t + 1)) := by
      have : 2 * t / (t + 1) - 2 * t / (2 * t + 1) = (2 * t / (2 * t + 1)) * (t / (t + 1)) := by
        field_simp [ht1.ne', h2t1.ne']; ring
      linarith
    have hrew : Real.exp ((t - 1) * Real.log (t / (t + 1))) *
        ((2 * t / (2 * t + 1)) * (t / (t + 1))) =
        Real.exp (-(Real.log (1 + 1 / (2 * t)) + t * Real.log (1 + 1 / t))) := by
      have hinv1 : t / (t + 1) = Real.exp (-Real.log (1 + 1 / t)) := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp [ht0.ne', ht1.ne']
      have hinv2 : 2 * t / (2 * t + 1) = Real.exp (-Real.log (1 + 1 / (2 * t))) := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp [ht0.ne', h2t1.ne']
      rw [log_div_add_one ht0, hinv1, hinv2, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hlog2 := log_one_add_ge_sub_half_sq (x := 1 / (2 * t)) (by positivity)
    have hge1 : 1 ≤ 1 / (2 * t) - (1 / (2 * t)) ^ 2 / 2 + 2 * t / (2 * t + 1) := by
      have : 1 / (2 * t) - (1 / (2 * t)) ^ 2 / 2 + 2 * t / (2 * t + 1) - 1 =
          (2 * t - 1) / (8 * t ^ 2 * (2 * t + 1)) := by field_simp [ht0.ne', h2t1.ne']; ring
      linarith [div_nonneg (by linarith : (0 : ℝ) ≤ 2 * t - 1)
        (by positivity : (0 : ℝ) ≤ 8 * t ^ 2 * (2 * t + 1))]
    exact (mul_le_mul_of_nonneg_left hstep1 (Real.exp_pos _).le).trans
      (hrew ▸ Real.exp_le_exp.mpr (by linarith))
  have hF_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt F (Real.exp ((t - 1) * Real.log (t / (t + 1))) *
        (2 * t / (t + 1) - t * Real.log (1 + 1 / t)) - Real.exp (-1)) t := fun t ht => by
    convert (hf_deriv t ht).sub
      (((hasDerivAt_id t).sub_const 1).const_mul (Real.exp (-1))) using 1
    · ext s; simp [F]
    · ring
  have hFx : F x ≤ F 1 := anti_of_hasDeriv (convex_Ici 1)
    (fun t ht => (hF_deriv t (by linarith [Set.mem_Ici.mp ht])).continuousAt.continuousWithinAt)
    (fun t ht => hF_deriv t (by linarith [Set.mem_Ici.mp (interior_subset ht)]))
    (fun t ht => by linarith [hf'_le t (interior_subset ht)]) le_rfl hx hx
  simp only [F, sub_self, mul_zero, sub_zero, zero_mul, Real.exp_zero, mul_one, f] at hFx
  rw [Real.rpow_def_of_pos (div_pos (by linarith) (by linarith)), mul_comm (Real.log _)]; linarith

/-- Unnamed lemma (`secb.tex:1101-1133`): $\frac{r_n^2}{n(n-1)} \le e^{-2}$ for $n \ge 2$. -/
theorem rnSeq_sq_div_le_exp_neg_two {n : ℕ} (hn : 2 ≤ n) :
    (rnSeq n) ^ 2 / ((n : ℝ) * ((n : ℝ) - 1)) ≤ Real.exp (-2) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hrn_nn : 0 ≤ rnSeq n := by
    simpa [maxEigPi_one, sSum_one] using (maxEigPi_mul_sSum_sub_bounds hn ⟨zero_le_one, le_rfl⟩).2
  have hrn_le : rnSeq n ≤ Real.exp (-1) * ((n : ℝ) - 1) := by
    have h := rn_fun_sub_one_le (x := (n : ℝ)) (by linarith)
    have hsub : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hsub, Real.rpow_natCast] at h; simpa [rnSeq, hsub] using h
  calc
    (rnSeq n) ^ 2 / ((n : ℝ) * ((n : ℝ) - 1))
        ≤ (Real.exp (-1) * ((n : ℝ) - 1)) ^ 2 / ((n : ℝ) * ((n : ℝ) - 1)) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hrn_nn hrn_le 2) (mul_pos hn_pos hn1_pos).le
    _ = Real.exp (-2) * (((n : ℝ) - 1) / (n : ℝ)) := by
      rw [mul_pow, ← Real.exp_nat_mul]; norm_num; field_simp [hn_pos.ne', hn1_pos.ne']
    _ ≤ Real.exp (-2) * 1 :=
      mul_le_mul_of_nonneg_left ((div_le_one hn_pos).mpr (by linarith)) (Real.exp_pos _).le
    _ = Real.exp (-2) := mul_one _

/-- `eq:gammaub` (`secb.tex:1134-1138`): $\frac{\gamma(n, \sigma)}{n(n-1)} \le \frac{1}{e^2}$ for
$n \ge 2$ and $\sigma \in [0, 1]$. -/
theorem gammaVal_div_le {n : ℕ} (hn : 2 ≤ n) {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    gammaVal n σ / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 1 / Real.exp 1 ^ 2 := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  have hgam : gammaVal n σ = (maxEigPi n σ * sSum n σ - (n : ℝ)) ^ 2 := by
    rw [gammaVal_eq]
    have hsum : ∑ i : Fin n, (1 - maxEigPi n σ * σ ^ (i : ℕ)) =
        (n : ℝ) - maxEigPi n σ * sSum n σ := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← sSum_def]
    rw [hsum]; ring
  obtain ⟨hlo, hhi⟩ := maxEigPi_mul_sSum_sub_bounds hn hσ
  have hexp : Real.exp (-2) = 1 / Real.exp 1 ^ 2 := by
    rw [Real.exp_neg, ← Real.exp_nat_mul]; norm_num
  exact (div_le_div_of_nonneg_right (hgam ▸ pow_le_pow_left₀ hlo hhi 2) hden.le).trans
    (hexp ▸ rnSeq_sq_div_le_exp_neg_two hn)

/-! ### Section 3: Upper Bound on $\delta / (n - 1)$ (`secb.tex:1140-1162`) -/

/-- Unnamed lemma (`secb.tex:1146-1151`): $x^{x/(1-x)} - x^{1/(1-x)} \le e^{-(4 \log 2) x}$ for
$0 < x < 1$. -/
theorem rpow_sub_rpow_le_exp_neg_four_log_two {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    x ^ (x / (1 - x)) - x ^ (1 / (1 - x)) ≤ Real.exp (-(4 * Real.log 2) * x) := by
  let N : ℝ → ℝ := fun t => t ^ 2 * Real.log t - (1 - t) ^ 2 * Real.log (1 - t)
  let N' : ℝ → ℝ := fun t => 2 * t * Real.log t + 2 * (1 - t) * Real.log (1 - t) + 1
  let g : ℝ → ℝ := fun t => Real.log t / (1 - t) + Real.log (1 - t) / t
  have hN_cont : Continuous N := by
    have h1 : Continuous (fun t : ℝ => t * (t * Real.log t)) :=
      continuous_id.mul Real.continuous_mul_log
    have h2 : Continuous (fun t : ℝ => (1 - t) * ((1 - t) * Real.log (1 - t))) :=
      (continuous_const.sub continuous_id).mul
        (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))
    convert h1.sub h2 using 1; ext t; simp [N, sq, mul_assoc]
  have hN'_cont : Continuous N' := by
    have h1 : Continuous (fun t : ℝ => 2 * (t * Real.log t)) :=
      continuous_const.mul Real.continuous_mul_log
    have h2 : Continuous (fun t : ℝ => 2 * ((1 - t) * Real.log (1 - t))) :=
      continuous_const.mul (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))
    convert (h1.add h2).add (continuous_const (y := (1 : ℝ))) using 1; ext t; simp [N', mul_assoc]
  have hN_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt N (N' t) t := fun t ht => by
    have ht0 : t ≠ 0 := ht.1.ne'; have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
    have hlin : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    convert ((hasDerivAt_pow 2 t).mul (Real.hasDerivAt_log ht0)).sub
      (((hasDerivAt_pow 2 (1 - t)).comp t hlin).mul (hlin.log ht1)) using 1
    · ext s; simp [N]
    · dsimp [N']; field_simp [ht0, ht1]; ring
  have hN'_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt N' (2 * (Real.log t - Real.log (1 - t))) t := fun t ht => by
    have ht0 : t ≠ 0 := ht.1.ne'; have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
    have hlin : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    convert ((((hasDerivAt_id t).const_mul 2).mul (Real.hasDerivAt_log ht0)).add
      ((hlin.const_mul 2).mul (hlin.log ht1))).add_const 1 using 1
    · ext s; simp [N']
    · simp only [id_eq]; field_simp [ht0, ht1]; ring
  have hN'_anti : AntitoneOn N' (Set.Icc (0 : ℝ) (1 / 2)) :=
    anti_of_hasDeriv (convex_Icc 0 (1 / 2)) hN'_cont.continuousOn
      (fun t ht => by rw [interior_Icc] at ht; exact hN'_deriv t ⟨ht.1, by linarith [ht.2]⟩)
      (fun t ht => by
        rw [interior_Icc] at ht
        linarith [Real.log_le_log ht.1 (by linarith [ht.2] : t ≤ 1 - t)])
  obtain ⟨c, hc, hc0⟩ : ∃ c ∈ Set.Icc (0 : ℝ) (1 / 2), N' c = 0 :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2) hN'_cont.continuousOn
      ⟨by simp only [N']; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div, Real.log_inv]
          linarith [Real.log_two_gt_d9], by simp [N']⟩
  have hN_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ N t := fun t ht => by
    rcases le_total t c with htc | hct
    · rw [← (show N 0 = 0 by simp [N])]
      exact mono_of_hasDeriv (convex_Icc 0 c) hN_cont.continuousOn
        (fun s hs => by rw [interior_Icc] at hs; exact hN_deriv s ⟨hs.1, by linarith [hs.2, hc.2]⟩)
        (fun s hs => by
          rw [interior_Icc] at hs; rw [← hc0]
          exact hN'_anti ⟨hs.1.le, hs.2.le.trans hc.2⟩ hc hs.2.le)
        ⟨le_rfl, hc.1⟩ ⟨ht.1, htc⟩ ht.1
    · rw [← (show N (1 / 2) = 0 by
        simp only [N]; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; ring)]
      exact anti_of_hasDeriv (convex_Icc c (1 / 2)) hN_cont.continuousOn
        (fun s hs => by
          rw [interior_Icc] at hs
          exact hN_deriv s ⟨by linarith [hs.1, hc.1], by linarith [hs.2]⟩)
        (fun s hs => by
          rw [interior_Icc] at hs; rw [← hc0]
          exact hN'_anti hc ⟨hc.1.trans hs.1.le, hs.2.le⟩ hs.1.le)
        ⟨hct, ht.2⟩ ⟨hc.2, le_rfl⟩ ht.2
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g (N t / (t ^ 2 * (1 - t) ^ 2)) t := fun t ht => by
    have ht0 : t ≠ 0 := ht.1.ne'; have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
    have hlin : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    convert ((Real.hasDerivAt_log ht0).div hlin ht1).add
      ((hlin.log ht1).div (hasDerivAt_id t) ht0) using 1
    · ext s; simp [g]
    · dsimp [N]; field_simp [ht0, ht1]; ring
  have hg_mono : MonotoneOn g (Set.Ioc (0 : ℝ) (1 / 2)) :=
    mono_of_hasDeriv (convex_Ioc 0 (1 / 2))
      (fun t ht => (hg_deriv t ⟨ht.1, by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
      (fun t ht => by rw [interior_Ioc] at ht; exact hg_deriv t ⟨ht.1, by linarith [ht.2]⟩)
      (fun t ht => by
        rw [interior_Ioc] at ht; exact div_nonneg (hN_nonneg t ⟨ht.1.le, ht.2.le⟩) (by positivity))
  have hg_le : g x ≤ -(4 * Real.log 2) := by
    rw [← (show g (1 / 2) = -(4 * Real.log 2) by
      simp only [g]; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div, Real.log_inv]; ring)]
    rcases le_total x (1 / 2) with hx12 | hx12
    · exact hg_mono ⟨hx.1, hx12⟩ ⟨by norm_num, le_rfl⟩ hx12
    · rw [show g x = g (1 - x) by simp only [g, sub_sub_cancel]; ring]
      exact hg_mono ⟨by linarith [hx.2], by linarith⟩ ⟨by norm_num, le_rfl⟩ (by linarith)
  have h1mx : 0 < 1 - x := sub_pos.mpr hx.2
  have hmul : (x / (1 - x)) * Real.log x + Real.log (1 - x) ≤ -(4 * Real.log 2) * x := by
    have hrew : g x * x = (x / (1 - x)) * Real.log x + Real.log (1 - x) := by
      dsimp [g]; field_simp [hx.1.ne', h1mx.ne']
    linarith [mul_le_mul_of_nonneg_right hg_le hx.1.le]
  have hlhs : x ^ (x / (1 - x)) - x ^ (1 / (1 - x)) =
      Real.exp ((x / (1 - x)) * Real.log x + Real.log (1 - x)) := by
    rw [Real.exp_add, Real.exp_log h1mx, mul_comm (x / (1 - x)), ← Real.rpow_def_of_pos hx.1,
      show x ^ (1 / (1 - x)) = x ^ (x / (1 - x)) * x by
        rw [show (1 : ℝ) / (1 - x) = x / (1 - x) + 1 by field_simp [h1mx.ne']; ring,
          Real.rpow_add hx.1, Real.rpow_one]]
    ring
  rw [hlhs]; exact Real.exp_le_exp.mpr hmul

/-- Pointwise maximum of $\sigma^i - \sigma^n$ on $[0, 1]$ (`secb.tex:1140-1143`). -/
theorem pow_sub_pow_le_rpow_max {i n : ℕ} (hi : 1 ≤ i) (hin : i < n)
    {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    σ ^ i - σ ^ n ≤
      ((i : ℝ) / (n : ℝ)) ^ ((i : ℝ) / ((n : ℝ) - (i : ℝ))) -
        ((i : ℝ) / (n : ℝ)) ^ ((n : ℝ) / ((n : ℝ) - (i : ℝ))) := by
  have hiR : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnR : (i : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hin
  have hni_pos : (0 : ℝ) < (n : ℝ) - (i : ℝ) := sub_pos.mpr hnR
  have hq_pos : (0 : ℝ) < (i : ℝ) / (n : ℝ) := div_pos hiR (by linarith)
  set s0 : ℝ := ((i : ℝ) / (n : ℝ)) ^ (1 / ((n : ℝ) - (i : ℝ)))
  have hs0_pos : 0 < s0 := Real.rpow_pos_of_pos hq_pos _
  have hs0_pow : s0 ^ (n - i) = (i : ℝ) / (n : ℝ) := by
    rw [← Real.rpow_natCast, Nat.cast_sub hin.le, ← Real.rpow_mul hq_pos.le,
      one_div_mul_cancel hni_pos.ne', Real.rpow_one]
  let φ : ℝ → ℝ := fun s => s ^ i - s ^ n
  have hφ_le : φ σ ≤ φ s0 := max_of_unimodal
    (f' := fun s => s ^ (i - 1) * ((i : ℝ) - (n : ℝ) * s ^ (n - i))) hs0_pos.le
    (Real.rpow_le_one hq_pos.le ((div_le_one (by linarith)).mpr hnR.le) (by positivity))
    (fun s => by
      convert (hasDerivAt_pow i s).sub (hasDerivAt_pow n s) using 1
      rw [show s ^ (n - 1) = s ^ (i - 1) * s ^ (n - i) by
        rw [← pow_add, show i - 1 + (n - i) = n - 1 by omega]]; ring)
    (fun t ht => by
      have := (le_div_iff₀ (by linarith : (0 : ℝ) < (n : ℝ))).mp
        (hs0_pow ▸ pow_le_pow_left₀ ht.1 ht.2 (n - i))
      exact mul_nonneg (pow_nonneg ht.1 _) (by linarith))
    (fun t ht => by
      have := (div_le_iff₀ (by linarith : (0 : ℝ) < (n : ℝ))).mp
        (hs0_pow ▸ pow_le_pow_left₀ hs0_pos.le ht.1 (n - i))
      exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (hs0_pos.le.trans ht.1) _) (by linarith)) hσ
  simpa only [φ, s0, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le, one_div_mul_eq_div] using hφ_le

/-- `eq:deltaub` (`secb.tex:1153-1162`): $\frac{\delta(n, \sigma)}{n - 1} \le
\frac{n}{n - 1} \frac{1}{8 \log 2}$ for $n \ge 2$ and $\sigma \in [0, 1]$. -/
theorem deltaVal_div_le {n : ℕ} (hn : 2 ≤ n) {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    deltaVal n σ / ((n : ℝ) - 1) ≤ (n : ℝ) / ((n : ℝ) - 1) * (1 / (8 * Real.log 2)) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set t : ℝ := (8 * Real.log 2) / (n : ℝ)
  have ht_pos : 0 < t := by positivity
  set r : ℝ := Real.exp (-t)
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht_pos)
  have hdelta_eq : deltaVal n σ = ∑ j ∈ Finset.range (n - 1), (σ ^ (j + 1) - σ ^ n) ^ 2 := by
    rw [deltaVal_eq, Fin.sum_univ_eq_sum_range (fun i => (σ ^ n - σ ^ (i + 1)) ^ 2),
      show n = (n - 1) + 1 by omega, Finset.sum_range_succ, Nat.sub_add_cancel (by omega : 1 ≤ n),
      sub_self, zero_pow two_ne_zero, add_zero]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hterm : ∀ j ∈ Finset.range (n - 1), (σ ^ (j + 1) - σ ^ n) ^ 2 ≤ r * r ^ j := fun j hj => by
    have hjn : j + 1 < n := by rw [Finset.mem_range] at hj; omega
    have hnk : (n : ℝ) - ((j + 1 : ℕ) : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_lt.mpr hjn).ne'
    have h2 := rpow_sub_rpow_le_exp_neg_four_log_two
      ⟨div_pos (Nat.cast_pos.mpr (by omega)) hn_pos, (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hjn)⟩
    rw [show (((j + 1 : ℕ) : ℝ) / (n : ℝ)) / (1 - ((j + 1 : ℕ) : ℝ) / (n : ℝ)) =
          ((j + 1 : ℕ) : ℝ) / ((n : ℝ) - ((j + 1 : ℕ) : ℝ)) by field_simp [hn_pos.ne', hnk],
        show 1 / (1 - ((j + 1 : ℕ) : ℝ) / (n : ℝ)) =
          (n : ℝ) / ((n : ℝ) - ((j + 1 : ℕ) : ℝ)) by field_simp [hn_pos.ne', hnk]] at h2
    refine (pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_pow_of_le_one hσ.1 hσ.2 hjn.le))
      ((pow_sub_pow_le_rpow_max (by omega) hjn hσ).trans h2) 2).trans_eq ?_
    rw [← pow_succ', ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; simp only [t]; ring
  have hsum_le : deltaVal n σ ≤ r / (1 - r) := by
    rw [hdelta_eq]
    calc
      ∑ j ∈ Finset.range (n - 1), (σ ^ (j + 1) - σ ^ n) ^ 2
          ≤ ∑ j ∈ Finset.range (n - 1), r * r ^ j := Finset.sum_le_sum hterm
      _ = r * ((1 - r ^ (n - 1)) / (1 - r)) := by
        rw [← Finset.mul_sum, geom_sum_eq hr_lt1.ne]; congr 1
        field_simp [sub_ne_zero.mpr hr_lt1.ne', sub_ne_zero.mpr hr_lt1.ne]; ring
      _ ≤ r * (1 / (1 - r)) := by gcongr; linarith [pow_nonneg (Real.exp_pos (-t)).le (n - 1)]
      _ = r / (1 - r) := by ring
  have hr_eq : r / (1 - r) = 1 / (Real.exp t - 1) := by
    simp only [r, Real.exp_neg]
    field_simp [(Real.exp_pos t).ne', sub_ne_zero.mpr hr_lt1.ne',
      sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr ht_pos).ne']
  have hdelta_le : deltaVal n σ ≤ (n : ℝ) / (8 * Real.log 2) := by
    have h1 : deltaVal n σ ≤ 1 / t :=
      hsum_le.trans (hr_eq ▸ one_div_le_one_div_of_le ht_pos (by linarith [Real.add_one_le_exp t]))
    simpa [t, one_div_div] using h1
  calc
    deltaVal n σ / ((n : ℝ) - 1) ≤ ((n : ℝ) / (8 * Real.log 2)) / ((n : ℝ) - 1) :=
      div_le_div_of_nonneg_right hdelta_le hn1_pos.le
    _ = (n : ℝ) / ((n : ℝ) - 1) * (1 / (8 * Real.log 2)) := by ring

/-! ### Section 4: Upper and Lower Bounds on $\alpha$ (`secb.tex:1164-1253`) -/

/-- `eq:alphaub` (`secb.tex:1164-1185`): $\frac{\alpha(n, \sigma)}{n(n-1)} \le
\left(1 - \frac{1}{n}\right) \frac{1-\sigma}{1+\sigma} + \frac{2}{n(1+\sigma)}$ for $n \ge 2$ and
$\sigma \in [0, 1)$. -/
theorem alphaVal_div_le {n : ℕ} (hn : 2 ≤ n) {σ : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) :
    alphaVal n σ / ((n : ℝ) * ((n : ℝ) - 1)) ≤
      (1 - 1 / (n : ℝ)) * ((1 - σ) / (1 + σ)) + 2 / ((n : ℝ) * (1 + σ)) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h1m : 0 < 1 - σ := sub_pos.mpr hσ.2
  have h1p : 0 < 1 + σ := by linarith [hσ.1]
  have hsq : 0 < 1 - σ ^ 2 := by nlinarith [hσ.1, hσ.2]
  have hLs : (n : ℝ) ≤ maxEigPi n σ * ((1 - σ ^ n) / (1 - σ)) := by
    rw [← sSum_eq_div n hσ.2.ne]; linarith [(maxEigPi_mul_sSum_sub_bounds hn ⟨hσ.1, hσ.2.le⟩).1]
  have ht_le : (1 - σ ^ (2 * n)) / (1 - σ ^ 2) ≤ (n : ℝ) := by
    rw [← tSum_eq_div n hσ.2.ne (by linarith [hσ.1]), tSum_eq_sum]
    exact (Finset.sum_le_sum fun i _ => pow_le_one₀ hσ.1 hσ.2.le).trans_eq (by simp)
  have hL2_eq : (maxEigPi n σ) ^ 2 * ((1 - σ ^ (2 * n)) / (1 - σ ^ 2)) =
      (1 - σ ^ (2 * n)) * (((n : ℝ) - 1) ^ 2 * ((1 - σ) / (1 + σ)) +
        2 * ((n : ℝ) - 1) / (1 + σ)) + (1 - σ ^ (2 * n)) / (1 - σ ^ 2) := by
    rw [maxEigPi_eq]; field_simp [h1p.ne', hsq.ne']; ring
  have hα_le : alphaVal n σ ≤
      ((n : ℝ) - 1) ^ 2 * ((1 - σ) / (1 + σ)) + 2 * ((n : ℝ) - 1) / (1 + σ) := by
    have hm := mul_le_mul_of_nonneg_right (by linarith [pow_nonneg hσ.1 (2 * n)] :
      1 - σ ^ (2 * n) ≤ 1) (by positivity :
        0 ≤ ((n : ℝ) - 1) ^ 2 * ((1 - σ) / (1 + σ)) + 2 * ((n : ℝ) - 1) / (1 + σ))
    rw [alphaVal_eq_closed n hσ.2.ne (by linarith [hσ.1]), hL2_eq]; linarith
  exact (div_le_div_of_nonneg_right hα_le (mul_pos hn_pos hn1_pos).le).trans_eq
    (by field_simp [hn_pos.ne', hn1_pos.ne', h1p.ne'])

/-- Unnamed lemma (`secb.tex:1197-1214`): $\left(\frac{x}{x+1}\right)^{x-1} - \frac{1}{x} \le
\frac{1}{e}$ for $x > 1$. -/
theorem div_pow_sub_inv_le_exp_neg_one {x : ℝ} (hx : 1 < x) :
    (x / (x + 1)) ^ (x - 1) - 1 / x ≤ 1 / Real.exp 1 := by
  let f : ℝ → ℝ := fun t => Real.exp ((t - 1) * Real.log (t / (t + 1))) - 1 / t
  have hf_deriv : ∀ t : ℝ, 1 < t →
      HasDerivAt f (Real.exp ((t - 1) * Real.log (t / (t + 1))) *
        (Real.log (t / (t + 1)) + (t - 1) / (t * (t + 1))) + 1 / t ^ 2) t := fun t ht => by
    have ht0 : 0 < t := by linarith
    have hinv : HasDerivAt (fun s : ℝ => 1 / s) (-(1 / t ^ 2)) t := by
      simpa [one_div] using hasDerivAt_inv ht0.ne'
    convert (hasDerivAt_sub_one_mul_log_div ht0).exp.sub hinv using 1; ring
  have hf_mono : MonotoneOn f (Set.Ioi (1 : ℝ)) :=
    mono_of_hasDeriv (convex_Ioi 1)
      (fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => hf_deriv t (interior_subset ht))
      (fun t ht => by
        have ht1 : 1 < t := interior_subset ht
        have ht0 : 0 < t := by linarith
        have ht1p : 0 < t + 1 := by linarith
        have hlog_ge : -(1 / t) ≤ Real.log (t / (t + 1)) := by
          have h := log_one_add_ge_div (x := -(1 / (t + 1)))
            (by linarith [(div_lt_one ht1p).mpr (by linarith : (1 : ℝ) < t + 1)])
          have hrew1 : 1 + -(1 / (t + 1)) = t / (t + 1) := by field_simp [ht1p.ne']; ring
          rwa [show -(1 / (t + 1)) / (1 + -(1 / (t + 1))) = -(1 / t) by
            rw [hrew1]; field_simp [ht0.ne', ht1p.ne'], hrew1] at h
        have hbern : (2 : ℝ) ≤ (1 + 1 / t) ^ t := by
          have h := one_add_mul_self_le_rpow_one_add (s := 1 / t)
            (by linarith [div_pos one_pos ht0]) ht1.le
          rwa [mul_one_div_cancel ht0.ne', show (1 : ℝ) + 1 = 2 by norm_num] at h
        have hexp_le : 2 * Real.exp (t * Real.log (t / (t + 1))) ≤ 1 := by
          rw [show Real.exp (t * Real.log (t / (t + 1))) = ((1 + 1 / t) ^ t)⁻¹ by
            rw [Real.rpow_def_of_pos (by positivity : 0 < 1 + 1 / t), ← Real.exp_neg,
              log_div_add_one ht0]; congr 1; ring,
            mul_inv_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
          linarith
        have hpow_step : Real.exp ((t - 1) * Real.log (t / (t + 1))) * (t / (t + 1)) =
            Real.exp (t * Real.log (t / (t + 1))) := by
          nth_rw 2 [← Real.exp_log (div_pos ht0 ht1p)]; rw [← Real.exp_add]; congr 1; ring
        have hge1 := mul_le_mul_of_nonneg_left (by
          have : -(1 / t) + (t - 1) / (t * (t + 1)) = -(2 / (t * (t + 1))) := by
            field_simp [ht0.ne', ht1p.ne']; ring
          linarith : -(2 / (t * (t + 1))) ≤ Real.log (t / (t + 1)) + (t - 1) / (t * (t + 1)))
          (Real.exp_pos ((t - 1) * Real.log (t / (t + 1)))).le
        have hge2 : 0 ≤ Real.exp ((t - 1) * Real.log (t / (t + 1))) *
            (-(2 / (t * (t + 1)))) + 1 / t ^ 2 := by
          rw [show Real.exp ((t - 1) * Real.log (t / (t + 1))) * (-(2 / (t * (t + 1)))) + 1 / t ^ 2
              = (1 - 2 * Real.exp (t * Real.log (t / (t + 1)))) / t ^ 2 by
                rw [← hpow_step]; field_simp [ht0.ne', ht1p.ne']; ring]
          exact div_nonneg (by linarith) (by positivity)
        linarith)
  have hlim : Filter.Tendsto f Filter.atTop (nhds (1 / Real.exp 1)) := by
    have h1 : Filter.Tendsto (fun t : ℝ => t * Real.log (1 + t⁻¹)) Filter.atTop (nhds 1) := by
      simpa [Function.comp_def, inv_inv, Real.log_one, sub_zero, smul_eq_mul, inv_one] using
        (hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_log one_ne_zero)).comp
          (tendsto_inv_atTop_nhdsGT_zero.mono_right (nhdsWithin_mono 0 fun _ ht => ne_of_gt ht))
    have h2 : Filter.Tendsto (fun t : ℝ => Real.log (1 + t⁻¹)) Filter.atTop (nhds 0) := by
      have hadd : Filter.Tendsto (fun t : ℝ => (1 : ℝ) + t⁻¹) Filter.atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
      simpa [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hadd
    have h3 : Filter.Tendsto (fun t : ℝ => -((t - 1) * Real.log (1 + t⁻¹)))
        Filter.atTop (nhds (-1)) := by
      have hsub := h1.sub h2; simp only [sub_zero] at hsub
      convert hsub.neg using 1; ext t; ring
    have h4 : Filter.Tendsto (fun t : ℝ => Real.exp ((t - 1) * Real.log (t / (t + 1))))
        Filter.atTop (nhds (Real.exp (-1))) := by
      refine (Real.continuous_exp.tendsto (-1) |>.comp h3).congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      have hinv : t / (t + 1) = (1 + t⁻¹)⁻¹ := by field_simp [ht.ne', (by linarith : t + 1 ≠ 0)]
      simp only [Function.comp_apply, hinv, Real.log_inv]; congr 1; ring
    simpa [f, sub_zero, Real.exp_neg, one_div] using h4.sub tendsto_inv_atTop_zero
  rw [Real.rpow_def_of_pos (div_pos (by linarith) (by linarith)), mul_comm (Real.log _)]
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (Filter.eventually_atTop.mpr ⟨x, fun y hy => hf_mono hx (hx.trans_le hy) hy⟩)

/-- `eq:alphalb1` (`secb.tex:1216-1220`): $L s_n \le n \left(1 + \frac{1}{e}\right)$ for $n \ge 2$
and $\sigma \in [0, 1]$. -/
theorem maxEigPi_mul_sSum_le {n : ℕ} (hn : 2 ≤ n) {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    maxEigPi n σ * sSum n σ ≤ (n : ℝ) * (1 + 1 / Real.exp 1) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h1 := (maxEigPi_mul_sSum_sub_bounds hn hσ).2
  have h2 := div_pow_sub_inv_le_exp_neg_one (x := (n : ℝ)) (by linarith)
  rw [show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one],
    Real.rpow_natCast] at h2
  have hmul := mul_le_mul_of_nonneg_left h2 hn_pos.le
  rw [show (n : ℝ) * (((n : ℝ) / ((n : ℝ) + 1)) ^ (n - 1) - 1 / (n : ℝ)) = rnSeq n by
    simp only [rnSeq]; field_simp [hn_pos.ne']] at hmul
  linarith

/-- `eq:alphalb` (`secb.tex:1222-1253`): lower bound on $\frac{\alpha(n, \sigma)}{n(n-1)}$ for
$n \ge 2$ and $\sigma \in [4/5, 1)$. -/
theorem alphaVal_div_ge {n : ℕ} (hn : 2 ≤ n) {σ : ℝ} (hσ : σ ∈ Set.Ico (4 / 5 : ℝ) 1) :
    (((n : ℝ) - 1) ^ 2 *
        ((1 - σ) / (1 + σ) - (256 / 1125 : ℝ) * (1 / (2 * (n : ℝ) + 1))) -
      (2 / Real.exp 1) * (n : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1)) ≤
      alphaVal n σ / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hσ0 : 0 ≤ σ := by linarith [hσ.1]
  have h1m : 0 < 1 - σ := sub_pos.mpr hσ.2
  have h1p : 0 < 1 + σ := by linarith [hσ.1]
  have hsq : 0 < 1 - σ ^ 2 := by nlinarith [hσ0, hσ.2]
  have htail : σ ^ (2 * n) * ((1 - σ) / (1 + σ)) ≤ (256 / 1125 : ℝ) * (1 / (2 * (n : ℝ) + 1)) := by
    have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by linarith
    have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by linarith
    have hmax' : σ ^ (2 * n) * (1 - σ) ≤
        ((2 * (n : ℝ)) / (2 * (n : ℝ) + 1)) ^ (2 * n) * (1 / (2 * (n : ℝ) + 1)) := by
      have hmax := pow_sub_pow_le_rpow_max (i := 2 * n) (n := 2 * n + 1) (by omega) (by omega)
        ⟨hσ0, hσ.2.le⟩
      rw [show σ ^ (2 * n) - σ ^ (2 * n + 1) = σ ^ (2 * n) * (1 - σ) by rw [pow_succ]; ring,
        show ((2 * n + 1 : ℕ) : ℝ) - ((2 * n : ℕ) : ℝ) = 1 by push_cast; ring,
        div_one, div_one, Real.rpow_natCast, Real.rpow_natCast] at hmax
      refine hmax.trans_eq ?_; push_cast; rw [pow_succ]; field_simp [h2n1_pos.ne']; ring
    have hmono : ((2 * (n : ℝ)) / (2 * (n : ℝ) + 1)) ^ (2 * n) ≤ 256 / 625 := by
      have hinc := one_add_div_pow_le_of_le (c := 1) (m := 4) (n := 2 * n) (by omega) (by omega)
        (by norm_num)
      rw [show ((2 * (n : ℝ)) / (2 * (n : ℝ) + 1)) ^ (2 * n) =
          ((1 + 1 / ((2 * n : ℕ) : ℝ)) ^ (2 * n))⁻¹ by
        rw [← inv_pow]; congr 1; push_cast; field_simp [h2n_pos.ne', h2n1_pos.ne']]
      exact (inv_anti₀ (by norm_num : (0 : ℝ) < (1 + 1 / (4 : ℝ)) ^ 4)
        (by simpa using hinc)).trans (by norm_num)
    calc
      σ ^ (2 * n) * ((1 - σ) / (1 + σ)) = (σ ^ (2 * n) * (1 - σ)) * (1 / (1 + σ)) := by ring
      _ ≤ (σ ^ (2 * n) * (1 - σ)) * (5 / 9) :=
        mul_le_mul_of_nonneg_left (inv_one_add_le_five_ninths hσ.1)
          (mul_nonneg (pow_nonneg hσ0 _) h1m.le)
      _ ≤ (256 / 625 * (1 / (2 * (n : ℝ) + 1))) * (5 / 9) :=
        mul_le_mul_of_nonneg_right
          (hmax'.trans (mul_le_mul_of_nonneg_right hmono (by positivity))) (by norm_num)
      _ = (256 / 1125 : ℝ) * (1 / (2 * (n : ℝ) + 1)) := by ring
  have hrem_ge : (n : ℝ) ≤ (1 - σ ^ (2 * n)) * (2 * ((n : ℝ) - 1) / (1 + σ) + 1 / (1 - σ ^ 2)) := by
    have hpoly : ∀ m : ℕ, 1 ≤ m →
        (1 - σ ^ (2 * m)) * (2 * ((m : ℝ) - 1) * (1 - σ) + 1) - (m : ℝ) * (1 - σ ^ 2) =
          (1 - σ) ^ 2 * (((m : ℝ) - 1) + ∑ k ∈ Finset.Ico 2 (2 * m), ((k : ℝ) - 1) * σ ^ k) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
          Finset.sum_Ico_succ_top (by omega : 2 ≤ 2 * m + 1),
          Finset.sum_Ico_succ_top (by omega : 2 ≤ 2 * m)]
        have hlhs : (1 - σ ^ (2 * (m + 1))) * (2 * (((m + 1 : ℕ) : ℝ) - 1) * (1 - σ) + 1) -
            ((m + 1 : ℕ) : ℝ) * (1 - σ ^ 2) =
            ((1 - σ ^ (2 * m)) * (2 * ((m : ℝ) - 1) * (1 - σ) + 1) - (m : ℝ) * (1 - σ ^ 2)) +
              (1 - σ) ^ 2 * (1 + ((2 * m : ℕ) - 1 : ℝ) * σ ^ (2 * m) +
                ((2 * m + 1 : ℕ) - 1 : ℝ) * σ ^ (2 * m + 1)) := by
          push_cast; rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add, pow_succ σ (2 * m)]; ring
        rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, hlhs, ih]; push_cast; ring
    have hnn : 0 ≤ (1 - σ ^ (2 * n)) * (2 * ((n : ℝ) - 1) * (1 - σ) + 1) - (n : ℝ) * (1 - σ ^ 2) :=
      (hpoly n (by omega)) ▸ mul_nonneg (sq_nonneg _) (add_nonneg (by linarith)
        (Finset.sum_nonneg fun k hk => mul_nonneg
          (by have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
              linarith) (pow_nonneg hσ0 k)))
    have hid : (1 - σ ^ (2 * n)) * (2 * ((n : ℝ) - 1) / (1 + σ) + 1 / (1 - σ ^ 2)) *
        (1 - σ ^ 2) = (1 - σ ^ (2 * n)) * (2 * ((n : ℝ) - 1) * (1 - σ) + 1) := by
      field_simp [h1p.ne', hsq.ne']; ring
    exact le_of_mul_le_mul_right (by linarith) hsq
  have hLs := maxEigPi_mul_sSum_le hn ⟨hσ0, hσ.2.le⟩
  rw [sSum_eq_div n hσ.2.ne] at hLs
  have hL2_eq : (maxEigPi n σ) ^ 2 * ((1 - σ ^ (2 * n)) / (1 - σ ^ 2)) =
      ((n : ℝ) - 1) ^ 2 * ((1 - σ) / (1 + σ) - σ ^ (2 * n) * ((1 - σ) / (1 + σ))) +
        (1 - σ ^ (2 * n)) * (2 * ((n : ℝ) - 1) / (1 + σ) + 1 / (1 - σ ^ 2)) := by
    rw [maxEigPi_eq]; field_simp [h1p.ne', hsq.ne']; ring
  have hα_ge : ((n : ℝ) - 1) ^ 2 *
        ((1 - σ) / (1 + σ) - (256 / 1125 : ℝ) * (1 / (2 * (n : ℝ) + 1))) -
      (2 / Real.exp 1) * (n : ℝ) ≤ alphaVal n σ := by
    rw [alphaVal_eq_closed n hσ.2.ne (by linarith [hσ.1]), hL2_eq]
    have hsq_mul := mul_le_mul_of_nonneg_left
      (by linarith : (1 - σ) / (1 + σ) - (256 / 1125 : ℝ) * (1 / (2 * (n : ℝ) + 1)) ≤
        (1 - σ) / (1 + σ) - σ ^ (2 * n) * ((1 - σ) / (1 + σ))) (sq_nonneg ((n : ℝ) - 1))
    linarith [show 2 * ((n : ℝ) * (1 + 1 / Real.exp 1)) = 2 * (n : ℝ) + (2 / Real.exp 1) * (n : ℝ)
      by ring]
  exact div_le_div_of_nonneg_right hα_ge (mul_pos hn_pos hn1_pos).le

/-! ### Section 5: Upper Bound on $\beta$ (`secb.tex:1255-1277`) -/

/-- `eq:betaub` (`secb.tex:1255-1277`): $\beta(n, \sigma) \le \frac{1-\sigma}{1+\sigma}
(2n - 40(1-\sigma))$ for $n \ge 15$ and $\sigma \in [4/5, 1)$. -/
theorem betaVal_le {n : ℕ} (hn : 15 ≤ n) {σ : ℝ} (hσ : σ ∈ Set.Ico (4 / 5 : ℝ) 1) :
    betaVal n σ ≤ ((1 - σ) / (1 + σ)) * (2 * (n : ℝ) - 40 * (1 - σ)) := by
  have hσ0 : 0 ≤ σ := by linarith [hσ.1]
  have h1m : 0 < 1 - σ := sub_pos.mpr hσ.2
  have hsSum_ge : ∀ m : ℕ, 15 ≤ m → (9 / 2 : ℝ) ≤ sSum m σ := fun m hm => by
    have h15 : sSum 15 (4 / 5) ≤ sSum m σ := by
      rw [sSum_eq_sum, sSum_eq_sum, Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
      exact (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by norm_num) hσ.1 i).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
          fun i _ _ => pow_nonneg hσ0 i)
    rw [sSum_eq_div 15 (by norm_num : (4 / 5 : ℝ) ≠ 1)] at h15
    linarith [show (9 / 2 : ℝ) ≤ (1 - (4 / 5 : ℝ) ^ 15) / (1 - 4 / 5) by norm_num]
  have hprod : 20 * (1 - σ) ≤ (1 - σ ^ (n + 1)) * ((1 - σ ^ n) / (1 - σ)) := by
    rw [show (1 - σ ^ (n + 1)) * ((1 - σ ^ n) / (1 - σ)) =
        (1 - σ) * (sSum (n + 1) σ * sSum n σ) by
      rw [sSum_eq_div (n + 1) hσ.2.ne, sSum_eq_div n hσ.2.ne]; field_simp [h1m.ne']]
    have h20 : (20 : ℝ) ≤ sSum (n + 1) σ * sSum n σ := by
      have ha := hsSum_ge (n + 1) (by omega); have hb := hsSum_ge n hn; nlinarith
    nlinarith
  rw [betaVal_eq_closed n hσ.2.ne (by linarith [hσ.1])]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg h1m.le (by linarith [hσ.1]))
  have h1 : 0 ≤ (n : ℝ) * σ ^ (2 * n) := by positivity
  have h2 : 0 ≤ σ ^ 2 * ((1 - σ ^ (2 * n)) / (1 - σ ^ 2)) := by
    rw [← tSum_eq_div n hσ.2.ne (by linarith [hσ.1]), tSum_eq_sum]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => pow_nonneg hσ0 _)
  linarith

/-! ### Section 6: Final Case III Bounds (`secb.tex:1279-1359`) -/

/-- Upper envelope $U_1(n, \sigma)$ for $T_1(n, \sigma) / (n(n-1))$ on $[4/5, 1)$
(`secb.tex:1298`). -/
noncomputable def U1Val (n : ℕ) (σ : ℝ) : ℝ :=
  (5 / 9 : ℝ) * (((n : ℝ) ^ 2 + 2 * (n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1)) * (1 - σ) -
      40 / ((n : ℝ) - 1) * (1 - σ) ^ 2) +
    (256 / 1125 : ℝ) * (((n : ℝ) - 1) / ((n : ℝ) * (2 * (n : ℝ) + 1))) +
    (2 / Real.exp 1) * (1 / ((n : ℝ) - 1)) +
    (1 / (8 * Real.log 2)) * ((n : ℝ) / ((n : ℝ) - 1))

/-- Upper envelope $U_2(n, \sigma)$ for $T_2(n, \sigma) / (n(n-1))$ on $[4/5, 1)$
(`secb.tex:1299`). -/
noncomputable def U2Val (n : ℕ) (σ : ℝ) : ℝ :=
  -(5 / 9 : ℝ) * (1 - 1 / (n : ℝ)) * σ + (5 / 9 : ℝ) * (1 + 1 / (n : ℝ)) + 1 / Real.exp 1 ^ 2

/-- Envelope bound $T_1(n, \sigma)/(n(n-1)) \le U_1(n, \sigma)$ (`secb.tex:1280-1287`). -/
theorem T1Val_div_le_U1 {n : ℕ} (hn : 15 ≤ n) {σ : ℝ} (hσ : σ ∈ Set.Ico (4 / 5 : ℝ) 1) :
    T1Val n σ / ((n : ℝ) * ((n : ℝ) - 1)) ≤ U1Val n σ := by
  have hnR : (15 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h1m : 0 < 1 - σ := sub_pos.mpr hσ.2
  have h1p : 0 < 1 + σ := by linarith [hσ.1]
  have hβ' := div_le_div_of_nonneg_right (betaVal_le hn hσ) hn1_pos.le
  have hα := alphaVal_div_ge (by omega : 2 ≤ n) hσ
  have hδ := deltaVal_div_le (by omega : 2 ≤ n) ⟨by linarith [hσ.1], hσ.2.le⟩
  have hT1 : T1Val n σ / ((n : ℝ) * ((n : ℝ) - 1)) ≤
      betaVal n σ / ((n : ℝ) - 1) - alphaVal n σ / ((n : ℝ) * ((n : ℝ) - 1)) +
        deltaVal n σ / ((n : ℝ) - 1) := by
    rw [T1Val_eq, show ((n : ℝ) * (betaVal n σ + deltaVal n σ) - (alphaVal n σ + gammaVal n σ)) /
        ((n : ℝ) * ((n : ℝ) - 1)) =
        betaVal n σ / ((n : ℝ) - 1) - alphaVal n σ / ((n : ℝ) * ((n : ℝ) - 1)) +
          deltaVal n σ / ((n : ℝ) - 1) - gammaVal n σ / ((n : ℝ) * ((n : ℝ) - 1)) by
        field_simp [hn_pos.ne', hn1_pos.ne']; ring]
    have hγ : 0 ≤ gammaVal n σ := by rw [gammaVal_def]; exact sq_nonneg _
    have : 0 ≤ gammaVal n σ / ((n : ℝ) * ((n : ℝ) - 1)) :=
      div_nonneg hγ (mul_pos hn_pos hn1_pos).le
    linarith
  set Q : ℝ := ((n : ℝ) ^ 2 + 2 * (n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1)) * (1 - σ) -
      40 / ((n : ℝ) - 1) * (1 - σ) ^ 2
  have hid : (((1 - σ) / (1 + σ)) * (2 * (n : ℝ) - 40 * (1 - σ))) / ((n : ℝ) - 1) -
      (((n : ℝ) - 1) ^ 2 * ((1 - σ) / (1 + σ) - (256 / 1125 : ℝ) * (1 / (2 * (n : ℝ) + 1))) -
        (2 / Real.exp 1) * (n : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1)) +
      (n : ℝ) / ((n : ℝ) - 1) * (1 / (8 * Real.log 2)) =
      (1 / (1 + σ)) * Q + (256 / 1125 : ℝ) * (((n : ℝ) - 1) / ((n : ℝ) * (2 * (n : ℝ) + 1))) +
      (2 / Real.exp 1) * (1 / ((n : ℝ) - 1)) +
      (1 / (8 * Real.log 2)) * ((n : ℝ) / ((n : ℝ) - 1)) := by
    dsimp [Q]; field_simp [hn_pos.ne', hn1_pos.ne', h1p.ne', (by linarith : 2 * (n : ℝ) + 1 ≠ 0)]
    ring
  have hQ_nn : 0 ≤ Q := by
    rw [show Q = ((1 - σ) / ((n : ℝ) * ((n : ℝ) - 1))) *
        ((n : ℝ) ^ 2 + 2 * (n : ℝ) - 1 - 40 * (n : ℝ) * (1 - σ)) by
      dsimp [Q]; field_simp [hn_pos.ne', hn1_pos.ne']]
    exact mul_nonneg (div_nonneg h1m.le (mul_pos hn_pos hn1_pos).le) (by nlinarith [hσ.1])
  have hstep := mul_le_mul_of_nonneg_right (inv_one_add_le_five_ninths hσ.1) hQ_nn
  dsimp [U1Val]; linarith

/-- Numerical bound $U_1(n, \sigma) \le (1 - 1/15)^{15}$ for $n \ge 15$ and $\sigma \in [4/5, 1)$
(`secb.tex:1302-1314`). -/
theorem U1_le_pow_15 {n : ℕ} (hn : 15 ≤ n) {σ : ℝ} (hσ : σ ∈ Set.Ico (4 / 5 : ℝ) 1) :
    U1Val n σ ≤ (1 - 1 / 15 : ℝ) ^ 15 := by
  have hnR : (15 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hσ_le : U1Val n σ ≤ U1Val n (4 / 5) := by
    dsimp [U1Val]
    let q : ℝ → ℝ := fun s =>
      ((n : ℝ) ^ 2 + 2 * (n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1)) * (1 - s) -
        40 / ((n : ℝ) - 1) * (1 - s) ^ 2
    have hdiff : q (4 / 5) - q σ = ((σ - 4 / 5) / ((n : ℝ) * ((n : ℝ) - 1))) *
        ((n : ℝ) ^ 2 + 2 * (n : ℝ) - 1 - 40 * (n : ℝ) * (6 / 5 - σ)) := by
      dsimp [q]; field_simp [hn_pos.ne', hn1_pos.ne']; ring
    have hnn : 0 ≤ q (4 / 5) - q σ := hdiff ▸
      mul_nonneg (div_nonneg (by linarith [hσ.1]) (mul_pos hn_pos hn1_pos).le) (by nlinarith [hσ.1])
    dsimp [q] at hnn; linarith
  have hfrac : ((n : ℝ) - 1) / ((n : ℝ) * (2 * (n : ℝ) + 1)) ≤ 1 / (2 * ((n : ℝ) - 1)) := by
    rw [div_le_div_iff₀ (mul_pos hn_pos (by linarith)) (by positivity)]; nlinarith
  set C : ℝ := (128 / 1125 : ℝ) + 2 / Real.exp 1 + 1 / (8 * Real.log 2) - 8 / 9
  have hC_pos : 0 < C := by
    have he : (2 : ℝ) / 3 < 2 / Real.exp 1 := by
      rw [div_lt_div_iff₀ (by norm_num) (Real.exp_pos 1)]; linarith [Real.exp_one_lt_d9]
    have hl : (1 / 6 : ℝ) < 1 / (8 * Real.log 2) := by
      have : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith [Real.log_two_lt_d9]
    dsimp [C]; linarith
  have hU45 : U1Val n (4 / 5) ≤
      1 / 9 * (1 + 3 / (n : ℝ) + 2 / ((n : ℝ) * ((n : ℝ) - 1))) + C * (1 / ((n : ℝ) - 1)) +
        1 / (8 * Real.log 2) := by
    dsimp [U1Val]
    have hsplit : (5 / 9 : ℝ) * (((n : ℝ) ^ 2 + 2 * (n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1)) *
          (1 - 4 / 5) - 40 / ((n : ℝ) - 1) * (1 - 4 / 5) ^ 2) +
        (256 / 1125 : ℝ) * (1 / (2 * ((n : ℝ) - 1))) +
        (2 / Real.exp 1) * (1 / ((n : ℝ) - 1)) +
        (1 / (8 * Real.log 2)) * ((n : ℝ) / ((n : ℝ) - 1)) =
        1 / 9 * (1 + 3 / (n : ℝ) + 2 / ((n : ℝ) * ((n : ℝ) - 1))) + C * (1 / ((n : ℝ) - 1)) +
          1 / (8 * Real.log 2) := by dsimp [C]; field_simp [hn_pos.ne', hn1_pos.ne']; ring
    linarith [mul_le_mul_of_nonneg_left hfrac (by norm_num : (0 : ℝ) ≤ 256 / 1125)]
  have hmono_n :
      1 / 9 * (1 + 3 / (n : ℝ) + 2 / ((n : ℝ) * ((n : ℝ) - 1))) + C * (1 / ((n : ℝ) - 1)) +
        1 / (8 * Real.log 2) ≤
      (1867 / 23625 : ℝ) + (2 / Real.exp 1 + 1 / (8 * Real.log 2)) * (1 / 14) +
        1 / (8 * Real.log 2) := by
    have h1 : 3 / (n : ℝ) ≤ 3 / 15 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hnR
    have h2 : 2 / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 2 / (15 * 14) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
    have h3' := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith) :
        1 / ((n : ℝ) - 1) ≤ 1 / 14) hC_pos.le
    dsimp [C] at h3' ⊢; linarith
  have hnum : (1867 / 23625 : ℝ) + (2 / Real.exp 1 + 1 / (8 * Real.log 2)) * (1 / 14) +
      1 / (8 * Real.log 2) ≤ (1 - 1 / 15 : ℝ) ^ 15 := by
    have he : 2 / Real.exp 1 < 2 / 2.7 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith [Real.exp_one_gt_d9])
    have hl : 1 / (8 * Real.log 2) < 1 / (8 * 0.69) :=
      div_lt_div_of_pos_left zero_lt_one (by norm_num) (by linarith [Real.log_two_gt_d9])
    have hbound : (1867 / 23625 : ℝ) + (2 / 2.7 + 1 / (8 * 0.69)) * (1 / 14) + 1 / (8 * 0.69) ≤
        (1 - 1 / 15 : ℝ) ^ 15 := by norm_num
    linarith
  exact hσ_le.trans (hU45.trans (hmono_n.trans hnum))

/-- Envelope bound $T_2(n, \sigma)/(n(n-1)) \le U_2(n, \sigma)$ (`secb.tex:1289-1294`). -/
theorem T2Val_div_le_U2 {n : ℕ} (hn : 2 ≤ n) {σ : ℝ} (hσ : σ ∈ Set.Ico (4 / 5 : ℝ) 1) :
    T2Val n σ / ((n : ℝ) * ((n : ℝ) - 1)) ≤ U2Val n σ := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hσ0 : 0 ≤ σ := by linarith [hσ.1]
  have h1p : 0 < 1 + σ := by linarith [hσ.1]
  have hT2 : T2Val n σ / ((n : ℝ) * ((n : ℝ) - 1)) ≤
      alphaVal n σ / ((n : ℝ) * ((n : ℝ) - 1)) + gammaVal n σ / ((n : ℝ) * ((n : ℝ) - 1)) := by
    rw [T2Val_eq, sub_div, add_div]
    have hβ : 0 ≤ betaVal n σ := by
      rw [betaVal_def]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hδ : 0 ≤ deltaVal n σ := by
      rw [deltaVal_def]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith [div_nonneg (add_nonneg hβ hδ) (mul_pos hn_pos hn1_pos).le]
  have hα := alphaVal_div_le hn ⟨hσ0, hσ.2⟩
  have hγ := gammaVal_div_le hn ⟨hσ0, hσ.2.le⟩
  have hstep : (1 - 1 / (n : ℝ)) * ((1 - σ) / (1 + σ)) + 2 / ((n : ℝ) * (1 + σ)) ≤
      -(5 / 9 : ℝ) * (1 - 1 / (n : ℝ)) * σ + (5 / 9 : ℝ) * (1 + 1 / (n : ℝ)) := by
    rw [show (1 - 1 / (n : ℝ)) * ((1 - σ) / (1 + σ)) + 2 / ((n : ℝ) * (1 + σ)) =
          ((1 - 1 / (n : ℝ)) * (1 - σ) + 2 / (n : ℝ)) * (1 / (1 + σ)) by
          field_simp [hn_pos.ne', h1p.ne'],
        show -(5 / 9 : ℝ) * (1 - 1 / (n : ℝ)) * σ + (5 / 9 : ℝ) * (1 + 1 / (n : ℝ)) =
          ((1 - 1 / (n : ℝ)) * (1 - σ) + 2 / (n : ℝ)) * (5 / 9) by ring]
    have h1 : 0 ≤ 1 - 1 / (n : ℝ) := by rw [sub_nonneg, div_le_one hn_pos]; linarith
    have h2 : 0 ≤ 1 - σ := by linarith [hσ.2]
    exact mul_le_mul_of_nonneg_left (inv_one_add_le_five_ninths hσ.1) (by positivity)
  dsimp [U2Val]; linarith

/-- Numerical bound $U_2(n, \sigma) \le (1 - 1/10)^{10}$ for $n \ge 10$ and $\sigma \in [4/5, 1)$
(`secb.tex:1316-1322`). -/
theorem U2_le_pow_10 {n : ℕ} (hn : 10 ≤ n) {σ : ℝ} (hσ : σ ∈ Set.Ico (4 / 5 : ℝ) 1) :
    U2Val n σ ≤ (1 - 1 / 10 : ℝ) ^ 10 := by
  have hnR : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcoef : 0 ≤ (5 / 9 : ℝ) * (1 - 1 / (n : ℝ)) := by
    have : 1 / (n : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith); linarith
  have hσ_le : U2Val n σ ≤ 1 / (n : ℝ) + 1 / 9 + 1 / Real.exp 1 ^ 2 := by
    dsimp [U2Val]; linarith [mul_le_mul_of_nonneg_left hσ.1 hcoef]
  have hn_le : 1 / (n : ℝ) ≤ 1 / 10 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hnR
  have he : 1 / Real.exp 1 ^ 2 < 1 / (2.71 : ℝ) ^ 2 :=
    div_lt_div_of_pos_left zero_lt_one (by norm_num)
      (pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) two_ne_zero)
  have hbound : (1 / 10 : ℝ) + 1 / 9 + 1 / (2.71 : ℝ) ^ 2 ≤ (1 - 1 / 10 : ℝ) ^ 10 := by norm_num
  linarith

/-- Case III bound for $T_1$ (`secb.tex:1334-1345`):
$\frac{T_1(k, \sigma)}{k(k-1)} \le \left(1 - \frac{1}{n}\right)^n$ for all $2 \le k \le n$ and
$\sigma \in [4/5, 1]$. -/
theorem caseIII_T1_bound {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {σ : ℝ} (hσ : σ ∈ Set.Icc (4 / 5 : ℝ) 1) :
    T1Val k σ / ((k : ℝ) * ((k : ℝ) - 1)) ≤ (1 - 1 / (n : ℝ)) ^ n := by
  by_cases h1 : σ = 1
  · subst h1; rw [T1Val_one, zero_div]
    have hle : 1 / (n : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast (by omega : 1 ≤ n))
    exact pow_nonneg (by linarith) n
  · have hσ' : σ ∈ Set.Ico (4 / 5 : ℝ) 1 := ⟨hσ.1, lt_of_le_of_ne hσ.2 h1⟩
    by_cases hk14 : k ≤ 14
    · exact (T1_large_le_quarter hk hk14 hσ').trans
        ((show (1 / 4 : ℝ) = (1 - 1 / ((2 : ℕ) : ℝ)) ^ 2 by norm_num).trans_le
          (one_sub_inv_pow_le_of_le (by omega) (by omega)))
    · have hk15 : 15 ≤ k := by omega
      exact ((T1Val_div_le_U1 hk15 hσ').trans (U1_le_pow_15 hk15 hσ')).trans
        (one_sub_inv_pow_le_of_le (m := 15) (n := n) (by omega) (by omega))

/-- Case III bound for $T_2$ (`secb.tex:1347-1358`):
$\frac{T_2(k, \sigma)}{k(k-1)} \le \left(1 - \frac{1}{n}\right)^n$ for all $2 \le k \le n$ and
$\sigma \in [4/5, 1]$. -/
theorem caseIII_T2_bound {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {σ : ℝ} (hσ : σ ∈ Set.Icc (4 / 5 : ℝ) 1) :
    T2Val k σ / ((k : ℝ) * ((k : ℝ) - 1)) ≤ (1 - 1 / (n : ℝ)) ^ n := by
  by_cases h1 : σ = 1
  · subst h1; rw [T2Val_one, zero_div]
    have hle : 1 / (n : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast (by omega : 1 ≤ n))
    exact pow_nonneg (by linarith) n
  · have hσ' : σ ∈ Set.Ico (4 / 5 : ℝ) 1 := ⟨hσ.1, lt_of_le_of_ne hσ.2 h1⟩
    by_cases hk9 : k ≤ 9
    · exact (T2_mid_large_le_quarter hk (by omega) ⟨by linarith [hσ'.1], hσ'.2⟩).trans
        ((show (1 / 4 : ℝ) = (1 - 1 / ((2 : ℕ) : ℝ)) ^ 2 by norm_num).trans_le
          (one_sub_inv_pow_le_of_le (by omega) (by omega)))
    · have hk10 : 10 ≤ k := by omega
      exact ((T2Val_div_le_U2 hk hσ').trans (U2_le_pow_10 hk10 hσ')).trans
        (one_sub_inv_pow_le_of_le (m := 10) (n := n) (by omega) (by omega))

end

end Papers.arxiv_2505_23152
