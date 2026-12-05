module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaden Alshammari, John Hershey, Axel
   Feldmann, William T. Freeman, Mark Hamilton, "I-Con: A Unifying Framework for Representation
   Learning", arXiv:2504.16929 (v1), https://arxiv.org/abs/2504.16929v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Shared Sample-Variance Identities and Analytic Inequalities

Empirical sample mean and variance, pairwise squared-distance decomposition in inner product
spaces, the AM-GM log-sum-exp lower bound, second-order Taylor bounds for `exp (-z)` and
`log (1 + u)`, and softplus sandwich inequalities used across the I-Con proofs.

## Main declarations

- `Papers.arxiv_2504_16929.sampleMeanVec`, `Papers.arxiv_2504_16929.sampleVariance`,
  `Papers.arxiv_2504_16929.two_mul_sampleVariance_eq_inv_sq_sum_pairwise`: empirical sample
  mean, variance, and the `2 Var(f) = |ι|⁻² ∑_{i,j} ‖f i - f j‖²` identity.
- `Papers.arxiv_2504_16929.neg_log_sum_exp_neg_le`: AM-GM / Jensen bound
  `-log (∑ k ∈ s, exp (-z k)) ≤ |s|⁻¹ ∑ k ∈ s, z k - log |s|`.
- `Papers.arxiv_2504_16929.exp_neg_le_one_sub_add_half_sq`: `exp (-z) ≤ 1 - z + z² / 2` for
  `0 ≤ z`.
- `Papers.arxiv_2504_16929.sub_sq_le_log_one_add`: `u - u² ≤ log (1 + u)` for `-(1 / 2) ≤ u`.
- `Papers.arxiv_2504_16929.softplus_bounds`: `max z 0 ≤ log (1 + exp z) ≤ max z 0 + log 2`.

## Source correspondence

- `supplment/dimensionality-reduction.tex` (`\label{prop:var}` preliminaries, L47–86) and
  `supplment/feature-learning.tex` (`\label{thm:triplet_loss}` softplus bounds, L94–97) in
  `arXiv:2504.16929v1`.

## Formalization Notes

None in these standalone inequalities.
-/

public section

open Filter Real Set
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2504_16929

section SampleVariance

variable {ι E : Type*}

/-- Empirical sample mean vector `|ι|⁻¹ • ∑ i, f i` in a real vector space `E`. -/
noncomputable def sampleMeanVec [Fintype ι] [AddCommGroup E] [Module ℝ E] (f : ι → E) : E :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, f i

lemma sampleMeanVec_def [Fintype ι] [AddCommGroup E] [Module ℝ E] (f : ι → E) :
    sampleMeanVec f = (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, f i := by rfl

/-- Empirical sample variance `|ι|⁻¹ * ∑ i, ‖f i - sampleMeanVec f‖ ^ 2` in a normed space `E`. -/
noncomputable def sampleVariance [Fintype ι] [NormedAddCommGroup E] [Module ℝ E]
    (f : ι → E) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖f i - sampleMeanVec f‖ ^ 2

lemma sampleVariance_def [Fintype ι] [NormedAddCommGroup E] [Module ℝ E] (f : ι → E) :
    sampleVariance f = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖f i - sampleMeanVec f‖ ^ 2 := by rfl

lemma sampleVariance_nonneg [Fintype ι] [NormedAddCommGroup E] [Module ℝ E] (f : ι → E) :
    0 ≤ sampleVariance f := by
  rw [sampleVariance_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Exact pairwise squared-distance identity for empirical variance in any real inner product space:
`2 * sampleVariance f = (|ι|⁻¹) ^ 2 * ∑ i, ∑ j, ‖f i - f j‖ ^ 2`. -/
theorem two_mul_sampleVariance_eq_inv_sq_sum_pairwise [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : ι → E) :
    2 * sampleVariance f = (Fintype.card ι : ℝ)⁻¹ ^ 2 * ∑ i : ι, ∑ j : ι, ‖f i - f j‖ ^ 2 := by
  let n : ℝ := Fintype.card ι
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let μ : E := sampleMeanVec f
  have hsum_dev : ∑ i : ι, (f i - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
    have hμ : (Fintype.card ι : ℝ) • μ = ∑ i : ι, f i := by
      dsimp only [μ]
      rw [sampleMeanVec_def, smul_smul, mul_inv_cancel₀ hn, one_smul]
    rw [hμ, sub_self]
  have hpair : ∑ i : ι, ∑ j : ι, ‖f i - f j‖ ^ 2 = 2 * n * ∑ i : ι, ‖f i - μ‖ ^ 2 := by
    have hexp : ∀ i j : ι,
        ‖f i - f j‖ ^ 2 = ‖f i - μ‖ ^ 2 - 2 * ⟪f i - μ, f j - μ⟫ + ‖f j - μ‖ ^ 2 :=
      fun i j ↦ by
        rw [show f i - f j = (f i - μ) - (f j - μ) by abel]
        exact norm_sub_sq_real (f i - μ) (f j - μ)
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hcross : ∑ i : ι, ∑ j : ι, ⟪f i - μ, f j - μ⟫ = 0 := by
      simp_rw [← inner_sum, hsum_dev, inner_zero_right, Finset.sum_const_zero]
    simp_rw [hcross, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    change n * ∑ i : ι, ‖f i - μ‖ ^ 2 + n * ∑ j : ι, ‖f j - μ‖ ^ 2 =
      2 * n * ∑ i : ι, ‖f i - μ‖ ^ 2
    ring
  rw [hpair, sampleVariance_def]
  change 2 * (n⁻¹ * ∑ i : ι, ‖f i - μ‖ ^ 2) = n⁻¹ ^ 2 * (2 * n * ∑ i : ι, ‖f i - μ‖ ^ 2)
  field_simp [hn]

end SampleVariance

section CalculusInequalities

/-- **AM-GM / Jensen log-sum-exp lower bound** on any nonempty finset `s : Finset κ`:
`-log (∑ k ∈ s, exp (-z k)) ≤ (s.card : ℝ)⁻¹ * ∑ k ∈ s, z k - log (s.card : ℝ)`. -/
theorem neg_log_sum_exp_neg_le {κ : Type*} {s : Finset κ} (hs : s.Nonempty) (z : κ → ℝ) :
    -Real.log (∑ k ∈ s, Real.exp (-z k)) ≤
      (s.card : ℝ)⁻¹ * ∑ k ∈ s, z k - Real.log (s.card : ℝ) := by
  let n : ℝ := s.card
  have hn : 0 < n := Nat.cast_pos.mpr hs.card_pos
  let zbar : ℝ := n⁻¹ * ∑ k ∈ s, z k
  have hineq : ∀ k ∈ s, 1 + (-z k + zbar) ≤ Real.exp (-z k) * Real.exp zbar := fun k _ ↦ by
    rw [← Real.exp_add]
    linarith [Real.add_one_le_exp (-z k + zbar)]
  have hsum := Finset.sum_le_sum hineq
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.sum_mul] at hsum
  have hz_cancel : -(∑ k ∈ s, z k) + n * zbar = 0 := by
    dsimp only [zbar]
    field_simp [hn.ne']
    ring
  rw [hz_cancel, add_zero] at hsum
  have hprod_le : n * Real.exp (-zbar) ≤ ∑ k ∈ s, Real.exp (-z k) := by
    have hmul := mul_le_mul_of_nonneg_right hsum (Real.exp_pos (-zbar)).le
    have hexp_inv : Real.exp zbar * Real.exp (-zbar) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith [show (∑ k ∈ s, Real.exp (-z k)) * Real.exp zbar * Real.exp (-zbar) =
        ∑ k ∈ s, Real.exp (-z k) by rw [mul_assoc, hexp_inv, mul_one]]
  have hlog := Real.log_le_log (mul_pos hn (Real.exp_pos _)) hprod_le
  rw [Real.log_mul hn.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  linarith

/-- Second-order exponential upper bound on `[0, ∞)`: `exp (-z) ≤ 1 - z + z ^ 2 / 2` for `0 ≤ z`.
-/
theorem exp_neg_le_one_sub_add_half_sq {z : ℝ} (hz : 0 ≤ z) :
    Real.exp (-z) ≤ 1 - z + z ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hderiv : ∀ t : ℝ, HasDerivAt g (-1 + t + Real.exp (-t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2) (-1 + t) t := by
      have hsub := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have hpow := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      refine (hsub.fun_add hpow).congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    refine (h1.fun_sub h2).congr_deriv ?_
    ring
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t _ ↦ by
        rw [(hderiv t).deriv]
        linarith [Real.add_one_le_exp (-t)])
  have hg0 : g 0 ≤ g z := hmono (Set.mem_Ici.mpr le_rfl) hz hz
  have hg0_eq : g 0 = 0 := by simp [g]
  rw [hg0_eq] at hg0
  dsimp only [g] at hg0
  linarith

/-- Quadratic lower bound on `log (1 + u)` for `-(1 / 2) ≤ u`: `u - u ^ 2 ≤ log (1 + u)`. -/
theorem sub_sq_le_log_one_add {u : ℝ} (hu : -(1 / 2 : ℝ) ≤ u) :
    u - u ^ 2 ≤ Real.log (1 + u) := by
  let h : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2)
  have hderiv : ∀ t : ℝ, -1 < t → HasDerivAt h (t * (1 + 2 * t) / (1 + t)) t := fun t ht ↦ by
    have h1p : 1 + t ≠ 0 := by linarith
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log h1p
    have hpoly : HasDerivAt (fun s : ℝ ↦ s - s ^ 2) (1 - 2 * t) t := by
      refine ((hasDerivAt_id t).fun_sub (hasDerivAt_pow 2 t)).congr_deriv ?_
      ring
    refine (hlog.fun_sub hpoly).congr_deriv ?_
    field_simp [h1p]
    ring
  have hcont : ContinuousOn h (Set.Ici (-(1 / 2 : ℝ))) := by
    refine ContinuousOn.sub ?_ (by fun_prop)
    refine ContinuousOn.log (by fun_prop) fun t ht ↦ ?_
    have : -(1 / 2 : ℝ) ≤ t := ht
    linarith
  rcases le_or_gt u 0 with hu0 | hu0
  · have hanti : AntitoneOn h (Set.Icc (-(1 / 2 : ℝ)) 0) :=
      antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (hcont.mono Set.Icc_subset_Ici_self)
        (fun t ht ↦ by
          rw [interior_Icc, Set.mem_Ioo] at ht
          exact (hderiv t (by linarith [ht.1])).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc, Set.mem_Ioo] at ht
          have ht1 : -(1 / 2 : ℝ) < t := ht.1
          have ht2 : t < 0 := ht.2
          rw [(hderiv t (by linarith)).deriv]
          have hnum : t * (1 + 2 * t) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg ht2.le (by linarith)
          exact div_nonpos_of_nonpos_of_nonneg hnum (by linarith))
    have hle : h 0 ≤ h u := hanti ⟨hu, hu0⟩ ⟨by norm_num, le_rfl⟩ hu0
    have h0 : h 0 = 0 := by simp [h]
    dsimp only [h] at hle
    linarith
  · have hmono : MonotoneOn h (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (hcont.mono (Set.Ici_subset_Ici.mpr (by norm_num)))
        (fun t ht ↦ by
          rw [interior_Ici, Set.mem_Ioi] at ht
          exact (hderiv t (by linarith)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [interior_Ici, Set.mem_Ioi] at ht
          have ht0 : 0 < t := ht
          rw [(hderiv t (by linarith)).deriv]
          have hnum : 0 ≤ t * (1 + 2 * t) := by positivity
          exact div_nonneg hnum (by linarith))
    have hle : h 0 ≤ h u := hmono (Set.mem_Ici.mpr le_rfl) hu0.le hu0.le
    have h0 : h 0 = 0 := by simp [h]
    dsimp only [h] at hle
    linarith

/-- **Softplus sandwich inequalities** for all `z : ℝ`:
`max z 0 ≤ log (1 + exp z) ≤ max z 0 + log 2`. -/
theorem softplus_bounds (z : ℝ) :
    max z 0 ≤ Real.log (1 + Real.exp z) ∧ Real.log (1 + Real.exp z) ≤ max z 0 + Real.log 2 := by
  constructor
  · rcases le_or_gt z 0 with hz | hz
    · rw [max_eq_right hz]
      exact Real.log_nonneg (by linarith [Real.exp_pos z])
    · rw [max_eq_left hz.le]
      nth_rw 1 [← Real.log_exp z]
      exact Real.log_le_log (Real.exp_pos z) (by linarith)
  · rcases le_or_gt z 0 with hz | hz
    · rw [max_eq_right hz, zero_add]
      exact Real.log_le_log (by positivity) (by linarith [Real.exp_le_one_iff.mpr hz])
    · rw [max_eq_left hz.le]
      calc
        Real.log (1 + Real.exp z) ≤ Real.log (2 * Real.exp z) :=
          Real.log_le_log (by positivity) (by linarith [Real.one_le_exp hz.le])
        _ = Real.log 2 + Real.log (Real.exp z) :=
          Real.log_mul (by norm_num) (Real.exp_pos z).ne'
        _ = z + Real.log 2 := by rw [Real.log_exp, add_comm]

end CalculusInequalities

end Papers.arxiv_2504_16929
