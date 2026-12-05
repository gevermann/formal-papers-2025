module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheuk Yin Lee, Samy Tindel, "On the Fourier
   dimension of fractional Brownian graphs", arXiv:2510.09818, https://arxiv.org/abs/2510.09818v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09818.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Derivatives and Estimates for the Fractional Brownian Variance Kernel

This module develops smoothness, exact partial derivatives, vanishing of mixed third-order
derivatives, and derivative bounds for `fbmVarKernel H a` on `positiveSimplex I`
(`arXiv:2510.09818v1`, `fourier-dim-4.tex`):

1. Open positive ordered simplex `positiveSimplex` and maximum coefficient norm `maxAbsCoeff`.
2. Algebraic expansion `fbmVarKernel_eq_of_nonneg` and `C^∞` smoothness `contDiffOn_fbmVarKernel`,
   `contDiffOn_fbmGaussianExp` on `positiveSimplex I`.
3. Exact first, second, and vanishing third-order partial derivatives
   (`partialDeriv_fbmVarKernel_general`, `partialDeriv_fbmVarKernel_eq`,
   `partialDeriv2_fbmVarKernel_eq`, `partialDeriv3_fbmVarKernel_eq_zero`), plus general vanishing
   of third derivatives when mixed second derivatives depend only on two coordinates.
4. Repaired and zero-sum derivative bounds for `0 < H < 1 / 2` and exact bounds/vanishing at
   `H = 1 / 2`.
5. Counterexample witnesses showing that `Φ_0^-` does not preserve zero-sum Rademacher tuples
   and refuting the literal zero-sum derivative formula without the sum-dependent boundary term.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2510_09818

/-! ### 1. Positive Ordered Simplex and Maximum Coefficient Norm -/

section SimplexAndCoeffNorm

/-- The open positive ordered simplex `{s : Fin I → ℝ | 0 < s 0 < ⋯ < s (I - 1)}`. -/
def positiveSimplex (I : ℕ) : Set (Fin I → ℝ) :=
  {s | (∀ i, 0 < s i) ∧ StrictMono s}

theorem positiveSimplex_def (I : ℕ) :
    positiveSimplex I = {s : Fin I → ℝ | (∀ i, 0 < s i) ∧ StrictMono s} := by rfl

@[grind =]
theorem mem_positiveSimplex_iff {I : ℕ} {s : Fin I → ℝ} :
    s ∈ positiveSimplex I ↔ (∀ i, 0 < s i) ∧ StrictMono s := by rfl

/-- `positiveSimplex I` is an open subset of `Fin I → ℝ`. -/
theorem isOpen_positiveSimplex (I : ℕ) : IsOpen (positiveSimplex I) := by
  have heq : positiveSimplex I =
      (⋂ i : Fin I, {s : Fin I → ℝ | 0 < s i}) ∩
      (⋂ p : {p : Fin I × Fin I // p.1 < p.2}, {s : Fin I → ℝ | s p.1.1 < s p.1.2}) := by
    ext s
    simp only [mem_positiveSimplex_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Subtype.forall, Prod.forall]
    exact ⟨fun ⟨h0, hm⟩ ↦ ⟨h0, fun _ _ h ↦ hm h⟩, fun ⟨h0, hm⟩ ↦ ⟨h0, fun _ _ h ↦ hm _ _ h⟩⟩
  rw [heq]
  exact (isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_iInter_of_finite fun p ↦ isOpen_lt (continuous_apply p.1.1) (continuous_apply p.1.2))

/-- The bounded simplex `simplexDelta I T` is contained in `positiveSimplex I`. -/
theorem simplexDelta_subset_positiveSimplex {I : ℕ} {T : ℝ} :
    simplexDelta I T ⊆ positiveSimplex I := fun _ hu ↦
  let hu' := mem_simplexDelta_iff.mp hu
  ⟨hu'.1, hu'.2.2⟩

theorem positiveSimplex_pos {I : ℕ} {s : Fin I → ℝ} (hs : s ∈ positiveSimplex I) (i : Fin I) :
    0 < s i :=
  hs.1 i

theorem positiveSimplex_sub_pos {I : ℕ} {s : Fin I → ℝ} (hs : s ∈ positiveSimplex I)
    {j r : Fin I} (hjr : j < r) : 0 < s r - s j :=
  sub_pos.mpr (hs.2 hjr)

theorem eventually_update_mem_positiveSimplex {I : ℕ} {s : Fin I → ℝ}
    (hs : s ∈ positiveSimplex I) (i : Fin I) :
    ∀ᶠ t in 𝓝 (s i), Function.update s i t ∈ positiveSimplex I := by
  have hcont : ContinuousAt (fun t : ℝ ↦ Function.update s i t) (s i) :=
    (continuous_const.update i continuous_id).continuousAt
  have hmem : (fun t : ℝ ↦ Function.update s i t) (s i) ∈ positiveSimplex I := by
    simpa [Function.update_eq_self] using hs
  exact hcont.preimage_mem_nhds ((isOpen_positiveSimplex I).mem_nhds hmem)

/-- Maximum absolute value `‖a‖_∞` of a coefficient vector `a : Fin I → ℝ`. -/
def maxAbsCoeff {I : ℕ} (a : Fin I → ℝ) : ℝ :=
  Finset.univ.fold max 0 (fun i ↦ |a i|)

theorem maxAbsCoeff_def {I : ℕ} (a : Fin I → ℝ) :
    maxAbsCoeff a = Finset.univ.fold max 0 (fun i ↦ |a i|) := by rfl

theorem maxAbsCoeff_nonneg {I : ℕ} (a : Fin I → ℝ) : 0 ≤ maxAbsCoeff a := by
  rw [maxAbsCoeff_def, Finset.le_fold_max]
  exact Or.inl le_rfl

theorem abs_le_maxAbsCoeff {I : ℕ} (a : Fin I → ℝ) (i : Fin I) : |a i| ≤ maxAbsCoeff a := by
  rw [maxAbsCoeff_def, Finset.le_fold_max]
  exact Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩

theorem maxAbsCoeff_le_iff {I : ℕ} {a : Fin I → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    maxAbsCoeff a ≤ c ↔ ∀ i : Fin I, |a i| ≤ c := by
  rw [maxAbsCoeff_def, Finset.fold_max_le]
  exact ⟨fun h i ↦ h.2 i (Finset.mem_univ i), fun h ↦ ⟨hc, fun i _ ↦ h i⟩⟩

end SimplexAndCoeffNorm

/-! ### 2. Algebraic Expansion and Smoothness of the Variance Kernel -/

section ExpansionAndSmoothness

/-- At `H = 0`, `fbmVarKernel 0 a s` reduces to the constant `-(1 / 2) * (∑ r, a r) ^ 2`. -/
theorem fbmVarKernel_zero_eq {I : ℕ} (a : Fin I → ℝ) (s : Fin I → ℝ) :
    fbmVarKernel 0 a s = -(1 / 2 : ℝ) * (∑ r, a r) ^ 2 := by
  rw [fbmVarKernel_apply]
  have hcov : ∀ i j : Fin I, fbmCov 0 (s i).toNNReal (s j).toNNReal = 1 / 2 := fun i j ↦ by
    rw [fbmCov_apply, mul_zero, Real.rpow_zero, Real.rpow_zero, Real.rpow_zero]
    norm_num
  have hterm : ∀ i j : Fin I,
      a i * a j * fbmCov 0 (s i).toNNReal (s j).toNNReal = (1 / 2 : ℝ) * (a i * a j) :=
    fun i j ↦ by rw [hcov i j]; ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  ring

/-- For `H ≠ 0`, `0 ≤ s`, and `Monotone s`, `fbmVarKernel H a s` expands into marginal and
increment power terms. -/
theorem fbmVarKernel_eq_of_nonneg {I : ℕ} {H : ℝ} (hH : H ≠ 0) (a : Fin I → ℝ)
    {s : Fin I → ℝ} (hs0 : ∀ i, 0 ≤ s i) (hsm : Monotone s) :
    fbmVarKernel H a s =
      -(∑ r, a r) * (∑ j, a j * (s j) ^ (2 * H)) +
        ∑ j : Fin I, ∑ r : Fin I, if j < r then a j * a r * (s r - s j) ^ (2 * H) else 0 := by
  rw [fbmVarKernel_apply]
  have hterm : ∀ j r : Fin I,
      a j * a r * fbmCov H (s j).toNNReal (s r).toNNReal =
        (1 / 2 : ℝ) * (a j * a r * (s j) ^ (2 * H)) +
        (1 / 2 : ℝ) * (a j * a r * (s r) ^ (2 * H)) -
        (1 / 2 : ℝ) * (a j * a r * |s r - s j| ^ (2 * H)) := fun j r ↦ by
    rw [fbmCov_apply, Real.coe_toNNReal _ (hs0 j), Real.coe_toNNReal _ (hs0 r)]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : (∑ j : Fin I, ∑ r : Fin I, a j * a r * (s j) ^ (2 * H)) =
      (∑ r, a r) * (∑ j, a j * (s j) ^ (2 * H)) := by
    simp_rw [show ∀ j r : Fin I, a j * a r * (s j) ^ (2 * H) =
        (a j * (s j) ^ (2 * H)) * a r from fun j r ↦ by ring,
      ← Finset.mul_sum, ← Finset.sum_mul, mul_comm]
  have h2 : (∑ j : Fin I, ∑ r : Fin I, a j * a r * (s r) ^ (2 * H)) =
      (∑ r, a r) * (∑ j, a j * (s j) ^ (2 * H)) := by
    rw [Finset.sum_comm]
    simp_rw [show ∀ r j : Fin I, a j * a r * (s r) ^ (2 * H) =
        (a r * (s r) ^ (2 * H)) * a j from fun r j ↦ by ring,
      ← Finset.mul_sum, ← Finset.sum_mul, mul_comm]
  have hsplit : ∀ j r : Fin I,
      a j * a r * |s r - s j| ^ (2 * H) =
        (if j < r then a j * a r * (s r - s j) ^ (2 * H) else 0) +
        (if r < j then a r * a j * (s j - s r) ^ (2 * H) else 0) := fun j r ↦ by
    rcases lt_trichotomy j r with hjr | rfl | hrj
    · simp [hjr, not_lt.mpr hjr.le, abs_of_nonneg (sub_nonneg.mpr (hsm hjr.le))]
    · simp [Real.zero_rpow (mul_ne_zero two_ne_zero hH)]
    · simp only [hrj, not_lt.mpr hrj.le, ↓reduceIte, zero_add,
        abs_of_nonpos (sub_nonpos.mpr (hsm hrj.le)), neg_sub]
      ring
  have h3 : (∑ j : Fin I, ∑ r : Fin I, a j * a r * |s r - s j| ^ (2 * H)) =
      2 * ∑ j : Fin I, ∑ r : Fin I, if j < r then a j * a r * (s r - s j) ^ (2 * H) else 0 := by
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j r ↦ if r < j then a r * a j * (s j - s r) ^ (2 * H) else 0)]
    ring
  rw [h1, h2, h3]; ring

private lemma fbmVarKernel_eq_of_mem_positiveSimplex {I : ℕ} {H : ℝ} (hH : H ≠ 0) (a : Fin I → ℝ)
    {s : Fin I → ℝ} (hs : s ∈ positiveSimplex I) :
    fbmVarKernel H a s =
      -(∑ r, a r) * (∑ j, a j * (s j) ^ (2 * H)) +
        ∑ j : Fin I, ∑ r : Fin I, if j < r then a j * a r * (s r - s j) ^ (2 * H) else 0 :=
  fbmVarKernel_eq_of_nonneg hH a (fun i ↦ (hs.1 i).le) hs.2.monotone

/-- `fbmVarKernel H a` is `C^∞` (`ContDiffOn ℝ ⊤`) on `positiveSimplex I` for every `H : ℝ`
and `a : Fin I → ℝ`. -/
theorem contDiffOn_fbmVarKernel {I : ℕ} (H : ℝ) (a : Fin I → ℝ) :
    ContDiffOn ℝ ⊤ (fbmVarKernel H a) (positiveSimplex I) := by
  by_cases hH : H = 0
  · subst hH
    exact contDiffOn_const.congr fun s _ ↦ fbmVarKernel_zero_eq a s
  · refine ContDiffOn.congr ?_ (fun s hs ↦ fbmVarKernel_eq_of_mem_positiveSimplex hH a hs)
    have h1 : ContDiffOn ℝ ⊤ (fun s : Fin I → ℝ ↦
        -(∑ r, a r) * (∑ j, a j * (s j) ^ (2 * H))) (positiveSimplex I) := by
      refine contDiffOn_const.mul (ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul ?_)
      exact (contDiff_apply ℝ (fun _ : Fin I ↦ ℝ) j).contDiffOn.rpow_const_of_ne
        fun s hs ↦ (hs.1 j).ne'
    have h2 : ContDiffOn ℝ ⊤ (fun s : Fin I → ℝ ↦
        ∑ j : Fin I, ∑ r : Fin I,
          if j < r then a j * a r * (s r - s j) ^ (2 * H) else 0) (positiveSimplex I) := by
      refine ContDiffOn.sum fun j _ ↦ ContDiffOn.sum fun r _ ↦ ?_
      by_cases hjr : j < r
      · simp only [hjr, ↓reduceIte]
        have hdiff : ContDiffOn ℝ ⊤ (fun s : Fin I → ℝ ↦ s r - s j) (positiveSimplex I) :=
          ((contDiff_apply ℝ (fun _ : Fin I ↦ ℝ) r).sub
            (contDiff_apply ℝ (fun _ : Fin I ↦ ℝ) j)).contDiffOn
        exact contDiffOn_const.mul
          (hdiff.rpow_const_of_ne fun s hs ↦ (positiveSimplex_sub_pos hs hjr).ne')
      · simp only [hjr, ↓reduceIte]
        exact contDiffOn_const
    exact h1.add h2

/-- `s ↦ Real.exp (2 * π^2 * fbmVarKernel H a s)` is `C^∞` (`ContDiffOn ℝ ⊤`) on
`positiveSimplex I`. -/
theorem contDiffOn_fbmGaussianExp {I : ℕ} (H : ℝ) (a : Fin I → ℝ) :
    ContDiffOn ℝ ⊤ (fun s ↦ Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a s))
      (positiveSimplex I) :=
  Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul (contDiffOn_fbmVarKernel H a))

/-- `fbmGaussianExp H α` is `C^∞` (`ContDiffOn ℝ ⊤`) on `positiveSimplex n`. -/
theorem contDiffOn_fbmGaussianExp_of_signs (H : ℝ) {n : ℕ} (α : Fin n → Option ℤ) :
    ContDiffOn ℝ ⊤ (fbmGaussianExp H α) (positiveSimplex n) := by
  rw [fbmGaussianExp_def]
  exact contDiffOn_fbmGaussianExp H (fun i ↦ ((α i).getD 0 : ℝ))

end ExpansionAndSmoothness

/-! ### 3. Exact Partial Derivatives of `fbmVarKernel` -/

section ExactDerivatives

private lemma partialDeriv_congr_positiveSimplex {I : ℕ} {f g : (Fin I → ℝ) → ℝ}
    (hfg : ∀ s ∈ positiveSimplex I, f s = g s) {s : Fin I → ℝ} (hs : s ∈ positiveSimplex I)
    (i : Fin I) : partialDeriv i f s = partialDeriv i g s := by
  rw [partialDeriv_apply, partialDeriv_apply]
  exact Filter.EventuallyEq.deriv_eq
    ((eventually_update_mem_positiveSimplex hs i).mono fun t ht ↦ hfg _ ht)

private lemma sum_lt_update_eq {I : ℕ} (a s : Fin I → ℝ) (i : Fin I) (t p : ℝ) :
    (∑ j : Fin I, ∑ r : Fin I,
      if j < r then a j * a r * (Function.update s i t r - Function.update s i t j) ^ p else 0) =
    (∑ j ∈ Finset.Iio i, a i * a j * (t - s j) ^ p) +
      (∑ r ∈ Finset.Ioi i, a i * a r * (s r - t) ^ p) +
      ∑ j : Fin I, ∑ r : Fin I,
        if j < r ∧ j ≠ i ∧ r ≠ i then a j * a r * (s r - s j) ^ p else 0 := by
  have hpt : ∀ j r : Fin I,
      (if j < r then a j * a r * (Function.update s i t r - Function.update s i t j) ^ p else 0) =
        (if r = i then (if j < i then a i * a j * (t - s j) ^ p else 0) else 0) +
        (if j = i then (if i < r then a i * a r * (s r - t) ^ p else 0) else 0) +
        (if j < r ∧ j ≠ i ∧ r ≠ i then a j * a r * (s r - s j) ^ p else 0) := by
    intro j r
    by_cases hri : r = i <;> by_cases hji : j = i
    · subst hri; subst hji; simp
    · subst hri
      by_cases h : j < r
      · simp [h, hji, mul_comm]
      · simp [h, hji]
    · subst hji
      by_cases h : j < r <;> simp [h, hri]
    · by_cases h : j < r <;> simp [h, hri, hji]
  simp_rw [hpt, Finset.sum_add_distrib]
  have hL : (∑ j : Fin I, ∑ r : Fin I,
        if r = i then (if j < i then a i * a j * (t - s j) ^ p else 0) else 0) =
      ∑ j ∈ Finset.Iio i, a i * a j * (t - s j) ^ p := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_filter,
      Finset.filter_gt_eq_Iio]
  have hR : (∑ j : Fin I, ∑ r : Fin I,
        if j = i then (if i < r then a i * a r * (s r - t) ^ p else 0) else 0) =
      ∑ r ∈ Finset.Ioi i, a i * a r * (s r - t) ^ p := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_filter,
      Finset.filter_lt_eq_Ioi]
  rw [hL, hR]

/-- Exact directional derivative of `t ↦ fbmVarKernel H a (Function.update s i t)` at `s i`
for `s ∈ positiveSimplex I` and any `H : ℝ`, `a : Fin I → ℝ`. -/
theorem hasDerivAt_fbmVarKernel_update {I : ℕ} (H : ℝ) (a : Fin I → ℝ)
    {s : Fin I → ℝ} (hs : s ∈ positiveSimplex I) (i : Fin I) :
    HasDerivAt (fun t ↦ fbmVarKernel H a (Function.update s i t))
      (-2 * H * a i * (∑ r, a r) * (s i) ^ (2 * H - 1) +
        2 * H * (∑ j ∈ Finset.Iio i, a i * a j * (s i - s j) ^ (2 * H - 1)) -
        2 * H * (∑ j ∈ Finset.Ioi i, a i * a j * (s j - s i) ^ (2 * H - 1)))
      (s i) := by
  by_cases hH : H = 0
  · subst hH
    have heq : (fun t ↦ fbmVarKernel 0 a (Function.update s i t)) =
        fun _ ↦ -(1 / 2 : ℝ) * (∑ r, a r) ^ 2 :=
      funext fun t ↦ fbmVarKernel_zero_eq a (Function.update s i t)
    rw [heq]
    convert hasDerivAt_const (s i) (-(1 / 2 : ℝ) * (∑ r, a r) ^ 2) using 1
    ring
  · have h1 : HasDerivAt
        (fun t : ℝ ↦ -(∑ r, a r) * (∑ j, a j * (Function.update s i t j) ^ (2 * H)))
        (-(∑ r, a r) * (a i * (2 * H * (s i) ^ (2 * H - 1)))) (s i) := by
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin I)),
          HasDerivAt (fun t : ℝ ↦ a j * (Function.update s i t j) ^ (2 * H))
            (if j = i then a i * (2 * H * (s i) ^ (2 * H - 1)) else 0) (s i) := by
        intro j _
        by_cases hji : j = i
        · subst hji
          simpa [Function.update_self] using
            (Real.hasDerivAt_rpow_const (Or.inl (hs.1 j).ne')).const_mul (a j)
        · simp only [Function.update_of_ne hji, hji, ↓reduceIte]
          exact hasDerivAt_const (s i) _
      simpa using (HasDerivAt.fun_sum hterm).const_mul (-(∑ r, a r))
    have hL : HasDerivAt
        (fun t : ℝ ↦ ∑ j ∈ Finset.Iio i, a i * a j * (t - s j) ^ (2 * H))
        (∑ j ∈ Finset.Iio i, a i * a j * (2 * H * (s i - s j) ^ (2 * H - 1))) (s i) := by
      refine HasDerivAt.fun_sum fun j hj ↦ ?_
      have harg : HasDerivAt (fun t : ℝ ↦ t - s j) 1 (s i) := by
        simpa using (hasDerivAt_id (s i)).sub_const (s j)
      simpa using (harg.rpow_const
        (Or.inl (positiveSimplex_sub_pos hs (Finset.mem_Iio.mp hj)).ne')).const_mul (a i * a j)
    have hR : HasDerivAt
        (fun t : ℝ ↦ ∑ r ∈ Finset.Ioi i, a i * a r * (s r - t) ^ (2 * H))
        (∑ r ∈ Finset.Ioi i, a i * a r * (-(2 * H) * (s r - s i) ^ (2 * H - 1))) (s i) := by
      refine HasDerivAt.fun_sum fun r hr ↦ ?_
      have harg : HasDerivAt (fun t : ℝ ↦ s r - t) (-1) (s i) := by
        simpa using (hasDerivAt_const (s i) (s r)).fun_sub (hasDerivAt_id (s i))
      simpa [mul_neg, neg_mul] using (harg.rpow_const
        (Or.inl (positiveSimplex_sub_pos hs (Finset.mem_Ioi.mp hr)).ne')).const_mul (a i * a r)
    let C : ℝ := ∑ j : Fin I, ∑ r : Fin I,
      if j < r ∧ j ≠ i ∧ r ≠ i then a j * a r * (s r - s j) ^ (2 * H) else 0
    have h2 : HasDerivAt
        (fun t : ℝ ↦ ∑ j : Fin I, ∑ r : Fin I,
          if j < r then a j * a r * (Function.update s i t r - Function.update s i t j) ^ (2 * H)
          else 0)
        ((∑ j ∈ Finset.Iio i, a i * a j * (2 * H * (s i - s j) ^ (2 * H - 1))) +
          ∑ r ∈ Finset.Ioi i, a i * a r * (-(2 * H) * (s r - s i) ^ (2 * H - 1))) (s i) := by
      simp_rw [sum_lt_update_eq a s i _ (2 * H)]
      simpa using (hL.fun_add hR).fun_add (hasDerivAt_const (s i) C)
    have htotal := (h1.fun_add h2).congr_deriv
      (show (-∑ r, a r) * (a i * (2 * H * (s i) ^ (2 * H - 1))) +
          ((∑ j ∈ Finset.Iio i, a i * a j * (2 * H * (s i - s j) ^ (2 * H - 1))) +
            ∑ r ∈ Finset.Ioi i, a i * a r * (-(2 * H) * (s r - s i) ^ (2 * H - 1))) =
          -2 * H * a i * (∑ r, a r) * (s i) ^ (2 * H - 1) +
            2 * H * (∑ j ∈ Finset.Iio i, a i * a j * (s i - s j) ^ (2 * H - 1)) -
            2 * H * (∑ j ∈ Finset.Ioi i, a i * a j * (s j - s i) ^ (2 * H - 1)) by
        have hA : (∑ j ∈ Finset.Iio i, a i * a j * (2 * H * (s i - s j) ^ (2 * H - 1))) =
            2 * H * ∑ j ∈ Finset.Iio i, a i * a j * (s i - s j) ^ (2 * H - 1) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        have hB : (∑ r ∈ Finset.Ioi i, a i * a r * (-(2 * H) * (s r - s i) ^ (2 * H - 1))) =
            -(2 * H * ∑ j ∈ Finset.Ioi i, a i * a j * (s j - s i) ^ (2 * H - 1)) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hA, hB]; ring)
    exact htotal.congr_of_eventuallyEq ((eventually_update_mem_positiveSimplex hs i).mono fun t ht ↦
      fbmVarKernel_eq_of_mem_positiveSimplex hH a ht)

/-- General first partial derivative formula for `fbmVarKernel H a` on `positiveSimplex I`
without assuming `∑ i, a i = 0`. -/
theorem partialDeriv_fbmVarKernel_general {I : ℕ} (H : ℝ) (a : Fin I → ℝ)
    {s : Fin I → ℝ} (hs : s ∈ positiveSimplex I) (i : Fin I) :
    partialDeriv i (fbmVarKernel H a) s =
      -2 * H * a i * (∑ r, a r) * (s i) ^ (2 * H - 1) +
        2 * H * (∑ j ∈ Finset.Iio i, a i * a j * (s i - s j) ^ (2 * H - 1)) -
        2 * H * (∑ j ∈ Finset.Ioi i, a i * a j * (s j - s i) ^ (2 * H - 1)) := by
  rw [partialDeriv_apply]
  exact (hasDerivAt_fbmVarKernel_update H a hs i).deriv

/-- First partial derivative formula (`\eqref{E:dg}`) for `fbmVarKernel H a` under
`∑ i, a i = 0`. -/
theorem partialDeriv_fbmVarKernel_eq {I : ℕ} (H : ℝ) {a : Fin I → ℝ} (ha : ∑ i, a i = 0)
    {s : Fin I → ℝ} (hs : s ∈ positiveSimplex I) (i : Fin I) :
    partialDeriv i (fbmVarKernel H a) s =
      2 * H * (∑ j ∈ Finset.Iio i, a i * a j * (s i - s j) ^ (2 * H - 1)) -
        2 * H * (∑ j ∈ Finset.Ioi i, a i * a j * (s j - s i) ^ (2 * H - 1)) := by
  rw [partialDeriv_fbmVarKernel_general H a hs i, ha]
  ring

/-- `partialDeriv i (fbmVarKernel H a)` is `C^∞` (`ContDiffOn ℝ ⊤`) on `positiveSimplex I` for
arbitrary `H : ℝ` and `a : Fin I → ℝ` (without assuming `∑ i, a i = 0`). -/
theorem contDiffOn_partialDeriv_fbmVarKernel {I : ℕ} (H : ℝ) (a : Fin I → ℝ) (i : Fin I) :
    ContDiffOn ℝ ⊤ (partialDeriv i (fbmVarKernel H a)) (positiveSimplex I) := by
  refine ContDiffOn.congr ?_ (fun s hs ↦ partialDeriv_fbmVarKernel_general H a hs i)
  have h1 : ContDiffOn ℝ ⊤ (fun s : Fin I → ℝ ↦
      -2 * H * a i * (∑ r, a r) * (s i) ^ (2 * H - 1)) (positiveSimplex I) :=
    contDiffOn_const.mul ((contDiff_apply ℝ (fun _ : Fin I ↦ ℝ) i).contDiffOn.rpow_const_of_ne
      fun s hs ↦ (hs.1 i).ne')
  have h2 : ContDiffOn ℝ ⊤ (fun s : Fin I → ℝ ↦
      2 * H * (∑ j ∈ Finset.Iio i, a i * a j * (s i - s j) ^ (2 * H - 1)))
      (positiveSimplex I) := by
    refine contDiffOn_const.mul (ContDiffOn.sum fun j hj ↦ contDiffOn_const.mul ?_)
    have hdiff : ContDiffOn ℝ ⊤ (fun s : Fin I → ℝ ↦ s i - s j) (positiveSimplex I) :=
      ((contDiff_apply ℝ (fun _ : Fin I ↦ ℝ) i).sub
        (contDiff_apply ℝ (fun _ : Fin I ↦ ℝ) j)).contDiffOn
    exact hdiff.rpow_const_of_ne fun s hs ↦
      (positiveSimplex_sub_pos hs (Finset.mem_Iio.mp hj)).ne'
  have h3 : ContDiffOn ℝ ⊤ (fun s : Fin I → ℝ ↦
      2 * H * (∑ j ∈ Finset.Ioi i, a i * a j * (s j - s i) ^ (2 * H - 1)))
      (positiveSimplex I) := by
    refine contDiffOn_const.mul (ContDiffOn.sum fun j hj ↦ contDiffOn_const.mul ?_)
    have hdiff : ContDiffOn ℝ ⊤ (fun s : Fin I → ℝ ↦ s j - s i) (positiveSimplex I) :=
      ((contDiff_apply ℝ (fun _ : Fin I ↦ ℝ) j).sub
        (contDiff_apply ℝ (fun _ : Fin I ↦ ℝ) i)).contDiffOn
    exact hdiff.rpow_const_of_ne fun s hs ↦
      (positiveSimplex_sub_pos hs (Finset.mem_Ioi.mp hj)).ne'
  exact (h1.add h2).sub h3

/-- Mixed second partial derivative (`\eqref{E:ddg}`) of `fbmVarKernel H a` for `i < j` on
`positiveSimplex I`, valid without assuming `∑ i, a i = 0`. -/
theorem partialDeriv2_fbmVarKernel_eq {I : ℕ} (H : ℝ) (a : Fin I → ℝ)
    {s : Fin I → ℝ} (hs : s ∈ positiveSimplex I) {i j : Fin I} (hij : i < j) :
    partialDeriv i (partialDeriv j (fbmVarKernel H a)) s =
      2 * H * (1 - 2 * H) * a i * a j * (s j - s i) ^ (2 * H - 2) := by
  rw [partialDeriv_congr_positiveSimplex (fun x hx ↦ partialDeriv_fbmVarKernel_general H a hx j)
    hs i, partialDeriv_apply]
  have h1 : HasDerivAt (fun t : ℝ ↦
      -2 * H * a j * (∑ r, a r) * (Function.update s i t j) ^ (2 * H - 1)) 0 (s i) := by
    simp only [Function.update_of_ne hij.ne']
    exact hasDerivAt_const (s i) _
  have h2 : HasDerivAt
      (fun t : ℝ ↦ 2 * H * (∑ k ∈ Finset.Iio j,
        a j * a k * (Function.update s i t j - Function.update s i t k) ^ (2 * H - 1)))
      (2 * H * (1 - 2 * H) * a i * a j * (s j - s i) ^ (2 * H - 2)) (s i) := by
    have hsplit : ∀ t : ℝ,
        (∑ k ∈ Finset.Iio j,
          a j * a k * (Function.update s i t j - Function.update s i t k) ^ (2 * H - 1)) =
        a j * a i * (s j - t) ^ (2 * H - 1) +
          ∑ k ∈ (Finset.Iio j).erase i, a j * a k * (s j - s k) ^ (2 * H - 1) := fun t ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_Iio.mpr hij)]
      simp only [Function.update_of_ne hij.ne', Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    simp_rw [hsplit]
    let C : ℝ := ∑ k ∈ (Finset.Iio j).erase i, a j * a k * (s j - s k) ^ (2 * H - 1)
    have harg : HasDerivAt (fun t : ℝ ↦ s j - t) (-1) (s i) := by
      simpa using (hasDerivAt_const (s i) (s j)).fun_sub (hasDerivAt_id (s i))
    have hpow := (harg.rpow_const (p := 2 * H - 1)
      (Or.inl (positiveSimplex_sub_pos hs hij).ne')).const_mul (a j * a i)
    have hsum := (hpow.fun_add (hasDerivAt_const (s i) C)).const_mul (2 * H)
    refine hsum.congr_deriv ?_
    rw [add_zero, show (2 * H - 1 : ℝ) - 1 = 2 * H - 2 by ring]
    ring
  have h3 : HasDerivAt
      (fun t : ℝ ↦ 2 * H * (∑ k ∈ Finset.Ioi j,
        a j * a k * (Function.update s i t k - Function.update s i t j) ^ (2 * H - 1)))
      0 (s i) := by
    have heq : (fun t : ℝ ↦ 2 * H * (∑ k ∈ Finset.Ioi j,
          a j * a k * (Function.update s i t k - Function.update s i t j) ^ (2 * H - 1))) =
        fun _ ↦ 2 * H * (∑ k ∈ Finset.Ioi j, a j * a k * (s k - s j) ^ (2 * H - 1)) := by
      ext t; congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (hij.trans (Finset.mem_Ioi.mp hk)).ne',
        Function.update_of_ne hij.ne']
    rw [heq]
    exact hasDerivAt_const (s i) _
  simpa using ((h1.fun_add h2).fun_sub h3).deriv

/-- If a function `f` on `positiveSimplex I` depends only on coordinates `i₂, i₃` and
`i₁ ≠ i₂, i₁ ≠ i₃`, then `partialDeriv i₁ f s = 0` for `s ∈ positiveSimplex I`. -/
theorem partialDeriv_eq_zero_of_depends_two {I : ℕ} {f : (Fin I → ℝ) → ℝ}
    {i₁ i₂ i₃ : Fin I} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃)
    (hdep : ∃ φ : ℝ → ℝ → ℝ, ∀ s ∈ positiveSimplex I, f s = φ (s i₂) (s i₃))
    {s : Fin I → ℝ} (hs : s ∈ positiveSimplex I) :
    partialDeriv i₁ f s = 0 := by
  obtain ⟨φ, hφ⟩ := hdep
  rw [partialDeriv_apply]
  have hev : (fun t ↦ f (Function.update s i₁ t)) =ᶠ[𝓝 (s i₁)] fun _ ↦ φ (s i₂) (s i₃) :=
    (eventually_update_mem_positiveSimplex hs i₁).mono fun t ht ↦ by
      dsimp only
      rw [hφ _ ht, Function.update_of_ne h12.symm, Function.update_of_ne h13.symm]
  rw [hev.deriv_eq, deriv_const]

/-- For any function `g` whose mixed second partial derivative `partialDeriv i₂ (partialDeriv i₃ g)`
depends only on `s i₂, s i₃` on `positiveSimplex I`, differentiating again in `i₁ ∉ {i₂, i₃}`
gives `0` on `positiveSimplex I`. -/
theorem partialDeriv3_eq_zero_of_depends_two {I : ℕ} {g : (Fin I → ℝ) → ℝ}
    {i₁ i₂ i₃ : Fin I} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃)
    (hdep : ∃ φ : ℝ → ℝ → ℝ,
      ∀ s ∈ positiveSimplex I, partialDeriv i₂ (partialDeriv i₃ g) s = φ (s i₂) (s i₃))
    {s : Fin I → ℝ} (hs : s ∈ positiveSimplex I) :
    partialDeriv i₁ (partialDeriv i₂ (partialDeriv i₃ g)) s = 0 :=
  partialDeriv_eq_zero_of_depends_two h12 h13 hdep hs

/-- Third-order mixed partial derivatives (`\eqref{E:d...dg}`) of `fbmVarKernel H a` vanish
identically on `positiveSimplex I` for `i₁ < i₂ < i₃`. -/
theorem partialDeriv3_fbmVarKernel_eq_zero {I : ℕ} (H : ℝ) (a : Fin I → ℝ)
    {s : Fin I → ℝ} (hs : s ∈ positiveSimplex I) {i₁ i₂ i₃ : Fin I}
    (h12 : i₁ < i₂) (h23 : i₂ < i₃) :
    partialDeriv i₁ (partialDeriv i₂ (partialDeriv i₃ (fbmVarKernel H a))) s = 0 :=
  partialDeriv3_eq_zero_of_depends_two h12.ne (h12.trans h23).ne
    ⟨fun x y ↦ 2 * H * (1 - 2 * H) * a i₂ * a i₃ * (y - x) ^ (2 * H - 2),
      fun _ hx ↦ partialDeriv2_fbmVarKernel_eq H a hx h23⟩
    hs

end ExactDerivatives

/-! ### 4. Derivative Bounds for `0 < H < 1 / 2` and `H = 1 / 2` -/

section DerivativeBounds

private lemma abs_twoH_sum_rpow_le {I : ℕ} {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (a : Fin I → ℝ) (i : Fin I) (S : Finset (Fin I)) (g : Fin I → ℝ) (m : ℝ) (hm : 0 < m)
    (hgap : ∀ j ∈ S, m ≤ g j) :
    |2 * H * ∑ j ∈ S, a i * a j * (g j) ^ (2 * H - 1)| ≤
      maxAbsCoeff a ^ 2 * (I : ℝ) * m ^ (2 * H - 1) := by
  have hsum_le : |∑ j ∈ S, a i * a j * (g j) ^ (2 * H - 1)| ≤
      (S.card : ℝ) * maxAbsCoeff a ^ 2 * m ^ (2 * H - 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ S, |a i * a j * (g j) ^ (2 * H - 1)|
        ≤ ∑ _j ∈ S, maxAbsCoeff a ^ 2 * m ^ (2 * H - 1) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hgj : 0 < g j := lt_of_lt_of_le hm (hgap j hj)
          have hrpow : (g j) ^ (2 * H - 1) ≤ m ^ (2 * H - 1) :=
            Real.rpow_le_rpow_of_nonpos hm (hgap j hj) (by linarith)
          have hcoeff : |a i| * |a j| ≤ maxAbsCoeff a ^ 2 := by
            rw [sq]
            exact mul_le_mul (abs_le_maxAbsCoeff a i) (abs_le_maxAbsCoeff a j)
              (abs_nonneg _) (maxAbsCoeff_nonneg a)
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hgj.le _)]
          exact mul_le_mul hcoeff hrpow (Real.rpow_nonneg hgj.le _) (sq_nonneg _)
      _ = (S.card : ℝ) * maxAbsCoeff a ^ 2 * m ^ (2 * H - 1) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hcard_le : (S.card : ℝ) ≤ (I : ℝ) := by
    exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin I)
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * H)]
  calc (2 * H) * |∑ j ∈ S, a i * a j * (g j) ^ (2 * H - 1)|
      ≤ 1 * ((S.card : ℝ) * maxAbsCoeff a ^ 2 * m ^ (2 * H - 1)) :=
        mul_le_mul (by linarith) hsum_le (abs_nonneg _) zero_le_one
    _ ≤ maxAbsCoeff a ^ 2 * (I : ℝ) * m ^ (2 * H - 1) := by
        rw [one_mul, mul_comm (S.card : ℝ) (maxAbsCoeff a ^ 2)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcard_le (sq_nonneg _)) (Real.rpow_nonneg hm.le _)

/-- Raw first-derivative bound valid for arbitrary `a : Fin I → ℝ` and `0 < H < 1 / 2`. -/
theorem abs_partialDeriv_fbmVarKernel_le {I : ℕ} {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (a : Fin I → ℝ) {s : Fin I → ℝ} (hs : s ∈ positiveSimplex I) (i : Fin I) :
    |partialDeriv i (fbmVarKernel H a) s| ≤
      maxAbsCoeff a * |∑ r, a r| * (s i) ^ (2 * H - 1) +
        maxAbsCoeff a ^ 2 * (I : ℝ) *
          ((if hi : 0 < i.1 then (s i - s ⟨i.1 - 1, by omega⟩) ^ (2 * H - 1) else 0) +
           (if hi : i.1 + 1 < I then (s ⟨i.1 + 1, hi⟩ - s i) ^ (2 * H - 1) else 0)) := by
  rw [partialDeriv_fbmVarKernel_general H a hs i]
  have hterm0 : |-2 * H * a i * (∑ r, a r) * (s i) ^ (2 * H - 1)| ≤
      maxAbsCoeff a * |∑ r, a r| * (s i) ^ (2 * H - 1) := by
    have hsi_nonneg : 0 ≤ (s i) ^ (2 * H - 1) := Real.rpow_nonneg (hs.1 i).le _
    rw [show -2 * H * a i * (∑ r, a r) * (s i) ^ (2 * H - 1) =
        (-(2 * H)) * (a i * (∑ r, a r) * (s i) ^ (2 * H - 1)) by ring,
      abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ 2 * H), abs_mul, abs_mul,
      abs_of_nonneg hsi_nonneg]
    calc (2 * H) * (|a i| * |∑ r, a r| * (s i) ^ (2 * H - 1))
        ≤ 1 * (maxAbsCoeff a * |∑ r, a r| * (s i) ^ (2 * H - 1)) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (abs_le_maxAbsCoeff a i) (abs_nonneg _)) hsi_nonneg)
            (by positivity) zero_le_one
      _ = maxAbsCoeff a * |∑ r, a r| * (s i) ^ (2 * H - 1) := one_mul _
  have hleft : |2 * H * (∑ j ∈ Finset.Iio i, a i * a j * (s i - s j) ^ (2 * H - 1))| ≤
      maxAbsCoeff a ^ 2 * (I : ℝ) *
        (if hi : 0 < i.1 then (s i - s ⟨i.1 - 1, by omega⟩) ^ (2 * H - 1) else 0) := by
    by_cases hi : 0 < i.1
    · simp only [hi, ↓reduceDIte]
      exact abs_twoH_sum_rpow_le hH0 hH1 a i (Finset.Iio i) (fun j ↦ s i - s j)
        (s i - s ⟨i.1 - 1, by omega⟩) (positiveSimplex_sub_pos hs (Fin.mk_lt_mk.mpr (by omega)))
        fun j hj ↦ sub_le_sub_left
          (hs.2.monotone (Fin.mk_le_mk.mpr (by have := Finset.mem_Iio.mp hj; omega))) _
    · have hempty : Finset.Iio i = ∅ := by
        ext j; simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false, Fin.lt_def]; omega
      simp [hi, hempty]
  have hright : |2 * H * (∑ j ∈ Finset.Ioi i, a i * a j * (s j - s i) ^ (2 * H - 1))| ≤
      maxAbsCoeff a ^ 2 * (I : ℝ) *
        (if hi : i.1 + 1 < I then (s ⟨i.1 + 1, hi⟩ - s i) ^ (2 * H - 1) else 0) := by
    by_cases hi : i.1 + 1 < I
    · simp only [hi, ↓reduceDIte]
      exact abs_twoH_sum_rpow_le hH0 hH1 a i (Finset.Ioi i) (fun j ↦ s j - s i)
        (s ⟨i.1 + 1, hi⟩ - s i) (positiveSimplex_sub_pos hs (Fin.mk_lt_mk.mpr (by omega)))
        fun j hj ↦ sub_le_sub_right
          (hs.2.monotone (Fin.mk_le_mk.mpr (by have := Finset.mem_Ioi.mp hj; omega))) _
    · have hempty : Finset.Ioi i = ∅ := by
        ext j; simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, Fin.lt_def]; omega
      simp [hi, hempty]
  calc |-2 * H * a i * (∑ r, a r) * (s i) ^ (2 * H - 1) +
          2 * H * (∑ j ∈ Finset.Iio i, a i * a j * (s i - s j) ^ (2 * H - 1)) -
          2 * H * (∑ j ∈ Finset.Ioi i, a i * a j * (s j - s i) ^ (2 * H - 1))|
      ≤ |-2 * H * a i * (∑ r, a r) * (s i) ^ (2 * H - 1)| +
          |2 * H * (∑ j ∈ Finset.Iio i, a i * a j * (s i - s j) ^ (2 * H - 1))| +
          |2 * H * (∑ j ∈ Finset.Ioi i, a i * a j * (s j - s i) ^ (2 * H - 1))| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ maxAbsCoeff a * |∑ r, a r| * (s i) ^ (2 * H - 1) +
          maxAbsCoeff a ^ 2 * (I : ℝ) *
            ((if hi : 0 < i.1 then (s i - s ⟨i.1 - 1, by omega⟩) ^ (2 * H - 1) else 0) +
             (if hi : i.1 + 1 < I then (s ⟨i.1 + 1, hi⟩ - s i) ^ (2 * H - 1) else 0)) := by
        linarith

/-- Zero-sum first-derivative bound (`\eqref{dg}`) for `0 < H < 1 / 2` and `∑ i, a i = 0`. -/
theorem abs_partialDeriv_fbmVarKernel_le_of_sum_zero {I : ℕ} {H : ℝ} (hH0 : 0 < H)
    (hH1 : H < 1 / 2) {a : Fin I → ℝ} (ha : ∑ i, a i = 0)
    {s : Fin I → ℝ} (hs : s ∈ positiveSimplex I) (i : Fin I) :
    |partialDeriv i (fbmVarKernel H a) s| ≤
      maxAbsCoeff a ^ 2 * (I : ℝ) *
        ((if hi : 0 < i.1 then (s i - s ⟨i.1 - 1, by omega⟩) ^ (2 * H - 1) else 0) +
         (if hi : i.1 + 1 < I then (s ⟨i.1 + 1, hi⟩ - s i) ^ (2 * H - 1) else 0)) := by
  simpa [ha] using abs_partialDeriv_fbmVarKernel_le hH0 hH1 a hs i

/-- Repaired general first-derivative bound for `0 < H < 1 / 2` with `|∑ r, a r| ≤ 1` and
`maxAbsCoeff a ≤ 3` (accounting for the boundary term when `i = 0` and `∑ r, a r ≠ 0`). -/
theorem abs_partialDeriv_fbmVarKernel_le_general {I : ℕ} {H : ℝ} (hH0 : 0 < H)
    (hH1 : H < 1 / 2) {a : Fin I → ℝ} (hsum : |∑ r, a r| ≤ 1) (hmax : maxAbsCoeff a ≤ 3)
    {s : Fin I → ℝ} (hs : s ∈ positiveSimplex I) (i : Fin I) :
    |partialDeriv i (fbmVarKernel H a) s| ≤
      12 * (I : ℝ) *
        ((if hi : 0 < i.1 then (s i - s ⟨i.1 - 1, by omega⟩) ^ (2 * H - 1) else 0) +
         (if hi : i.1 + 1 < I then (s ⟨i.1 + 1, hi⟩ - s i) ^ (2 * H - 1) else 0)) +
        (if i.1 = 0 then 3 * |∑ r, a r| * (s i) ^ (2 * H - 1) else 0) := by
  have hraw := abs_partialDeriv_fbmVarKernel_le hH0 hH1 a hs i
  have hM : 0 ≤ maxAbsCoeff a := maxAbsCoeff_nonneg a
  have hMsq : maxAbsCoeff a ^ 2 ≤ 9 := by nlinarith
  have hI_ge : (1 : ℝ) ≤ (I : ℝ) := by exact_mod_cast Fin.pos i
  set adj : ℝ :=
    (if hi : 0 < i.1 then (s i - s ⟨i.1 - 1, by omega⟩) ^ (2 * H - 1) else 0) +
    (if hi : i.1 + 1 < I then (s ⟨i.1 + 1, hi⟩ - s i) ^ (2 * H - 1) else 0)
  have hadj_nonneg : 0 ≤ adj := by
    refine add_nonneg ?_ ?_ <;> split_ifs <;>
      [exact Real.rpow_nonneg (positiveSimplex_sub_pos hs (Fin.mk_lt_mk.mpr (by omega))).le _;
        exact le_rfl;
        exact Real.rpow_nonneg (positiveSimplex_sub_pos hs (Fin.mk_lt_mk.mpr (by omega))).le _;
        exact le_rfl]
  have h9 : maxAbsCoeff a ^ 2 * (I : ℝ) * adj ≤ 9 * (I : ℝ) * adj :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMsq (by positivity)) hadj_nonneg
  by_cases hi0 : i.1 = 0
  · have h0 : maxAbsCoeff a * |∑ r, a r| * (s i) ^ (2 * H - 1) ≤
        3 * |∑ r, a r| * (s i) ^ (2 * H - 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmax (abs_nonneg _))
        (Real.rpow_nonneg (hs.1 i).le _)
    have h12 : 9 * (I : ℝ) * adj ≤ 12 * (I : ℝ) * adj :=
      mul_le_mul_of_nonneg_right (by linarith) hadj_nonneg
    simp only [hi0, ↓reduceIte]
    change |partialDeriv i (fbmVarKernel H a) s| ≤ _ at hraw ⊢
    linarith
  · have hipos : 0 < i.1 := Nat.pos_of_ne_zero hi0
    have hgap_pos : 0 < s i - s ⟨i.1 - 1, by omega⟩ :=
      positiveSimplex_sub_pos hs (Fin.mk_lt_mk.mpr (by omega))
    have hpow_le : (s i) ^ (2 * H - 1) ≤ (s i - s ⟨i.1 - 1, by omega⟩) ^ (2 * H - 1) :=
      Real.rpow_le_rpow_of_nonpos hgap_pos (by linarith [hs.1 ⟨i.1 - 1, by omega⟩]) (by linarith)
    have hle_adj : (s i) ^ (2 * H - 1) ≤ adj := by
      dsimp only [adj]; simp only [hipos, ↓reduceDIte]
      have hr : 0 ≤ if hi : i.1 + 1 < I then (s ⟨i.1 + 1, hi⟩ - s i) ^ (2 * H - 1) else 0 := by
        split_ifs
        · exact Real.rpow_nonneg (positiveSimplex_sub_pos hs (Fin.mk_lt_mk.mpr (by omega))).le _
        · exact le_rfl
      linarith
    have h1 : maxAbsCoeff a * |∑ r, a r| ≤ 3 * (I : ℝ) := by
      calc maxAbsCoeff a * |∑ r, a r| ≤ 3 * 1 := mul_le_mul hmax hsum (abs_nonneg _) zero_le_three
        _ ≤ 3 * (I : ℝ) := by linarith
    have hextra : maxAbsCoeff a * |∑ r, a r| * (s i) ^ (2 * H - 1) ≤ 3 * (I : ℝ) * adj :=
      mul_le_mul h1 hle_adj (Real.rpow_nonneg (hs.1 i).le _) (by positivity)
    simp only [hi0, ↓reduceIte, add_zero]
    change |partialDeriv i (fbmVarKernel H a) s| ≤ _ at hraw ⊢
    linarith

/-- Second-derivative bound (`\eqref{ddg}`) for `0 < H < 1 / 2` and `i < j`. -/
theorem abs_partialDeriv2_fbmVarKernel_le {I : ℕ} {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (a : Fin I → ℝ) {s : Fin I → ℝ} (hs : s ∈ positiveSimplex I) {i j : Fin I} (hij : i < j) :
    |partialDeriv i (partialDeriv j (fbmVarKernel H a)) s| ≤
      maxAbsCoeff a ^ 2 * (s j - s i) ^ (2 * H - 2) := by
  rw [partialDeriv2_fbmVarKernel_eq H a hs hij]
  have hc_nonneg : 0 ≤ 2 * H * (1 - 2 * H) := mul_nonneg (by linarith) (by linarith)
  have hc_le : 2 * H * (1 - 2 * H) ≤ 1 := by
    simpa using mul_le_mul (by linarith : 2 * H ≤ 1) (by linarith : 1 - 2 * H ≤ 1)
      (by linarith : 0 ≤ 1 - 2 * H) zero_le_one
  have hpow_nonneg : 0 ≤ (s j - s i) ^ (2 * H - 2) :=
    Real.rpow_nonneg (positiveSimplex_sub_pos hs hij).le _
  rw [show 2 * H * (1 - 2 * H) * a i * a j * (s j - s i) ^ (2 * H - 2) =
      (2 * H * (1 - 2 * H)) * (a i * a j) * (s j - s i) ^ (2 * H - 2) by ring,
    abs_mul, abs_mul, abs_of_nonneg hc_nonneg, abs_of_nonneg hpow_nonneg, abs_mul]
  calc 2 * H * (1 - 2 * H) * (|a i| * |a j|) * (s j - s i) ^ (2 * H - 2)
      ≤ 1 * (maxAbsCoeff a ^ 2) * (s j - s i) ^ (2 * H - 2) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul hc_le ?_ (by positivity) zero_le_one)
          hpow_nonneg
        rw [sq]
        exact mul_le_mul (abs_le_maxAbsCoeff a i) (abs_le_maxAbsCoeff a j) (abs_nonneg _)
          (maxAbsCoeff_nonneg a)
    _ = maxAbsCoeff a ^ 2 * (s j - s i) ^ (2 * H - 2) := by ring

/-- Exact constant first partial derivative at `H = 1 / 2` on `positiveSimplex I`. -/
theorem partialDeriv_fbmVarKernel_half_eq {I : ℕ} (a : Fin I → ℝ)
    {s : Fin I → ℝ} (hs : s ∈ positiveSimplex I) (i : Fin I) :
    partialDeriv i (fbmVarKernel (1 / 2) a) s =
      -a i * (∑ r, a r) + (∑ j ∈ Finset.Iio i, a i * a j) -
        (∑ j ∈ Finset.Ioi i, a i * a j) := by
  rw [partialDeriv_fbmVarKernel_general (1 / 2) a hs i]
  norm_num [Real.rpow_zero]

/-- General bound on `|partialDeriv i (fbmVarKernel (1 / 2) a) s|` for `s ∈ positiveSimplex I`. -/
theorem abs_partialDeriv_fbmVarKernel_half_le {I : ℕ} (a : Fin I → ℝ)
    {s : Fin I → ℝ} (hs : s ∈ positiveSimplex I) (i : Fin I) :
    |partialDeriv i (fbmVarKernel (1 / 2) a) s| ≤
      maxAbsCoeff a ^ 2 * (I : ℝ) + maxAbsCoeff a * |∑ r, a r| := by
  rw [partialDeriv_fbmVarKernel_half_eq a hs i]
  have hM : 0 ≤ maxAbsCoeff a := maxAbsCoeff_nonneg a
  have hprod_le : ∀ j : Fin I, |a i * a j| ≤ maxAbsCoeff a ^ 2 := fun j ↦ by
    rw [abs_mul, sq]
    exact mul_le_mul (abs_le_maxAbsCoeff a i) (abs_le_maxAbsCoeff a j) (abs_nonneg _) hM
  have h1 : |-a i * (∑ r, a r)| ≤ maxAbsCoeff a * |∑ r, a r| := by
    rw [neg_mul, abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le_maxAbsCoeff a i) (abs_nonneg _)
  have hsum_le : ∀ S : Finset (Fin I),
      |∑ j ∈ S, a i * a j| ≤ (S.card : ℝ) * maxAbsCoeff a ^ 2 := fun S ↦
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun j _ ↦ hprod_le j).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hdisj : Disjoint (Finset.Iio i) (Finset.Ioi i) :=
    Finset.disjoint_left.mpr fun _ hj1 hj2 ↦
      lt_asymm (Finset.mem_Iio.mp hj1) (Finset.mem_Ioi.mp hj2)
  have hcardR : ((Finset.Iio i).card : ℝ) + ((Finset.Ioi i).card : ℝ) ≤ (I : ℝ) := by
    exact_mod_cast (Finset.card_union_of_disjoint hdisj).symm.le.trans
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin I))
  calc |-a i * (∑ r, a r) + (∑ j ∈ Finset.Iio i, a i * a j) - (∑ j ∈ Finset.Ioi i, a i * a j)|
      ≤ |-a i * (∑ r, a r)| + |∑ j ∈ Finset.Iio i, a i * a j| +
          |∑ j ∈ Finset.Ioi i, a i * a j| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ maxAbsCoeff a * |∑ r, a r| + ((Finset.Iio i).card : ℝ) * maxAbsCoeff a ^ 2 +
          ((Finset.Ioi i).card : ℝ) * maxAbsCoeff a ^ 2 :=
        add_le_add (add_le_add h1 (hsum_le _)) (hsum_le _)
    _ = (((Finset.Iio i).card : ℝ) + ((Finset.Ioi i).card : ℝ)) * maxAbsCoeff a ^ 2 +
          maxAbsCoeff a * |∑ r, a r| := by ring
    _ ≤ (I : ℝ) * maxAbsCoeff a ^ 2 + maxAbsCoeff a * |∑ r, a r| :=
        add_le_add (mul_le_mul_of_nonneg_right hcardR (sq_nonneg _)) le_rfl
    _ = maxAbsCoeff a ^ 2 * (I : ℝ) + maxAbsCoeff a * |∑ r, a r| := by ring

/-- Concrete `12 * I` bound at `H = 1 / 2` when `maxAbsCoeff a ≤ 3` and `|∑ r, a r| ≤ 1`. -/
theorem abs_partialDeriv_fbmVarKernel_half_le_twelve {I : ℕ} {a : Fin I → ℝ}
    (hsum : |∑ r, a r| ≤ 1) (hmax : maxAbsCoeff a ≤ 3)
    {s : Fin I → ℝ} (hs : s ∈ positiveSimplex I) (i : Fin I) :
    |partialDeriv i (fbmVarKernel (1 / 2) a) s| ≤ 12 * (I : ℝ) := by
  have hM : 0 ≤ maxAbsCoeff a := maxAbsCoeff_nonneg a
  have hMsq : maxAbsCoeff a ^ 2 ≤ 9 := by nlinarith
  have hI_ge : (1 : ℝ) ≤ (I : ℝ) := by exact_mod_cast Fin.pos i
  have hbase := abs_partialDeriv_fbmVarKernel_half_le a hs i
  have h1 : maxAbsCoeff a ^ 2 * (I : ℝ) ≤ 9 * (I : ℝ) :=
    mul_le_mul_of_nonneg_right hMsq (by positivity)
  have h2 : maxAbsCoeff a * |∑ r, a r| ≤ 3 := by nlinarith [abs_nonneg (∑ r, a r)]
  linarith

/-- At `H = 1 / 2`, every second partial derivative of `fbmVarKernel (1 / 2) a` on
`positiveSimplex I` vanishes identically (even for `i = j`). -/
theorem partialDeriv2_fbmVarKernel_half_eq_zero {I : ℕ} (a : Fin I → ℝ)
    {s : Fin I → ℝ} (hs : s ∈ positiveSimplex I) (i j : Fin I) :
    partialDeriv i (partialDeriv j (fbmVarKernel (1 / 2) a)) s = 0 := by
  rw [partialDeriv_congr_positiveSimplex (fun x hx ↦ partialDeriv_fbmVarKernel_half_eq a hx j)
    hs i]
  rw [partialDeriv_apply, deriv_const]

end DerivativeBounds

/-! ### 5. Counterexample Witnesses (`Φ_0^-` Sum and `\eqref{E:dg}`) -/

section CounterexampleWitnesses

/-- At `q = 2`, `ε = ![1, -1, 1, -1]`, `σ = ![.phiMinus, .deriv]`, `ε ∈ rademacherZeroSum 2`
yet `∑ i, (applySigmaSigns σ ε i).getD 0 = -1 ≠ 0` (refuting `fourier-dim-4.tex:896-897`). -/
theorem sum_zero_not_preserved_by_phiMinus_zero :
    let ε : Fin 4 → ℤ := ![1, -1, 1, -1]
    let σ : SigmaChoice 2 := ![.phiMinus, .deriv]
    ε ∈ rademacherZeroSum 2 ∧
      ∑ i : Fin 4, (applySigmaSigns σ ε i).getD 0 = -1 ∧
      ∑ i : Fin 4, (applySigmaSigns σ ε i).getD 0 ≠ 0 := by
  intro ε σ
  have hsum : ∑ i : Fin 4, (applySigmaSigns σ ε i).getD 0 = -1 := by
    have hs := applySigmaSigns_sum_eq σ ε
    have hε : ∑ i : Fin 4, ε i = 0 := by decide
    have hσ0 : σ 0 = .phiMinus := rfl
    have hε0 : ε 0 = 1 := rfl
    simpa [hε, hσ0, hε0] using hs
  refine ⟨?_, hsum, by rw [hsum]; decide⟩
  rw [mem_rademacherZeroSum_iff]
  exact ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩

/-- At `a = ![-1, 1, -1]` (from `applySigmaSigns ![.phiMinus, .deriv] ![1, -1, 1, -1]`),
`H = 1 / 2`, and `s = ![1, 2, 3]`, `partialDeriv 1 (fbmVarKernel (1 / 2) a) s = 1`, whereas the
literal `\eqref{E:dg}` formula without the `-2 H a_i (∑ a_r) s_i^{2H-1}` term gives `0 ≠ 1`. -/
theorem partialDeriv_fbmVarKernel_literal_false_of_phiMinus :
    let a : Fin 3 → ℝ := ![-1, 1, -1]
    let s : Fin 3 → ℝ := ![1, 2, 3]
    let H : ℝ := 1 / 2
    s ∈ positiveSimplex 3 ∧
      partialDeriv 1 (fbmVarKernel H a) s = 1 ∧
      (2 * H * (∑ j ∈ Finset.Iio (1 : Fin 3), a 1 * a j * (s 1 - s j) ^ (2 * H - 1)) -
        2 * H *
          (∑ j ∈ Finset.Ioi (1 : Fin 3), a 1 * a j * (s j - s 1) ^ (2 * H - 1))) = 0 ∧
      partialDeriv 1 (fbmVarKernel H a) s ≠
        2 * H * (∑ j ∈ Finset.Iio (1 : Fin 3), a 1 * a j * (s 1 - s j) ^ (2 * H - 1)) -
          2 * H * (∑ j ∈ Finset.Ioi (1 : Fin 3), a 1 * a j * (s j - s 1) ^ (2 * H - 1)) := by
  intro a s H
  have hs : s ∈ positiveSimplex 3 := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> norm_num [s]
    · fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [s]
  have hIio : Finset.Iio (1 : Fin 3) = {0} := by decide
  have hIoi : Finset.Ioi (1 : Fin 3) = {2} := by decide
  have hderiv : partialDeriv 1 (fbmVarKernel H a) s = 1 := by
    rw [partialDeriv_fbmVarKernel_half_eq a hs 1, hIio, hIoi]
    simp only [Finset.sum_singleton, Fin.sum_univ_three]
    norm_num [a]
  have hlit :
      2 * H * (∑ j ∈ Finset.Iio (1 : Fin 3), a 1 * a j * (s 1 - s j) ^ (2 * H - 1)) -
        2 * H * (∑ j ∈ Finset.Ioi (1 : Fin 3), a 1 * a j * (s j - s 1) ^ (2 * H - 1)) = 0 := by
    rw [hIio, hIoi]
    simp only [Finset.sum_singleton]
    have hexp : 2 * H - 1 = 0 := by norm_num [H]
    rw [hexp, Real.rpow_zero, Real.rpow_zero]
    norm_num [H, a]
  exact ⟨hs, hderiv, hlit, by rw [hderiv, hlit]; norm_num⟩

end CounterexampleWitnesses

end Papers.arxiv_2510_09818
