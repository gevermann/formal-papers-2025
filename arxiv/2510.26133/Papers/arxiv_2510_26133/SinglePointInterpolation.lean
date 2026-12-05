/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanhao Yan, Li He, "Polynomial
   Approximation in Higher-Order Weighted Dirichlet Spaces", arXiv:2510.26133,
   https://arxiv.org/abs/2510.26133. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.WeightedDirichlet.DiracApplications

/-!
# Single-Point Dirac Approximation and Closed-Form Boundary Interpolation

Formalizes the first half of Section 4 of Yuanhao Yan and Li He, *Polynomial Approximation in
Higher-Order Weighted Dirichlet Spaces* (`arXiv:2510.26133`), establishing norm convergence of
triangularly weighted Taylor modifications in $\mathcal{H}_{\sigma, m-1}$ and
$\widehat{\mathcal{H}}_{\lambda, m}$, and the repaired closed-form single-point
boundary-interpolating polynomial together with a counterexample to the raw upper-limit typo in the
source statement under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.26133».DiracWeightArray`,
  `Papers.«arxiv-2510.26133».diracModifiedQuotientPoly`,
  `Papers.«arxiv-2510.26133».weightedDirichletIntegral_unitCircleMeasure_modified_tendsto_zero`,
  `Papers.«arxiv-2510.26133».tendsto_weightedDirichletIntegral_dirac_of_weightArray`,
  `Papers.«arxiv-2510.26133».exists_tendsto_weightedDirichletIntegral_dirac`:
  triangular weight arrays at index $m$ and convergence in $\mathcal{H}_{\sigma, m-1}$ and
  $\widehat{\mathcal{H}}_{\lambda, m}$.
* `Papers.«arxiv-2510.26133».singlePointInterpPoly`,
  `Papers.«arxiv-2510.26133».singlePointQuotientInterpPoly`,
  `Papers.«arxiv-2510.26133».tendsto_weightedDirichletIntegral_dirac_singlePointInterpPoly`,
  `Papers.«arxiv-2510.26133».rawSinglePointInterpPoly`,
  `Papers.«arxiv-2510.26133».rawSinglePointInterpPoly_counterexample`:
  closed-form single-point boundary-interpolating polynomials and concrete counterexample to the
  unshifted upper summation limit $n + m$ in the source corollary statement.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2510_26133

/-! ### Private Polynomial, Taylor Coefficient, and Multiplier Helpers -/

section Helpers

private lemma differentiableOn_sum_range (N : ℕ) (d : ℕ → ℂ) (s : Set ℂ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∑ j ∈ Finset.range N, d j * z ^ j) s :=
  DifferentiableOn.fun_sum fun _ _ ↦ (differentiableOn_const _).mul (differentiableOn_pow _)

private lemma differentiableOn_sum_Icc (a b : ℕ) (d : ℕ → ℂ) (s : Set ℂ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∑ j ∈ Finset.Icc a b, d j * z ^ j) s :=
  DifferentiableOn.fun_sum fun _ _ ↦ (differentiableOn_const _).mul (differentiableOn_pow _)

private lemma diskTaylorCoeff_finset_mul_pow (s : Finset ℕ) (d : ℕ → ℂ) (k : ℕ) :
    diskTaylorCoeff (fun z : ℂ ↦ ∑ j ∈ s, d j * z ^ j) k = if k ∈ s then d k else 0 := by
  rw [show (fun z : ℂ ↦ ∑ j ∈ s, d j * z ^ j) = ∑ j ∈ s, fun z : ℂ ↦ d j * z ^ j by ext z; simp,
    diskTaylorCoeff_finset_sum s (f := fun j z ↦ d j * z ^ j)
      fun _ _ ↦ (differentiableOn_const _).mul (differentiableOn_pow _)]
  have hterm : ∀ j : ℕ, diskTaylorCoeff (fun z : ℂ ↦ d j * z ^ j) k =
      if j = k then d k else 0 := fun j ↦ by
    change diskTaylorCoeff (d j • fun z : ℂ ↦ z ^ j) k = _
    rw [diskTaylorCoeff_smul, diskTaylorCoeff_pow]; by_cases hjk : j = k <;> simp [hjk, Ne.symm]
  simp_rw [hterm, Finset.sum_ite_eq']

private lemma diskTaylorCoeff_finset_range_mul_pow (N : ℕ) (d : ℕ → ℂ) (k : ℕ) :
    diskTaylorCoeff (fun z : ℂ ↦ ∑ j ∈ Finset.range N, d j * z ^ j) k =
      if k < N then d k else 0 := by
  rw [diskTaylorCoeff_finset_mul_pow]; simp only [Finset.mem_range]

private lemma diskTaylorCoeff_finset_Icc_mul_pow (a b : ℕ) (d : ℕ → ℂ) (k : ℕ) :
    diskTaylorCoeff (fun z : ℂ ↦ ∑ j ∈ Finset.Icc a b, d j * z ^ j) k =
      if a ≤ k ∧ k ≤ b then d k else 0 := by
  rw [diskTaylorCoeff_finset_mul_pow]; simp only [Finset.mem_Icc]

private lemma eWeightedDirichletIntegral_unitCircleMeasure_sum_range_ne_top (m' N : ℕ)
    (d : ℕ → ℂ) :
    eWeightedDirichletIntegral unitCircleMeasure m'
      (fun z : ℂ ↦ ∑ j ∈ Finset.range N, d j * z ^ j) ≠ ⊤ := by
  rw [eWeightedDirichletIntegral_unitCircleMeasure_ne_top_iff m' (differentiableOn_sum_range N d _)]
  refine summable_of_ne_finset_zero (s := Finset.range (N - m')) fun k hk ↦ ?_
  rw [diskTaylorCoeff_finset_range_mul_pow,
    ite_eq_right_iff.mpr fun h ↦ by simp [Finset.mem_range] at hk; omega, norm_zero, sq,
    mul_zero, mul_zero]

private lemma eWeightedDirichletIntegral_unitCircleMeasure_sum_Icc_ne_top (m' a b : ℕ)
    (d : ℕ → ℂ) :
    eWeightedDirichletIntegral unitCircleMeasure m'
      (fun z : ℂ ↦ ∑ j ∈ Finset.Icc a b, d j * z ^ j) ≠ ⊤ := by
  have heq : (fun z : ℂ ↦ ∑ j ∈ Finset.Icc a b, d j * z ^ j) =
      fun z : ℂ ↦ ∑ j ∈ Finset.range (b + 1), (if a ≤ j then d j else 0) * z ^ j := by
    ext z; simp_rw [ite_mul, zero_mul]; rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
  rw [heq]; exact eWeightedDirichletIntegral_unitCircleMeasure_sum_range_ne_top m' (b + 1) _

lemma eWeightedDirichletIntegral_dirac_sum_range_ne_top {m : ℕ} (hm : 1 ≤ m)
    (ζ : ℂ) (N : ℕ) (d : ℕ → ℂ) :
    eWeightedDirichletIntegral (Measure.dirac ζ) m
      (fun z : ℂ ↦ ∑ j ∈ Finset.range N, d j * z ^ j) ≠ ⊤ := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    rw [show (fun _ : ℂ ↦ (0 : ℂ)) = (0 : ℂ → ℂ) from rfl,
      WeightedDirichletSpace.eWeightedDirichletIntegral_zero_fun]
    exact ENNReal.zero_ne_top
  | succ N ih =>
    have hterm : eWeightedDirichletIntegral (Measure.dirac ζ) m (fun z : ℂ ↦ d N * z ^ N) ≠ ⊤ := by
      change eWeightedDirichletIntegral (Measure.dirac ζ) m (d N • fun z : ℂ ↦ z ^ N) ≠ ⊤
      rw [WeightedDirichletSpace.eWeightedDirichletIntegral_smul_fun,
        eWeightedDirichletIntegral_pow (Measure.dirac ζ) hm]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top)
    rw [show (fun z : ℂ ↦ ∑ j ∈ Finset.range (N + 1), d j * z ^ j) =
        (fun z : ℂ ↦ ∑ j ∈ Finset.range N, d j * z ^ j) + (fun z : ℂ ↦ d N * z ^ N) by
      ext z; rw [Finset.sum_range_succ]; rfl]
    exact WeightedDirichletSpace.eWeightedDirichletIntegral_add_ne_top
      (differentiableOn_sum_range N d _) ((differentiableOn_const _).mul (differentiableOn_pow N))
      ih hterm

lemma localDouglasLimit_sum_range (ζ : ℂ) (N : ℕ) (d : ℕ → ℂ) :
    localDouglasLimit ζ (fun z : ℂ ↦ ∑ j ∈ Finset.range N, d j * z ^ j) =
      ∑ j ∈ Finset.range N, d j * ζ ^ j := by
  refine localDouglasLimit_eq_of_tendsto ?_
  have hcont : Continuous (fun r : ℝ ↦ ∑ j ∈ Finset.range N, d j * ((r : ℂ) * ζ) ^ j) := by fun_prop
  simpa using (hcont.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds

private lemma norm_sub_sq_le_two_mul (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_sub_le a b
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b, norm_nonneg (a - b)]

private lemma choose_add_succ_le_mul (m' r : ℕ) :
    Nat.choose (r + 1 + m') m' ≤ (m' + 1) * Nat.choose (r + m') m' := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m' (r + 1))
  have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m' r)
  rw [Nat.add_sub_cancel] at h1 h2
  have hfac : Nat.choose (r + 1 + m') m' * (r + 1) * (m'.factorial * r.factorial) =
      (r + 1 + m') * Nat.choose (r + m') m' * (m'.factorial * r.factorial) := by
    calc Nat.choose (r + 1 + m') m' * (r + 1) * (m'.factorial * r.factorial)
        = (Nat.choose (r + 1 + m') m' * m'.factorial * (r + 1).factorial) := by
          rw [Nat.factorial_succ]; ring
      _ = (r + 1 + m') * (r + m').factorial := by
          rw [h1, show r + 1 + m' = (r + m') + 1 by omega, Nat.factorial_succ]
      _ = (r + 1 + m') * Nat.choose (r + m') m' * (m'.factorial * r.factorial) := by rw [← h2]; ring
  have hnat := Nat.mul_right_cancel (Nat.mul_pos (Nat.factorial_pos m') (Nat.factorial_pos r)) hfac
  have hle : (r + 1 + m') * Nat.choose (r + m') m' ≤
      ((m' + 1) * Nat.choose (r + m') m') * (r + 1) := by
    have : r + 1 + m' ≤ (m' + 1) * (r + 1) := by nlinarith
    calc (r + 1 + m') * Nat.choose (r + m') m'
        ≤ ((m' + 1) * (r + 1)) * Nat.choose (r + m') m' := Nat.mul_le_mul_right _ this
      _ = ((m' + 1) * Nat.choose (r + m') m') * (r + 1) := by ring
  exact Nat.le_of_mul_le_mul_right (hnat ▸ hle) (Nat.succ_pos r)

lemma weightedDirichletIntegral_unitCircleMeasure_sub_mul_le (m' : ℕ) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hufin : eWeightedDirichletIntegral unitCircleMeasure m' u ≠ ⊤)
    (hvan : ∀ k < m', diskTaylorCoeff u k = 0) :
    eWeightedDirichletIntegral unitCircleMeasure m' (fun z : ℂ ↦ (z - ζ) * u z) ≠ ⊤ ∧
      weightedDirichletIntegral unitCircleMeasure m' (fun z : ℂ ↦ (z - ζ) * u z) ≤
        2 * ((m' : ℝ) + 2) * weightedDirichletIntegral unitCircleMeasure m' u := by
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  let w : ℂ → ℂ := fun z ↦ (z - ζ) * u z
  have hw_diff : DifferentiableOn ℂ w (ball (0 : ℂ) 1) :=
    (differentiableOn_id.sub (differentiableOn_const ζ)).mul hu
  have hrep : ∀ z ∈ ball (0 : ℂ) 1, w z = 0 + (z - ζ) * u z := fun _ _ ↦ (zero_add _).symm
  have hw0 : diskTaylorCoeff w 0 = -ζ * diskTaylorCoeff u 0 := by
    simpa using diskTaylorCoeff_zero_of_factorization hu hrep
  have hw_succ : ∀ k : ℕ,
      diskTaylorCoeff w (k + 1) = diskTaylorCoeff u k - ζ * diskTaylorCoeff u (k + 1) :=
    fun k ↦ (diskTaylorCoeff_succ_of_factorization hu hrep k).symm
  let U : ℕ → ℝ := fun j ↦ (Nat.choose (j + m') m' : ℝ) * ‖diskTaylorCoeff u (j + m')‖ ^ 2
  let W : ℕ → ℝ := fun j ↦ (Nat.choose (j + m') m' : ℝ) * ‖diskTaylorCoeff w (j + m')‖ ^ 2
  have hU_sum : Summable U :=
    (eWeightedDirichletIntegral_unitCircleMeasure_ne_top_iff m' hu).mp hufin
  have hW_dom : ∀ j : ℕ, W j ≤ 2 * ((m' : ℝ) + 1) * (if j = 0 then 0 else U (j - 1)) + 2 * U j := by
    intro j; cases m' with
    | zero =>
      simp only [U, W, add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero,
        zero_add, mul_one]
      cases j with
      | zero =>
        simp only [↓reduceIte, mul_zero, zero_add, hw0, norm_mul, norm_neg, hζ1, one_mul]
        nlinarith [sq_nonneg ‖diskTaylorCoeff u 0‖]
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, hw_succ k]
        have hsub := norm_sub_sq_le_two_mul (diskTaylorCoeff u k) (ζ * diskTaylorCoeff u (k + 1))
        rw [norm_mul, hζ1, one_mul] at hsub; linarith
    | succ p =>
      have hcoeff : diskTaylorCoeff w (j + (p + 1)) =
          diskTaylorCoeff u (j + p) - ζ * diskTaylorCoeff u (j + (p + 1)) := by
        have hs := hw_succ (j + p); rwa [show j + p + 1 = j + (p + 1) by omega] at hs
      have hsub := norm_sub_sq_le_two_mul (diskTaylorCoeff u (j + p))
        (ζ * diskTaylorCoeff u (j + (p + 1)))
      rw [norm_mul, hζ1, one_mul, ← hcoeff] at hsub
      cases j with
      | zero =>
        simp only [↓reduceIte, mul_zero, zero_add, W, U, zero_add, hvan p (by omega), norm_zero,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at hsub ⊢
        linarith [mul_le_mul_of_nonneg_left hsub
          (Nat.cast_nonneg (α := ℝ) ((p + 1).choose (p + 1)))]
      | succ r =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
        have hch : (Nat.choose (r + 1 + (p + 1)) (p + 1) : ℝ) ≤
            ((p + 1 : ℕ) + 1 : ℝ) * (Nat.choose (r + (p + 1)) (p + 1) : ℝ) := by
          rw [show r + 1 + (p + 1) = (r + 1) + (p + 1) by omega]
          exact_mod_cast choose_add_succ_le_mul (p + 1) r
        have h1 := mul_le_mul_of_nonneg_right hch (sq_nonneg ‖diskTaylorCoeff u (r + (p + 1))‖)
        have hterm1 : (Nat.choose (r + 1 + (p + 1)) (p + 1) : ℝ) *
            ‖diskTaylorCoeff u (r + 1 + p)‖ ^ 2 ≤
            (((p + 1 : ℕ) : ℝ) + 1) * ((Nat.choose (r + (p + 1)) (p + 1) : ℝ) *
              ‖diskTaylorCoeff u (r + (p + 1))‖ ^ 2) := by
          rw [show r + 1 + p = r + (p + 1) by omega]; linarith
        dsimp [W, U]
        have hmul := mul_le_mul_of_nonneg_left hsub
          (Nat.cast_nonneg (α := ℝ) ((r + 1 + (p + 1)).choose (p + 1)))
        rw [mul_add] at hmul; linarith
  have hshift_sum : Summable (fun j : ℕ ↦ if j = 0 then 0 else U (j - 1)) := by
    rw [← summable_nat_add_iff 1]; simpa using hU_sum
  have hdom_sum := (hshift_sum.mul_left (2 * ((m' : ℝ) + 1))).add (hU_sum.mul_left 2)
  have hW_sum : Summable W :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hW_dom hdom_sum
  have hwfin : eWeightedDirichletIntegral unitCircleMeasure m' w ≠ ⊤ :=
    (eWeightedDirichletIntegral_unitCircleMeasure_ne_top_iff m' hw_diff).mpr hW_sum
  refine ⟨hwfin, ?_⟩
  rw [weightedDirichletIntegral_unitCircleMeasure_eq_tsum hw_diff hwfin,
    weightedDirichletIntegral_unitCircleMeasure_eq_tsum hu hufin]
  have htsum_le := hW_sum.tsum_le_tsum hW_dom hdom_sum
  rw [Summable.tsum_add (hshift_sum.mul_left _) (hU_sum.mul_left _),
    hshift_sum.tsum_mul_left _, hU_sum.tsum_mul_left _,
    show (∑' j : ℕ, if j = 0 then 0 else U (j - 1)) = ∑' j : ℕ, U j by
      rw [hshift_sum.tsum_eq_zero_add]; simp] at htsum_le
  linarith

lemma weightedDirichletIntegral_unitCircleMeasure_add_le (m' : ℕ) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hffin : eWeightedDirichletIntegral unitCircleMeasure m' f ≠ ⊤)
    (hgfin : eWeightedDirichletIntegral unitCircleMeasure m' g ≠ ⊤) :
    weightedDirichletIntegral unitCircleMeasure m' (f + g) ≤
      2 * weightedDirichletIntegral unitCircleMeasure m' f +
        2 * weightedDirichletIntegral unitCircleMeasure m' g := by
  have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (by simp) hffin, ENNReal.mul_ne_top (by simp) hgfin⟩)
    (WeightedDirichletSpace.eWeightedDirichletIntegral_add_le unitCircleMeasure m' hf hg)
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) hffin)
      (ENNReal.mul_ne_top (by simp) hgfin),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at htoReal
  simpa [weightedDirichletIntegral_def] using htoReal

private lemma localDouglasQuotient_dirac_props {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) m) :
    DifferentiableOn ℂ (localDouglasQuotient ζ f) (ball (0 : ℂ) 1) ∧
      eWeightedDirichletIntegral unitCircleMeasure (m - 1) (localDouglasQuotient ζ f) ≠ ⊤ :=
  ⟨differentiableOn_localDouglasQuotient hζ f.differentiableOn,
   eWeightedDirichletIntegral_unitCircleMeasure_localDouglasQuotient_ne_top hm hζ
     f.differentiableOn f.eWeightedDirichletIntegral_ne_top⟩

end Helpers

/-! ### Weight Arrays and Convergence in $\mathcal{H}_{\sigma, m-1}$ and
$\widehat{\mathcal{H}}_{\lambda, m}$ -/

section WeightArrayConvergence

/-- Admissible triangular weight array `(w_{n, k})_{n ≥ 0, k ≥ m}` at order `m` (Definition 3.1
shifted to index `m` in Section 4). -/
def DiracWeightArray (m : ℕ) (w : ℕ → ℕ → ℂ) : Prop :=
  (∀ n k : ℕ, m + n < k → w n k = 0) ∧
  (∃ M : ℝ, 0 ≤ M ∧ ∀ n k : ℕ, m ≤ k → k ≤ m + n → ‖w n k‖ ≤ M) ∧
  (∀ k : ℕ, m ≤ k → Tendsto (fun n : ℕ ↦ w n k) atTop (𝓝 1)) ∧
  (∃ L : ℝ, 0 ≤ L ∧ ∀ n k : ℕ, m ≤ k → k < m + n →
    ‖w n (k + 1) - w n k‖ ≤
      L / Real.sqrt (((n : ℝ) + 1) * (Nat.choose (m + n) (m - 1) : ℝ)))

/-- The indicator array `w_{n, k} = 1` for `m ≤ k ≤ m + n` and `0` otherwise is an admissible
`DiracWeightArray m`. -/
theorem diracWeightArray_indicator (m : ℕ) :
    DiracWeightArray m (fun n k : ℕ ↦ if m ≤ k ∧ k ≤ m + n then (1 : ℂ) else 0) := by
  refine ⟨?_, ⟨1, zero_le_one, ?_⟩, ?_, ⟨0, le_rfl, ?_⟩⟩
  · intro n k hk; exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by omega)
  · intro n k hmk hkn; dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hmk, hkn⟩ h, norm_one]
  · intro k hmk; refine tendsto_atTop_of_eventually_const (i₀ := k - m) fun n hn ↦ ?_
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hmk, by omega⟩ h
  · intro n k hmk hkn; dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, by omega⟩ h,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨hmk, by omega⟩ h, sub_self, norm_zero, zero_div]

/-- Weighted Taylor partial sum `g_n(z) = ∑_{k = m - 1}^{n + m - 1} w_{n, k + 1} b_k z^k` in
`\label{lm5.2}`. -/
def diracModifiedQuotientPoly (m n : ℕ) (w : ℕ → ℕ → ℂ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc (m - 1) (n + m - 1), w n (k + 1) * diskTaylorCoeff g k * z ^ k

/-- Definitional expansion of `diracModifiedQuotientPoly`. -/
theorem diracModifiedQuotientPoly_def (m n : ℕ) (w : ℕ → ℕ → ℂ) (g : ℂ → ℂ) (z : ℂ) :
    diracModifiedQuotientPoly m n w g z =
      ∑ k ∈ Finset.Icc (m - 1) (n + m - 1), w n (k + 1) * diskTaylorCoeff g k * z ^ k := rfl

private lemma weightedDirichletIntegral_unitCircleMeasure_modified_tendsto_zero_aux {m : ℕ}
    (hm : 1 ≤ m) {w : ℕ → ℕ → ℂ} (hw : DiracWeightArray m w) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hgfin : eWeightedDirichletIntegral unitCircleMeasure (m - 1) g ≠ ⊤) :
    Tendsto
      (fun n : ℕ ↦
        weightedDirichletIntegral unitCircleMeasure (m - 1) (diracModifiedQuotientPoly m n w g - g))
      atTop (𝓝 0) := by
  obtain ⟨_, ⟨M, hM0, hM⟩, hlim, _⟩ := hw
  let m' : ℕ := m - 1
  let b : ℕ → ℂ := diskTaylorCoeff g
  let u : ℕ → ℝ := fun j ↦ (Nat.choose (j + m') m' : ℝ) * ‖b (j + m')‖ ^ 2
  have hu_sum : Summable u :=
    (eWeightedDirichletIntegral_unitCircleMeasure_ne_top_iff m' hg).mp hgfin
  have hgn_diff : ∀ n : ℕ,
      DifferentiableOn ℂ (diracModifiedQuotientPoly m n w g) (ball (0 : ℂ) 1) :=
    fun n ↦ differentiableOn_sum_Icc m' (n + m - 1) (fun k ↦ w n (k + 1) * b k) _
  have hdiff_fin : ∀ n : ℕ,
      eWeightedDirichletIntegral unitCircleMeasure m' (diracModifiedQuotientPoly m n w g - g) ≠ ⊤ :=
    fun n ↦ by
      rw [sub_eq_add_neg]; exact WeightedDirichletSpace.eWeightedDirichletIntegral_add_ne_top
        (hgn_diff n) hg.neg (eWeightedDirichletIntegral_unitCircleMeasure_sum_Icc_ne_top m' m' _ _)
        (by rw [WeightedDirichletSpace.eWeightedDirichletIntegral_neg_fun]; exact hgfin)
  have hcoeff_gn : ∀ n j : ℕ, diskTaylorCoeff (diracModifiedQuotientPoly m n w g) (j + m') =
      if j ≤ n then w n (j + m' + 1) * b (j + m') else 0 := fun n j ↦ by
    rw [show diracModifiedQuotientPoly m n w g =
          fun z : ℂ ↦ ∑ k ∈ Finset.Icc m' (n + m - 1), (w n (k + 1) * b k) * z ^ k from rfl,
        diskTaylorCoeff_finset_Icc_mul_pow]
    by_cases hjn : j ≤ n
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨Nat.le_add_left m' j, by omega⟩ h,
        ite_eq_left_iff.mpr fun h ↦ absurd hjn h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by omega),
        ite_eq_right_iff.mpr fun h ↦ absurd h hjn]
  let c : ℕ → ℕ → ℝ := fun n j ↦
    (Nat.choose (j + m') m' : ℝ) *
      ‖diskTaylorCoeff (diracModifiedQuotientPoly m n w g - g) (j + m')‖ ^ 2
  have hc_sum : ∀ n : ℕ, Summable (c n) := fun n ↦
    (eWeightedDirichletIntegral_unitCircleMeasure_ne_top_iff m'
      ((hgn_diff n).sub hg)).mp (hdiff_fin n)
  have hc_le : ∀ n j : ℕ, c n j ≤ (M + 1) ^ 2 * u j := fun n j ↦ by
    dsimp [c, u]; rw [diskTaylorCoeff_sub (hgn_diff n) hg (j + m'), hcoeff_gn n j,
      ← mul_assoc, mul_comm ((M + 1) ^ 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (α := ℝ) ((j + m').choose m'))
    by_cases hjn : j ≤ n
    · dsimp [b]; simp only [hjn, ↓reduceIte, ← sub_one_mul, norm_mul, mul_pow]
      have hw_le : ‖w n (j + m' + 1) - 1‖ ≤ M + 1 := by
        calc ‖w n (j + m' + 1) - 1‖ ≤ ‖w n (j + m' + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ ≤ M + 1 := by
              rw [norm_one]
              linarith [hM n (j + m' + 1) (by dsimp [m']; omega) (by dsimp [m']; omega)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw_le 2) (sq_nonneg _)
    · simp only [hjn, ↓reduceIte, zero_sub, norm_neg]
      have h1 : (1 : ℝ) ≤ (M + 1) ^ 2 := by nlinarith
      nlinarith [sq_nonneg ‖b (j + m')‖]
  rw [Metric.tendsto_atTop]; intro ε hε
  have hM1_pos : 0 < (M + 1) ^ 2 := by positivity
  obtain ⟨N, hN_tail⟩ := Metric.tendsto_atTop.mp hu_sum.hasSum.tendsto_sum_nat
    (ε / (2 * (M + 1) ^ 2)) (by positivity)
  have hhead_tendsto : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range N, (Nat.choose (j + m') m' : ℝ) *
      ‖(w n (j + m' + 1) - 1) * b (j + m')‖ ^ 2) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _j ∈ Finset.range N, (0 : ℝ) by simp]
    refine tendsto_finsetSum (Finset.range N) fun j _ ↦ ?_
    have hw1 : Tendsto (fun n : ℕ ↦ w n (j + m' + 1) - 1) atTop (𝓝 0) := by
      simpa using (hlim (j + m' + 1) (by dsimp [m']; omega)).sub (tendsto_const_nhds (x := (1 : ℂ)))
    simpa using tendsto_const_nhds.mul ((hw1.mul_const (b (j + m'))).norm.pow 2)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hhead_tendsto (ε / 2) (by linarith)
  refine ⟨max N N₁, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (weightedDirichletIntegral_nonneg _ _ _),
    weightedDirichletIntegral_unitCircleMeasure_eq_tsum ((hgn_diff n).sub hg) (hdiff_fin n),
    ← (hc_sum n).sum_add_tsum_nat_add N]
  have hhead_lt : ∑ j ∈ Finset.range N, c n j < ε / 2 := by
    rw [show ∑ j ∈ Finset.range N, c n j = ∑ j ∈ Finset.range N, (Nat.choose (j + m') m' : ℝ) *
        ‖(w n (j + m' + 1) - 1) * b (j + m')‖ ^ 2 from Finset.sum_congr rfl fun j hj ↦ by
      have hjn : j ≤ n := by have := Finset.mem_range.mp hj; have := le_max_left N N₁; omega
      dsimp [c]; rw [diskTaylorCoeff_sub (hgn_diff n) hg (j + m'), hcoeff_gn n j,
        ite_eq_left_iff.mpr (by omega), sub_one_mul]]
    have hd := hN₁ n ((le_max_right N N₁).trans hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)] at hd
  have hu_tail_lt : ∑' j : ℕ, u (j + N) < ε / (2 * (M + 1) ^ 2) := by
    rw [eq_sub_of_add_eq' (hu_sum.sum_add_tsum_nat_add N)]
    have hd := hN_tail N le_rfl
    rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
      (hu_sum.sum_le_tsum (Finset.range N) fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))]
      at hd
  have htail_lt : (∑' j : ℕ, c n (j + N)) < ε / 2 := by
    calc (∑' j : ℕ, c n (j + N)) ≤ (M + 1) ^ 2 * ∑' j : ℕ, u (j + N) := by
          rw [← ((summable_nat_add_iff N).mpr hu_sum).tsum_mul_left]
          exact ((summable_nat_add_iff N).mpr (hc_sum n)).tsum_le_tsum
            (fun j ↦ hc_le n (j + N)) (((summable_nat_add_iff N).mpr hu_sum).mul_left _)
      _ < (M + 1) ^ 2 * (ε / (2 * (M + 1) ^ 2)) := mul_lt_mul_of_pos_left hu_tail_lt hM1_pos
      _ = ε / 2 := by field_simp [hM1_pos.ne']
  linarith

/-- **Lemma 4.1 (`\label{lm5.2}`)**: For `1 ≤ m`, an admissible weight array `DiracWeightArray m w`,
and `g : WeightedDirichletSpace unitCircleMeasure (m - 1)`, the modified partial sums
`g_n(z) = ∑_{k = m - 1}^{n + m - 1} w_{n, k + 1} b_k z^k` converge to `g` in
`D_{σ, m - 1}^{1/2}`. -/
theorem weightedDirichletIntegral_unitCircleMeasure_modified_tendsto_zero {m : ℕ} (hm : 1 ≤ m)
    {w : ℕ → ℕ → ℂ} (hw : DiracWeightArray m w)
    (g : WeightedDirichletSpace unitCircleMeasure (m - 1)) :
    Tendsto
      (fun n : ℕ ↦
        Real.sqrt (weightedDirichletIntegral unitCircleMeasure (m - 1)
          (diracModifiedQuotientPoly m n w g - g)))
      atTop (𝓝 0) := by
  simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp
    (weightedDirichletIntegral_unitCircleMeasure_modified_tendsto_zero_aux hm hw
      g.differentiableOn g.eWeightedDirichletIntegral_ne_top)

/-- Explicit weighted approximation in `WeightedDirichletSpace (Measure.dirac ζ) m` induced by
`DiracWeightArray m w` (`\label{tm5.3}` construction `f_n(z) = (z - ζ) g_n(z)`). -/
theorem tendsto_weightedDirichletIntegral_dirac_of_weightArray {m : ℕ} (hm : 1 ≤ m)
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) {w : ℕ → ℕ → ℂ} (hw : DiracWeightArray m w)
    (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) m) :
    ∃ f_seq : ℕ → WeightedDirichletSpace (Measure.dirac ζ) m,
      (∀ n : ℕ, ∀ z ∈ ball (0 : ℂ) 1,
        f_seq n z = (z - ζ) * diracModifiedQuotientPoly m n w (localDouglasQuotient ζ f) z) ∧
      Tendsto (fun n : ℕ ↦ weightedDirichletIntegral (Measure.dirac ζ) m
        (ZeroWeightedDirichletSpace.toWeightedDirichletSpace (Measure.dirac ζ) m f - f_seq n))
        atTop (𝓝 0) := by
  let g : ℂ → ℂ := localDouglasQuotient ζ f
  obtain ⟨hg, hgfin⟩ := localDouglasQuotient_dirac_props hm hζ f
  let gn : ℕ → ℂ → ℂ := fun n ↦ diracModifiedQuotientPoly m n w g
  have hgn_diff : ∀ n : ℕ, DifferentiableOn ℂ (gn n) (ball (0 : ℂ) 1) := fun n ↦
    differentiableOn_sum_Icc (m - 1) (n + m - 1) (fun k ↦ w n (k + 1) * diskTaylorCoeff g k) _
  have hgn_fin : ∀ n : ℕ, eWeightedDirichletIntegral unitCircleMeasure (m - 1) (gn n) ≠ ⊤ :=
    fun n ↦ eWeightedDirichletIntegral_unitCircleMeasure_sum_Icc_ne_top
      (m - 1) (m - 1) (n + m - 1) _
  let f_seq : ℕ → WeightedDirichletSpace (Measure.dirac ζ) m := fun n ↦
    WeightedDirichletSpace.mkOfDifferentiableOn (Measure.dirac ζ) m (fun z ↦ (z - ζ) * gn n z)
      ((differentiableOn_id.sub (differentiableOn_const ζ)).mul (hgn_diff n))
      (eWeightedDirichletIntegral_dirac_ne_top_of_factorization hm hζ (hgn_diff n) (hgn_fin n)
        (fun _ _ ↦ (zero_add _).symm))
  refine ⟨f_seq, fun n z hz ↦
    WeightedDirichletSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz, ?_⟩
  have hcongr : ∀ n : ℕ, weightedDirichletIntegral (Measure.dirac ζ) m
      (ZeroWeightedDirichletSpace.toWeightedDirichletSpace (Measure.dirac ζ) m f - f_seq n) =
      weightedDirichletIntegral unitCircleMeasure (m - 1) (gn n - g) := fun n ↦ by
    have hdiff_fin : eWeightedDirichletIntegral unitCircleMeasure (m - 1) (g - gn n) ≠ ⊤ := by
      rw [sub_eq_add_neg]; exact WeightedDirichletSpace.eWeightedDirichletIntegral_add_ne_top hg
        (hgn_diff n).neg hgfin
        (by rw [WeightedDirichletSpace.eWeightedDirichletIntegral_neg_fun]; exact hgn_fin n)
    rw [weightedDirichletIntegral_dirac_eq_of_factorization hm hζ (hg.sub (hgn_diff n)) hdiff_fin
        (fun z hz ↦ by
          change f z - f_seq n z = _
          rw [WeightedDirichletSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz]
          dsimp [g]; rw [eq_add_mul_localDouglasQuotient hζ f hz]; ring),
      weightedDirichletIntegral_def, weightedDirichletIntegral_def,
      show g - gn n = -(gn n - g) by ext z; simp,
      WeightedDirichletSpace.eWeightedDirichletIntegral_neg_fun]
  simp_rw [hcongr]
  exact weightedDirichletIntegral_unitCircleMeasure_modified_tendsto_zero_aux hm hw hg hgfin

/-- **Theorem 4.2 (`\label{tm5.3}`)**: For `1 ≤ m`, `ζ ∈ sphere (0 : ℂ) 1`, and
`f : ZeroWeightedDirichletSpace (Measure.dirac ζ) m`, there exists a sequence
`f_seq : ℕ → WeightedDirichletSpace (Measure.dirac ζ) m` converging to `f` in
`D_{δ_ζ, m}`. -/
theorem exists_tendsto_weightedDirichletIntegral_dirac {m : ℕ} (hm : 1 ≤ m)
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) m) :
    ∃ f_seq : ℕ → WeightedDirichletSpace (Measure.dirac ζ) m,
      Tendsto (fun n : ℕ ↦ weightedDirichletIntegral (Measure.dirac ζ) m
        (ZeroWeightedDirichletSpace.toWeightedDirichletSpace (Measure.dirac ζ) m f - f_seq n))
        atTop (𝓝 0) :=
  let ⟨f_seq, _, hlim⟩ := tendsto_weightedDirichletIntegral_dirac_of_weightArray hm hζ
    (diracWeightArray_indicator m) f
  ⟨f_seq, hlim⟩

end WeightArrayConvergence

/-! ### Closed-Form Single-Point Interpolation (`\label{co5.4}`) and Raw Statement Counterexample -/

section SinglePointInterpolation

/-- Repaired closed-form single-point boundary-interpolating polynomial (`\label{co5.4}`):
`q_n(z) = ∑_{k=m}^{n+m-1} a_k z^k + (∑'_{k=0}^∞ a_{k+n+m} ζ^k) z^{n+m}`. -/
def singlePointInterpPoly (m n : ℕ) (ζ : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (∑ k ∈ Finset.Icc m (n + m - 1), diskTaylorCoeff f k * z ^ k) +
    (∑' k : ℕ, diskTaylorCoeff f (k + (n + m)) * ζ ^ k) * z ^ (n + m)

/-- Definitional expansion of `singlePointInterpPoly`. -/
theorem singlePointInterpPoly_def (m n : ℕ) (ζ : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    singlePointInterpPoly m n ζ f z =
      (∑ k ∈ Finset.Icc m (n + m - 1), diskTaylorCoeff f k * z ^ k) +
        (∑' k : ℕ, diskTaylorCoeff f (k + (n + m)) * ζ ^ k) * z ^ (n + m) := rfl

/-- Closed-form single-point boundary-interpolating polynomial expressed directly via the
local Douglas quotient coefficient `b_{n + m - 1}` (valid for all `1 ≤ m`). -/
def singlePointQuotientInterpPoly (m n : ℕ) (ζ : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (∑ k ∈ Finset.Icc m (n + m - 1), diskTaylorCoeff f k * z ^ k) +
    diskTaylorCoeff (localDouglasQuotient ζ f) (n + m - 1) * z ^ (n + m)

/-- Definitional expansion of `singlePointQuotientInterpPoly`. -/
theorem singlePointQuotientInterpPoly_def (m n : ℕ) (ζ : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    singlePointQuotientInterpPoly m n ζ f z =
      (∑ k ∈ Finset.Icc m (n + m - 1), diskTaylorCoeff f k * z ^ k) +
        diskTaylorCoeff (localDouglasQuotient ζ f) (n + m - 1) * z ^ (n + m) := rfl

/-- Exact telescoping partial-sum formula for `∑_{k < M} a_k ζ^k` when `1 ≤ m` and `1 ≤ M`
(`f ∈ ZeroWeightedDirichletSpace (Measure.dirac ζ) m`). -/
theorem sum_range_diskTaylorCoeff_mul_pow_eq {m : ℕ} (_hm : 1 ≤ m) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) m)
    {M : ℕ} (hM : 1 ≤ M) :
    ∑ k ∈ Finset.range M, diskTaylorCoeff f k * ζ ^ k =
      localDouglasLimit ζ f - diskTaylorCoeff (localDouglasQuotient ζ f) (M - 1) * ζ ^ M := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  simp only [Nat.succ_sub_one]
  induction N with
  | zero =>
    rw [Finset.sum_range_one, pow_zero, mul_one, pow_one,
      diskTaylorCoeff_zero_localDouglasQuotient hζ f.differentiableOn]; ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih (by omega),
      ← diskTaylorCoeff_succ_localDouglasQuotient hζ f.differentiableOn N]
    simp only [Nat.succ_eq_add_one, pow_add, pow_one]; ring

/-- Exact telescoping partial-sum identity for the shifted boundary series
`∑_{k < N} a_{k + n + m} ζ^k` (`1 ≤ m`). -/
theorem sum_range_diskTaylorCoeff_add_mul_pow_eq {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) m)
    (n N : ℕ) :
    ∑ k ∈ Finset.range N, diskTaylorCoeff f (k + (n + m)) * ζ ^ k =
      diskTaylorCoeff (localDouglasQuotient ζ f) (n + m - 1) -
        diskTaylorCoeff (localDouglasQuotient ζ f) (N + n + m - 1) * ζ ^ N := by
  let b := diskTaylorCoeff (localDouglasQuotient ζ f)
  let G : ℕ → ℂ := fun k ↦ b (k + n + m - 1) * ζ ^ k
  have hterm : ∀ k : ℕ, diskTaylorCoeff f (k + (n + m)) * ζ ^ k = G k - G (k + 1) := fun k ↦ by
    have hrec := diskTaylorCoeff_succ_localDouglasQuotient hζ f.differentiableOn (k + n + m - 1)
    rw [← show k + (n + m) = (k + n + m - 1) + 1 by omega] at hrec
    dsimp [G, b]; rw [← hrec, show k + 1 + n + m - 1 = k + (n + m) by omega, pow_succ]; ring
  simp_rw [hterm]
  rw [Finset.sum_range_sub' G N]; dsimp [G]; rw [zero_add, pow_zero, mul_one]

/-- Partial-sum convergence of `∑_{k < N} a_{k + n + m} ζ^k` to
`diskTaylorCoeff (localDouglasQuotient ζ f) (n + m - 1)` for all `1 ≤ m`. -/
theorem tendsto_sum_diskTaylorCoeff_add_mul_pow_sphere {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) m)
    (n : ℕ) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, diskTaylorCoeff f (k + (n + m)) * ζ ^ k)
      atTop (𝓝 (diskTaylorCoeff (localDouglasQuotient ζ f) (n + m - 1))) := by
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  let g := localDouglasQuotient ζ f
  obtain ⟨hg, hgfin⟩ := localDouglasQuotient_dirac_props hm hζ f
  have hsumb : Summable (fun k : ℕ ↦ ‖diskTaylorCoeff g k‖ ^ 2) := by
    simpa using (eWeightedDirichletIntegral_unitCircleMeasure_ne_top_iff 0 hg).mp
      (eWeightedDirichletIntegral_unitCircleMeasure_zero_ne_top_of_pos hg hgfin)
  have hb_zero : Tendsto (fun N : ℕ ↦ diskTaylorCoeff g (N + n + m - 1) * ζ ^ N) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    rw [show (fun N : ℕ ↦ ‖diskTaylorCoeff g (N + n + m - 1) * ζ ^ N‖) =
        fun N : ℕ ↦ ‖diskTaylorCoeff g (N + (n + m - 1))‖ from funext fun N ↦ by
      rw [norm_mul, norm_pow, hζ1, one_pow, mul_one, show N + n + m - 1 = N + (n + m - 1) by omega]]
    rw [← Real.sqrt_zero]
    exact (Real.continuous_sqrt.continuousAt.tendsto.comp
      ((hsumb.tendsto_atTop_zero).comp (tendsto_add_atTop_nat (n + m - 1)))).congr
      fun N ↦ Real.sqrt_sq (norm_nonneg _)
  simp_rw [sum_range_diskTaylorCoeff_add_mul_pow_eq hm hζ f n]
  simpa using tendsto_const_nhds.sub hb_zero

/-- Unconditional `Summable` of the shifted boundary series `k ↦ a_{k + n + m} ζ^k` for `3 ≤ m`. -/
theorem summable_diskTaylorCoeff_add_mul_pow_sphere {m : ℕ} (hm : 3 ≤ m) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) m)
    (n : ℕ) :
    Summable (fun k : ℕ ↦ diskTaylorCoeff f (k + (n + m)) * ζ ^ k) := by
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ1]; norm_num)
  have hsum := (hasSum_diskTaylorCoeff_mul_pow_sphere_of_dirac hm hζ
    f.differentiableOn f.eWeightedDirichletIntegral_ne_top).summable
  refine (((summable_nat_add_iff (n + m)).mpr hsum).mul_right ((ζ ^ (n + m))⁻¹)).congr fun k ↦ ?_
  rw [pow_add, ← mul_assoc, mul_inv_cancel_right₀ (pow_ne_zero _ hζ0)]

/-- Exact `tsum` identity `∑'_{k=0}^∞ a_{k + n + m} ζ^k = b_{n + m - 1}` for `3 ≤ m`. -/
theorem tsum_diskTaylorCoeff_add_mul_pow_sphere_eq {m : ℕ} (hm : 3 ≤ m) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) m)
    (n : ℕ) :
    ∑' k : ℕ, diskTaylorCoeff f (k + (n + m)) * ζ ^ k =
      diskTaylorCoeff (localDouglasQuotient ζ f) (n + m - 1) :=
  tendsto_nhds_unique
    (summable_diskTaylorCoeff_add_mul_pow_sphere hm hζ f n).hasSum.tendsto_sum_nat
    (tendsto_sum_diskTaylorCoeff_add_mul_pow_sphere (by omega) hζ f n)

/-- For `3 ≤ m`, `singlePointInterpPoly` coincides with `singlePointQuotientInterpPoly`. -/
theorem singlePointInterpPoly_eq_quotientInterpPoly {m : ℕ} (hm : 3 ≤ m) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) m)
    (n : ℕ) (z : ℂ) :
    singlePointInterpPoly m n ζ f z = singlePointQuotientInterpPoly m n ζ f z := by
  rw [singlePointInterpPoly_def, singlePointQuotientInterpPoly_def,
    tsum_diskTaylorCoeff_add_mul_pow_sphere_eq hm hζ f n]

private lemma shiftedPoly_mem_zeroWeightedDirichletSpace {m : ℕ} (hm : 1 ≤ m) (ζ : ℂ)
    (f : ℂ → ℂ) (n : ℕ) (c : ℂ) :
    eWeightedDirichletIntegral (Measure.dirac ζ) m
        (fun z : ℂ ↦ (∑ k ∈ Finset.Icc m (n + m - 1), diskTaylorCoeff f k * z ^ k) +
          c * z ^ (n + m)) ≠ ⊤ ∧
      ∀ k < m, diskTaylorCoeff
        (fun z : ℂ ↦ (∑ k ∈ Finset.Icc m (n + m - 1), diskTaylorCoeff f k * z ^ k) +
          c * z ^ (n + m)) k = 0 := by
  let d : ℕ → ℂ := fun k ↦
    if k = n + m then c else if m ≤ k ∧ k ≤ n + m - 1 then diskTaylorCoeff f k else 0
  have heq : (fun z : ℂ ↦ (∑ k ∈ Finset.Icc m (n + m - 1), diskTaylorCoeff f k * z ^ k) +
      c * z ^ (n + m)) = fun z : ℂ ↦ ∑ k ∈ Finset.range (n + m + 1), d k * z ^ k := by
    ext z; rw [Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico _ (by omega : m ≤ n + m)]
    have hhead : ∑ k ∈ Finset.range m, d k * z ^ k = 0 := Finset.sum_eq_zero fun k hk ↦ by
      have := Finset.mem_range.mp hk; simp [d, show k ≠ n + m by omega, show ¬(m ≤ k) by omega]
    have hmid : ∑ k ∈ Finset.Ico m (n + m), d k * z ^ k =
        ∑ k ∈ Finset.Icc m (n + m - 1), diskTaylorCoeff f k * z ^ k := by
      rw [show Finset.Ico m (n + m) = Finset.Icc m (n + m - 1) by
        ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have := Finset.mem_Icc.mp hk; simp [d, show k ≠ n + m by omega, this.1, this.2]
    rw [hhead, zero_add, hmid]; simp [d]
  rw [heq]; refine ⟨eWeightedDirichletIntegral_dirac_sum_range_ne_top hm ζ (n + m + 1) d, ?_⟩
  intro k hk; rw [diskTaylorCoeff_finset_range_mul_pow]
  simp [d, show k ≠ n + m by omega, show ¬(m ≤ k) by omega]

/-- `singlePointInterpPoly m n ζ f` lies in `ZeroWeightedDirichletSpace (Measure.dirac ζ) m`
for every `1 ≤ m` (`\label{co5.4}` admissibility). -/
theorem singlePointInterpPoly_mem_zeroWeightedDirichletSpace {m : ℕ} (hm : 1 ≤ m) (ζ : ℂ)
    (f : ℂ → ℂ) (n : ℕ) :
    eWeightedDirichletIntegral (Measure.dirac ζ) m (singlePointInterpPoly m n ζ f) ≠ ⊤ ∧
      ∀ k < m, diskTaylorCoeff (singlePointInterpPoly m n ζ f) k = 0 :=
  shiftedPoly_mem_zeroWeightedDirichletSpace hm ζ f n _

/-- `singlePointQuotientInterpPoly m n ζ f` is admissible in
`ZeroWeightedDirichletSpace (Measure.dirac ζ) m` for every `1 ≤ m`. -/
theorem singlePointQuotientInterpPoly_mem_zeroWeightedDirichletSpace {m : ℕ} (hm : 1 ≤ m)
    (ζ : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    eWeightedDirichletIntegral (Measure.dirac ζ) m (singlePointQuotientInterpPoly m n ζ f) ≠ ⊤ ∧
      ∀ k < m, diskTaylorCoeff (singlePointQuotientInterpPoly m n ζ f) k = 0 :=
  shiftedPoly_mem_zeroWeightedDirichletSpace hm ζ f n _

/-- Exact local Douglas factorization of `singlePointQuotientInterpPoly m n ζ f`:
`q_n(z) = localDouglasLimit ζ f + (z - ζ) * ∑_{k < n + m} b_k z^k`. -/
theorem singlePointQuotientInterpPoly_eq_factorization {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) m)
    (n : ℕ) (z : ℂ) :
    singlePointQuotientInterpPoly m n ζ f z =
      localDouglasLimit ζ f +
        (z - ζ) * ∑ k ∈ Finset.range (n + m),
          diskTaylorCoeff (localDouglasQuotient ζ f) k * z ^ k := by
  let b := diskTaylorCoeff (localDouglasQuotient ζ f)
  let N : ℕ := n + m
  have hN : N = (N - 1) + 1 := by dsimp [N]; omega
  have hmul : (z - ζ) * ∑ k ∈ Finset.range N, b k * z ^ k =
      (∑ k ∈ Finset.range N, b k * z ^ (k + 1)) - ∑ k ∈ Finset.range N, (ζ * b k) * z ^ k := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
  have h1 : ∑ k ∈ Finset.range N, b k * z ^ (k + 1) =
      (∑ k ∈ Finset.range (N - 1), b k * z ^ (k + 1)) + b (N - 1) * z ^ N := by
    nth_rw 1 [hN]; rw [Finset.sum_range_succ, ← hN]
  have h2 : ∑ k ∈ Finset.range N, (ζ * b k) * z ^ k =
      ζ * b 0 + ∑ k ∈ Finset.range (N - 1), (ζ * b (k + 1)) * z ^ (k + 1) := by
    nth_rw 1 [hN]; rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm]
  have hmid : (∑ k ∈ Finset.range (N - 1), b k * z ^ (k + 1)) -
      ∑ k ∈ Finset.range (N - 1), (ζ * b (k + 1)) * z ^ (k + 1) =
      ∑ k ∈ Finset.range (N - 1), diskTaylorCoeff f (k + 1) * z ^ (k + 1) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← sub_mul, diskTaylorCoeff_succ_localDouglasQuotient hζ f.differentiableOn k]
  have hsum_f : ∑ k ∈ Finset.range (N - 1), diskTaylorCoeff f (k + 1) * z ^ (k + 1) =
      ∑ k ∈ Finset.Icc m (N - 1), diskTaylorCoeff f k * z ^ k := by
    rw [show ∑ k ∈ Finset.range (N - 1), diskTaylorCoeff f (k + 1) * z ^ (k + 1) =
          ∑ k ∈ Finset.range N, diskTaylorCoeff f k * z ^ k by
        nth_rw 2 [hN]; rw [Finset.sum_range_succ', f.coeff_eq_zero hm, zero_mul, add_zero],
      ← Finset.sum_range_add_sum_Ico _ (by dsimp [N]; omega : m ≤ N),
      Finset.sum_eq_zero fun k hk ↦ by rw [f.coeff_eq_zero (Finset.mem_range.mp hk), zero_mul],
      zero_add, ← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, ← hN]
  have h0 : localDouglasLimit ζ f - ζ * b 0 = 0 := by
    have ha0 := diskTaylorCoeff_zero_localDouglasQuotient hζ f.differentiableOn
    rw [f.coeff_eq_zero hm] at ha0; linear_combination -ha0
  rw [singlePointQuotientInterpPoly_def]
  change (∑ k ∈ Finset.Icc m (N - 1), diskTaylorCoeff f k * z ^ k) + b (N - 1) * z ^ N =
    localDouglasLimit ζ f + (z - ζ) * ∑ k ∈ Finset.range N, b k * z ^ k
  rw [hmul, h1, h2, ← hsum_f, ← hmid]; linear_combination -h0

/-- **Corollary 4.3 (`\label{co5.4}`) (all `1 ≤ m` quotient-coefficient form)**:
`D_{δ_ζ, m}(f - singlePointQuotientInterpPoly m n ζ f) → 0` as `n → ∞`. -/
theorem tendsto_weightedDirichletIntegral_dirac_singlePointQuotientInterpPoly {m : ℕ}
    (hm : 1 ≤ m) {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) m) :
    Tendsto
      (fun n : ℕ ↦
        weightedDirichletIntegral (Measure.dirac ζ) m (f - singlePointQuotientInterpPoly m n ζ f))
      atTop (𝓝 0) := by
  let g := localDouglasQuotient ζ f
  obtain ⟨hg, hgfin⟩ := localDouglasQuotient_dirac_props hm hζ f
  let b := diskTaylorCoeff g
  let u : ℕ → ℝ := fun j ↦ (Nat.choose (j + (m - 1)) (m - 1) : ℝ) * ‖b (j + (m - 1))‖ ^ 2
  have hu_sum : Summable u :=
    (eWeightedDirichletIntegral_unitCircleMeasure_ne_top_iff (m - 1) hg).mp hgfin
  have htail_zero : Tendsto (fun n : ℕ ↦ ∑' j : ℕ, u (j + (n + 1))) atTop (𝓝 0) := by
    rw [show (fun n : ℕ ↦ ∑' j : ℕ, u (j + (n + 1))) =
        fun n : ℕ ↦ (∑' j : ℕ, u j) - ∑ j ∈ Finset.range (n + 1), u j from funext fun n ↦
      eq_sub_of_add_eq' (hu_sum.sum_add_tsum_nat_add (n + 1)), ← sub_self (∑' j : ℕ, u j)]
    exact tendsto_const_nhds.sub (hu_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  refine htail_zero.congr fun n ↦ ?_
  let sn : ℂ → ℂ := fun z ↦ ∑ k ∈ Finset.range (n + m), b k * z ^ k
  have hsn_diff : DifferentiableOn ℂ sn (ball (0 : ℂ) 1) := differentiableOn_sum_range (n + m) b _
  have hdiff_fin : eWeightedDirichletIntegral unitCircleMeasure (m - 1) (g - sn) ≠ ⊤ := by
    rw [sub_eq_add_neg]
    exact WeightedDirichletSpace.eWeightedDirichletIntegral_add_ne_top hg hsn_diff.neg hgfin
      (by rw [WeightedDirichletSpace.eWeightedDirichletIntegral_neg_fun]
          exact eWeightedDirichletIntegral_unitCircleMeasure_sum_range_ne_top (m - 1) (n + m) b)
  have hrep : ∀ z ∈ ball (0 : ℂ) 1,
      (f - singlePointQuotientInterpPoly m n ζ f) z = 0 + (z - ζ) * (g - sn) z := fun z hz ↦ by
    simp only [Pi.sub_apply, zero_add]
    rw [singlePointQuotientInterpPoly_eq_factorization hm hζ f n z,
      eq_add_mul_localDouglasQuotient hζ f hz]; dsimp [g, sn]; ring
  rw [weightedDirichletIntegral_dirac_eq_of_factorization hm hζ (hg.sub hsn_diff) hdiff_fin hrep,
    weightedDirichletIntegral_unitCircleMeasure_eq_tsum (hg.sub hsn_diff) hdiff_fin]
  have hcoeff_sub : ∀ j : ℕ,
      (Nat.choose (j + (m - 1)) (m - 1) : ℝ) * ‖diskTaylorCoeff (g - sn) (j + (m - 1))‖ ^ 2 =
        if j ≤ n then 0 else u j := fun j ↦ by
    dsimp [u, sn]
    rw [diskTaylorCoeff_sub hg hsn_diff (j + (m - 1)), diskTaylorCoeff_finset_range_mul_pow]
    by_cases hjn : j ≤ n
    · rw [ite_eq_left_iff.mpr (by omega), sub_self, norm_zero, sq, mul_zero, mul_zero,
        ite_eq_left_iff.mpr (by omega)]
    · rw [ite_eq_right_iff.mpr (by omega), sub_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hjn]
  rw [tsum_congr hcoeff_sub]
  have hsum_ite : Summable (fun k : ℕ ↦ if k ≤ n then 0 else u k) :=
    hu_sum.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs; · exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
                  · exact le_rfl)
  rw [← hsum_ite.sum_add_tsum_nat_add (n + 1),
    Finset.sum_eq_zero fun k hk ↦
      ite_eq_left_iff.mpr fun h ↦ absurd h (by have := Finset.mem_range.mp hk; omega), zero_add]
  exact tsum_congr fun j ↦ (ite_eq_right_iff.mpr (by omega)).symm

/-- **Corollary 4.3 (`\label{co5.4}`)**: For `3 ≤ m`, `ζ ∈ sphere (0 : ℂ) 1`, and
`f : ZeroWeightedDirichletSpace (Measure.dirac ζ) m`,
`D_{δ_ζ, m}(f - singlePointInterpPoly m n ζ f) → 0`
as `n → ∞`. -/
theorem tendsto_weightedDirichletIntegral_dirac_singlePointInterpPoly {m : ℕ} (hm : 3 ≤ m)
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) m) :
    Tendsto
      (fun n : ℕ ↦
        weightedDirichletIntegral (Measure.dirac ζ) m (f - singlePointInterpPoly m n ζ f))
      atTop (𝓝 0) := by
  simp_rw [fun n : ℕ ↦ funext (singlePointInterpPoly_eq_quotientInterpPoly hm hζ f n)]
  exact tendsto_weightedDirichletIntegral_dirac_singlePointQuotientInterpPoly (by omega) hζ f

/-- Literal raw formula printed in the statement of `\label{co5.4}` (`20251223.tex` lines 771–773),
where the first sum erroneously extends up to `n + m` instead of `n + m - 1`, double-counting the
`z^{n + m}` term. -/
def rawSinglePointInterpPoly (m n : ℕ) (ζ : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (∑ k ∈ Finset.Icc m (n + m), diskTaylorCoeff f k * z ^ k) +
    (∑' k : ℕ, diskTaylorCoeff f (k + (n + m)) * ζ ^ k) * z ^ (n + m)

lemma localDouglasLimit_congr_ball {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1)
    {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (ball (0 : ℂ) 1)) :
    localDouglasLimit ζ f₁ = localDouglasLimit ζ f₂ := by
  have hev : (fun r : ℝ ↦ f₁ ((r : ℂ) * ζ)) =ᶠ[𝓝[<] (1 : ℝ)] fun r : ℝ ↦ f₂ ((r : ℂ) * ζ) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact heq (by simpa [mem_ball_zero_iff, norm_mul, Real.norm_of_nonneg hr.1.le,
      mem_sphere_zero_iff_norm.mp hζ] using hr.2)
  exact congrArg lim (Filter.map_congr hev)

/-- **Counterexample refuting the raw upper-limit typo `n + m` in `\label{co5.4}`**:
For any `1 ≤ m`, `ζ = 1`, `n = 0`, and
`f(z) = z^m ∈ ZeroWeightedDirichletSpace (Measure.dirac 1) m`,
`rawSinglePointInterpPoly m 0 1 f z = 2 * z^m`, so `rawSinglePointInterpPoly m 0 1 f 1 = 2 ≠ 1`
and `D_{δ_1, m}(f - rawSinglePointInterpPoly m 0 1 f) = 1 ≠ 0`. -/
theorem rawSinglePointInterpPoly_counterexample {m : ℕ} (hm : 1 ≤ m) :
    let h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    let f : ZeroWeightedDirichletSpace (Measure.dirac 1) m :=
      Complex.monomialZeroDiracSpace hm 1 h1
    rawSinglePointInterpPoly m 0 1 f 1 = 2 ∧
      localDouglasLimit 1 f = 1 ∧
      weightedDirichletIntegral (Measure.dirac 1) m (f - rawSinglePointInterpPoly m 0 1 f) = 1 := by
  intro h1 f
  have hf_eq : ∀ z ∈ ball (0 : ℂ) 1, f z = z ^ m := fun _ hz ↦
    Complex.monomialZeroDiracSpace_apply_of_mem hm 1 h1 hz
  have hcoeff : ∀ k : ℕ, diskTaylorCoeff f k = if k = m then 1 else 0 := fun k ↦ by
    rw [diskTaylorCoeff_congr hf_eq k, diskTaylorCoeff_pow]
  have htsum : (∑' k : ℕ, diskTaylorCoeff f (k + (0 + m)) * (1 : ℂ) ^ k) = 1 := by
    rw [show (fun k : ℕ ↦ diskTaylorCoeff f (k + (0 + m)) * (1 : ℂ) ^ k) =
        fun k : ℕ ↦ if k = 0 then (1 : ℂ) else 0 from funext fun k ↦ by
      rw [hcoeff (k + (0 + m)), one_pow, mul_one]; by_cases hk0 : k = 0 <;> simp [hk0], tsum_ite_eq]
  have hraw : rawSinglePointInterpPoly m 0 1 f = fun z : ℂ ↦ (2 : ℂ) * z ^ m := by
    ext z; dsimp [rawSinglePointInterpPoly]
    rw [zero_add, Finset.Icc_self, Finset.sum_singleton, hcoeff m]
    simp only [↓reduceIte, one_mul]
    rw [show (∑' k : ℕ, diskTaylorCoeff f (k + m) * (1 : ℂ) ^ k) =
        ∑' k : ℕ, diskTaylorCoeff f (k + (0 + m)) * (1 : ℂ) ^ k by simp, htsum, one_mul]; ring
  refine ⟨by rw [hraw]; norm_num,
    by rw [localDouglasLimit_congr_ball h1 hf_eq, localDouglasLimit_pow, one_pow], ?_⟩
  rw [weightedDirichletIntegral_congr (Measure.dirac 1) m (g := fun z : ℂ ↦ (-1 : ℂ) * z ^ m)
      (fun z hz ↦ by simp only [Pi.sub_apply]; rw [hf_eq z hz, hraw]; ring),
    weightedDirichletIntegral_def,
    show (fun z : ℂ ↦ (-1 : ℂ) * z ^ m) = (-1 : ℂ) • (fun z : ℂ ↦ z ^ m) from rfl,
    WeightedDirichletSpace.eWeightedDirichletIntegral_smul_fun,
    eWeightedDirichletIntegral_dirac_pow_self hm h1]
  simp

end SinglePointInterpolation

end Papers.arxiv_2510_26133
