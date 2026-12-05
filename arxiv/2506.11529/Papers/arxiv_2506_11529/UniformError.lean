module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Kyselov, "Error Analysis of
   Truncation Legendre Method for Solving Numerical Differentiation", arXiv:2506.11529,
   https://arxiv.org/abs/2506.11529. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11529.LegendreConvergence

/-!
# Error Estimates for the Truncated Legendre Method in the Uniform Metric (Section 2)

Formalizes Section 2 of Kyselov (2025): the truncation error bound,
the $\ell_p$ data-perturbation error bound, the combined uniform
error bound under optimal truncation parameter selection $N \asymp \delta^{-1/(\mu - 1/p +
1/s)}$, and the accuracy/information-complexity summary on the weighted Wiener class
$W_s^\mu$.

## Main declarations

* `Papers.arxiv_2506_11529.uniformTruncConst`,
  `Papers.arxiv_2506_11529.uniformPertConst`,
  `Papers.arxiv_2506_11529.uniformTotalConst`: explicit positive constants in the uniform-norm
  estimates.
* `Papers.arxiv_2506_11529.uniform_truncation_error_bound`,
  `Papers.arxiv_2506_11529.uniform_truncation_error_bound_of_contDiffOn`:
  Lemma `\label{lemma_BoundErrHCC}`.
* `Papers.arxiv_2506_11529.uniform_perturbation_error_bound`:
  Lemma `\label{lemma_BoundPertHCC}`.
* `Papers.arxiv_2506_11529.uniform_total_error_bound`,
  `Papers.arxiv_2506_11529.uniform_total_error_bound_of_contDiffOn`:
  Theorem `\label{Th2}`.
* `Papers.arxiv_2506_11529.uniform_truncation_accuracy_and_complexity`:
  Corollary `\label{Cor2}`.

## Source correspondence

* `Legandre_Kyselov_fin.tex`: Section 2 (lines 222–360).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2506_11529

open scoped ENNReal
open Filter MeasureTheory

public section

noncomputable section

/-- Restriction of a continuous function on $[-1, 1]$ to a `ContinuousMap` in $C([-1, 1])$. -/
@[expose] def toContinuousMapIcc (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) :
    C(Set.Icc (-1 : ℝ) 1, ℝ) where
  toFun x := g x.1
  continuous_toFun := hg.domRestrict

/-- Definitional unfolding of `toContinuousMapIcc`. -/
lemma toContinuousMapIcc_def (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) :
    toContinuousMapIcc g hg = ⟨fun x ↦ g x.1, hg.domRestrict⟩ := rfl

/-- Pointwise evaluation of `toContinuousMapIcc g hg`. -/
@[simp, grind =]
theorem toContinuousMapIcc_apply (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1))
    (x : Set.Icc (-1 : ℝ) 1) :
    toContinuousMapIcc g hg x = g x.1 := rfl

/-- Explicit constant $2^{2r + 1} C_{\mathrm{tail}}(s, \mu, 2r + 1/2)$ in Lemma
`\label{lemma_BoundErrHCC}`. -/
@[expose] def uniformTruncConst (r : ℕ) (s μ : ℝ) : ℝ :=
  2 ^ (2 * r + 1) * weightedTailConst s μ (2 * (r : ℝ) + 1 / 2)

/-- Definitional unfolding of `uniformTruncConst`. -/
lemma uniformTruncConst_def (r : ℕ) (s μ : ℝ) :
    uniformTruncConst r s μ =
      2 ^ (2 * r + 1) * weightedTailConst s μ (2 * (r : ℝ) + 1 / 2) := rfl

/-- Positivity of `uniformTruncConst` when $1 \le s$ and $\mu > 2r - 1/s + 3/2$. -/
theorem uniformTruncConst_pos (r : ℕ) {s μ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ) : 0 < uniformTruncConst r s μ := by
  rw [uniformTruncConst_def]
  exact mul_pos (by positivity) (weightedTailConst_pos hs (by linarith))

/-- Explicit constant $2^{2r + 1} C_{\mathrm{pert}}(p, 2r + 1/2)$ in Lemma
`\label{lemma_BoundPertHCC}`. -/
@[expose] def uniformPertConst (r : ℕ) (p : ℝ≥0∞) : ℝ :=
  2 ^ (2 * r + 1) * pertSumConst p (2 * (r : ℝ) + 1 / 2)

/-- Definitional unfolding of `uniformPertConst`. -/
lemma uniformPertConst_def (r : ℕ) (p : ℝ≥0∞) :
    uniformPertConst r p = 2 ^ (2 * r + 1) * pertSumConst p (2 * (r : ℝ) + 1 / 2) := rfl

/-- Positivity of `uniformPertConst`. -/
theorem uniformPertConst_pos (r : ℕ) (p : ℝ≥0∞) : 0 < uniformPertConst r p := by
  rw [uniformPertConst_def]
  exact mul_pos (by positivity) (pertSumConst_pos p _)

/-- Explicit constant in Theorem `\label{Th2}` for $N \asymp \delta^{-1/(\mu - 1/p + 1/s)}$ with
asymptotic constants $c_1, c_2$. -/
@[expose] def uniformTotalConst (r : ℕ) (s μ c₁ c₂ : ℝ) (p : ℝ≥0∞) : ℝ :=
  max (uniformTruncConst r s μ) (uniformPertConst r p) *
    (c₁ ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2) + c₂ ^ (2 * (r : ℝ) - invExp p + 3 / 2))

/-- Definitional unfolding of `uniformTotalConst`. -/
lemma uniformTotalConst_def (r : ℕ) (s μ c₁ c₂ : ℝ) (p : ℝ≥0∞) :
    uniformTotalConst r s μ c₁ c₂ p =
      max (uniformTruncConst r s μ) (uniformPertConst r p) *
        (c₁ ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2) + c₂ ^ (2 * (r : ℝ) - invExp p + 3 / 2)) := rfl

/-- Positivity of `uniformTotalConst`. -/
theorem uniformTotalConst_pos (r : ℕ) {s μ c₁ c₂ : ℝ} {p : ℝ≥0∞} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    0 < uniformTotalConst r s μ c₁ c₂ p := by
  rw [uniformTotalConst_def]
  exact mul_pos (lt_of_lt_of_le (uniformTruncConst_pos r hs hμ) (le_max_left _ _))
    (add_pos (Real.rpow_pos_of_pos hc₁ _) (Real.rpow_pos_of_pos hc₂ _))

private lemma abs_legendreSeriesDeriv_sub_truncation_le {r N : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N)
    {s μ : ℝ} (hs : 1 ≤ s) (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ) {f : ℝ → ℝ}
    (hf : MemWeightedWiener s μ f) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |legendreSeriesDeriv r f t - (truncationLegendreDerivExact r N f).eval t| ≤
      uniformTruncConst r s μ * weightedWienerNorm s μ f *
        (N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2) := by
  have hβ : (2 * (r : ℝ) + 1 / 2) - μ < 1 / s - 1 := by linarith
  have hsumm_abs : Summable
      (fun k : ℕ ↦ (k : ℝ) ^ (2 * (r : ℝ) + 1 / 2) * |fourierLegendreCoeff f k|) :=
    summable_rpow_mul_abs_fourierLegendreCoeff hs hβ hf
  let u : ℕ → ℝ := fun k ↦
    fourierLegendreCoeff f k * ((Polynomial.derivative^[r] (orthonormalLegendre k)).eval t)
  have hu_summ : Summable u := by
    refine ((hsumm_abs.mul_left (2 ^ (2 * r + 1))).of_norm_bounded fun k ↦ ?_)
    rw [Real.norm_eq_abs]
    dsimp [u]
    rw [abs_mul, mul_comm (|fourierLegendreCoeff f k|), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (abs_iterate_derivative_orthonormalLegendre_eval_le hr k ht) (abs_nonneg _)
  have hpart : ∑ k ∈ Finset.range (N + 1), u k = (truncationLegendreDerivExact r N f).eval t := by
    rw [truncationLegendreDerivExact_def, truncationLegendreDeriv_eval]
    refine (Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr (by
      have := (Finset.mem_Icc.mp hk).2; omega)) fun k hkN hnot ↦ ?_).symm
    have hk_le : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hkN)
    have hkr : k < r := by rw [Finset.mem_Icc, not_and_or] at hnot; omega
    dsimp [u]
    rw [Polynomial.iterate_derivative_eq_zero (by rw [natDegree_orthonormalLegendre]; exact hkr),
      Polynomial.eval_zero, mul_zero]
  have hdiff_eq : legendreSeriesDeriv r f t - (truncationLegendreDerivExact r N f).eval t =
      ∑' k : ℕ, u (k + (N + 1)) := by
    rw [legendreSeriesDeriv_def, ← hpart, ← hu_summ.sum_add_tsum_nat_add (N + 1),
      add_sub_cancel_left]
  have htail_eq : ∑' k : ℕ, (if N < k then (k : ℝ) ^ (2 * (r : ℝ) + 1 / 2) *
      |fourierLegendreCoeff f k| else 0) =
      ∑' k : ℕ, ((k + (N + 1) : ℕ) : ℝ) ^ (2 * (r : ℝ) + 1 / 2) *
        |fourierLegendreCoeff f (k + (N + 1))| := by
    have hsumm_if : Summable (fun k : ℕ ↦
        if N < k then (k : ℝ) ^ (2 * (r : ℝ) + 1 / 2) * |fourierLegendreCoeff f k| else 0) :=
      (weighted_tail_sum_le hs hβ ((memWeightedWiener_iff s μ f).mp hf).2 hN).1
    rw [← hsumm_if.sum_add_tsum_nat_add (N + 1)]
    have hzero : ∑ k ∈ Finset.range (N + 1),
        (if N < k then (k : ℝ) ^ (2 * (r : ℝ) + 1 / 2) * |fourierLegendreCoeff f k| else 0) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ ite_eq_right_iff.mpr fun hNk ↦ by
        have := Finset.mem_range.mp hk; omega
    rw [hzero, zero_add]
    refine tsum_congr fun k ↦ ite_eq_left_iff.mpr fun hNk ↦ by omega
  have htail_bd := (weighted_tail_sum_le hs hβ ((memWeightedWiener_iff s μ f).mp hf).2 hN).2
  rw [htail_eq, ← weightedWienerNorm_def] at htail_bd
  have hexp : (2 * (r : ℝ) + 1 / 2) - μ + 1 - 1 / s = -μ + 2 * (r : ℝ) - 1 / s + 3 / 2 := by ring
  rw [hexp] at htail_bd
  rw [hdiff_eq]
  calc |∑' k : ℕ, u (k + (N + 1))|
      ≤ ∑' k : ℕ, |u (k + (N + 1))| :=
        norm_tsum_le_tsum_norm (hu_summ.comp_injective (add_left_injective (N + 1))).norm
    _ ≤ ∑' k : ℕ, 2 ^ (2 * r + 1) *
          (((k + (N + 1) : ℕ) : ℝ) ^ (2 * (r : ℝ) + 1 / 2) *
            |fourierLegendreCoeff f (k + (N + 1))|) := by
        refine (hu_summ.comp_injective (add_left_injective (N + 1))).norm.tsum_le_tsum
          (fun k ↦ ?_) ((hsumm_abs.comp_injective (add_left_injective (N + 1))).mul_left _)
        dsimp [u]
        rw [abs_mul, mul_comm (|fourierLegendreCoeff f (k + (N + 1))|), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (abs_iterate_derivative_orthonormalLegendre_eval_le hr (k + (N + 1)) ht) (abs_nonneg _)
    _ = 2 ^ (2 * r + 1) * ∑' k : ℕ, ((k + (N + 1) : ℕ) : ℝ) ^ (2 * (r : ℝ) + 1 / 2) *
          |fourierLegendreCoeff f (k + (N + 1))| := tsum_mul_left
    _ ≤ 2 ^ (2 * r + 1) * (weightedTailConst s μ (2 * (r : ℝ) + 1 / 2) *
          weightedWienerNorm s μ f * (N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2)) :=
        mul_le_mul_of_nonneg_left htail_bd (by positivity)
    _ = uniformTruncConst r s μ * weightedWienerNorm s μ f *
          (N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2) := by
        rw [uniformTruncConst_def]; ring

/-- **Lemma `\label{lemma_BoundErrHCC}` (pointwise & $C([-1, 1])$ truncation error for
$f \in W_s^\mu$)**: for $r \ge 1$, $N \ge 1$, $1 \le s < \infty$, $\mu > 2r - 1/s + 3/2$, and
$f \in W_s^\mu$,
$\sup_{t \in [-1, 1]} \lvert f^{(r)}(t) - \mathcal{D}_N^{(r)} f(t) \rvert \le
C_{\mathrm{trunc}} \Vert f \Vert_{s,\mu} N^{-\mu + 2r - 1/s + 3/2}$, where $f^{(r)}$ is the
$r$-th derivative of the canonical $C^r([-1, 1])$ representative of $f$. -/
theorem uniform_truncation_error_bound {r N : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N)
    {s μ : ℝ} (hs : 1 ≤ s) (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ) {f : ℝ → ℝ}
    (hf : MemWeightedWiener s μ f) :
    ∃ (fRep : ℝ → ℝ) (_ : fRep =ᵐ[intervalMeasure] f ∧ ContDiffOn ℝ r fRep (Set.Icc (-1 : ℝ) 1))
      (hDiffCont : ContinuousOn
        (fun t ↦ iteratedDerivWithin r fRep (Set.Icc (-1 : ℝ) 1) t -
          (truncationLegendreDerivExact r N f).eval t)
        (Set.Icc (-1 : ℝ) 1)),
      ‖toContinuousMapIcc _ hDiffCont‖ ≤
        uniformTruncConst r s μ * weightedWienerNorm s μ f *
          (N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2) := by
  obtain ⟨fRep, hae, hfRepC, heq_deriv, _⟩ :=
    exists_contDiffOn_ae_eq_of_memWeightedWiener hr hs hμ hf
  have hcont_deriv : ContinuousOn (iteratedDerivWithin r fRep (Set.Icc (-1 : ℝ) 1))
      (Set.Icc (-1 : ℝ) 1) :=
    hfRepC.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc (by norm_num))
  have hDiffCont : ContinuousOn
      (fun t ↦ iteratedDerivWithin r fRep (Set.Icc (-1 : ℝ) 1) t -
        (truncationLegendreDerivExact r N f).eval t)
      (Set.Icc (-1 : ℝ) 1) :=
    hcont_deriv.sub (truncationLegendreDerivExact r N f).continuous.continuousOn
  refine ⟨fRep, ⟨hae, hfRepC⟩, hDiffCont, ?_⟩
  rw [ContinuousMap.norm_le _ (mul_nonneg
    (mul_nonneg (uniformTruncConst_pos r hs hμ).le (weightedWienerNorm_nonneg s μ f))
    (Real.rpow_nonneg (Nat.cast_nonneg N) _))]
  rintro ⟨t, ht⟩
  simp only [toContinuousMapIcc_apply, Real.norm_eq_abs]
  rw [heq_deriv ht]
  exact abs_legendreSeriesDeriv_sub_truncation_le hr hN hs hμ hf ht

/-- **Lemma `\label{lemma_BoundErrHCC}` ($C^r([-1, 1])$ version)**: when $f \in W_s^\mu$ is
already $C^r([-1, 1])$, $\Vert f^{(r)} - \mathcal{D}_N^{(r)} f \Vert_{C([-1, 1])} \le
C_{\mathrm{trunc}} \Vert f \Vert_{s,\mu} N^{-\mu + 2r - 1/s + 3/2}$. -/
theorem uniform_truncation_error_bound_of_contDiffOn {r N : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N)
    {s μ : ℝ} (hs : 1 ≤ s) (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ) {f : ℝ → ℝ}
    (hf : MemWeightedWiener s μ f) (hfC : ContDiffOn ℝ r f (Set.Icc (-1 : ℝ) 1)) :
    let hDiffCont : ContinuousOn
        (fun t ↦ iteratedDerivWithin r f (Set.Icc (-1 : ℝ) 1) t -
          (truncationLegendreDerivExact r N f).eval t)
        (Set.Icc (-1 : ℝ) 1) :=
      (hfC.continuousOn_iteratedDerivWithin le_rfl
        (uniqueDiffOn_Icc (by norm_num))).sub
        (truncationLegendreDerivExact r N f).continuous.continuousOn
    ‖toContinuousMapIcc _ hDiffCont‖ ≤
      uniformTruncConst r s μ * weightedWienerNorm s μ f *
        (N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2) := by
  intro hDiffCont
  obtain ⟨fRep, _, _, heq_deriv, hcongr⟩ :=
    exists_contDiffOn_ae_eq_of_memWeightedWiener hr hs hμ hf
  obtain ⟨_, hderiv_eq⟩ := hcongr hfC
  rw [ContinuousMap.norm_le _ (mul_nonneg
    (mul_nonneg (uniformTruncConst_pos r hs hμ).le (weightedWienerNorm_nonneg s μ f))
    (Real.rpow_nonneg (Nat.cast_nonneg N) _))]
  rintro ⟨t, ht⟩
  simp only [toContinuousMapIcc_apply, Real.norm_eq_abs]
  rw [hderiv_eq ht]
  exact abs_legendreSeriesDeriv_sub_truncation_le hr hN hs hμ hf ht

/-- **Lemma `\label{lemma_BoundPertHCC}` (uniform perturbation bound)**: for $r \ge 1$, $N \ge 1$,
$1 \le p \le \infty$, and perturbed coefficients satisfying $\Vert \overline{\xi} \Vert_{\ell_p} \le
\delta$ with $0 \le \delta$,
$\Vert \mathcal{D}_N^{(r)} f - \mathcal{D}_N^{(r)} f^\delta \Vert_{C([-1, 1])} \le
C_{\mathrm{pert}}\, \delta\, N^{2r - 1/p + 3/2}$. -/
theorem uniform_perturbation_error_bound {r N : ℕ} (hr : 1 ≤ r) (_hN : 1 ≤ N)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 ≤ δ) {f : ℝ → ℝ}
    {fDeltaCoeff : ℕ → ℝ} (hpert : PerturbationBound p δ f fDeltaCoeff) :
    ‖toContinuousMapIcc
      (fun t ↦ (truncationLegendreDerivExact r N f -
        truncationLegendreDeriv r N fDeltaCoeff).eval t)
      (truncationLegendreDerivExact r N f -
        truncationLegendreDeriv r N fDeltaCoeff).continuous.continuousOn‖ ≤
      uniformPertConst r p * δ * (N : ℝ) ^ (2 * (r : ℝ) - invExp p + 3 / 2) := by
  rw [ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg (uniformPertConst_pos r p).le hδ)
    (Real.rpow_nonneg (Nat.cast_nonneg N) _))]
  rintro ⟨t, ht⟩
  simp only [toContinuousMapIcc_apply, Real.norm_eq_abs]
  rw [truncationLegendreDerivExact_sub, truncationLegendreDeriv_eval]
  rcases lt_or_ge N r with hNr | hrN
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, abs_zero]
    exact mul_nonneg (mul_nonneg (uniformPertConst_pos r p).le hδ)
      (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  · have hsum_le :
        |∑ k ∈ Finset.Icc r N, (fourierLegendreCoeff f k - fDeltaCoeff k) *
          ((Polynomial.derivative^[r] (orthonormalLegendre k)).eval t)| ≤
        2 ^ (2 * r + 1) * ∑ k ∈ Finset.Icc r N,
          (k : ℝ) ^ (2 * (r : ℝ) + 1 / 2) * |fourierLegendreCoeff f k - fDeltaCoeff k| := by
      calc |∑ k ∈ Finset.Icc r N, (fourierLegendreCoeff f k - fDeltaCoeff k) *
              ((Polynomial.derivative^[r] (orthonormalLegendre k)).eval t)|
          ≤ ∑ k ∈ Finset.Icc r N, |(fourierLegendreCoeff f k - fDeltaCoeff k) *
              ((Polynomial.derivative^[r] (orthonormalLegendre k)).eval t)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Icc r N, 2 ^ (2 * r + 1) *
              ((k : ℝ) ^ (2 * (r : ℝ) + 1 / 2) * |fourierLegendreCoeff f k - fDeltaCoeff k|) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [abs_mul, mul_comm (|fourierLegendreCoeff f k - fDeltaCoeff k|), ← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (abs_iterate_derivative_orthonormalLegendre_eval_le hr k ht) (abs_nonneg _)
        _ = 2 ^ (2 * r + 1) * ∑ k ∈ Finset.Icc r N,
              (k : ℝ) ^ (2 * (r : ℝ) + 1 / 2) * |fourierLegendreCoeff f k - fDeltaCoeff k| :=
            (Finset.mul_sum _ _ _).symm
    have hpert_sum := perturbation_Icc_sum_le hp (γ := 2 * (r : ℝ) + 1 / 2) (by positivity)
      hr hrN hδ hpert
    have hexp : (2 * (r : ℝ) + 1 / 2) + 1 - invExp p = 2 * (r : ℝ) - invExp p + 3 / 2 := by ring
    rw [hexp] at hpert_sum
    calc |∑ k ∈ Finset.Icc r N, (fourierLegendreCoeff f k - fDeltaCoeff k) *
            ((Polynomial.derivative^[r] (orthonormalLegendre k)).eval t)|
        ≤ 2 ^ (2 * r + 1) * (pertSumConst p (2 * (r : ℝ) + 1 / 2) * δ *
            (N : ℝ) ^ (2 * (r : ℝ) - invExp p + 3 / 2)) :=
          hsum_le.trans (mul_le_mul_of_nonneg_left hpert_sum (by positivity))
      _ = uniformPertConst r p * δ * (N : ℝ) ^ (2 * (r : ℝ) - invExp p + 3 / 2) := by
          rw [uniformPertConst_def]; ring

/-- **Theorem `\label{Th2}` (uniform error bound under optimal truncation)**: for $r \ge 1$,
$1 \le s < \infty$, $\mu > 2r - 1/s + 3/2$, $1 \le p \le \infty$, $0 < \delta < 1$, $f \in W_s^\mu$
with $\Vert f \Vert_{s,\mu} \le 1$, $\Vert \overline{\xi} \Vert_{\ell_p} \le \delta$, and
$N \asymp \delta^{-1/(\mu - 1/p + 1/s)}$,
$\Vert f^{(r)} - \mathcal{D}_N^{(r)} f^\delta \Vert_{C([-1, 1])} \le
C\, \delta^{(\mu - 2r + 1/s - 3/2) / (\mu - 1/p + 1/s)}$. -/
theorem uniform_total_error_bound {r N : ℕ} (hr : 1 ≤ r) {s μ c₁ c₂ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {δ : ℝ} (hδ0 : 0 < δ) {f : ℝ → ℝ} (hf : MemWeightedWienerBall s μ f)
    {fDeltaCoeff : ℕ → ℝ} (hpert : PerturbationBound p δ f fDeltaCoeff)
    (hN : AsymptoticEquiv (N : ℝ) (δ ^ (-(1 / (μ - invExp p + 1 / s)))) c₁ c₂) :
    ∃ (fRep : ℝ → ℝ) (_ : fRep =ᵐ[intervalMeasure] f ∧ ContDiffOn ℝ r fRep (Set.Icc (-1 : ℝ) 1))
      (hErrCont : ContinuousOn
        (fun t ↦ iteratedDerivWithin r fRep (Set.Icc (-1 : ℝ) 1) t -
          (truncationLegendreDeriv r N fDeltaCoeff).eval t)
        (Set.Icc (-1 : ℝ) 1)),
      ‖toContinuousMapIcc _ hErrCont‖ ≤
        uniformTotalConst r s μ c₁ c₂ p *
          δ ^ ((μ - 2 * (r : ℝ) + 1 / s - 3 / 2) / (μ - invExp p + 1 / s)) := by
  have hp_le := invExp_le_one hp
  have hs_pos : 0 < s := by linarith
  have hdenom : 0 < μ - invExp p + 1 / s := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
    linarith
  obtain ⟨hN1, hbal⟩ := optimalTruncation_rpow_balance (α := 2 * (r : ℝ) + 3 / 2)
    hδ0 hdenom (by linarith) (by linarith [invExp_le_one hp]) hN
  obtain ⟨hfMem, hfNorm⟩ := (memWeightedWienerBall_iff s μ f).mp hf
  obtain ⟨fRep, hRep, hDiffCont, htrunc⟩ :=
    uniform_truncation_error_bound hr hN1 hs hμ hfMem
  have hpert_bd := uniform_perturbation_error_bound hr hN1 hp hδ0.le hpert
  have hErrCont : ContinuousOn
      (fun t ↦ iteratedDerivWithin r fRep (Set.Icc (-1 : ℝ) 1) t -
        (truncationLegendreDeriv r N fDeltaCoeff).eval t)
      (Set.Icc (-1 : ℝ) 1) :=
    (hRep.2.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc (by norm_num))).sub
      (truncationLegendreDeriv r N fDeltaCoeff).continuous.continuousOn
  refine ⟨fRep, hRep, hErrCont, ?_⟩
  let C0 := max (uniformTruncConst r s μ) (uniformPertConst r p)
  have hC0_nn : 0 ≤ C0 := le_trans (uniformTruncConst_pos r hs hμ).le (le_max_left _ _)
  have htri : ‖toContinuousMapIcc _ hErrCont‖ ≤
      ‖toContinuousMapIcc _ hDiffCont‖ +
        ‖toContinuousMapIcc
          (fun t ↦ (truncationLegendreDerivExact r N f -
            truncationLegendreDeriv r N fDeltaCoeff).eval t)
          (truncationLegendreDerivExact r N f -
            truncationLegendreDeriv r N fDeltaCoeff).continuous.continuousOn‖ := by
    have heq : toContinuousMapIcc _ hErrCont =
        toContinuousMapIcc _ hDiffCont +
          toContinuousMapIcc
            (fun t ↦ (truncationLegendreDerivExact r N f -
              truncationLegendreDeriv r N fDeltaCoeff).eval t)
            (truncationLegendreDerivExact r N f -
              truncationLegendreDeriv r N fDeltaCoeff).continuous.continuousOn := by
      ext ⟨t, ht⟩
      simp only [ContinuousMap.add_apply, toContinuousMapIcc_apply, Polynomial.eval_sub]
      ring
    rw [heq]
    exact norm_add_le _ _
  have htrunc' : ‖toContinuousMapIcc _ hDiffCont‖ ≤
      C0 * (N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2) := by
    have h1 : uniformTruncConst r s μ * weightedWienerNorm s μ f ≤ C0 := by
      calc uniformTruncConst r s μ * weightedWienerNorm s μ f
          ≤ uniformTruncConst r s μ * 1 :=
            mul_le_mul_of_nonneg_left hfNorm (uniformTruncConst_pos r hs hμ).le
        _ = uniformTruncConst r s μ := mul_one _
        _ ≤ C0 := le_max_left _ _
    exact htrunc.trans (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (Nat.cast_nonneg N) _))
  have hpert' : ‖toContinuousMapIcc
      (fun t ↦ (truncationLegendreDerivExact r N f -
        truncationLegendreDeriv r N fDeltaCoeff).eval t)
      (truncationLegendreDerivExact r N f -
        truncationLegendreDeriv r N fDeltaCoeff).continuous.continuousOn‖ ≤
      C0 * (δ * (N : ℝ) ^ (2 * (r : ℝ) - invExp p + 3 / 2)) := by
    calc _ ≤ uniformPertConst r p * δ * (N : ℝ) ^ (2 * (r : ℝ) - invExp p + 3 / 2) := hpert_bd
      _ = uniformPertConst r p * (δ * (N : ℝ) ^ (2 * (r : ℝ) - invExp p + 3 / 2)) := by ring
      _ ≤ C0 * (δ * (N : ℝ) ^ (2 * (r : ℝ) - invExp p + 3 / 2)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _)
            (mul_nonneg hδ0.le (Real.rpow_nonneg (Nat.cast_nonneg N) _))
  have hexp1 : -μ + (2 * (r : ℝ) + 3 / 2) - 1 / s = -μ + 2 * (r : ℝ) - 1 / s + 3 / 2 := by ring
  have hexp2 : (2 * (r : ℝ) + 3 / 2) - invExp p = 2 * (r : ℝ) - invExp p + 3 / 2 := by ring
  have hexp3 : (μ - (2 * (r : ℝ) + 3 / 2) + 1 / s) / (μ - invExp p + 1 / s) =
      (μ - 2 * (r : ℝ) + 1 / s - 3 / 2) / (μ - invExp p + 1 / s) := by ring
  rw [hexp1, hexp2, hexp3] at hbal
  calc ‖toContinuousMapIcc _ hErrCont‖
      ≤ C0 * ((N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2) +
          δ * (N : ℝ) ^ (2 * (r : ℝ) - invExp p + 3 / 2)) := by linarith
    _ ≤ C0 * ((c₁ ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2) + c₂ ^ (2 * (r : ℝ) - invExp p + 3 / 2)) *
          δ ^ ((μ - 2 * (r : ℝ) + 1 / s - 3 / 2) / (μ - invExp p + 1 / s))) :=
        mul_le_mul_of_nonneg_left hbal hC0_nn
    _ = uniformTotalConst r s μ c₁ c₂ p *
          δ ^ ((μ - 2 * (r : ℝ) + 1 / s - 3 / 2) / (μ - invExp p + 1 / s)) := by
        rw [uniformTotalConst_def]; dsimp [C0]; ring

/-- **Theorem `\label{Th2}` ($C^r([-1, 1])$ version)**: when $f \in W_s^\mu$ with
$\Vert f \Vert_{s,\mu} \le 1$ is $C^r([-1, 1])$,
$\Vert f^{(r)} - \mathcal{D}_N^{(r)} f^\delta \Vert_{C([-1, 1])} \le
C\, \delta^{(\mu - 2r + 1/s - 3/2) / (\mu - 1/p + 1/s)}$. -/
theorem uniform_total_error_bound_of_contDiffOn {r N : ℕ} (hr : 1 ≤ r) {s μ c₁ c₂ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {δ : ℝ} (hδ0 : 0 < δ) {f : ℝ → ℝ} (hf : MemWeightedWienerBall s μ f)
    (hfC : ContDiffOn ℝ r f (Set.Icc (-1 : ℝ) 1))
    {fDeltaCoeff : ℕ → ℝ} (hpert : PerturbationBound p δ f fDeltaCoeff)
    (hN : AsymptoticEquiv (N : ℝ) (δ ^ (-(1 / (μ - invExp p + 1 / s)))) c₁ c₂) :
    let hErrCont : ContinuousOn
        (fun t ↦ iteratedDerivWithin r f (Set.Icc (-1 : ℝ) 1) t -
          (truncationLegendreDeriv r N fDeltaCoeff).eval t)
        (Set.Icc (-1 : ℝ) 1) :=
      (hfC.continuousOn_iteratedDerivWithin le_rfl
        (uniqueDiffOn_Icc (by norm_num))).sub
        (truncationLegendreDeriv r N fDeltaCoeff).continuous.continuousOn
    ‖toContinuousMapIcc _ hErrCont‖ ≤
      uniformTotalConst r s μ c₁ c₂ p *
        δ ^ ((μ - 2 * (r : ℝ) + 1 / s - 3 / 2) / (μ - invExp p + 1 / s)) := by
  intro hErrCont
  have hfMem : MemWeightedWiener s μ f := ((memWeightedWienerBall_iff s μ f).mp hf).1
  obtain ⟨_, _, _, _, hcongr⟩ :=
    exists_contDiffOn_ae_eq_of_memWeightedWiener hr hs hμ hfMem
  obtain ⟨_, hderiv_eq⟩ := hcongr hfC
  obtain ⟨fRep', hRep', hErrCont', hbd⟩ :=
    uniform_total_error_bound hr hs hμ hp hδ0 hf hpert hN
  have hcongr_maps : toContinuousMapIcc _ hErrCont = toContinuousMapIcc _ hErrCont' := by
    ext ⟨t, ht⟩
    simp only [toContinuousMapIcc_apply]
    have hcoeff_eq : ∀ k : ℕ, fourierLegendreCoeff fRep' k = fourierLegendreCoeff f k :=
      fun k ↦ fourierLegendreCoeff_congr_ae hRep'.1 k
    have hser_eq : legendreSeriesDeriv r fRep' t = legendreSeriesDeriv r f t := by
      simp_rw [legendreSeriesDeriv_def, hcoeff_eq]
    have hmem' : MemWeightedWiener s μ fRep' := by
      rw [memWeightedWiener_iff]
      refine ⟨((memWeightedWiener_iff s μ f).mp hfMem).1.ae_eq hRep'.1.symm, ?_⟩
      simpa [hcoeff_eq] using ((memWeightedWiener_iff s μ f).mp hfMem).2
    obtain ⟨_, _, _, _, hcongr''⟩ :=
      exists_contDiffOn_ae_eq_of_memWeightedWiener hr hs hμ hmem'
    have hrep_eq : iteratedDerivWithin r fRep' (Set.Icc (-1 : ℝ) 1) t =
        legendreSeriesDeriv r f t :=
      ((hcongr'' hRep'.2).2 ht).trans hser_eq
    rw [hderiv_eq ht, hrep_eq]
  rw [hcongr_maps]
  exact hbd

/-- **Corollary `\label{Cor2}` (uniform accuracy and information complexity on $W_s^\mu$)**:
on the unit ball $W_s^\mu$ ($\mu > 2r - 1/s + 3/2$), $\mathcal{D}_N^{(r)}$ achieves uniform
accuracy $O(\delta^{(\mu - 2r + 1/s - 3/2)/(\mu - 1/p + 1/s)})$ using
$\mathrm{card}([r, N]) \asymp N \asymp \delta^{-1/(\mu - 1/p + 1/s)}$ perturbed
Fourier–Legendre coefficients. -/
theorem uniform_truncation_accuracy_and_complexity {r N : ℕ} (hr : 1 ≤ r) (hN2r : 2 * r ≤ N)
    {s μ c₁ c₂ : ℝ} (hs : 1 ≤ s) (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {δ : ℝ} (hδ0 : 0 < δ)
    (hN : AsymptoticEquiv (N : ℝ) (δ ^ (-(1 / (μ - invExp p + 1 / s)))) c₁ c₂) :
    AsymptoticEquiv (((Finset.Icc r N).card : ℕ) : ℝ) (N : ℝ) (1 / 2) 1 ∧
      ∀ {f : ℝ → ℝ} {fDeltaCoeff : ℕ → ℝ},
        MemWeightedWienerBall s μ f → PerturbationBound p δ f fDeltaCoeff →
        ∃ (fRep : ℝ → ℝ)
          (_ : fRep =ᵐ[intervalMeasure] f ∧ ContDiffOn ℝ r fRep (Set.Icc (-1 : ℝ) 1))
          (hErrCont : ContinuousOn
            (fun t ↦ iteratedDerivWithin r fRep (Set.Icc (-1 : ℝ) 1) t -
              (truncationLegendreDeriv r N fDeltaCoeff).eval t)
            (Set.Icc (-1 : ℝ) 1)),
          ‖toContinuousMapIcc _ hErrCont‖ ≤
            uniformTotalConst r s μ c₁ c₂ p *
              δ ^ ((μ - 2 * (r : ℝ) + 1 / s - 3 / 2) / (μ - invExp p + 1 / s)) :=
  ⟨card_Icc_asymptotic hr hN2r, fun hf hpert ↦
    uniform_total_error_bound hr hs hμ hp hδ0 hf hpert hN⟩

end

end

end Papers.arxiv_2506_11529
