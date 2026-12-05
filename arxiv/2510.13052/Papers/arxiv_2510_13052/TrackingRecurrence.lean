module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Faraz Ul Abrar, Nicolò Michelusi,
   Erik G. Larsson, "Time-Varying Optimization for Streaming Data Via Temporal Weighting",
   arXiv:2510.13052 (v1), https://arxiv.org/abs/2510.13052v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13052.SystemModel

/-!
# General Tracking Error Contraction and Drift Recurrence

This module formalizes the general tracking error recursion and minimizer-drift bound in
Section 3 (`\label{sec:TE_analysis}`, Equations `\eqref{TE_analysis}`–`\eqref{minimizer_drift}`)
of Abrar, Michelusi, and Larsson (`arXiv:2510.13052v1`).

## Main declarations

* `Papers.arxiv_2510_13052.contractionFactor`: per-round contraction factor
  `α = (1 - η * μ) ^ E`.
* `Papers.arxiv_2510_13052.trackingError_succ_le_of_step`: multi-step gradient descent
  contraction `TE(t + 1) ≤ α * ‖w_t - w̄*_{t+1}‖` (`\eqref{TE_analysis}`).
* `Papers.arxiv_2510_13052.trackingError_succ_le_recurrence`: one-step tracking error recursion
  `TE(t + 1) ≤ α * (TE(t) + ‖w̄*_{t+1} - w̄*_t‖)` (`\eqref{TE_analysis_1}`).
* `Papers.arxiv_2510_13052.trackingError_le_unrolled_one`,
  `Papers.arxiv_2510_13052.trackingError_le_unrolled`: unrolled tracking error bounds
  (`\eqref{TE_recursive}`).
* `Papers.arxiv_2510_13052.norm_globalMinimizer_sub_le`: strong-convexity bound on the
  minimizer drift `‖w̄*_{i+1} - w̄*_i‖ ≤ (1 / μ) * ‖∇F_{i+1}(w̄*_i)‖` (`\eqref{minimizer_drift}`).

## Source correspondence

* `main.tex` (`arXiv:2510.13052v1`), Section 3:
  - Equation `\eqref{TE_analysis}`: `innerGradIter_sub_globalMinimizer_le`,
    `trackingError_succ_le_of_step`.
  - Equation `\eqref{TE_analysis_1}` and Remark 1: `trackingError_succ_le_recurrence`.
  - Equation `\eqref{TE_recursive}`: `trackingError_le_unrolled_one`, `trackingError_le_unrolled`.
  - Equation `\eqref{minimizer_drift}`: `norm_globalMinimizer_sub_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_13052

open Filter Set Topology
open scoped BigOperators InnerProductSpace

section ContractionFactor

/-- Per-round contraction factor `α = (1 - η * μ) ^ E` induced by `E` gradient descent updates
with step size `η` on a `μ`-strongly convex objective. -/
def contractionFactor (μ η : ℝ) (E : ℕ) : ℝ :=
  (1 - η * μ) ^ E

theorem contractionFactor_def (μ η : ℝ) (E : ℕ) :
    contractionFactor μ η E = (1 - η * μ) ^ E :=
  rfl

@[simp]
theorem contractionFactor_apply (μ η : ℝ) (E : ℕ) :
    contractionFactor μ η E = (1 - η * μ) ^ E :=
  rfl

theorem contractionFactor_nonneg {μ L η : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hη0 : 0 < η) (hη : η ≤ 2 / (μ + L)) (E : ℕ) :
    0 ≤ contractionFactor μ η E := by
  have hsum : 0 < μ + L := add_pos hμ (hμ.trans_le hμL)
  have hημ : η * μ ≤ 1 := by
    have hmul : η * (μ + L) ≤ 2 := (le_div_iff₀ hsum).mp hη
    nlinarith
  exact pow_nonneg (sub_nonneg.mpr hημ) E

theorem contractionFactor_lt_one {μ L η : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hη0 : 0 < η) (hη : η ≤ 2 / (μ + L)) {E : ℕ} (hE : 1 ≤ E) :
    contractionFactor μ η E < 1 := by
  have hsum : 0 < μ + L := add_pos hμ (hμ.trans_le hμL)
  have hημ_pos : 0 < η * μ := mul_pos hη0 hμ
  have hημ_le : η * μ ≤ 1 := by
    have hmul : η * (μ + L) ≤ 2 := (le_div_iff₀ hsum).mp hη
    nlinarith
  exact pow_lt_one₀ (sub_nonneg.mpr hημ_le) (by linarith) (by omega)

end ContractionFactor

section GeneralRecurrence

/-- Inner gradient descent contraction (`\eqref{TE_analysis}`): after `k` inner gradient updates
on `F_{t+1}`, the distance to `w̄*_{t+1}` shrinks by at least `(1 - η * μ) ^ k`. -/
theorem innerGradIter_sub_globalMinimizer_le {d : ℕ} {μ L η : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f)
    {a : ℕ → ℕ → ℝ} (ha : IsTemporalWeightSchedule a)
    (hη0 : 0 < η) (hη : η ≤ 2 / (μ + L)) (t k : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    ‖innerGradIter f a η t k w - globalMinimizer f a (t + 1)‖ ≤
      (1 - η * μ) ^ k * ‖w - globalMinimizer f a (t + 1)‖ := by
  have ht1 : 1 ≤ t + 1 := by omega
  have hgrad0 : gradient (weightedObjective f a (t + 1)) (globalMinimizer f a (t + 1)) = 0 :=
    gradient_globalMinimizer_eq_zero hf ha ht1
  have hconv := weightedObjective_strongConvexOn hf ha ht1
  have hsmooth := weightedObjective_hasLipschitzGrad hf ha ht1
  induction k with
  | zero => simp
  | succ k ih =>
    rw [innerGradIter_succ, innerGradStep_apply]
    set u := innerGradIter f a η t k w
    set wStar := globalMinimizer f a (t + 1)
    by_cases hsub : Subsingleton (EuclideanSpace ℝ (Fin d))
    · rw [Subsingleton.elim (u - η • gradient (weightedObjective f a (t + 1)) u) wStar,
        Subsingleton.elim w wStar]
      simp
    · have : Nontrivial (EuclideanSpace ℝ (Fin d)) := not_subsingleton_iff_nontrivial.1 hsub
      have hstep : u - η • gradient (weightedObjective f a (t + 1)) u - wStar =
          u - wStar - η • (gradient (weightedObjective f a (t + 1)) u -
            gradient (weightedObjective f a (t + 1)) wStar) := by
        rw [hgrad0, sub_zero]
        abel
      rw [hstep]
      have hcon := gradStep_contraction hf.μ_pos hf.L_pos hη0 hη hconv hsmooth wStar u
      have hμL : μ ≤ L := hconv.le_of_hasLipschitzGrad hsmooth
      have hsum : 0 < μ + L := add_pos hf.μ_pos hf.L_pos
      have hmul : η * (μ + L) ≤ 2 := (le_div_iff₀ hsum).mp hη
      have h1ημ : 0 ≤ 1 - η * μ := by nlinarith [hf.μ_pos, hf.L_pos]
      calc
        ‖u - wStar - η • (gradient (weightedObjective f a (t + 1)) u -
              gradient (weightedObjective f a (t + 1)) wStar)‖
          ≤ (1 - η * μ) * ‖u - wStar‖ := hcon
        _ ≤ (1 - η * μ) * ((1 - η * μ) ^ k * ‖w - wStar‖) :=
            mul_le_mul_of_nonneg_left ih h1ημ
        _ = (1 - η * μ) ^ (k + 1) * ‖w - wStar‖ := by rw [pow_succ']; ring

/-- Outer-step contraction (`\eqref{TE_analysis}`):
`TE(t + 1) ≤ α * ‖w_t - w̄*_{t+1}‖`. -/
theorem trackingError_succ_le_of_step {d : ℕ} {μ L η : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f)
    {a : ℕ → ℕ → ℝ} (ha : IsTemporalWeightSchedule a)
    (hη0 : 0 < η) (hη : η ≤ 2 / (μ + L)) (E : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    trackingError f a η E w₀ (t + 1) ≤
      contractionFactor μ η E * ‖outerIterate f a η E w₀ t - globalMinimizer f a (t + 1)‖ := by
  rw [trackingError_apply, outerIterate_succ, contractionFactor_apply]
  exact innerGradIter_sub_globalMinimizer_le hf ha hη0 hη t E (outerIterate f a η E w₀ t)

/-- One-step recursive bound on the tracking error (`\eqref{TE_analysis_1}`):
`TE(t + 1) ≤ α * (TE(t) + ‖w̄*_{t+1} - w̄*_t‖)`. -/
theorem trackingError_succ_le_recurrence {d : ℕ} {μ L η : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f)
    {a : ℕ → ℕ → ℝ} (ha : IsTemporalWeightSchedule a)
    (hη0 : 0 < η) (hη : η ≤ 2 / (μ + L)) (E : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    trackingError f a η E w₀ (t + 1) ≤
      contractionFactor μ η E *
        (trackingError f a η E w₀ t + ‖globalMinimizer f a (t + 1) - globalMinimizer f a t‖) := by
  by_cases hsub : Subsingleton (EuclideanSpace ℝ (Fin d))
  · have h1 : trackingError f a η E w₀ (t + 1) = 0 := by
      rw [trackingError_apply,
        Subsingleton.elim (outerIterate f a η E w₀ (t + 1)) (globalMinimizer f a (t + 1)),
        sub_self, norm_zero]
    have h2 : trackingError f a η E w₀ t +
        ‖globalMinimizer f a (t + 1) - globalMinimizer f a t‖ = 0 := by
      rw [trackingError_apply,
        Subsingleton.elim (outerIterate f a η E w₀ t) (globalMinimizer f a t),
        Subsingleton.elim (globalMinimizer f a (t + 1)) (globalMinimizer f a t)]
      simp
    rw [h1, h2, mul_zero]
  · have : Nontrivial (EuclideanSpace ℝ (Fin d)) := not_subsingleton_iff_nontrivial.1 hsub
    have hstep := trackingError_succ_le_of_step hf ha hη0 hη E w₀ t
    have htri : ‖outerIterate f a η E w₀ t - globalMinimizer f a (t + 1)‖ ≤
        trackingError f a η E w₀ t + ‖globalMinimizer f a (t + 1) - globalMinimizer f a t‖ := by
      rw [trackingError_apply, norm_sub_rev (globalMinimizer f a (t + 1)) (globalMinimizer f a t)]
      have hadd := norm_add_le (outerIterate f a η E w₀ t - globalMinimizer f a t)
        (globalMinimizer f a t - globalMinimizer f a (t + 1))
      have heq : (outerIterate f a η E w₀ t - globalMinimizer f a t) +
          (globalMinimizer f a t - globalMinimizer f a (t + 1)) =
          outerIterate f a η E w₀ t - globalMinimizer f a (t + 1) := by
        abel
      rwa [heq] at hadd
    have hα_nonneg : 0 ≤ contractionFactor μ η E :=
      contractionFactor_nonneg hf.μ_pos
        ((hf.strongConvexOn (by omega : 1 ≤ 1)).le_of_hasLipschitzGrad
          (hf.hasLipschitzGrad (by omega : 1 ≤ 1))) hη0 hη E
    exact hstep.trans (mul_le_mul_of_nonneg_left htri hα_nonneg)

/-- First unrolled bound in Equation `\eqref{TE_recursive}`:
`TE(t) ≤ α^{t-1} TE(1) + ∑_{i=1}^{t-1} α^{t-i} ‖w̄*_{i+1} - w̄*_i‖` for all `t ≥ 1`. -/
theorem trackingError_le_unrolled_one {d : ℕ} {μ L η : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f)
    {a : ℕ → ℕ → ℝ} (ha : IsTemporalWeightSchedule a)
    (hη0 : 0 < η) (hη : η ≤ 2 / (μ + L)) (E : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) :
    trackingError f a η E w₀ t ≤
      contractionFactor μ η E ^ (t - 1) * trackingError f a η E w₀ 1 +
        ∑ i ∈ Finset.Icc 1 (t - 1),
          contractionFactor μ η E ^ (t - i) *
            ‖globalMinimizer f a (i + 1) - globalMinimizer f a i‖ := by
  by_cases hsub : Subsingleton (EuclideanSpace ℝ (Fin d))
  · have hlhs : trackingError f a η E w₀ t = 0 := by
      rw [trackingError_apply,
        Subsingleton.elim (outerIterate f a η E w₀ t) (globalMinimizer f a t), sub_self, norm_zero]
    have h1 : trackingError f a η E w₀ 1 = 0 := by
      rw [trackingError_apply,
        Subsingleton.elim (outerIterate f a η E w₀ 1) (globalMinimizer f a 1), sub_self, norm_zero]
    have hsum : ∑ i ∈ Finset.Icc 1 (t - 1), contractionFactor μ η E ^ (t - i) *
        ‖globalMinimizer f a (i + 1) - globalMinimizer f a i‖ = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Subsingleton.elim (globalMinimizer f a (i + 1)) (globalMinimizer f a i),
        sub_self, norm_zero, mul_zero]
    rw [hlhs, h1, hsum, mul_zero, add_zero]
  · have : Nontrivial (EuclideanSpace ℝ (Fin d)) := not_subsingleton_iff_nontrivial.1 hsub
    have hμL : μ ≤ L :=
      (hf.strongConvexOn (by omega : 1 ≤ 1)).le_of_hasLipschitzGrad
        (hf.hasLipschitzGrad (by omega : 1 ≤ 1))
    set α := contractionFactor μ η E
    have hα_nonneg : 0 ≤ α := contractionFactor_nonneg hf.μ_pos hμL hη0 hη E
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
    induction m with
    | zero => simp
    | succ m ih =>
      have hm1 : 1 ≤ 1 + m := by omega
      have hrec := trackingError_succ_le_recurrence hf ha hη0 hη E w₀ (1 + m)
      have hsum_split : ∑ i ∈ Finset.Icc 1 (1 + (m + 1) - 1),
          α ^ (1 + (m + 1) - i) * ‖globalMinimizer f a (i + 1) - globalMinimizer f a i‖ =
          (∑ i ∈ Finset.Icc 1 (1 + m - 1),
            α ^ (1 + (m + 1) - i) * ‖globalMinimizer f a (i + 1) - globalMinimizer f a i‖) +
            α * ‖globalMinimizer f a ((1 + m) + 1) - globalMinimizer f a (1 + m)‖ := by
        have hIcc : Finset.Icc 1 (1 + (m + 1) - 1) =
            insert (1 + m) (Finset.Icc 1 (1 + m - 1)) := by
          ext i
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnotmem : 1 + m ∉ Finset.Icc 1 (1 + m - 1) := by
          simp only [Finset.mem_Icc]
          omega
        rw [hIcc, Finset.sum_insert hnotmem, add_comm]
        congr 1
        have hexp : 1 + (m + 1) - (1 + m) = 1 := by omega
        rw [hexp, pow_one]
      have hsum_shift : ∑ i ∈ Finset.Icc 1 (1 + m - 1),
          α ^ (1 + (m + 1) - i) * ‖globalMinimizer f a (i + 1) - globalMinimizer f a i‖ =
          α * ∑ i ∈ Finset.Icc 1 (1 + m - 1),
            α ^ (1 + m - i) * ‖globalMinimizer f a (i + 1) - globalMinimizer f a i‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_le : i ≤ 1 + m - 1 := (Finset.mem_Icc.mp hi).2
        have hexp : 1 + (m + 1) - i = (1 + m - i) + 1 := by omega
        rw [hexp, pow_succ']
        ring
      calc
        trackingError f a η E w₀ (1 + (m + 1))
          = trackingError f a η E w₀ ((1 + m) + 1) := by ring_nf
        _ ≤ α * (trackingError f a η E w₀ (1 + m) +
              ‖globalMinimizer f a ((1 + m) + 1) - globalMinimizer f a (1 + m)‖) := hrec
        _ ≤ α * ((α ^ (1 + m - 1) * trackingError f a η E w₀ 1 +
              ∑ i ∈ Finset.Icc 1 (1 + m - 1),
                α ^ (1 + m - i) * ‖globalMinimizer f a (i + 1) - globalMinimizer f a i‖) +
              ‖globalMinimizer f a ((1 + m) + 1) - globalMinimizer f a (1 + m)‖) :=
            mul_le_mul_of_nonneg_left (add_le_add_left (ih hm1) _) hα_nonneg
        _ = α ^ (1 + (m + 1) - 1) * trackingError f a η E w₀ 1 +
              ((∑ i ∈ Finset.Icc 1 (1 + m - 1),
                α ^ (1 + (m + 1) - i) * ‖globalMinimizer f a (i + 1) - globalMinimizer f a i‖) +
              α * ‖globalMinimizer f a ((1 + m) + 1) - globalMinimizer f a (1 + m)‖) := by
            have hexp : 1 + (m + 1) - 1 = (1 + m - 1) + 1 := by omega
            rw [hsum_shift, hexp, pow_succ']
            ring
        _ = α ^ (1 + (m + 1) - 1) * trackingError f a η E w₀ 1 +
              ∑ i ∈ Finset.Icc 1 (1 + (m + 1) - 1),
                α ^ (1 + (m + 1) - i) * ‖globalMinimizer f a (i + 1) - globalMinimizer f a i‖ := by
            rw [hsum_split]

/-- Second unrolled bound in Equation `\eqref{TE_recursive}`:
`TE(t) ≤ α^t ‖w_0 - w̄*_1‖ + ∑_{i=1}^{t-1} α^{t-i} ‖w̄*_{i+1} - w̄*_i‖` for all `t ≥ 1`. -/
theorem trackingError_le_unrolled {d : ℕ} {μ L η : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f)
    {a : ℕ → ℕ → ℝ} (ha : IsTemporalWeightSchedule a)
    (hη0 : 0 < η) (hη : η ≤ 2 / (μ + L)) (E : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) :
    trackingError f a η E w₀ t ≤
      contractionFactor μ η E ^ t * ‖w₀ - globalMinimizer f a 1‖ +
        ∑ i ∈ Finset.Icc 1 (t - 1),
          contractionFactor μ η E ^ (t - i) *
            ‖globalMinimizer f a (i + 1) - globalMinimizer f a i‖ := by
  have h1 := trackingError_le_unrolled_one hf ha hη0 hη E w₀ ht
  have h0 := trackingError_succ_le_of_step hf ha hη0 hη E w₀ 0
  rw [outerIterate_zero] at h0
  by_cases hsub : Subsingleton (EuclideanSpace ℝ (Fin d))
  · have hlhs : trackingError f a η E w₀ t = 0 := by
      rw [trackingError_apply,
        Subsingleton.elim (outerIterate f a η E w₀ t) (globalMinimizer f a t), sub_self, norm_zero]
    have hw0 : ‖w₀ - globalMinimizer f a 1‖ = 0 := by
      rw [Subsingleton.elim w₀ (globalMinimizer f a 1), sub_self, norm_zero]
    have hsum : ∑ i ∈ Finset.Icc 1 (t - 1), contractionFactor μ η E ^ (t - i) *
        ‖globalMinimizer f a (i + 1) - globalMinimizer f a i‖ = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Subsingleton.elim (globalMinimizer f a (i + 1)) (globalMinimizer f a i),
        sub_self, norm_zero, mul_zero]
    rw [hlhs, hw0, hsum, mul_zero, add_zero]
  · have : Nontrivial (EuclideanSpace ℝ (Fin d)) := not_subsingleton_iff_nontrivial.1 hsub
    have hμL : μ ≤ L :=
      (hf.strongConvexOn (by omega : 1 ≤ 1)).le_of_hasLipschitzGrad
        (hf.hasLipschitzGrad (by omega : 1 ≤ 1))
    set α := contractionFactor μ η E
    have hα_nonneg : 0 ≤ α := contractionFactor_nonneg hf.μ_pos hμL hη0 hη E
    have hinit : α ^ (t - 1) * trackingError f a η E w₀ 1 ≤
        α ^ t * ‖w₀ - globalMinimizer f a 1‖ := by
      calc
        α ^ (t - 1) * trackingError f a η E w₀ 1
          ≤ α ^ (t - 1) * (α * ‖w₀ - globalMinimizer f a 1‖) :=
            mul_le_mul_of_nonneg_left h0 (pow_nonneg hα_nonneg _)
        _ = α ^ ((t - 1) + 1) * ‖w₀ - globalMinimizer f a 1‖ := by rw [pow_succ']; ring
        _ = α ^ t * ‖w₀ - globalMinimizer f a 1‖ := by
            have hexp : t - 1 + 1 = t := by omega
            rw [hexp]
    exact h1.trans (add_le_add_left hinit _)

/-- General minimizer drift bound (`\eqref{minimizer_drift}`):
`‖w̄*_{i+1} - w̄*_i‖ ≤ (1 / μ) * ‖∇F_{i+1}(w̄*_i)‖` for all `i ≥ 1`. -/
theorem norm_globalMinimizer_sub_le {d : ℕ} {μ L : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f)
    {a : ℕ → ℕ → ℝ} (ha : IsTemporalWeightSchedule a) {i : ℕ} (hi : 1 ≤ i) :
    ‖globalMinimizer f a (i + 1) - globalMinimizer f a i‖ ≤
      (1 / μ) * ‖gradient (weightedObjective f a (i + 1)) (globalMinimizer f a i)‖ := by
  have hi1 : 1 ≤ i + 1 := by omega
  have hconv := weightedObjective_strongConvexOn hf ha hi1
  have hsmooth := weightedObjective_hasLipschitzGrad hf ha hi1
  have hgrad0 := gradient_globalMinimizer_eq_zero hf ha hi1
  have hmono := TauCeti.mul_norm_le_norm_grad_sub_of_strongConvexOn hconv
    hsmooth.hasFDerivAt (globalMinimizer f a (i + 1)) (globalMinimizer f a i)
  rw [hgrad0, zero_sub, norm_neg] at hmono
  calc
    ‖globalMinimizer f a (i + 1) - globalMinimizer f a i‖
      ≤ ‖gradient (weightedObjective f a (i + 1)) (globalMinimizer f a i)‖ / μ :=
        (le_div_iff₀' hf.μ_pos).mpr hmono
    _ = (1 / μ) * ‖gradient (weightedObjective f a (i + 1)) (globalMinimizer f a i)‖ := by ring

end GeneralRecurrence

end Papers.arxiv_2510_13052

end
