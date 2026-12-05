module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laszlo Gacsi, Max H. Cohen, Tamas G.
   Molnar, "Activated Backstepping with Control Barrier Functions for the Safe Navigation of
   Automated Vehicles", arXiv:2508.20822 (v1), https://arxiv.org/abs/2508.20822, DOI:
   https://doi.org/10.1109/LCSYS.2025.3577096. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20822.ControlBarrier
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Weighted QP and Smooth Half-Sontag Safety Filters

Formalizes the safety-filter constructions in Section II.A of Gacsi, Cohen, and Molnar
(`arXiv:2508.20822v1`):

1. **Diagonal-weighted norms and CBF gradient vector** (`weightedInner`, `weightedNormSq`,
   `cbfGradientVec`): weighted inner product and quadratic norm `‖u‖^2_Γ = u^T Γ u`, and
   `b(x) = Γ⁻¹ L_g h(x)^T`.
2. **Closed-form weighted QP safety filter** (`lambdaQP`, `qpSafetyFilter`,
   `IsWeightedSafetyFilterMinimizer`, `qpSafetyFilter_feasible`, `qpSafetyFilter_minimizer`,
   `qpSafetyFilter_one_eq_affineSafetyFilter`): exact solution of (`eq:QP`–`eq:lambda_QP`),
   uniqueness, and equivalence with `Dynamics.affineSafetyFilter` when `Γ = 1`.
3. **Smooth half-Sontag safety filter** (`lambdaSmooth`, `smoothSafetyFilter`,
   `contDiffOn_lambdaSmooth`, `smoothSafetyFilter_strict`, `tendsto_lambdaSmooth_zero`):
   `C^∞` regularity on `{(a, b) | 0 < a ∨ 0 < b}`, strict CBF satisfaction (`eq:lambda_smooth`),
   and recovery of `lambdaQP` as `σ → 0⁺`.

## Main declarations

* `Papers.arxiv_2508_20822.weightedNormSq`, `Papers.arxiv_2508_20822.cbfGradientVec`
* `Papers.arxiv_2508_20822.lambdaQP`, `Papers.arxiv_2508_20822.qpSafetyFilter`,
  `Papers.arxiv_2508_20822.IsWeightedSafetyFilterMinimizer`,
  `Papers.arxiv_2508_20822.qpSafetyFilter_feasible`,
  `Papers.arxiv_2508_20822.qpSafetyFilter_minimizer`,
  `Papers.arxiv_2508_20822.qpSafetyFilter_one_eq_affineSafetyFilter`
* `Papers.arxiv_2508_20822.lambdaSmooth`, `Papers.arxiv_2508_20822.smoothSafetyFilter`,
  `Papers.arxiv_2508_20822.contDiffOn_lambdaSmooth`,
  `Papers.arxiv_2508_20822.smoothSafetyFilter_strict`,
  `Papers.arxiv_2508_20822.tendsto_lambdaSmooth_zero`

## Source correspondence

* `lcss_cdc_2025.tex` (`arXiv:2508.20822v1`, Section II.A):
  - `\label{eq:QP}`, `\label{eq:lambda_QP}`:
    `weightedNormSq`, `cbfGradientVec`, `lambdaQP`, `qpSafetyFilter`,
    `IsWeightedSafetyFilterMinimizer`, `qpSafetyFilter_feasible`, `qpSafetyFilter_minimizer`.
  - `\label{eq:lambda_smooth}`: `lambdaSmooth`, `smoothSafetyFilter`,
    `contDiffOn_lambdaSmooth`, `smoothSafetyFilter_strict`, `tendsto_lambdaSmooth_zero`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2508_20822

section SafetyFilters

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Diagonal-weighted inner product `∑ i, Γ i * u i * v i` for `Γ : Fin m → ℝ`. -/
def weightedInner {m : ℕ} (Γ : Fin m → ℝ) (u v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i : Fin m, Γ i * u i * v i

theorem weightedInner_def {m : ℕ} (Γ : Fin m → ℝ) (u v : EuclideanSpace ℝ (Fin m)) :
    weightedInner Γ u v = ∑ i : Fin m, Γ i * u i * v i := by rfl

/-- Diagonal-weighted squared norm `‖u‖^2_Γ = ∑ i, Γ i * (u i)^2` (`eq:QP`). -/
def weightedNormSq {m : ℕ} (Γ : Fin m → ℝ) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i : Fin m, Γ i * u i ^ 2

theorem weightedNormSq_def {m : ℕ} (Γ : Fin m → ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    weightedNormSq Γ u = ∑ i : Fin m, Γ i * u i ^ 2 := by rfl

@[simp, grind =]
theorem weightedNormSq_one {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    weightedNormSq (fun _ ↦ 1) u = ‖u‖ ^ 2 := by
  rw [weightedNormSq_def, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Nonnegativity of `weightedNormSq Γ u` when all weights `Γ i` are positive. -/
theorem weightedNormSq_nonneg {m : ℕ} {Γ : Fin m → ℝ} (hΓ : ∀ i, 0 < Γ i)
    (u : EuclideanSpace ℝ (Fin m)) : 0 ≤ weightedNormSq Γ u :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hΓ i).le (sq_nonneg _)

/-- Positive definiteness of `weightedNormSq Γ` when all weights `Γ i` are positive. -/
theorem weightedNormSq_eq_zero_iff {m : ℕ} {Γ : Fin m → ℝ} (hΓ : ∀ i, 0 < Γ i)
    {u : EuclideanSpace ℝ (Fin m)} : weightedNormSq Γ u = 0 ↔ u = 0 := by
  rw [weightedNormSq_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ mul_nonneg (hΓ i).le (sq_nonneg _))]
  constructor
  · intro h0
    ext i
    have hi : Γ i * u i ^ 2 = 0 := h0 i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi with hΓ0 | hu2
    · exact absurd hΓ0 (hΓ i).ne'
    · exact sq_eq_zero_iff.mp hu2
  · rintro rfl i _
    simp

private lemma weightedNormSq_add {m : ℕ} (Γ : Fin m → ℝ) (u v : EuclideanSpace ℝ (Fin m)) :
    weightedNormSq Γ (u + v) =
      weightedNormSq Γ u + 2 * weightedInner Γ u v + weightedNormSq Γ v := by
  simp only [weightedNormSq_def, weightedInner_def, PiLp.add_apply, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Weighted CBF gradient vector `b(x) = Γ⁻¹ L_g h(x)^T` in `EuclideanSpace ℝ (Fin m)`
(`eq:safetyfilter`). -/
noncomputable def cbfGradientVec {m : ℕ} (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E)
    (h : E → ℝ) (Γ : Fin m → ℝ) (x : E) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ (Γ i)⁻¹ * (fderiv ℝ h x).comp (g x) (EuclideanSpace.single i 1)

theorem cbfGradientVec_def {m : ℕ} (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E)
    (h : E → ℝ) (Γ : Fin m → ℝ) (x : E) :
    cbfGradientVec g h Γ x =
      WithLp.toLp 2 fun i ↦ (Γ i)⁻¹ * (fderiv ℝ h x).comp (g x) (EuclideanSpace.single i 1) := by
  rfl

@[simp, grind =]
theorem cbfGradientVec_apply {m : ℕ} (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E)
    (h : E → ℝ) (Γ : Fin m → ℝ) (x : E) (i : Fin m) :
    cbfGradientVec g h Γ x i = (Γ i)⁻¹ * (fderiv ℝ h x).comp (g x) (EuclideanSpace.single i 1) := by
  rfl

/-- `weightedInner Γ (cbfGradientVec g h Γ x) u = (fderiv ℝ h x ∘SL g x) u` (`eq:safetyfilter`). -/
theorem weightedInner_cbfGradientVec {m : ℕ} {g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E}
    {h : E → ℝ} {Γ : Fin m → ℝ} (hΓ : ∀ i, 0 < Γ i) (x : E) (u : EuclideanSpace ℝ (Fin m)) :
    weightedInner Γ (cbfGradientVec g h Γ x) u = (fderiv ℝ h x).comp (g x) u := by
  rw [weightedInner_def]
  have hu_sum : u = ∑ i : Fin m, u i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv_rhs => rw [hu_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, cbfGradientVec_apply]
  have hΓi : Γ i ≠ 0 := (hΓ i).ne'
  calc Γ i * ((Γ i)⁻¹ * (fderiv ℝ h x).comp (g x) (EuclideanSpace.single i 1)) * u i
      = (Γ i * (Γ i)⁻¹) * (u i * (fderiv ℝ h x).comp (g x) (EuclideanSpace.single i 1)) := by ring
    _ = u i * (fderiv ℝ h x).comp (g x) (EuclideanSpace.single i 1) := by
        rw [mul_inv_cancel₀ hΓi, one_mul]

/-- `cbfGradientVec g h Γ x = 0 ↔ (fderiv ℝ h x).comp (g x) = 0`. -/
theorem cbfGradientVec_eq_zero_iff {m : ℕ} {g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E}
    {h : E → ℝ} {Γ : Fin m → ℝ} (hΓ : ∀ i, 0 < Γ i) (x : E) :
    cbfGradientVec g h Γ x = 0 ↔ (fderiv ℝ h x).comp (g x) = 0 := by
  constructor
  · intro hb0
    refine ContinuousLinearMap.ext fun u ↦ ?_
    rw [← weightedInner_cbfGradientVec hΓ x u, hb0]
    simp [weightedInner_def]
  · intro h0
    ext i
    simp [h0]

/-- QP safety-filter multiplier `λ(a, b)` (`eq:lambda_QP`). -/
noncomputable def lambdaQP (a b : ℝ) : ℝ :=
  if b ≤ 0 then 0 else max 0 (-a / b)

theorem lambdaQP_def (a b : ℝ) :
    lambdaQP a b = if b ≤ 0 then 0 else max 0 (-a / b) := by rfl

@[simp, grind =]
theorem lambdaQP_of_nonpos {a b : ℝ} (hb : b ≤ 0) : lambdaQP a b = 0 := by
  rw [lambdaQP_def, ite_eq_left]
  exact hb

@[simp, grind =]
theorem lambdaQP_of_pos {a b : ℝ} (hb : 0 < b) : lambdaQP a b = max 0 (-a / b) := by
  rw [lambdaQP_def, ite_eq_right]
  exact not_le.mpr hb

/-- Closed-form weighted QP safety-filter controller (`eq:QP`–`eq:lambda_QP`). -/
noncomputable def qpSafetyFilter {m : ℕ} (f : E → E) (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E)
    (h : E → ℝ) (Γ : Fin m → ℝ) (α : ℝ → ℝ) (k_d : E → EuclideanSpace ℝ (Fin m)) (x : E) :
    EuclideanSpace ℝ (Fin m) :=
  k_d x + lambdaQP (dotH f g h x (k_d x) + α (h x))
    (weightedNormSq Γ (cbfGradientVec g h Γ x)) • cbfGradientVec g h Γ x

theorem qpSafetyFilter_def {m : ℕ} (f : E → E) (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E)
    (h : E → ℝ) (Γ : Fin m → ℝ) (α : ℝ → ℝ) (k_d : E → EuclideanSpace ℝ (Fin m)) (x : E) :
    qpSafetyFilter f g h Γ α k_d x =
      k_d x + lambdaQP (dotH f g h x (k_d x) + α (h x))
        (weightedNormSq Γ (cbfGradientVec g h Γ x)) • cbfGradientVec g h Γ x := by rfl

/-- Pointwise weighted-QP minimizer predicate (`eq:QP`). -/
def IsWeightedSafetyFilterMinimizer {m : ℕ} (f : E → E)
    (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E) (h : E → ℝ) (Γ : Fin m → ℝ) (α : ℝ → ℝ)
    (k_d : E → EuclideanSpace ℝ (Fin m)) (x : E) (uStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  -α (h x) ≤ dotH f g h x uStar ∧
    ∀ u : EuclideanSpace ℝ (Fin m), -α (h x) ≤ dotH f g h x u →
      weightedNormSq Γ (uStar - k_d x) ≤ weightedNormSq Γ (u - k_d x)

theorem isWeightedSafetyFilterMinimizer_def {m : ℕ} (f : E → E)
    (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E) (h : E → ℝ) (Γ : Fin m → ℝ) (α : ℝ → ℝ)
    (k_d : E → EuclideanSpace ℝ (Fin m)) (x : E) (uStar : EuclideanSpace ℝ (Fin m)) :
    IsWeightedSafetyFilterMinimizer f g h Γ α k_d x uStar =
      (-α (h x) ≤ dotH f g h x uStar ∧
        ∀ u : EuclideanSpace ℝ (Fin m), -α (h x) ≤ dotH f g h x u →
          weightedNormSq Γ (uStar - k_d x) ≤ weightedNormSq Γ (u - k_d x)) := by rfl

private lemma weightedInner_cbfGradientVec_self {m : ℕ}
    {g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E} {h : E → ℝ} {Γ : Fin m → ℝ}
    (x : E) :
    weightedInner Γ (cbfGradientVec g h Γ x) (cbfGradientVec g h Γ x) =
      weightedNormSq Γ (cbfGradientVec g h Γ x) := by
  simp only [weightedInner_def, weightedNormSq_def, sq, mul_assoc]

/-- Feasibility of `qpSafetyFilter`: whenever either nominal `k_d x` is safe or
`L_g h(x) ≠ 0`, `qpSafetyFilter` satisfies the safety constraint `-α(h(x)) ≤ dotH`. -/
theorem qpSafetyFilter_feasible {m : ℕ} (f : E → E)
    (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E) (h : E → ℝ) {Γ : Fin m → ℝ}
    (hΓ : ∀ i, 0 < Γ i) (α : ℝ → ℝ) (k_d : E → EuclideanSpace ℝ (Fin m)) (x : E)
    (hfeas : -α (h x) ≤ dotH f g h x (k_d x) ∨ (fderiv ℝ h x).comp (g x) ≠ 0) :
    -α (h x) ≤ dotH f g h x (qpSafetyFilter f g h Γ α k_d x) := by
  set a : ℝ := dotH f g h x (k_d x) + α (h x)
  set b_vec : EuclideanSpace ℝ (Fin m) := cbfGradientVec g h Γ x
  set B : ℝ := weightedNormSq Γ b_vec
  have hB_nonneg : 0 ≤ B := weightedNormSq_nonneg hΓ b_vec
  have hdot : dotH f g h x (qpSafetyFilter f g h Γ α k_d x) + α (h x) =
      a + lambdaQP a B * B := by
    rw [qpSafetyFilter_def, dotH_def, map_add, map_smul, smul_eq_mul,
      ← weightedInner_cbfGradientVec hΓ x b_vec, weightedInner_cbfGradientVec_self]
    simp only [a, dotH_def, b_vec, B]
    ring
  rw [← sub_nonneg, sub_neg_eq_add, hdot]
  rcases eq_or_lt_of_le hB_nonneg with hB0 | hB_pos
  · have hb0 : b_vec = 0 := (weightedNormSq_eq_zero_iff hΓ).mp hB0.symm
    have hcomp0 : (fderiv ℝ h x).comp (g x) = 0 := (cbfGradientVec_eq_zero_iff hΓ x).mp hb0
    have ha0 : 0 ≤ a := by
      rcases hfeas with hnom | hne
      · linarith
      · exact absurd hcomp0 hne
    rw [← hB0, lambdaQP_of_nonpos le_rfl, zero_mul, add_zero]
    exact ha0
  · rw [lambdaQP_of_pos hB_pos]
    rcases le_total a 0 with ha | ha
    · rw [max_eq_right (div_nonneg (neg_nonneg.mpr ha) hB_pos.le),
        div_mul_cancel₀ _ hB_pos.ne', add_neg_cancel]
    · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hB_pos.le),
        zero_mul, add_zero]
      exact ha

/-- Optimality and uniqueness of `qpSafetyFilter` (`eq:QP`–`eq:lambda_QP`). -/
theorem qpSafetyFilter_minimizer {m : ℕ} (f : E → E)
    (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E) (h : E → ℝ) {Γ : Fin m → ℝ}
    (hΓ : ∀ i, 0 < Γ i) (α : ℝ → ℝ) (k_d : E → EuclideanSpace ℝ (Fin m)) (x : E)
    (hfeas : -α (h x) ≤ dotH f g h x (k_d x) ∨ (fderiv ℝ h x).comp (g x) ≠ 0) :
    IsWeightedSafetyFilterMinimizer f g h Γ α k_d x (qpSafetyFilter f g h Γ α k_d x) ∧
      ∀ u, IsWeightedSafetyFilterMinimizer f g h Γ α k_d x u →
        u = qpSafetyFilter f g h Γ α k_d x := by
  set uStar := qpSafetyFilter f g h Γ α k_d x
  set a : ℝ := dotH f g h x (k_d x) + α (h x)
  set b_vec : EuclideanSpace ℝ (Fin m) := cbfGradientVec g h Γ x
  set B : ℝ := weightedNormSq Γ b_vec
  have hdot_u : ∀ u, dotH f g h x u + α (h x) = a + weightedInner Γ b_vec (u - k_d x) := by
    intro u
    rw [weightedInner_cbfGradientVec hΓ, map_sub]
    simp only [a, dotH_def]
    ring
  have horth : ∀ u, -α (h x) ≤ dotH f g h x u →
      0 ≤ weightedInner Γ (u - uStar) (uStar - k_d x) := by
    intro u hu
    have hdu : 0 ≤ a + weightedInner Γ b_vec (u - k_d x) := by
      rw [← hdot_u u]; linarith
    by_cases hB0 : B ≤ 0
    · have huStar : uStar = k_d x := by
        simp [uStar, qpSafetyFilter_def, lambdaQP_of_nonpos hB0, b_vec, B]
      rw [huStar, sub_self]
      simp [weightedInner_def]
    · have hB_pos : 0 < B := lt_of_not_ge hB0
      rcases le_or_gt 0 a with ha | ha
      · have hlam0 : lambdaQP a B = 0 := by
          rw [lambdaQP_of_pos hB_pos]
          exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hB_pos.le)
        have huStar : uStar = k_d x := by
          simp [uStar, qpSafetyFilter_def, hlam0, a, b_vec, B]
        rw [huStar, sub_self]
        simp [weightedInner_def]
      · have hlam : lambdaQP a B = -a / B := by
          rw [lambdaQP_of_pos hB_pos]
          exact max_eq_right (div_nonneg (neg_nonneg.mpr ha.le) hB_pos.le)
        have hdiff : uStar - k_d x = (-a / B) • b_vec := by
          simp [uStar, qpSafetyFilter_def, hlam, a, b_vec, B]
        have hinner_b : weightedInner Γ b_vec (uStar - k_d x) = -a := by
          rw [hdiff]
          simp only [weightedInner_def, PiLp.smul_apply, smul_eq_mul]
          have hsum : (∑ i : Fin m, Γ i * b_vec i * ((-a / B) * b_vec i)) =
              (-a / B) * weightedNormSq Γ b_vec := by
            rw [weightedNormSq_def, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
          rw [hsum]
          change (-a / B) * B = -a
          exact div_mul_cancel₀ _ hB_pos.ne'
        have hinner_diff : weightedInner Γ (u - uStar) b_vec =
            weightedInner Γ b_vec (u - k_d x) - weightedInner Γ b_vec (uStar - k_d x) := by
          simp only [weightedInner_def, PiLp.sub_apply, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        have hpos_coef : 0 < -a / B := div_pos (neg_pos.mpr ha) hB_pos
        rw [hdiff]
        have hscale : weightedInner Γ (u - uStar) ((-a / B) • b_vec) =
            (-a / B) * weightedInner Γ (u - uStar) b_vec := by
          simp only [weightedInner_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [hscale, hinner_diff, hinner_b]
        exact mul_nonneg hpos_coef.le (by linarith)
  have hmin : IsWeightedSafetyFilterMinimizer f g h Γ α k_d x uStar := by
    refine ⟨qpSafetyFilter_feasible f g h hΓ α k_d x hfeas, fun u hu ↦ ?_⟩
    have hsplit : u - k_d x = (u - uStar) + (uStar - k_d x) := by abel
    rw [hsplit, weightedNormSq_add]
    have h1 := weightedNormSq_nonneg hΓ (u - uStar)
    have h2 := horth u hu
    linarith
  refine ⟨hmin, fun u hu ↦ ?_⟩
  have hsplit : u - k_d x = (u - uStar) + (uStar - k_d x) := by abel
  have hle := hu.2 uStar hmin.1
  rw [hsplit, weightedNormSq_add] at hle
  have h2 := horth u hu.1
  have hnonneg := weightedNormSq_nonneg hΓ (u - uStar)
  have hzero : weightedNormSq Γ (u - uStar) = 0 := le_antisymm (by linarith) hnonneg
  exact sub_eq_zero.mp ((weightedNormSq_eq_zero_iff hΓ).mp hzero)

/-- Unweighted (`Γ = 1`) specialization of `qpSafetyFilter` coincides with
`Dynamics.affineSafetyFilter` from `PaperLib.Optimization.Control.ControlBarrier`. -/
theorem qpSafetyFilter_one_eq_affineSafetyFilter {m : ℕ}
    (f : E → E) (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E) (h : E → ℝ) (α : ℝ → ℝ)
    (k_d : E → EuclideanSpace ℝ (Fin m)) (x : E) :
    qpSafetyFilter f g h (fun _ ↦ 1) α k_d x =
      Dynamics.affineSafetyFilter f g h 0 α k_d x := by
  have hΓ1 : ∀ _ : Fin m, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  set b_vec := cbfGradientVec g h (fun _ ↦ 1) x
  have ha_eq : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
      ((fderiv ℝ h x).comp (g x)) = b_vec := by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [InnerProductSpace.toDual_symm_apply, ← weightedInner_cbfGradientVec hΓ1 x w]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, weightedInner_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [b_vec, mul_comm]
  rw [Dynamics.affineSafetyFilter_def, ha_eq]
  have hinner_eq : (-Dynamics.lieDeriv f h x + ‖fderiv ℝ h x‖ * 0 - α (h x)) -
      inner ℝ b_vec (k_d x) = -(dotH f g h x (k_d x) + α (h x)) := by
    have hcomp := congrArg (fun u ↦ inner ℝ u (k_d x)) ha_eq
    rw [InnerProductSpace.toDual_symm_apply] at hcomp
    rw [← hcomp, dotH_def]
    ring
  rw [qpSafetyFilter_def, weightedNormSq_one]
  change k_d x + lambdaQP (dotH f g h x (k_d x) + α (h x)) (‖b_vec‖ ^ 2) • b_vec = _
  by_cases hle : -Dynamics.lieDeriv f h x + ‖fderiv ℝ h x‖ * 0 - α (h x) ≤
      inner ℝ b_vec (k_d x)
  · rw [Dynamics.halfspaceProj_of_le hle]
    have ha_nonneg : 0 ≤ dotH f g h x (k_d x) + α (h x) := by linarith
    by_cases hB0 : ‖b_vec‖ ^ 2 ≤ 0
    · rw [lambdaQP_of_nonpos hB0, zero_smul, add_zero]
    · have hB_pos : 0 < ‖b_vec‖ ^ 2 := lt_of_not_ge hB0
      rw [lambdaQP_of_pos hB_pos, max_eq_left (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr ha_nonneg) hB_pos.le), zero_smul, add_zero]
  · rw [Dynamics.halfspaceProj_def]
    split_ifs with hnot
    · exact absurd hnot hle
    · rw [hinner_eq]
      have ha_neg : dotH f g h x (k_d x) + α (h x) < 0 := by linarith
      by_cases hB0 : ‖b_vec‖ ^ 2 ≤ 0
      · have hb_zero : b_vec = 0 := by
          have hsq0 : ‖b_vec‖ ^ 2 = 0 := le_antisymm hB0 (sq_nonneg _)
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
        simp [hb_zero]
      · have hB_pos : 0 < ‖b_vec‖ ^ 2 := lt_of_not_ge hB0
        rw [lambdaQP_of_pos hB_pos, max_eq_right (div_nonneg (neg_nonneg.mpr ha_neg.le) hB_pos.le)]

/-- Smooth half-Sontag multiplier `λ(a, b)` with parameter `σ > 0` (`eq:lambda_smooth`). -/
noncomputable def lambdaSmooth (σ a b : ℝ) : ℝ :=
  if b = 0 then 0 else (-a + Real.sqrt (a ^ 2 + σ * b ^ 2)) / (2 * b)

theorem lambdaSmooth_def (σ a b : ℝ) :
    lambdaSmooth σ a b =
      if b = 0 then 0 else (-a + Real.sqrt (a ^ 2 + σ * b ^ 2)) / (2 * b) := by rfl

@[simp, grind =]
theorem lambdaSmooth_zero_right (σ a : ℝ) : lambdaSmooth σ a 0 = 0 := by
  rw [lambdaSmooth_def, ite_eq_left]
  rfl

@[simp, grind =]
theorem lambdaSmooth_of_ne_zero {σ a b : ℝ} (hb : b ≠ 0) :
    lambdaSmooth σ a b = (-a + Real.sqrt (a ^ 2 + σ * b ^ 2)) / (2 * b) := by
  rw [lambdaSmooth_def, ite_eq_right]
  exact hb

/-- Rationalized form of `lambdaSmooth` valid for all `(a, b)` with `0 < a` (including `b = 0`). -/
theorem lambdaSmooth_eq_div_of_pos {σ a b : ℝ} (hσ : 0 ≤ σ) (ha : 0 < a) :
    lambdaSmooth σ a b = (σ * b) / (2 * (a + Real.sqrt (a ^ 2 + σ * b ^ 2))) := by
  by_cases hb : b = 0
  · subst hb; simp
  · rw [lambdaSmooth_of_ne_zero hb]
    have hrad_pos : 0 < a ^ 2 + σ * b ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos ha)
      (mul_nonneg hσ (sq_nonneg b))
    have hden_pos : 0 < a + Real.sqrt (a ^ 2 + σ * b ^ 2) :=
      add_pos ha (Real.sqrt_pos.mpr hrad_pos)
    have hsq : Real.sqrt (a ^ 2 + σ * b ^ 2) ^ 2 = a ^ 2 + σ * b ^ 2 :=
      Real.sq_sqrt hrad_pos.le
    field_simp [hb, hden_pos.ne']
    nlinarith [hsq]

/-- Smoothness (`C^∞`) of `(a, b) ↦ lambdaSmooth σ a b` on the open domain
`{(a, b) | 0 < a ∨ 0 < b}` for `σ > 0` (`eq:lambda_smooth`). -/
theorem contDiffOn_lambdaSmooth {σ : ℝ} (hσ : 0 < σ) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ lambdaSmooth σ p.1 p.2)
      {p : ℝ × ℝ | 0 < p.1 ∨ 0 < p.2} := by
  intro p hp
  have hopen1 : IsOpen {q : ℝ × ℝ | 0 < q.1} := isOpen_lt continuous_const continuous_fst
  have hopen2 : IsOpen {q : ℝ × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
  rcases hp with hp1 | hp2
  · have hF : ContDiffOn ℝ ⊤
        (fun q : ℝ × ℝ ↦ (σ * q.2) / (2 * (q.1 + Real.sqrt (q.1 ^ 2 + σ * q.2 ^ 2))))
        {q : ℝ × ℝ | 0 < q.1} := by
      have hrad : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + σ * q.2 ^ 2) {q | 0 < q.1} :=
        ((contDiff_fst.pow 2).add (contDiff_const.mul (contDiff_snd.pow 2))).contDiffOn
      have hsqrt : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ Real.sqrt (q.1 ^ 2 + σ * q.2 ^ 2))
          {q | 0 < q.1} :=
        hrad.sqrt fun q hq ↦ ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hq)
          (mul_nonneg hσ.le (sq_nonneg _)))
      have hden : ContDiffOn ℝ ⊤
          (fun q : ℝ × ℝ ↦ 2 * (q.1 + Real.sqrt (q.1 ^ 2 + σ * q.2 ^ 2))) {q | 0 < q.1} :=
        contDiffOn_const.mul (contDiff_fst.contDiffOn.add hsqrt)
      exact (contDiff_const.mul contDiff_snd).contDiffOn.div hden fun q (hq : 0 < q.1) ↦ by
        have hpos : 0 < q.1 + Real.sqrt (q.1 ^ 2 + σ * q.2 ^ 2) :=
          add_pos_of_pos_of_nonneg hq (Real.sqrt_nonneg _)
        linarith
    have heq : (fun q : ℝ × ℝ ↦ lambdaSmooth σ q.1 q.2) =ᶠ[𝓝 p]
        fun q : ℝ × ℝ ↦ (σ * q.2) / (2 * (q.1 + Real.sqrt (q.1 ^ 2 + σ * q.2 ^ 2))) :=
      Filter.eventuallyEq_of_mem (hopen1.mem_nhds hp1) fun q hq ↦
        lambdaSmooth_eq_div_of_pos hσ.le hq
    exact ((hF.contDiffAt (hopen1.mem_nhds hp1)).congr_of_eventuallyEq heq).contDiffWithinAt
  · have hG : ContDiffOn ℝ ⊤
        (fun q : ℝ × ℝ ↦ (-q.1 + Real.sqrt (q.1 ^ 2 + σ * q.2 ^ 2)) / (2 * q.2))
        {q : ℝ × ℝ | 0 < q.2} := by
      have hrad : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + σ * q.2 ^ 2) {q | 0 < q.2} :=
        ((contDiff_fst.pow 2).add (contDiff_const.mul (contDiff_snd.pow 2))).contDiffOn
      have hsqrt : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ Real.sqrt (q.1 ^ 2 + σ * q.2 ^ 2))
          {q | 0 < q.2} :=
        hrad.sqrt fun q hq ↦ ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _)
          (mul_pos hσ (sq_pos_of_pos hq)))
      exact (contDiff_fst.neg.contDiffOn.add hsqrt).div
        (contDiff_const.mul contDiff_snd).contDiffOn fun q (hq : 0 < q.2) ↦ by linarith
    have heq : (fun q : ℝ × ℝ ↦ lambdaSmooth σ q.1 q.2) =ᶠ[𝓝 p]
        fun q : ℝ × ℝ ↦ (-q.1 + Real.sqrt (q.1 ^ 2 + σ * q.2 ^ 2)) / (2 * q.2) :=
      Filter.eventuallyEq_of_mem (hopen2.mem_nhds hp2) fun q hq ↦
        lambdaSmooth_of_ne_zero (ne_of_gt hq)
    exact ((hG.contDiffAt (hopen2.mem_nhds hp2)).congr_of_eventuallyEq heq).contDiffWithinAt

/-- Pointwise limit of the half-Sontag multiplier `lambdaSmooth σ a b` as `σ → 0⁺` recovers
`lambdaQP a b` (`eq:lambda_smooth` → `eq:lambda_QP`). -/
theorem tendsto_lambdaSmooth_zero {a b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun σ : ℝ ↦ lambdaSmooth σ a b) (𝓝[>] 0) (𝓝 (lambdaQP a b)) := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp
  · rw [lambdaQP_of_pos hb_pos]
    have hev : (fun σ : ℝ ↦ lambdaSmooth σ a b) =ᶠ[𝓝[>] 0]
        fun σ : ℝ ↦ (-a + Real.sqrt (a ^ 2 + σ * b ^ 2)) / (2 * b) :=
      Eventually.of_forall fun _ ↦ lambdaSmooth_of_ne_zero hb_pos.ne'
    refine Tendsto.congr' hev.symm ?_
    have hcont : Continuous fun σ : ℝ ↦ (-a + Real.sqrt (a ^ 2 + σ * b ^ 2)) / (2 * b) := by
      fun_prop
    have h0 : (-a + Real.sqrt (a ^ 2 + 0 * b ^ 2)) / (2 * b) = max 0 (-a / b) := by
      rw [zero_mul, add_zero, Real.sqrt_sq_eq_abs]
      rcases le_total 0 a with ha | ha
      · rw [abs_of_nonneg ha, neg_add_cancel, zero_div,
          max_eq_left (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hb_pos.le)]
      · rw [abs_of_nonpos ha, max_eq_right (div_nonneg (neg_nonneg.mpr ha) hb_pos.le)]
        ring
    exact h0 ▸ (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

/-- Smooth half-Sontag safety-filter controller (`eq:safetyfilter` + `eq:lambda_smooth`). -/
noncomputable def smoothSafetyFilter {m : ℕ} (f : E → E)
    (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E) (h : E → ℝ) (Γ : Fin m → ℝ) (α : ℝ → ℝ)
    (σ : ℝ) (k_d : E → EuclideanSpace ℝ (Fin m)) (x : E) : EuclideanSpace ℝ (Fin m) :=
  k_d x + lambdaSmooth σ (dotH f g h x (k_d x) + α (h x))
    (weightedNormSq Γ (cbfGradientVec g h Γ x)) • cbfGradientVec g h Γ x

theorem smoothSafetyFilter_def {m : ℕ} (f : E → E) (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E)
    (h : E → ℝ) (Γ : Fin m → ℝ) (α : ℝ → ℝ) (σ : ℝ)
    (k_d : E → EuclideanSpace ℝ (Fin m)) (x : E) :
    smoothSafetyFilter f g h Γ α σ k_d x =
      k_d x + lambdaSmooth σ (dotH f g h x (k_d x) + α (h x))
        (weightedNormSq Γ (cbfGradientVec g h Γ x)) • cbfGradientVec g h Γ x := by rfl

/-- Strict CBF satisfaction (`dotH > -α(h(x))`) for `smoothSafetyFilter` with `σ > 0`
(`line 286`). -/
theorem smoothSafetyFilter_strict {m : ℕ} (f : E → E)
    (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E) (h : E → ℝ) {Γ : Fin m → ℝ}
    (hΓ : ∀ i, 0 < Γ i) (α : ℝ → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (k_d : E → EuclideanSpace ℝ (Fin m)) (x : E)
    (hcbf_pt : (fderiv ℝ h x).comp (g x) = 0 → -α (h x) < Dynamics.lieDeriv f h x) :
    -α (h x) < dotH f g h x (smoothSafetyFilter f g h Γ α σ k_d x) := by
  set a : ℝ := dotH f g h x (k_d x) + α (h x)
  set b_vec : EuclideanSpace ℝ (Fin m) := cbfGradientVec g h Γ x
  set B : ℝ := weightedNormSq Γ b_vec
  have hB_nonneg : 0 ≤ B := weightedNormSq_nonneg hΓ b_vec
  have hdot : dotH f g h x (smoothSafetyFilter f g h Γ α σ k_d x) + α (h x) =
      a + lambdaSmooth σ a B * B := by
    rw [smoothSafetyFilter_def, dotH_def, map_add, map_smul, smul_eq_mul,
      ← weightedInner_cbfGradientVec hΓ x b_vec, weightedInner_cbfGradientVec_self]
    simp only [a, dotH_def, b_vec, B]
    ring
  rw [← sub_pos, sub_neg_eq_add, hdot]
  rcases eq_or_lt_of_le hB_nonneg with hB0 | hB_pos
  · have hb0 : b_vec = 0 := (weightedNormSq_eq_zero_iff hΓ).mp hB0.symm
    have hcomp0 : (fderiv ℝ h x).comp (g x) = 0 := (cbfGradientVec_eq_zero_iff hΓ x).mp hb0
    have ha_pos : 0 < a := by
      have hstrict := hcbf_pt hcomp0
      have ha_eq : a = Dynamics.lieDeriv f h x + α (h x) := by
        simp only [a, dotH_def, hcomp0, zero_apply, add_zero]
      linarith
    rw [← hB0, lambdaSmooth_zero_right, zero_mul, add_zero]
    exact ha_pos
  · rw [lambdaSmooth_of_ne_zero hB_pos.ne']
    have hcancel : ((-a + Real.sqrt (a ^ 2 + σ * B ^ 2)) / (2 * B)) * B =
        (-a + Real.sqrt (a ^ 2 + σ * B ^ 2)) / 2 := by
      field_simp [hB_pos.ne']
    rw [hcancel]
    have hgt : |a| < Real.sqrt (a ^ 2 + σ * B ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_lt_sqrt (sq_nonneg a) ?_
      have : 0 < σ * B ^ 2 := mul_pos hσ (sq_pos_of_pos hB_pos)
      linarith
    linarith [neg_abs_le a]

end SafetyFilters

end Papers.arxiv_2508_20822
