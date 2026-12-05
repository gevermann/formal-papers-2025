module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Langmore, "Moment Expansions of the
   Energy Distance", arXiv:2505.20647 (v1), https://arxiv.org/abs/2505.20647. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Moment-Difference Operators, $C^5$ Ball Norms, and Cumulant Identities

Formalizes the cumulant-expansion identities and fifth-order Taylor remainder estimate for the
characteristic-function ratio integrand of the squared energy distance on $\mathbb{R}^d$:

1. **Moment and cumulant-difference operators and $C^5$ ball norms**:
   `meanDiff`, `covDiff`, `skewDiff`, `c5PointNorm`, and `c5BallNorm`.
2. **Characteristic function derivatives and cumulant identities at the origin**:
   partial derivatives of $\hat{\mu}$ up to order $3$ at $\omega = 0$ (`fderiv_charFun_zero`,
   `iteratedFDeriv_charFun_zero_two`, `iteratedFDeriv_charFun_zero_three`), cumulant identities
   for $W = U - V$ (`fderiv_logCharFun_diff_zero`, `iteratedFDeriv_logCharFun_diff_zero_two`,
   `iteratedFDeriv_logCharFun_diff_zero_three`, `cumulant_identities`), and radial directional
   derivatives (`iteratedDeriv_radial_logCharFun_diff_zero_one`,
   `iteratedDeriv_radial_logCharFun_diff_zero_two`,
   `iteratedDeriv_radial_logCharFun_diff_zero_three`).
3. **Taylor coefficients of $|e^{W/2} - e^{-W/2}|^2$**:
   `coshDiffSq`, `psiCoeff`, `psiCoeff_zero`–`psiCoeff_four`, `lemma_psik_values`, and
   `psiCoeff_logCharFun_diff`.
4. **Uniform fifth-order Taylor remainder bound and non-vacuity witnesses**:
   `abs_coshDiffSq_sub_taylor4_le`, `abs_coshDiffSq_sub_taylor_le`,
   `abs_coshDiffSq_sub_taylor_le_of_hermitian`, `abs_coshDiffSq_sub_taylor_le_logCharFun_diff`,
   `quadLogCharFun`, and `nonvacuity_witness_fin2`.

## Source correspondence

Formalizes Section 3.1 (Eq. `\eqref{align:cumulant-identities}`) and Section 3.4
(`Lemma 3.3`, `\label{lemma:psik-values}`, and the $C^5$ Taylor remainder estimate
supporting `\eqref{align:taylor-expansion-in-proof}`) of Ian Langmore, *Moment Expansions of
the Energy Distance*, `arXiv:2505.20647v1`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Nat ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2505_20647

/-! ### Moment and Cumulant-Difference Operators and $C^5$ Ball Norms -/

section MomentsAndC5Norms

/-- Difference of mean vectors $\mu - \nu \in \mathbb{R}^d$ between two measures on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def meanDiff {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun n ↦ (∫ x, x n ∂μ) - ∫ y, y n ∂ν)

/-- Definitional expansion of `meanDiff`. -/
theorem meanDiff_def {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    meanDiff μ ν = WithLp.toLp 2 (fun n ↦ (∫ x, x n ∂μ) - ∫ y, y n ∂ν) := rfl

/-- Coordinate evaluation of `meanDiff`. -/
@[simp, grind =]
theorem meanDiff_apply {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) (n : Fin d) :
    meanDiff μ ν n = (∫ x, x n ∂μ) - ∫ y, y n ∂ν := rfl

/-- The mean difference of a measure with itself is zero. -/
@[simp, grind =]
theorem meanDiff_self {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    meanDiff μ μ = 0 := by ext n; simp

/-- Antisymmetry of `meanDiff` in its measure arguments. -/
theorem meanDiff_comm {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    meanDiff ν μ = -meanDiff μ ν := by ext n; simp [neg_sub]

/-- Relation between `meanDiff μ ν` and Bochner integrals of the identity map. -/
theorem meanDiff_eq_integral_sub {d : ℕ} {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    meanDiff μ ν = (∫ x, x ∂μ) - ∫ y, y ∂ν := by
  ext n
  have h1 := (EuclideanSpace.proj n : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm hμ
  have h2 := (EuclideanSpace.proj n : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm hν
  exact congrArg₂ (· - ·) h1 h2

/-- Difference of covariance matrices $\mathrm{Cov}(X) - \mathrm{Cov}(Y)$ in
`Matrix (Fin d) (Fin d) ℝ` between two measures on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def covDiff {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun m n ↦
    cov[fun x ↦ x m, fun x ↦ x n; μ] - cov[fun y ↦ y m, fun y ↦ y n; ν]

/-- Definitional expansion of `covDiff`. -/
theorem covDiff_def {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    covDiff μ ν = Matrix.of fun m n ↦
      cov[fun x ↦ x m, fun x ↦ x n; μ] - cov[fun y ↦ y m, fun y ↦ y n; ν] := rfl

/-- Entrywise evaluation of `covDiff`. -/
@[simp, grind =]
theorem covDiff_apply {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) (m n : Fin d) :
    covDiff μ ν m n =
      cov[fun x ↦ x m, fun x ↦ x n; μ] - cov[fun y ↦ y m, fun y ↦ y n; ν] := rfl

/-- Symmetry of the covariance-difference matrix `covDiff μ ν`. -/
theorem covDiff_isSymm {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    (covDiff μ ν).IsSymm := by
  ext m n; simp [Matrix.transpose_apply, ProbabilityTheory.covariance_comm]

/-- The covariance difference of a measure with itself is zero. -/
@[simp, grind =]
theorem covDiff_self {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    covDiff μ μ = 0 := by ext m n; simp

/-- Antisymmetry of `covDiff` in its measure arguments. -/
theorem covDiff_comm {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    covDiff ν μ = -covDiff μ ν := by ext m n; simp [neg_sub]

/-- Difference of third central moment tensors $\kappa_{mnl}$ between two measures on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def skewDiff {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    (m n l : Fin d) : ℝ :=
  (∫ x, (x m - ∫ z, z m ∂μ) * (x n - ∫ z, z n ∂μ) * (x l - ∫ z, z l ∂μ) ∂μ) -
    (∫ y, (y m - ∫ z, z m ∂ν) * (y n - ∫ z, z n ∂ν) * (y l - ∫ z, z l ∂ν) ∂ν)

/-- Definitional expansion of `skewDiff`. -/
theorem skewDiff_def {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) (m n l : Fin d) :
    skewDiff μ ν m n l =
      (∫ x, (x m - ∫ z, z m ∂μ) * (x n - ∫ z, z n ∂μ) * (x l - ∫ z, z l ∂μ) ∂μ) -
        (∫ y, (y m - ∫ z, z m ∂ν) * (y n - ∫ z, z n ∂ν) * (y l - ∫ z, z l ∂ν) ∂ν) := rfl

/-- Symmetry of `skewDiff` under swapping the first two indices. -/
theorem skewDiff_swap_left {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) (m n l : Fin d) :
    skewDiff μ ν m n l = skewDiff μ ν n m l := by
  simp only [skewDiff_def]
  congr 1 <;> refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)

/-- Symmetry of `skewDiff` under swapping the last two indices. -/
theorem skewDiff_swap_right {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) (m n l : Fin d) :
    skewDiff μ ν m n l = skewDiff μ ν m l n := by
  simp only [skewDiff_def]
  congr 1 <;> refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)

/-- The third central moment difference of a measure with itself is zero. -/
@[simp, grind =]
theorem skewDiff_self {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (m n l : Fin d) :
    skewDiff μ μ m n l = 0 := by simp [skewDiff_def]

/-- Pointwise $C^5$ derivative sum at $\omega \in \mathbb{R}^d$, summing norms of all coordinate
partial derivatives of order $k \le 5$. -/
noncomputable def c5PointNorm {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k ∈ Finset.range 6, ∑ α : Fin k → Fin d,
    ‖iteratedFDeriv ℝ k f ω (fun m ↦ EuclideanSpace.single (α m) (1 : ℝ))‖

/-- Definitional expansion of `c5PointNorm`. -/
theorem c5PointNorm_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (ω : EuclideanSpace ℝ (Fin d)) :
    c5PointNorm f ω = ∑ k ∈ Finset.range 6, ∑ α : Fin k → Fin d,
      ‖iteratedFDeriv ℝ k f ω (fun m ↦ EuclideanSpace.single (α m) (1 : ℝ))‖ := rfl

/-- Closed-ball $C^5$ norm $\|f\|_{C^5_r} = \sup_{\|\omega\| \le r} \sum_{|\alpha| \le 5}
\|\partial^\alpha f(\omega)\|$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def c5BallNorm {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (r : ℝ) : ℝ :=
  sSup (c5PointNorm f '' Metric.closedBall 0 r)

/-- Definitional expansion of `c5BallNorm`. -/
theorem c5BallNorm_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (r : ℝ) :
    c5BallNorm f r = sSup (c5PointNorm f '' Metric.closedBall 0 r) := rfl

/-- Nonnegativity of `c5PointNorm`. -/
theorem c5PointNorm_nonneg {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (ω : EuclideanSpace ℝ (Fin d)) : 0 ≤ c5PointNorm f ω :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Nonnegativity of `c5BallNorm`. -/
theorem c5BallNorm_nonneg {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (r : ℝ) :
    0 ≤ c5BallNorm f r := Real.sSup_nonneg fun _ ⟨ω, _, h⟩ ↦ h ▸ c5PointNorm_nonneg f ω

/-- Pointwise value bound `‖f ω‖ ≤ c5PointNorm f ω`. -/
theorem norm_le_c5PointNorm {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (ω : EuclideanSpace ℝ (Fin d)) : ‖f ω‖ ≤ c5PointNorm f ω := by
  rw [c5PointNorm_def]
  refine le_trans ?_ (Finset.single_le_sum (f := fun k ↦ ∑ α : Fin k → Fin d,
    ‖iteratedFDeriv ℝ k f ω (fun m ↦ EuclideanSpace.single (α m) (1 : ℝ))‖)
    (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by decide : (0 : ℕ) ∈ Finset.range 6))
  rw [Fintype.sum_unique]; simp [iteratedFDeriv_zero_apply]

private lemma bddAbove_c5PointNorm_closedBall {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : ContDiff ℝ 5 f) (r : ℝ) : BddAbove (c5PointNorm f '' Metric.closedBall 0 r) := by
  have hsum : ∀ {ι : Type} (s : Finset ι) (g : ι → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ i ∈ s, Continuous (g i)) → Continuous (fun ω ↦ ∑ i ∈ s, g i ω) := by
    intro ι s g hg
    classical
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a s ha ih =>
      have heq : (fun ω ↦ ∑ i ∈ insert a s, g i ω) = fun ω ↦ g a ω + ∑ i ∈ s, g i ω := by
        ext ω; rw [Finset.sum_insert ha]
      rw [heq]
      exact (hg a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
  refine ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r).image ?_).bddAbove
  exact hsum (Finset.range 6)
    (fun k ω ↦ ∑ α : Fin k → Fin d,
      ‖iteratedFDeriv ℝ k f ω (fun m ↦ EuclideanSpace.single (α m) (1 : ℝ))‖) fun k hk ↦
    hsum Finset.univ
      (fun (α : Fin k → Fin d) ω ↦
        ‖iteratedFDeriv ℝ k f ω (fun m ↦ EuclideanSpace.single (α m) (1 : ℝ))‖) fun α _ ↦
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) ℂ
        (fun m ↦ EuclideanSpace.single (α m) (1 : ℝ))).continuous.comp
        (hf.continuous_iteratedFDeriv
          (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))).norm

/-- Pointwise `c5PointNorm` is bounded by `c5BallNorm` on `Metric.closedBall 0 r` when `f` is
`C^5`. -/
theorem c5PointNorm_le_c5BallNorm {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : ContDiff ℝ 5 f) {r : ℝ} {ω : EuclideanSpace ℝ (Fin d)}
    (hω : ω ∈ Metric.closedBall 0 r) : c5PointNorm f ω ≤ c5BallNorm f r :=
  le_csSup (bddAbove_c5PointNorm_closedBall hf r) ⟨ω, hω, rfl⟩

/-- Function norm bound `‖f ω‖ ≤ c5BallNorm f r` on `Metric.closedBall 0 r` when `f` is `C^5`. -/
theorem norm_le_c5BallNorm {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : ContDiff ℝ 5 f) {r : ℝ} {ω : EuclideanSpace ℝ (Fin d)}
    (hω : ω ∈ Metric.closedBall 0 r) : ‖f ω‖ ≤ c5BallNorm f r :=
  (norm_le_c5PointNorm f ω).trans (c5PointNorm_le_c5BallNorm hf hω)

/-- Lower bound `2 ≤ c5BallNorm (Complex.exp ∘ W) r + c5BallNorm (Complex.exp ∘ (-W)) r` for
`r ≥ 0` whenever `W` is `C^5` and `W 0 = 0`. -/
theorem two_le_c5BallNorm_add_exp_neg {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℂ}
    (hW : ContDiff ℝ 5 W) (hW0 : W 0 = 0) {r : ℝ} (hr : 0 ≤ r) :
    2 ≤ c5BallNorm (Complex.exp ∘ W) r + c5BallNorm (Complex.exp ∘ (-W)) r := by
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.closedBall 0 r := Metric.mem_closedBall_self hr
  have h1 : (1 : ℝ) ≤ c5BallNorm (Complex.exp ∘ W) r := by
    have hle := norm_le_c5BallNorm (Complex.contDiff_exp.comp hW) h0
    simpa [Function.comp_apply, hW0] using hle
  have hWneg : ContDiff ℝ 5 (-W) := hW.neg
  have h2 : (1 : ℝ) ≤ c5BallNorm (Complex.exp ∘ (-W)) r := by
    have hle := norm_le_c5BallNorm (Complex.contDiff_exp.comp hWneg) h0
    simpa [Function.comp_apply, hW0] using hle
  linarith

/-- Monotonicity of `c5BallNorm` with respect to the ball radius `r` for `C^5` functions. -/
theorem c5BallNorm_mono {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : ContDiff ℝ 5 f) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) : c5BallNorm f r₁ ≤ c5BallNorm f r₂ := by
  rcases lt_or_ge r₁ 0 with hr₁ | hr₁
  · have hzero : c5BallNorm f r₁ = 0 := by simp [c5BallNorm_def, Metric.closedBall_eq_empty.mpr hr₁]
    rw [hzero]
    exact c5BallNorm_nonneg f r₂
  · exact csSup_le_csSup (bddAbove_c5PointNorm_closedBall hf r₂)
      ⟨c5PointNorm f 0, ⟨0, Metric.mem_closedBall_self hr₁, rfl⟩⟩
      (Set.image_mono (Metric.closedBall_subset_closedBall hr))

/-- Coordinate iterated Fréchet derivative bound by `c5BallNorm f r` for `k ≤ 5` and
`ω ∈ Metric.closedBall 0 r`. -/
theorem norm_iteratedFDeriv_le_of_c5BallNorm {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : ContDiff ℝ 5 f) {r : ℝ} {ω : EuclideanSpace ℝ (Fin d)}
    (hω : ω ∈ Metric.closedBall 0 r) {k : ℕ} (hk : k ≤ 5) (α : Fin k → Fin d) :
    ‖iteratedFDeriv ℝ k f ω (fun m ↦ EuclideanSpace.single (α m) (1 : ℝ))‖ ≤
      c5BallNorm f r := by
  refine le_trans ?_ (c5PointNorm_le_c5BallNorm hf hω)
  rw [c5PointNorm_def]
  exact le_trans
    (Finset.single_le_sum (f := fun β : Fin k → Fin d ↦
        ‖iteratedFDeriv ℝ k f ω (fun m ↦ EuclideanSpace.single (β m) (1 : ℝ))‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ α))
    (Finset.single_le_sum (f := fun j ↦ ∑ β : Fin j → Fin d,
        ‖iteratedFDeriv ℝ j f ω (fun m ↦ EuclideanSpace.single (β m) (1 : ℝ))‖)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

private lemma euclideanSpace_sum_single {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, x i • EuclideanSpace.single i (1 : ℝ) = x := by
  ext j; simp [Pi.single_apply]

/-- General multilinear evaluation bound for `iteratedFDeriv ℝ k f ω` in terms of `c5BallNorm`. -/
theorem norm_iteratedFDeriv_apply_le_of_c5BallNorm {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : ContDiff ℝ 5 f) {r : ℝ} {ω : EuclideanSpace ℝ (Fin d)}
    (hω : ω ∈ Metric.closedBall 0 r) {k : ℕ} (hk : k ≤ 5)
    (v : Fin k → EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ k f ω v‖ ≤ (∏ m : Fin k, ‖v m‖) * c5BallNorm f r := by
  set M := iteratedFDeriv ℝ k f ω
  have hexpand : M v = ∑ α : Fin k → Fin d,
      (∏ m : Fin k, v m (α m)) • M (fun m ↦ EuclideanSpace.single (α m) (1 : ℝ)) := by
    conv_lhs => rw [show v = fun m ↦ ∑ i : Fin d, v m i • EuclideanSpace.single i (1 : ℝ) from
      funext fun m ↦ (euclideanSpace_sum_single (v m)).symm]
    rw [ContinuousMultilinearMap.map_sum M (fun m i ↦ v m i • EuclideanSpace.single i (1 : ℝ))]
    exact Finset.sum_congr rfl fun α _ ↦
      M.map_smul_univ (fun m ↦ v m (α m)) (fun m ↦ EuclideanSpace.single (α m) (1 : ℝ))
  rw [hexpand]
  have hprod_le : ∀ α : Fin k → Fin d, (∏ m : Fin k, |v m (α m)|) ≤ ∏ m : Fin k, ‖v m‖ := by
    intro α
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v a) (α a))
        ih (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (norm_nonneg _)
  calc
    ‖∑ α : Fin k → Fin d,
        (∏ m : Fin k, v m (α m)) • M (fun m ↦ EuclideanSpace.single (α m) (1 : ℝ))‖
      ≤ ∑ α : Fin k → Fin d,
          (∏ m : Fin k, |v m (α m)|) * ‖M (fun m ↦ EuclideanSpace.single (α m) (1 : ℝ))‖ := by
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun α _ ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod]
    _ ≤ (∏ m : Fin k, ‖v m‖) * ∑ α : Fin k → Fin d,
          ‖M (fun m ↦ EuclideanSpace.single (α m) (1 : ℝ))‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun α _ ↦
          mul_le_mul_of_nonneg_right (hprod_le α) (norm_nonneg _)
    _ ≤ (∏ m : Fin k, ‖v m‖) * c5BallNorm f r := by
        refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        refine le_trans ?_ (c5PointNorm_le_c5BallNorm hf hω)
        rw [c5PointNorm_def]
        exact Finset.single_le_sum (f := fun j ↦ ∑ α : Fin j → Fin d,
            ‖iteratedFDeriv ℝ j f ω (fun m ↦ EuclideanSpace.single (α m) (1 : ℝ))‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

end MomentsAndC5Norms

/-! ### Characteristic Function Derivatives and Cumulant Identities -/

section CumulantIdentities

private lemma memLp_id_of_integrable_norm_cube {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 3) μ) {k : ENNReal} (hk : k ≤ 3) :
    MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) k μ := by
  have h3 : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 3 μ := by
    refine (memLp_norm_rpow_iff (p := 3) (q := 3) aestronglyMeasurable_id
      (by norm_num) (by norm_num)).mp ?_
    rw [ENNReal.div_self (by norm_num) (by norm_num), memLp_one_iff_integrable]
    simpa using hμ
  exact h3.mono_exponent hk

private lemma memLp_coord_two {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 3) μ)
    (i : Fin d) : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) 2 μ :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp'
    (memLp_id_of_integrable_norm_cube μ hμ (by norm_num))

/-- First-moment integrability of `id` from finite third absolute moment. -/
theorem integrable_id_of_integrable_norm_cube {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 3) μ) :
    Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μ :=
  (memLp_id_of_integrable_norm_cube μ hμ (by norm_num)).integrable le_rfl

private lemma integrable_coord_prod_three {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 3) μ) (m n l : Fin d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x m * x n * x l) μ := by
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x m * x n * x l) μ :=
    (((EuclideanSpace.proj m : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.mul
      (EuclideanSpace.proj n : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous).mul
      (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous).aestronglyMeasurable
  refine hμ.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  calc |x m| * |x n| * |x l| ≤ ‖x‖ * ‖x‖ * ‖x‖ :=
      mul_le_mul (mul_le_mul (PiLp.norm_apply_le x m) (PiLp.norm_apply_le x n)
        (abs_nonneg _) (norm_nonneg _)) (PiLp.norm_apply_le x l)
        (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ‖x‖ ^ 3 := by ring

/-- First Fréchet derivative of `charFun μ` at the origin in direction `v`:
`fderiv ℝ (charFun μ) 0 v = Complex.I * ⟪v, ∫ x, x ∂μ⟫_ℝ`. -/
theorem fderiv_charFun_zero {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 3) μ)
    (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (charFun μ) 0 v = Complex.I * (⟪v, ∫ x, x ∂μ⟫_ℝ : ℂ) := by
  have h1_mem := memLp_id_of_integrable_norm_cube μ hμ (k := 1) (by norm_num)
  have h1 : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (1 : ℕ) μ := by
    exact_mod_cast h1_mem
  have hiter : fderiv ℝ (charFun μ) 0 v = iteratedFDeriv ℝ 1 (charFun μ) 0 ![v] := by
    rw [iteratedFDeriv_one_apply]; rfl
  rw [hiter, iteratedFDeriv_charFun h1]
  simp only [pow_one, Fin.prod_univ_one, Matrix.cons_val_zero, inner_zero_right,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ (⟪y, v⟫_ℝ : ℂ)) =
      fun y ↦ (Complex.ofRealCLM.comp (innerSL ℝ v)) (id y) :=
    funext fun y ↦ by simp [real_inner_comm]
  rw [heq, (Complex.ofRealCLM.comp (innerSL ℝ v)).integral_comp_comm (h1_mem.integrable le_rfl)]
  rfl

/-- First partial derivative of `charFun μ` at the origin along coordinate `n`. -/
theorem fderiv_charFun_zero_single {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 3) μ)
    (n : Fin d) :
    fderiv ℝ (charFun μ) 0 (EuclideanSpace.single n (1 : ℝ)) =
      Complex.I * ((∫ x : EuclideanSpace ℝ (Fin d), x n ∂μ : ℝ) : ℂ) := by
  have hint1 : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μ :=
    (memLp_id_of_integrable_norm_cube μ hμ (k := 1) (by norm_num)).integrable le_rfl
  rw [fderiv_charFun_zero μ hμ]; congr 2
  rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  exact ((EuclideanSpace.proj n : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm hint1).symm

/-- Second coordinate partial derivative of `charFun μ` at the origin. -/
theorem iteratedFDeriv_charFun_zero_two {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 3) μ)
    (m n : Fin d) :
    iteratedFDeriv ℝ 2 (charFun μ) 0
      ![EuclideanSpace.single m (1 : ℝ), EuclideanSpace.single n (1 : ℝ)] =
      -((∫ x : EuclideanSpace ℝ (Fin d), x m * x n ∂μ : ℝ) : ℂ) := by
  have h2 : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ :=
    memLp_id_of_integrable_norm_cube μ hμ (by norm_num)
  have hint2 := (memLp_coord_two μ hμ m).integrable_mul (memLp_coord_two μ hμ n)
  rw [iteratedFDeriv_charFun h2]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    EuclideanSpace.inner_single_right, one_mul, inner_zero_right, Complex.I_sq, neg_mul]
  congr 1; simpa using Complex.ofRealCLM.integral_comp_comm hint2

/-- Third coordinate partial derivative of `charFun μ` at the origin. -/
theorem iteratedFDeriv_charFun_zero_three {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 3) μ)
    (m n l : Fin d) :
    iteratedFDeriv ℝ 3 (charFun μ) 0
      ![EuclideanSpace.single m (1 : ℝ), EuclideanSpace.single n (1 : ℝ),
        EuclideanSpace.single l (1 : ℝ)] =
      -Complex.I * ((∫ x : EuclideanSpace ℝ (Fin d), x m * x n * x l ∂μ : ℝ) : ℂ) := by
  have h3 : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 3 μ :=
    memLp_id_of_integrable_norm_cube μ hμ (by norm_num)
  rw [iteratedFDeriv_charFun h3]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    EuclideanSpace.inner_single_right, one_mul, inner_zero_right, Complex.I_pow_three]
  congr 1
  simpa using Complex.ofRealCLM.integral_comp_comm (integrable_coord_prod_three μ hμ m n l)

private lemma iteratedFDeriv_congr_eventuallyEq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {x : E}
    (h : f =ᶠ[𝓝 x] g) (k : ℕ) :
    iteratedFDeriv ℝ k f x = iteratedFDeriv ℝ k g x := by
  induction k generalizing x with
  | zero =>
    ext v; simp [iteratedFDeriv_zero_apply, h.eq_of_nhds]
  | succ k ih =>
    have hev : iteratedFDeriv ℝ k f =ᶠ[𝓝 x] iteratedFDeriv ℝ k g := by
      filter_upwards [eventually_eventually_nhds.mpr h] with y hy
      exact ih hy
    ext v
    rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left, hev.fderiv_eq]

private lemma differentiableAt_iteratedFDeriv_eval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : E → ℂ} {y : E} {k n : ℕ} (hU : ContDiffAt ℝ n U y)
    (hkn : (k : WithTop ℕ∞) + 1 ≤ n) (v : Fin k → E) :
    DifferentiableAt ℝ (fun z ↦ iteratedFDeriv ℝ k U z v) y := by
  rw [add_comm] at hkn
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E) ℂ v).differentiableAt.comp y
    ((hU.iteratedFDeriv_right (i := k) (m := 1) hkn).differentiableAt (by norm_num))

private lemma fderiv_iteratedFDeriv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {G : E → ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) ℂ} {y : E}
    (hG : DifferentiableAt ℝ G y) (v₀ : E) (w : Fin k → E) :
    fderiv ℝ G y v₀ w = fderiv ℝ (fun z ↦ G z w) y v₀ := by
  let A := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E) ℂ w
  have hcomp := (A.hasFDerivAt.comp y hG.hasFDerivAt).fderiv
  change fderiv ℝ (fun z ↦ G z w) y = A.comp (fderiv ℝ G y) at hcomp
  rw [hcomp]; rfl

private lemma iteratedFDeriv_cexp_comp_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : E → ℂ} {y : E} (hU : ContDiffAt ℝ 2 U y) (v₀ v₁ : E) :
    iteratedFDeriv ℝ 2 (Complex.exp ∘ U) y ![v₀, v₁] =
      Complex.exp (U y) * (iteratedFDeriv ℝ 2 U y ![v₀, v₁] +
        fderiv ℝ U y v₀ * fderiv ℝ U y v₁) := by
  have hev_eq : (fun z ↦ iteratedFDeriv ℝ 1 (Complex.exp ∘ U) z ![v₁]) =ᶠ[𝓝 y]
      fun z ↦ Complex.exp (U z) * fderiv ℝ U z v₁ := by
    filter_upwards [hU.eventually (by simp)] with z hz
    rw [iteratedFDeriv_one_apply]
    change fderiv ℝ (fun w ↦ Complex.exp (U w)) z v₁ = Complex.exp (U z) * fderiv ℝ U z v₁
    rw [(hz.differentiableAt (by norm_num)).hasFDerivAt.cexp.fderiv]; simp
  have hG : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 (Complex.exp ∘ U)) y :=
    ((Complex.contDiff_exp.contDiffAt.comp y hU).iteratedFDeriv_right (i := 1) (m := 1)
      (by norm_num)).differentiableAt (by norm_num)
  have htail : Fin.tail ![v₀, v₁] = ![v₁] := by ext i; fin_cases i; rfl
  rw [iteratedFDeriv_succ_apply_left, Matrix.cons_val_zero, htail,
    fderiv_iteratedFDeriv_apply hG v₀ ![v₁], hev_eq.fderiv_eq,
    fderiv_fun_mul (hU.differentiableAt (by norm_num)).cexp
      (by simpa [iteratedFDeriv_one_apply] using
        differentiableAt_iteratedFDeriv_eval hU (by norm_num) ![v₁])]
  have hexp : fderiv ℝ (fun z ↦ Complex.exp (U z)) y v₀ = Complex.exp (U y) * fderiv ℝ U y v₀ := by
    rw [(hU.differentiableAt (by norm_num)).hasFDerivAt.cexp.fderiv]; simp
  have hU1 : fderiv ℝ (fun z ↦ fderiv ℝ U z v₁) y v₀ = iteratedFDeriv ℝ 2 U y ![v₀, v₁] := by
    rw [show (fun z ↦ fderiv ℝ U z v₁) = fun z ↦ iteratedFDeriv ℝ 1 U z ![v₁] from
      funext fun z ↦ by rw [iteratedFDeriv_one_apply]; rfl,
      ← fderiv_iteratedFDeriv_apply ((hU.iteratedFDeriv_right (i := 1) (m := 1)
        (by norm_num)).differentiableAt (by norm_num)) v₀ ![v₁]]
    exact (iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (n := 1) (f := U) (x := y)
      (m := ![v₀, v₁])).symm
  simp only [add_apply, smul_apply, smul_eq_mul, hexp, hU1]
  ring

private lemma iteratedFDeriv_cexp_comp_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : E → ℂ} {y : E} (hU : ContDiffAt ℝ 3 U y) (v₀ v₁ v₂ : E) :
    iteratedFDeriv ℝ 3 (Complex.exp ∘ U) y ![v₀, v₁, v₂] =
      Complex.exp (U y) * (iteratedFDeriv ℝ 3 U y ![v₀, v₁, v₂] +
        iteratedFDeriv ℝ 2 U y ![v₀, v₁] * fderiv ℝ U y v₂ +
        fderiv ℝ U y v₁ * iteratedFDeriv ℝ 2 U y ![v₀, v₂] +
        fderiv ℝ U y v₀ * iteratedFDeriv ℝ 2 U y ![v₁, v₂] +
        fderiv ℝ U y v₀ * fderiv ℝ U y v₁ * fderiv ℝ U y v₂) := by
  have hev_eq : (fun z ↦ iteratedFDeriv ℝ 2 (Complex.exp ∘ U) z ![v₁, v₂]) =ᶠ[𝓝 y]
      fun z ↦ Complex.exp (U z) * (iteratedFDeriv ℝ 2 U z ![v₁, v₂] +
        fderiv ℝ U z v₁ * fderiv ℝ U z v₂) := by
    filter_upwards [hU.eventually (by simp)] with z hz
    exact iteratedFDeriv_cexp_comp_two (hz.of_le (by norm_num)) v₁ v₂
  have hG : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 (Complex.exp ∘ U)) y :=
    ((Complex.contDiff_exp.contDiffAt.comp y hU).iteratedFDeriv_right (i := 2) (m := 1)
      (by norm_num)).differentiableAt (by norm_num)
  have hd_U1 : ∀ v : E, DifferentiableAt ℝ (fun z ↦ fderiv ℝ U z v) y := fun v ↦ by
    simpa [iteratedFDeriv_one_apply] using
      differentiableAt_iteratedFDeriv_eval hU (by norm_num) ![v]
  have hd_U2 : ∀ u₁ u₂ : E, DifferentiableAt ℝ (fun z ↦ iteratedFDeriv ℝ 2 U z ![u₁, u₂]) y :=
    fun u₁ u₂ ↦ differentiableAt_iteratedFDeriv_eval hU (by norm_num) ![u₁, u₂]
  have htail : Fin.tail ![v₀, v₁, v₂] = ![v₁, v₂] := by ext i; fin_cases i <;> rfl
  have hmul : fderiv ℝ (fun z ↦ Complex.exp (U z) *
      (iteratedFDeriv ℝ 2 U z ![v₁, v₂] + fderiv ℝ U z v₁ * fderiv ℝ U z v₂)) y =
      Complex.exp (U y) • fderiv ℝ (fun z ↦ iteratedFDeriv ℝ 2 U z ![v₁, v₂] +
        fderiv ℝ U z v₁ * fderiv ℝ U z v₂) y +
      (iteratedFDeriv ℝ 2 U y ![v₁, v₂] + fderiv ℝ U y v₁ * fderiv ℝ U y v₂) •
        fderiv ℝ (fun z ↦ Complex.exp (U z)) y :=
    fderiv_fun_mul (hU.differentiableAt (by norm_num)).cexp
      ((hd_U2 v₁ v₂).add ((hd_U1 v₁).mul (hd_U1 v₂)))
  rw [iteratedFDeriv_succ_apply_left, Matrix.cons_val_zero, htail,
    fderiv_iteratedFDeriv_apply hG v₀ ![v₁, v₂], hev_eq.fderiv_eq, hmul]
  have hexp : fderiv ℝ (fun z ↦ Complex.exp (U z)) y v₀ = Complex.exp (U y) * fderiv ℝ U y v₀ := by
    rw [(hU.differentiableAt (by norm_num)).hasFDerivAt.cexp.fderiv]; simp
  have hU1 : ∀ v : E, fderiv ℝ (fun z ↦ fderiv ℝ U z v) y v₀ =
      iteratedFDeriv ℝ 2 U y ![v₀, v] := fun v ↦ by
    rw [show (fun z ↦ fderiv ℝ U z v) = fun z ↦ iteratedFDeriv ℝ 1 U z ![v] from
      funext fun z ↦ by rw [iteratedFDeriv_one_apply]; rfl,
      ← fderiv_iteratedFDeriv_apply ((hU.iteratedFDeriv_right (i := 1) (m := 1)
        (by norm_num)).differentiableAt (by norm_num)) v₀ ![v]]
    exact (iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (n := 1) (f := U) (x := y) (m := ![v₀, v])).symm
  have hU2 : fderiv ℝ (fun z ↦ iteratedFDeriv ℝ 2 U z ![v₁, v₂]) y v₀ =
      iteratedFDeriv ℝ 3 U y ![v₀, v₁, v₂] := by
    rw [← fderiv_iteratedFDeriv_apply ((hU.iteratedFDeriv_right (i := 2) (m := 1)
      (by norm_num)).differentiableAt (by norm_num)) v₀ ![v₁, v₂]]
    exact (iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (n := 2) (f := U) (x := y)
      (m := ![v₀, v₁, v₂])).symm
  simp only [add_apply, smul_apply, smul_eq_mul, hexp]
  have hadd : fderiv ℝ (fun z ↦ iteratedFDeriv ℝ 2 U z ![v₁, v₂] +
      fderiv ℝ U z v₁ * fderiv ℝ U z v₂) y =
      fderiv ℝ (fun z ↦ iteratedFDeriv ℝ 2 U z ![v₁, v₂]) y +
        fderiv ℝ (fun z ↦ fderiv ℝ U z v₁ * fderiv ℝ U z v₂) y :=
    fderiv_fun_add (hd_U2 v₁ v₂) ((hd_U1 v₁).mul (hd_U1 v₂))
  rw [hadd, fderiv_fun_mul (hd_U1 v₁) (hd_U1 v₂)]
  simp only [add_apply, smul_apply, smul_eq_mul, hU2, hU1]
  ring

private lemma fderiv_logCharFun_single {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 3) μ)
    {U : EuclideanSpace ℝ (Fin d) → ℂ} (hU : ContDiffAt ℝ 1 U 0) (hU0 : U 0 = 0)
    (hμU : charFun μ =ᶠ[𝓝 0] Complex.exp ∘ U) (n : Fin d) :
    fderiv ℝ U 0 (EuclideanSpace.single n (1 : ℝ)) =
      Complex.I * ((∫ x : EuclideanSpace ℝ (Fin d), x n ∂μ : ℝ) : ℂ) := by
  have hchar := fderiv_charFun_zero_single μ hμ n
  rw [Filter.EventuallyEq.fderiv_eq hμU] at hchar
  have hexp : fderiv ℝ (Complex.exp ∘ U) 0 (EuclideanSpace.single n (1 : ℝ)) =
      fderiv ℝ U 0 (EuclideanSpace.single n (1 : ℝ)) := by
    change fderiv ℝ (fun z ↦ Complex.exp (U z)) 0 (EuclideanSpace.single n (1 : ℝ)) = _
    rw [(hU.differentiableAt one_ne_zero).hasFDerivAt.cexp.fderiv]; simp [hU0]
  rw [← hexp, hchar]

private lemma iteratedFDeriv_logCharFun_two {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 3) μ)
    {U : EuclideanSpace ℝ (Fin d) → ℂ} (hU : ContDiffAt ℝ 2 U 0) (hU0 : U 0 = 0)
    (hμU : charFun μ =ᶠ[𝓝 0] Complex.exp ∘ U) (m n : Fin d) :
    iteratedFDeriv ℝ 2 U 0 ![EuclideanSpace.single m (1 : ℝ), EuclideanSpace.single n (1 : ℝ)] =
      -(cov[fun x : EuclideanSpace ℝ (Fin d) ↦ x m,
        fun x : EuclideanSpace ℝ (Fin d) ↦ x n; μ] : ℂ) := by
  have hm2 := memLp_coord_two μ hμ m
  have hn2 := memLp_coord_two μ hμ n
  have hchar := iteratedFDeriv_charFun_zero_two μ hμ m n
  rw [iteratedFDeriv_congr_eventuallyEq hμU 2, iteratedFDeriv_cexp_comp_two hU, hU0,
    Complex.exp_zero, one_mul,
    fderiv_logCharFun_single μ hμ (hU.of_le (by norm_num)) hU0 hμU m,
    fderiv_logCharFun_single μ hμ (hU.of_le (by norm_num)) hU0 hμU n] at hchar
  rw [eq_sub_of_add_eq hchar, ProbabilityTheory.covariance_eq_sub hm2 hn2]
  simp only [Pi.mul_apply]
  push_cast
  have hI : Complex.I * ((∫ x : EuclideanSpace ℝ (Fin d), x m ∂μ : ℝ) : ℂ) *
      (Complex.I * ((∫ x : EuclideanSpace ℝ (Fin d), x n ∂μ : ℝ) : ℂ)) =
      -((∫ x : EuclideanSpace ℝ (Fin d), x m ∂μ : ℝ) : ℂ) *
        ((∫ x : EuclideanSpace ℝ (Fin d), x n ∂μ : ℝ) : ℂ) := by
    calc Complex.I * ((∫ x : EuclideanSpace ℝ (Fin d), x m ∂μ : ℝ) : ℂ) *
          (Complex.I * ((∫ x : EuclideanSpace ℝ (Fin d), x n ∂μ : ℝ) : ℂ))
        = (Complex.I * Complex.I) * ((∫ x : EuclideanSpace ℝ (Fin d), x m ∂μ : ℝ) : ℂ) *
            ((∫ x : EuclideanSpace ℝ (Fin d), x n ∂μ : ℝ) : ℂ) := by ring
      _ = -((∫ x : EuclideanSpace ℝ (Fin d), x m ∂μ : ℝ) : ℂ) *
            ((∫ x : EuclideanSpace ℝ (Fin d), x n ∂μ : ℝ) : ℂ) := by
          rw [Complex.I_mul_I]; ring
  rw [hI]
  ring

private lemma integral_central_prod_three {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 3) μ) (m n l : Fin d) :
    (∫ x : EuclideanSpace ℝ (Fin d),
        (x m - ∫ z, z m ∂μ) * (x n - ∫ z, z n ∂μ) * (x l - ∫ z, z l ∂μ) ∂μ) =
      (∫ x : EuclideanSpace ℝ (Fin d), x m * x n * x l ∂μ) -
        cov[fun x : EuclideanSpace ℝ (Fin d) ↦ x m,
          fun x : EuclideanSpace ℝ (Fin d) ↦ x n; μ] * (∫ z, z l ∂μ) -
        cov[fun x : EuclideanSpace ℝ (Fin d) ↦ x m,
          fun x : EuclideanSpace ℝ (Fin d) ↦ x l; μ] * (∫ z, z n ∂μ) -
        cov[fun x : EuclideanSpace ℝ (Fin d) ↦ x n,
          fun x : EuclideanSpace ℝ (Fin d) ↦ x l; μ] * (∫ z, z m ∂μ) -
        (∫ z, z m ∂μ) * (∫ z, z n ∂μ) * (∫ z, z l ∂μ) := by
  have hm2 := memLp_coord_two μ hμ m
  have hn2 := memLp_coord_two μ hμ n
  have hl2 := memLp_coord_two μ hμ l
  have hm1 := hm2.integrable (by norm_num); have hn1 := hn2.integrable (by norm_num)
  have hl1 := hl2.integrable (by norm_num)
  have hmn : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x m * x n) μ := hm2.integrable_mul hn2
  have hml : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x m * x l) μ := hm2.integrable_mul hl2
  have hnl : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x n * x l) μ := hn2.integrable_mul hl2
  have hmnl := integrable_coord_prod_three μ hμ m n l
  set μm := ∫ z : EuclideanSpace ℝ (Fin d), z m ∂μ
  set μn := ∫ z : EuclideanSpace ℝ (Fin d), z n ∂μ
  set μl := ∫ z : EuclideanSpace ℝ (Fin d), z l ∂μ
  have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      x m * x n * x l - μl * (x m * x n) - μn * (x m * x l) - μm * (x n * x l)) μ :=
    ((hmnl.sub (hmn.const_mul μl)).sub (hml.const_mul μn)).sub (hnl.const_mul μm)
  have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      μn * μl * x m + μm * μl * x n + μm * μn * x l - μm * μn * μl) μ :=
    (((hm1.const_mul _).add (hn1.const_mul _)).add (hl1.const_mul _)).sub (integrable_const _)
  have hexp : (fun x : EuclideanSpace ℝ (Fin d) ↦ (x m - μm) * (x n - μn) * (x l - μl)) =
      fun x ↦ (x m * x n * x l - μl * (x m * x n) - μn * (x m * x l) - μm * (x n * x l)) +
        (μn * μl * x m + μm * μl * x n + μm * μn * x l - μm * μn * μl) := by ext x; ring
  have s1 := integral_sub hmnl (hmn.const_mul μl)
  have s2 := integral_sub (hmnl.sub (hmn.const_mul μl)) (hml.const_mul μn)
  have s3 := integral_sub ((hmnl.sub (hmn.const_mul μl)).sub (hml.const_mul μn)) (hnl.const_mul μm)
  have t1 := integral_add (hm1.const_mul (μn * μl)) (hn1.const_mul (μm * μl))
  have t2 := integral_add ((hm1.const_mul (μn * μl)).add (hn1.const_mul (μm * μl)))
    (hl1.const_mul (μm * μn))
  have t3 := integral_sub (((hm1.const_mul (μn * μl)).add (hn1.const_mul (μm * μl))).add
    (hl1.const_mul (μm * μn))) (integrable_const (μm * μn * μl))
  simp only [Pi.sub_apply, Pi.add_apply, integral_const_mul, integral_const, probReal_univ,
    smul_eq_mul, one_mul] at s1 s2 s3 t1 t2 t3
  rw [hexp, integral_add h1 h2]
  simp only [ProbabilityTheory.covariance_eq_sub hm2 hn2,
    ProbabilityTheory.covariance_eq_sub hm2 hl2,
    ProbabilityTheory.covariance_eq_sub hn2 hl2, Pi.mul_apply]
  linarith

private lemma iteratedFDeriv_logCharFun_three {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 3) μ)
    {U : EuclideanSpace ℝ (Fin d) → ℂ} (hU : ContDiffAt ℝ 3 U 0) (hU0 : U 0 = 0)
    (hμU : charFun μ =ᶠ[𝓝 0] Complex.exp ∘ U) (m n l : Fin d) :
    iteratedFDeriv ℝ 3 U 0
      ![EuclideanSpace.single m (1 : ℝ), EuclideanSpace.single n (1 : ℝ),
        EuclideanSpace.single l (1 : ℝ)] =
      -Complex.I * ((∫ x : EuclideanSpace ℝ (Fin d),
        (x m - ∫ z, z m ∂μ) * (x n - ∫ z, z n ∂μ) * (x l - ∫ z, z l ∂μ) ∂μ : ℝ) : ℂ) := by
  have hchar := iteratedFDeriv_charFun_zero_three μ hμ m n l
  rw [iteratedFDeriv_congr_eventuallyEq hμU 3, iteratedFDeriv_cexp_comp_three hU, hU0,
    Complex.exp_zero, one_mul,
    fderiv_logCharFun_single μ hμ (hU.of_le (by norm_num)) hU0 hμU m,
    fderiv_logCharFun_single μ hμ (hU.of_le (by norm_num)) hU0 hμU n,
    fderiv_logCharFun_single μ hμ (hU.of_le (by norm_num)) hU0 hμU l,
    iteratedFDeriv_logCharFun_two μ hμ (hU.of_le (by norm_num)) hU0 hμU m n,
    iteratedFDeriv_logCharFun_two μ hμ (hU.of_le (by norm_num)) hU0 hμU m l,
    iteratedFDeriv_logCharFun_two μ hμ (hU.of_le (by norm_num)) hU0 hμU n l] at hchar
  rw [integral_central_prod_three μ hμ m n l]
  push_cast
  have hI3 : Complex.I * ((∫ x : EuclideanSpace ℝ (Fin d), x m ∂μ : ℝ) : ℂ) *
      (Complex.I * ((∫ x : EuclideanSpace ℝ (Fin d), x n ∂μ : ℝ) : ℂ)) *
      (Complex.I * ((∫ x : EuclideanSpace ℝ (Fin d), x l ∂μ : ℝ) : ℂ)) =
      -Complex.I * (((∫ z : EuclideanSpace ℝ (Fin d), z m ∂μ : ℝ) : ℂ) *
        ((∫ z : EuclideanSpace ℝ (Fin d), z n ∂μ : ℝ) : ℂ) *
        ((∫ z : EuclideanSpace ℝ (Fin d), z l ∂μ : ℝ) : ℂ)) := by
    calc Complex.I * ((∫ x : EuclideanSpace ℝ (Fin d), x m ∂μ : ℝ) : ℂ) *
          (Complex.I * ((∫ x : EuclideanSpace ℝ (Fin d), x n ∂μ : ℝ) : ℂ)) *
          (Complex.I * ((∫ x : EuclideanSpace ℝ (Fin d), x l ∂μ : ℝ) : ℂ))
        = (Complex.I * Complex.I * Complex.I) *
            ((∫ x : EuclideanSpace ℝ (Fin d), x m ∂μ : ℝ) : ℂ) *
            ((∫ x : EuclideanSpace ℝ (Fin d), x n ∂μ : ℝ) : ℂ) *
            ((∫ x : EuclideanSpace ℝ (Fin d), x l ∂μ : ℝ) : ℂ) := by ring
      _ = -Complex.I * (((∫ z : EuclideanSpace ℝ (Fin d), z m ∂μ : ℝ) : ℂ) *
            ((∫ z : EuclideanSpace ℝ (Fin d), z n ∂μ : ℝ) : ℂ) *
            ((∫ z : EuclideanSpace ℝ (Fin d), z l ∂μ : ℝ) : ℂ)) := by
          rw [Complex.I_mul_I]; ring
  rw [hI3] at hchar
  linear_combination hchar

/-- First-order cumulant identity at the origin:
$\partial_n (U - V)(0) = i (\mathrm{meanDiff}\,\mu\,\nu)_n$. -/
theorem fderiv_logCharFun_diff_zero {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 3) μ)
    (hν : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 3) ν)
    {U V : EuclideanSpace ℝ (Fin d) → ℂ} (hU : ContDiffAt ℝ 3 U 0) (hV : ContDiffAt ℝ 3 V 0)
    (hU0 : U 0 = 0) (hV0 : V 0 = 0) (hμU : charFun μ =ᶠ[𝓝 0] Complex.exp ∘ U)
    (hνV : charFun ν =ᶠ[𝓝 0] Complex.exp ∘ V) (n : Fin d) :
    fderiv ℝ (U - V) 0 (EuclideanSpace.single n (1 : ℝ)) = Complex.I * (meanDiff μ ν n : ℂ) := by
  set A : ℝ := ∫ x : EuclideanSpace ℝ (Fin d), x n ∂μ
  set B : ℝ := ∫ y : EuclideanSpace ℝ (Fin d), y n ∂ν
  have h1 := fderiv_logCharFun_single μ hμ (hU.of_le (by norm_num)) hU0 hμU n
  have h2 := fderiv_logCharFun_single ν hν (hV.of_le (by norm_num)) hV0 hνV n
  have h3 : (meanDiff μ ν n : ℂ) = (A : ℂ) - (B : ℂ) := by
    rw [meanDiff_apply]; exact Complex.ofReal_sub A B
  rw [fderiv_sub ((hU.of_le (by norm_num)).differentiableAt one_ne_zero)
    ((hV.of_le (by norm_num)).differentiableAt one_ne_zero), sub_apply, h1, h2, h3]
  ring

/-- Second-order cumulant identity at the origin:
$\partial_{mn} (U - V)(0) = -(\mathrm{covDiff}\,\mu\,\nu)_{mn}$. -/
theorem iteratedFDeriv_logCharFun_diff_zero_two {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 3) μ)
    (hν : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 3) ν)
    {U V : EuclideanSpace ℝ (Fin d) → ℂ} (hU : ContDiffAt ℝ 3 U 0) (hV : ContDiffAt ℝ 3 V 0)
    (hU0 : U 0 = 0) (hV0 : V 0 = 0) (hμU : charFun μ =ᶠ[𝓝 0] Complex.exp ∘ U)
    (hνV : charFun ν =ᶠ[𝓝 0] Complex.exp ∘ V) (m n : Fin d) :
    iteratedFDeriv ℝ 2 (U - V) 0
      ![EuclideanSpace.single m (1 : ℝ), EuclideanSpace.single n (1 : ℝ)] =
      -(covDiff μ ν m n : ℂ) := by
  set A : ℝ := cov[fun x : EuclideanSpace ℝ (Fin d) ↦ x m,
    fun x : EuclideanSpace ℝ (Fin d) ↦ x n; μ]
  set B : ℝ := cov[fun y : EuclideanSpace ℝ (Fin d) ↦ y m,
    fun y : EuclideanSpace ℝ (Fin d) ↦ y n; ν]
  have h1 := iteratedFDeriv_logCharFun_two μ hμ (hU.of_le (by norm_num)) hU0 hμU m n
  have h2 := iteratedFDeriv_logCharFun_two ν hν (hV.of_le (by norm_num)) hV0 hνV m n
  have h3 : (covDiff μ ν m n : ℂ) = (A : ℂ) - (B : ℂ) := by
    rw [covDiff_apply]; exact Complex.ofReal_sub A B
  rw [iteratedFDeriv_sub_apply (hU.of_le (by norm_num)) (hV.of_le (by norm_num)),
    sub_apply, h1, h2, h3]
  ring

/-- Third-order cumulant identity at the origin:
$\partial_{mnl} (U - V)(0) = -i (\mathrm{skewDiff}\,\mu\,\nu)_{mnl}$. -/
theorem iteratedFDeriv_logCharFun_diff_zero_three {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 3) μ)
    (hν : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 3) ν)
    {U V : EuclideanSpace ℝ (Fin d) → ℂ} (hU : ContDiffAt ℝ 3 U 0) (hV : ContDiffAt ℝ 3 V 0)
    (hU0 : U 0 = 0) (hV0 : V 0 = 0) (hμU : charFun μ =ᶠ[𝓝 0] Complex.exp ∘ U)
    (hνV : charFun ν =ᶠ[𝓝 0] Complex.exp ∘ V) (m n l : Fin d) :
    iteratedFDeriv ℝ 3 (U - V) 0
      ![EuclideanSpace.single m (1 : ℝ), EuclideanSpace.single n (1 : ℝ),
        EuclideanSpace.single l (1 : ℝ)] =
      -Complex.I * (skewDiff μ ν m n l : ℂ) := by
  set A : ℝ := ∫ x, (x m - ∫ z, z m ∂μ) * (x n - ∫ z, z n ∂μ) * (x l - ∫ z, z l ∂μ) ∂μ
  set B : ℝ := ∫ y, (y m - ∫ z, z m ∂ν) * (y n - ∫ z, z n ∂ν) * (y l - ∫ z, z l ∂ν) ∂ν
  have h1 := iteratedFDeriv_logCharFun_three μ hμ hU hU0 hμU m n l
  have h2 := iteratedFDeriv_logCharFun_three ν hν hV hV0 hνV m n l
  have h3 : (skewDiff μ ν m n l : ℂ) = (A : ℂ) - (B : ℂ) := by
    rw [skewDiff_def]; exact Complex.ofReal_sub A B
  rw [iteratedFDeriv_sub_apply hU hV, sub_apply, h1, h2, h3]
  ring

/-- Combined first-, second-, and third-order cumulant identities at $\omega = 0$ for
$W = U - V$. -/
theorem cumulant_identities {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 3) μ)
    (hν : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 3) ν)
    {U V : EuclideanSpace ℝ (Fin d) → ℂ} (hU : ContDiffAt ℝ 3 U 0) (hV : ContDiffAt ℝ 3 V 0)
    (hU0 : U 0 = 0) (hV0 : V 0 = 0) (hμU : charFun μ =ᶠ[𝓝 0] Complex.exp ∘ U)
    (hνV : charFun ν =ᶠ[𝓝 0] Complex.exp ∘ V) :
    (∀ n, fderiv ℝ (U - V) 0 (EuclideanSpace.single n (1 : ℝ)) =
      Complex.I * (meanDiff μ ν n : ℂ)) ∧
    (∀ m n, iteratedFDeriv ℝ 2 (U - V) 0
      ![EuclideanSpace.single m (1 : ℝ), EuclideanSpace.single n (1 : ℝ)] =
      -(covDiff μ ν m n : ℂ)) ∧
    (∀ m n l, iteratedFDeriv ℝ 3 (U - V) 0
      ![EuclideanSpace.single m (1 : ℝ), EuclideanSpace.single n (1 : ℝ),
        EuclideanSpace.single l (1 : ℝ)] =
      -Complex.I * (skewDiff μ ν m n l : ℂ)) :=
  ⟨fderiv_logCharFun_diff_zero μ ν hμ hν hU hV hU0 hV0 hμU hνV,
   iteratedFDeriv_logCharFun_diff_zero_two μ ν hμ hν hU hV hU0 hV0 hμU hνV,
   iteratedFDeriv_logCharFun_diff_zero_three μ ν hμ hν hU hV hU0 hV0 hμU hνV⟩

private lemma iteratedDeriv_radial_eq_iteratedFDeriv {d : ℕ}
    {W : EuclideanSpace ℝ (Fin d) → ℂ} {k : ℕ} (hW : ContDiffAt ℝ k W 0)
    (θ : EuclideanSpace ℝ (Fin d)) :
    iteratedDeriv k (fun t : ℝ ↦ W (t • θ)) 0 = iteratedFDeriv ℝ k W 0 (fun _ ↦ θ) := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) := (1 : ℝ →L[ℝ] ℝ).smulRight θ
  change iteratedDeriv k (W ∘ L) 0 = _
  rw [iteratedDeriv]
  rcases hW.contDiffOn le_rfl (by simp) with ⟨u, hu, hfu⟩
  let v := interior u
  have hv_open : IsOpen v := isOpen_interior
  have h0v : (0 : EuclideanSpace ℝ (Fin d)) ∈ v := mem_interior_iff_mem_nhds.mpr hu
  have hLv_open : IsOpen (L ⁻¹' v) := hv_open.preimage L.continuous
  have h0Lv : (0 : ℝ) ∈ L ⁻¹' v := by simpa [L] using h0v
  have hW0' : ContDiffAt ℝ k W (L 0) := by simpa [L] using hW
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hLv_open.uniqueDiffOn
    (hW0'.comp 0 (L.contDiff.contDiffAt.of_le le_top)) h0Lv,
    L.iteratedFDerivWithin_comp_right (hfu.mono interior_subset) hv_open.uniqueDiffOn
      hLv_open.uniqueDiffOn (by simpa [L] using h0v) le_rfl]
  simp only [L, ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hv_open.uniqueDiffOn hW h0v]

private lemma multilinear_smul_basis {d k : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) ℂ)
    (θ : EuclideanSpace ℝ (Fin d)) (α : Fin k → Fin d) :
    M (fun i ↦ θ (α i) • EuclideanSpace.single (α i) (1 : ℝ)) =
      (∏ i : Fin k, (θ (α i) : ℂ)) * M (fun i ↦ EuclideanSpace.single (α i) (1 : ℝ)) := by
  rw [M.map_smul_univ (fun i ↦ θ (α i)) (fun i ↦ EuclideanSpace.single (α i) (1 : ℝ)),
    Complex.real_smul]
  push_cast; rfl

/-- First radial derivative from coordinate partial derivatives. -/
theorem radial_deriv_one_of_coords {d : ℕ}
    {W : EuclideanSpace ℝ (Fin d) → ℂ} (hW : ContDiffAt ℝ 1 W 0)
    {μ_vec : EuclideanSpace ℝ (Fin d)}
    (hW1 : ∀ n : Fin d, fderiv ℝ W 0 (EuclideanSpace.single n (1 : ℝ)) =
      Complex.I * (μ_vec n : ℂ)) (θ : EuclideanSpace ℝ (Fin d)) :
    iteratedDeriv 1 (fun t : ℝ ↦ W (t • θ)) 0 = Complex.I * (⟪θ, μ_vec⟫_ℝ : ℂ) := by
  rw [iteratedDeriv_radial_eq_iteratedFDeriv hW θ, iteratedFDeriv_one_apply]
  conv_lhs => rw [← euclideanSpace_sum_single θ]
  rw [map_sum]
  simp only [map_smul, Complex.real_smul, hW1, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, star_trivial]
  push_cast; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

private def piFinTwoEquiv (α : Type*) : (Fin 2 → α) ≃ α × α where
  toFun f := (f 0, f 1)
  invFun p := ![p.1, p.2]
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; rfl

/-- Second radial derivative from coordinate partial derivatives. -/
theorem radial_deriv_two_of_coords {d : ℕ}
    {W : EuclideanSpace ℝ (Fin d) → ℂ} (hW : ContDiffAt ℝ 2 W 0)
    {Δ : Matrix (Fin d) (Fin d) ℝ}
    (hW2 : ∀ m n : Fin d, iteratedFDeriv ℝ 2 W 0
      ![EuclideanSpace.single m (1 : ℝ), EuclideanSpace.single n (1 : ℝ)] = -(Δ m n : ℂ))
    (θ : EuclideanSpace ℝ (Fin d)) :
    iteratedDeriv 2 (fun t : ℝ ↦ W (t • θ)) 0 = -(⟪θ, WithLp.toLp 2 (Δ.mulVec θ)⟫_ℝ : ℂ) := by
  rw [iteratedDeriv_radial_eq_iteratedFDeriv hW θ]
  set M := iteratedFDeriv ℝ 2 W 0
  conv_lhs =>
    rw [show (fun _ : Fin 2 ↦ θ) = fun m ↦ ∑ i : Fin d, θ i • EuclideanSpace.single i (1 : ℝ)
      from funext fun _ ↦ (euclideanSpace_sum_single θ).symm]
  rw [ContinuousMultilinearMap.map_sum M (fun (_ : Fin 2) (i : Fin d) ↦
    θ i • EuclideanSpace.single i (1 : ℝ)),
    Fintype.sum_equiv (piFinTwoEquiv (Fin d)) _
      (fun p : Fin d × Fin d ↦ M (fun i : Fin 2 ↦ θ (![p.1, p.2] i) •
        EuclideanSpace.single (![p.1, p.2] i) (1 : ℝ)))
      (fun α ↦ by congr 1; ext i; fin_cases i <;> rfl),
    Fintype.sum_prod_type]
  have hterm : ∀ m n : Fin d, M (fun i : Fin 2 ↦ θ (![m, n] i) •
      EuclideanSpace.single (![m, n] i) (1 : ℝ)) =
      (θ m * θ n : ℂ) * M ![EuclideanSpace.single m (1 : ℝ), EuclideanSpace.single n (1 : ℝ)] :=
    fun m n ↦ by
      rw [multilinear_smul_basis M θ ![m, n], Fin.prod_univ_two,
        show (fun i : Fin 2 ↦ EuclideanSpace.single (![m, n] i) (1 : ℝ)) =
          ![EuclideanSpace.single m (1 : ℝ), EuclideanSpace.single n (1 : ℝ)] from by
        ext i; fin_cases i <;> rfl]; rfl
  simp_rw [hterm, hW2, mul_neg, Finset.sum_neg_distrib]
  congr 1; rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Matrix.mulVec, star_trivial]
  push_cast; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun n _ ↦ by ring

private def piFinThreeEquiv (α : Type*) : (Fin 3 → α) ≃ α × α × α where
  toFun f := (f 0, f 1, f 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b, c⟩; rfl

/-- Third radial derivative from coordinate partial derivatives. -/
theorem radial_deriv_three_of_coords {d : ℕ}
    {W : EuclideanSpace ℝ (Fin d) → ℂ} (hW : ContDiffAt ℝ 3 W 0)
    {κ : Fin d → Fin d → Fin d → ℝ}
    (hW3 : ∀ m n l : Fin d, iteratedFDeriv ℝ 3 W 0
      ![EuclideanSpace.single m (1 : ℝ), EuclideanSpace.single n (1 : ℝ),
        EuclideanSpace.single l (1 : ℝ)] = -Complex.I * (κ m n l : ℂ))
    (θ : EuclideanSpace ℝ (Fin d)) :
    iteratedDeriv 3 (fun t : ℝ ↦ W (t • θ)) 0 =
      -Complex.I * ((∑ m : Fin d, ∑ n : Fin d, ∑ l : Fin d,
        κ m n l * θ m * θ n * θ l : ℝ) : ℂ) := by
  rw [iteratedDeriv_radial_eq_iteratedFDeriv hW θ]
  set M := iteratedFDeriv ℝ 3 W 0
  conv_lhs =>
    rw [show (fun _ : Fin 3 ↦ θ) = fun m ↦ ∑ i : Fin d, θ i • EuclideanSpace.single i (1 : ℝ)
      from funext fun _ ↦ (euclideanSpace_sum_single θ).symm]
  rw [ContinuousMultilinearMap.map_sum M (fun (_ : Fin 3) (i : Fin d) ↦
    θ i • EuclideanSpace.single i (1 : ℝ)),
    Fintype.sum_equiv (piFinThreeEquiv (Fin d)) _
      (fun p : Fin d × Fin d × Fin d ↦ M (fun i : Fin 3 ↦ θ (![p.1, p.2.1, p.2.2] i) •
        EuclideanSpace.single (![p.1, p.2.1, p.2.2] i) (1 : ℝ)))
      (fun α ↦ by congr 1; ext i; fin_cases i <;> rfl),
    Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  have hterm : ∀ m n l : Fin d, M (fun i : Fin 3 ↦ θ (![m, n, l] i) •
      EuclideanSpace.single (![m, n, l] i) (1 : ℝ)) =
      (θ m * θ n * θ l : ℂ) * M ![EuclideanSpace.single m (1 : ℝ),
        EuclideanSpace.single n (1 : ℝ), EuclideanSpace.single l (1 : ℝ)] :=
    fun m n l ↦ by
      rw [multilinear_smul_basis M θ ![m, n, l], Fin.prod_univ_three,
        show (fun i : Fin 3 ↦ EuclideanSpace.single (![m, n, l] i) (1 : ℝ)) =
          ![EuclideanSpace.single m (1 : ℝ), EuclideanSpace.single n (1 : ℝ),
            EuclideanSpace.single l (1 : ℝ)] from by ext i; fin_cases i <;> rfl]
      simp [mul_assoc]
  simp_rw [hterm, hW3]; push_cast
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- First radial directional derivative of $W = U - V$ at $t = 0$:
`iteratedDeriv 1 (fun t : ℝ ↦ (U - V) (t • θ)) 0 = Complex.I * ⟪θ, meanDiff μ ν⟫_ℝ`. -/
theorem iteratedDeriv_radial_logCharFun_diff_zero_one {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 3) μ)
    (hν : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 3) ν)
    {U V : EuclideanSpace ℝ (Fin d) → ℂ} (hU : ContDiffAt ℝ 3 U 0) (hV : ContDiffAt ℝ 3 V 0)
    (hU0 : U 0 = 0) (hV0 : V 0 = 0) (hμU : charFun μ =ᶠ[𝓝 0] Complex.exp ∘ U)
    (hνV : charFun ν =ᶠ[𝓝 0] Complex.exp ∘ V) (θ : EuclideanSpace ℝ (Fin d)) :
    iteratedDeriv 1 (fun t : ℝ ↦ (U - V) (t • θ)) 0 = Complex.I * (⟪θ, meanDiff μ ν⟫_ℝ : ℂ) :=
  radial_deriv_one_of_coords ((hU.sub hV).of_le (by norm_num))
    (fderiv_logCharFun_diff_zero μ ν hμ hν hU hV hU0 hV0 hμU hνV) θ

/-- Second radial directional derivative of $W = U - V$ at $t = 0$:
`iteratedDeriv 2 (fun t : ℝ ↦ (U - V) (t • θ)) 0 = -⟪θ, WithLp.toLp 2 ((covDiff μ ν).mulVec θ)⟫_ℝ`.
-/
theorem iteratedDeriv_radial_logCharFun_diff_zero_two {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 3) μ)
    (hν : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 3) ν)
    {U V : EuclideanSpace ℝ (Fin d) → ℂ} (hU : ContDiffAt ℝ 3 U 0) (hV : ContDiffAt ℝ 3 V 0)
    (hU0 : U 0 = 0) (hV0 : V 0 = 0) (hμU : charFun μ =ᶠ[𝓝 0] Complex.exp ∘ U)
    (hνV : charFun ν =ᶠ[𝓝 0] Complex.exp ∘ V) (θ : EuclideanSpace ℝ (Fin d)) :
    iteratedDeriv 2 (fun t : ℝ ↦ (U - V) (t • θ)) 0 =
      -(⟪θ, WithLp.toLp 2 ((covDiff μ ν).mulVec θ)⟫_ℝ : ℂ) :=
  radial_deriv_two_of_coords ((hU.sub hV).of_le (by norm_num))
    (iteratedFDeriv_logCharFun_diff_zero_two μ ν hμ hν hU hV hU0 hV0 hμU hνV) θ

/-- Third radial directional derivative of $W = U - V$ at $t = 0$:
`iteratedDeriv 3 (fun t : ℝ ↦ (U - V) (t • θ)) 0` equals
`-Complex.I * ∑ m n l, skewDiff μ ν m n l * θ m * θ n * θ l`. -/
theorem iteratedDeriv_radial_logCharFun_diff_zero_three {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 3) μ)
    (hν : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 3) ν)
    {U V : EuclideanSpace ℝ (Fin d) → ℂ} (hU : ContDiffAt ℝ 3 U 0) (hV : ContDiffAt ℝ 3 V 0)
    (hU0 : U 0 = 0) (hV0 : V 0 = 0) (hμU : charFun μ =ᶠ[𝓝 0] Complex.exp ∘ U)
    (hνV : charFun ν =ᶠ[𝓝 0] Complex.exp ∘ V) (θ : EuclideanSpace ℝ (Fin d)) :
    iteratedDeriv 3 (fun t : ℝ ↦ (U - V) (t • θ)) 0 =
      -Complex.I * ((∑ m : Fin d, ∑ n : Fin d, ∑ l : Fin d,
        skewDiff μ ν m n l * θ m * θ n * θ l : ℝ) : ℂ) :=
  radial_deriv_three_of_coords (hU.sub hV)
    (iteratedFDeriv_logCharFun_diff_zero_three μ ν hμ hν hU hV hU0 hV0 hμU hνV) θ


/-- Total symmetry of `skewDiff` under arbitrary permutations of its three coordinate indices. -/
theorem skewDiff_perm {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    (idx : Fin 3 → Fin d) (σ : Equiv.Perm (Fin 3)) :
    skewDiff μ ν (idx (σ 0)) (idx (σ 1)) (idx (σ 2)) =
      skewDiff μ ν (idx 0) (idx 1) (idx 2) := by
  simp only [skewDiff_def]
  have hprod : ∀ (x : EuclideanSpace ℝ (Fin d)) (c : Fin d → ℝ),
      (x (idx (σ 0)) - c (idx (σ 0))) * (x (idx (σ 1)) - c (idx (σ 1))) *
        (x (idx (σ 2)) - c (idx (σ 2))) =
      (x (idx 0) - c (idx 0)) * (x (idx 1) - c (idx 1)) * (x (idx 2) - c (idx 2)) := by
    intro x c
    have h1 : (∏ i : Fin 3, (x (idx (σ i)) - c (idx (σ i)))) =
        ∏ i : Fin 3, (x (idx i) - c (idx i)) :=
      Fintype.prod_equiv σ _ (fun i ↦ x (idx i) - c (idx i)) (fun _ ↦ rfl)
    simpa [Fin.prod_univ_three, mul_assoc] using h1
  refine congrArg₂ (· - ·) ?_ ?_
  · exact integral_congr_ae
      (Filter.Eventually.of_forall fun x ↦ hprod x (fun i ↦ ∫ z : EuclideanSpace ℝ (Fin d), z i ∂μ))
  · exact integral_congr_ae
      (Filter.Eventually.of_forall fun y ↦ hprod y (fun i ↦ ∫ z : EuclideanSpace ℝ (Fin d), z i ∂ν))

private lemma central_prod_three_eq_zero_of_symm {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (hμ : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μ)
    (hSymm : Measure.map (fun x : EuclideanSpace ℝ (Fin d) ↦ (2 : ℝ) • (∫ z, z ∂μ) - x) μ = μ)
    (m n l : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d),
      (x m - ∫ z, z m ∂μ) * (x n - ∫ z, z n ∂μ) * (x l - ∫ z, z l ∂μ) ∂μ = 0 := by
  let c : EuclideanSpace ℝ (Fin d) := ∫ z, z ∂μ
  let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ (2 : ℝ) • c - x
  have hT_meas : Measurable T := by fun_prop
  have hcoord : ∀ i : Fin d, (∫ z : EuclideanSpace ℝ (Fin d), z i ∂μ) = c i := by
    intro i
    have hi := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm hμ
    simpa [c] using hi
  have hfn_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦
      (x m - ∫ z, z m ∂μ) * (x n - ∫ z, z n ∂μ) * (x l - ∫ z, z l ∂μ)) =
      fun x ↦ (x m - c m) * (x n - c n) * (x l - c l) := by
    ext x; simp only [hcoord]
  rw [hfn_eq]
  have haes : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (x m - c m) * (x n - c n) * (x l - c l)) μ := by
    fun_prop
  have hint : ∫ x : EuclideanSpace ℝ (Fin d), (T x m - c m) * (T x n - c n) * (T x l - c l) ∂μ =
      ∫ x : EuclideanSpace ℝ (Fin d), (x m - c m) * (x n - c n) * (x l - c l) ∂μ := by
    have hmap : ∫ x : EuclideanSpace ℝ (Fin d), (x m - c m) * (x n - c n) * (x l - c l)
        ∂(Measure.map T μ) =
        ∫ x : EuclideanSpace ℝ (Fin d), (T x m - c m) * (T x n - c n) * (T x l - c l) ∂μ :=
      integral_map hT_meas.aemeasurable (hSymm.symm ▸ haes)
    rw [← hmap, hSymm]
  have hneg : (fun x : EuclideanSpace ℝ (Fin d) ↦
      (T x m - c m) * (T x n - c n) * (T x l - c l)) =
      fun x ↦ -((x m - c m) * (x n - c n) * (x l - c l)) := by
    ext x
    simp only [T, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hneg, integral_neg] at hint
  linarith

/-- Vanishing of `skewDiff μ ν` when both $\mu$ and $\nu$ are centrally symmetric about their
means, i.e. invariant under $x \mapsto 2 \mathbb{E}[X] - x$. -/
theorem skewDiff_eq_zero_of_symm {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    (hμ : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μ)
    (hν : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ν)
    (hSymmμ : Measure.map (fun x : EuclideanSpace ℝ (Fin d) ↦ (2 : ℝ) • (∫ z, z ∂μ) - x) μ = μ)
    (hSymmν : Measure.map (fun y : EuclideanSpace ℝ (Fin d) ↦ (2 : ℝ) • (∫ z, z ∂ν) - y) ν = ν)
    (m n l : Fin d) :
    skewDiff μ ν m n l = 0 := by
  rw [skewDiff_def, central_prod_three_eq_zero_of_symm μ hμ hSymmμ,
    central_prod_three_eq_zero_of_symm ν hν hSymmν, sub_zero]

end CumulantIdentities

end Papers.arxiv_2505_20647
