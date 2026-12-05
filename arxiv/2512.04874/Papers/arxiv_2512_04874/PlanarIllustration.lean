module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Shorting Dynamics and
   Structured Kernel Regularization", arXiv:2512.04874 (v1), https://arxiv.org/abs/2512.04874.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2512_04874.PlanarShorting

/-!
# Planar Geometric Illustration of Shorting Dynamics

Formalization of the affine KRR decision-boundary rotation and closed-form four-point witness in
Section 6 of James Tian, *Shorting Dynamics and Structured Kernel Regularization*
(`arXiv:2512.04874v1`):

1. **Affine KRR slopes, intercepts, and decision-boundary rotation on `[-1, 1]^2`**:
   in the affine feature space `(s, u) ↦ (s, u, 1)` with shorted kernel
   `K_n((s, u), (s', u')) = s s' + (1 - c)^n u u' + 1`, the KRR estimator is an affine
   function `f_n(s, u) = a_n s + b_n u + d_n` whose nuisance coefficient `b_n` decays
   geometrically as `O((1 - c)^n)`, driving uniform convergence on `[-1, 1]^2` to
   `f_∞(s, u) = a_∞ s + d_∞` and rotating the separating line `f_n(s, u) = 0` to the
   vertical invariant line `s = 0` whenever `d_∞ = 0` and `a_∞ ≠ 0`.
2. **Closed-form four-point witness across `n ∈ {0, 2, 6, ∞}`**:
   explicit four-point dataset in `[-1, 1]^2` labeled by `y_i = Real.sign (s_i + u_i)`
   with `c = 1 / 2`, `λ = 1`, verifying joint non-vacuity and exact decision boundaries
   `s + 4 u = 0` (`n = 0`), `s + u = 0` (`n = 2`), `16 s + u = 0` (`n = 6`), and
   `s = 0` (`n = ∞`).

## Main declarations

* `Papers.«arxiv-2512.04874».planarSignalSlope`,
  `Papers.«arxiv-2512.04874».planarNuisanceSlope`,
  `Papers.«arxiv-2512.04874».planarIntercept`,
  `Papers.«arxiv-2512.04874».planarLimitSignalSlope`,
  `Papers.«arxiv-2512.04874».planarLimitIntercept`,
  `Papers.«arxiv-2512.04874».planarAffineKRR_eq_affine`,
  `Papers.«arxiv-2512.04874».planarAffineLimitKRR_eq_affine`,
  `Papers.«arxiv-2512.04874».abs_planarNuisanceSlope_le_and_tendsto_zero`,
  `Papers.«arxiv-2512.04874».planarAffineKRR_uniform_convergence_and_vertical_boundary`,
  `Papers.«arxiv-2512.04874».planarWitnessSamples`,
  `Papers.«arxiv-2512.04874».planarWitness_trajectory_and_boundary_rotation`.

## Source correspondence

* `skernel.tex` (`arXiv:2512.04874v1`, `\label{sec:6}`):
  - Affine KRR decision-boundary rotation & Figure 6.1 (`skernel.tex:1223-1268`, `\label{fig:sd}`):
    `planarSignalSlope`, `planarNuisanceSlope`, `planarIntercept`,
    `planarLimitSignalSlope`, `planarLimitIntercept`, `planarAffineKRR_eq_affine`,
    `planarAffineLimitKRR_eq_affine`, `abs_planarNuisanceSlope_le_and_tendsto_zero`,
    `planarAffineKRR_uniform_convergence_and_vertical_boundary`, `planarWitnessSamples`,
    `planarWitness_trajectory_and_boundary_rotation`.
-/

public section

noncomputable section

open Filter Topology InnerProductSpace
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2512_04874

/-! ### Affine KRR decision-boundary rotation on `[-1, 1]^2` and four-point witness -/

section AffinePlanarKRR

/-- Signal coefficient `a_n = ∑ i, c_{n, i} s_i` of the `n`-th affine planar KRR estimator. -/
@[expose] def planarSignalSlope {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin 2)) (y : SampleSpace ℝ m)
    {lam : ℝ} (hlam : 0 < lam) (n : ℕ) : ℝ :=
  ∑ i : Fin m,
    (shortingKRRCoeffs planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
      (fun _ _ ↦ planarAffineEffect_mem_effectInterval hc0 hc1)
      X y hlam n).ofLp i * X i 0

/-- Nuisance coefficient `b_n = (1 - c)^n ∑ i, c_{n, i} u_i` of the `n`-th affine planar KRR
estimator. -/
@[expose] def planarNuisanceSlope {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin 2)) (y : SampleSpace ℝ m)
    {lam : ℝ} (hlam : 0 < lam) (n : ℕ) : ℝ :=
  (1 - c) ^ n * ∑ i : Fin m,
    (shortingKRRCoeffs planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
      (fun _ _ ↦ planarAffineEffect_mem_effectInterval hc0 hc1)
      X y hlam n).ofLp i * X i 1

/-- Affine intercept `d_n = ∑ i, c_{n, i}` of the `n`-th affine planar KRR estimator. -/
@[expose] def planarIntercept {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin 2)) (y : SampleSpace ℝ m)
    {lam : ℝ} (hlam : 0 < lam) (n : ℕ) : ℝ :=
  ∑ i : Fin m,
    (shortingKRRCoeffs planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
      (fun _ _ ↦ planarAffineEffect_mem_effectInterval hc0 hc1)
      X y hlam n).ofLp i

/-- Limiting signal coefficient `a_∞ = ∑ i, c_{∞, i} s_i` of the shorted planar KRR estimator. -/
@[expose] def planarLimitSignalSlope {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin 2)) (y : SampleSpace ℝ m)
    {lam : ℝ} (hlam : 0 < lam) : ℝ :=
  ∑ i : Fin m,
    (shortingLimitKRRCoeffs planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
      (fun _ _ ↦ planarAffineEffect_mem_effectInterval hc0 hc1)
      X y hlam).ofLp i * X i 0

/-- Limiting intercept `d_∞ = ∑ i, c_{∞, i}` of the shorted planar KRR estimator. -/
@[expose] def planarLimitIntercept {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin 2)) (y : SampleSpace ℝ m)
    {lam : ℝ} (hlam : 0 < lam) : ℝ :=
  ∑ i : Fin m,
    (shortingLimitKRRCoeffs planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
      (fun _ _ ↦ planarAffineEffect_mem_effectInterval hc0 hc1)
      X y hlam).ofLp i

private lemma real_clm_apply_eq_mul_one (L : ℝ →L[ℝ] ℝ) (r : ℝ) : L r = L 1 * r := by
  have hr : r = r • (1 : ℝ) := by simp
  conv_lhs => rw [hr, map_smul, smul_eq_mul, mul_comm]

/-- Affine form of the planar KRR estimator: for every `n : ℕ` and
`x : EuclideanSpace ℝ (Fin 2)`, `f_n(s, u) = a_n s + b_n u + d_n`. -/
theorem planarAffineKRR_eq_affine {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin 2)) (y : SampleSpace ℝ m)
    {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    shortingKRRAmbient planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
      (fun _ _ ↦ planarAffineEffect_mem_effectInterval hc0 hc1)
      X y hlam n x =
      planarSignalSlope hc0 hc1 X y hlam n * x 0 +
        planarNuisanceSlope hc0 hc1 X y hlam n * x 1 +
        planarIntercept hc0 hc1 X y hlam n := by
  rw [shortingKRRAmbient_apply]
  set cn := shortingKRRCoeffs planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
    (fun _ _ ↦ planarAffineEffect_mem_effectInterval hc0 hc1)
    X y hlam n
  have hterm (i : Fin m) :
      shortingKernel planarAffineBaseKernel (fun _ ↦ planarAffineEffect c) n x (X i) (cn.ofLp i) =
        (cn.ofLp i * X i 0) * x 0 +
          (1 - c) ^ n * ((cn.ofLp i * X i 1) * x 1) + cn.ofLp i := by
    rw [real_clm_apply_eq_mul_one,
      ← planarAffineKernel_def c n, planarAffineKernel_apply_one hc0 hc1 n x (X i)]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  dsimp [planarSignalSlope, planarNuisanceSlope, planarIntercept, cn]
  ring

/-- Affine form of the limiting planar KRR estimator:
`f_∞(s, u) = a_∞ s + d_∞`, depending solely on the signal coordinate `s`. -/
theorem planarAffineLimitKRR_eq_affine {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin 2)) (y : SampleSpace ℝ m)
    {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin 2)) :
    shortingLimitKRRAmbient planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
      (fun _ _ ↦ planarAffineEffect_mem_effectInterval hc0.le hc1.le)
      X y hlam x =
      planarLimitSignalSlope hc0.le hc1.le X y hlam * x 0 +
        planarLimitIntercept hc0.le hc1.le X y hlam := by
  rw [shortingLimitKRRAmbient_apply]
  set cinf := shortingLimitKRRCoeffs planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
    (fun _ _ ↦ planarAffineEffect_mem_effectInterval hc0.le hc1.le)
    X y hlam
  have hterm (i : Fin m) :
      shortingLimitKernel planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
        (fun _ _ ↦ planarAffineEffect_mem_effectInterval hc0.le hc1.le)
        x (X i) (cinf.ofLp i) =
        (cinf.ofLp i * X i 0) * x 0 + cinf.ofLp i := by
    rw [real_clm_apply_eq_mul_one]
    have heq : shortingLimitKernel planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
        (fun _ _ ↦ planarAffineEffect_mem_effectInterval hc0.le hc1.le) x (X i) 1 =
        planarAffineLimitKernel hc0 hc1 x (X i) 1 := rfl
    rw [heq, planarAffineLimitKernel_apply_one hc0 hc1 x (X i)]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  rfl

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a t ha ih =>
    have ha' : Tendsto (f a) atTop (𝓝 (g a)) := hf a (Finset.mem_insert_self a t)
    have ht' : Tendsto (fun n ↦ ∑ i ∈ t, f i n) atTop (𝓝 (∑ i ∈ t, g i)) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert ha] using ha'.add ht'

/-- Geometric nuisance decay on `[-1, 1]^2`: when `|X i 1| ≤ 1` for all `i` and `0 < c < 1`,
`|b_n| ≤ (1 - c)^n * (m * (lam⁻¹ * ‖y‖))` and `b_n → 0` as `n → ∞`. -/
theorem abs_planarNuisanceSlope_le_and_tendsto_zero {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin 2)) (hX1 : ∀ i, |X i 1| ≤ 1)
    (y : SampleSpace ℝ m) {lam : ℝ} (hlam : 0 < lam) :
    (∀ n : ℕ, |planarNuisanceSlope hc0.le hc1.le X y hlam n| ≤
      (1 - c) ^ n * ((m : ℝ) * (lam⁻¹ * ‖y‖))) ∧
    Tendsto (planarNuisanceSlope hc0.le hc1.le X y hlam) atTop (𝓝 0) := by
  have hT : ∀ k ≥ 1, 0 ≤ planarAffineEffect c ∧ planarAffineEffect c ≤ 1 := fun _ _ ↦
    planarAffineEffect_mem_effectInterval hc0.le hc1.le
  have hbound (n : ℕ) :
      |planarNuisanceSlope hc0.le hc1.le X y hlam n| ≤
        (1 - c) ^ n * ((m : ℝ) * (lam⁻¹ * ‖y‖)) := by
    rw [planarNuisanceSlope, abs_mul, abs_of_nonneg (pow_nonneg (by linarith) n)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) n)
    set cn := shortingKRRCoeffs planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
      hT X y hlam n
    have hcn_norm : ‖cn‖ ≤ lam⁻¹ * ‖y‖ :=
      norm_shortingKRRCoeffs_le planarAffineBaseKernel (fun _ ↦ planarAffineEffect c) hT X y hlam n
    have hcoord (i : Fin m) : |cn.ofLp i * X i 1| ≤ lam⁻¹ * ‖y‖ := by
      rw [abs_mul]
      have hci : |cn.ofLp i| ≤ ‖cn‖ := PiLp.norm_apply_le cn i
      calc |cn.ofLp i| * |X i 1|
          ≤ ‖cn‖ * 1 := mul_le_mul hci (hX1 i) (abs_nonneg _) (norm_nonneg _)
        _ = ‖cn‖ := mul_one _
        _ ≤ lam⁻¹ * ‖y‖ := hcn_norm
    calc |∑ i : Fin m, cn.ofLp i * X i 1|
        ≤ ∑ i : Fin m, |cn.ofLp i * X i 1| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m, (lam⁻¹ * ‖y‖) := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (m : ℝ) * (lam⁻¹ * ‖y‖) := by simp
  refine ⟨hbound, ?_⟩
  have hpow : Tendsto (fun n : ℕ ↦ (1 - c) ^ n * ((m : ℝ) * (lam⁻¹ * ‖y‖))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).mul_const
      ((m : ℝ) * (lam⁻¹ * ‖y‖))
  have hnorm : Tendsto (fun n ↦ ‖planarNuisanceSlope hc0.le hc1.le X y hlam n‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun _ ↦ norm_nonneg _) fun n ↦ by simpa only [Real.norm_eq_abs] using hbound n
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- Uniform convergence on `[-1, 1]^2` and vertical invariant decision boundary: for any finite
dataset `X` in `ℝ²`, labels `y : SampleSpace ℝ m`, `0 < c < 1`, and `0 < lam`:
1. `(a_n, b_n, d_n) → (a_∞, 0, d_∞)` and `f_n → f_∞` uniformly on `[-1, 1]^2`.
2. The limiting decision boundary is `{ x | a_∞ * x 0 + d_∞ = 0 }`, which coincides with the
   vertical line `{ x | x 0 = 0 } = planarNuisanceSubspace` whenever `d_∞ = 0` and `a_∞ ≠ 0`. -/
theorem planarAffineKRR_uniform_convergence_and_vertical_boundary
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin 2)) (y : SampleSpace ℝ m)
    {lam : ℝ} (hlam : 0 < lam) :
    (Tendsto (planarSignalSlope hc0.le hc1.le X y hlam) atTop
        (𝓝 (planarLimitSignalSlope hc0.le hc1.le X y hlam)) ∧
      Tendsto (planarNuisanceSlope hc0.le hc1.le X y hlam) atTop (𝓝 0) ∧
      Tendsto (planarIntercept hc0.le hc1.le X y hlam) atTop
        (𝓝 (planarLimitIntercept hc0.le hc1.le X y hlam))) ∧
    (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : EuclideanSpace ℝ (Fin 2),
      |x 0| ≤ 1 → |x 1| ≤ 1 →
      |shortingKRRAmbient planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
        (fun _ _ ↦ planarAffineEffect_mem_effectInterval hc0.le hc1.le)
        X y hlam n x -
       shortingLimitKRRAmbient planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
        (fun _ _ ↦ planarAffineEffect_mem_effectInterval hc0.le hc1.le)
        X y hlam x| < ε) ∧
    ({ x : EuclideanSpace ℝ (Fin 2) |
        shortingLimitKRRAmbient planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
          (fun _ _ ↦ planarAffineEffect_mem_effectInterval hc0.le hc1.le)
          X y hlam x = 0 } =
      { x : EuclideanSpace ℝ (Fin 2) |
        planarLimitSignalSlope hc0.le hc1.le X y hlam * x 0 +
          planarLimitIntercept hc0.le hc1.le X y hlam = 0 }) ∧
    (planarLimitIntercept hc0.le hc1.le X y hlam = 0 →
      planarLimitSignalSlope hc0.le hc1.le X y hlam ≠ 0 →
      { x : EuclideanSpace ℝ (Fin 2) |
        shortingLimitKRRAmbient planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
          (fun _ _ ↦ planarAffineEffect_mem_effectInterval hc0.le hc1.le)
          X y hlam x = 0 } = (planarNuisanceSubspace : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hT : ∀ k ≥ 1, 0 ≤ planarAffineEffect c ∧ planarAffineEffect c ≤ 1 := fun _ _ ↦
    planarAffineEffect_mem_effectInterval hc0.le hc1.le
  have hclim := tendsto_shortingKRRCoeffs planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
    hT X y hlam
  have hcoord_lim (i : Fin m) :
      Tendsto (fun n ↦ (shortingKRRCoeffs planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
          hT X y hlam n).ofLp i) atTop
        (𝓝 ((shortingLimitKRRCoeffs planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
          hT X y hlam).ofLp i)) :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).continuous.tendsto _ |>.comp hclim
      |> (continuous_apply i).continuousAt.tendsto.comp)
  have ha_lim : Tendsto (planarSignalSlope hc0.le hc1.le X y hlam) atTop
      (𝓝 (planarLimitSignalSlope hc0.le hc1.le X y hlam)) :=
    tendsto_finset_sum_real Finset.univ fun i _ ↦ (hcoord_lim i).mul_const (X i 0)
  have hb_lim : Tendsto (planarNuisanceSlope hc0.le hc1.le X y hlam) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 - c) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
    have hsum_u : Tendsto (fun n ↦ ∑ i : Fin m,
        (shortingKRRCoeffs planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
          hT X y hlam n).ofLp i * X i 1) atTop
        (𝓝 (∑ i : Fin m,
          (shortingLimitKRRCoeffs planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
            hT X y hlam).ofLp i * X i 1)) :=
      tendsto_finset_sum_real Finset.univ fun i _ ↦ (hcoord_lim i).mul_const (X i 1)
    unfold planarNuisanceSlope
    simpa using hpow.mul hsum_u
  have hd_lim : Tendsto (planarIntercept hc0.le hc1.le X y hlam) atTop
      (𝓝 (planarLimitIntercept hc0.le hc1.le X y hlam)) :=
    tendsto_finset_sum_real Finset.univ fun i _ ↦ hcoord_lim i
  have herr_lim : Tendsto (fun n ↦
      |planarSignalSlope hc0.le hc1.le X y hlam n -
        planarLimitSignalSlope hc0.le hc1.le X y hlam| +
      |planarNuisanceSlope hc0.le hc1.le X y hlam n| +
      |planarIntercept hc0.le hc1.le X y hlam n -
        planarLimitIntercept hc0.le hc1.le X y hlam|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ |planarSignalSlope hc0.le hc1.le X y hlam n -
        planarLimitSignalSlope hc0.le hc1.le X y hlam|) atTop (𝓝 0) := by
      simpa only [Real.norm_eq_abs] using
        (tendsto_iff_norm_sub_tendsto_zero.mp ha_lim)
    have h2 : Tendsto (fun n ↦ |planarNuisanceSlope hc0.le hc1.le X y hlam n|) atTop (𝓝 0) := by
      simpa only [Real.norm_eq_abs] using tendsto_zero_iff_norm_tendsto_zero.mp hb_lim
    have h3 : Tendsto (fun n ↦ |planarIntercept hc0.le hc1.le X y hlam n -
        planarLimitIntercept hc0.le hc1.le X y hlam|) atTop (𝓝 0) := by
      simpa only [Real.norm_eq_abs] using
        (tendsto_iff_norm_sub_tendsto_zero.mp hd_lim)
    simpa using (h1.add h2).add h3
  refine ⟨⟨ha_lim, hb_lim, hd_lim⟩, ?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp herr_lim) ε hε
    refine ⟨N, fun n hn x hx0 hx1 ↦ ?_⟩
    rw [planarAffineKRR_eq_affine hc0.le hc1.le X y hlam n x,
      planarAffineLimitKRR_eq_affine hc0 hc1 X y hlam x]
    set da := planarSignalSlope hc0.le hc1.le X y hlam n -
      planarLimitSignalSlope hc0.le hc1.le X y hlam
    set bn := planarNuisanceSlope hc0.le hc1.le X y hlam n
    set dd := planarIntercept hc0.le hc1.le X y hlam n -
      planarLimitIntercept hc0.le hc1.le X y hlam
    have hsplit : (planarSignalSlope hc0.le hc1.le X y hlam n * x 0 + bn * x 1 +
          planarIntercept hc0.le hc1.le X y hlam n) -
        (planarLimitSignalSlope hc0.le hc1.le X y hlam * x 0 +
          planarLimitIntercept hc0.le hc1.le X y hlam) =
        da * x 0 + bn * x 1 + dd := by
      dsimp [da, bn, dd]
      ring
    have htri : |da * x 0 + bn * x 1 + dd| ≤ |da| + |bn| + |dd| := by
      have h0 : |da| * |x 0| ≤ |da| * 1 := mul_le_mul_of_nonneg_left hx0 (abs_nonneg _)
      have h1 : |bn| * |x 1| ≤ |bn| * 1 := mul_le_mul_of_nonneg_left hx1 (abs_nonneg _)
      calc |da * x 0 + bn * x 1 + dd|
          ≤ |da * x 0 + bn * x 1| + |dd| := abs_add_le _ _
        _ ≤ (|da * x 0| + |bn * x 1|) + |dd| := by linarith [abs_add_le (da * x 0) (bn * x 1)]
        _ = |da| * |x 0| + |bn| * |x 1| + |dd| := by rw [abs_mul, abs_mul]
        _ ≤ |da| + |bn| + |dd| := by linarith
    have hNn := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNn
    exact (hsplit ▸ htri).trans_lt hNn
  · ext x
    simp only [Set.mem_ofPred_eq, planarAffineLimitKRR_eq_affine hc0 hc1 X y hlam x]
  · intro hd0 ha0
    ext x
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_planarNuisanceSubspace_iff,
      planarAffineLimitKRR_eq_affine hc0 hc1 X y hlam x, hd0, add_zero, mul_eq_zero, ha0,
      false_or]

/-- Explicit four-point witness dataset `[(1, 1), (0, 1), (0, -1), (-1, -1)]` in `[-1, 1]^2`. -/
@[expose] def planarWitnessSamples : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ),
    WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ),
    WithLp.toLp 2 (![0, -1] : Fin 2 → ℝ),
    WithLp.toLp 2 (![-1, -1] : Fin 2 → ℝ)]

/-- Closed-form four-point witness: on `planarWitnessSamples ⊂ [-1, 1]^2` with tilted labels
`y_i = Real.sign (s_i + u_i)` (`α = 1`), damping rate `c = 1 / 2`, and regularization `λ = 1`:
1. For every `n : ℕ`, `a_n = 2 / (8 * (1 / 2)^n + 3)`, `b_n = 8 * (1 / 2)^n / (8 * (1 / 2)^n + 3)`,
   and `d_n = 0`.
2. At `n ∈ {0, 2, 6, ∞}`, the decision boundary `f_n(s, u) = 0` rotates strictly from the oblique
   line `s + 4 u = 0` (`n = 0`), through `s + u = 0` (`n = 2`) and `16 s + u = 0` (`n = 6`), to
   the vertical invariant line `s = 0` (`n = ∞`). -/
theorem planarWitness_trajectory_and_boundary_rotation :
    let c : ℝ := 1 / 2
    have hc0 : (0 : ℝ) < c := by norm_num
    have hc1 : c < 1 := by norm_num
    let lam : ℝ := 1
    have hlam : (0 : ℝ) < lam := by norm_num
    let y : SampleSpace ℝ 4 := WithLp.toLp 2 fun i : Fin 4 ↦
      Real.sign (planarWitnessSamples i 0 + 1 * planarWitnessSamples i 1)
    (∀ i : Fin 4, |planarWitnessSamples i 0| ≤ 1 ∧ |planarWitnessSamples i 1| ≤ 1) ∧
    (∀ n : ℕ,
      planarSignalSlope hc0.le hc1.le planarWitnessSamples y hlam n =
        2 / (8 * (1 / 2 : ℝ) ^ n + 3) ∧
      planarNuisanceSlope hc0.le hc1.le planarWitnessSamples y hlam n =
        8 * (1 / 2 : ℝ) ^ n / (8 * (1 / 2 : ℝ) ^ n + 3) ∧
      planarIntercept hc0.le hc1.le planarWitnessSamples y hlam n = 0) ∧
    (planarLimitSignalSlope hc0.le hc1.le planarWitnessSamples y hlam = 2 / 3 ∧
      planarLimitIntercept hc0.le hc1.le planarWitnessSamples y hlam = 0) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2),
      (shortingKRRAmbient planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
        (fun _ _ ↦ planarAffineEffect_mem_effectInterval hc0.le hc1.le)
        planarWitnessSamples y hlam 0 x = 0 ↔ x 0 + 4 * x 1 = 0) ∧
      (shortingKRRAmbient planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
        (fun _ _ ↦ planarAffineEffect_mem_effectInterval hc0.le hc1.le)
        planarWitnessSamples y hlam 2 x = 0 ↔ x 0 + x 1 = 0) ∧
      (shortingKRRAmbient planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
        (fun _ _ ↦ planarAffineEffect_mem_effectInterval hc0.le hc1.le)
        planarWitnessSamples y hlam 6 x = 0 ↔ 16 * x 0 + x 1 = 0) ∧
      (shortingLimitKRRAmbient planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
        (fun _ _ ↦ planarAffineEffect_mem_effectInterval hc0.le hc1.le)
        planarWitnessSamples y hlam x = 0 ↔ x 0 = 0)) := by
  intro c hc0 hc1 lam hlam y
  have hT : ∀ k ≥ 1, 0 ≤ planarAffineEffect c ∧ planarAffineEffect c ≤ 1 := fun _ _ ↦
    planarAffineEffect_mem_effectInterval hc0.le hc1.le
  have hy_vals : y.ofLp 0 = 1 ∧ y.ofLp 1 = 1 ∧ y.ofLp 2 = -1 ∧ y.ofLp 3 = -1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h : planarWitnessSamples 0 0 + 1 * planarWitnessSamples 0 1 = 2 := by
        simp [planarWitnessSamples]; norm_num
      change Real.sign (planarWitnessSamples 0 0 + 1 * planarWitnessSamples 0 1) = 1
      rw [h]
      exact Real.sign_of_pos (by norm_num)
    · have h : planarWitnessSamples 1 0 + 1 * planarWitnessSamples 1 1 = 1 := by
        simp [planarWitnessSamples]
      change Real.sign (planarWitnessSamples 1 0 + 1 * planarWitnessSamples 1 1) = 1
      rw [h]
      exact Real.sign_of_pos (by norm_num)
    · have h : planarWitnessSamples 2 0 + 1 * planarWitnessSamples 2 1 = -1 := by
        simp [planarWitnessSamples]
      change Real.sign (planarWitnessSamples 2 0 + 1 * planarWitnessSamples 2 1) = -1
      rw [h]
      exact Real.sign_of_neg (by norm_num)
    · have h : planarWitnessSamples 3 0 + 1 * planarWitnessSamples 3 1 = -2 := by
        simp [planarWitnessSamples]; norm_num
      change Real.sign (planarWitnessSamples 3 0 + 1 * planarWitnessSamples 3 1) = -1
      rw [h]
      exact Real.sign_of_neg (by norm_num)
  have hbox : ∀ i : Fin 4, |planarWitnessSamples i 0| ≤ 1 ∧ |planarWitnessSamples i 1| ≤ 1 := by
    intro i
    fin_cases i <;> simp [planarWitnessSamples]
  have hcn_eq (n : ℕ) :
      shortingKRRCoeffs planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
        hT planarWitnessSamples y hlam n =
        WithLp.toLp 2 ((1 / (8 * (1 / 2 : ℝ) ^ n + 3)) • (![1, 3, -3, -1] : Fin 4 → ℝ)) := by
    set w : SampleSpace ℝ 4 :=
      WithLp.toLp 2 ((1 / (8 * (1 / 2 : ℝ) ^ n + 3)) • (![1, 3, -3, -1] : Fin 4 → ℝ))
    have hsys : (shortingGramOp planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
        planarWitnessSamples n +
        (lam : ℝ) • (1 : SampleSpace ℝ 4 →L[ℝ] SampleSpace ℝ 4)) w = y := by
      ext i
      rw [add_apply, smul_apply, one_apply_eq_self, PiLp.add_apply, PiLp.smul_apply,
        shortingGramOp_apply, Fin.sum_univ_four]
      have hker (j : Fin 4) :
          shortingKernel planarAffineBaseKernel (fun _ ↦ planarAffineEffect c) n
            (planarWitnessSamples i) (planarWitnessSamples j) (w.ofLp j) =
            (planarWitnessSamples i 0 * planarWitnessSamples j 0 +
              (1 - c) ^ n * (planarWitnessSamples i 1 * planarWitnessSamples j 1) + 1) *
              w.ofLp j := by
        rw [real_clm_apply_eq_mul_one, ← planarAffineKernel_def c n,
          planarAffineKernel_apply_one hc0.le hc1.le n]
      simp_rw [hker]
      have hc_sub : (1 - c : ℝ) = 1 / 2 := by norm_num [c]
      fin_cases i
      · simp [w, planarWitnessSamples, hy_vals.1, hc_sub, lam]
        field_simp
        ring
      · simp [w, planarWitnessSamples, hy_vals.2.1, hc_sub, lam]
        field_simp
        ring
      · simp [w, planarWitnessSamples, hy_vals.2.2.1, hc_sub, lam]
        field_simp
        ring
      · simp [w, planarWitnessSamples, hy_vals.2.2.2, hc_sub, lam]
        field_simp
        ring
    have hres := congrArg
      (ContinuousLinearMap.resolventOp
        (shortingGramOp planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
          planarWitnessSamples n)
        (shortingGramOp_nonneg planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
          hT planarWitnessSamples n) hlam) hsys
    have hlhs : ContinuousLinearMap.resolventOp
        (shortingGramOp planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
          planarWitnessSamples n)
        (shortingGramOp_nonneg planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
          hT planarWitnessSamples n) hlam
        ((shortingGramOp planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
          planarWitnessSamples n +
          (lam : ℝ) • (1 : SampleSpace ℝ 4 →L[ℝ] SampleSpace ℝ 4)) w) = w :=
      congrArg (fun L : SampleSpace ℝ 4 →L[ℝ] SampleSpace ℝ 4 ↦ L w)
        (ContinuousLinearMap.resolventOp_comp_add_smul
          (shortingGramOp planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
            planarWitnessSamples n)
          (shortingGramOp_nonneg planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
            hT planarWitnessSamples n) hlam)
    rw [hlhs] at hres
    exact hres.symm
  have hslopes (n : ℕ) :
      planarSignalSlope hc0.le hc1.le planarWitnessSamples y hlam n =
        2 / (8 * (1 / 2 : ℝ) ^ n + 3) ∧
      planarNuisanceSlope hc0.le hc1.le planarWitnessSamples y hlam n =
        8 * (1 / 2 : ℝ) ^ n / (8 * (1 / 2 : ℝ) ^ n + 3) ∧
      planarIntercept hc0.le hc1.le planarWitnessSamples y hlam n = 0 := by
    have hc_sub : (1 - c : ℝ) = 1 / 2 := by norm_num [c]
    refine ⟨?_, ?_, ?_⟩
    · rw [planarSignalSlope, hcn_eq n, Fin.sum_univ_four]
      simp [planarWitnessSamples]
      ring
    · rw [planarNuisanceSlope, hcn_eq n, Fin.sum_univ_four, hc_sub]
      simp [planarWitnessSamples]
      ring
    · rw [planarIntercept, hcn_eq n, Fin.sum_univ_four]
      simp only [Pi.smul_apply, smul_eq_mul, Fin.isValue, Function.comp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail]
      ring
  have hcinf_eq :
      shortingLimitKRRCoeffs planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
        hT planarWitnessSamples y hlam =
        WithLp.toLp 2 ((1 / 3 : ℝ) • (![1, 3, -3, -1] : Fin 4 → ℝ)) := by
    set winf : SampleSpace ℝ 4 := WithLp.toLp 2 ((1 / 3 : ℝ) • (![1, 3, -3, -1] : Fin 4 → ℝ))
    have hsys : (shortingLimitGramOp planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
        hT planarWitnessSamples +
        (lam : ℝ) • (1 : SampleSpace ℝ 4 →L[ℝ] SampleSpace ℝ 4)) winf = y := by
      ext i
      rw [add_apply, smul_apply, one_apply_eq_self, PiLp.add_apply, PiLp.smul_apply,
        shortingLimitGramOp_apply, Fin.sum_univ_four]
      have hker (j : Fin 4) :
          shortingLimitKernel planarAffineBaseKernel (fun _ ↦ planarAffineEffect c) hT
            (planarWitnessSamples i) (planarWitnessSamples j) (winf.ofLp j) =
            (planarWitnessSamples i 0 * planarWitnessSamples j 0 + 1) * winf.ofLp j := by
        rw [real_clm_apply_eq_mul_one]
        have heq : shortingLimitKernel planarAffineBaseKernel (fun _ ↦ planarAffineEffect c) hT
            (planarWitnessSamples i) (planarWitnessSamples j) 1 =
            planarAffineLimitKernel hc0 hc1 (planarWitnessSamples i) (planarWitnessSamples j) 1 :=
          rfl
        rw [heq, planarAffineLimitKernel_apply_one hc0 hc1]
      simp_rw [hker]
      fin_cases i
      · simp [winf, planarWitnessSamples, hy_vals.1, lam]
        norm_num
      · simp [winf, planarWitnessSamples, hy_vals.2.1, lam]
      · simp [winf, planarWitnessSamples, hy_vals.2.2.1, lam]
      · simp [winf, planarWitnessSamples, hy_vals.2.2.2, lam]
        norm_num
    have hres := congrArg
      (ContinuousLinearMap.resolventOp
        (shortingLimitGramOp planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
          hT planarWitnessSamples)
        (shortingLimitGramOp_nonneg planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
          hT planarWitnessSamples) hlam) hsys
    have hlhs : ContinuousLinearMap.resolventOp
        (shortingLimitGramOp planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
          hT planarWitnessSamples)
        (shortingLimitGramOp_nonneg planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
          hT planarWitnessSamples) hlam
        ((shortingLimitGramOp planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
          hT planarWitnessSamples +
          (lam : ℝ) • (1 : SampleSpace ℝ 4 →L[ℝ] SampleSpace ℝ 4)) winf) = winf :=
      congrArg (fun L : SampleSpace ℝ 4 →L[ℝ] SampleSpace ℝ 4 ↦ L winf)
        (ContinuousLinearMap.resolventOp_comp_add_smul
          (shortingLimitGramOp planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
            hT planarWitnessSamples)
          (shortingLimitGramOp_nonneg planarAffineBaseKernel (fun _ ↦ planarAffineEffect c)
            hT planarWitnessSamples) hlam)
    rw [hlhs] at hres
    exact hres.symm
  have hlim_slopes :
      planarLimitSignalSlope hc0.le hc1.le planarWitnessSamples y hlam = 2 / 3 ∧
      planarLimitIntercept hc0.le hc1.le planarWitnessSamples y hlam = 0 := by
    refine ⟨?_, ?_⟩
    · rw [planarLimitSignalSlope, hcinf_eq, Fin.sum_univ_four]
      simp [planarWitnessSamples]
      norm_num
    · rw [planarLimitIntercept, hcinf_eq, Fin.sum_univ_four]
      simp only [Pi.smul_apply, smul_eq_mul, Fin.isValue, Function.comp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail]
      ring
  refine ⟨hbox, hslopes, hlim_slopes, fun x ↦ ?_⟩
  obtain ⟨ha0, hb0, hd0⟩ := hslopes 0
  obtain ⟨ha2, hb2, hd2⟩ := hslopes 2
  obtain ⟨ha6, hb6, hd6⟩ := hslopes 6
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [planarAffineKRR_eq_affine hc0.le hc1.le planarWitnessSamples y hlam 0 x, ha0, hb0, hd0]
    constructor <;> intro h <;> linarith
  · rw [planarAffineKRR_eq_affine hc0.le hc1.le planarWitnessSamples y hlam 2 x, ha2, hb2, hd2]
    constructor <;> intro h <;> linarith
  · rw [planarAffineKRR_eq_affine hc0.le hc1.le planarWitnessSamples y hlam 6 x, ha6, hb6, hd6]
    constructor <;> intro h <;> linarith
  · rw [planarAffineLimitKRR_eq_affine hc0 hc1 planarWitnessSamples y hlam x,
      hlim_slopes.1, hlim_slopes.2]
    constructor <;> intro h <;> linarith

end AffinePlanarKRR

end Papers.arxiv_2512_04874

end
