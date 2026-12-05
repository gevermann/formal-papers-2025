module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Borkar, Parthe Pandit, "Asymptotic
   convexity of wide and shallow neural networks", arXiv:2507.01044 (v1),
   https://arxiv.org/abs/2507.01044. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Topology.UniformSpace.Ascoli
public import Papers.arxiv_2507_01044.ExponentialKernel
public import Papers.arxiv_2507_01044.Notation

/-!
# Error Objectives and Equicontinuous Argmin Stability

This module formalizes the prediction error functions, finite- and infinite-width kernel-weighted
objectives `Φ_N^{α,n}` and `Φ_∞^{α,n}`, and Theorem II.1 on equicontinuous
pointwise-to-uniform convergence and stability of global minimizers from Section II of Vivek S.
Borkar and Parthe Pandit, *"Asymptotic convexity of wide and shallow neural networks"*
(`arXiv:2507.01044v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_01044.errorVec`, `Papers.arxiv_2507_01044.errorFun`: vector and scalar
  prediction error maps `g(x, y; β) = y - f_β(x)`.
* `Papers.arxiv_2507_01044.phiFinite`, `Papers.arxiv_2507_01044.phiInfinite`,
  `Papers.arxiv_2507_01044.phiFiniteVec`, `Papers.arxiv_2507_01044.phiInfiniteVec`:
  finite-width and infinite-width kernel-weighted objectives `(2.3)` and `(2.4)`, with explicit
  quantitative tail bounds `abs_phiFinite_sub_phiInfinite_le` and
  `norm_phiFiniteVec_sub_phiInfiniteVec_le`.
* `Papers.arxiv_2507_01044.tendstoUniformlyOn_of_equicontinuousOn`,
  `Papers.arxiv_2507_01044.mem_argminOn_of_mapClusterPt`,
  `Papers.arxiv_2507_01044.theorem_2_1_uniform`,
  `Papers.arxiv_2507_01044.theorem_2_1_argmin_clusterPt`,
  `Papers.arxiv_2507_01044.theorem_2_1_argmin_subseq`,
  `Papers.arxiv_2507_01044.theorem_2_1`: Theorem II.1.

## Source correspondence

* Section II, Items 5–7, equations `(2.3)` `\label{Phi}` and `(2.4)` `\label{Phi1}`
  (lines 117–128): `errorVec`, `errorFun`, `phiFinite`, `phiInfinite`, `phiFiniteVec`,
  `phiInfiniteVec`, `abs_phiFinite_sub_phiInfinite_le`, `tendsto_phiFinite_atTop`,
  `norm_phiFiniteVec_sub_phiInfiniteVec_le`, `tendsto_phiFiniteVec_atTop`.
* Section II, Theorem II.1 `\label{equic}` (lines 136–142):
  `tendstoUniformlyOn_of_equicontinuousOn`, `mem_argminOn_of_mapClusterPt`,
  `theorem_2_1_uniform`, `theorem_2_1_argmin_clusterPt`, `theorem_2_1_argmin_subseq`,
  `theorem_2_1`.
-/

public section

namespace Papers.arxiv_2507_01044

open Filter Topology Set Finset
open scoped NNReal Uniformity UniformConvergence

variable {p d s : ℕ}

/-! ### Error Functions and Kernel-Weighted Objectives `Φ_N^{α,n}` and `Φ_∞^{α,n}` -/

/-- Vector-valued prediction error `g(x, y; β) = y - f_β(x)` in `ℝ^s`. -/
def errorVec (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin s))
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin s))
    (β : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin s) :=
  y - f β x

theorem errorVec_def
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin s))
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin s))
    (β : EuclideanSpace ℝ (Fin p)) :
    errorVec f x y β = y - f β x := by rfl

@[simp, grind =]
theorem errorVec_apply
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin s))
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin s))
    (β : EuclideanSpace ℝ (Fin p)) (j : Fin s) :
    errorVec f x y β j = y j - f β x j := by rfl

@[simp]
theorem errorVec_ioMap
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin s))
    (x : EuclideanSpace ℝ (Fin d)) (βStar β : EuclideanSpace ℝ (Fin p))
    (ξ : EuclideanSpace ℝ (Fin s)) :
    errorVec f x (ioMap f βStar x ξ) β = ξ + (f βStar x - f β x) := by
  ext j
  simp [errorVec, ioMap_apply]
  ring

/-- Scalar prediction error `g(x, y; β) = y - f_β(x)` in `ℝ`. -/
def errorFun (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  y - f β x

theorem errorFun_def (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    errorFun f x y β = y - f β x := by rfl

@[simp, grind =]
theorem errorFun_apply (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    errorFun f x y β = y - f β x := by rfl

/-- The finite-width kernel-weighted objective
`Φ_N^{α,n}(B_N) = ∑_{i=-N}^N K_N^α(i) g_i(β_i)`. -/
noncomputable def phiFinite (α : ℝ) (N : ℕ)
    (g : ℤ → EuclideanSpace ℝ (Fin p) → ℝ)
    (B : ℤ → EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ i ∈ symmIcc N, kernelFinite α N i * g i (B i)

theorem phiFinite_def (α : ℝ) (N : ℕ) (g : ℤ → EuclideanSpace ℝ (Fin p) → ℝ)
    (B : ℤ → EuclideanSpace ℝ (Fin p)) :
    phiFinite α N g B = ∑ i ∈ symmIcc N, kernelFinite α N i * g i (B i) := by rfl

/-- The infinite-width kernel-weighted objective
`Φ_∞^{α,n}(B_∞) = ∑_{i=-∞}^∞ K_∞^α(i) g_i(β_i)`. -/
noncomputable def phiInfinite (α : ℝ)
    (g : ℤ → EuclideanSpace ℝ (Fin p) → ℝ)
    (B : ℤ → EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑' i : ℤ, kernelInfinite α i * g i (B i)

theorem phiInfinite_def (α : ℝ) (g : ℤ → EuclideanSpace ℝ (Fin p) → ℝ)
    (B : ℤ → EuclideanSpace ℝ (Fin p)) :
    phiInfinite α g B = ∑' i : ℤ, kernelInfinite α i * g i (B i) := by rfl

/-- Vector-valued finite-width kernel-weighted sum
`∑_{i=-N}^N K_N^α(i) g_i(β_i)` in `ℝ^s`. -/
noncomputable def phiFiniteVec (α : ℝ) (N : ℕ)
    (g : ℤ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin s))
    (B : ℤ → EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin s) :=
  ∑ i ∈ symmIcc N, kernelFinite α N i • g i (B i)

theorem phiFiniteVec_def (α : ℝ) (N : ℕ)
    (g : ℤ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin s))
    (B : ℤ → EuclideanSpace ℝ (Fin p)) :
    phiFiniteVec α N g B = ∑ i ∈ symmIcc N, kernelFinite α N i • g i (B i) := by rfl

/-- Vector-valued infinite-width kernel-weighted series
`∑_{i=-∞}^∞ K_∞^α(i) g_i(β_i)` in `ℝ^s`. -/
noncomputable def phiInfiniteVec (α : ℝ)
    (g : ℤ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin s))
    (B : ℤ → EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin s) :=
  ∑' i : ℤ, kernelInfinite α i • g i (B i)

theorem phiInfiniteVec_def (α : ℝ)
    (g : ℤ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin s))
    (B : ℤ → EuclideanSpace ℝ (Fin p)) :
    phiInfiniteVec α g B = ∑' i : ℤ, kernelInfinite α i • g i (B i) := by rfl

/-- If the sequence `i ↦ g i (B i)` is uniformly bounded by `M`, then the series defining
`phiInfinite α g B` is absolutely summable for `α ∈ [0, 1)`. -/
theorem summable_kernelInfinite_mul_of_bdd {α M : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {g : ℤ → EuclideanSpace ℝ (Fin p) → ℝ} {B : ℤ → EuclideanSpace ℝ (Fin p)}
    (hM : ∀ i : ℤ, |g i (B i)| ≤ M) :
    Summable (fun i : ℤ ↦ kernelInfinite α i * g i (B i)) := by
  refine Summable.of_norm_bounded ((summable_kernelInfinite hα0 hα1).mul_right M) fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernelInfinite_nonneg hα0 hα1.le i)]
  exact mul_le_mul_of_nonneg_left (hM i) (kernelInfinite_nonneg hα0 hα1.le i)

/-- Explicit quantitative uniform bound on `|Φ_N^{α,n}(B) - Φ_∞^{α,n}(B)|` when `|g_i(β_i)| ≤ M`:
`|phiFinite α N g B - phiInfinite α g B| ≤ M * (4 α^{N+1} / (1 + α))`. -/
theorem abs_phiFinite_sub_phiInfinite_le {α M : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {g : ℤ → EuclideanSpace ℝ (Fin p) → ℝ} {B : ℤ → EuclideanSpace ℝ (Fin p)}
    (hM : ∀ i : ℤ, |g i (B i)| ≤ M) (N : ℕ) :
    |phiFinite α N g B - phiInfinite α g B| ≤ M * (4 * α ^ (N + 1) / (1 + α)) := by
  have hsum_fin : Summable (fun i : ℤ ↦ kernelFinite α N i * g i (B i)) :=
    summable_of_ne_finset_zero (s := symmIcc N) fun i hi ↦ by simp [kernelFinite_of_notMem hi]
  have hsum_inf : Summable (fun i : ℤ ↦ kernelInfinite α i * g i (B i)) :=
    summable_kernelInfinite_mul_of_bdd hα0 hα1 hM
  have hfin_eq : phiFinite α N g B = ∑' i : ℤ, kernelFinite α N i * g i (B i) :=
    (tsum_eq_sum (s := symmIcc N) fun i hi ↦ by simp [kernelFinite_of_notMem hi]).symm
  have h1_sum : Summable (fun i : ℤ ↦ |kernelFinite α N i - kernelInfinite α i|) := by
    have h1 : Summable (kernelFinite α N) :=
      summable_of_ne_finset_zero (s := symmIcc N) fun _ hi ↦ kernelFinite_of_notMem hi
    exact (h1.sub (summable_kernelInfinite hα0 hα1)).abs
  have hdiff_sum :
      Summable (fun i : ℤ ↦ |kernelFinite α N i - kernelInfinite α i| * M) :=
    h1_sum.mul_right M
  have habs_sum :
      Summable (fun i : ℤ ↦ |(kernelFinite α N i - kernelInfinite α i) * g i (B i)|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun i ↦ ?_) hdiff_sum
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM i) (abs_nonneg _)
  rw [hfin_eq, phiInfinite, ← hsum_fin.tsum_sub hsum_inf]
  have hrew :
      (fun i : ℤ ↦ kernelFinite α N i * g i (B i) - kernelInfinite α i * g i (B i)) =
        fun i : ℤ ↦ (kernelFinite α N i - kernelInfinite α i) * g i (B i) := by
    ext i; ring
  rw [hrew]
  calc
    |∑' i : ℤ, (kernelFinite α N i - kernelInfinite α i) * g i (B i)|
        ≤ ∑' i : ℤ, |(kernelFinite α N i - kernelInfinite α i) * g i (B i)| := by
          have hnorm_sum :
              Summable (fun i : ℤ ↦ ‖(kernelFinite α N i - kernelInfinite α i) * g i (B i)‖) := by
            simpa only [Real.norm_eq_abs] using habs_sum
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' i : ℤ, |kernelFinite α N i - kernelInfinite α i| * M := by
          refine habs_sum.tsum_le_tsum (fun i ↦ ?_) hdiff_sum
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hM i) (abs_nonneg _)
    _ = (∑' i : ℤ, |kernelFinite α N i - kernelInfinite α i|) * M :=
          tsum_mul_right (f := fun i : ℤ ↦ |kernelFinite α N i - kernelInfinite α i|) (a := M)
    _ = M * (4 * α ^ (N + 1) / (1 + α)) := by
          rw [tsum_abs_kernelFinite_sub_kernelInfinite hα0 hα1 N, mul_comm]

/-- Pointwise convergence `Φ_N^{α,n}(B) → Φ_∞^{α,n}(B)` as `N → ∞` for bounded `g_i(β_i)`. -/
theorem tendsto_phiFinite_atTop {α M : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {g : ℤ → EuclideanSpace ℝ (Fin p) → ℝ} {B : ℤ → EuclideanSpace ℝ (Fin p)}
    (hM : ∀ i : ℤ, |g i (B i)| ≤ M) :
    Tendsto (fun N ↦ phiFinite α N g B) atTop (𝓝 (phiInfinite α g B)) := by
  rw [Metric.tendsto_atTop]
  have hbound :
      Tendsto (fun N : ℕ ↦ M * (4 * (α * α ^ N) / (1 + α))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun N : ℕ ↦ α ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1
    simpa using tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul (tendsto_const_nhds.mul hpow)).div_const (1 + α))
  intro ε hε
  rcases (Metric.tendsto_atTop.mp hbound) ε hε with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq]
  calc
    |phiFinite α N g B - phiInfinite α g B|
        ≤ M * (4 * α ^ (N + 1) / (1 + α)) := abs_phiFinite_sub_phiInfinite_le hα0 hα1 hM N
    _ ≤ |M * (4 * (α * α ^ N) / (1 + α)) - 0| := by
          rw [pow_succ']
          simpa using le_abs_self (M * (4 * (α * α ^ N) / (1 + α)))
    _ < ε := hN₀ N hN

/-- If the vector-valued sequence `i ↦ g i (B i)` is uniformly bounded in norm by `M`, then the
series defining `phiInfiniteVec α g B` is summable in `ℝ^s` for `α ∈ [0, 1)`. -/
theorem summable_kernelInfinite_smul_of_norm_le {α M : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {g : ℤ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin s)}
    {B : ℤ → EuclideanSpace ℝ (Fin p)}
    (hM : ∀ i : ℤ, ‖g i (B i)‖ ≤ M) :
    Summable (fun i : ℤ ↦ kernelInfinite α i • g i (B i)) := by
  refine Summable.of_norm_bounded ((summable_kernelInfinite hα0 hα1).mul_right M) fun i ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (kernelInfinite_nonneg hα0 hα1.le i)]
  exact mul_le_mul_of_nonneg_left (hM i) (kernelInfinite_nonneg hα0 hα1.le i)

/-- Explicit quantitative uniform norm bound on `‖phiFiniteVec α N g B - phiInfiniteVec α g B‖`
when `‖g_i(β_i)‖ ≤ M`:
`‖phiFiniteVec α N g B - phiInfiniteVec α g B‖ ≤ M * (4 α^{N+1} / (1 + α))`. -/
theorem norm_phiFiniteVec_sub_phiInfiniteVec_le {α M : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {g : ℤ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin s)}
    {B : ℤ → EuclideanSpace ℝ (Fin p)}
    (hM : ∀ i : ℤ, ‖g i (B i)‖ ≤ M) (N : ℕ) :
    ‖phiFiniteVec α N g B - phiInfiniteVec α g B‖ ≤ M * (4 * α ^ (N + 1) / (1 + α)) := by
  have hsum_fin : Summable (fun i : ℤ ↦ kernelFinite α N i • g i (B i)) :=
    summable_of_ne_finset_zero (s := symmIcc N) fun i hi ↦ by simp [kernelFinite_of_notMem hi]
  have hsum_inf : Summable (fun i : ℤ ↦ kernelInfinite α i • g i (B i)) :=
    summable_kernelInfinite_smul_of_norm_le hα0 hα1 hM
  have hfin_eq : phiFiniteVec α N g B = ∑' i : ℤ, kernelFinite α N i • g i (B i) :=
    (tsum_eq_sum (s := symmIcc N) fun i hi ↦ by simp [kernelFinite_of_notMem hi]).symm
  have h1_sum : Summable (fun i : ℤ ↦ |kernelFinite α N i - kernelInfinite α i|) := by
    have h1 : Summable (kernelFinite α N) :=
      summable_of_ne_finset_zero (s := symmIcc N) fun _ hi ↦ kernelFinite_of_notMem hi
    exact (h1.sub (summable_kernelInfinite hα0 hα1)).abs
  have hdiff_sum :
      Summable (fun i : ℤ ↦ |kernelFinite α N i - kernelInfinite α i| * M) :=
    h1_sum.mul_right M
  have hnorm_sum :
      Summable (fun i : ℤ ↦ ‖(kernelFinite α N i - kernelInfinite α i) • g i (B i)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hdiff_sum
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM i) (abs_nonneg _)
  rw [hfin_eq, phiInfiniteVec, ← hsum_fin.tsum_sub hsum_inf]
  have hrew :
      (fun i : ℤ ↦ kernelFinite α N i • g i (B i) - kernelInfinite α i • g i (B i)) =
        fun i : ℤ ↦ (kernelFinite α N i - kernelInfinite α i) • g i (B i) := by
    funext i
    exact (sub_smul (kernelFinite α N i) (kernelInfinite α i) (g i (B i))).symm
  rw [hrew]
  calc
    ‖∑' i : ℤ, (kernelFinite α N i - kernelInfinite α i) • g i (B i)‖
        ≤ ∑' i : ℤ, ‖(kernelFinite α N i - kernelInfinite α i) • g i (B i)‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' i : ℤ, |kernelFinite α N i - kernelInfinite α i| * M := by
          refine hnorm_sum.tsum_le_tsum (fun i ↦ ?_) hdiff_sum
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hM i) (abs_nonneg _)
    _ = (∑' i : ℤ, |kernelFinite α N i - kernelInfinite α i|) * M :=
          tsum_mul_right (f := fun i : ℤ ↦ |kernelFinite α N i - kernelInfinite α i|) (a := M)
    _ = M * (4 * α ^ (N + 1) / (1 + α)) := by
          rw [tsum_abs_kernelFinite_sub_kernelInfinite hα0 hα1 N, mul_comm]

/-- Pointwise convergence `phiFiniteVec α N g B → phiInfiniteVec α g B` as `N → ∞` for
norm-bounded `g_i(β_i)`. -/
theorem tendsto_phiFiniteVec_atTop {α M : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {g : ℤ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin s)}
    {B : ℤ → EuclideanSpace ℝ (Fin p)}
    (hM : ∀ i : ℤ, ‖g i (B i)‖ ≤ M) :
    Tendsto (fun N ↦ phiFiniteVec α N g B) atTop (𝓝 (phiInfiniteVec α g B)) := by
  rw [Metric.tendsto_atTop]
  have hbound :
      Tendsto (fun N : ℕ ↦ M * (4 * (α * α ^ N) / (1 + α))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun N : ℕ ↦ α ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1
    simpa using tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul (tendsto_const_nhds.mul hpow)).div_const (1 + α))
  intro ε hε
  rcases (Metric.tendsto_atTop.mp hbound) ε hε with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [dist_eq_norm]
  calc
    ‖phiFiniteVec α N g B - phiInfiniteVec α g B‖
        ≤ M * (4 * α ^ (N + 1) / (1 + α)) :=
          norm_phiFiniteVec_sub_phiInfiniteVec_le hα0 hα1 hM N
    _ ≤ |M * (4 * (α * α ^ N) / (1 + α)) - 0| := by
          rw [pow_succ']
          simpa using le_abs_self (M * (4 * (α * α ^ N) / (1 + α)))
    _ < ε := hN₀ N hN

/-! ### Equicontinuous Uniform Convergence and Argmin Stability (Theorem II.1) -/

/-- If `A` is a compact subset of a topological space `X`, `h : ι → X → Y` is equicontinuous on `A`
with values in a uniform space `Y`, and `h` converges pointwise on `A` to `hInf` along a filter `l`,
then `h` converges uniformly on `A` to `hInf` along `l`. -/
theorem tendstoUniformlyOn_of_equicontinuousOn {ι X Y : Type*}
    [TopologicalSpace X] [UniformSpace Y] {A : Set X} (hA : IsCompact A)
    {h : ι → X → Y} {hInf : X → Y} {l : Filter ι}
    (heq : EquicontinuousOn h A)
    (hpt : ∀ x ∈ A, Tendsto (fun n ↦ h n x) l (𝓝 (hInf x))) :
    TendstoUniformlyOn h hInf l A := by
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA
  have heq_rest : Equicontinuous (A.domRestrict ∘ h) :=
    (equicontinuous_restrict_iff h).mpr heq
  have h1 :
      Tendsto (UniformFun.ofFun ∘ (A.domRestrict ∘ h)) l
        (𝓝 (UniformFun.ofFun (A.domRestrict hInf))) := by
    rw [heq_rest.tendsto_uniformFun_iff_pi, tendsto_pi_nhds]
    intro ⟨x, hx⟩
    exact hpt x hx
  exact tendstoUniformlyOn_iff_restrict.mpr
    (UniformFun.tendsto_iff_tendstoUniformly.mp h1)

/-- Equicontinuous pointwise convergence on a compact subset `A` implies both continuity of the
limit function `hInf` on `A` and uniform convergence `h → hInf` on `A`. -/
theorem continuousOn_and_tendstoUniformlyOn_of_equicontinuousOn {ι X Y : Type*}
    [TopologicalSpace X] [UniformSpace Y] {A : Set X} (hA : IsCompact A)
    {h : ι → X → Y} {hInf : X → Y} {l : Filter ι} [l.NeBot]
    (heq : EquicontinuousOn h A)
    (hpt : ∀ x ∈ A, Tendsto (fun n ↦ h n x) l (𝓝 (hInf x))) :
    ContinuousOn hInf A ∧ TendstoUniformlyOn h hInf l A :=
  ⟨Filter.Tendsto.continuousOn_of_equicontinuousOn hpt heq,
    tendstoUniformlyOn_of_equicontinuousOn hA heq hpt⟩

/-- If `A` is a compact closed subset of a topological space `X`, `h : ι → X → ℝ` is equicontinuous
on `A` and converges pointwise on `A` to `hInf` along `l`, and `x n ∈ argminOn A (h n)` for all `n`,
then every cluster point `xStar` of `x` along `l` belongs to `argminOn A hInf`. -/
theorem mem_argminOn_of_mapClusterPt {ι X : Type*}
    [TopologicalSpace X] {A : Set X} (hA : IsCompact A) (hA_closed : IsClosed A)
    {h : ι → X → ℝ} {hInf : X → ℝ} {l : Filter ι}
    (heq : EquicontinuousOn h A)
    (hpt : ∀ x ∈ A, Tendsto (fun n ↦ h n x) l (𝓝 (hInf x)))
    {x : ι → X} (hx : ∀ n, x n ∈ argminOn A (h n))
    {xStar : X} (hclus : MapClusterPt xStar l x) :
    xStar ∈ argminOn A hInf := by
  have hl : l.NeBot :=
    ⟨fun hbot ↦ by
      simp only [MapClusterPt, ClusterPt, hbot, Filter.map_bot, inf_bot_eq] at hclus
      exact hclus.ne rfl⟩
  have hxStarA : xStar ∈ A :=
    hA_closed.mem_of_mapClusterPt hclus
      (Eventually.of_forall fun n ↦ (mem_argminOn_iff.mp (hx n)).1)
  have hunif : TendstoUniformlyOn h hInf l A :=
    tendstoUniformlyOn_of_equicontinuousOn hA heq hpt
  have hcont : ContinuousOn hInf A :=
    Filter.Tendsto.continuousOn_of_equicontinuousOn hpt heq
  refine mem_argminOn_iff.mpr ⟨hxStarA, fun y hy ↦ le_of_forall_pos_lt_add fun ε hε ↦ ?_⟩
  have hε3 : 0 < ε / 3 := by positivity
  have hev_unif : ∀ᶠ n in l, ∀ z ∈ A, dist (hInf z) (h n z) < ε / 3 :=
    Metric.tendstoUniformlyOn_iff.mp hunif (ε / 3) hε3
  have hev_y : ∀ᶠ n in l, dist (h n y) (hInf y) < ε / 3 :=
    (Metric.tendsto_nhds.mp (hpt y hy)) (ε / 3) hε3
  have hcont_at : ContinuousWithinAt hInf A xStar := hcont xStar hxStarA
  have hnhds : ∀ᶠ z in 𝓝[A] xStar, dist (hInf z) (hInf xStar) < ε / 3 :=
    (Metric.tendsto_nhds.mp hcont_at) (ε / 3) hε3
  rw [eventually_nhdsWithin_iff] at hnhds
  have hfreq : ∃ᶠ n in l, x n ∈ A → dist (hInf (x n)) (hInf xStar) < ε / 3 :=
    hclus.frequently hnhds
  obtain ⟨n, hxn_cont, hunif_n, hy_n⟩ := (hfreq.and_eventually (hev_unif.and hev_y)).exists
  have hxnA : x n ∈ A := (mem_argminOn_iff.mp (hx n)).1
  have hmin_n : h n (x n) ≤ h n y := (mem_argminOn_iff.mp (hx n)).2 y hy
  have h1 : hInf xStar - hInf (x n) < ε / 3 := by
    have := hxn_cont hxnA
    rw [Real.dist_eq] at this
    linarith [(abs_lt.mp this).1]
  have h2 : hInf (x n) - h n (x n) < ε / 3 := by
    have := hunif_n (x n) hxnA
    rw [Real.dist_eq] at this
    linarith [(abs_lt.mp this).2]
  have h3 : h n y - hInf y < ε / 3 := by
    rw [Real.dist_eq] at hy_n
    linarith [(abs_lt.mp hy_n).2]
  linarith

/-- Any limit of a convergent subsequence `x ∘ φ` of minimizers `x n ∈ argminOn A (h n)` of an
equicontinuous pointwise-convergent sequence `h` on a compact closed set `A` lies in
`argminOn A hInf`. -/
theorem mem_argminOn_of_subseq_tendsto {X : Type*}
    [TopologicalSpace X] {A : Set X} (hA : IsCompact A) (hA_closed : IsClosed A)
    {h : ℕ → X → ℝ} {hInf : X → ℝ}
    (heq : EquicontinuousOn h A)
    (hpt : ∀ x ∈ A, Tendsto (fun n ↦ h n x) atTop (𝓝 (hInf x)))
    {x : ℕ → X} (hx : ∀ n, x n ∈ argminOn A (h n))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {xStar : X} (hsub : Tendsto (x ∘ φ) atTop (𝓝 xStar)) :
    xStar ∈ argminOn A hInf :=
  mem_argminOn_of_mapClusterPt hA hA_closed heq hpt hx
    (MapClusterPt.of_comp hφ hsub.mapClusterPt)

/-- Let `A ⊆ ℝ^d` be compact and `h_n : ℝ^d → ℝ` be an equicontinuous sequence of functions on `A`.
If `h_n → h_∞` pointwise on `A`, then `h_∞` is continuous on `A` and `h_n → h_∞` uniformly on
`A`. -/
theorem theorem_2_1_uniform {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsCompact A)
    {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {hInf : EuclideanSpace ℝ (Fin d) → ℝ}
    (heq : EquicontinuousOn h A)
    (hpt : ∀ x ∈ A, Tendsto (fun n ↦ h n x) atTop (𝓝 (hInf x))) :
    ContinuousOn hInf A ∧ TendstoUniformlyOn h hInf atTop A :=
  continuousOn_and_tendstoUniformlyOn_of_equicontinuousOn hA heq hpt

/-- Let `A ⊆ ℝ^d` be compact, `h_n : ℝ^d → ℝ` be equicontinuous on `A` and converge pointwise to
`h_∞` on `A`, and `x_n ∈ Argmin_A(h_n)` for all `n`. Then any cluster point `x^*` of `(x_n)` as
`n → ∞` belongs to `Argmin_A(h_∞)`. -/
theorem theorem_2_1_argmin_clusterPt {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsCompact A)
    {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {hInf : EuclideanSpace ℝ (Fin d) → ℝ}
    (heq : EquicontinuousOn h A)
    (hpt : ∀ x ∈ A, Tendsto (fun n ↦ h n x) atTop (𝓝 (hInf x)))
    {x : ℕ → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, x n ∈ argminOn A (h n))
    {xStar : EuclideanSpace ℝ (Fin d)} (hclus : MapClusterPt xStar atTop x) :
    xStar ∈ argminOn A hInf :=
  mem_argminOn_of_mapClusterPt hA hA.isClosed heq hpt hx hclus

/-- Let `A ⊆ ℝ^d` be compact, `h_n : ℝ^d → ℝ` be equicontinuous on `A` and converge pointwise to
`h_∞` on `A`, and `x_n ∈ Argmin_A(h_n)` for all `n`. If a subsequence `x_{φ(k)}` with `φ(k) → ∞`
converges to `x^*`, then `x^* ∈ Argmin_A(h_∞)`. -/
theorem theorem_2_1_argmin_subseq {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsCompact A)
    {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {hInf : EuclideanSpace ℝ (Fin d) → ℝ}
    (heq : EquicontinuousOn h A)
    (hpt : ∀ x ∈ A, Tendsto (fun n ↦ h n x) atTop (𝓝 (hInf x)))
    {x : ℕ → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, x n ∈ argminOn A (h n))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {xStar : EuclideanSpace ℝ (Fin d)} (hsub : Tendsto (x ∘ φ) atTop (𝓝 xStar)) :
    xStar ∈ argminOn A hInf :=
  mem_argminOn_of_subseq_tendsto hA hA.isClosed heq hpt hx hφ hsub

/-- On a compact subset `A ⊆ ℝ^d`, an equicontinuous sequence `h_n` converging pointwise to `h_∞`
on `A` converges uniformly to `h_∞` on `A` (with `h_∞` continuous on `A`), and every cluster point
of a sequence of minimizers `x_n ∈ Argmin_A(h_n)` lies in `Argmin_A(h_∞)`. -/
theorem theorem_2_1 {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsCompact A)
    {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {hInf : EuclideanSpace ℝ (Fin d) → ℝ}
    (heq : EquicontinuousOn h A)
    (hpt : ∀ x ∈ A, Tendsto (fun n ↦ h n x) atTop (𝓝 (hInf x))) :
    ContinuousOn hInf A ∧
      TendstoUniformlyOn h hInf atTop A ∧
      ∀ (x : ℕ → EuclideanSpace ℝ (Fin d)),
        (∀ n, x n ∈ argminOn A (h n)) →
        ∀ xStar, MapClusterPt xStar atTop x → xStar ∈ argminOn A hInf :=
  ⟨(theorem_2_1_uniform hA heq hpt).1,
    (theorem_2_1_uniform hA heq hpt).2,
    fun _ hx _ hclus ↦ theorem_2_1_argmin_clusterPt hA heq hpt hx hclus⟩

end Papers.arxiv_2507_01044
