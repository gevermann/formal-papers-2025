module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengqi Lou, Guy Bresler, Ashwin Pananjady,
   "Efficient reductions from a Gaussian source with applications to statistical-computational
   tradeoffs", arXiv:2510.07250, https://arxiv.org/abs/2510.07250. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2510_07250.NonlinearExamples

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Sparse Rank-1 Submatrix to Planted Submatrix Reduction (`arXiv:2510.07250`, Section 3.3)

Formalization of Theorem `thm:reduction-ROS-BC` from Section 3.3 and Section B.4 of Lou, Bresler,
and Pananjady (`arXiv:2510.07250`), reducing the sparse rank-1 submatrix model
($\mathsf{SubMat}$) to the planted submatrix model ($\mathsf{PlantSubMat}$) via entrywise
application of the quadratic reduction kernel from `cor_monomial` (`B = 2`), under standard Lean
axioms.

## Main declarations

- `sparseUnitVectors`, `sparseUnitVectors_def`, `mem_sparseUnitVectors_iff`: set $S_{n,k}$ of
  $k$-sparse unit vectors in `EuclideanSpace ℝ (Fin n)` with nonzero entries $\pm 1 / \sqrt{k}$.
- `sparseNonnegUnitVectors`, `sparseNonnegUnitVectors_def`, `mem_sparseNonnegUnitVectors_iff`:
  nonnegative sparse unit vectors $S_{n,k}^+$ with nonzero entries $1 / \sqrt{k}$.
- `entrywiseAbs`, `entrywiseAbs_apply`, `entrywiseAbs_mem_sparseNonnegUnitVectors`,
  `sparseUnitVectors_nonempty`, `sq_mul_sq_eq_abs_mul_abs_div`, `abs_entry_le_inv_sqrt`:
  entrywise absolute value map $S_{n,k} \to S_{n,k}^+$, nonemptiness for $1 \le k \le n$, and
  coordinatewise quadratic identities.
- `piKernelFin`, `instIsMarkovKernelPiKernelFin`, `bind_piKernelFin`: finite-dimensional product
  Markov kernel on `Fin m → α` and product-measure bind identity.
- `matrixProdMeasurableEquiv`, `matrixFlatMeasurableEquiv`, `entrywiseMatrixKernel`,
  `instIsMarkovKernelEntrywiseMatrixKernel`, `bind_entrywiseMatrixKernel_map_pi`: entrywise matrix
  Markov kernel on `Matrix (Fin n) (Fin n) ℝ` and its pushforward bind law.
- `stdGaussianMatrix`, `submatrixModelMeasure`, `instIsProbabilityMeasureStdGaussianMatrix`,
  `instIsProbabilityMeasureSubmatrixModelMeasure`, `submatrixModelMeasure_eq_map_pi`: i.i.d.
  standard Gaussian matrix noise $\mathcal{N}(0,1)^{\otimes n \times n}$ and rank-1 spiked
  submatrix laws $\mu r c^\top + \zeta$.
- `submatrixReductionKernel`, `instIsMarkovKernelSubmatrixReductionKernel`,
  `probTvDist_submatrix_bind_le`, `thm_reduction_ros_bc`, `thm_reduction_ros_bc_pointwise`:
  entrywise quadratic reduction kernel, coordinatewise TV decomposition, uniform bounded-signal
  reduction `thm_reduction_ros_bc`, and pointwise corollary `thm_reduction_ros_bc_pointwise`.

## Source correspondence

- `applications.tex` lines 220--298 (`\label{thm:reduction-ROS-BC}`,
  Eqs. `\eqref{set-sparse-vector}`, `\eqref{set-sparse-vector-plus}`,
  `\eqref{condition-tau-ROS-BC}`)
- `proofs/proof-applications.tex` lines 172--207

## Implementation notes

- In `applications.tex:286`, the theorem writes
  `\sup_{\mu \in \mathbb{R},\; r,c \in S_{n,k}} \mathsf{d}_{\mathsf{TV}}(\dots) \le \delta` as an
  unconstrained supremum over all $\mu \in \mathbb{R}$ for a fixed threshold $\tau$, whereas
  Eq. `\eqref{condition-tau-ROS-BC}` (`applications.tex:282`) requires
  $\tau^2 \ge C \log^{24}(n^2 / \delta) + 4 \mu^2 / k^2$ (constraining $\mu^2 / k^2$ by $\tau^2$).
  With $\tau$ fixed and $\mu \in \mathbb{R}$ unbounded, the entrywise signal $\mu r_i c_j$ leaves
  $[-\tau, \tau]$ and the TV distance approaches $1$. Here `thm_reduction_ros_bc` repairs the
  uniform supremum to `{μ : ℝ | |μ| ≤ Mμ}` with `Mμ ^ 2 / k ^ 2` in the $\tau^2$ hypothesis, and
  `thm_reduction_ros_bc_pointwise` provides the pointwise guarantee for any individual `(μ, r, c)`.
- Inheriting `cor_monomial` (`B = 2`) and `thm_gaussian_mean_nonlinear_part2`, the domain variance
  coefficient is `constCThm2` (`60000`) rather than `4`, and the logarithmic term is
  `C * (Real.log (C * n ^ 2 / δ)) ^ 24` with `C ≥ 1` inside the logarithm.
- Only the statistical TV reduction is formalized under standard Lean axioms; the polynomial-time
  complexity bound $\mathcal{O}(n^2 \log^{64}(C n^2 / \delta))$ is outside this formalization's
  scope.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2510_07250

private lemma gsm_one (θ : ℝ) :
    gaussianSourceMeasure 1 θ =
      ProbabilityTheory.gaussianReal θ (Real.toNNReal ((1 : ℝ) ^ 2)) := rfl

private lemma ntm_sq (τ θ : ℝ) :
    nonlinearTargetMeasure (fun t : ℝ ↦ t ^ 2) τ θ =
      ProbabilityTheory.gaussianReal ((θ / τ) ^ 2) 1 := rfl

/-! ### Sparse unit vectors and entrywise absolute values -/

/-- Set $S_{n,k}$ of $k$-sparse unit vectors in $\mathbb{R}^n$ with nonzero coordinates
$\pm 1 / \sqrt{k}$. -/
def sparseUnitVectors (n k : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖x‖ = 1 ∧ (Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0)).card = k ∧
    ∀ i : Fin n, x i = 0 ∨ x i = 1 / Real.sqrt k ∨ x i = -(1 / Real.sqrt k)}

theorem sparseUnitVectors_def (n k : ℕ) :
    sparseUnitVectors n k =
      {x | ‖x‖ = 1 ∧ (Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0)).card = k ∧
        ∀ i : Fin n, x i = 0 ∨ x i = 1 / Real.sqrt k ∨ x i = -(1 / Real.sqrt k)} := rfl

@[simp]
theorem mem_sparseUnitVectors_iff (n k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ sparseUnitVectors n k ↔
      ‖x‖ = 1 ∧ (Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0)).card = k ∧
        ∀ i : Fin n, x i = 0 ∨ x i = 1 / Real.sqrt k ∨ x i = -(1 / Real.sqrt k) := Iff.rfl

/-- Set $S_{n,k}^+$ of $k$-sparse nonnegative unit vectors in $\mathbb{R}^n$ with nonzero
coordinates $1 / \sqrt{k}$. -/
def sparseNonnegUnitVectors (n k : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖x‖ = 1 ∧ (Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0)).card = k ∧
    ∀ i : Fin n, x i = 0 ∨ x i = 1 / Real.sqrt k}

theorem sparseNonnegUnitVectors_def (n k : ℕ) :
    sparseNonnegUnitVectors n k =
      {x | ‖x‖ = 1 ∧ (Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0)).card = k ∧
        ∀ i : Fin n, x i = 0 ∨ x i = 1 / Real.sqrt k} := rfl

@[simp]
theorem mem_sparseNonnegUnitVectors_iff (n k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ sparseNonnegUnitVectors n k ↔
      ‖x‖ = 1 ∧ (Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0)).card = k ∧
        ∀ i : Fin n, x i = 0 ∨ x i = 1 / Real.sqrt k := Iff.rfl

/-- Entrywise absolute value $|x| \in \mathbb{R}^n$ of a vector `x : EuclideanSpace ℝ (Fin n)`. -/
def entrywiseAbs {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ |x i|)

@[simp]
theorem entrywiseAbs_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    entrywiseAbs x i = |x i| := rfl

/-- Entrywise absolute value maps $S_{n,k}$ into $S_{n,k}^+$. -/
theorem entrywiseAbs_mem_sparseNonnegUnitVectors {n k : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ sparseUnitVectors n k) :
    entrywiseAbs x ∈ sparseNonnegUnitVectors n k := by
  rw [mem_sparseUnitVectors_iff] at hx
  rw [mem_sparseNonnegUnitVectors_iff]
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · have hnorm : ‖entrywiseAbs x‖ = ‖x‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs]
    exact hnorm.trans hx.1
  · have hfilt : Finset.univ.filter (fun i : Fin n ↦ entrywiseAbs x i ≠ 0) =
        Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0) := by
      ext i
      simp
    rw [hfilt]
    exact hx.2.1
  · rcases hx.2.2 i with h | h | h
    · left; simp [h]
    · right; simp [h]
    · right; simp [h]

/-- For $1 \le k \le n$, the sparse unit vector set $S_{n,k}$ is nonempty. -/
theorem sparseUnitVectors_nonempty {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (sparseUnitVectors n k).Nonempty := by
  let x : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i : Fin n ↦ if (i : ℕ) < k then 1 / Real.sqrt k else 0)
  have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  have hinv_ne : 1 / Real.sqrt k ≠ 0 := one_div_ne_zero hsqrt_pos.ne'
  have hsupp : Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0) =
      Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, x]
    split_ifs with hi
    · exact iff_of_true hinv_ne hi
    · exact iff_of_false (fun h ↦ h rfl) hi
  have hcard : (Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0)).card = k := by
    rw [hsupp]
    have hbij :
        (Finset.range k).card = (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k)).card :=
      Finset.card_bij (fun m hm ↦ ⟨m, (Finset.mem_range.mp hm).trans_le hkn⟩)
        (fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩)
        (fun _ _ _ _ h ↦ Fin.val_eq_of_eq h)
        (fun i hi ↦ ⟨i.1, Finset.mem_range.mpr (Finset.mem_filter.mp hi).2, Fin.eta i _⟩)
    exact hbij.symm.trans (Finset.card_range k)
  refine ⟨x, ?_, hcard, fun i ↦ ?_⟩
  · have hnorm_sq : ‖x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hite : ∀ i : Fin n, (x i) ^ 2 =
          if (i : ℕ) < k then (1 / Real.sqrt k) ^ 2 else 0 := fun i ↦ by
        simp only [x]
        split_ifs <;> simp
      simp_rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← hsupp, hcard,
        one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
    nlinarith [norm_nonneg x]
  · simp only [x]
    split_ifs
    · right; left; rfl
    · left; rfl

private lemma sq_eq_abs_div_sqrt {n k : ℕ} (hk : 1 ≤ k) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ sparseUnitVectors n k) (i : Fin n) :
    x i ^ 2 = |x i| / Real.sqrt k := by
  have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
  rcases ((mem_sparseUnitVectors_iff n k x).mp hx).2.2 i with h | h | h
  · simp [h]
  · rw [h, abs_of_nonneg (one_div_nonneg.mpr hsqrt_pos.le)]
    field_simp [hsqrt_pos.ne']
  · rw [h, abs_neg, abs_of_nonneg (one_div_nonneg.mpr hsqrt_pos.le)]
    field_simp [hsqrt_pos.ne']

/-- Entrywise quadratic identity for $r, c \in S_{n,k}$ ($1 \le k$):
$r_i^2 c_j^2 = |r_i| |c_j| / k$. -/
theorem sq_mul_sq_eq_abs_mul_abs_div {n k : ℕ} (hk : 1 ≤ k) {r c : EuclideanSpace ℝ (Fin n)}
    (hr : r ∈ sparseUnitVectors n k) (hc : c ∈ sparseUnitVectors n k) (i j : Fin n) :
    r i ^ 2 * c j ^ 2 = |r i| * |c j| / (k : ℝ) := by
  rw [sq_eq_abs_div_sqrt hk hr i, sq_eq_abs_div_sqrt hk hc j, div_mul_div_comm,
    Real.mul_self_sqrt (Nat.cast_nonneg k)]

/-- Entrywise magnitude bound $|x_i| \le 1 / \sqrt{k}$ for $x \in S_{n,k}$. -/
theorem abs_entry_le_inv_sqrt {n k : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ sparseUnitVectors n k) (i : Fin n) :
    |x i| ≤ 1 / Real.sqrt k := by
  have hnn : (0 : ℝ) ≤ 1 / Real.sqrt k := by positivity
  rcases ((mem_sparseUnitVectors_iff n k x).mp hx).2.2 i with h | h | h
  · simp [h]
  · rw [h, abs_of_nonneg hnn]
  · rw [h, abs_neg, abs_of_nonneg hnn]

/-! ### Finite product kernels and matrix Gaussian models -/

/-- `m`-fold independent coordinatewise Markov kernel on `Fin m → α`. -/
def piKernelFin {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : ProbabilityTheory.Kernel α β) [IsMarkovKernel κ] :
    (m : ℕ) → ProbabilityTheory.Kernel (Fin m → α) (Fin m → β)
  | 0 => ProbabilityTheory.Kernel.const (Fin 0 → α) (Measure.dirac Fin.elim0)
  | m + 1 =>
    ((κ.comap (fun x : Fin (m + 1) → α ↦ x 0) (measurable_pi_apply 0)) ×ₖ
      ((piKernelFin κ m).comap (fun x i ↦ x i.succ)
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.succ))).map
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ β) 0).symm

@[simp] theorem piKernelFin_zero {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : ProbabilityTheory.Kernel α β) [IsMarkovKernel κ] :
    piKernelFin κ 0 = ProbabilityTheory.Kernel.const (Fin 0 → α) (Measure.dirac Fin.elim0) := rfl

theorem piKernelFin_succ {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : ProbabilityTheory.Kernel α β) [IsMarkovKernel κ] (m : ℕ) :
    piKernelFin κ (m + 1) =
      ((κ.comap (fun x : Fin (m + 1) → α ↦ x 0) (measurable_pi_apply 0)) ×ₖ
        ((piKernelFin κ m).comap (fun x i ↦ x i.succ)
          (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.succ))).map
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ β) 0).symm := rfl

instance instIsMarkovKernelPiKernelFin {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : ProbabilityTheory.Kernel α β) [IsMarkovKernel κ] (m : ℕ) :
    IsMarkovKernel (piKernelFin κ m) := by
  induction m with
  | zero => dsimp only [piKernelFin]; infer_instance
  | succ m ih =>
    dsimp only [piKernelFin]
    exact ProbabilityTheory.Kernel.IsMarkovKernel.map _
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ β) 0).symm.measurable

private lemma prod_bind_parallelComp
    {α₁ α₂ β₁ β₂ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSpace β₁] [MeasurableSpace β₂]
    (μ₁ : Measure α₁) (μ₂ : Measure α₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (κ₁ : ProbabilityTheory.Kernel α₁ β₁) (κ₂ : ProbabilityTheory.Kernel α₂ β₂)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    (μ₁.prod μ₂).bind (κ₁ ∥ₖ κ₂) = (μ₁.bind κ₁).prod (μ₂.bind κ₂) := by
  have hprob₁ : IsProbabilityMeasure (μ₁.bind κ₁) :=
    isProbabilityMeasure_bind κ₁.measurable.aemeasurable
      (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
  have hprob₂ : IsProbabilityMeasure (μ₂.bind κ₂) :=
    isProbabilityMeasure_bind κ₂.measurable.aemeasurable
      (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
  ext s hs
  rw [Measure.bind_apply hs (κ₁ ∥ₖ κ₂).measurable.aemeasurable, Measure.prod_apply hs,
    Measure.lintegral_bind κ₁.measurable.aemeasurable
      (measurable_measure_prodMk_left hs).aemeasurable]
  have hmeas_in : Measurable fun p : α₁ × α₂ ↦
      ∫⁻ b₁ : β₁, κ₂ p.2 (Prod.mk b₁ ⁻¹' s) ∂κ₁ p.1 := by
    have hs_prod : Measurable (fun p : α₁ × α₂ ↦ (κ₁ ∥ₖ κ₂) p s) :=
      ProbabilityTheory.Kernel.measurable_coe _ hs
    simpa only [ProbabilityTheory.Kernel.parallelComp_apply' hs] using hs_prod
  simp_rw [ProbabilityTheory.Kernel.parallelComp_apply' hs]
  rw [MeasureTheory.lintegral_prod _ hmeas_in.aemeasurable]
  refine lintegral_congr fun a₁ ↦ ?_
  have hmeas_swap : Measurable (Function.uncurry fun a₂ : α₂ ↦ fun b₁ : β₁ ↦
      κ₂ a₂ (Prod.mk b₁ ⁻¹' s)) := by
    have h_ind : Measurable fun q : (α₂ × β₁) × β₂ ↦
        s.indicator (1 : β₁ × β₂ → ℝ≥0∞) (q.1.2, q.2) :=
      (measurable_const.indicator hs).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have h_lint : Measurable fun q : α₂ × β₁ ↦
        ∫⁻ b₂ : β₂, s.indicator (1 : β₁ × β₂ → ℝ≥0∞) (q.2, b₂)
          ∂(ProbabilityTheory.Kernel.prodMkRight β₁ κ₂) q :=
      Measurable.lintegral_kernel_prod_right' h_ind
    have hfun_eq : (fun q : α₂ × β₁ ↦
        ∫⁻ b₂ : β₂, s.indicator (1 : β₁ × β₂ → ℝ≥0∞) (q.2, b₂)
          ∂(ProbabilityTheory.Kernel.prodMkRight β₁ κ₂) q) =
        Function.uncurry (fun a₂ : α₂ ↦ fun b₁ : β₁ ↦ κ₂ a₂ (Prod.mk b₁ ⁻¹' s)) := by
      funext q
      have heq : (fun b₂ : β₂ ↦ s.indicator (1 : β₁ × β₂ → ℝ≥0∞) (q.2, b₂)) =
          (Prod.mk q.2 ⁻¹' s).indicator 1 := rfl
      rw [ProbabilityTheory.Kernel.prodMkRight_apply, heq,
        lintegral_indicator_one (measurable_prodMk_left hs)]
      rfl
    exact hfun_eq ▸ h_lint
  dsimp only
  rw [lintegral_lintegral_swap hmeas_swap.aemeasurable]
  refine lintegral_congr fun b₁ ↦ ?_
  exact (Measure.bind_apply (measurable_prodMk_left hs) κ₂.measurable.aemeasurable).symm

/-- Binding a product measure `Measure.pi μ` with `piKernelFin κ m` yields the product of the
coordinatewise bound measures `Measure.pi fun i ↦ (μ i).bind κ`. -/
theorem bind_piKernelFin {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : ProbabilityTheory.Kernel α β) [IsMarkovKernel κ] :
    ∀ (m : ℕ) (μ : Fin m → Measure α) [∀ i, IsProbabilityMeasure (μ i)],
      (Measure.pi μ).bind (piKernelFin κ m) = Measure.pi fun i ↦ (μ i).bind κ
  | 0, μ, _ => by
    have hconst : (⇑(piKernelFin κ 0) : (Fin 0 → α) → Measure (Fin 0 → β)) =
        fun _ ↦ Measure.dirac Fin.elim0 := rfl
    have heq : (Measure.pi μ).bind (piKernelFin κ 0) = Measure.dirac Fin.elim0 := by
      rw [hconst, Measure.bind_const, measure_univ, one_smul]
    rw [heq, Measure.pi_of_empty]
    simp [show (isEmptyElim : Fin 0 → β) = Fin.elim0 from funext fun i ↦ Fin.elim0 i]
  | m + 1, μ, _ => by
    let eα := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α) 0
    let eβ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ β) 0
    have hker :
        ((κ.comap (fun x : Fin (m + 1) → α ↦ x 0) (measurable_pi_apply 0)) ×ₖ
          ((piKernelFin κ m).comap (fun x i ↦ x i.succ)
            (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.succ))) =
          (κ ∥ₖ piKernelFin κ m).comap eα eα.measurable := by
      ext1 x
      rw [ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.comap_apply,
        ProbabilityTheory.Kernel.comap_apply, ProbabilityTheory.Kernel.comap_apply,
        ProbabilityTheory.Kernel.parallelComp_apply]
      rfl
    have hpi : piKernelFin κ (m + 1) =
        ((κ ∥ₖ piKernelFin κ m).comap eα eα.measurable).map eβ.symm := by
      rw [piKernelFin, hker]
    have hprob_bind : ∀ i : Fin (m + 1), IsProbabilityMeasure ((μ i).bind κ) := fun i ↦
      isProbabilityMeasure_bind κ.measurable.aemeasurable
        (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
    have hmp_α := (MeasureTheory.measurePreserving_piFinSuccAbove μ 0).map_eq
    have hmp_β := (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun i : Fin (m + 1) ↦ (μ i).bind κ) 0).symm.map_eq
    have hfun : (⇑(((κ ∥ₖ piKernelFin κ m).comap eα eα.measurable).map eβ.symm)) =
        fun x ↦ ((κ ∥ₖ piKernelFin κ m) (eα x)).map eβ.symm := funext fun x ↦ by
      rw [ProbabilityTheory.Kernel.map_apply _ eβ.symm.measurable,
        ProbabilityTheory.Kernel.comap_apply]
    rw [hpi, hfun, ← Measure.map_bind (f := fun x ↦ (κ ∥ₖ piKernelFin κ m) (eα x))
        ((κ ∥ₖ piKernelFin κ m).measurable.comp eα.measurable).aemeasurable
        eβ.symm.measurable.aemeasurable,
      ← Measure.bind_map eα.measurable.aemeasurable
        (κ ∥ₖ piKernelFin κ m).measurable.aemeasurable,
      hmp_α,
      show (Measure.pi fun j : Fin m ↦ μ (Fin.succAbove 0 j)) =
          Measure.pi fun j : Fin m ↦ μ j.succ from rfl,
      prod_bind_parallelComp (μ 0) (Measure.pi fun j : Fin m ↦ μ j.succ) κ (piKernelFin κ m),
      bind_piKernelFin κ m (fun j ↦ μ j.succ)]
    exact hmp_β

/-- Canonical measurable equivalence between `(Fin n × Fin n → ℝ)` and
`Matrix (Fin n) (Fin n) ℝ`. -/
def matrixProdMeasurableEquiv (n : ℕ) : (Fin n × Fin n → ℝ) ≃ᵐ Matrix (Fin n) (Fin n) ℝ :=
  (MeasurableEquiv.curry (Fin n) (Fin n) ℝ).trans (Matrix.ofMeasurableEquiv (Fin n) (Fin n) ℝ)

/-- Canonical measurable equivalence flattening `Matrix (Fin n) (Fin n) ℝ` to
`Fin (n * n) → ℝ`. -/
def matrixFlatMeasurableEquiv (n : ℕ) : Matrix (Fin n) (Fin n) ℝ ≃ᵐ (Fin (n * n) → ℝ) :=
  (matrixProdMeasurableEquiv n).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (n * n) ↦ ℝ) finProdFinEquiv)

/-- Entrywise application of a scalar Markov kernel `κ` to `Matrix (Fin n) (Fin n) ℝ`. -/
def entrywiseMatrixKernel (n : ℕ) (κ : ProbabilityTheory.Kernel ℝ ℝ) [IsMarkovKernel κ] :
    ProbabilityTheory.Kernel (Matrix (Fin n) (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ) :=
  ((piKernelFin κ (n * n)).comap (matrixFlatMeasurableEquiv n)
    (matrixFlatMeasurableEquiv n).measurable).map (matrixFlatMeasurableEquiv n).symm

theorem entrywiseMatrixKernel_eq (n : ℕ) (κ : ProbabilityTheory.Kernel ℝ ℝ) [IsMarkovKernel κ] :
    entrywiseMatrixKernel n κ =
      ((piKernelFin κ (n * n)).comap (matrixFlatMeasurableEquiv n)
        (matrixFlatMeasurableEquiv n).measurable).map (matrixFlatMeasurableEquiv n).symm := rfl

instance instIsMarkovKernelEntrywiseMatrixKernel (n : ℕ) (κ : ProbabilityTheory.Kernel ℝ ℝ)
    [IsMarkovKernel κ] : IsMarkovKernel (entrywiseMatrixKernel n κ) := by
  dsimp only [entrywiseMatrixKernel]
  exact ProbabilityTheory.Kernel.IsMarkovKernel.map _
    (matrixFlatMeasurableEquiv n).symm.measurable

/-- Binding an independent entrywise product law on `Matrix (Fin n) (Fin n) ℝ` with
`entrywiseMatrixKernel n κ` pushes each entry measure forward by `κ`. -/
theorem bind_entrywiseMatrixKernel_map_pi (n : ℕ) (κ : ProbabilityTheory.Kernel ℝ ℝ)
    [IsMarkovKernel κ] (μ : Fin n × Fin n → Measure ℝ) [∀ p, IsProbabilityMeasure (μ p)] :
    ((Measure.pi μ).map (fun g : Fin n × Fin n → ℝ ↦ Matrix.of fun i j ↦ g (i, j))).bind
        (entrywiseMatrixKernel n κ) =
      (Measure.pi fun p : Fin n × Fin n ↦ (μ p).bind κ).map
        (fun g : Fin n × Fin n → ℝ ↦ Matrix.of fun i j ↦ g (i, j)) := by
  let eMat := matrixProdMeasurableEquiv n
  let eFlat := MeasurableEquiv.piCongrLeft (fun _ : Fin (n * n) ↦ ℝ) finProdFinEquiv
  let eAll := matrixFlatMeasurableEquiv n
  have heMat_coe : (fun g : Fin n × Fin n → ℝ ↦ Matrix.of fun i j ↦ g (i, j)) = ⇑eMat := rfl
  have hfun : (⇑(entrywiseMatrixKernel n κ)) =
      fun A ↦ ((piKernelFin κ (n * n)) (eAll A)).map eAll.symm := funext fun A ↦ by
    rw [entrywiseMatrixKernel, ProbabilityTheory.Kernel.map_apply _ eAll.symm.measurable,
      ProbabilityTheory.Kernel.comap_apply]
  have hprob_bind : ∀ q : Fin (n * n),
      IsProbabilityMeasure ((μ (finProdFinEquiv.symm q)).bind κ) := fun q ↦
    isProbabilityMeasure_bind κ.measurable.aemeasurable
      (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
  have hmp_in : (Measure.pi μ).map eFlat =
      Measure.pi fun q : Fin (n * n) ↦ μ (finProdFinEquiv.symm q) := by
    simpa only [Equiv.symm_apply_apply] using
      (MeasureTheory.measurePreserving_piCongrLeft
        (fun q : Fin (n * n) ↦ μ (finProdFinEquiv.symm q)) finProdFinEquiv).map_eq
  have hmp_out : (Measure.pi fun q : Fin (n * n) ↦ (μ (finProdFinEquiv.symm q)).bind κ).map
      eFlat.symm = Measure.pi fun p : Fin n × Fin n ↦ (μ p).bind κ := by
    simpa only [Equiv.symm_apply_apply] using
      (MeasureTheory.measurePreserving_piCongrLeft
        (fun q : Fin (n * n) ↦ (μ (finProdFinEquiv.symm q)).bind κ) finProdFinEquiv).symm.map_eq
  have hcomp_in : ∀ g : Fin n × Fin n → ℝ, eAll (eMat g) = eFlat g := fun g ↦ by
    change eFlat (eMat.symm (eMat g)) = eFlat g
    simp
  have hcomp_out : ⇑eAll.symm = ⇑eMat ∘ ⇑eFlat.symm := rfl
  rw [heMat_coe, hfun, ← Measure.map_bind (f := fun A ↦ (piKernelFin κ (n * n)) (eAll A))
      ((piKernelFin κ (n * n)).measurable.comp eAll.measurable).aemeasurable
      eAll.symm.measurable.aemeasurable,
    Measure.bind_map (g := fun A ↦ (piKernelFin κ (n * n)) (eAll A))
      eMat.measurable.aemeasurable
      ((piKernelFin κ (n * n)).measurable.comp eAll.measurable).aemeasurable]
  simp_rw [hcomp_in]
  rw [← Measure.bind_map eFlat.measurable.aemeasurable
      (piKernelFin κ (n * n)).measurable.aemeasurable,
    hmp_in, bind_piKernelFin, hcomp_out,
    ← Measure.map_map eMat.measurable eFlat.symm.measurable, hmp_out]

/-- Standard Gaussian $n \times n$ matrix distribution $\mathcal{N}(0,1)^{\otimes n \times n}$. -/
def stdGaussianMatrix (n : ℕ) : Measure (Matrix (Fin n) (Fin n) ℝ) :=
  (Measure.pi fun _ : Fin n × Fin n ↦ gaussianReal (0 : ℝ) 1).map
    (fun g ↦ Matrix.of fun i j ↦ g (i, j))

/-- Law of the rank-1 spiked Gaussian matrix $\mu r c^\top + \zeta$ with
$\zeta \sim \mathcal{N}(0, 1)^{\otimes n \times n}$. -/
def submatrixModelMeasure (n : ℕ) (μ : ℝ) (r c : EuclideanSpace ℝ (Fin n)) :
    Measure (Matrix (Fin n) (Fin n) ℝ) :=
  (stdGaussianMatrix n).map (fun Z ↦ μ • Matrix.vecMulVec r.ofLp c.ofLp + Z)

instance instIsProbabilityMeasureStdGaussianMatrix (n : ℕ) :
    IsProbabilityMeasure (stdGaussianMatrix n) := by
  dsimp only [stdGaussianMatrix]
  exact (Measure.isProbabilityMeasure_map_iff
    (matrixProdMeasurableEquiv n).measurable.aemeasurable).mpr inferInstance

instance instIsProbabilityMeasureSubmatrixModelMeasure (n : ℕ) (μ : ℝ)
    (r c : EuclideanSpace ℝ (Fin n)) :
    IsProbabilityMeasure (submatrixModelMeasure n μ r c) := by
  dsimp only [submatrixModelMeasure]
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_const.add continuous_id).measurable.aemeasurable).mpr inferInstance

/-- `submatrixModelMeasure n μ r c` is the pushforward of the product measure of independent
$\mathcal{N}(\mu r_i c_j, 1)$ entries. -/
theorem submatrixModelMeasure_eq_map_pi (n : ℕ) (μ : ℝ) (r c : EuclideanSpace ℝ (Fin n)) :
    submatrixModelMeasure n μ r c =
      (Measure.pi fun p : Fin n × Fin n ↦ gaussianSourceMeasure 1 (μ * r p.1 * c p.2)).map
        (fun g ↦ Matrix.of fun i j ↦ g (i, j)) := by
  let eMat := matrixProdMeasurableEquiv n
  have hm_mat : Measurable (fun g : Fin n × Fin n → ℝ ↦ Matrix.of fun i j ↦ g (i, j)) :=
    eMat.measurable
  have hshift : (fun Z : Matrix (Fin n) (Fin n) ℝ ↦ μ • Matrix.vecMulVec r.ofLp c.ofLp + Z) ∘
      (fun g : Fin n × Fin n → ℝ ↦ Matrix.of fun i j ↦ g (i, j)) =
      (fun g : Fin n × Fin n → ℝ ↦ Matrix.of fun i j ↦ g (i, j)) ∘
        (fun g p ↦ μ * r p.1 * c p.2 + g p) := by
    funext g
    ext i j
    simp only [Function.comp_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, Matrix.of_apply]
    change μ * (r i * c j) + g (i, j) = μ * r i * c j + g (i, j)
    ring
  have hm_shift :
      Measurable (fun g : Fin n × Fin n → ℝ ↦ fun p ↦ μ * r p.1 * c p.2 + g p) :=
    measurable_pi_iff.mpr fun p ↦ measurable_const.add (measurable_pi_apply p)
  have hm_add : Measurable (fun Z : Matrix (Fin n) (Fin n) ℝ ↦
      μ • Matrix.vecMulVec r.ofLp c.ofLp + Z) :=
    (continuous_const.add continuous_id).measurable
  have hmp : MeasurePreserving (fun g : Fin n × Fin n → ℝ ↦ fun p ↦ μ * r p.1 * c p.2 + g p)
      (Measure.pi fun _ : Fin n × Fin n ↦ gaussianReal (0 : ℝ) 1)
      (Measure.pi fun p : Fin n × Fin n ↦ gaussianSourceMeasure 1 (μ * r p.1 * c p.2)) := by
    refine measurePreserving_pi _ _ fun p ↦ ⟨measurable_const.add measurable_id, ?_⟩
    rw [gaussianReal_map_const_add, zero_add]
    have h1 : Real.toNNReal ((1 : ℝ) ^ 2) = 1 := by norm_num
    change ProbabilityTheory.gaussianReal (μ * r p.1 * c p.2) 1 =
      gaussianSourceMeasure 1 (μ * r p.1 * c p.2)
    rw [gsm_one, h1]
  rw [submatrixModelMeasure, stdGaussianMatrix,
    Measure.map_map hm_add hm_mat,
    hshift, ← Measure.map_map hm_mat hm_shift, hmp.map_eq]

/-! ### Matrix reduction kernel and Theorem `thm:reduction-ROS-BC` -/

/-- Matrix reduction kernel $\mathcal{R}$ applying the scalar quadratic rejection-sampling kernel
`nonlinearReductionKernel (fun t ↦ t ^ 2) τ N T` independently to each matrix entry. -/
def submatrixReductionKernel (n : ℕ) (τ : ℝ) (N T : ℕ) :
    ProbabilityTheory.Kernel (Matrix (Fin n) (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ) :=
  entrywiseMatrixKernel n (nonlinearReductionKernel (fun t : ℝ ↦ t ^ 2) τ N T)

theorem submatrixReductionKernel_eq (n : ℕ) (τ : ℝ) (N T : ℕ) :
    submatrixReductionKernel n τ N T =
      entrywiseMatrixKernel n (nonlinearReductionKernel (fun t : ℝ ↦ t ^ 2) τ N T) := rfl

instance instIsMarkovKernelSubmatrixReductionKernel (n : ℕ) (τ : ℝ) (N T : ℕ) :
    IsMarkovKernel (submatrixReductionKernel n τ N T) := by
  dsimp only [submatrixReductionKernel]
  infer_instance

/-- Coordinatewise TV decomposition for `submatrixReductionKernel` applied to
`submatrixModelMeasure n μ r c` against the target planted submatrix law. -/
theorem probTvDist_submatrix_bind_le {n k : ℕ} (hk : 1 ≤ k) (μ : ℝ)
    {r c : EuclideanSpace ℝ (Fin n)} (hr : r ∈ sparseUnitVectors n k)
    (hc : c ∈ sparseUnitVectors n k) (τ : ℝ) (N T : ℕ) :
    let K := nonlinearReductionKernel (fun t : ℝ ↦ t ^ 2) τ N T
    probTvDist
        ((submatrixModelMeasure n μ r c).bind (submatrixReductionKernel n τ N T))
        (submatrixModelMeasure n (μ ^ 2 / (τ ^ 2 * (k : ℝ)))
          (entrywiseAbs r) (entrywiseAbs c)) ≤
      ∑ p : Fin n × Fin n, probTvDist
        ((gaussianSourceMeasure 1 (μ * r p.1 * c p.2)).bind K)
        (nonlinearTargetMeasure (fun t : ℝ ↦ t ^ 2) τ (μ * r p.1 * c p.2)) := by
  intro K
  have hmean : ∀ p : Fin n × Fin n,
      (μ ^ 2 / (τ ^ 2 * (k : ℝ))) * entrywiseAbs r p.1 * entrywiseAbs c p.2 =
        (μ * r p.1 * c p.2 / τ) ^ 2 := fun p ↦ by
    rw [entrywiseAbs_apply, entrywiseAbs_apply]
    have hsq := sq_mul_sq_eq_abs_mul_abs_div hk hr hc p.1 p.2
    calc (μ ^ 2 / (τ ^ 2 * (k : ℝ))) * |r p.1| * |c p.2|
        = (μ ^ 2 / τ ^ 2) * (|r p.1| * |c p.2| / (k : ℝ)) := by ring
      _ = (μ ^ 2 / τ ^ 2) * (r p.1 ^ 2 * c p.2 ^ 2) := by rw [← hsq]
      _ = (μ * r p.1 * c p.2 / τ) ^ 2 := by ring
  have htarget_pi : ∀ p : Fin n × Fin n,
      gaussianSourceMeasure 1
          ((μ ^ 2 / (τ ^ 2 * (k : ℝ))) * entrywiseAbs r p.1 * entrywiseAbs c p.2) =
        nonlinearTargetMeasure (fun t : ℝ ↦ t ^ 2) τ (μ * r p.1 * c p.2) := fun p ↦ by
    rw [hmean p, gsm_one, show Real.toNNReal ((1 : ℝ) ^ 2) = 1 by norm_num, ntm_sq]
  rw [submatrixModelMeasure_eq_map_pi, submatrixReductionKernel,
    bind_entrywiseMatrixKernel_map_pi,
    submatrixModelMeasure_eq_map_pi (μ := μ ^ 2 / (τ ^ 2 * (k : ℝ)))]
  simp_rw [htarget_pi]
  change probTvDist
      ((Measure.pi fun p ↦ (gaussianSourceMeasure 1 (μ * r p.1 * c p.2)).bind K).map
        (matrixProdMeasurableEquiv n))
      ((Measure.pi fun p ↦ nonlinearTargetMeasure (fun t : ℝ ↦ t ^ 2) τ (μ * r p.1 * c p.2)).map
        (matrixProdMeasurableEquiv n)) ≤ _
  rw [probTvDist_map_eq_of_measurableEquiv (matrixProdMeasurableEquiv n)]
  have hprob_bind : ∀ p : Fin n × Fin n,
      IsProbabilityMeasure ((gaussianSourceMeasure 1 (μ * r p.1 * c p.2)).bind K) := fun p ↦
    isProbabilityMeasure_bind K.measurable.aemeasurable
      (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
  have hprob_tgt : ∀ p : Fin n × Fin n,
      IsProbabilityMeasure (nonlinearTargetMeasure (fun t : ℝ ↦ t ^ 2) τ (μ * r p.1 * c p.2)) :=
    fun p ↦ by
      rw [ntm_sq]
      exact ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ 1
  have htv := tvDist_pi_div_two_le
    (fun p : Fin n × Fin n ↦ (gaussianSourceMeasure 1 (μ * r p.1 * c p.2)).bind K)
    (fun p : Fin n × Fin n ↦ nonlinearTargetMeasure (fun t : ℝ ↦ t ^ 2) τ (μ * r p.1 * c p.2))
  simp_rw [probTvDist_def]
  simpa only [one_div, inv_mul_eq_div] using htv

/-- **Theorem `thm:reduction-ROS-BC`** (Reduction from $\mathsf{SubMat}$ to $\mathsf{PlantSubMat}$):
uniform TV guarantee over `|μ| ≤ Mμ` and `r, c ∈ sparseUnitVectors n k` for
`submatrixReductionKernel n τ N T` with $T = \lceil 4\sqrt{2\pi} \log(4 n^2 / \delta) \rceil$,
proved under standard Lean axioms. -/
theorem thm_reduction_ros_bc :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n k : ℕ} {Mμ δ τ : ℝ}, 1 ≤ n → 1 ≤ k → 0 ≤ Mμ → 0 < δ → δ < 1 →
      0 < τ →
      C * (Real.log (C * (n : ℝ) ^ 2 / δ)) ^ 24 + constCThm2 * (Mμ ^ 2 / (k : ℝ) ^ 2) ≤ τ ^ 2 →
      ∃ N : ℕ, 1 ≤ N ∧
        let T : ℕ := Nat.ceil (4 * Real.sqrt (2 * Real.pi) * Real.log (4 * (n : ℝ) ^ 2 / δ));
        sSup ((fun p : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          probTvDist
            ((submatrixModelMeasure n p.1 p.2.1 p.2.2).bind (submatrixReductionKernel n τ N T))
            (submatrixModelMeasure n (p.1 ^ 2 / (τ ^ 2 * (k : ℝ)))
              (entrywiseAbs p.2.1) (entrywiseAbs p.2.2))) ''
          ({μ : ℝ | |μ| ≤ Mμ} ×ˢ sparseUnitVectors n k ×ˢ sparseUnitVectors n k)) ≤ δ := by
  obtain ⟨c₂, hc₂, hcor⟩ := (cor_monomial (B := 2) (by norm_num : 1 ≤ 2)).2.2.2.2
  refine ⟨c₂, hc₂, fun {n k Mμ δ τ} hn hk hMμ hδ0 hδ1 hτ0 hτ_ge ↦ ?_⟩
  let ε : ℝ := δ / (n : ℝ) ^ 2
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2_pos : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn_pos
  have hε0 : 0 < ε := div_pos hδ0 (by positivity)
  have hε1 : ε < 1 := (div_le_self hδ0.le hn2_pos).trans_lt hδ1
  let Θ : Set ℝ := {θ : ℝ | θ ^ 2 ≤ Mμ ^ 2 / (k : ℝ) ^ 2}
  have hMμ_div_nn : 0 ≤ Mμ ^ 2 / (k : ℝ) ^ 2 :=
    div_nonneg (pow_nonneg hMμ 2) (sq_nonneg (k : ℝ))
  have hΘ_bdd : BddAbove ((fun θ : ℝ ↦ θ ^ 2) '' Θ) :=
    ⟨Mμ ^ 2 / (k : ℝ) ^ 2, by rintro _ ⟨θ, hθ, rfl⟩; exact hθ⟩
  have hΘ_sup : sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) ≤ Mμ ^ 2 / (k : ℝ) ^ 2 :=
    Real.sSup_le (by rintro _ ⟨θ, hθ, rfl⟩; exact hθ) hMμ_div_nn
  have hε_eq : c₂ / ε = c₂ * (n : ℝ) ^ 2 / δ := by
    dsimp only [ε]; rw [div_div_eq_mul_div]
  have h4ε_eq : 4 / ε = 4 * (n : ℝ) ^ 2 / δ := by
    dsimp only [ε]; rw [div_div_eq_mul_div]
  have hτ_cor : c₂ * (Real.log (c₂ / ε)) ^ (8 * (2 + 1)) +
      constCThm2 * sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) ≤ τ ^ 2 := by
    rw [hε_eq, show 8 * (2 + 1) = 24 by norm_num]
    have hconst := mul_le_mul_of_nonneg_left hΘ_sup constCThm2_pos.le
    linarith
  obtain ⟨N, hN1, hsup_scalar⟩ := hcor hΘ_bdd hε0 hε1 hτ0 hτ_cor
  refine ⟨N, hN1, ?_⟩
  dsimp only
  rw [← h4ε_eq]
  let T : ℕ := Nat.ceil (4 * Real.sqrt (2 * Real.pi) * Real.log (4 / ε))
  let K := nonlinearReductionKernel (fun t : ℝ ↦ t ^ 2) τ N T
  have hbdd_scalar : BddAbove ((fun θ : ℝ ↦
      probTvDist ((gaussianSourceMeasure 1 θ).bind K)
        (nonlinearTargetMeasure (fun θ : ℝ ↦ θ ^ 2) τ θ)) '' Θ) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨θ, _, rfl⟩
    have : IsProbabilityMeasure ((gaussianSourceMeasure 1 θ).bind K) :=
      isProbabilityMeasure_bind K.measurable.aemeasurable
        (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
    have : IsProbabilityMeasure (nonlinearTargetMeasure (fun θ : ℝ ↦ θ ^ 2) τ θ) := by
      rw [ntm_sq]; exact ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ 1
    exact probTvDist_le_one _ _
  refine Real.sSup_le ?_ hδ0.le
  rintro _ ⟨⟨μ, r, c⟩, ⟨hμ, hr, hc⟩, rfl⟩
  have hθ_mem : ∀ p : Fin n × Fin n, μ * r p.1 * c p.2 ∈ Θ := fun p ↦ by
    change (μ * r p.1 * c p.2) ^ 2 ≤ Mμ ^ 2 / (k : ℝ) ^ 2
    have hμ2 : μ ^ 2 ≤ Mμ ^ 2 := by
      rw [← sq_abs μ]; exact pow_le_pow_left₀ (abs_nonneg μ) hμ 2
    have hr2 : r p.1 ^ 2 ≤ 1 / (k : ℝ) := by
      rw [← sq_abs (r p.1)]
      calc |r p.1| ^ 2 ≤ (1 / Real.sqrt k) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_entry_le_inv_sqrt hr p.1) 2
        _ = 1 / (k : ℝ) := by rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    have hc2 : c p.2 ^ 2 ≤ 1 / (k : ℝ) := by
      rw [← sq_abs (c p.2)]
      calc |c p.2| ^ 2 ≤ (1 / Real.sqrt k) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_entry_le_inv_sqrt hc p.2) 2
        _ = 1 / (k : ℝ) := by rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    calc (μ * r p.1 * c p.2) ^ 2 = μ ^ 2 * r p.1 ^ 2 * c p.2 ^ 2 := by ring
      _ ≤ Mμ ^ 2 * (1 / (k : ℝ)) * (1 / (k : ℝ)) := by gcongr
      _ = Mμ ^ 2 / (k : ℝ) ^ 2 := by ring
  have hpt : ∀ p : Fin n × Fin n,
      probTvDist ((gaussianSourceMeasure 1 (μ * r p.1 * c p.2)).bind K)
        (nonlinearTargetMeasure (fun t : ℝ ↦ t ^ 2) τ (μ * r p.1 * c p.2)) ≤ ε := fun p ↦
    (le_csSup hbdd_scalar ⟨μ * r p.1 * c p.2, hθ_mem p, rfl⟩).trans hsup_scalar
  calc probTvDist
        ((submatrixModelMeasure n μ r c).bind (submatrixReductionKernel n τ N T))
        (submatrixModelMeasure n (μ ^ 2 / (τ ^ 2 * (k : ℝ)))
          (entrywiseAbs r) (entrywiseAbs c))
      ≤ ∑ p : Fin n × Fin n, probTvDist
          ((gaussianSourceMeasure 1 (μ * r p.1 * c p.2)).bind K)
          (nonlinearTargetMeasure (fun t : ℝ ↦ t ^ 2) τ (μ * r p.1 * c p.2)) :=
        probTvDist_submatrix_bind_le hk μ hr hc τ N T
    _ ≤ ∑ _ : Fin n × Fin n, ε := Finset.sum_le_sum fun p _ ↦ hpt p
    _ = ((n : ℝ) ^ 2) * (δ / (n : ℝ) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul, ← sq]
    _ = δ := mul_div_cancel₀ δ (by positivity)

/-- Pointwise corollary of `thm_reduction_ros_bc` for an individual `(μ, r, c)` with
`r, c ∈ sparseUnitVectors n k`. -/
theorem thm_reduction_ros_bc_pointwise :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n k : ℕ} {μ δ τ : ℝ} {r c : EuclideanSpace ℝ (Fin n)},
      1 ≤ n → 1 ≤ k → r ∈ sparseUnitVectors n k → c ∈ sparseUnitVectors n k →
      0 < δ → δ < 1 → 0 < τ →
      C * (Real.log (C * (n : ℝ) ^ 2 / δ)) ^ 24 + constCThm2 * (μ ^ 2 / (k : ℝ) ^ 2) ≤ τ ^ 2 →
      ∃ N : ℕ, 1 ≤ N ∧
        let T : ℕ := Nat.ceil (4 * Real.sqrt (2 * Real.pi) * Real.log (4 * (n : ℝ) ^ 2 / δ));
        probTvDist
          ((submatrixModelMeasure n μ r c).bind (submatrixReductionKernel n τ N T))
          (submatrixModelMeasure n (μ ^ 2 / (τ ^ 2 * (k : ℝ)))
            (entrywiseAbs r) (entrywiseAbs c)) ≤ δ := by
  obtain ⟨C, hC1, hthm⟩ := thm_reduction_ros_bc
  refine ⟨C, hC1, fun {n k μ δ τ r c} hn hk hr hc hδ0 hδ1 hτ0 hτ_ge ↦ ?_⟩
  have hτ_abs : C * (Real.log (C * (n : ℝ) ^ 2 / δ)) ^ 24 +
      constCThm2 * (|μ| ^ 2 / (k : ℝ) ^ 2) ≤ τ ^ 2 := by
    simpa only [sq_abs] using hτ_ge
  obtain ⟨N, hN1, hsup⟩ := hthm hn hk (abs_nonneg μ) hδ0 hδ1 hτ0 hτ_abs
  refine ⟨N, hN1, ?_⟩
  dsimp only at hsup ⊢
  let T : ℕ := Nat.ceil (4 * Real.sqrt (2 * Real.pi) * Real.log (4 * (n : ℝ) ^ 2 / δ))
  have hbdd : BddAbove ((fun p : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      probTvDist
        ((submatrixModelMeasure n p.1 p.2.1 p.2.2).bind (submatrixReductionKernel n τ N T))
        (submatrixModelMeasure n (p.1 ^ 2 / (τ ^ 2 * (k : ℝ)))
          (entrywiseAbs p.2.1) (entrywiseAbs p.2.2))) ''
      ({μ' : ℝ | |μ'| ≤ |μ|} ×ˢ sparseUnitVectors n k ×ˢ sparseUnitVectors n k)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨p, _, rfl⟩
    have : IsProbabilityMeasure
        ((submatrixModelMeasure n p.1 p.2.1 p.2.2).bind (submatrixReductionKernel n τ N T)) :=
      isProbabilityMeasure_bind (submatrixReductionKernel n τ N T).measurable.aemeasurable
        (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
    exact probTvDist_le_one _ _
  have hmem : (μ, r, c) ∈
      ({μ' : ℝ | |μ'| ≤ |μ|} ×ˢ sparseUnitVectors n k ×ˢ sparseUnitVectors n k) :=
    ⟨show |μ| ≤ |μ| from le_rfl, hr, hc⟩
  exact (le_csSup hbdd ⟨(μ, r, c), hmem, rfl⟩).trans hsup

end Papers.arxiv_2510_07250
