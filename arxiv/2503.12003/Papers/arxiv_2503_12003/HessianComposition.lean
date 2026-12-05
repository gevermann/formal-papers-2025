module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Usevitch, Jackson Sahleen, "Safety
   for Time-Varying Parameterized Sets Using Control Barrier Function Methods",
   arXiv:2503.12003, https://arxiv.org/abs/2503.12003v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12003.DistanceKKTDefs
public import Papers.arxiv_2503_12003.LogSumExpSet

/-!
# Appendix Lemma 9 and Corollary 2: Composite Hessians and Strict Convexity

This module formalizes Appendix Lemma 9 (`\label{lem:composition_pd_hessian}`,
`root.tex:653-674`) and Corollary 2 (`\label{corr:LSE_composition_pd_Hessian}`,
`root.tex:676-683`) from James Usevitch and Jackson Sahleen, *"Safety for Time-Varying
Parameterized Sets Using Control Barrier Function Methods"* (`arXiv:2503.12003v1`):

1. **Composite Hessian chain rule (`root.tex:665-668`)**: `compositeHessianMatrix` and
   `hessianMat_comp_eq_compositeHessianMatrix`, proving that for $C^2$ functions
   $\tilde{f} : \mathbb{R}^m \to \mathbb{R}$ and $\tilde{g}_i : \mathbb{R}^n \to \mathbb{R}$,
   the actual Hessian `Optimization.hessianMat` of $\tilde{f} \circ \tilde{\bm g}$ equals
   $\sum_{i=1}^m \frac{\partial \tilde{f}}{\partial y_i} \nabla^2 \tilde{g}_i +
   J_{\tilde{\bm g}}^\intercal (\nabla^2 \tilde{f}) J_{\tilde{\bm g}}$.
2. **Lemma 9**: `posDef_compositeHessianMatrix` (matrix
   form) and `posDef_hessianMat_comp` (actual $C^2$ function composition with convex components).
3. **Corollary 2**:
   `posDef_lseEpsPlus_compositeHessianMatrix`, `posDef_hessianMat_lseEpsPlus_comp`,
   `posDef_hessianMat_egoLseConstraint_of_standardConditions`,
   `strictConvexOn_lseEpsPlus_comp_of_injective`, and
   `strictConvexOn_lseEpsPlus_comp_of_fullColumnRank`.
-/

public section

namespace Papers.arxiv_2503_12003

open ContDiff Filter Matrix Metric Set Topology

/-! ## 1. Matrix Form and Actual Hessian Chain Rule (`root.tex:653-674`) -/

/-- The composite Hessian matrix from Lemma 9 (`root.tex:666-668`):
$\sum_{i=1}^m \frac{\partial \tilde{f}}{\partial y_i} \frac{\partial^2 \tilde{g}_i}{\partial z^2} +
\left(\frac{\partial \tilde{\bm g}}{\partial \bm z}\right)^\intercal
\frac{\partial^2 \tilde{f}}{\partial \bm y^2} \frac{\partial \tilde{\bm g}}{\partial \bm z}$. -/
def compositeHessianMatrix {m n : ℕ} (df : Fin m → ℝ) (Hg : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (Hf : Matrix (Fin m) (Fin m) ℝ) (Jg : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (∑ i : Fin m, df i • Hg i) + Jgᵀ * Hf * Jg

theorem compositeHessianMatrix_def {m n : ℕ} (df : Fin m → ℝ)
    (Hg : Fin m → Matrix (Fin n) (Fin n) ℝ) (Hf : Matrix (Fin m) (Fin m) ℝ)
    (Jg : Matrix (Fin m) (Fin n) ℝ) :
    compositeHessianMatrix df Hg Hf Jg = (∑ i : Fin m, df i • Hg i) + Jgᵀ * Hf * Jg := by rfl

private lemma posSemidef_smul_real_aux {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : (c • M).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.IsHermitian]; ext i j
    simpa [Matrix.smul_apply] using congr_arg (c * ·) (congr_fun (congr_fun hM.1 i) j)
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hc (hM.dotProduct_mulVec_nonneg v)

/-- Matrix form of Lemma 9 (`\label{lem:composition_pd_hessian}`, `root.tex:653-674`): if
$df_i \ge 0$, each $H_{g_i}$ is PSD, $H_f$ is PD, and $J_g$ has full column rank, then
`compositeHessianMatrix df Hg Hf Jg` is positive definite. -/
theorem posDef_compositeHessianMatrix {m n : ℕ}
    {df : Fin m → ℝ} {Hg : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {Hf : Matrix (Fin m) (Fin m) ℝ} {Jg : Matrix (Fin m) (Fin n) ℝ}
    (hdf : ∀ i : Fin m, 0 ≤ df i) (hHg : ∀ i : Fin m, (Hg i).PosSemidef)
    (hHf : Hf.PosDef) (hJg : HasFullColumnRank Jg) :
    (compositeHessianMatrix df Hg Hf Jg).PosDef := by
  rw [compositeHessianMatrix_def]
  have hsum_psd : (∑ i : Fin m, df i • Hg i).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun i _ ↦ posSemidef_smul_real_aux (hHg i) (hdf i)
  have hquad_pd : (Jgᵀ * Hf * Jg).PosDef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hHf.conjTranspose_mul_mul_same (hasFullColumnRank_def Jg ▸ hJg)
  exact hquad_pd.posSemidef_add hsum_psd

private lemma euclidean_eq_sum_single {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    v = ∑ j : Fin N, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
  ext i; simp [Finset.sum_apply, Pi.single_apply]

private lemma clm_apply_euclidean {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : EuclideanSpace ℝ (Fin N) →L[ℝ] E) (v : EuclideanSpace ℝ (Fin N)) :
    L v = ∑ j : Fin N, v.ofLp j • L (EuclideanSpace.single j (1 : ℝ)) := by
  conv_lhs => rw [euclidean_eq_sum_single v]
  simp [map_sum, map_smul]

private lemma contDiff_toLp_vec {m n : ℕ} {k : ℕ∞ω}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ i : Fin m, ContDiff ℝ k (g i)) :
    ContDiff ℝ k (fun w : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (fun i : Fin m ↦ g i w)) := by
  let e : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hfun : (fun w : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (fun i : Fin m ↦ g i w)) =
      fun w ↦ e (fun i ↦ g i w) := by
    ext w i; rfl
  rw [hfun]
  exact e.contDiff.comp (contDiff_pi.mpr hg)

private lemma fderiv_toLp_vec_apply {m n : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {w v : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ i : Fin m, DifferentiableAt ℝ (g i) w) (i : Fin m) :
    (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (fun j : Fin m ↦ g j z)) w v).ofLp
      i = fderiv ℝ (g i) w v := by
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
    fun z ↦ WithLp.toLp 2 (fun j ↦ g j z)
  have hG_diff : DifferentiableAt ℝ G w := by
    let e : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact e.differentiableAt.comp w (differentiableAt_pi.mpr hg)
  have hproj : HasFDerivAt (fun z ↦ (G z).ofLp i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ G w)) w :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp w hG_diff.hasFDerivAt
  have hEq : (fun z ↦ (G z).ofLp i) = g i := by ext z; rfl
  rw [hEq] at hproj
  simpa [G] using (congr_arg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L v) hproj.fderiv).symm

/-- **Composite Hessian chain rule** (`root.tex:665-668`): for $C^2$ functions
$\tilde{f} : \mathbb{R}^m \to \mathbb{R}$ and $\tilde{g}_1, \dots, \tilde{g}_m : \mathbb{R}^n \to
\mathbb{R}$, the actual Hessian `Optimization.hessianMat` of $\tilde{f} \circ \tilde{\bm g}$ at
$\bm z$ equals `compositeHessianMatrix` evaluated at the actual gradient and Hessian of $\tilde{f}$
and the actual Jacobian and Hessians of $\tilde{\bm g}$. -/
theorem hessianMat_comp_eq_compositeHessianMatrix {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ (2 : ℕ∞ω) f) (hg : ∀ i : Fin m, ContDiff ℝ (2 : ℕ∞ω) (g i))
    (z : EuclideanSpace ℝ (Fin n)) :
    Optimization.hessianMat
        (fun w : EuclideanSpace ℝ (Fin n) ↦ f (WithLp.toLp 2 (fun i ↦ g i w))) z =
      compositeHessianMatrix
        (fun i ↦ fderiv ℝ f (WithLp.toLp 2 (fun j ↦ g j z)) (EuclideanSpace.single i 1))
        (fun i ↦ Optimization.hessianMat (g i) z)
        (Optimization.hessianMat f (WithLp.toLp 2 (fun j ↦ g j z)))
        (Matrix.of fun i j ↦ fderiv ℝ (g i) z (EuclideanSpace.single j 1)) := by
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
    fun w ↦ WithLp.toLp 2 (fun i ↦ g i w)
  have hG_cd : ContDiff ℝ (2 : ℕ∞ω) G := contDiff_toLp_vec hg
  have hcomp_cd : ContDiff ℝ (2 : ℕ∞ω) (f ∘ G) := hf.comp hG_cd
  have hG_diff (w : EuclideanSpace ℝ (Fin n)) : DifferentiableAt ℝ G w :=
    (hG_cd.differentiable (by decide)).differentiableAt
  have hf_diff (y : EuclideanSpace ℝ (Fin m)) : DifferentiableAt ℝ f y :=
    (hf.differentiable (by decide)).differentiableAt
  have hg_diff (i : Fin m) (w : EuclideanSpace ℝ (Fin n)) : DifferentiableAt ℝ (g i) w :=
    ((hg i).differentiable (by decide)).differentiableAt
  ext a b
  rw [Optimization.hessianMat_apply]
  have hfd_comp : DifferentiableAt ℝ (fderiv ℝ (f ∘ G)) z :=
    ((hcomp_cd.fderiv_right (m := 1) (by decide)).differentiable (by decide)).differentiableAt
  have hLHS : HasFDerivAt (fun w ↦ fderiv ℝ (f ∘ G) w (EuclideanSpace.single a 1))
      ((fderiv ℝ (fderiv ℝ (f ∘ G)) z).flip (EuclideanSpace.single a 1)) z := by
    have h := hfd_comp.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single a 1) z)
    refine h.congr_fderiv ?_
    ext v; simp
  have hfirst (w : EuclideanSpace ℝ (Fin n)) :
      fderiv ℝ (f ∘ G) w (EuclideanSpace.single a 1) =
        ∑ i : Fin m,
          fderiv ℝ f (G w) (EuclideanSpace.single i 1) *
            fderiv ℝ (g i) w (EuclideanSpace.single a 1) := by
    rw [fderiv_comp w (hf_diff (G w)) (hG_diff w), ContinuousLinearMap.comp_apply,
      clm_apply_euclidean]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fderiv_toLp_vec_apply (fun j ↦ hg_diff j w) i, smul_eq_mul, mul_comm]
  have hfd_f : DifferentiableAt ℝ (fderiv ℝ f) (G z) :=
    ((hf.fderiv_right (m := 1) (by decide)).differentiable (by decide)).differentiableAt
  have hterm (i : Fin m) :
      HasFDerivAt
        (fun w ↦ fderiv ℝ f (G w) (EuclideanSpace.single i 1) *
          fderiv ℝ (g i) w (EuclideanSpace.single a 1))
        ((fderiv ℝ f (G z) (EuclideanSpace.single i 1)) •
            ((fderiv ℝ (fderiv ℝ (g i)) z).flip (EuclideanSpace.single a 1)) +
          (fderiv ℝ (g i) z (EuclideanSpace.single a 1)) •
            (((fderiv ℝ (fderiv ℝ f) (G z)).flip (EuclideanSpace.single i 1)).comp
              (fderiv ℝ G z))) z := by
    have h1 : HasFDerivAt (fun w ↦ fderiv ℝ f (G w) (EuclideanSpace.single i 1))
        (((fderiv ℝ (fderiv ℝ f) (G z)).flip (EuclideanSpace.single i 1)).comp
          (fderiv ℝ G z)) z := by
      have h_inner : HasFDerivAt (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1))
          ((fderiv ℝ (fderiv ℝ f) (G z)).flip (EuclideanSpace.single i 1)) (G z) := by
        have h := hfd_f.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single i 1) (G z))
        refine h.congr_fderiv ?_; ext v; simp
      exact h_inner.comp z (hG_diff z).hasFDerivAt
    have hfd_gi : DifferentiableAt ℝ (fderiv ℝ (g i)) z :=
      (((hg i).fderiv_right (m := 1) (by decide)).differentiable (by decide)).differentiableAt
    have h2 : HasFDerivAt (fun w ↦ fderiv ℝ (g i) w (EuclideanSpace.single a 1))
        ((fderiv ℝ (fderiv ℝ (g i)) z).flip (EuclideanSpace.single a 1)) z := by
      have h := hfd_gi.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single a 1) z)
      refine h.congr_fderiv ?_; ext v; simp
    exact h1.mul h2
  have hRHS := HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  have hfun_eq : (fun w ↦ fderiv ℝ (f ∘ G) w (EuclideanSpace.single a 1)) =
      ∑ i : Fin m, fun w ↦
        fderiv ℝ f (G w) (EuclideanSpace.single i 1) *
          fderiv ℝ (g i) w (EuclideanSpace.single a 1) := by
    ext w; simp [hfirst w]
  rw [hfun_eq] at hLHS
  have heq := congr_arg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single b 1)) (hLHS.unique hRHS)
  simp only [ContinuousLinearMap.flip_apply, sum_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul] at heq
  rw [show fderiv ℝ (fderiv ℝ (fun w ↦ f (G w))) z (EuclideanSpace.single b 1)
      (EuclideanSpace.single a 1) =
    fderiv ℝ (fderiv ℝ (f ∘ G)) z (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) from rfl,
    heq, compositeHessianMatrix_def, Matrix.add_apply, Matrix.sum_apply]
  rw [Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.smul_apply, Optimization.hessianMat_apply, smul_eq_mul]; rfl
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [clm_apply_euclidean (fderiv ℝ (fderiv ℝ f) (G z)), sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fderiv_toLp_vec_apply (fun j ↦ hg_diff j z) k, smul_apply,
      smul_eq_mul, Optimization.hessianMat_apply]
    ring

/-! ## 2. Lemma 9 and Corollary 2 on Actual $C^2$ Functions (`root.tex:653-684`) -/

/-- **Lemma 9** (`\label{lem:composition_pd_hessian}`, `root.tex:653-674`): if
$\tilde{f} : \mathbb{R}^m \to \mathbb{R}$ is $C^2$ with nonnegative partial derivatives and
positive definite Hessian `Optimization.hessianMat`, and $\tilde{g}_1, \dots, \tilde{g}_m :
\mathbb{R}^n \to \mathbb{R}$ are $C^2$ convex functions whose Jacobian
$\frac{\partial \tilde{\bm g}}{\partial \bm z}(\bm z)$ has full column rank, then the actual
Hessian `Optimization.hessianMat` of $\bm z \mapsto \tilde{f}(\tilde{\bm g}(\bm z))$ is positive
definite at $\bm z$. -/
theorem posDef_hessianMat_comp {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ (2 : ℕ∞ω) f)
    (hgrad_nonneg : ∀ (y : EuclideanSpace ℝ (Fin m)) (i : Fin m),
      0 ≤ fderiv ℝ f y (EuclideanSpace.single i 1))
    (hHf_pd : ∀ y : EuclideanSpace ℝ (Fin m), (Optimization.hessianMat f y).PosDef)
    (hg_cd : ∀ i : Fin m, ContDiff ℝ (2 : ℕ∞ω) (g i))
    (hg_conv : ∀ i : Fin m, ConvexOn ℝ Set.univ (g i))
    (z : EuclideanSpace ℝ (Fin n))
    (hJg : HasFullColumnRank (Matrix.of fun i j ↦ fderiv ℝ (g i) z (EuclideanSpace.single j 1))) :
    (Optimization.hessianMat
      (fun w : EuclideanSpace ℝ (Fin n) ↦ f (WithLp.toLp 2 (fun i ↦ g i w))) z).PosDef := by
  rw [hessianMat_comp_eq_compositeHessianMatrix hf hg_cd z]
  exact posDef_compositeHessianMatrix
    (fun i ↦ hgrad_nonneg (WithLp.toLp 2 (fun j ↦ g j z)) i)
    (fun i ↦ Optimization.posSemidef_hessianMat (hg_cd i) (hg_conv i) z)
    (hHf_pd (WithLp.toLp 2 (fun j ↦ g j z)))
    hJg

/-- Matrix form of Corollary 2 (`\label{corr:LSE_composition_pd_Hessian}`, `root.tex:676-683`). -/
theorem posDef_lseEpsPlus_compositeHessianMatrix {m n : ℕ} {ε : ℝ} (hε : 0 < ε) (y : Fin m → ℝ)
    {Hg : Fin m → Matrix (Fin n) (Fin n) ℝ} {Jg : Matrix (Fin m) (Fin n) ℝ}
    (hHg : ∀ i : Fin m, (Hg i).PosSemidef) (hJg : HasFullColumnRank Jg) :
    (compositeHessianMatrix (lseEpsPlusGrad ε y) Hg (lseEpsPlusHessian ε y) Jg).PosDef :=
  posDef_compositeHessianMatrix (lseEpsPlusGrad_nonneg ε y) hHg (posDef_lseEpsPlusHessian hε y) hJg

/-- **Corollary 2** (`\label{corr:LSE_composition_pd_Hessian}`, `root.tex:676-683`): for
$\epsilon > 0$ and $C^2$ convex functions $\tilde{g}_1, \dots, \tilde{g}_m : \mathbb{R}^n \to
\mathbb{R}$ whose Jacobian $\frac{\partial \tilde{\bm g}}{\partial \bm z}(\bm z)$ has full column
rank, the actual Hessian `Optimization.hessianMat` of
$\bm z \mapsto LSE_\epsilon^+(\tilde{g}_1(\bm z), \dots, \tilde{g}_m(\bm z))$ is positive definite
at $\bm z$. -/
theorem posDef_hessianMat_lseEpsPlus_comp {m n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cd : ∀ i : Fin m, ContDiff ℝ (2 : ℕ∞ω) (g i))
    (hg_conv : ∀ i : Fin m, ConvexOn ℝ Set.univ (g i))
    (z : EuclideanSpace ℝ (Fin n))
    (hJg : HasFullColumnRank (Matrix.of fun i j ↦ fderiv ℝ (g i) z (EuclideanSpace.single j 1))) :
    (Optimization.hessianMat
      (fun w : EuclideanSpace ℝ (Fin n) ↦ lseEpsPlus ε (fun i ↦ g i w)) z).PosDef := by
  have hf_cd : ContDiff ℝ (2 : ℕ∞ω) (fun y : EuclideanSpace ℝ (Fin m) ↦ lseEpsPlus ε y.ofLp) :=
    (contDiff_lseEpsPlus_euclidean ε).of_le (by simp)
  have hgrad : ∀ (y : EuclideanSpace ℝ (Fin m)) (i : Fin m),
      0 ≤ fderiv ℝ (fun u : EuclideanSpace ℝ (Fin m) ↦ lseEpsPlus ε u.ofLp) y
        (EuclideanSpace.single i 1) := by
    intro y i
    rw [fderiv_lseEpsPlus_euclidean_single hε.ne' y i]
    exact lseEpsPlusGrad_nonneg ε y.ofLp i
  have hfun : (fun w : EuclideanSpace ℝ (Fin n) ↦ lseEpsPlus ε (fun i ↦ g i w)) =
      fun w ↦ (fun y : EuclideanSpace ℝ (Fin m) ↦ lseEpsPlus ε y.ofLp)
        (WithLp.toLp 2 (fun i ↦ g i w)) := by
    ext w; rfl
  rw [hfun]
  exact posDef_hessianMat_comp hf_cd hgrad (posDef_hessianMat_lseEpsPlus hε) hg_cd hg_conv z hJg

/-- Under `SatisfiesStandardConditions S F` and full column rank of the spatial Jacobian at
$(\bm z, \bm \lambda')$, the actual Hessian `Optimization.hessianMat` of `egoLseConstraint` is
positive definite (`\label{corr:LSE_composition_pd_Hessian}`, `root.tex:399`, `676-683`). -/
theorem posDef_hessianMat_egoLseConstraint_of_standardConditions {N M' nF : ℕ}
    {S : EuclideanSpace ℝ (Fin M') → Set (EuclideanSpace ℝ (Fin N))}
    {F : Fin nF → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M') → ℝ}
    {ε : ℝ} (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin N)) (lam' : EuclideanSpace ℝ (Fin M'))
    (hStd : SatisfiesStandardConditions S F)
    (hRank : HasFullColumnRank (spatialJacobianMatrix F z lam')) :
    (Optimization.hessianMat (fun w : EuclideanSpace ℝ (Fin N) ↦
      egoLseConstraint F ε w lam') z).PosDef := by
  have hEq : Optimization.hessianMat (fun w : EuclideanSpace ℝ (Fin N) ↦
        egoLseConstraint F ε w lam') z =
      Optimization.hessianMat (fun w : EuclideanSpace ℝ (Fin N) ↦
        lseEpsPlus ε (fun i ↦ F i w lam')) z := by
    ext a b
    rw [Optimization.hessianMat_apply, Optimization.hessianMat_apply]
    have hfd_eq : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin N) ↦ egoLseConstraint F ε w lam') =
        fderiv ℝ (fun w : EuclideanSpace ℝ (Fin N) ↦ lseEpsPlus ε (fun i ↦ F i w lam')) := by
      ext w v
      have hsub : (fun u : EuclideanSpace ℝ (Fin N) ↦ egoLseConstraint F ε u lam') =
          fun u ↦ lseEpsPlus ε (fun i ↦ F i u lam') - Real.log ((nF : ℝ) + 1) / ε := by
        ext u; exact egoLseConstraint_def F ε u lam'
      rw [hsub, fderiv_sub_const]
    rw [hfd_eq]
  rw [hEq]
  have hcd : ∀ i : Fin nF, ContDiff ℝ (2 : ℕ∞ω) (fun w : EuclideanSpace ℝ (Fin N) ↦ F i w lam') :=
    fun i ↦ hStd.contDiff_x_two i lam'
  have hRank' : HasFullColumnRank (Matrix.of fun i j ↦
      fderiv ℝ (fun w : EuclideanSpace ℝ (Fin N) ↦ F i w lam') z (EuclideanSpace.single j 1)) := by
    have hM : (Matrix.of fun i j ↦
        fderiv ℝ (fun w : EuclideanSpace ℝ (Fin N) ↦ F i w lam') z (EuclideanSpace.single j 1)) =
        spatialJacobianMatrix F z lam' := by
      ext i j; simp [spatialJacobianMatrix_apply]
    rwa [hM]
  exact posDef_hessianMat_lseEpsPlus_comp hε hcd (fun i ↦ hStd.convex_fun i lam') z hRank'

/-- Strict convexity of $\bm z \mapsto LSE_\epsilon^+(g_1(\bm z), \dots, g_m(\bm z))$ when each
$g_i$ is convex and $\bm g$ separates distinct points (`root.tex:623`, `676-683`). -/
theorem strictConvexOn_lseEpsPlus_comp_of_injective {N m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {g : Fin m → EuclideanSpace ℝ (Fin N) → ℝ} (hg_conv : ∀ i : Fin m, ConvexOn ℝ Set.univ (g i))
    (hg_inj : ∀ x y : EuclideanSpace ℝ (Fin N), x ≠ y → ∃ i : Fin m, g i x ≠ g i y) :
    StrictConvexOn ℝ Set.univ
      (fun z : EuclideanSpace ℝ (Fin N) ↦ lseEpsPlus ε (fun i ↦ g i z)) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hle : lseEpsPlus ε (fun i ↦ g i (a • x + b • y)) ≤
      lseEpsPlus ε (a • (fun i ↦ g i x) + b • (fun i ↦ g i y)) :=
    lseEpsPlus_mono hε fun i ↦ (hg_conv i).2 (Set.mem_univ x) (Set.mem_univ y) ha.le hb.le hab
  have hne : (fun i ↦ g i x) ≠ (fun i ↦ g i y) := by
    obtain ⟨i, hi⟩ := hg_inj x y hxy; exact fun h ↦ hi (congr_fun h i)
  exact hle.trans_lt
    ((strictConvexOn_univ_lseEpsPlus hε).2 (Set.mem_univ _) (Set.mem_univ _) hne ha hb hab)

/-- Corollary 2 strict convexity under full column rank of $\frac{\partial \bm F}{\partial \bm z}$
(`root.tex:623`, `676-683`). -/
theorem strictConvexOn_lseEpsPlus_comp_of_fullColumnRank {N M' m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {F : Fin m → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M') → ℝ}
    {lam' : EuclideanSpace ℝ (Fin M')}
    (hconv : ∀ i : Fin m, ConvexOn ℝ Set.univ (fun z ↦ F i z lam'))
    (hdiff : ∀ (i : Fin m) (z : EuclideanSpace ℝ (Fin N)),
      DifferentiableAt ℝ (fun w ↦ F i w lam') z)
    (hrank : ∀ z : EuclideanSpace ℝ (Fin N),
      HasFullColumnRank (spatialJacobianMatrix F z lam')) :
    StrictConvexOn ℝ Set.univ
      (fun z : EuclideanSpace ℝ (Fin N) ↦ lseEpsPlus ε (fun i ↦ F i z lam')) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  let z := a • x + b • y
  have hgi_le (i : Fin m) : F i z lam' ≤ a * F i x lam' + b * F i y lam' :=
    (hconv i).2 (Set.mem_univ x) (Set.mem_univ y) ha.le hb.le hab
  by_cases hne : (fun i ↦ F i x lam') ≠ (fun i ↦ F i y lam')
  · exact (lseEpsPlus_mono hε hgi_le).trans_lt
      ((strictConvexOn_univ_lseEpsPlus hε).2 (Set.mem_univ _) (Set.mem_univ _) hne ha hb hab)
  · push Not at hne; have hgi_eq (i : Fin m) : F i x lam' = F i y lam' := congr_fun hne i
    have hex_lt : ∃ i : Fin m, F i z lam' < a * F i x lam' + b * F i y lam' := by
      by_contra hnot_lt; push Not at hnot_lt
      have hfz_eq (i : Fin m) : F i z lam' = F i x lam' := by
        have h1 := le_antisymm (hgi_le i) (hnot_lt i)
        calc F i z lam' = (a + b) * F i x lam' := by rw [h1, hgi_eq i]; ring
          _ = F i x lam' := by rw [hab, one_mul]
      have hmul_zero : spatialJacobianMatrix F z lam' *ᵥ (y - x).ofLp = 0 := by
        ext i; rw [Pi.zero_apply]
        have hjac : (spatialJacobianMatrix F z lam' *ᵥ (y - x).ofLp) i =
            fderiv ℝ (fun w ↦ F i w lam') z (y - x) := by
          conv_rhs => rw [euclidean_eq_sum_single (y - x)]
          simp [Matrix.mulVec, dotProduct, map_sum, map_smul, spatialJacobianMatrix_apply, mul_comm]
        rw [hjac]
        have hsub1 := Optimization.fderiv_apply_sub_le_of_convexOn (hconv i) (Set.mem_univ z)
          (Set.mem_univ x) (hdiff i z)
        have hsub2 := Optimization.fderiv_apply_sub_le_of_convexOn (hconv i) (Set.mem_univ z)
          (Set.mem_univ y) (hdiff i z)
        have hxz : x - z = (-b) • (y - x) := by
          calc x - z = (a + b) • x - (a • x + b • y) := by simp [z, hab]
            _ = (-b) • (y - x) := by module
        have hyz : y - z = a • (y - x) := by
          calc y - z = (a + b) • y - (a • x + b • y) := by simp [z, hab]
            _ = a • (y - x) := by module
        rw [hxz, map_smul, smul_eq_mul, hfz_eq i, sub_self] at hsub1
        rw [hyz, map_smul, smul_eq_mul, hfz_eq i, ← hgi_eq i, sub_self] at hsub2; nlinarith
      have hyx_zero := (hasFullColumnRank_iff.mp (hrank z)) (y - x).ofLp hmul_zero
      apply hxy; ext j; have hj := congr_fun hyx_zero j
      simp only [PiLp.sub_apply, Pi.zero_apply, sub_eq_zero] at hj; exact hj.symm
    exact (lseEpsPlus_strictMono_of_lt hε hgi_le hex_lt).trans_le
      ((strictConvexOn_univ_lseEpsPlus hε).convexOn.2 (Set.mem_univ _) (Set.mem_univ _)
        ha.le hb.le hab)

end Papers.arxiv_2503_12003
