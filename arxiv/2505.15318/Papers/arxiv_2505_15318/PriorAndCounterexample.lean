module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arghya Sinha, Bhartendu Kumar, Chirayu D.
   Athalye, Kunal N. Chaudhury, "Linear Convergence of Plug-and-Play Algorithms with Kernel
   Denoisers", arXiv:2505.15318 (v1), https://arxiv.org/abs/2505.15318v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Papers.arxiv_2505_15318.ForwardOperators
public import Papers.arxiv_2505_15318.KernelDenoiser
public import Papers.arxiv_2505_15318.SelfAdjointContraction

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.Matrix

/-!
# Unscaled Plug-and-Play Contractivity, Sharpness, and Deblurring Counterexample

Formalizes the windowed Hadamard kernel construction from Section II-A, the prior-work convergence
theory and sharpness remarks for unscaled **PnP-ISTA** in Section II-B, and the complete
edge-signal deblurring counterexample in Section II-C of `arXiv:2505.15318v1`.

## Main declarations

* `Papers.arxiv_2505_15318.isKernelMatrix_hadamard`: Hadamard product
  $K = K_G \odot K_{\mathrm{Hat}}$ of a positive positive-semidefinite guide kernel with unit
  diagonal and a window kernel matrix satisfies `IsKernelMatrix`.
* `Papers.arxiv_2505_15318.pnpIstaStep_eq_affine`, `norm_pnpIstaOp_lt_one_of_hasRNP`,
  `norm_pnpIstaOp_lt_one_of_inpainting`, `norm_pnpIstaOp_lt_one_of_blur`,
  `norm_pnpIstaOp_lt_one_of_superresolution`: affine fixed-point form $x_{k+1} = P x_k + q$ and
  Euclidean contractivity $\|P\|_2 < 1$ (with unique fixed point and global linear convergence)
  for symmetric denoisers across inpainting, deblurring, and superresolution.
* `Papers.arxiv_2505_15318.one_le_norm_pnpIstaOp_one_left_of_mulVec_eq_zero`,
  `one_lt_norm_of_mulVec_one_of_transpose_mulVec_one_ne`,
  `kernelDenoiser_transpose_mulVec_one_eq_one_iff_isSymm`,
  `exists_one_lt_norm_pnpIstaOp_exampleKernelMatrix`: necessity of denoiser irreducibility and
  spectral-norm expansion $\|P\|_2 > 1$ for nonsymmetric kernel denoisers at arbitrarily small
  step sizes $\gamma > 0$.
* `Papers.arxiv_2505_15318.dOpNorm_pnpIstaOp_kernelDenoiser_lt_one_of_inpainting`: contractivity
  $\|P\|_D < 1$ and global linear convergence of unscaled **PnP-ISTA** with kernel denoisers for
  inpainting.
* `Papers.arxiv_2505_15318.edgeSignal`, `edgeKernelMatrix`, `isKernelMatrix_edgeKernelMatrix`,
  `limitDegreeMatrix`, `limitKernelMatrix`, `limitDenoiser`, `tendsto_dOpNorm_edgeKernelMatrix`,
  `dOpNorm_limitDenoiser_uniformBlurMatrix`,
  `exists_one_lt_dOpNorm_edgeKernelMatrix_uniformBlurMatrix`: the $n \ge 3$ uniform-blur
  counterexample proving
  $\lim_{\varepsilon \downarrow 0} \|W_\varepsilon(I - A^\top A)\|_{D_\varepsilon} =
  \frac{1}{n}\sqrt{2n^2 - 4n + 4} > 1$.

## Source correspondence

* `manuscript.tex` windowed kernel `phi` (L283–291), affine **PnP-ISTA** `eq:PnPiter`–`defP`
  (L330–338), `thm:symWcontr` (L339–345), sharpness remarks (L346–351), `Dnorm`–`thm:kernelWcontr`
  (L354–368), deblurring counterexample `D0`, `K0`, `eq:limit` (L370–404).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_15318

open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Windowed Hadamard Kernel Construction (`phi`, L283–291) -/

section WindowedKernel

private noncomputable def mapQuiverPathOfPos {ι : Type*} {A B : Matrix ι ι ℝ}
    (hpos : ∀ i j, 0 < A i j → 0 < B i j) {i j : ι}
    (p : @Quiver.Path ι A.toQuiver i j) : @Quiver.Path ι B.toQuiver i j := by
  induction p with
  | nil => exact @Quiver.Path.nil ι B.toQuiver i
  | @cons b c _ e ih => exact @Quiver.Path.cons ι B.toQuiver i b c ih ⟨hpos b c e.down⟩

private theorem length_mapQuiverPathOfPos {ι : Type*} {A B : Matrix ι ι ℝ}
    (hpos : ∀ i j, 0 < A i j → 0 < B i j) {i j : ι} (p : @Quiver.Path ι A.toQuiver i j) :
    @Quiver.Path.length ι B.toQuiver i j (mapQuiverPathOfPos hpos p) =
      @Quiver.Path.length ι A.toQuiver i j p := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

/-- Entrywise (Hadamard) product $K = K_G \odot K_{\mathrm{Hat}}$ of a strictly positive,
positive-semidefinite guide kernel $K_G$ with unit diagonal and a kernel matrix $K_{\mathrm{Hat}}$
is again a valid kernel matrix (`phi`, L283–291). -/
theorem isKernelMatrix_hadamard {ι : Type*} {K_G K_Hat : Matrix ι ι ℝ}
    (hG_psd : K_G.PosSemidef) (hG_pos : ∀ i j, 0 < K_G i j) (hG_diag : ∀ i, K_G i i = 1)
    (hHat : IsKernelMatrix K_Hat) : IsKernelMatrix (Matrix.hadamard K_G K_Hat) := by
  rw [isKernelMatrix_iff]
  refine ⟨hG_psd.hadamard hHat.posSemidef, ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩, fun i ↦ ?_⟩
  · rw [hadamard_apply]; exact mul_nonneg (hG_pos i j).le (hHat.nonneg i j)
  · obtain ⟨p, hp⟩ := hHat.isIrreducible.connected i j
    have hmul : ∀ a b, 0 < K_Hat a b → 0 < Matrix.hadamard K_G K_Hat a b := fun a b hab ↦ by
      rw [hadamard_apply]; exact mul_pos (hG_pos a b) hab
    exact ⟨mapQuiverPathOfPos hmul p, by rwa [length_mapQuiverPathOfPos]⟩
  · rw [hadamard_apply, hG_diag i, hHat.diag_eq_one i, mul_one]

end WindowedKernel

/-! ### 2. Affine Fixed-Point Form & Symmetric-Denoiser Contractivity (`thm:symWcontr`) -/

section AffineFormAndGradStep

private theorem dotProduct_self_eq_norm_toLp_sq {α : Type*} [Fintype α] (v : α → ℝ) :
    v ⬝ᵥ v = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, sq]

/-- The unscaled gradient-step matrix $G = I - \gamma A^\top A$ is symmetric (`defP`, L336). -/
theorem gradStepOp_isSymm {m ι : Type*} [Fintype m] [DecidableEq ι] (A : Matrix m ι ℝ) (γ : ℝ) :
    (gradStepOp A γ).IsSymm := by
  rw [Matrix.IsSymm, gradStepOp_def, transpose_sub, transpose_one, transpose_smul, transpose_mul,
    transpose_transpose]

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]

/-- Single **PnP-ISTA** update written in affine fixed-point form
$T(x) = P x + \gamma W A^\top b$ (`eq:PnPiter`, `defP`, L330–338). -/
theorem pnpIstaStep_eq_affine (W : Matrix ι ι ℝ) (A : Matrix m ι ℝ) (b : m → ℝ) (γ : ℝ)
    (x : ι → ℝ) :
    pnpIstaStep W A b γ x = pnpIstaOp W A γ *ᵥ x + γ • (W *ᵥ (Aᵀ *ᵥ b)) := by
  rw [pnpIstaStep_def, quadLossGrad_def, mulVec_sub, mulVec_sub, mulVec_smul, mulVec_sub,
    smul_sub, sub_sub_eq_add_sub, pnpIstaOp_def, mul_sub, mul_one, mul_smul_comm, sub_mulVec,
    smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, add_sub_right_comm]

/-- Iterate recursion $x_{k+1} = P x_k + \gamma W A^\top b$ of **PnP-ISTA** (`eq:PnPiter`). -/
theorem pnpIstaIter_succ_eq_affine (W : Matrix ι ι ℝ) (A : Matrix m ι ℝ) (b : m → ℝ) (γ : ℝ)
    (x₀ : ι → ℝ) (k : ℕ) :
    pnpIstaIter W A b γ x₀ (k + 1) =
      pnpIstaOp W A γ *ᵥ pnpIstaIter W A b γ x₀ k + γ • (W *ᵥ (Aᵀ *ᵥ b)) := by
  rw [pnpIstaIter_succ, pnpIstaStep_eq_affine]

/-- Equivalence between fixed points of `pnpIstaStep` and solutions of $P x + q = x$ (`L338`). -/
theorem pnpIstaStep_eq_self_iff_affine (W : Matrix ι ι ℝ) (A : Matrix m ι ℝ) (b : m → ℝ)
    (γ : ℝ) (x : ι → ℝ) :
    pnpIstaStep W A b γ x = x ↔ pnpIstaOp W A γ *ᵥ x + γ • (W *ᵥ (Aᵀ *ᵥ b)) = x := by
  rw [pnpIstaStep_eq_affine]

/-- For $\gamma \neq 0$, the fixed-point subspace of $I - \gamma A^\top A$ coincides with
$\mathcal{N}(A)$ (`L346–349`). -/
theorem gradStepOp_mulVec_eq_self_iff {A : Matrix m ι ℝ} {γ : ℝ} (hγ : γ ≠ 0) (x : ι → ℝ) :
    gradStepOp A γ *ᵥ x = x ↔ A *ᵥ x = 0 := by
  rw [gradStepOp_def, sub_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec]
  refine ⟨fun hx ↦ ?_, fun hAx ↦ by rw [hAx, mulVec_zero, smul_zero, sub_zero]⟩
  have hsmul : γ • (Aᵀ *ᵥ (A *ᵥ x)) = 0 := by
    ext i; have hi := congr_fun hx i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply] at hi ⊢; linarith
  have hAT : Aᵀ *ᵥ (A *ᵥ x) = 0 := (smul_eq_zero.mp hsmul).resolve_left hγ
  have hdot : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = 0 := by
    calc
      (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = (x ᵥ* Aᵀ) ⬝ᵥ (A *ᵥ x) := by rw [vecMul_transpose]
      _ = x ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ x)) := (dotProduct_mulVec x Aᵀ (A *ᵥ x)).symm
      _ = 0 := by rw [hAT, dotProduct_zero]
  rw [dotProduct_self_eq_norm_toLp_sq, sq_eq_zero_iff, norm_eq_zero] at hdot
  exact congr_arg WithLp.ofLp hdot

/-- When $\|A\|_2 \le 1$ and $\gamma \in (0, 2)$, every real eigenvalue of $I - \gamma A^\top A$
lies in $(-1, 1]$ (`thm:symWcontr`, L339–347). -/
theorem spectrum_gradStepOp_subset_Ioc {A : Matrix m ι ℝ} {γ : ℝ} (hA : ‖A‖ ≤ 1)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) : spectrum ℝ (gradStepOp A γ) ⊆ Set.Ioc (-1) 1 := by
  intro μ hμ
  rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv_eq : gradStepOp A γ *ᵥ v = μ • v := by simpa using hv.apply_eq_smul
  have hv_pos : 0 < ‖WithLp.toLp 2 v‖ :=
    norm_pos_iff.mpr fun h0 ↦ hv.2 (congr_arg WithLp.ofLp h0)
  have hrel : γ • (Aᵀ *ᵥ (A *ᵥ v)) = (1 - μ) • v := by
    rw [gradStepOp_def, sub_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec] at hv_eq
    ext i; have hi := congr_fun hv_eq i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith
  have hquad : γ * ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 = (1 - μ) * ‖WithLp.toLp 2 v‖ ^ 2 := by
    have hd := congr_arg (fun w ↦ v ⬝ᵥ w) hrel
    simp only [dotProduct_smul, smul_eq_mul] at hd
    rwa [dotProduct_mulVec, vecMul_transpose, dotProduct_self_eq_norm_toLp_sq,
      dotProduct_self_eq_norm_toLp_sq] at hd
  have hAv_le : ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ ‖WithLp.toLp 2 v‖ :=
    (A.l2_opNorm_mulVec (WithLp.toLp 2 v)).trans
      ((mul_le_mul_of_nonneg_right hA hv_pos.le).trans_eq (one_mul _))
  have hAv_sq_le : ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 ≤ ‖WithLp.toLp 2 v‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hv_pos.le).mpr hAv_le
  have hv_sq_pos : 0 < ‖WithLp.toLp 2 v‖ ^ 2 := sq_pos_of_pos hv_pos
  exact ⟨by nlinarith [hγ.1, hγ.2, sq_nonneg ‖WithLp.toLp 2 (A *ᵥ v)‖],
    by nlinarith [hγ.1, sq_nonneg ‖WithLp.toLp 2 (A *ᵥ v)‖]⟩

end AffineFormAndGradStep

section SymmetricDenoiserContraction

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]

/-- Euclidean contractivity $\|P\|_2 < 1$ of **PnP-ISTA** for any symmetric denoiser $W$,
nonexpansive forward operator $\|A\|_2 \le 1$, step size $\gamma \in (0, 2)$, and pair $(A, W)$
satisfying `HasRNP` (`thm:symWcontr`, L339–347). -/
theorem norm_pnpIstaOp_lt_one_of_hasRNP {W : Matrix ι ι ℝ} {A : Matrix m ι ℝ} {γ : ℝ}
    (hW : IsSymmetricDenoiser W) (hA_norm : ‖A‖ ≤ 1) (hRNP : HasRNP A W)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) : ‖pnpIstaOp W A γ‖ < 1 := by
  rw [pnpIstaOp_def, ← gradStepOp_def]
  have hW_spec : spectrum ℝ W ⊆ Set.Ioc (-1) 1 := fun μ hμ ↦
    ⟨by linarith [(spectrum_symmetricDenoiser_subset_Icc hW hμ).1],
      (spectrum_symmetricDenoiser_subset_Icc hW hμ).2⟩
  exact l2_opNorm_mul_lt_one_of_disjoint_fixedPoints hW.isSymm (gradStepOp_isSymm A γ)
    hW_spec (spectrum_gradStepOp_subset_Ioc hA_norm hγ) fun x hWx hGx ↦
      (hasRNP_iff.mp hRNP) x ((gradStepOp_mulVec_eq_self_iff hγ.1.ne' x).mp hGx) hWx

private theorem existsUnique_pnpIstaStep_of_norm_lt_one {W : Matrix ι ι ℝ} {A : Matrix m ι ℝ}
    (b : m → ℝ) {γ : ℝ} (hP : ‖pnpIstaOp W A γ‖ < 1) :
    ∃! x_star : ι → ℝ, pnpIstaStep W A b γ x_star = x_star := by
  simpa only [pnpIstaStep_eq_self_iff_affine] using
    existsUnique_fixedPoint_of_l2_opNorm_lt_one (γ • (W *ᵥ (Aᵀ *ᵥ b))) hP

private theorem tendsto_pnpIstaIter_of_norm_lt_one {W : Matrix ι ι ℝ} {A : Matrix m ι ℝ}
    {b : m → ℝ} {γ : ℝ} (x₀ : ι → ℝ) {x_star : ι → ℝ} (hP : ‖pnpIstaOp W A γ‖ < 1)
    (hstar : pnpIstaStep W A b γ x_star = x_star) :
    Filter.Tendsto (pnpIstaIter W A b γ x₀) Filter.atTop (nhds x_star) :=
  tendsto_affine_iter_of_l2_opNorm_lt_one (pnpIstaIter_succ_eq_affine W A b γ x₀)
    ((pnpIstaStep_eq_self_iff_affine W A b γ x_star).mp hstar) hP

/-- Euclidean contractivity $\|P\|_2 < 1$ for inpainting with a symmetric denoiser and
$\gamma \in (0, 2)$ (`thm:symWcontr`, L339–342). -/
theorem norm_pnpIstaOp_lt_one_of_inpainting {W A : Matrix ι ι ℝ} {γ : ℝ}
    (hW : IsSymmetricDenoiser W) (hA : IsInpaintingMatrix A) (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    ‖pnpIstaOp W A γ‖ < 1 :=
  norm_pnpIstaOp_lt_one_of_hasRNP hW (norm_inpainting_le_one hA)
    (hasRNP_inpainting_of_isSymmetricDenoiser hA hW) hγ

/-- Unique **PnP-ISTA** fixed point for inpainting with a symmetric denoiser (`L344–345`). -/
theorem existsUnique_pnpIstaStep_fixedPoint_of_inpainting {W A : Matrix ι ι ℝ} (b : ι → ℝ)
    {γ : ℝ} (hW : IsSymmetricDenoiser W) (hA : IsInpaintingMatrix A)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) : ∃! x_star : ι → ℝ, pnpIstaStep W A b γ x_star = x_star :=
  existsUnique_pnpIstaStep_of_norm_lt_one b (norm_pnpIstaOp_lt_one_of_inpainting hW hA hγ)

/-- Global iterate convergence of **PnP-ISTA** for inpainting with a symmetric denoiser
(`thm:symWcontr`, L344–345). -/
theorem tendsto_pnpIstaIter_of_inpainting {W A : Matrix ι ι ℝ} {b : ι → ℝ} {γ : ℝ} (x₀ : ι → ℝ)
    {x_star : ι → ℝ} (hW : IsSymmetricDenoiser W) (hA : IsInpaintingMatrix A)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) (hstar : pnpIstaStep W A b γ x_star = x_star) :
    Filter.Tendsto (pnpIstaIter W A b γ x₀) Filter.atTop (nhds x_star) :=
  tendsto_pnpIstaIter_of_norm_lt_one x₀ (norm_pnpIstaOp_lt_one_of_inpainting hW hA hγ) hstar

/-- Euclidean $\ell_2$ linear convergence of **PnP-ISTA** for inpainting with a symmetric denoiser
(`thm:symWcontr`, L344–345). -/
theorem convergesLinearlyInNorm_pnpIstaIter_of_inpainting {W A : Matrix ι ι ℝ} (b : ι → ℝ)
    {γ : ℝ} (x₀ : ι → ℝ) (hW : IsSymmetricDenoiser W) (hA : IsInpaintingMatrix A)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    ConvergesLinearlyInNorm (fun v ↦ ‖WithLp.toLp 2 v‖) (pnpIstaIter W A b γ x₀) :=
  convergesLinearlyInNorm_of_l2_opNorm_lt_one (pnpIstaIter_succ_eq_affine W A b γ x₀)
    (norm_pnpIstaOp_lt_one_of_inpainting hW hA hγ)

/-- Global linear convergence `ConvergesLinearly` of **PnP-ISTA** for inpainting with a symmetric
denoiser (`thm:symWcontr`, L344–345). -/
theorem convergesLinearly_pnpIstaIter_of_inpainting {W A : Matrix ι ι ℝ} (b : ι → ℝ) {γ : ℝ}
    (x₀ : ι → ℝ) (hW : IsSymmetricDenoiser W) (hA : IsInpaintingMatrix A)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) : ConvergesLinearly (pnpIstaIter W A b γ x₀) :=
  convergesLinearly_of_l2_opNorm_lt_one (pnpIstaIter_succ_eq_affine W A b γ x₀)
    (norm_pnpIstaOp_lt_one_of_inpainting hW hA hγ)

/-- Euclidean contractivity $\|P\|_2 < 1$ for deblurring on a nonempty domain with a symmetric
denoiser and $\gamma \in (0, 2)$ (`thm:symWcontr`, L339–342). -/
theorem norm_pnpIstaOp_lt_one_of_blur [Nonempty ι] {W B : Matrix ι ι ℝ} {γ : ℝ}
    (hW : IsSymmetricDenoiser W) (hB : IsBlurMatrix B) (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    ‖pnpIstaOp W B γ‖ < 1 :=
  norm_pnpIstaOp_lt_one_of_hasRNP hW (norm_blur_le_one hB)
    (hasRNP_blur_of_isSymmetricDenoiser hB hW) hγ

/-- Unique **PnP-ISTA** fixed point for deblurring with a symmetric denoiser (`L344–345`). -/
theorem existsUnique_pnpIstaStep_fixedPoint_of_blur [Nonempty ι] {W B : Matrix ι ι ℝ} (b : ι → ℝ)
    {γ : ℝ} (hW : IsSymmetricDenoiser W) (hB : IsBlurMatrix B) (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    ∃! x_star : ι → ℝ, pnpIstaStep W B b γ x_star = x_star :=
  existsUnique_pnpIstaStep_of_norm_lt_one b (norm_pnpIstaOp_lt_one_of_blur hW hB hγ)

/-- Global iterate convergence of **PnP-ISTA** for deblurring with a symmetric denoiser
(`thm:symWcontr`, L344–345). -/
theorem tendsto_pnpIstaIter_of_blur [Nonempty ι] {W B : Matrix ι ι ℝ} {b : ι → ℝ} {γ : ℝ}
    (x₀ : ι → ℝ) {x_star : ι → ℝ} (hW : IsSymmetricDenoiser W) (hB : IsBlurMatrix B)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) (hstar : pnpIstaStep W B b γ x_star = x_star) :
    Filter.Tendsto (pnpIstaIter W B b γ x₀) Filter.atTop (nhds x_star) :=
  tendsto_pnpIstaIter_of_norm_lt_one x₀ (norm_pnpIstaOp_lt_one_of_blur hW hB hγ) hstar

/-- Euclidean $\ell_2$ linear convergence of **PnP-ISTA** for deblurring with a symmetric denoiser
(`thm:symWcontr`, L344–345). -/
theorem convergesLinearlyInNorm_pnpIstaIter_of_blur [Nonempty ι] {W B : Matrix ι ι ℝ}
    (b : ι → ℝ) {γ : ℝ} (x₀ : ι → ℝ) (hW : IsSymmetricDenoiser W) (hB : IsBlurMatrix B)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    ConvergesLinearlyInNorm (fun v ↦ ‖WithLp.toLp 2 v‖) (pnpIstaIter W B b γ x₀) :=
  convergesLinearlyInNorm_of_l2_opNorm_lt_one (pnpIstaIter_succ_eq_affine W B b γ x₀)
    (norm_pnpIstaOp_lt_one_of_blur hW hB hγ)

/-- Global linear convergence `ConvergesLinearly` of **PnP-ISTA** for deblurring with a symmetric
denoiser (`thm:symWcontr`, L344–345). -/
theorem convergesLinearly_pnpIstaIter_of_blur [Nonempty ι] {W B : Matrix ι ι ℝ} (b : ι → ℝ)
    {γ : ℝ} (x₀ : ι → ℝ) (hW : IsSymmetricDenoiser W) (hB : IsBlurMatrix B)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) : ConvergesLinearly (pnpIstaIter W B b γ x₀) :=
  convergesLinearly_of_l2_opNorm_lt_one (pnpIstaIter_succ_eq_affine W B b γ x₀)
    (norm_pnpIstaOp_lt_one_of_blur hW hB hγ)

/-- Euclidean contractivity $\|P\|_2 < 1$ for superresolution with a symmetric denoiser and
$\gamma \in (0, 2)$ (`thm:symWcontr`, L339–342). -/
theorem norm_pnpIstaOp_lt_one_of_superresolution {W : Matrix ι ι ℝ} {A : Matrix m ι ℝ} {γ : ℝ}
    (hW : IsSymmetricDenoiser W) (hA : IsSuperresolutionMatrix A)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) : ‖pnpIstaOp W A γ‖ < 1 :=
  norm_pnpIstaOp_lt_one_of_hasRNP hW (norm_superresolution_le_one hA)
    (hasRNP_superresolution_of_isSymmetricDenoiser hA hW) hγ

/-- Unique **PnP-ISTA** fixed point for superresolution with a symmetric denoiser (`L344–345`). -/
theorem existsUnique_pnpIstaStep_fixedPoint_of_superresolution {W : Matrix ι ι ℝ}
    {A : Matrix m ι ℝ} (b : m → ℝ) {γ : ℝ} (hW : IsSymmetricDenoiser W)
    (hA : IsSuperresolutionMatrix A) (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    ∃! x_star : ι → ℝ, pnpIstaStep W A b γ x_star = x_star :=
  existsUnique_pnpIstaStep_of_norm_lt_one b (norm_pnpIstaOp_lt_one_of_superresolution hW hA hγ)

/-- Global iterate convergence of **PnP-ISTA** for superresolution with a symmetric denoiser
(`thm:symWcontr`, L344–345). -/
theorem tendsto_pnpIstaIter_of_superresolution {W : Matrix ι ι ℝ} {A : Matrix m ι ℝ} {b : m → ℝ}
    {γ : ℝ} (x₀ : ι → ℝ) {x_star : ι → ℝ} (hW : IsSymmetricDenoiser W)
    (hA : IsSuperresolutionMatrix A) (hγ : γ ∈ Set.Ioo (0 : ℝ) 2)
    (hstar : pnpIstaStep W A b γ x_star = x_star) :
    Filter.Tendsto (pnpIstaIter W A b γ x₀) Filter.atTop (nhds x_star) :=
  tendsto_pnpIstaIter_of_norm_lt_one x₀
    (norm_pnpIstaOp_lt_one_of_superresolution hW hA hγ) hstar

/-- Euclidean $\ell_2$ linear convergence of **PnP-ISTA** for superresolution with a symmetric
denoiser (`thm:symWcontr`, L344–345). -/
theorem convergesLinearlyInNorm_pnpIstaIter_of_superresolution {W : Matrix ι ι ℝ}
    {A : Matrix m ι ℝ} (b : m → ℝ) {γ : ℝ} (x₀ : ι → ℝ) (hW : IsSymmetricDenoiser W)
    (hA : IsSuperresolutionMatrix A) (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    ConvergesLinearlyInNorm (fun v ↦ ‖WithLp.toLp 2 v‖) (pnpIstaIter W A b γ x₀) :=
  convergesLinearlyInNorm_of_l2_opNorm_lt_one (pnpIstaIter_succ_eq_affine W A b γ x₀)
    (norm_pnpIstaOp_lt_one_of_superresolution hW hA hγ)

/-- Global linear convergence `ConvergesLinearly` of **PnP-ISTA** for superresolution with a
symmetric denoiser (`thm:symWcontr`, L344–345). -/
theorem convergesLinearly_pnpIstaIter_of_superresolution {W : Matrix ι ι ℝ} {A : Matrix m ι ℝ}
    (b : m → ℝ) {γ : ℝ} (x₀ : ι → ℝ) (hW : IsSymmetricDenoiser W)
    (hA : IsSuperresolutionMatrix A) (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    ConvergesLinearly (pnpIstaIter W A b γ x₀) :=
  convergesLinearly_of_l2_opNorm_lt_one (pnpIstaIter_succ_eq_affine W A b γ x₀)
    (norm_pnpIstaOp_lt_one_of_superresolution hW hA hγ)

end SymmetricDenoiserContraction

/-! ### 3. Sharpness Remarks: Irreducibility & Non-Doubly-Stochastic Instability (L346–351) -/

section SharpnessRemarks

private theorem eq_of_quiverPath_one {ι : Type*} [DecidableEq ι] {i j : ι}
    (p : @Quiver.Path ι (1 : Matrix ι ι ℝ).toQuiver i j) : i = j := by
  induction p with
  | nil => rfl
  | @cons b c _ e ih =>
    have hbc : b = c := by
      by_contra hne
      have h0 : (0 : ℝ) < (1 : Matrix ι ι ℝ) b c := e.down
      rw [Matrix.one_apply_ne hne] at h0; exact lt_irrefl 0 h0
    exact ih.trans hbc

/-- On a domain with at least two pixels, $W = I$ is not irreducible (`L348`). -/
theorem not_isIrreducible_one {ι : Type*} [Nontrivial ι] [DecidableEq ι] :
    ¬ (1 : Matrix ι ι ℝ).IsIrreducible := by
  intro hirr
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  obtain ⟨p, _⟩ := hirr.connected i j
  exact hij (eq_of_quiverPath_one p)

/-- With $W = I$, the **PnP-ISTA** operator reduces to $P = I - \gamma A^\top A$ (`L348`). -/
theorem pnpIstaOp_one_left {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]
    (A : Matrix m ι ℝ) (γ : ℝ) : pnpIstaOp (1 : Matrix ι ι ℝ) A γ = gradStepOp A γ := by
  rw [pnpIstaOp_def, gradStepOp_def, one_mul]

/-- When $W = I$, every $u \in \mathcal{N}(A)$ is fixed by $P = W(I - \gamma A^\top A)$
(`L348–349`). -/
theorem pnpIstaOp_one_left_mulVec_of_mulVec_eq_zero {m ι : Type*} [Fintype m] [Fintype ι]
    [DecidableEq ι] {A : Matrix m ι ℝ} (γ : ℝ) {u : ι → ℝ} (hu : A *ᵥ u = 0) :
    pnpIstaOp (1 : Matrix ι ι ℝ) A γ *ᵥ u = u := by
  rw [pnpIstaOp_one_left, gradStepOp_def, sub_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec,
    hu, mulVec_zero, smul_zero, sub_zero]

/-- Whenever $A$ has a nonzero null vector $u$, $\|I - \gamma A^\top A\|_2 \ge 1$ (`L346`). -/
theorem one_le_norm_gradStepOp_of_mulVec_eq_zero {m ι : Type*} [Fintype m] [Fintype ι]
    [DecidableEq ι] {A : Matrix m ι ℝ} (γ : ℝ) {u : ι → ℝ} (hu_ne : u ≠ 0) (hu : A *ᵥ u = 0) :
    1 ≤ ‖gradStepOp A γ‖ := by
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 u
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun h0 ↦ hu_ne (congr_arg WithLp.ofLp h0)
  have hle := (gradStepOp A γ).l2_opNorm_mulVec v
  have hfix : gradStepOp A γ *ᵥ u = u := by
    rw [← pnpIstaOp_one_left]; exact pnpIstaOp_one_left_mulVec_of_mulVec_eq_zero γ hu
  have hv_eq : (EuclideanSpace.equiv ι ℝ).symm (gradStepOp A γ *ᵥ v.ofLp) = v := by
    ext i; simpa [v] using congr_fun hfix i
  rw [hv_eq] at hle
  exact le_of_mul_le_mul_right (by simpa using hle) hv_pos

/-- Irreducibility necessity: if $W = I$ and $A$ has a nonzero null vector $u$, then
$\|P\|_2 \ge 1$, so $P$ is not contractive (`L348–349`). -/
theorem one_le_norm_pnpIstaOp_one_left_of_mulVec_eq_zero {m ι : Type*} [Fintype m] [Fintype ι]
    [DecidableEq ι] {A : Matrix m ι ℝ} (γ : ℝ) {u : ι → ℝ} (hu_ne : u ≠ 0) (hu : A *ᵥ u = 0) :
    1 ≤ ‖pnpIstaOp (1 : Matrix ι ι ℝ) A γ‖ := by
  rw [pnpIstaOp_one_left]; exact one_le_norm_gradStepOp_of_mulVec_eq_zero γ hu_ne hu

/-- Any row-stochastic matrix $W \mathbf{e} = \mathbf{e}$ on a nonempty finite index set that is
not column-stochastic ($W^\top \mathbf{e} \neq \mathbf{e}$) satisfies $\|W\|_2 > 1$ (`L350`). -/
theorem one_lt_norm_of_mulVec_one_of_transpose_mulVec_one_ne {ι : Type*} [Fintype ι]
    [Nonempty ι] [DecidableEq ι] {W : Matrix ι ι ℝ} (hrow : W *ᵥ 1 = 1) (hcol : Wᵀ *ᵥ 1 ≠ 1) :
    1 < ‖W‖ := by
  let c : ι → ℝ := Wᵀ *ᵥ 1
  have hsum_c : ∑ i : ι, c i = (Fintype.card ι : ℝ) := by
    calc
      ∑ i : ι, c i = ∑ i : ι, ∑ j : ι, W j i := by simp [c, mulVec, dotProduct]
      _ = ∑ j : ι, ∑ i : ι, W j i := Finset.sum_comm
      _ = ∑ j : ι, (W *ᵥ 1) j := by simp [mulVec, dotProduct]
      _ = (Fintype.card ι : ℝ) := by simp [hrow]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, c i₀ ≠ 1 := by
    by_contra hall; push Not at hall; exact hcol (funext hall)
  have hpos_diff : 0 < ∑ i : ι, (c i - 1) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀))
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (c i - 1)) (Finset.mem_univ i₀))
  have hexpand : ∑ i : ι, (c i - 1) ^ 2 = (∑ i : ι, c i ^ 2) - (Fintype.card ι : ℝ) := by
    have hsq : ∀ i : ι, (c i - 1) ^ 2 = c i ^ 2 - 2 * c i + 1 := fun _ ↦ by ring
    simp only [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_c,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; ring
  let e : EuclideanSpace ℝ ι := WithLp.toLp 2 1
  let ce : EuclideanSpace ℝ ι := WithLp.toLp 2 c
  have he_sq : ‖e‖ ^ 2 = (Fintype.card ι : ℝ) := by rw [EuclideanSpace.norm_sq_eq]; simp [e]
  have hce_sq : ‖ce‖ ^ 2 = ∑ i : ι, c i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [ce, Real.norm_eq_abs, sq_abs]
  have hnorm_WT : ‖Wᵀ‖ = ‖W‖ := by
    rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  have hle : ‖ce‖ ≤ ‖W‖ * ‖e‖ := by simpa [ce, e, hnorm_WT] using Wᵀ.l2_opNorm_mulVec e
  have hsq_le : ∑ i : ι, c i ^ 2 ≤ ‖W‖ ^ 2 * (Fintype.card ι : ℝ) := by
    have h1 := (sq_le_sq₀ (norm_nonneg ce) (mul_nonneg (norm_nonneg W) (norm_nonneg e))).mpr hle
    rwa [hce_sq, mul_pow, he_sq] at h1
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hW_sq : 1 < ‖W‖ ^ 2 := by nlinarith
  nlinarith [norm_nonneg W]

/-- A kernel denoiser $W = D^{-1} K$ is column-stochastic ($W^\top \mathbf{e} = \mathbf{e}$) if
and only if $W$ is symmetric (`L313`, `L350`). -/
theorem kernelDenoiser_transpose_mulVec_one_eq_one_iff_isSymm {ι : Type*} [Fintype ι]
    [DecidableEq ι] {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K) :
    (kernelDenoiser K)ᵀ *ᵥ 1 = 1 ↔ (kernelDenoiser K).IsSymm := by
  refine ⟨fun hcol ↦ ?_, fun hsym ↦ by rw [hsym.eq]; exact kernelDenoiser_mulVec_one hK⟩
  let u : ι → ℝ := fun i ↦ (degreeVec K i)⁻¹
  have hu_fix : kernelDenoiser K *ᵥ u = u := by
    ext i
    rw [kernelDenoiser_mulVec_apply hK, ← degreeVec_apply]
    have hnum : ∑ j : ι, K i j * u j = ((kernelDenoiser K)ᵀ *ᵥ 1) i := by
      simp only [mulVec, dotProduct, transpose_apply, Pi.one_apply, mul_one,
        kernelDenoiser_apply hK, u]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsym_ij : K i j = K j i := by simpa using congr_fun (congr_fun hK.isSymm.eq j) i
      rw [hsym_ij, div_eq_mul_inv]
    have hcol_i : ((kernelDenoiser K)ᵀ *ᵥ 1) i = 1 := congr_fun hcol i
    rw [hnum, hcol_i, one_div]
  obtain ⟨c, hc⟩ := (kernelDenoiser_mulVec_eq_self_iff hK u).mp hu_fix
  have hu_const : ∀ i : ι, (degreeVec K i)⁻¹ = c := fun i ↦ by simpa [u] using congr_fun hc i
  rw [Matrix.IsSymm.ext_iff]
  intro i j
  have hsym_ij : K j i = K i j := congr_fun (congr_fun hK.isSymm.eq i) j
  simp only [kernelDenoiser_apply hK, div_eq_mul_inv, hu_const, hsym_ij]

/-- Full-measurement operator $A = I$ on a nonempty domain is an inpainting matrix (`L350`). -/
theorem isInpaintingMatrix_one {ι : Type*} [Nonempty ι] [DecidableEq ι] :
    IsInpaintingMatrix (1 : Matrix ι ι ℝ) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [isInpaintingMatrix_iff]
  exact ⟨⟨fun _ ↦ 1, diagonal_one.symm, fun _ ↦ Or.inr rfl⟩, i₀, Matrix.one_apply_eq i₀⟩

/-- Under full measurements $A = I$, $P = (1 - \gamma) W$ (`L350`). -/
theorem pnpIstaOp_one_right {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) (γ : ℝ) :
    pnpIstaOp W (1 : Matrix ι ι ℝ) γ = (1 - γ) • W := by
  have h1 : (1 : Matrix ι ι ℝ) - γ • (1 : Matrix ι ι ℝ) = (1 - γ) • (1 : Matrix ι ι ℝ) := by
    rw [sub_smul, one_smul]
  rw [pnpIstaOp_def, transpose_one, one_mul, h1, mul_smul_comm, mul_one]

/-- Under full measurements $A = I$, $\|P\|_2 = |1 - \gamma| \, \|W\|_2$ (`L350`). -/
theorem norm_pnpIstaOp_one_right {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ)
    (γ : ℝ) : ‖pnpIstaOp W (1 : Matrix ι ι ℝ) γ‖ = |1 - γ| * ‖W‖ := by
  rw [pnpIstaOp_one_right, norm_smul, Real.norm_eq_abs]

/-- If $\|W\|_2 > 1$ and $\gamma \in (0, 1 - \|W\|_2^{-1})$, then $\|P\|_2 > 1$ for $A = I$
(`L350`). -/
theorem one_lt_norm_pnpIstaOp_one_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : 1 < ‖W‖) {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (1 - ‖W‖⁻¹)) :
    1 < ‖pnpIstaOp W (1 : Matrix ι ι ℝ) γ‖ := by
  have hW_pos : 0 < ‖W‖ := zero_lt_one.trans hW
  have h1γ_gt : ‖W‖⁻¹ < 1 - γ := by linarith [hγ.2]
  rw [norm_pnpIstaOp_one_right, abs_of_pos ((inv_pos.mpr hW_pos).trans h1γ_gt)]
  exact (inv_mul_cancel₀ hW_pos.ne').symm.trans_lt (mul_lt_mul_of_pos_right h1γ_gt hW_pos)

/-- The `Fin 3` kernel denoiser `kernelDenoiser exampleKernelMatrix` is not column-stochastic
(`L350`). -/
theorem transpose_kernelDenoiser_exampleKernelMatrix_mulVec_one_ne :
    (kernelDenoiser exampleKernelMatrix)ᵀ *ᵥ 1 ≠ 1 :=
  mt (kernelDenoiser_transpose_mulVec_one_eq_one_iff_isSymm exampleKernelMatrix_isKernelMatrix).mp
    not_isSymm_kernelDenoiser_exampleKernelMatrix

/-- Concrete kernel denoiser failing Euclidean nonexpansiveness:
$\|\mathrm{kernelDenoiser}(\mathrm{exampleKernelMatrix})\|_2 > 1$ (`L316`, `L350`). -/
theorem one_lt_norm_kernelDenoiser_exampleKernelMatrix :
    1 < ‖kernelDenoiser exampleKernelMatrix‖ :=
  one_lt_norm_of_mulVec_one_of_transpose_mulVec_one_ne
    (kernelDenoiser_mulVec_one exampleKernelMatrix_isKernelMatrix)
    transpose_kernelDenoiser_exampleKernelMatrix_mulVec_one_ne

/-- For every $\varepsilon > 0$, there exists $\gamma \in (0, \varepsilon)$ such that the kernel
denoiser $W = \mathrm{kernelDenoiser}(\mathrm{exampleKernelMatrix})$ and $A = I$ satisfy
$\|P\|_2 > 1$ (`L350`). -/
theorem exists_one_lt_norm_pnpIstaOp_exampleKernelMatrix {ε : ℝ} (hε : 0 < ε) :
    ∃ γ ∈ Set.Ioo 0 ε,
      1 < ‖pnpIstaOp (kernelDenoiser exampleKernelMatrix) (1 : Matrix (Fin 3) (Fin 3) ℝ) γ‖ := by
  have hW : 1 < ‖kernelDenoiser exampleKernelMatrix‖ :=
    one_lt_norm_kernelDenoiser_exampleKernelMatrix
  have hbd_pos : 0 < min ε (1 - ‖kernelDenoiser exampleKernelMatrix‖⁻¹) :=
    lt_min hε (sub_pos.mpr (inv_lt_one_of_one_lt₀ hW))
  exact ⟨min ε (1 - ‖kernelDenoiser exampleKernelMatrix‖⁻¹) / 2,
    ⟨half_pos hbd_pos, (half_lt_self hbd_pos).trans_le (min_le_left _ _)⟩,
    one_lt_norm_pnpIstaOp_one_right hW
      ⟨half_pos hbd_pos, (half_lt_self hbd_pos).trans_le (min_le_right _ _)⟩⟩

end SharpnessRemarks

/-! ### 4. Unscaled Kernel-Denoiser Contractivity in $\|\cdot\|_{\mathbf{D}}$ for Inpainting -/

section InpaintingKernelContraction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For any kernel matrix $K$, inpainting operator $A$, and $\gamma \in (0, 2)$, the unscaled
**PnP-ISTA** operator satisfies $\|P\|_D < 1$ (`thm:kernelWcontr`, L364–368). -/
theorem dOpNorm_pnpIstaOp_kernelDenoiser_lt_one_of_inpainting {K A : Matrix ι ι ℝ} {γ : ℝ}
    (hK : IsKernelMatrix K) (hA : IsInpaintingMatrix A) (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    dOpNorm (degreeMatrix K) (pnpIstaOp (kernelDenoiser K) A γ) < 1 := by
  rw [pnpIstaOp_def, ← gradStepOp_def]
  have hDM : (degreeMatrix K * kernelDenoiser K).IsSymm := by
    rw [degreeMatrix_mul_kernelDenoiser hK]; exact hK.isSymm
  have hDN : (degreeMatrix K * gradStepOp A γ).IsSymm := by
    rw [degreeMatrix_def, gradStepOp_eq_diagonal_of_inpainting hA γ, diagonal_mul_diagonal]
    exact isSymm_diagonal _
  have hW_spec : spectrum ℝ (kernelDenoiser K) ⊆ Set.Ioc (-1) 1 := fun μ hμ ↦
    ⟨by linarith [(spectrum_kernelDenoiser_subset_Icc hK hμ).1],
      (spectrum_kernelDenoiser_subset_Icc hK hμ).2⟩
  exact dOpNorm_mul_lt_one_of_disjoint_fixedPoints (degreeMatrix_posDef hK) hDM hDN hW_spec
    (spectrum_gradStepOp_subset_Ioc (norm_inpainting_le_one hA) hγ) fun x hWx hGx ↦
      (hasRNP_iff.mp (hasRNP_inpainting_of_isKernelMatrix hA hK)) x
        ((gradStepOp_mulVec_eq_self_iff hγ.1.ne' x).mp hGx) hWx

/-- Unique fixed point of unscaled **PnP-ISTA** with a kernel denoiser for inpainting (`L368`). -/
theorem existsUnique_pnpIstaStep_kernelDenoiser_of_inpainting {K A : Matrix ι ι ℝ} (b : ι → ℝ)
    {γ : ℝ} (hK : IsKernelMatrix K) (hA : IsInpaintingMatrix A) (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    ∃! x_star : ι → ℝ, pnpIstaStep (kernelDenoiser K) A b γ x_star = x_star := by
  simpa only [pnpIstaStep_eq_self_iff_affine] using
    existsUnique_fixedPoint_of_dOpNorm_lt_one (degreeMatrix_posDef hK)
      (γ • (kernelDenoiser K *ᵥ (Aᵀ *ᵥ b)))
      (dOpNorm_pnpIstaOp_kernelDenoiser_lt_one_of_inpainting hK hA hγ)

/-- Global convergence of unscaled **PnP-ISTA** iterates with a kernel denoiser for inpainting
(`thm:kernelWcontr`, L368). -/
theorem tendsto_pnpIstaIter_kernelDenoiser_of_inpainting {K A : Matrix ι ι ℝ} {b : ι → ℝ}
    {γ : ℝ} (x₀ : ι → ℝ) {x_star : ι → ℝ} (hK : IsKernelMatrix K) (hA : IsInpaintingMatrix A)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 2)
    (hstar : pnpIstaStep (kernelDenoiser K) A b γ x_star = x_star) :
    Filter.Tendsto (pnpIstaIter (kernelDenoiser K) A b γ x₀) Filter.atTop (nhds x_star) :=
  tendsto_affine_iter_of_dOpNorm_lt_one (degreeMatrix_posDef hK)
    (pnpIstaIter_succ_eq_affine (kernelDenoiser K) A b γ x₀)
    ((pnpIstaStep_eq_self_iff_affine (kernelDenoiser K) A b γ x_star).mp hstar)
    (dOpNorm_pnpIstaOp_kernelDenoiser_lt_one_of_inpainting hK hA hγ)

/-- Global linear convergence in $\|\cdot\|_D$ of unscaled **PnP-ISTA** with a kernel denoiser for
inpainting (`thm:kernelWcontr`, L368). -/
theorem convergesLinearlyInNorm_pnpIstaIter_kernelDenoiser_of_inpainting {K A : Matrix ι ι ℝ}
    (b : ι → ℝ) {γ : ℝ} (x₀ : ι → ℝ) (hK : IsKernelMatrix K) (hA : IsInpaintingMatrix A)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    ConvergesLinearlyInNorm (dNorm (degreeMatrix K))
      (pnpIstaIter (kernelDenoiser K) A b γ x₀) :=
  convergesLinearlyInNorm_of_dOpNorm_lt_one (degreeMatrix_posDef hK)
    (pnpIstaIter_succ_eq_affine (kernelDenoiser K) A b γ x₀)
    (dOpNorm_pnpIstaOp_kernelDenoiser_lt_one_of_inpainting hK hA hγ)

/-- Global linear convergence `ConvergesLinearly` of unscaled **PnP-ISTA** with a kernel denoiser
for inpainting (`thm:kernelWcontr`, L368). -/
theorem convergesLinearly_pnpIstaIter_kernelDenoiser_of_inpainting {K A : Matrix ι ι ℝ}
    (b : ι → ℝ) {γ : ℝ} (x₀ : ι → ℝ) (hK : IsKernelMatrix K) (hA : IsInpaintingMatrix A)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    ConvergesLinearly (pnpIstaIter (kernelDenoiser K) A b γ x₀) :=
  convergesLinearly_of_dOpNorm_lt_one (degreeMatrix_posDef hK)
    (pnpIstaIter_succ_eq_affine (kernelDenoiser K) A b γ x₀)
    (dOpNorm_pnpIstaOp_kernelDenoiser_lt_one_of_inpainting hK hA hγ)

end InpaintingKernelContraction

/-! ### 5. Edge-Signal Uniform-Blur Counterexample (`D0`, `K0`, `eq:limit`, L370–404) -/

section DeblurringCounterexample

/-- Edge-like guide signal $x_1 = \cdots = x_{n-1} = 0$, $x_n = 1$ on `Fin n` (`L372`). -/
def edgeSignal (n : ℕ) : Fin n → ℝ := fun i ↦ if i.val + 1 = n then 1 else 0

theorem edgeSignal_def (n : ℕ) :
    edgeSignal n = fun i ↦ if i.val + 1 = n then 1 else 0 := by rfl

@[simp]
theorem edgeSignal_apply (n : ℕ) (i : Fin n) :
    edgeSignal n i = if i.val + 1 = n then 1 else 0 := by rfl

/-- Gaussian edge kernel matrix $(K_\varepsilon)_{ij} = \exp(-(x_i - x_j)^2 / \varepsilon^2)$
(`L374`). -/
noncomputable def edgeKernelMatrix (n : ℕ) (ε : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Real.exp (- ((edgeSignal n i - edgeSignal n j) ^ 2 / ε ^ 2))

theorem edgeKernelMatrix_def (n : ℕ) (ε : ℝ) :
    edgeKernelMatrix n ε =
      Matrix.of fun i j ↦ Real.exp (- ((edgeSignal n i - edgeSignal n j) ^ 2 / ε ^ 2)) := by rfl

@[simp]
theorem edgeKernelMatrix_apply (n : ℕ) (ε : ℝ) (i j : Fin n) :
    edgeKernelMatrix n ε i j =
      Real.exp (- ((edgeSignal n i - edgeSignal n j) ^ 2 / ε ^ 2)) := by rfl

private theorem edgeKernelMatrix_apply_cases (n : ℕ) (ε : ℝ) (i j : Fin n) :
    edgeKernelMatrix n ε i j =
      if (i.val + 1 = n) ↔ (j.val + 1 = n) then 1 else Real.exp (- (1 / ε ^ 2)) := by
  rw [edgeKernelMatrix_apply, edgeSignal_apply, edgeSignal_apply]
  by_cases hi : i.val + 1 = n <;> by_cases hj : j.val + 1 = n <;> simp [hi, hj]

/-- For every $\varepsilon > 0$ and $n \in \mathbb{N}$, the Gaussian edge matrix $K_\varepsilon$
satisfies `IsKernelMatrix` (`L376`). -/
theorem isKernelMatrix_edgeKernelMatrix {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    IsKernelMatrix (edgeKernelMatrix n ε) := by
  rw [isKernelMatrix_iff]
  refine ⟨posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v ↦ ?_⟩,
    ⟨fun _ _ ↦ (Real.exp_pos _).le, fun i j ↦ ?_⟩, fun i ↦ by simp [edgeKernelMatrix_apply]⟩
  · ext i j; simp only [conjTranspose_apply, star_trivial, edgeKernelMatrix_apply]; congr 2; ring
  · let r : ℝ := Real.exp (- (1 / ε ^ 2))
    let a : Fin n → ℝ := fun i ↦ if i.val + 1 = n then 0 else v i
    let b : Fin n → ℝ := fun i ↦ if i.val + 1 = n then v i else 0
    let S : ℝ := ∑ i : Fin n, a i
    let T : ℝ := ∑ i : Fin n, b i
    have hpt : ∀ i j : Fin n, v i * (edgeKernelMatrix n ε i j * v j) =
        a i * a j + r * (a i * b j + b i * a j) + b i * b j := fun i j ↦ by
      rw [edgeKernelMatrix_apply_cases]; dsimp only [a, b, r]
      by_cases hi : i.val + 1 = n <;> by_cases hj : j.val + 1 = n <;> simp [hi, hj] <;> ring
    have hquad : star v ⬝ᵥ (edgeKernelMatrix n ε *ᵥ v) =
        (S + r * T) ^ 2 + (1 - r ^ 2) * T ^ 2 := by
      simp only [dotProduct, mulVec, star_trivial, Finset.mul_sum]
      calc
        ∑ i : Fin n, ∑ j : Fin n, v i * (edgeKernelMatrix n ε i j * v j)
            = ∑ i : Fin n, ∑ j : Fin n,
                (a i * a j + r * (a i * b j + b i * a j) + b i * b j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpt i j
        _ = (S + r * T) ^ 2 + (1 - r ^ 2) * T ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, S, T]; ring
    have hr_nn : 0 ≤ r := Real.exp_nonneg _
    have hr_le : r ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith
    rw [hquad]; positivity
  · have hpos : 0 < edgeKernelMatrix n ε i j := Real.exp_pos _
    exact ⟨@Quiver.Hom.toPath (Fin n) (edgeKernelMatrix n ε).toQuiver i j ⟨hpos⟩,
      by simp [@Quiver.Path.length_toPath (Fin n) (edgeKernelMatrix n ε).toQuiver i j]⟩

/-- Limiting degree vector $(n - 1, \ldots, n - 1, 1)$ (`D0`, L381–382). -/
def limitDegreeVec (n : ℕ) : Fin n → ℝ :=
  fun i ↦ if i.val + 1 = n then 1 else ((n - 1 : ℕ) : ℝ)

theorem limitDegreeVec_def (n : ℕ) :
    limitDegreeVec n = fun i ↦ if i.val + 1 = n then 1 else ((n - 1 : ℕ) : ℝ) := by rfl

@[simp]
theorem limitDegreeVec_apply (n : ℕ) (i : Fin n) :
    limitDegreeVec n i = if i.val + 1 = n then 1 else ((n - 1 : ℕ) : ℝ) := by rfl

/-- Every coordinate of `limitDegreeVec n` on `Fin n` is strictly positive (`D0`, L381). -/
theorem limitDegreeVec_pos (n : ℕ) (i : Fin n) : 0 < limitDegreeVec n i := by
  rw [limitDegreeVec_apply]
  by_cases hi : i.val + 1 = n
  · simp [hi]
  · have hlt : 0 < n - 1 := by have := i.isLt; omega
    simp [hi, hlt]

/-- Limiting diagonal degree matrix $D_0 = \mathrm{diag}(n - 1, \ldots, n - 1, 1)$ (`D0`, L381). -/
def limitDegreeMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := diagonal (limitDegreeVec n)

theorem limitDegreeMatrix_def (n : ℕ) :
    limitDegreeMatrix n = diagonal (limitDegreeVec n) := by rfl

/-- The limiting degree matrix $D_0$ is symmetric positive definite (`D0`, L381). -/
theorem limitDegreeMatrix_posDef (n : ℕ) : (limitDegreeMatrix n).PosDef := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  exact posDef_diagonal_iff.mpr (limitDegreeVec_pos n)

/-- Limiting block-diagonal kernel matrix $K_0 = \mathrm{diag}(H_{n-1}, 1)$ (`K0`, L387–393). -/
def limitKernelMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if (i.val + 1 = n) ↔ (j.val + 1 = n) then 1 else 0

theorem limitKernelMatrix_def (n : ℕ) :
    limitKernelMatrix n =
      Matrix.of fun i j ↦ if (i.val + 1 = n) ↔ (j.val + 1 = n) then 1 else 0 := by rfl

@[simp]
theorem limitKernelMatrix_apply (n : ℕ) (i j : Fin n) :
    limitKernelMatrix n i j = if (i.val + 1 = n) ↔ (j.val + 1 = n) then 1 else 0 := by rfl

/-- Limiting denoiser $W_0 = D_0^{-1} K_0$ (`L393`). -/
noncomputable def limitDenoiser (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (limitDegreeMatrix n)⁻¹ * limitKernelMatrix n

theorem limitDenoiser_def (n : ℕ) :
    limitDenoiser n = (limitDegreeMatrix n)⁻¹ * limitKernelMatrix n := by rfl

private theorem val_add_one_eq_iff_eq_last {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    j.val + 1 = n ↔ j = ⟨n - 1, by omega⟩ :=
  ⟨fun hj ↦ Fin.ext (by dsimp; omega), fun hj ↦ by subst hj; dsimp; omega⟩

private theorem sum_ite_val_add_one_eq {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℝ) :
    (∑ j : Fin n, if j.val + 1 = n then f j else 0) = f ⟨n - 1, by omega⟩ := by
  have hcongr : ∀ j : Fin n, (if j.val + 1 = n then f j else 0) =
      if j = ⟨n - 1, by omega⟩ then f j else 0 := fun j ↦
    if_congr (val_add_one_eq_iff_eq_last hn j) rfl rfl
  simp [hcongr]

private theorem sum_ite_val_add_one_ne_const {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    (∑ j : Fin n, if j.val + 1 = n then 0 else c) = ((n - 1 : ℕ) : ℝ) * c := by
  have hsplit : (∑ j : Fin n, if j.val + 1 = n then c else 0) +
      (∑ j : Fin n, if j.val + 1 = n then 0 else c) = (n : ℝ) * c := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ j : Fin n, (if j.val + 1 = n then c else 0) +
        (if j.val + 1 = n then 0 else c) = c := fun j ↦ by split_ifs <;> ring
    simp [hpt]
  rw [sum_ite_val_add_one_eq hn (fun _ ↦ c)] at hsplit
  rw [Nat.cast_sub hn, Nat.cast_one]; linarith

private theorem degreeVec_limitKernelMatrix (n : ℕ) :
    degreeVec (limitKernelMatrix n) = limitDegreeVec n := by
  ext i
  have hn : 1 ≤ n := by have := i.isLt; omega
  rw [degreeVec_apply, limitDegreeVec_apply]
  by_cases hi : i.val + 1 = n
  · simp only [limitKernelMatrix_apply, hi, true_iff]
    exact sum_ite_val_add_one_eq hn (fun _ ↦ 1)
  · simp only [limitKernelMatrix_apply, hi, false_iff]
    have hcongr : ∀ j : Fin n, (if ¬j.val + 1 = n then (1 : ℝ) else 0) =
        if j.val + 1 = n then 0 else 1 := fun j ↦ by split_ifs <;> rfl
    simpa [hcongr] using sum_ite_val_add_one_ne_const hn 1

private theorem tendsto_exp_neg_one_div_sq :
    Filter.Tendsto (fun ε : ℝ ↦ Real.exp (- (1 / ε ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  refine Real.tendsto_exp_atBot.comp (Filter.tendsto_atBot.mpr fun B ↦ ?_)
  let M : ℝ := max 1 (-B)
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left 1 (-B))
  have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
  refine ⟨(Real.sqrt M)⁻¹, inv_pos.mpr hsqrt_pos, fun ε ⟨hball, hε_pos⟩ ↦ ?_⟩
  have hε_pos' : 0 < ε := hε_pos
  have hε_lt : ε < (Real.sqrt M)⁻¹ := by
    simpa [Real.dist_eq, abs_of_pos hε_pos'] using Metric.mem_ball.mp hball
  have hmul_lt : ε * Real.sqrt M < 1 :=
    (mul_lt_mul_of_pos_right hε_lt hsqrt_pos).trans_eq (inv_mul_cancel₀ hsqrt_pos.ne')
  have hsq_lt : ε ^ 2 * M < 1 := by
    rw [← Real.sq_sqrt hM_pos.le, ← mul_pow]
    exact (sq_lt_sq.mpr (by rwa [abs_of_pos (mul_pos hε_pos' hsqrt_pos), abs_one])).trans_eq
      (one_pow 2)
  have hdiv : M < 1 / ε ^ 2 := (lt_div_iff₀ (sq_pos_of_pos hε_pos')).mpr (by linarith)
  have hB : -M ≤ B := neg_le.mp (le_max_right 1 (-B))
  change - (1 / ε ^ 2) ≤ B; linarith

/-- Right-hand limit $\lim_{\varepsilon \downarrow 0} K_\varepsilon = K_0$ (`K0`, L387). -/
theorem tendsto_edgeKernelMatrix (n : ℕ) :
    Filter.Tendsto (edgeKernelMatrix n) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (limitKernelMatrix n)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simp only [edgeKernelMatrix_apply_cases, limitKernelMatrix_apply]
  split_ifs
  · exact tendsto_const_nhds
  · exact tendsto_exp_neg_one_div_sq

private theorem tendsto_degreeVec_edgeKernelMatrix (n : ℕ) :
    Filter.Tendsto (fun ε ↦ degreeVec (edgeKernelMatrix n ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (limitDegreeVec n)) := by
  rw [← degreeVec_limitKernelMatrix]
  simp_rw [degreeVec_def]
  exact ((continuous_id.matrix_mulVec continuous_const).tendsto _).comp
    (tendsto_edgeKernelMatrix n)

/-- Right-hand limit $\lim_{\varepsilon \downarrow 0} D_\varepsilon = D_0$ (`D0`, L381). -/
theorem tendsto_degreeMatrix_edgeKernelMatrix (n : ℕ) :
    Filter.Tendsto (fun ε ↦ degreeMatrix (edgeKernelMatrix n ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (limitDegreeMatrix n)) := by
  simp_rw [degreeMatrix_def, limitDegreeMatrix_def]
  exact (continuous_id.matrix_diagonal.tendsto _).comp (tendsto_degreeVec_edgeKernelMatrix n)

private theorem inv_diagonal_eq {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0) :
    (diagonal d)⁻¹ = diagonal fun i ↦ (d i)⁻¹ := by
  refine inv_eq_right_inv ?_
  rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i; exact mul_inv_cancel₀ (hd i)

private theorem degreeVec_edgeKernelMatrix_pos (n : ℕ) (ε : ℝ) (i : Fin n) :
    0 < degreeVec (edgeKernelMatrix n ε) i := by
  rw [degreeVec_apply]
  have hii : (1 : ℝ) = edgeKernelMatrix n ε i i := by simp [edgeKernelMatrix_apply]
  exact lt_of_lt_of_le one_pos (hii.trans_le (Finset.single_le_sum
    (f := fun j ↦ edgeKernelMatrix n ε i j)
    (fun j _ ↦ by rw [edgeKernelMatrix_apply]; exact (Real.exp_pos _).le) (Finset.mem_univ i)))

/-- Right-hand limit $\lim_{\varepsilon \downarrow 0} W_\varepsilon = W_0$ (`L393`). -/
theorem tendsto_kernelDenoiser_edgeKernelMatrix (n : ℕ) :
    Filter.Tendsto (fun ε ↦ kernelDenoiser (edgeKernelMatrix n ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (limitDenoiser n)) := by
  simp_rw [kernelDenoiser_def, limitDenoiser_def]
  have hinv_vec : Filter.Tendsto (fun ε i ↦ (degreeVec (edgeKernelMatrix n ε) i)⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds fun i ↦ (limitDegreeVec n i)⁻¹) :=
    tendsto_pi_nhds.mpr fun i ↦
      ((tendsto_pi_nhds.mp (tendsto_degreeVec_edgeKernelMatrix n) i).inv₀
        (limitDegreeVec_pos n i).ne')
  have hinv : Filter.Tendsto (fun ε ↦ (degreeMatrix (edgeKernelMatrix n ε))⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (limitDegreeMatrix n)⁻¹) := by
    have heq : ∀ ε, (degreeMatrix (edgeKernelMatrix n ε))⁻¹ =
        diagonal fun i ↦ (degreeVec (edgeKernelMatrix n ε) i)⁻¹ := fun ε ↦ by
      rw [degreeMatrix_def, inv_diagonal_eq (fun i ↦ (degreeVec_edgeKernelMatrix_pos n ε i).ne')]
    have hlim : (limitDegreeMatrix n)⁻¹ = diagonal fun i ↦ (limitDegreeVec n i)⁻¹ := by
      rw [limitDegreeMatrix_def, inv_diagonal_eq (fun i ↦ (limitDegreeVec_pos n i).ne')]
    simp_rw [heq, hlim]
    exact (continuous_id.matrix_diagonal.tendsto _).comp hinv_vec
  exact hinv.mul (tendsto_edgeKernelMatrix n)

/-- Continuity of the weighted operator norm as $\varepsilon \downarrow 0$:
$\lim_{\varepsilon \downarrow 0} \|W_\varepsilon (I - A^\top A)\|_{D_\varepsilon} =
\|W_0 (I - A^\top A)\|_{D_0}$ for $A = \frac{1}{n}\mathbf{e}\mathbf{e}^\top$ and $\gamma = 1$
(`eq:limit`, L396–397). -/
theorem tendsto_dOpNorm_edgeKernelMatrix (n : ℕ) :
    Filter.Tendsto
      (fun ε ↦ dOpNorm (degreeMatrix (edgeKernelMatrix n ε))
        (pnpIstaOp (kernelDenoiser (edgeKernelMatrix n ε)) (uniformBlurMatrix (Fin n)) 1))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (dOpNorm (limitDegreeMatrix n)
        (pnpIstaOp (limitDenoiser n) (uniformBlurMatrix (Fin n)) 1))) := by
  have heq : ∀ ε, dOpNorm (degreeMatrix (edgeKernelMatrix n ε))
      (pnpIstaOp (kernelDenoiser (edgeKernelMatrix n ε)) (uniformBlurMatrix (Fin n)) 1) =
      ‖diagonal (fun i ↦ Real.sqrt (degreeVec (edgeKernelMatrix n ε) i)) *
        pnpIstaOp (kernelDenoiser (edgeKernelMatrix n ε)) (uniformBlurMatrix (Fin n)) 1 *
        diagonal (fun i ↦ (Real.sqrt (degreeVec (edgeKernelMatrix n ε) i))⁻¹)‖ := fun ε ↦ by
    rw [degreeMatrix_def, dOpNorm_diagonal_eq_l2_opNorm (degreeVec_edgeKernelMatrix_pos n ε)]
  have hlim_eq : dOpNorm (limitDegreeMatrix n)
      (pnpIstaOp (limitDenoiser n) (uniformBlurMatrix (Fin n)) 1) =
      ‖diagonal (fun i ↦ Real.sqrt (limitDegreeVec n i)) *
        pnpIstaOp (limitDenoiser n) (uniformBlurMatrix (Fin n)) 1 *
        diagonal (fun i ↦ (Real.sqrt (limitDegreeVec n i))⁻¹)‖ := by
    rw [limitDegreeMatrix_def, dOpNorm_diagonal_eq_l2_opNorm (limitDegreeVec_pos n)]
  simp_rw [heq, hlim_eq, pnpIstaOp_def]
  have hsqrt_v : Filter.Tendsto (fun ε i ↦ Real.sqrt (degreeVec (edgeKernelMatrix n ε) i))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds fun i ↦ Real.sqrt (limitDegreeVec n i)) :=
    tendsto_pi_nhds.mpr fun i ↦ Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mp (tendsto_degreeVec_edgeKernelMatrix n) i)
  have hinv_v : Filter.Tendsto (fun ε i ↦ (Real.sqrt (degreeVec (edgeKernelMatrix n ε) i))⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds fun i ↦ (Real.sqrt (limitDegreeVec n i))⁻¹) :=
    tendsto_pi_nhds.mpr fun i ↦
      (tendsto_pi_nhds.mp hsqrt_v i).inv₀ (Real.sqrt_pos.mpr (limitDegreeVec_pos n i)).ne'
  have hG : Filter.Tendsto
      (fun _ : ℝ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) -
        (1 : ℝ) • ((uniformBlurMatrix (Fin n))ᵀ * uniformBlurMatrix (Fin n)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 : Matrix (Fin n) (Fin n) ℝ) -
        (1 : ℝ) • ((uniformBlurMatrix (Fin n))ᵀ * uniformBlurMatrix (Fin n)))) :=
    tendsto_const_nhds
  have hP := (tendsto_kernelDenoiser_edgeKernelMatrix n).mul hG
  exact ((((continuous_id.matrix_diagonal.tendsto _).comp hsqrt_v).mul hP).mul
    ((continuous_id.matrix_diagonal.tendsto _).comp hinv_v)).norm

private theorem l2_opNorm_eq_of_rankOne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {a b : ι → ℝ} (hM : ∀ z : ι → ℝ, M *ᵥ z = (b ⬝ᵥ z) • a) :
    ‖M‖ = ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖ := by
  let ae : EuclideanSpace ℝ ι := WithLp.toLp 2 a
  let be : EuclideanSpace ℝ ι := WithLp.toLp 2 b
  let T := toEuclideanCLM (𝕜 := ℝ) (n := ι) M
  have hinner : ∀ x : EuclideanSpace ℝ ι, b ⬝ᵥ x.ofLp = ⟪be, x⟫ := fun x ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, be]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hT_apply : ∀ x : EuclideanSpace ℝ ι, T x = ⟪be, x⟫ • ae := fun x ↦ by
    ext i; rw [ofLp_toEuclideanCLM, hM x.ofLp, hinner x]; simp [ae]
  rw [← l2_opNorm_toEuclideanCLM]
  refine le_antisymm ?_ ?_
  · refine T.opNorm_le_bound (mul_nonneg (norm_nonneg ae) (norm_nonneg be)) fun x ↦ ?_
    rw [hT_apply, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm be x) (norm_nonneg ae)).trans_eq
      (by ring)
  · by_cases hbe : be = 0
    · change ‖ae‖ * ‖be‖ ≤ ‖T‖
      rw [hbe, norm_zero, mul_zero]
      exact norm_nonneg T
    · have hbe_pos : 0 < ‖be‖ := norm_pos_iff.mpr hbe
      have hbound := T.le_opNorm be
      rw [hT_apply, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg ‖be‖)] at hbound
      exact le_of_mul_le_mul_right (by linarith) hbe_pos

/-- Exact closed-form value $\|W_0 (I - A^\top A)\|_{D_0} = \frac{1}{n}\sqrt{2n^2 - 4n + 4}$
for $n \ge 2$, uniform blur $A = \frac{1}{n}\mathbf{e}\mathbf{e}^\top$, and $\gamma = 1$
(`L401`). -/
theorem dOpNorm_limitDenoiser_uniformBlurMatrix {n : ℕ} (hn : 2 ≤ n) :
    dOpNorm (limitDegreeMatrix n) (pnpIstaOp (limitDenoiser n) (uniformBlurMatrix (Fin n)) 1) =
      (1 / (n : ℝ)) * Real.sqrt (2 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 4) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let s : ℝ := Real.sqrt ((n - 1 : ℕ) : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hn1_pos
  let u₁ : Fin n → ℝ := fun i ↦ if i.val + 1 = n then 0 else s⁻¹
  let u₂ : Fin n → ℝ := fun i ↦ if i.val + 1 = n then 1 else 0
  let M₀ : Matrix (Fin n) (Fin n) ℝ :=
    diagonal (fun i ↦ Real.sqrt (limitDegreeVec n i)) *
      pnpIstaOp (limitDenoiser n) (uniformBlurMatrix (Fin n)) 1 *
      diagonal (fun i ↦ (Real.sqrt (limitDegreeVec n i))⁻¹)
  rw [limitDegreeMatrix_def, dOpNorm_diagonal_eq_l2_opNorm (limitDegreeVec_pos n)]
  change ‖M₀‖ = _
  have hM₀_mulVec : ∀ z : Fin n → ℝ,
      M₀ *ᵥ z = (((1 / (n : ℝ)) • (u₁ - ((n - 1 : ℕ) : ℝ) • u₂)) ⬝ᵥ z) • (u₁ - u₂) := by
    intro z
    let y : Fin n → ℝ := diagonal (fun j ↦ (Real.sqrt (limitDegreeVec n j))⁻¹) *ᵥ z
    have hy_sum_ne : (∑ j : Fin n, if j.val + 1 = n then 0 else y j) = u₁ ⬝ᵥ z := by
      simp only [dotProduct, u₁, y, mulVec_diagonal, limitDegreeVec_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j.val + 1 = n <;> simp [hj, s]
    have hy_sum_eq : (∑ j : Fin n, if j.val + 1 = n then y j else 0) = u₂ ⬝ᵥ z := by
      simp only [dotProduct, u₂, y, mulVec_diagonal, limitDegreeVec_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j.val + 1 = n <;> simp [hj]
    have hy_total : ∑ j : Fin n, y j = u₁ ⬝ᵥ z + u₂ ⬝ᵥ z := by
      rw [← hy_sum_ne, ← hy_sum_eq, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    have hgrad_blur : gradStepOp (uniformBlurMatrix (Fin n)) 1 = 1 - uniformBlurMatrix (Fin n) := by
      rw [gradStepOp_def, one_smul, uniformBlurMatrix_transpose, uniformBlurMatrix_mul_self]
    have hW₀_inv : (limitDegreeMatrix n)⁻¹ = diagonal fun i ↦ (limitDegreeVec n i)⁻¹ := by
      rw [limitDegreeMatrix_def, inv_diagonal_eq (fun i ↦ (limitDegreeVec_pos n i).ne')]
    have hblur_y : ∀ k : Fin n,
        ((1 - uniformBlurMatrix (Fin n)) *ᵥ y) k = y k - (u₁ ⬝ᵥ z + u₂ ⬝ᵥ z) / (n : ℝ) := by
      intro k
      rw [sub_mulVec, one_mulVec, Pi.sub_apply, mulVec, dotProduct]
      have hterm : ∑ j : Fin n, uniformBlurMatrix (Fin n) k j * y j =
          (u₁ ⬝ᵥ z + u₂ ⬝ᵥ z) / (n : ℝ) := by
        simp only [uniformBlurMatrix_apply, Fintype.card_fin, inv_mul_eq_div]
        rw [← Finset.sum_div, hy_total]
      rw [hterm]
    ext i
    have hstep : (M₀ *ᵥ z) i = Real.sqrt (limitDegreeVec n i) * ((limitDegreeVec n i)⁻¹ *
        ∑ k : Fin n, limitKernelMatrix n i k *
          (y k - (u₁ ⬝ᵥ z + u₂ ⬝ᵥ z) / (n : ℝ))) := by
      dsimp only [M₀]
      rw [mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
      change (diagonal (fun j ↦ Real.sqrt (limitDegreeVec n j)) *ᵥ
        (pnpIstaOp (limitDenoiser n) (uniformBlurMatrix (Fin n)) 1 *ᵥ y)) i = _
      rw [pnpIstaOp_def, ← gradStepOp_def, hgrad_blur, limitDenoiser_def, hW₀_inv,
        mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal]
      congr 1
      rw [mulVec_diagonal]
      congr 1
      rw [mulVec, dotProduct]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hblur_y k]
    rw [hstep, ← mul_assoc]
    simp only [smul_dotProduct, sub_dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
    by_cases hi : i.val + 1 = n
    · have hu₂z : u₂ ⬝ᵥ z = z ⟨n - 1, by omega⟩ := by
        simpa [dotProduct, u₂] using sum_ite_val_add_one_eq hn1 z
      have hy_last : y ⟨n - 1, by omega⟩ = z ⟨n - 1, by omega⟩ := by
        simp [y, mulVec_diagonal, limitDegreeVec_apply,
          (val_add_one_eq_iff_eq_last hn1 ⟨n - 1, by omega⟩).mpr rfl]
      have hk_sum : ∑ k : Fin n, limitKernelMatrix n i k *
          (y k - (u₁ ⬝ᵥ z + u₂ ⬝ᵥ z) / (n : ℝ)) =
          u₂ ⬝ᵥ z - (u₁ ⬝ᵥ z + u₂ ⬝ᵥ z) / (n : ℝ) := by
        simp only [limitKernelMatrix_apply, hi, true_iff, ite_mul, one_mul, zero_mul]
        rw [sum_ite_val_add_one_eq hn1, hy_last, hu₂z]
      rw [hk_sum, limitDegreeVec_apply]
      simp only [hi, ↓reduceIte, Real.sqrt_one, inv_one, mul_one, u₁, u₂, zero_sub, hn1_cast]
      field_simp [hn_pos.ne']; ring
    · have hk_sum : ∑ k : Fin n, limitKernelMatrix n i k *
          (y k - (u₁ ⬝ᵥ z + u₂ ⬝ᵥ z) / (n : ℝ)) =
          u₁ ⬝ᵥ z - ((n - 1 : ℕ) : ℝ) * ((u₁ ⬝ᵥ z + u₂ ⬝ᵥ z) / (n : ℝ)) := by
        have hcongr : ∀ k : Fin n, limitKernelMatrix n i k *
            (y k - (u₁ ⬝ᵥ z + u₂ ⬝ᵥ z) / (n : ℝ)) =
            (if k.val + 1 = n then 0 else y k) -
              (if k.val + 1 = n then 0 else (u₁ ⬝ᵥ z + u₂ ⬝ᵥ z) / (n : ℝ)) := fun k ↦ by
          rw [limitKernelMatrix_apply]; by_cases hk : k.val + 1 = n <;> simp [hi, hk]
        simp only [hcongr, Finset.sum_sub_distrib, hy_sum_ne, sum_ite_val_add_one_ne_const hn1]
      rw [hk_sum, limitDegreeVec_apply]
      simp only [hi, ↓reduceIte, u₁, u₂, sub_zero]
      have hsc : Real.sqrt ((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ))⁻¹ = s⁻¹ := by
        change s * (((n - 1 : ℕ) : ℝ))⁻¹ = s⁻¹
        have hsq' : ((n - 1 : ℕ) : ℝ) = s * s := by rw [← sq, Real.sq_sqrt hn1_pos.le]
        rw [hsq', mul_inv, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
      rw [hsc, hn1_cast]; field_simp [hn_pos.ne', hs_pos.ne']; ring
  have hnorm_combo : ∀ c : ℝ, ‖WithLp.toLp 2 (u₁ - c • u₂)‖ = Real.sqrt (1 + c ^ 2) := fun c ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (by positivity)]
    have hpt : ∀ i : Fin n, ‖(WithLp.toLp 2 (u₁ - c • u₂)) i‖ ^ 2 =
        (if i.val + 1 = n then c ^ 2 else 0) + (if i.val + 1 = n then 0 else (s ^ 2)⁻¹) := by
      intro i; change ‖u₁ i - c * u₂ i‖ ^ 2 = _
      rw [Real.norm_eq_abs, sq_abs]; by_cases hi : i.val + 1 = n <;> simp [u₁, u₂, hi, inv_pow]
    simp only [hpt, Finset.sum_add_distrib, sum_ite_val_add_one_eq hn1 (fun _ ↦ c ^ 2),
      sum_ite_val_add_one_ne_const hn1 (s ^ 2)⁻¹]
    have hs_inv : ((n - 1 : ℕ) : ℝ) * (s ^ 2)⁻¹ = 1 := by
      rw [Real.sq_sqrt hn1_pos.le, mul_inv_cancel₀ hn1_pos.ne']
    linarith
  rw [l2_opNorm_eq_of_rankOne hM₀_mulVec]
  have ha : ‖WithLp.toLp 2 (u₁ - u₂)‖ = Real.sqrt 2 := by
    simpa [one_smul, one_add_one_eq_two] using hnorm_combo 1
  have hb : ‖WithLp.toLp 2 ((1 / (n : ℝ)) • (u₁ - ((n - 1 : ℕ) : ℝ) • u₂))‖ =
      (1 / (n : ℝ)) * Real.sqrt (1 + ((n : ℝ) - 1) ^ 2) := by
    have h1 : WithLp.toLp 2 ((1 / (n : ℝ)) • (u₁ - ((n - 1 : ℕ) : ℝ) • u₂)) =
        (1 / (n : ℝ)) • WithLp.toLp 2 (u₁ - ((n - 1 : ℕ) : ℝ) • u₂) := rfl
    rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hn_pos), hnorm_combo,
      Nat.cast_sub hn1, Nat.cast_one]
  rw [ha, hb, mul_left_comm, ← Real.sqrt_mul zero_le_two]
  congr 2; ring

/-- For all $n \ge 3$, the limiting $D_0$-operator norm strictly exceeds $1$ (`L403`). -/
theorem one_lt_dOpNorm_limitDenoiser_uniformBlurMatrix {n : ℕ} (hn : 3 ≤ n) :
    1 < dOpNorm (limitDegreeMatrix n)
      (pnpIstaOp (limitDenoiser n) (uniformBlurMatrix (Fin n)) 1) := by
  rw [dOpNorm_limitDenoiser_uniformBlurMatrix (by omega)]
  have hn_ge : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hrad_gt : (n : ℝ) ^ 2 < 2 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 4 := by
    have hdiff : 2 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 4 - (n : ℝ) ^ 2 = ((n : ℝ) - 2) ^ 2 := by ring
    nlinarith [sq_nonneg ((n : ℝ) - 2)]
  have hsqrt_gt : (n : ℝ) < Real.sqrt (2 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 4) :=
    (Real.sqrt_sq hn_pos.le).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg _) hrad_gt)
  calc
    (1 : ℝ) = (1 / (n : ℝ)) * (n : ℝ) := by field_simp [hn_pos.ne']
    _ < (1 / (n : ℝ)) * Real.sqrt (2 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 4) :=
      mul_lt_mul_of_pos_left hsqrt_gt (div_pos one_pos hn_pos)

/-- For every dimension $n \ge 3$, there exists $\varepsilon > 0$ such that the edge kernel matrix
$K_\varepsilon$ and uniform blur $A = \frac{1}{n}\mathbf{e}\mathbf{e}^\top$ satisfy
$\|W_\varepsilon (I - A^\top A)\|_{D_\varepsilon} > 1$ (`L403`). -/
theorem exists_one_lt_dOpNorm_edgeKernelMatrix_uniformBlurMatrix {n : ℕ} (hn : 3 ≤ n) :
    ∃ ε > 0, IsKernelMatrix (edgeKernelMatrix n ε) ∧ IsBlurMatrix (uniformBlurMatrix (Fin n)) ∧
      1 < dOpNorm (degreeMatrix (edgeKernelMatrix n ε))
        (pnpIstaOp (kernelDenoiser (edgeKernelMatrix n ε)) (uniformBlurMatrix (Fin n)) 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set L := dOpNorm (limitDegreeMatrix n)
    (pnpIstaOp (limitDenoiser n) (uniformBlurMatrix (Fin n)) 1)
  have hL : 1 < L := one_lt_dOpNorm_limitDenoiser_uniformBlurMatrix hn
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (tendsto_dOpNorm_edgeKernelMatrix n) ((L - 1) / 2)
      (by linarith)
  have hε_pos : 0 < δ / 2 := half_pos hδ_pos
  refine ⟨δ / 2, hε_pos, isKernelMatrix_edgeKernelMatrix hε_pos,
    isBlurMatrix_uniformBlurMatrix (Fin n), ?_⟩
  have hdist : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact half_lt_self hδ_pos
  have hclose := hδ hε_pos hdist
  rw [Real.dist_eq] at hclose
  linarith [(abs_lt.mp hclose).1]

/-- Unscaled **PnP-ISTA** contractivity in $\|\cdot\|_D$ fails to extend from inpainting to
deblurring in every dimension $n \ge 3$ (`L372`, `L403–404`). -/
theorem exists_blur_counterexample_dOpNorm_pnpIstaOp {n : ℕ} (hn : 3 ≤ n) :
    ∃ (K B : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ),
      IsKernelMatrix K ∧ IsBlurMatrix B ∧ γ ∈ Set.Ioo (0 : ℝ) 2 ∧
        1 < dOpNorm (degreeMatrix K) (pnpIstaOp (kernelDenoiser K) B γ) := by
  obtain ⟨ε, _, hK, hB, hgt⟩ := exists_one_lt_dOpNorm_edgeKernelMatrix_uniformBlurMatrix hn
  exact ⟨edgeKernelMatrix n ε, uniformBlurMatrix (Fin n), 1, hK, hB, by norm_num, hgt⟩

end DeblurringCounterexample

end Papers.arxiv_2505_15318
