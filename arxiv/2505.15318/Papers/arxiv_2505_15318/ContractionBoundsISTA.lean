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

public import Papers.arxiv_2505_15318.KernelDenoiser
public import Papers.arxiv_2505_15318.ForwardOperators
public import Papers.arxiv_2505_15318.SelfAdjointContraction

/-!
# Quantitative Contraction Bounds for PnP-ISTA and Sc-PnP-ISTA

Quantitative upper bounds on the contraction factor of the linear update operators for
**Sc-PnP-ISTA** ($\|\mathbf{P}_s\|_{\mathbf{D}}$) and unscaled **PnP-ISTA**
($\|\mathbf{P}\|_2$) across inpainting, superresolution, and deblurring for `arXiv:2505.15318v1`.

## Main declarations

* `Papers.arxiv_2505_15318.secondEigenvalue_kernelDenoiser_nonneg_of_nonempty`,
  `secondEigenvalue_kernelDenoiser_lt_one_of_nonempty`,
  `abs_le_secondEigenvalue_kernelDenoiser_of_nonempty` (and symmetric denoiser counterparts):
  dimension-uniform bounds on $\lambda_2$ covering both `Nontrivial ι` and `Unique ι`.
* `Papers.arxiv_2505_15318.dInner_degreeMatrix_one_inv_mulVec_transpose_mulVec`,
  `dNorm_degreeMatrix_inv_mulVec_transpose_mulVec_le`, `dNorm_scGradOp_mulVec_one_sq_le`,
  `dNorm_scGradOp_unit_one_sq_le`: bound on $\|\mathbf{G}_s \mathbf{q}_1\|_{\mathbf{D}}^2$
  (`prop:normGe`, `eq:boundGse`).
* `Papers.arxiv_2505_15318.dOpNorm_scPnpIstaOp_sq_le`,
  `dOpNorm_scPnpIstaOp_inpainting_sq_le`, `dOpNorm_scPnpIstaOp_inpainting_rhs_lt_one`,
  `dOpNorm_scPnpIstaOp_superresolution_sq_le`, `dOpNorm_scPnpIstaOp_superresolution_rhs_lt_one`,
  `dOpNorm_scPnpIstaOp_blur_sq_le`, `dOpNorm_scPnpIstaOp_blur_rhs_lt_one`: quantitative
  $\mathbf{D}$-norm contraction bounds and strict $< 1$ guarantees for **Sc-PnP-ISTA**
  (`thm:boundISTA`).
* `Papers.arxiv_2505_15318.norm_pnpIstaOp_blur_sq_le`, `norm_pnpIstaOp_inpainting_sq_le`,
  `norm_pnpIstaOp_superresolution_sq_le`, `one_sub_mul_le_one_sub_inv_norm_mul`: quantitative
  $\ell_2$-norm bounds for unscaled **PnP-ISTA** with symmetric denoisers (`bnd1`, `bnd2`) and
  comparison with the scaled bounds.

## Source correspondence

* `manuscript.tex` Sec. V-A (`sec:boundctr`, L634–713): `prop:normGe` / `eq:boundGse` (L638–661),
  `rmk:normAe` (L663–666), `thm:boundISTA` (L670–688), strict `< 1` remark (L691–695), and
  unscaled **PnP-ISTA** bounds `bnd1`, `bnd2` and comparison remark (L697–712).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_15318

open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 0. Dimension-Uniform `secondEigenvalue` Helpers (`[Nonempty ι]`) -/

section SecondEigenvalueUniform

private theorem eq_one_of_mem_spectrum_of_subsingleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (hsub : Subsingleton ι) {W : Matrix ι ι ℝ} {lam : Fin (Fintype.card ι) → ℝ}
    (hspec : spectrum ℝ W = Set.range lam) (h0 : lam ⟨0, Fintype.card_pos⟩ = 1) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ W) : μ = 1 := by
  have hcard : Fintype.card ι ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
  rw [hspec] at hμ; obtain ⟨k, rfl⟩ := hμ
  have hk : k = ⟨0, Fintype.card_pos⟩ := Fin.ext (by omega); rw [hk, h0]

private theorem secondEigenvalue_eq_zero_of_subsingleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (hsub : Subsingleton ι) {W : Matrix ι ι ℝ} {lam : Fin (Fintype.card ι) → ℝ}
    (hspec : spectrum ℝ W = Set.range lam) (h0 : lam ⟨0, Fintype.card_pos⟩ = 1) :
    secondEigenvalue W = 0 := by
  have hempty : spectrum ℝ W \ {1} = ∅ := by
    ext μ; simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
      not_and, not_not]
    exact eq_one_of_mem_spectrum_of_subsingleton hsub hspec h0
  rw [secondEigenvalue_def, hempty, Real.sSup_empty]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Nonnegativity of `secondEigenvalue (kernelDenoiser K)` on any nonempty finite index set. -/
theorem secondEigenvalue_kernelDenoiser_nonneg_of_nonempty {K : Matrix ι ι ℝ}
    (hK : IsKernelMatrix K) : 0 ≤ secondEigenvalue (kernelDenoiser K) := by
  rcases subsingleton_or_nontrivial ι with hsub | _
  · rw [secondEigenvalue_eq_zero_of_subsingleton hsub (spectrum_kernelDenoiser_eq_range hK)
      (kernelDenoiserEigenvalues_zero hK Fintype.card_pos)]
  · exact secondEigenvalue_kernelDenoiser_nonneg hK

/-- Strict spectral gap `secondEigenvalue (kernelDenoiser K) < 1` on any nonempty index set. -/
theorem secondEigenvalue_kernelDenoiser_lt_one_of_nonempty {K : Matrix ι ι ℝ}
    (hK : IsKernelMatrix K) : secondEigenvalue (kernelDenoiser K) < 1 := by
  rcases subsingleton_or_nontrivial ι with hsub | _
  · rw [secondEigenvalue_eq_zero_of_subsingleton hsub (spectrum_kernelDenoiser_eq_range hK)
      (kernelDenoiserEigenvalues_zero hK Fintype.card_pos)]; exact one_pos
  · exact secondEigenvalue_kernelDenoiser_lt_one hK

/-- Every eigenvalue $\mu \ne 1$ of `kernelDenoiser K` satisfies $|\mu| \le \lambda_2$. -/
theorem abs_le_secondEigenvalue_kernelDenoiser_of_nonempty {K : Matrix ι ι ℝ}
    (hK : IsKernelMatrix K) {μ : ℝ} (hμ : μ ∈ spectrum ℝ (kernelDenoiser K)) (hne : μ ≠ 1) :
    |μ| ≤ secondEigenvalue (kernelDenoiser K) := by
  rcases subsingleton_or_nontrivial ι with hsub | _
  · exact False.elim (hne (eq_one_of_mem_spectrum_of_subsingleton hsub
      (spectrum_kernelDenoiser_eq_range hK) (kernelDenoiserEigenvalues_zero hK Fintype.card_pos)
      hμ))
  · rw [abs_of_nonneg (spectrum_kernelDenoiser_subset_Icc hK hμ).1]
    exact le_secondEigenvalue_kernelDenoiser hK hμ hne

/-- Nonnegativity of `secondEigenvalue W` for a symmetric denoiser on any nonempty index set. -/
theorem secondEigenvalue_symmetricDenoiser_nonneg_of_nonempty {W : Matrix ι ι ℝ}
    (hW : IsSymmetricDenoiser W) : 0 ≤ secondEigenvalue W := by
  rcases subsingleton_or_nontrivial ι with hsub | _
  · rw [secondEigenvalue_eq_zero_of_subsingleton hsub (spectrum_symmetricDenoiser_eq_range hW)
      (symmetricDenoiserEigenvalues_zero hW Fintype.card_pos)]
  · exact secondEigenvalue_symmetricDenoiser_nonneg hW

/-- Strict spectral gap `secondEigenvalue W < 1` for a symmetric denoiser on any nonempty set. -/
theorem secondEigenvalue_symmetricDenoiser_lt_one_of_nonempty {W : Matrix ι ι ℝ}
    (hW : IsSymmetricDenoiser W) : secondEigenvalue W < 1 := by
  rcases subsingleton_or_nontrivial ι with hsub | _
  · rw [secondEigenvalue_eq_zero_of_subsingleton hsub (spectrum_symmetricDenoiser_eq_range hW)
      (symmetricDenoiserEigenvalues_zero hW Fintype.card_pos)]; exact one_pos
  · exact secondEigenvalue_symmetricDenoiser_lt_one hW

/-- Every eigenvalue $\mu \ne 1$ of a symmetric denoiser `W` satisfies $|\mu| \le \lambda_2$. -/
theorem abs_le_secondEigenvalue_symmetricDenoiser_of_nonempty {W : Matrix ι ι ℝ}
    (hW : IsSymmetricDenoiser W) {μ : ℝ} (hμ : μ ∈ spectrum ℝ W) (hne : μ ≠ 1) :
    |μ| ≤ secondEigenvalue W := by
  rcases subsingleton_or_nontrivial ι with hsub | _
  · exact False.elim (hne (eq_one_of_mem_spectrum_of_subsingleton hsub
      (spectrum_symmetricDenoiser_eq_range hW)
      (symmetricDenoiserEigenvalues_zero hW Fintype.card_pos) hμ))
  · rw [abs_of_nonneg (spectrum_symmetricDenoiser_subset_Icc hW hμ).1]
    exact le_secondEigenvalue_symmetricDenoiser hW hμ hne

end SecondEigenvalueUniform

/-! ### 1. Scaled Gradient-Step Vector Bound (`prop:normGe`, `eq:boundGse`, L638–661) -/

section PropNormGe

private theorem l2Norm_toLp_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]

private theorem l2_opNorm_mulVec_toLp {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]
    (M : Matrix m ι ℝ) (v : ι → ℝ) : ‖WithLp.toLp 2 (M *ᵥ v)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 v‖ := by
  simpa using M.l2_opNorm_mulVec (WithLp.toLp 2 v)

private theorem l2_opNorm_transpose_mulVec_toLp {m ι : Type*} [Fintype m] [Fintype ι]
    [DecidableEq ι] (A : Matrix m ι ℝ) (u : m → ℝ) :
    ‖WithLp.toLp 2 (Aᵀ *ᵥ u)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 u‖ := by
  classical
  have hAT : ‖Aᵀ‖ = ‖A‖ := by
    simpa [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose A
  rw [← hAT]; exact l2_opNorm_mulVec_toLp Aᵀ u

private theorem dNorm_one_sub_smul_sq_le {m ι : Type*} [Fintype m] [Fintype ι]
    {D : Matrix ι ι ℝ} (hD : D.PosDef) {A : Matrix m ι ℝ} {w : ι → ℝ}
    (hinner : dInner D 1 w = ‖WithLp.toLp 2 (A *ᵥ 1)‖ ^ 2)
    (hnorm : dNorm D w ≤ ‖WithLp.toLp 2 (A *ᵥ 1)‖) (γ : ℝ) :
    dNorm D ((1 : ι → ℝ) - γ • w) ^ 2 ≤
      dNorm D 1 ^ 2 - γ * (2 - γ) * ‖WithLp.toLp 2 (A *ᵥ 1)‖ ^ 2 := by
  have : Fact D.PosDef := ⟨hD⟩
  have hnorm_eq : dNorm D ((1 : ι → ℝ) - γ • w) = ‖toQuadratic D 1 - γ • toQuadratic D w‖ := by
    rw [← map_smul, ← map_sub, norm_quadraticSpace, ofQuadratic_toQuadratic]
  have hsq : dNorm D ((1 : ι → ℝ) - γ • w) ^ 2 =
      dNorm D 1 ^ 2 - 2 * γ * dInner D 1 w + γ ^ 2 * dNorm D w ^ 2 := by
    rw [hnorm_eq, norm_sub_sq_real]
    simp only [norm_quadraticSpace, ofQuadratic_toQuadratic, inner_quadraticSpace,
      ofQuadratic_smul, dInner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hnorm_sq : dNorm D w ^ 2 ≤ ‖WithLp.toLp 2 (A *ᵥ 1)‖ ^ 2 :=
    (sq_le_sq₀ (dNorm_nonneg _ _) (norm_nonneg _)).mpr hnorm
  rw [hsq, hinner]; nlinarith [sq_nonneg γ]

private theorem dNorm_unit_one_mulVec_sq_le {ι : Type*} [Fintype ι]
    {D M : Matrix ι ι ℝ} (hd_pos : 0 < dNorm D 1) {r : ℝ}
    (hM : dNorm D (M *ᵥ 1) ^ 2 ≤ dNorm D 1 ^ 2 - r) :
    dNorm D (M *ᵥ ((dNorm D 1)⁻¹ • 1)) ^ 2 ≤ 1 - (1 / dNorm D 1 ^ 2) * r := by
  rw [mulVec_smul, dNorm_smul, abs_of_pos (inv_pos.mpr hd_pos), mul_pow]
  have hstep := mul_le_mul_of_nonneg_left hM (sq_nonneg (dNorm D 1)⁻¹)
  have heq : (dNorm D 1)⁻¹ ^ 2 * (dNorm D 1 ^ 2 - r) = 1 - (1 / dNorm D 1 ^ 2) * r := by
    field_simp [hd_pos.ne']
  linarith

private theorem dNorm_degreeMatrix_eq_l2Norm_sqrtDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K) (v : ι → ℝ) :
    dNorm (degreeMatrix K) v =
      ‖WithLp.toLp 2 (diagonal (fun i ↦ Real.sqrt (degreeVec K i)) *ᵥ v)‖ := by
  refine (sq_eq_sq₀ (dNorm_nonneg _ _) (norm_nonneg _)).mp ?_
  rw [degreeMatrix_def, dNorm_diagonal_sq (fun i ↦ (degreeVec_pos hK i).le),
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mulVec_diagonal, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt (degreeVec_pos hK i).le]

private theorem sqrtDiag_mul_inv_degreeMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K) :
    diagonal (fun i ↦ Real.sqrt (degreeVec K i)) * (degreeMatrix K)⁻¹ =
      diagonal (fun i ↦ (Real.sqrt (degreeVec K i))⁻¹) := by
  rw [degreeMatrix_inv hK, diagonal_mul_diagonal]; congr 1; ext i
  have hd_pos := degreeVec_pos hK i
  have hsq_ne := (Real.sqrt_pos.mpr hd_pos).ne'
  rw [Pi.inv_apply]
  calc Real.sqrt (degreeVec K i) * (degreeVec K i)⁻¹
      = Real.sqrt (degreeVec K i) *
          (Real.sqrt (degreeVec K i) * Real.sqrt (degreeVec K i))⁻¹ := by
        rw [Real.mul_self_sqrt hd_pos.le]
    _ = (Real.sqrt (degreeVec K i))⁻¹ := by field_simp [hsq_ne]

/-- Exact inner product identity
$\langle \mathbf{e}, \mathbf{D}^{-1}\mathbf{A}^\top \mathbf{A}\mathbf{e}\rangle_{\mathbf{D}} =
\|\mathbf{A}\mathbf{e}\|_2^2$ (`manuscript.tex`, L656). -/
theorem dInner_degreeMatrix_one_inv_mulVec_transpose_mulVec
    {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K) (A : Matrix m ι ℝ) :
    dInner (degreeMatrix K) 1 ((degreeMatrix K)⁻¹ *ᵥ (Aᵀ *ᵥ (A *ᵥ 1))) =
      ‖WithLp.toLp 2 (A *ᵥ 1)‖ ^ 2 := by
  rw [dInner_def, mulVec_mulVec, mul_nonsing_inv _ (isUnit_degreeMatrix_det hK), one_mulVec,
    dotProduct_mulVec, vecMul_transpose, l2Norm_toLp_sq]

/-- Quadratic norm bound
$\|\mathbf{D}^{-1}\mathbf{A}^\top \mathbf{A}\mathbf{e}\|_{\mathbf{D}} \le
\|\mathbf{A}\mathbf{e}\|_2$ when $\|\mathbf{A}\|_2 \le 1$ (`manuscript.tex`, L658). -/
theorem dNorm_degreeMatrix_inv_mulVec_transpose_mulVec_le
    {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K) {A : Matrix m ι ℝ} (hA : ‖A‖ ≤ 1) :
    dNorm (degreeMatrix K) ((degreeMatrix K)⁻¹ *ᵥ (Aᵀ *ᵥ (A *ᵥ 1))) ≤
      ‖WithLp.toLp 2 (A *ᵥ 1)‖ := by
  let Sinv : Matrix ι ι ℝ := diagonal (fun i ↦ (Real.sqrt (degreeVec K i))⁻¹)
  rw [dNorm_degreeMatrix_eq_l2Norm_sqrtDiag hK, mulVec_mulVec, sqrtDiag_mul_inv_degreeMatrix hK]
  change ‖WithLp.toLp 2 (Sinv *ᵥ (Aᵀ *ᵥ (A *ᵥ 1)))‖ ≤ ‖WithLp.toLp 2 (A *ᵥ 1)‖
  calc ‖WithLp.toLp 2 (Sinv *ᵥ (Aᵀ *ᵥ (A *ᵥ 1)))‖
      ≤ ‖Sinv‖ * ‖WithLp.toLp 2 (Aᵀ *ᵥ (A *ᵥ 1))‖ :=
        l2_opNorm_mulVec_toLp Sinv (Aᵀ *ᵥ (A *ᵥ 1))
    _ ≤ ‖Sinv‖ * (‖A‖ * ‖WithLp.toLp 2 (A *ᵥ 1)‖) :=
        mul_le_mul_of_nonneg_left (l2_opNorm_transpose_mulVec_toLp A (A *ᵥ 1)) (norm_nonneg Sinv)
    _ ≤ 1 * (1 * ‖WithLp.toLp 2 (A *ᵥ 1)‖) :=
        mul_le_mul (norm_inv_sqrt_degreeMatrix_le_one hK)
          (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
          (mul_nonneg (norm_nonneg A) (norm_nonneg _)) zero_le_one
    _ = ‖WithLp.toLp 2 (A *ᵥ 1)‖ := by ring

/-- Pre-normalized gradient-step bound
$\|\mathbf{G}_s \mathbf{e}\|_{\mathbf{D}}^2 \le \|\mathbf{e}\|_{\mathbf{D}}^2 -
\gamma(2 - \gamma)\|\mathbf{A}\mathbf{e}\|_2^2$ when $\|\mathbf{A}\|_2 \le 1$ (`L660`). -/
theorem dNorm_scGradOp_mulVec_one_sq_le
    {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K) {A : Matrix m ι ℝ} (hA : ‖A‖ ≤ 1) (γ : ℝ) :
    dNorm (degreeMatrix K) (scGradOp K A γ *ᵥ 1) ^ 2 ≤
      dNorm (degreeMatrix K) 1 ^ 2 - γ * (2 - γ) * ‖WithLp.toLp 2 (A *ᵥ 1)‖ ^ 2 := by
  rw [scGradOp_def, sub_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  exact dNorm_one_sub_smul_sq_le (degreeMatrix_posDef hK)
    (dInner_degreeMatrix_one_inv_mulVec_transpose_mulVec hK A)
    (dNorm_degreeMatrix_inv_mulVec_transpose_mulVec_le hK hA) γ

/-- **Proposition (`prop:normGe`, `eq:boundGse`)**: for $\gamma \in (0, 2)$,
$\|\mathbf{A}\|_2 \le 1$, and $\mathbf{q}_1 = \mathbf{e} / \|\mathbf{e}\|_{\mathbf{D}}$,
$$\|\mathbf{G}_s \mathbf{q}_1\|_{\mathbf{D}}^2 \le 1 - \frac{1}{\|\mathbf{D}\|_2}
\gamma(2 - \gamma)\left(\frac{1}{n}\|\mathbf{A}\mathbf{e}\|_2^2\right).$$ -/
theorem dNorm_scGradOp_unit_one_sq_le
    {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K) {A : Matrix m ι ℝ} (hA : ‖A‖ ≤ 1)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    dNorm (degreeMatrix K) (scGradOp K A γ *ᵥ ((dNorm (degreeMatrix K) 1)⁻¹ • 1)) ^ 2 ≤
      1 - (1 / ‖degreeMatrix K‖) * (γ * (2 - γ)) *
        ((1 / (Fintype.card ι : ℝ)) * ‖WithLp.toLp 2 (A *ᵥ 1)‖ ^ 2) := by
  have hd_pos := dNorm_degreeMatrix_one_pos hK
  have hD_pos : 0 < ‖degreeMatrix K‖ := lt_of_lt_of_le one_pos (one_le_norm_degreeMatrix hK)
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hbase := dNorm_unit_one_mulVec_sq_le hd_pos (by
    simpa only [mul_assoc] using dNorm_scGradOp_mulVec_one_sq_le hK hA γ)
  have hinv_le : 1 / ((Fintype.card ι : ℝ) * ‖degreeMatrix K‖) ≤ 1 / dNorm (degreeMatrix K) 1 ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hd_pos) (dNorm_degreeMatrix_one_sq_le hK)
  have hcmp := mul_le_mul_of_nonneg_right hinv_le
    (mul_nonneg (mul_nonneg hγ.1.le (sub_nonneg.mpr hγ.2.le))
      (sq_nonneg ‖WithLp.toLp 2 (A *ᵥ 1)‖))
  have heq : 1 - (1 / ((Fintype.card ι : ℝ) * ‖degreeMatrix K‖)) *
      ((γ * (2 - γ)) * ‖WithLp.toLp 2 (A *ᵥ 1)‖ ^ 2) =
      1 - (1 / ‖degreeMatrix K‖) * (γ * (2 - γ)) *
        ((1 / (Fintype.card ι : ℝ)) * ‖WithLp.toLp 2 (A *ᵥ 1)‖ ^ 2) := by
    field_simp [hD_pos.ne', hn_pos.ne']
  linarith [hbase, hcmp, heq]

end PropNormGe

/-! ### 2. Spectral Helpers and Quantitative Bounds for Sc-PnP-ISTA (`thm:boundISTA`) -/

section SpectralHelpers

private theorem spectrum_posSemidef_subset_Icc_of_norm_le_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] {H : Matrix ι ι ℝ} (hH : H.PosSemidef) (hnorm : ‖H‖ ≤ 1) :
    spectrum ℝ H ⊆ Set.Icc 0 1 := by
  intro μ hμ; rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv_eq : H *ᵥ v = μ • v := by simpa using hv.apply_eq_smul
  have hv_norm_pos : 0 < ‖WithLp.toLp 2 v‖ :=
    norm_pos_iff.mpr fun h ↦ hv.2 (congr_arg WithLp.ofLp h)
  have hvv_pos : 0 < v ⬝ᵥ v := by rw [← l2Norm_toLp_sq v]; exact sq_pos_of_pos hv_norm_pos
  have hnonneg : 0 ≤ μ := by
    have hquad : 0 ≤ v ⬝ᵥ (H *ᵥ v) := by simpa using hH.re_dotProduct_nonneg v
    rw [hv_eq, dotProduct_smul, smul_eq_mul] at hquad; nlinarith
  have hle : μ ≤ 1 := by
    have hmul : ‖WithLp.toLp 2 (H *ᵥ v)‖ ≤ ‖H‖ * ‖WithLp.toLp 2 v‖ := l2_opNorm_mulVec_toLp H v
    have hL : ‖WithLp.toLp 2 (H *ᵥ v)‖ = |μ| * ‖WithLp.toLp 2 v‖ := by
      rw [hv_eq, show WithLp.toLp 2 (μ • v) = μ • WithLp.toLp 2 v from rfl, norm_smul,
        Real.norm_eq_abs]
    rw [hL] at hmul
    exact (le_abs_self μ).trans (le_of_mul_le_mul_right
      (hmul.trans (mul_le_mul_of_nonneg_right hnorm hv_norm_pos.le)) hv_norm_pos)
  exact ⟨hnonneg, hle⟩

private theorem spectrum_one_sub_smul_subset_Ioc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : spectrum ℝ H ⊆ Set.Icc 0 1) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    spectrum ℝ (1 - γ • H) ⊆ Set.Ioc (-1) 1 := by
  intro ξ hξ; have hγ_ne : γ ≠ 0 := hγ.1.ne'
  have halg : algebraMap ℝ (Matrix ι ι ℝ) ξ - (1 - γ • H) =
      algebraMap ℝ (Matrix ι ι ℝ) (-γ) * (algebraMap ℝ (Matrix ι ι ℝ) ((1 - ξ) / γ) - H) := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_sub, smul_smul]
    have hmul : (-γ) * ((1 - ξ) / γ) = ξ - 1 := by field_simp [hγ_ne]; ring
    rw [hmul, sub_smul, one_smul, neg_smul]; abel
  have hunit : IsUnit (algebraMap ℝ (Matrix ι ι ℝ) (-γ)) :=
    (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hγ_ne)).map (algebraMap ℝ (Matrix ι ι ℝ))
  have hmem : (1 - ξ) / γ ∈ spectrum ℝ H := by
    rw [spectrum.mem_iff] at hξ ⊢; rw [halg] at hξ; exact fun h ↦ hξ (hunit.mul h)
  obtain ⟨h0, h1⟩ := hH hmem
  have h_le : 0 ≤ 1 - ξ := (div_nonneg_iff.mp h0).elim (fun h ↦ h.1) (fun h ↦ by linarith [hγ.1])
  exact ⟨by linarith [hγ.2, (div_le_one hγ.1).mp h1], by linarith⟩

private theorem one_sub_sq_add_mul_lt_one {β δ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hδ : 0 < δ) :
    β ^ 2 + (1 - β ^ 2) * (1 - δ) < 1 := by
  have hgap : 0 < 1 - β ^ 2 := by nlinarith
  linarith [mul_pos hgap hδ]

private theorem dOpNorm_mul_sq_le_of_unit_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {D M N : Matrix ι ι ℝ} (hD : D.PosDef) (hDM : (D * M).IsSymm) (hDN : (D * N).IsSymm)
    (hN_spec : spectrum ℝ N ⊆ Set.Icc (-1) 1) (hM1 : M *ᵥ 1 = 1)
    (hfix : ∀ v : ι → ℝ, M *ᵥ v = v → ∃ c : ℝ, v = c • 1)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hspec : ∀ μ ∈ spectrum ℝ M, μ ≠ 1 → |μ| ≤ β) :
    dOpNorm D (M * N) ^ 2 ≤ β ^ 2 + (1 - β ^ 2) * dNorm D (N *ᵥ ((dNorm D 1)⁻¹ • 1)) ^ 2 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hd_pos : 0 < dNorm D 1 := dNorm_pos_of_ne_zero hD (fun h ↦ one_ne_zero (congr_fun h i₀))
  let q₁ : ι → ℝ := (dNorm D 1)⁻¹ • (1 : ι → ℝ)
  have hq₁ : dNorm D q₁ = 1 := by
    simp only [q₁, dNorm_smul, abs_of_pos (inv_pos.mpr hd_pos), inv_mul_cancel₀ hd_pos.ne']
  have hMq₁ : M *ᵥ q₁ = (1 : ℝ) • q₁ := by simp only [q₁, mulVec_smul, hM1, one_smul]
  have hsimple : ∀ v : ι → ℝ, M *ᵥ v = (1 : ℝ) • v → ∃ c : ℝ, v = c • q₁ := by
    intro v hv; rw [one_smul] at hv; obtain ⟨c, rfl⟩ := hfix v hv
    refine ⟨c * dNorm D 1, ?_⟩
    simp only [q₁, smul_smul, mul_assoc, mul_inv_cancel₀ hd_pos.ne', mul_one]
  have hMN := dOpNorm_mul_sq_le_of_simple_eigenvalue hD hDM hDN hN_spec hq₁ hMq₁ hsimple hβ₀
    (by simpa using hβ₁) hspec
  linarith

end SpectralHelpers

section ScPnpIstaBounds

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]

private theorem sqrtDiag_mul_invSqrtDiag {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K) :
    diagonal (fun i ↦ Real.sqrt (degreeVec K i)) *
      diagonal (fun i ↦ (Real.sqrt (degreeVec K i))⁻¹) = (1 : Matrix ι ι ℝ) := by
  rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i
  exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (degreeVec_pos hK i)).ne'

private theorem invSqrtDiag_mul_sqrtDiag {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K) :
    diagonal (fun i ↦ (Real.sqrt (degreeVec K i))⁻¹) *
      diagonal (fun i ↦ Real.sqrt (degreeVec K i)) = (1 : Matrix ι ι ℝ) := by
  rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (degreeVec_pos hK i)).ne'

/-- Symmetry of $\mathbf{D} \mathbf{G}_s = \mathbf{D} - \gamma \mathbf{A}^\top \mathbf{A}$. -/
theorem isSymm_degreeMatrix_mul_scGradOp {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K)
    (A : Matrix m ι ℝ) (γ : ℝ) : (degreeMatrix K * scGradOp K A γ).IsSymm := by
  have heq : degreeMatrix K * scGradOp K A γ = degreeMatrix K - γ • (Aᵀ * A) := by
    rw [scGradOp_def, mul_sub, mul_one, mul_smul_comm, ← mul_assoc,
      mul_nonsing_inv _ (isUnit_degreeMatrix_det hK), one_mul]
  rw [heq]
  have hDsym : (degreeMatrix K).IsSymm := by rw [degreeMatrix_def]; exact isSymm_diagonal _
  have hAA : (Aᵀ * A).IsSymm := by rw [Matrix.IsSymm, transpose_mul, transpose_transpose]
  exact hDsym.sub (hAA.smul γ)

/-- Spectral inclusion $\sigma(\mathbf{G}_s) \subseteq (-1, 1]$ when $\|\mathbf{A}\|_2 \le 1$ and
$\gamma \in (0, 2)$ (`eq:sim1`, L550–563). -/
theorem spectrum_scGradOp_subset_Ioc {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K)
    {A : Matrix m ι ℝ} (hA : ‖A‖ ≤ 1) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    spectrum ℝ (scGradOp K A γ) ⊆ Set.Ioc (-1) 1 := by
  classical
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  let S : Matrix ι ι ℝ := diagonal (fun i ↦ Real.sqrt (degreeVec K i))
  let Sinv : Matrix ι ι ℝ := diagonal (fun i ↦ (Real.sqrt (degreeVec K i))⁻¹)
  let H : Matrix ι ι ℝ := Sinv * (Aᵀ * A) * Sinv
  have hSSi : S * Sinv = 1 := sqrtDiag_mul_invSqrtDiag hK
  have hSiS : Sinv * S = 1 := invSqrtDiag_mul_sqrtDiag hK
  have hinv : Sinv * Sinv = (degreeMatrix K)⁻¹ := by
    rw [degreeMatrix_inv hK, diagonal_mul_diagonal]; congr 1; ext i
    rw [Pi.inv_apply, ← mul_inv, Real.mul_self_sqrt (degreeVec_pos hK i).le]
  have hsim : S * scGradOp K A γ * Sinv = 1 - γ • H := by
    rw [scGradOp_def, mul_sub, sub_mul, mul_one, hSSi, mul_smul_comm, smul_mul_assoc]
    congr 1; congr 1
    calc S * ((degreeMatrix K)⁻¹ * (Aᵀ * A)) * Sinv
        = S * (Sinv * Sinv * (Aᵀ * A)) * Sinv := by rw [hinv]
      _ = (S * Sinv) * Sinv * (Aᵀ * A) * Sinv := by simp only [mul_assoc]
      _ = Sinv * (Aᵀ * A) * Sinv := by rw [hSSi, one_mul]
  have hS : IsUnit S := ⟨⟨S, Sinv, hSSi, hSiS⟩, rfl⟩
  have hSi : IsUnit Sinv := ⟨⟨Sinv, S, hSiS, hSSi⟩, rfl⟩
  have hspec_eq : spectrum ℝ (scGradOp K A γ) = spectrum ℝ (1 - γ • H) := by
    have hconj_eq : scGradOp K A γ = Sinv * (1 - γ • H) * S := by
      rw [← hsim, mul_assoc, mul_assoc, hSiS, mul_one, ← mul_assoc, hSiS, one_mul]
    ext ξ; simp only [spectrum.mem_iff, hconj_eq, not_iff_not]
    have halg : algebraMap ℝ (Matrix ι ι ℝ) ξ - Sinv * (1 - γ • H) * S =
        Sinv * (algebraMap ℝ (Matrix ι ι ℝ) ξ - (1 - γ • H)) * S := by
      simp only [Algebra.algebraMap_eq_smul_one, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
        mul_one, hSiS]
    rw [halg]; exact hS.mul_right_iff.trans hSi.mul_left_iff
  have hH_eq : H = (A * Sinv)ᴴ * (A * Sinv) := by
    have hSinv_h : Sinvᴴ = Sinv := by simp [Sinv]
    rw [conjTranspose_mul, hSinv_h, conjTranspose_eq_transpose_of_trivial]
    dsimp only [H]; simp only [← Matrix.mul_assoc]
  have hAS_norm : ‖A * Sinv‖ ≤ 1 :=
    (l2_opNorm_mul A Sinv).trans
      ((mul_le_mul hA (norm_inv_sqrt_degreeMatrix_le_one hK) (norm_nonneg Sinv)
        zero_le_one).trans_eq (one_mul 1))
  have hH_norm : ‖H‖ ≤ 1 := by
    rw [hH_eq, l2_opNorm_conjTranspose_mul_self]
    exact (mul_le_mul hAS_norm hAS_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  rw [hspec_eq]
  exact spectrum_one_sub_smul_subset_Ioc
    (spectrum_posSemidef_subset_Icc_of_norm_le_one
      (hH_eq ▸ posSemidef_conjTranspose_mul_self (A * Sinv)) hH_norm) hγ

/-- Spectral inclusion $\sigma(\mathbf{G}_s) \subseteq [-1, 1]$ when $\|\mathbf{A}\|_2 \le 1$ and
$\gamma \in (0, 2)$. -/
theorem spectrum_scGradOp_subset_Icc {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K)
    {A : Matrix m ι ℝ} (hA : ‖A‖ ≤ 1) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    spectrum ℝ (scGradOp K A γ) ⊆ Set.Icc (-1) 1 :=
  (spectrum_scGradOp_subset_Ioc hK hA hγ).trans Set.Ioc_subset_Icc_self

/-- General quantitative contraction bound for **Sc-PnP-ISTA** (`thm:boundISTA` + `prop:normGe`)
when $\|\mathbf{A}\|_2 \le 1$ and $\gamma \in (0, 2)$. -/
theorem dOpNorm_scPnpIstaOp_sq_le [Nonempty ι] {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K)
    {A : Matrix m ι ℝ} (hA : ‖A‖ ≤ 1) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    dOpNorm (degreeMatrix K) (scPnpIstaOp K A γ) ^ 2 ≤
      secondEigenvalue (kernelDenoiser K) ^ 2 +
        (1 - secondEigenvalue (kernelDenoiser K) ^ 2) *
          (1 - (1 / ‖degreeMatrix K‖) * γ * (2 - γ) *
            ((1 / (Fintype.card ι : ℝ)) * ‖WithLp.toLp 2 (A *ᵥ 1)‖ ^ 2)) := by
  have hDM : (degreeMatrix K * kernelDenoiser K).IsSymm := by
    rw [degreeMatrix_mul_kernelDenoiser hK]; exact hK.isSymm
  have hβ₀ := secondEigenvalue_kernelDenoiser_nonneg_of_nonempty hK
  have hβ₁ := secondEigenvalue_kernelDenoiser_lt_one_of_nonempty hK
  have hMN := dOpNorm_mul_sq_le_of_unit_one (degreeMatrix_posDef hK) hDM
    (isSymm_degreeMatrix_mul_scGradOp hK A γ) (spectrum_scGradOp_subset_Icc hK hA hγ)
    (kernelDenoiser_mulVec_one hK) (fun v hv ↦ (kernelDenoiser_mulVec_eq_self_iff hK v).mp hv)
    hβ₀ hβ₁.le (fun _ ↦ abs_le_secondEigenvalue_kernelDenoiser_of_nonempty hK)
  rw [← scPnpIstaOp_def] at hMN
  have hgap_nn : 0 ≤ 1 - secondEigenvalue (kernelDenoiser K) ^ 2 := by nlinarith
  linarith [hMN, mul_le_mul_of_nonneg_left (dNorm_scGradOp_unit_one_sq_le hK hA hγ) hgap_nn]

private theorem dOpNorm_scPnpIstaOp_sq_le_of_rate [Nonempty ι] {K : Matrix ι ι ℝ}
    (hK : IsKernelMatrix K) {A : Matrix m ι ℝ} (hAn : ‖A‖ ≤ 1) {γ μ : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) (hAe : ‖WithLp.toLp 2 (A *ᵥ 1)‖ ^ 2 = μ * (Fintype.card ι : ℝ)) :
    dOpNorm (degreeMatrix K) (scPnpIstaOp K A γ) ^ 2 ≤
      secondEigenvalue (kernelDenoiser K) ^ 2 +
        (1 - secondEigenvalue (kernelDenoiser K) ^ 2) *
          (1 - (1 / ‖degreeMatrix K‖) * γ * (2 - γ) * μ) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hbound := dOpNorm_scPnpIstaOp_sq_le hK hAn hγ
  rw [hAe] at hbound
  have hrhs : (1 / (Fintype.card ι : ℝ)) * (μ * (Fintype.card ι : ℝ)) = μ := by field_simp [hcard]
  rw [hrhs] at hbound; linarith

private theorem scPnpIstaOp_rhs_lt_one [Nonempty ι] {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K)
    {γ μ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) (hμ : 0 < μ) :
    secondEigenvalue (kernelDenoiser K) ^ 2 +
      (1 - secondEigenvalue (kernelDenoiser K) ^ 2) *
        (1 - (1 / ‖degreeMatrix K‖) * γ * (2 - γ) * μ) < 1 := by
  have hD_pos : 0 < ‖degreeMatrix K‖ := lt_of_lt_of_le one_pos (one_le_norm_degreeMatrix hK)
  have hδ : 0 < (1 / ‖degreeMatrix K‖) * γ * (2 - γ) * μ :=
    mul_pos (mul_pos (mul_pos (one_div_pos.mpr hD_pos) hγ.1) (by linarith [hγ.2])) hμ
  exact one_sub_sq_add_mul_lt_one (secondEigenvalue_kernelDenoiser_nonneg_of_nonempty hK)
    (secondEigenvalue_kernelDenoiser_lt_one_of_nonempty hK) hδ

/-- **Theorem (`thm:boundISTA`, inpainting)**: bound on $\|\mathbf{P}_s\|_{\mathbf{D}}^2$ for
inpainting with observed pixel fraction $\mu = |\Omega|/n$. -/
theorem dOpNorm_scPnpIstaOp_inpainting_sq_le {K A : Matrix ι ι ℝ}
    (hK : IsKernelMatrix K) (hA : IsInpaintingMatrix A) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    dOpNorm (degreeMatrix K) (scPnpIstaOp K A γ) ^ 2 ≤
      secondEigenvalue (kernelDenoiser K) ^ 2 +
        (1 - secondEigenvalue (kernelDenoiser K) ^ 2) *
          (1 - (1 / ‖degreeMatrix K‖) * γ * (2 - γ) * inpaintingRate A) :=
  have : Nonempty ι := hA.nonempty
  dOpNorm_scPnpIstaOp_sq_le_of_rate hK (norm_inpainting_le_one hA) hγ
    (norm_mulVec_one_sq_of_inpainting hA)

/-- Strict contraction bound ($< 1$) for **Sc-PnP-ISTA** inpainting (`L691–693`). -/
theorem dOpNorm_scPnpIstaOp_inpainting_rhs_lt_one {K A : Matrix ι ι ℝ}
    (hK : IsKernelMatrix K) (hA : IsInpaintingMatrix A) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    secondEigenvalue (kernelDenoiser K) ^ 2 +
      (1 - secondEigenvalue (kernelDenoiser K) ^ 2) *
        (1 - (1 / ‖degreeMatrix K‖) * γ * (2 - γ) * inpaintingRate A) < 1 :=
  have : Nonempty ι := hA.nonempty
  scPnpIstaOp_rhs_lt_one hK hγ (inpaintingRate_pos hA)

/-- **Theorem (`thm:boundISTA`, superresolution)**: bound on $\|\mathbf{P}_s\|_{\mathbf{D}}^2$
for superresolution with subsampling rate $\mu = m/n$. -/
theorem dOpNorm_scPnpIstaOp_superresolution_sq_le {K : Matrix ι ι ℝ} {A : Matrix m ι ℝ}
    (hK : IsKernelMatrix K) (hA : IsSuperresolutionMatrix A)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    dOpNorm (degreeMatrix K) (scPnpIstaOp K A γ) ^ 2 ≤
      secondEigenvalue (kernelDenoiser K) ^ 2 +
        (1 - secondEigenvalue (kernelDenoiser K) ^ 2) *
          (1 - (1 / ‖degreeMatrix K‖) * γ * (2 - γ) * subsamplingRate m ι) :=
  have : Nonempty ι := hA.nonempty_right
  dOpNorm_scPnpIstaOp_sq_le_of_rate hK (norm_superresolution_le_one hA) hγ
    (norm_mulVec_one_sq_of_superresolution hA)

/-- Strict contraction bound ($< 1$) for **Sc-PnP-ISTA** superresolution (`L691–693`). -/
theorem dOpNorm_scPnpIstaOp_superresolution_rhs_lt_one {K : Matrix ι ι ℝ} {A : Matrix m ι ℝ}
    (hK : IsKernelMatrix K) (hA : IsSuperresolutionMatrix A)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    secondEigenvalue (kernelDenoiser K) ^ 2 +
      (1 - secondEigenvalue (kernelDenoiser K) ^ 2) *
        (1 - (1 / ‖degreeMatrix K‖) * γ * (2 - γ) * subsamplingRate m ι) < 1 :=
  have : Nonempty ι := hA.nonempty_right
  scPnpIstaOp_rhs_lt_one hK hγ (subsamplingRate_pos_of_superresolution hA)

/-- **Theorem (`thm:boundISTA`, deblurring)**: bound on $\|\mathbf{P}_s\|_{\mathbf{D}}^2$ for
a doubly stochastic blur matrix $\mathbf{B}$. -/
theorem dOpNorm_scPnpIstaOp_blur_sq_le [Nonempty ι] {K B : Matrix ι ι ℝ}
    (hK : IsKernelMatrix K) (hB : IsBlurMatrix B) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    dOpNorm (degreeMatrix K) (scPnpIstaOp K B γ) ^ 2 ≤
      secondEigenvalue (kernelDenoiser K) ^ 2 +
        (1 - secondEigenvalue (kernelDenoiser K) ^ 2) *
          (1 - (1 / ‖degreeMatrix K‖) * γ * (2 - γ)) := by
  simpa only [mul_one] using dOpNorm_scPnpIstaOp_sq_le_of_rate hK (norm_blur_le_one hB) hγ
    (μ := 1) (by rw [norm_mulVec_one_sq_of_blur hB, one_mul])

/-- Strict contraction bound ($< 1$) for **Sc-PnP-ISTA** deblurring (`L691–693`). -/
theorem dOpNorm_scPnpIstaOp_blur_rhs_lt_one [Nonempty ι] {K : Matrix ι ι ℝ}
    (hK : IsKernelMatrix K) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    secondEigenvalue (kernelDenoiser K) ^ 2 +
      (1 - secondEigenvalue (kernelDenoiser K) ^ 2) *
        (1 - (1 / ‖degreeMatrix K‖) * γ * (2 - γ)) < 1 := by
  simpa only [mul_one] using scPnpIstaOp_rhs_lt_one hK hγ one_pos

end ScPnpIstaBounds

/-! ### 3. Unscaled PnP-ISTA Bounds & Comparison (`bnd1`, `bnd2`, L697–712) -/

section PnpIstaBounds

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- Symmetry of the unscaled gradient-step matrix $\mathbf{G} = \mathbf{I} - \gamma
\mathbf{A}^\top \mathbf{A}$. -/
theorem isSymm_gradStepOp (A : Matrix m ι ℝ) (γ : ℝ) : (gradStepOp A γ).IsSymm := by
  have hAA : (Aᵀ * A).IsSymm := by rw [Matrix.IsSymm, transpose_mul, transpose_transpose]
  rw [gradStepOp_def]; exact isSymm_one.sub (hAA.smul γ)

/- Spectral inclusion $\sigma(\mathbf{G}) \subseteq (-1, 1]$ when $\|\mathbf{A}\|_2 \le 1$ and
$\gamma \in (0, 2)$. -/
private theorem spectrum_gradStepOp_subset_Ioc {A : Matrix m ι ℝ} (hA : ‖A‖ ≤ 1)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) : spectrum ℝ (gradStepOp A γ) ⊆ Set.Ioc (-1) 1 := by
  classical
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  rw [gradStepOp_def]
  have hAA_psd : (Aᵀ * A).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A
  have hAA_norm : ‖Aᵀ * A‖ ≤ 1 := by
    have hconj : Aᵀ * A = Aᴴ * A := by simp [conjTranspose_eq_transpose_of_trivial]
    rw [hconj, l2_opNorm_conjTranspose_mul_self]
    exact (mul_le_mul hA hA (norm_nonneg A) zero_le_one).trans_eq (one_mul 1)
  exact spectrum_one_sub_smul_subset_Ioc
    (spectrum_posSemidef_subset_Icc_of_norm_le_one hAA_psd hAA_norm) hγ

/-- Spectral inclusion $\sigma(\mathbf{G}) \subseteq [-1, 1]$ when $\|\mathbf{A}\|_2 \le 1$ and
$\gamma \in (0, 2)$. -/
theorem spectrum_gradStepOp_subset_Icc {A : Matrix m ι ℝ} (hA : ‖A‖ ≤ 1)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) : spectrum ℝ (gradStepOp A γ) ⊆ Set.Icc (-1) 1 :=
  (spectrum_gradStepOp_subset_Ioc hA hγ).trans Set.Ioc_subset_Icc_self

private theorem dNorm_one_one_pos [Nonempty ι] : 0 < dNorm (1 : Matrix ι ι ℝ) 1 := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing; obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact dNorm_pos_of_ne_zero PosDef.one (fun h ↦ one_ne_zero (congr_fun h i₀))

private theorem dNorm_one_one_sq : dNorm (1 : Matrix ι ι ℝ) 1 ^ 2 = (Fintype.card ι : ℝ) := by
  rw [dNorm_one_matrix, l2Norm_toLp_sq]; simp [dotProduct]

private theorem norm_pnpIstaOp_sq_le_of_gradStep_bound [Nonempty ι] {W : Matrix ι ι ℝ}
    (hW : IsSymmetricDenoiser W) {A : Matrix m ι ℝ} (hA : ‖A‖ ≤ 1)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) {bound : ℝ}
    (hG : dNorm (1 : Matrix ι ι ℝ)
      (gradStepOp A γ *ᵥ ((dNorm (1 : Matrix ι ι ℝ) 1)⁻¹ • 1)) ^ 2 ≤ bound) :
    ‖pnpIstaOp W A γ‖ ^ 2 ≤ secondEigenvalue W ^ 2 + (1 - secondEigenvalue W ^ 2) * bound := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  have hDW : ((1 : Matrix ι ι ℝ) * W).IsSymm := by rw [one_mul]; exact hW.isSymm
  have hDG : ((1 : Matrix ι ι ℝ) * gradStepOp A γ).IsSymm := by
    rw [one_mul]; exact isSymm_gradStepOp A γ
  have hβ₀ := secondEigenvalue_symmetricDenoiser_nonneg_of_nonempty hW
  have hβ₁ := secondEigenvalue_symmetricDenoiser_lt_one_of_nonempty hW
  have hMN := dOpNorm_mul_sq_le_of_unit_one (PosDef.one (n := ι) (R := ℝ)) hDW hDG
    (spectrum_gradStepOp_subset_Icc hA hγ) hW.mulVec_one
    (fun v hv ↦ (symmetricDenoiser_mulVec_eq_self_iff hW v).mp hv)
    hβ₀ hβ₁.le (fun _ ↦ abs_le_secondEigenvalue_symmetricDenoiser_of_nonempty hW)
  have hpnp : W * gradStepOp A γ = pnpIstaOp W A γ := by rw [pnpIstaOp_def, gradStepOp_def]
  rw [hpnp, dOpNorm_one_matrix] at hMN
  have hgap_nn : 0 ≤ 1 - secondEigenvalue W ^ 2 := by nlinarith
  linarith [hMN, mul_le_mul_of_nonneg_left hG hgap_nn]

/-- Exact norm identity $\|\mathbf{G} \mathbf{q}_1\|_2^2 = (1 - \gamma)^2$ for deblurring with
$\mathbf{q}_1 = \mathbf{e} / \|\mathbf{e}\|_2$ (`manuscript.tex`, L712). -/
theorem norm_gradStepOp_unit_one_blur_sq [Nonempty ι] {B : Matrix ι ι ℝ} (hB : IsBlurMatrix B)
    (γ : ℝ) :
    dNorm (1 : Matrix ι ι ℝ) (gradStepOp B γ *ᵥ ((dNorm (1 : Matrix ι ι ℝ) 1)⁻¹ • 1)) ^ 2 =
      (1 - γ) ^ 2 := by
  have hd_pos : 0 < dNorm (1 : Matrix ι ι ℝ) 1 := dNorm_one_one_pos
  rw [mulVec_smul, gradStepOp_mulVec_one_of_blur hB, smul_smul, dNorm_smul, abs_mul,
    abs_of_pos (inv_pos.mpr hd_pos)]
  have h1 : (dNorm (1 : Matrix ι ι ℝ) 1)⁻¹ * |1 - γ| * dNorm (1 : Matrix ι ι ℝ) 1 = |1 - γ| := by
    field_simp [hd_pos.ne']
  rw [h1, sq_abs]

/-- Exact norm identity $\|\mathbf{G} \mathbf{q}_1\|_2^2 = 1 - \gamma(2 - \gamma)\mu$ for
inpainting with observation rate $\mu$ (`manuscript.tex`, L712). -/
theorem norm_gradStepOp_unit_one_inpainting_sq {A : Matrix ι ι ℝ} (hA : IsInpaintingMatrix A)
    (γ : ℝ) :
    dNorm (1 : Matrix ι ι ℝ) (gradStepOp A γ *ᵥ ((dNorm (1 : Matrix ι ι ℝ) 1)⁻¹ • 1)) ^ 2 =
      1 - γ * (2 - γ) * inpaintingRate A := by
  classical
  have : Nonempty ι := hA.nonempty
  have hd_pos : 0 < dNorm (1 : Matrix ι ι ℝ) 1 := dNorm_one_one_pos
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hscale :
      dNorm (1 : Matrix ι ι ℝ) (gradStepOp A γ *ᵥ ((dNorm (1 : Matrix ι ι ℝ) 1)⁻¹ • 1)) ^ 2 =
        (dNorm (1 : Matrix ι ι ℝ) 1)⁻¹ ^ 2 * dNorm (1 : Matrix ι ι ℝ) (gradStepOp A γ *ᵥ 1) ^ 2 :=
    by rw [mulVec_smul, dNorm_smul, abs_of_pos (inv_pos.mpr hd_pos), mul_pow]
  have hsum : dNorm (1 : Matrix ι ι ℝ) (gradStepOp A γ *ᵥ 1) ^ 2 =
      (Fintype.card ι : ℝ) - ((observedPixels A).card : ℝ) * (γ * (2 - γ)) := by
    rw [dNorm_one_matrix, l2Norm_toLp_sq, dotProduct]
    have hterm : ∀ i : ι, (gradStepOp A γ *ᵥ 1) i * (gradStepOp A γ *ᵥ 1) i =
        1 - if i ∈ observedPixels A then γ * (2 - γ) else 0 := fun i ↦ by
      rw [gradStepOp_mulVec_one_of_inpainting hA]
      by_cases hi : i ∈ observedPixels A
      · rw [(mem_observedPixels_iff A i).mp hi]; simp [hi]; ring
      · rcases hA.diag_zero_or_one i with h0 | h1
        · rw [h0]; simp [hi]
        · exact False.elim (hi ((mem_observedPixels_iff A i).mpr h1))
    calc ∑ i : ι, (gradStepOp A γ *ᵥ 1) i * (gradStepOp A γ *ᵥ 1) i
        = ∑ i : ι, (1 - if i ∈ observedPixels A then γ * (2 - γ) else 0) :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = (Fintype.card ι : ℝ) - ((observedPixels A).card : ℝ) * (γ * (2 - γ)) := by
          simp [Finset.sum_sub_distrib]
  rw [hscale, inv_pow, hsum, dNorm_one_one_sq, inpaintingRate_def]; field_simp [hcard]

/-- General Euclidean gradient-step bound
$\|\mathbf{G} \mathbf{q}_1\|_2^2 \le 1 - \gamma(2 - \gamma)\frac{1}{n}\|\mathbf{A}\mathbf{e}\|_2^2$
when $\|\mathbf{A}\|_2 \le 1$. -/
theorem norm_gradStepOp_unit_one_sq_le [Nonempty ι] {A : Matrix m ι ℝ} (hA : ‖A‖ ≤ 1) (γ : ℝ) :
    dNorm (1 : Matrix ι ι ℝ) (gradStepOp A γ *ᵥ ((dNorm (1 : Matrix ι ι ℝ) 1)⁻¹ • 1)) ^ 2 ≤
      1 - γ * (2 - γ) * ((1 / (Fintype.card ι : ℝ)) * ‖WithLp.toLp 2 (A *ᵥ 1)‖ ^ 2) := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  have hd_pos : 0 < dNorm (1 : Matrix ι ι ℝ) 1 := dNorm_one_one_pos
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hinner : dInner (1 : Matrix ι ι ℝ) 1 (Aᵀ *ᵥ (A *ᵥ 1)) = ‖WithLp.toLp 2 (A *ᵥ 1)‖ ^ 2 := by
    rw [dInner_def, one_mulVec, dotProduct_mulVec, vecMul_transpose, l2Norm_toLp_sq]
  have hnorm_le : dNorm (1 : Matrix ι ι ℝ) (Aᵀ *ᵥ (A *ᵥ 1)) ≤ ‖WithLp.toLp 2 (A *ᵥ 1)‖ := by
    rw [dNorm_one_matrix]
    exact (l2_opNorm_transpose_mulVec_toLp A (A *ᵥ 1)).trans
      ((mul_le_mul_of_nonneg_right hA (norm_nonneg _)).trans_eq (one_mul _))
  have hpre : dNorm (1 : Matrix ι ι ℝ) (gradStepOp A γ *ᵥ 1) ^ 2 ≤
      dNorm (1 : Matrix ι ι ℝ) 1 ^ 2 - γ * (2 - γ) * ‖WithLp.toLp 2 (A *ᵥ 1)‖ ^ 2 := by
    rw [gradStepOp_def, sub_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec]
    exact dNorm_one_sub_smul_sq_le PosDef.one hinner hnorm_le γ
  have hbase := dNorm_unit_one_mulVec_sq_le hd_pos hpre
  rw [dNorm_one_one_sq] at hbase
  have heq : 1 - (1 / (Fintype.card ι : ℝ)) * (γ * (2 - γ) * ‖WithLp.toLp 2 (A *ᵥ 1)‖ ^ 2) =
      1 - γ * (2 - γ) * ((1 / (Fintype.card ι : ℝ)) * ‖WithLp.toLp 2 (A *ᵥ 1)‖ ^ 2) := by
    field_simp [hcard]
  linarith [hbase, heq]

private theorem pnpIstaOp_rhs_lt_one [Nonempty ι] {W : Matrix ι ι ℝ}
    (hW : IsSymmetricDenoiser W) {γ μ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) (hμ : 0 < μ) :
    secondEigenvalue W ^ 2 + (1 - secondEigenvalue W ^ 2) * (1 - γ * (2 - γ) * μ) < 1 :=
  one_sub_sq_add_mul_lt_one (secondEigenvalue_symmetricDenoiser_nonneg_of_nonempty hW)
    (secondEigenvalue_symmetricDenoiser_lt_one_of_nonempty hW)
    (mul_pos (mul_pos hγ.1 (by linarith [hγ.2])) hμ)

/-- **Unscaled PnP-ISTA bound (`bnd1`, L700–701)**: deblurring contraction bound
$\|\mathbf{P}\|_2^2 \le \lambda_2^2 + (1 - \lambda_2^2)(1 - \gamma)^2$. -/
theorem norm_pnpIstaOp_blur_sq_le [Nonempty ι] {W B : Matrix ι ι ℝ}
    (hW : IsSymmetricDenoiser W) (hB : IsBlurMatrix B) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    ‖pnpIstaOp W B γ‖ ^ 2 ≤
      secondEigenvalue W ^ 2 + (1 - secondEigenvalue W ^ 2) * (1 - γ) ^ 2 :=
  norm_pnpIstaOp_sq_le_of_gradStep_bound hW (norm_blur_le_one hB) hγ
    (norm_gradStepOp_unit_one_blur_sq hB γ).le

/-- Strict contraction factor bound ($< 1$) for unscaled **PnP-ISTA** deblurring (`bnd1`). -/
theorem norm_pnpIstaOp_blur_rhs_lt_one [Nonempty ι] {W : Matrix ι ι ℝ}
    (hW : IsSymmetricDenoiser W) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    secondEigenvalue W ^ 2 + (1 - secondEigenvalue W ^ 2) * (1 - γ) ^ 2 < 1 := by
  have heq : (1 - γ) ^ 2 = 1 - γ * (2 - γ) * 1 := by ring
  rw [heq]; exact pnpIstaOp_rhs_lt_one hW hγ one_pos

/-- **Unscaled PnP-ISTA bound (`bnd2`, L705–706, inpainting)**: contraction bound
$\|\mathbf{P}\|_2^2 \le \lambda_2^2 + (1 - \lambda_2^2)(1 - \gamma(2 - \gamma)\mu)$. -/
theorem norm_pnpIstaOp_inpainting_sq_le {W A : Matrix ι ι ℝ}
    (hW : IsSymmetricDenoiser W) (hA : IsInpaintingMatrix A)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    ‖pnpIstaOp W A γ‖ ^ 2 ≤
      secondEigenvalue W ^ 2 +
        (1 - secondEigenvalue W ^ 2) * (1 - γ * (2 - γ) * inpaintingRate A) :=
  have : Nonempty ι := hA.nonempty
  norm_pnpIstaOp_sq_le_of_gradStep_bound hW (norm_inpainting_le_one hA) hγ
    (norm_gradStepOp_unit_one_inpainting_sq hA γ).le

/-- Strict contraction factor bound ($< 1$) for unscaled **PnP-ISTA** inpainting (`bnd2`). -/
theorem norm_pnpIstaOp_inpainting_rhs_lt_one {W A : Matrix ι ι ℝ}
    (hW : IsSymmetricDenoiser W) (hA : IsInpaintingMatrix A)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    secondEigenvalue W ^ 2 +
      (1 - secondEigenvalue W ^ 2) * (1 - γ * (2 - γ) * inpaintingRate A) < 1 :=
  have : Nonempty ι := hA.nonempty
  pnpIstaOp_rhs_lt_one hW hγ (inpaintingRate_pos hA)

/-- **Unscaled PnP-ISTA bound (`bnd2`, L705–706, superresolution)**: contraction bound
$\|\mathbf{P}\|_2^2 \le \lambda_2^2 + (1 - \lambda_2^2)(1 - \gamma(2 - \gamma)\mu)$. -/
theorem norm_pnpIstaOp_superresolution_sq_le {W : Matrix ι ι ℝ} {A : Matrix m ι ℝ}
    (hW : IsSymmetricDenoiser W) (hA : IsSuperresolutionMatrix A)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    ‖pnpIstaOp W A γ‖ ^ 2 ≤
      secondEigenvalue W ^ 2 +
        (1 - secondEigenvalue W ^ 2) * (1 - γ * (2 - γ) * subsamplingRate m ι) := by
  have : Nonempty ι := hA.nonempty_right
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hG := norm_gradStepOp_unit_one_sq_le (norm_superresolution_le_one hA) γ
  rw [norm_mulVec_one_sq_of_superresolution hA] at hG
  have hrhs : (1 / (Fintype.card ι : ℝ)) * (subsamplingRate m ι * (Fintype.card ι : ℝ)) =
      subsamplingRate m ι := by field_simp [hcard]
  rw [hrhs] at hG
  exact norm_pnpIstaOp_sq_le_of_gradStep_bound hW (norm_superresolution_le_one hA) hγ hG

/-- Strict contraction bound ($< 1$) for unscaled **PnP-ISTA** superresolution (`bnd2`). -/
theorem norm_pnpIstaOp_superresolution_rhs_lt_one {W : Matrix ι ι ℝ} {A : Matrix m ι ℝ}
    (hW : IsSymmetricDenoiser W) (hA : IsSuperresolutionMatrix A)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    secondEigenvalue W ^ 2 +
      (1 - secondEigenvalue W ^ 2) * (1 - γ * (2 - γ) * subsamplingRate m ι) < 1 :=
  have : Nonempty ι := hA.nonempty_right
  pnpIstaOp_rhs_lt_one hW hγ (subsamplingRate_pos_of_superresolution hA)

/-- Comparison inequality (`manuscript.tex`, L711): when $1 \le \|\mathbf{D}\|_2$,
$\gamma \in (0, 2)$, and $\mu \ge 0$, $1 - \gamma(2 - \gamma)\mu \le
1 - \frac{1}{\|\mathbf{D}\|_2}\gamma(2 - \gamma)\mu$. -/
theorem one_sub_mul_le_one_sub_inv_norm_mul {D : Matrix ι ι ℝ} (hD : 1 ≤ ‖D‖)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) {μ : ℝ} (hμ : 0 ≤ μ) :
    1 - γ * (2 - γ) * μ ≤ 1 - (1 / ‖D‖) * γ * (2 - γ) * μ := by
  have hinv_le : 1 / ‖D‖ ≤ 1 := (div_le_one (lt_of_lt_of_le one_pos hD)).mpr hD
  have hnn : 0 ≤ γ * (2 - γ) * μ := mul_nonneg (mul_nonneg hγ.1.le (by linarith [hγ.2])) hμ
  linarith [mul_le_mul_of_nonneg_right hinv_le hnn]

/-- Full bound comparison (`manuscript.tex`, L711) for inpainting and superresolution at common
$\lambda_2 = \mathrm{secondEigenvalue}(\mathbf{W})$. -/
theorem unscaled_pnpIsta_rhs_le_scaled_rhs_of_symmetricDenoiser [Nonempty ι]
    {W K : Matrix ι ι ℝ} (hW : IsSymmetricDenoiser W) (hK : IsKernelMatrix K)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) {μ : ℝ} (hμ : 0 ≤ μ) :
    secondEigenvalue W ^ 2 + (1 - secondEigenvalue W ^ 2) * (1 - γ * (2 - γ) * μ) ≤
      secondEigenvalue W ^ 2 +
        (1 - secondEigenvalue W ^ 2) * (1 - (1 / ‖degreeMatrix K‖) * γ * (2 - γ) * μ) := by
  have hβ₀ := secondEigenvalue_symmetricDenoiser_nonneg_of_nonempty hW
  have hβ₁ := secondEigenvalue_symmetricDenoiser_lt_one_of_nonempty hW
  have hgap_nn : 0 ≤ 1 - secondEigenvalue W ^ 2 := by nlinarith
  have hcmp := one_sub_mul_le_one_sub_inv_norm_mul (one_le_norm_degreeMatrix hK) hγ hμ
  linarith [mul_le_mul_of_nonneg_left hcmp hgap_nn]

/-- Full bound comparison (`manuscript.tex`, L711) for deblurring at common
$\lambda_2 = \mathrm{secondEigenvalue}(\mathbf{W})$. -/
theorem unscaled_pnpIsta_blur_rhs_le_scaled_rhs_of_symmetricDenoiser [Nonempty ι]
    {W K : Matrix ι ι ℝ} (hW : IsSymmetricDenoiser W) (hK : IsKernelMatrix K)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    secondEigenvalue W ^ 2 + (1 - secondEigenvalue W ^ 2) * (1 - γ) ^ 2 ≤
      secondEigenvalue W ^ 2 +
        (1 - secondEigenvalue W ^ 2) * (1 - (1 / ‖degreeMatrix K‖) * γ * (2 - γ)) := by
  have heq : (1 - γ) ^ 2 = 1 - γ * (2 - γ) * 1 := by ring
  rw [heq]; simpa using unscaled_pnpIsta_rhs_le_scaled_rhs_of_symmetricDenoiser hW hK hγ zero_le_one

end PnpIstaBounds

end Papers.arxiv_2505_15318
