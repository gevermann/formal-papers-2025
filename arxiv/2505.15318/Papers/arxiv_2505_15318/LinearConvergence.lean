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

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Scaled PnP Formulation, Douglas–Rachford Reduction, and Global Linear Convergence

Scaled formulation in $(\mathbb{R}^n, \langle \cdot, \cdot \rangle_{\mathbf{D}})$ and global
linear convergence of **Sc-PnP-ISTA**, **Sc-PnP-ADMM**, and **PnP-ADMM** (`arXiv:2505.15318v1`,
Sec. III–IV, V-B).

## Main declarations

* `Papers.arxiv_2505_15318.quadLoss_add_eq_dInner`, `scPnpIstaStep_eq_affine`,
  `dProxObjective`, `dProxObjective_sub_dProxQuadLoss`, `dProxObjective_eq_iff_eq_dProxQuadLoss`:
  $\mathbf{D}$-inner-product gradient and exact $\mathbf{D}$-proximal quadratic minimization.
* `Papers.arxiv_2505_15318.AdmmSeqLinearly`, `scPnpAdmmAuxIter`, `pnpAdmmAuxIter`,
  `convergesLinearly_scPnpAdmmIter_of_dOpNorm_lt_one`,
  `convergesLinearly_pnpAdmmIter_of_opNorm_lt_one`: Douglas–Rachford reduction and linear
  convergence transfer for **Sc-PnP-ADMM** and **PnP-ADMM**.
* `Papers.arxiv_2505_15318.spectrum_scGradOp_subset_Ioc_norm`,
  `spectrum_scAdmmForwardRefl_subset_Icc_norm`: spectral and fixed-point characterizations of
  forward steps.
* `Papers.arxiv_2505_15318.dOpNorm_scPnpIstaOp_lt_one_of_hasRNP`, `ScPnpIstaLinearly`,
  `scPnpIsta_linearConvergence_of_inpainting`, `scPnpIsta_linearConvergence_of_blur`,
  `scPnpIsta_linearConvergence_of_superresolution`: **Theorem 3** (`thm:pnpsistactr`).
* `Papers.arxiv_2505_15318.norm_half_id_add_comp_lt_one_of_disjoint_fixedPoints`,
  `dOpNorm_scAdmmCompOp_lt_one_of_hasRNP`, `dOpNorm_scPnpAdmmOp_lt_one_of_hasRNP`,
  `ScPnpAdmmLinearly`, `scPnpAdmm_linearConvergence_of_inpainting`,
  `scPnpAdmm_linearConvergence_of_blur`, `scPnpAdmm_linearConvergence_of_superresolution`,
* `Papers.arxiv_2505_15318.PnpAdmmLinearly`, `pnpAdmm_linearConvergence_of_inpainting`,
  `pnpAdmm_linearConvergence_of_blur`, `pnpAdmm_linearConvergence_of_superresolution`,
  `intendedDomain_linearConvergence_witness`: **Theorem 4** (`thm:pnpadmmctr`), singular denoiser
  extension (`rmk:invertibleW`), and `Fin 3` joint non-vacuity witness.

## Source correspondence

* `manuscript.tex` Sec. III (`eq:scaled-pnp-ista`–`def:FV`, L406–468), Sec. IV (`linconv`,
  `prop:RNP`, `thm:pnpsistactr`, `thm:pnpadmmctr`, `rmk:invertibleW`, L470–602), and L718.

## Formalization Notes

See `README.md#formalization-notes` for Theorem 7 (`thm:inp-bound-Js`, Sec. V-B / App. C).
-/

public section

namespace Papers.arxiv_2505_15318

open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Scaled Gradient & Quadratic Proximal Minimization (`Sec. III`, L418–450) -/

section ScaledFormulation

private theorem norm_toLp_sq {α : Type*} [Fintype α] (u : α → ℝ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]

private theorem quadLoss_add_dot {m ι : Type*} [Fintype m] [Fintype ι] (A : Matrix m ι ℝ)
    (b : m → ℝ) (x h : ι → ℝ) : quadLoss A b (x + h) = quadLoss A b x +
      quadLossGrad A b x ⬝ᵥ h + (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ h)‖ ^ 2 := by
  rw [quadLoss_def, quadLoss_def, quadLossGrad_def, norm_toLp_sq, norm_toLp_sq, norm_toLp_sq,
    mulVec_transpose, ← dotProduct_mulVec, show A *ᵥ (x + h) - b = (A *ᵥ x - b) + A *ᵥ h by
      rw [mulVec_add]; abel, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_comm (A *ᵥ h) (A *ᵥ x - b)]; ring

variable {m ι : Type*} [Fintype m] [Fintype ι]

/-- Second-order expansion confirming $D^{-1}\nabla f(x)$ is the Riesz gradient of `quadLoss`
with respect to $\langle \cdot, \cdot \rangle_D$. -/
theorem quadLoss_add_eq_dInner [DecidableEq ι] {D : Matrix ι ι ℝ} (hD : D.PosDef)
    (A : Matrix m ι ℝ) (b : m → ℝ) (x h : ι → ℝ) :
    quadLoss A b (x + h) = quadLoss A b x + dInner D (D⁻¹ *ᵥ quadLossGrad A b x) h +
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ h)‖ ^ 2 := by
  have hDT : Dᵀ = D := hD.isHermitian
  rw [show dInner D (D⁻¹ *ᵥ quadLossGrad A b x) h = quadLossGrad A b x ⬝ᵥ h by
    rw [dInner_comm hDT, dInner_def, mulVec_mulVec, mul_nonsing_inv D
      ((isUnit_iff_isUnit_det D).mp hD.isUnit), one_mulVec, dotProduct_comm], quadLoss_add_dot]

/-- Affine fixed-point form $x \mapsto P_s x + \gamma W D^{-1} A^\top b$ of `scPnpIstaStep`
and `scPnpIstaIter`. -/
theorem scPnpIstaStep_eq_affine [DecidableEq ι] (K : Matrix ι ι ℝ) (A : Matrix m ι ℝ)
    (b : m → ℝ) (γ : ℝ) (x : ι → ℝ) : scPnpIstaStep K A b γ x = scPnpIstaOp K A γ *ᵥ x +
      γ • (kernelDenoiser K *ᵥ ((degreeMatrix K)⁻¹ *ᵥ (Aᵀ *ᵥ b))) := by
  rw [scPnpIstaStep_def, quadLossGrad_def, scPnpIstaOp_def, scGradOp_def, ← mulVec_mulVec,
    sub_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  ext i; simp only [mulVec_sub, mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]; ring
theorem scPnpIstaIter_succ_eq_affine [DecidableEq ι] (K : Matrix ι ι ℝ) (A : Matrix m ι ℝ)
    (b : m → ℝ) (γ : ℝ) (x₀ : ι → ℝ) (k : ℕ) :
    scPnpIstaIter K A b γ x₀ (k + 1) = scPnpIstaOp K A γ *ᵥ scPnpIstaIter K A b γ x₀ k +
      γ • (kernelDenoiser K *ᵥ ((degreeMatrix K)⁻¹ *ᵥ (Aᵀ *ᵥ b))) := by
  rw [scPnpIstaIter_succ, scPnpIstaStep_eq_affine]

/-- Proximal objective $\frac{1}{2}\|z - x\|_D^2 + \rho f(z)$ on $(\mathbb{R}^n, \|\cdot\|_D)$. -/
noncomputable def dProxObjective (D : Matrix ι ι ℝ) (A : Matrix m ι ℝ) (b : m → ℝ) (ρ : ℝ)
    (x z : ι → ℝ) : ℝ := (1 / 2 : ℝ) * dNorm D (z - x) ^ 2 + ρ * quadLoss A b z
theorem dProxObjective_def (D : Matrix ι ι ℝ) (A : Matrix m ι ℝ) (b : m → ℝ) (ρ : ℝ)
    (x z : ι → ℝ) : dProxObjective D A b ρ x z =
      (1 / 2 : ℝ) * dNorm D (z - x) ^ 2 + ρ * quadLoss A b z := by rfl

/-- Nonsingularity of $I + \rho D^{-1} A^\top A$ for $D \succ 0$ and $\rho \ge 0$. -/
theorem isUnit_one_add_smul_inv_mul_transpose_mul_self_det [DecidableEq ι] {D : Matrix ι ι ℝ}
    (hD : D.PosDef) (A : Matrix m ι ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsUnit (1 + ρ • (D⁻¹ * (Aᵀ * A))).det := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  have hAA : (Aᵀ * A).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A
  exact isUnit_of_mul_isUnit_right (by
    rw [← det_mul, mul_add, mul_one, mul_smul_comm, ← mul_assoc, mul_nonsing_inv D
      ((isUnit_iff_isUnit_det D).mp hD.isUnit), one_mul]
    exact (isUnit_iff_isUnit_det _).mp (hD.add_posSemidef (hAA.smul hρ)).isUnit)
theorem dProxQuadLoss_eq_affine [DecidableEq ι] (D : Matrix ι ι ℝ) (A : Matrix m ι ℝ)
    (b : m → ℝ) (ρ : ℝ) (x : ι → ℝ) :
    dProxQuadLoss D A b ρ x = (1 + ρ • (D⁻¹ * (Aᵀ * A)))⁻¹ *ᵥ x +
      ρ • ((1 + ρ • (D⁻¹ * (Aᵀ * A)))⁻¹ *ᵥ (D⁻¹ *ᵥ (Aᵀ *ᵥ b))) := by
  rw [dProxQuadLoss_def, mulVec_add, mulVec_smul]

/-- Exact quadratic excess identity and unique global minimization of `dProxQuadLoss`
(`eq:Dproxdefn`). -/
theorem dProxObjective_sub_dProxQuadLoss [DecidableEq ι] {D : Matrix ι ι ℝ} (hD : D.PosDef)
    (A : Matrix m ι ℝ) (b : m → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (x z : ι → ℝ) :
    dProxObjective D A b ρ x z - dProxObjective D A b ρ x (dProxQuadLoss D A b ρ x) =
      (1 / 2 : ℝ) * dNorm D (z - dProxQuadLoss D A b ρ x) ^ 2 +
        (ρ / 2) * ‖WithLp.toLp 2 (A *ᵥ (z - dProxQuadLoss D A b ρ x))‖ ^ 2 := by
  set z_star := dProxQuadLoss D A b ρ x; set h := z - z_star
  let M : Matrix ι ι ℝ := 1 + ρ • (D⁻¹ * (Aᵀ * A))
  have hDu := (isUnit_iff_isUnit_det D).mp hD.isUnit; have hDT : Dᵀ = D := hD.isHermitian
  have hMz : M *ᵥ z_star = x + ρ • (D⁻¹ *ᵥ (Aᵀ *ᵥ b)) := by
    dsimp only [z_star]; rw [dProxQuadLoss_def]; change M *ᵥ (M⁻¹ *ᵥ _) = _
    rw [mulVec_mulVec, mul_nonsing_inv M
      (isUnit_one_add_smul_inv_mul_transpose_mul_self_det hD A hρ), one_mulVec]
  have hopt : D *ᵥ (z_star - x) + ρ • quadLossGrad A b z_star = 0 := by
    have hDM : D * M = D + ρ • (Aᵀ * A) := by
      dsimp only [M]; rw [mul_add, mul_one, mul_smul_comm, ← mul_assoc, mul_nonsing_inv D hDu,
        one_mul]
    have hDMz := congr_arg (D *ᵥ ·) hMz
    rw [mulVec_mulVec, hDM, mulVec_add, mulVec_smul, mulVec_mulVec, mul_nonsing_inv D hDu,
      one_mulVec] at hDMz; simp only [add_mulVec, smul_mulVec, ← mulVec_mulVec] at hDMz
    rw [quadLossGrad_def, mulVec_sub, mulVec_sub, smul_sub]; ext i; have hi := congr_fun hDMz i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply] at hi ⊢; linarith
  have hnorm_exp : dNorm D (z - x) ^ 2 =
      dNorm D (z_star - x) ^ 2 + 2 * (h ⬝ᵥ (D *ᵥ (z_star - x))) + dNorm D h ^ 2 := by
    rw [show z - x = (z_star - x) + h by simp [h], dNorm_sq_eq hD.posSemidef,
      dNorm_sq_eq hD.posSemidef, dNorm_sq_eq hD.posSemidef, dInner_add_left, dInner_add_right,
      dInner_add_right, dInner_comm hDT (z_star - x) h]; simp only [dInner_def]; ring
  have hloss_exp : quadLoss A b z = quadLoss A b z_star + h ⬝ᵥ quadLossGrad A b z_star +
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ h)‖ ^ 2 := by
    rw [show z = z_star + h from (add_sub_cancel z_star z).symm, quadLoss_add_dot, dotProduct_comm]
  have hlin : h ⬝ᵥ (D *ᵥ (z_star - x)) + ρ * (h ⬝ᵥ quadLossGrad A b z_star) = 0 := by
    rw [← smul_eq_mul, ← dotProduct_smul, ← dotProduct_add, hopt, dotProduct_zero]
  rw [dProxObjective_def, dProxObjective_def, hnorm_exp, hloss_exp]; linarith
theorem dProxObjective_dProxQuadLoss_le [DecidableEq ι] {D : Matrix ι ι ℝ} (hD : D.PosDef)
    (A : Matrix m ι ℝ) (b : m → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (x z : ι → ℝ) :
    dProxObjective D A b ρ x (dProxQuadLoss D A b ρ x) ≤ dProxObjective D A b ρ x z := by
  have := dProxObjective_sub_dProxQuadLoss hD A b hρ x z
  nlinarith [sq_nonneg (dNorm D (z - dProxQuadLoss D A b ρ x)),
    sq_nonneg ‖WithLp.toLp 2 (A *ᵥ (z - dProxQuadLoss D A b ρ x))‖]
theorem isMinOn_dProxObjective_dProxQuadLoss [DecidableEq ι] {D : Matrix ι ι ℝ} (hD : D.PosDef)
    (A : Matrix m ι ℝ) (b : m → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (x : ι → ℝ) :
    IsMinOn (dProxObjective D A b ρ x) Set.univ (dProxQuadLoss D A b ρ x) :=
  fun z _ ↦ dProxObjective_dProxQuadLoss_le hD A b hρ x z
theorem dProxObjective_eq_iff_eq_dProxQuadLoss [DecidableEq ι] {D : Matrix ι ι ℝ} (hD : D.PosDef)
    (A : Matrix m ι ℝ) (b : m → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (x z : ι → ℝ) :
    dProxObjective D A b ρ x z = dProxObjective D A b ρ x (dProxQuadLoss D A b ρ x) ↔
      z = dProxQuadLoss D A b ρ x := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hdiff := dProxObjective_sub_dProxQuadLoss hD A b hρ x z; rw [heq, sub_self] at hdiff
  exact sub_eq_zero.mp ((dNorm_eq_zero_iff hD).mp (sq_eq_zero_iff.mp (le_antisymm (by
    nlinarith [sq_nonneg ‖WithLp.toLp 2 (A *ᵥ (z - dProxQuadLoss D A b ρ x))‖]) (sq_nonneg _))))
theorem dProxObjective_one_eq_iff_eq_dProxQuadLoss [DecidableEq ι] (A : Matrix m ι ℝ) (b : m → ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (x z : ι → ℝ) :
    ((1 / 2 : ℝ) * ‖WithLp.toLp 2 (z - x)‖ ^ 2 + ρ * quadLoss A b z =
        (1 / 2 : ℝ) * ‖WithLp.toLp 2 (dProxQuadLoss 1 A b ρ x - x)‖ ^ 2 +
          ρ * quadLoss A b (dProxQuadLoss 1 A b ρ x)) ↔ z = dProxQuadLoss 1 A b ρ x := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  simpa [dProxObjective_def, dNorm_one_matrix] using
    dProxObjective_eq_iff_eq_dProxQuadLoss PosDef.one A b hρ x z

end ScaledFormulation

/-! ### 2. Douglas–Rachford Fixed-Point Reduction of ADMM (`fpiter2`, `defRs`, `def:FV`) -/

section DouglasRachfordReduction

/-- Component-wise norm-specific and abstract linear convergence for an ADMM primal-dual triple. -/
abbrev AdmmSeqLinearly {ι : Type*} (normFn : (ι → ℝ) → ℝ)
    (seq : ℕ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) : Prop :=
  ConvergesLinearlyInNorm normFn (fun k ↦ (seq k).1) ∧
    ConvergesLinearlyInNorm normFn (fun k ↦ (seq k).2.1) ∧
    ConvergesLinearlyInNorm normFn (fun k ↦ (seq k).2.2) ∧ ConvergesLinearly (fun k ↦ (seq k).1) ∧
    ConvergesLinearly (fun k ↦ (seq k).2.1) ∧ ConvergesLinearly (fun k ↦ (seq k).2.2)

private theorem admmStep_rel {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]
    (D W : Matrix ι ι ℝ) (A : Matrix m ι ℝ) (b : m → ℝ) (ρ : ℝ)
    {iter : ℕ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)} {u : ℕ → (ι → ℝ)}
    (hu_def : ∀ k, u k = (iter (k + 1)).1 + (iter k).2.2)
    (hstep : ∀ k, iter (k + 1) =
      let x' := dProxQuadLoss D A b ρ ((iter k).2.1 - (iter k).2.2)
      let y' := W *ᵥ (x' + (iter k).2.2); (x', y', (iter k).2.2 + x' - y')) :
    let Q := (1 + ρ • (D⁻¹ * (Aᵀ * A)))⁻¹; let w := ρ • (Q *ᵥ (D⁻¹ *ᵥ (Aᵀ *ᵥ b)))
    let R := (1 / 2 : ℝ) • (1 + ((2 : ℝ) • Q - 1) * reflectionDenoiser W)
    (∀ k, (iter (k + 1)).2.1 = W *ᵥ u k) ∧ (∀ k, (iter (k + 1)).2.2 = (1 - W) *ᵥ u k) ∧
      (∀ k, (iter (k + 1)).2.1 - (iter (k + 1)).2.2 = reflectionDenoiser W *ᵥ u k) ∧
      (∀ k, (iter (k + 2)).1 = (Q * reflectionDenoiser W) *ᵥ u k + w) ∧
      (∀ k, u (k + 1) = R *ᵥ u k + w) := by
  intro Q w R
  have hy : ∀ k, (iter (k + 1)).2.1 = W *ᵥ u k := fun k ↦ by rw [hu_def k, hstep k]
  have hz : ∀ k, (iter (k + 1)).2.2 = (1 - W) *ᵥ u k := fun k ↦ by
    rw [show (iter (k + 1)).2.2 = u k - (iter (k + 1)).2.1 by
      rw [hu_def k, hstep k]; ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring,
      hy k, sub_mulVec, one_mulVec]
  have hsub : ∀ k, (iter (k + 1)).2.1 - (iter (k + 1)).2.2 = reflectionDenoiser W *ᵥ u k :=
    fun k ↦ by
      rw [hy k, hz k, reflectionDenoiser_def, sub_mulVec, sub_mulVec, smul_mulVec, one_mulVec]
      ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hQR : Q * reflectionDenoiser W + (1 - W) = R := by
    dsimp only [R]; rw [sub_mul, smul_mul_assoc, one_mul]
    ext i j
    simp only [reflectionDenoiser_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  refine ⟨hy, hz, hsub, fun k ↦ by
    rw [hstep (k + 1)]; dsimp only; rw [hsub k, dProxQuadLoss_eq_affine, mulVec_mulVec], fun k ↦ ?_⟩
  rw [hu_def (k + 1), hstep (k + 1)]; dsimp only
  rw [hsub k, dProxQuadLoss_eq_affine, hz k, mulVec_mulVec, add_right_comm, ← add_mulVec, hQR]

private theorem admm_dr_transfer {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℝ} (hD : D.PosDef) (W : Matrix ι ι ℝ) (A : Matrix m ι ℝ) (b : m → ℝ)
    (ρ : ℝ) {iter : ℕ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ)} {u : ℕ → (ι → ℝ)}
    (hu_def : ∀ k, u k = (iter (k + 1)).1 + (iter k).2.2)
    (hstep : ∀ k, iter (k + 1) =
      let x' := dProxQuadLoss D A b ρ ((iter k).2.1 - (iter k).2.2)
      let y' := W *ᵥ (x' + (iter k).2.2); (x', y', (iter k).2.2 + x' - y'))
    (hR : dOpNorm D ((1 / 2 : ℝ) •
      (1 + ((2 : ℝ) • (1 + ρ • (D⁻¹ * (Aᵀ * A)))⁻¹ - 1) * reflectionDenoiser W)) < 1) :
    let w := ρ • ((1 + ρ • (D⁻¹ * (Aᵀ * A)))⁻¹ *ᵥ (D⁻¹ *ᵥ (Aᵀ *ᵥ b)))
    let R := (1 / 2 : ℝ) •
      (1 + ((2 : ℝ) • (1 + ρ • (D⁻¹ * (Aᵀ * A)))⁻¹ - 1) * reflectionDenoiser W)
    (∃! u_star : ι → ℝ, R *ᵥ u_star + w = u_star) ∧
      (∀ u_star : ι → ℝ, R *ᵥ u_star + w = u_star →
        Filter.Tendsto u Filter.atTop (nhds u_star) ∧ Filter.Tendsto iter Filter.atTop
          (nhds (W *ᵥ u_star, W *ᵥ u_star, (1 - W) *ᵥ u_star))) ∧
      AdmmSeqLinearly (dNorm D) iter := by
  obtain ⟨hy, hz, _, hx2, hu_step⟩ := admmStep_rel D W A b ρ hu_def hstep
  let Q := (1 + ρ • (D⁻¹ * (Aᵀ * A)))⁻¹
  let R := (1 / 2 : ℝ) • (1 + ((2 : ℝ) • Q - 1) * reflectionDenoiser W)
  have hdu : ∀ k, dNorm D (u (k + 1) - u k) ≤ (dOpNorm D R) ^ k * dNorm D (u 1 - u 0) :=
    fun k ↦ by
      simpa using dNorm_affine_iter_sub_fixedPoint_le hD (P := R) (q := 0) (x_star := 0)
        (x := fun j ↦ u (j + 1) - u j)
        (fun j ↦ by
          rw [hu_step (j + 1), hu_step j, add_sub_add_right_eq_sub, ← mulVec_sub, add_zero])
        (by simp) k
  have hlin : ∀ (M : Matrix ι ι ℝ) (seq : ℕ → (ι → ℝ)),
      (∀ k, seq (k + 2) - seq (k + 1) = M *ᵥ (u (k + 1) - u k)) →
      ConvergesLinearlyInNorm (dNorm D) seq := fun M seq hseq ↦
    convergesLinearlyInNorm_of_tail (mul_nonneg (dOpNorm_nonneg D M) (dNorm_nonneg D (u 1 - u 0)))
      ⟨dOpNorm_nonneg D R, hR⟩ fun k ↦ by
        rw [hseq k]
        exact (dNorm_mulVec_le hD M _).trans
          ((mul_le_mul_of_nonneg_left (hdu k) (dOpNorm_nonneg D M)).trans_eq (by ring))
  obtain ⟨Cx, hCx, δx, hδx, hbx⟩ := convergesLinearlyInNorm_iff.mp
    (hlin (Q * reflectionDenoiser W) (fun k ↦ (iter (k + 1)).1) fun k ↦ by
      rw [hx2 (k + 1), hx2 k, add_sub_add_right_eq_sub, ← mulVec_sub])
  have hx_lin := convergesLinearlyInNorm_of_tail (y := fun k ↦ (iter k).1) hCx.le hδx hbx
  have hy_lin := hlin W (fun k ↦ (iter k).2.1) fun k ↦ by rw [hy (k + 1), hy k, ← mulVec_sub]
  have hz_lin := hlin (1 - W) (fun k ↦ (iter k).2.2) fun k ↦ by rw [hz (k + 1), hz k, ← mulVec_sub]
  refine ⟨existsUnique_fixedPoint_of_dOpNorm_lt_one hD _ hR, fun u_star hstar ↦ ?_,
    hx_lin, hy_lin, hz_lin, convergesLinearly_of_dNorm hD hx_lin,
    convergesLinearly_of_dNorm hD hy_lin, convergesLinearly_of_dNorm hD hz_lin⟩
  have hu_lim := tendsto_affine_iter_of_dOpNorm_lt_one hD hu_step hstar hR
  have hmap : ∀ (M : Matrix ι ι ℝ) (seq : ℕ → (ι → ℝ)), (∀ k, seq (k + 1) = M *ᵥ u k) →
      Filter.Tendsto seq Filter.atTop (nhds (M *ᵥ u_star)) := fun M seq hs ↦
    (Filter.tendsto_add_atTop_iff_nat 1).mp <| by simpa [Function.comp_def, hs] using
      ((mulVecLin M).continuous_of_finiteDimensional.tendsto u_star).comp hu_lim
  have hz_lim := hmap (1 - W) (fun k ↦ (iter k).2.2) hz
  have hx_lim : Filter.Tendsto (fun k ↦ (iter k).1) Filter.atTop (nhds (W *ᵥ u_star)) :=
    (Filter.tendsto_add_atTop_iff_nat 2).mp <| by
      simpa [fun k ↦ show (iter (k + 2)).1 = u (k + 1) - (iter (k + 1)).2.2 by
          rw [hu_def (k + 1), add_sub_cancel_right], sub_mulVec, one_mulVec] using
        ((Filter.tendsto_add_atTop_iff_nat 1).mpr hu_lim).sub
          ((Filter.tendsto_add_atTop_iff_nat 1).mpr hz_lim)
  exact ⟨hu_lim, hx_lim.prodMk_nhds ((hmap W (fun k ↦ (iter k).2.1) hy).prodMk_nhds hz_lim)⟩

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]

/-- Auxiliary Douglas–Rachford iterates $u_k = x_{k+1} + z_k$ for `scPnpAdmmIter` and
`pnpAdmmIter`. -/
noncomputable def scPnpAdmmAuxIter (K : Matrix ι ι ℝ) (A : Matrix m ι ℝ) (b : m → ℝ) (ρ : ℝ)
    (x₀ y₀ z₀ : ι → ℝ) (k : ℕ) : ι → ℝ :=
  (scPnpAdmmIter K A b ρ x₀ y₀ z₀ (k + 1)).1 + (scPnpAdmmIter K A b ρ x₀ y₀ z₀ k).2.2
theorem scPnpAdmmAuxIter_def (K : Matrix ι ι ℝ) (A : Matrix m ι ℝ) (b : m → ℝ) (ρ : ℝ)
    (x₀ y₀ z₀ : ι → ℝ) (k : ℕ) : scPnpAdmmAuxIter K A b ρ x₀ y₀ z₀ k = (scPnpAdmmIter
      K A b ρ x₀ y₀ z₀ (k + 1)).1 + (scPnpAdmmIter K A b ρ x₀ y₀ z₀ k).2.2 := by rfl
/-- Auxiliary Douglas–Rachford iterates $u_k = x_{k+1} + z_k$ for `pnpAdmmIter`. -/
noncomputable def pnpAdmmAuxIter (W : Matrix ι ι ℝ) (A : Matrix m ι ℝ) (b : m → ℝ) (ρ : ℝ)
    (x₀ y₀ z₀ : ι → ℝ) (k : ℕ) : ι → ℝ :=
  (pnpAdmmIter W A b ρ x₀ y₀ z₀ (k + 1)).1 + (pnpAdmmIter W A b ρ x₀ y₀ z₀ k).2.2
theorem pnpAdmmAuxIter_def (W : Matrix ι ι ℝ) (A : Matrix m ι ℝ) (b : m → ℝ) (ρ : ℝ)
    (x₀ y₀ z₀ : ι → ℝ) (k : ℕ) : pnpAdmmAuxIter W A b ρ x₀ y₀ z₀ k =
      (pnpAdmmIter W A b ρ x₀ y₀ z₀ (k + 1)).1 + (pnpAdmmIter W A b ρ x₀ y₀ z₀ k).2.2 := by rfl

/-- Primal-dual relations $y_{k+1} = W u_k$, $z_{k+1} = (I - W) u_k$, $y_{k+1} - z_{k+1} = V u_k$,
and affine recursion $u_{k+1} = R_s u_k + h_s$ for **Sc-PnP-ADMM**. -/
theorem scPnpAdmmIter_snd_fst_eq_mulVec (K : Matrix ι ι ℝ) (A : Matrix m ι ℝ) (b : m → ℝ) (ρ : ℝ)
    (x₀ y₀ z₀ : ι → ℝ) (k : ℕ) : (scPnpAdmmIter K A b ρ x₀ y₀ z₀ (k + 1)).2.1 =
      kernelDenoiser K *ᵥ scPnpAdmmAuxIter K A b ρ x₀ y₀ z₀ k := by
  rw [scPnpAdmmAuxIter_def, scPnpAdmmIter_succ, scPnpAdmmStep_def]
theorem scPnpAdmmIter_snd_snd_eq_mulVec (K : Matrix ι ι ℝ) (A : Matrix m ι ℝ) (b : m → ℝ) (ρ : ℝ)
    (x₀ y₀ z₀ : ι → ℝ) (k : ℕ) : (scPnpAdmmIter K A b ρ x₀ y₀ z₀ (k + 1)).2.2 =
      (1 - kernelDenoiser K) *ᵥ scPnpAdmmAuxIter K A b ρ x₀ y₀ z₀ k :=
  (admmStep_rel _ _ A b ρ (scPnpAdmmAuxIter_def K A b ρ x₀ y₀ z₀)
    fun j ↦ by rw [scPnpAdmmIter_succ, scPnpAdmmStep_def]).2.1 k
theorem scPnpAdmmIter_sub_eq_reflectionDenoiser (K : Matrix ι ι ℝ) (A : Matrix m ι ℝ) (b : m → ℝ)
    (ρ : ℝ) (x₀ y₀ z₀ : ι → ℝ) (k : ℕ) : (scPnpAdmmIter K A b ρ x₀ y₀ z₀ (k + 1)).2.1 -
      (scPnpAdmmIter K A b ρ x₀ y₀ z₀ (k + 1)).2.2 =
        reflectionDenoiser (kernelDenoiser K) *ᵥ scPnpAdmmAuxIter K A b ρ x₀ y₀ z₀ k :=
  (admmStep_rel _ _ A b ρ (scPnpAdmmAuxIter_def K A b ρ x₀ y₀ z₀)
    fun j ↦ by rw [scPnpAdmmIter_succ, scPnpAdmmStep_def]).2.2.1 k
theorem scPnpAdmmAuxIter_succ_eq_affine (K : Matrix ι ι ℝ) (A : Matrix m ι ℝ) (b : m → ℝ) (ρ : ℝ)
    (x₀ y₀ z₀ : ι → ℝ) (k : ℕ) : scPnpAdmmAuxIter K A b ρ x₀ y₀ z₀ (k + 1) =
      scPnpAdmmOp K A ρ *ᵥ scPnpAdmmAuxIter K A b ρ x₀ y₀ z₀ k +
        ρ • ((1 + ρ • ((degreeMatrix K)⁻¹ * (Aᵀ * A)))⁻¹ *ᵥ ((degreeMatrix K)⁻¹ *ᵥ (Aᵀ *ᵥ b))) := by
  simpa [scPnpAdmmOp_def, scAdmmCompOp_def, scAdmmForwardRefl_def] using
    (admmStep_rel (degreeMatrix K) (kernelDenoiser K) A b ρ (scPnpAdmmAuxIter_def K A b ρ x₀ y₀ z₀)
      fun j ↦ by rw [scPnpAdmmIter_succ, scPnpAdmmStep_def]).2.2.2.2 k
theorem dNorm_scPnpAdmmIter_snd_fst_sub_le {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K)
    (A : Matrix m ι ℝ) (b : m → ℝ) (ρ : ℝ) (x₀ y₀ z₀ : ι → ℝ) (k : ℕ) :
    dNorm (degreeMatrix K) ((scPnpAdmmIter K A b ρ x₀ y₀ z₀ (k + 2)).2.1 -
        (scPnpAdmmIter K A b ρ x₀ y₀ z₀ (k + 1)).2.1) ≤ dNorm (degreeMatrix K)
      (scPnpAdmmAuxIter K A b ρ x₀ y₀ z₀ (k + 1) - scPnpAdmmAuxIter K A b ρ x₀ y₀ z₀ k) := by
  rw [scPnpAdmmIter_snd_fst_eq_mulVec, scPnpAdmmIter_snd_fst_eq_mulVec, ← mulVec_sub]
  exact (dNorm_mulVec_le (degreeMatrix_posDef hK) (kernelDenoiser K) _).trans
    ((mul_le_mul_of_nonneg_right (dOpNorm_kernelDenoiser_le_one hK) (dNorm_nonneg _ _)).trans_eq
      (one_mul _))

/-- Global linear convergence transfer for **Sc-PnP-ADMM** when $\|R_s\|_D < 1$. -/
theorem convergesLinearly_scPnpAdmmIter_of_dOpNorm_lt_one {K : Matrix ι ι ℝ}
    (hK : IsKernelMatrix K) (A : Matrix m ι ℝ) (b : m → ℝ) (ρ : ℝ) (x₀ y₀ z₀ : ι → ℝ)
    (hR : dOpNorm (degreeMatrix K) (scPnpAdmmOp K A ρ) < 1) :
    let h_s :=
      ρ • ((1 + ρ • ((degreeMatrix K)⁻¹ * (Aᵀ * A)))⁻¹ *ᵥ ((degreeMatrix K)⁻¹ *ᵥ (Aᵀ *ᵥ b)))
    let seq := scPnpAdmmIter K A b ρ x₀ y₀ z₀
    (∃! u_star : ι → ℝ, scPnpAdmmOp K A ρ *ᵥ u_star + h_s = u_star) ∧
      (∀ u_star : ι → ℝ, scPnpAdmmOp K A ρ *ᵥ u_star + h_s = u_star →
        Filter.Tendsto (scPnpAdmmAuxIter K A b ρ x₀ y₀ z₀) Filter.atTop (nhds u_star) ∧
        Filter.Tendsto seq Filter.atTop (nhds (kernelDenoiser K *ᵥ u_star,
          kernelDenoiser K *ᵥ u_star, (1 - kernelDenoiser K) *ᵥ u_star))) ∧
      AdmmSeqLinearly (dNorm (degreeMatrix K)) seq := by
  simpa [scPnpAdmmOp_def, scAdmmCompOp_def, scAdmmForwardRefl_def] using
    admm_dr_transfer (degreeMatrix_posDef hK) (kernelDenoiser K) A b ρ
      (scPnpAdmmAuxIter_def K A b ρ x₀ y₀ z₀)
      (fun k ↦ by rw [scPnpAdmmIter_succ, scPnpAdmmStep_def])
      (by simpa [scPnpAdmmOp_def, scAdmmCompOp_def, scAdmmForwardRefl_def] using hR)

/-- Primal-dual relations and Douglas–Rachford affine recursion $u_{k+1} = R u_k + h$ for
unscaled **PnP-ADMM**. -/
theorem pnpAdmmAuxIter_succ_eq_affine (W : Matrix ι ι ℝ) (A : Matrix m ι ℝ) (b : m → ℝ) (ρ : ℝ)
    (x₀ y₀ z₀ : ι → ℝ) (k : ℕ) :
    (pnpAdmmIter W A b ρ x₀ y₀ z₀ (k + 1)).2.1 = W *ᵥ pnpAdmmAuxIter W A b ρ x₀ y₀ z₀ k ∧
      (pnpAdmmIter W A b ρ x₀ y₀ z₀ (k + 1)).2.2 = (1 - W) *ᵥ pnpAdmmAuxIter W A b ρ x₀ y₀ z₀ k ∧
      pnpAdmmAuxIter W A b ρ x₀ y₀ z₀ (k + 1) = pnpAdmmOp W A ρ *ᵥ
        pnpAdmmAuxIter W A b ρ x₀ y₀ z₀ k + ρ • ((1 + ρ • (Aᵀ * A))⁻¹ *ᵥ (Aᵀ *ᵥ b)) := by
  have hrel := admmStep_rel 1 W A b ρ (pnpAdmmAuxIter_def W A b ρ x₀ y₀ z₀)
    fun j ↦ by rw [pnpAdmmIter_succ, pnpAdmmStep_def]
  exact ⟨hrel.1 k, hrel.2.1 k, by
    simpa [inv_one, one_mul, Matrix.one_mul, one_mulVec, pnpAdmmOp_def, admmCompOp_def,
      admmForwardRefl_def] using hrel.2.2.2.2 k⟩

/-- Global linear convergence transfer for unscaled **PnP-ADMM** when $\|R\|_2 < 1$ (valid for
any matrix $W$ on $\mathbb{R}^n$, without requiring $\|W\|_2 \le 1$). -/
theorem convergesLinearly_pnpAdmmIter_of_opNorm_lt_one (W : Matrix ι ι ℝ) (A : Matrix m ι ℝ)
    (b : m → ℝ) (ρ : ℝ) (x₀ y₀ z₀ : ι → ℝ) (hR : ‖pnpAdmmOp W A ρ‖ < 1) :
    let h := ρ • ((1 + ρ • (Aᵀ * A))⁻¹ *ᵥ (Aᵀ *ᵥ b))
    let seq := pnpAdmmIter W A b ρ x₀ y₀ z₀
    (∃! u_star : ι → ℝ, pnpAdmmOp W A ρ *ᵥ u_star + h = u_star) ∧
      (∀ u_star : ι → ℝ, pnpAdmmOp W A ρ *ᵥ u_star + h = u_star →
        Filter.Tendsto (pnpAdmmAuxIter W A b ρ x₀ y₀ z₀) Filter.atTop (nhds u_star) ∧
        Filter.Tendsto seq Filter.atTop (nhds (W *ᵥ u_star, W *ᵥ u_star, (1 - W) *ᵥ u_star))) ∧
      AdmmSeqLinearly (fun v ↦ ‖WithLp.toLp 2 v‖) seq := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing; rw [← dOpNorm_one_matrix] at hR
  simpa [inv_one, one_mul, Matrix.one_mul, one_mulVec, pnpAdmmOp_def, admmCompOp_def,
    admmForwardRefl_def, funext dNorm_one_matrix] using
    admm_dr_transfer PosDef.one W A b ρ (pnpAdmmAuxIter_def W A b ρ x₀ y₀ z₀)
      (fun k ↦ by rw [pnpAdmmIter_succ, pnpAdmmStep_def])
      (by simpa [inv_one, one_mul, Matrix.one_mul, pnpAdmmOp_def, admmCompOp_def,
        admmForwardRefl_def] using hR)

end DouglasRachfordReduction

/-! ### 3. Spectral & Fixed-Point Properties of Forward Step Operators (`eq:defH`–`eq:sim2`) -/

section ForwardStepOperators

private theorem inv_posDef_mul_gram_mulVec_eq_zero_iff {m ι : Type*} [Fintype m] [Fintype ι]
    [DecidableEq ι] {D : Matrix ι ι ℝ} (hD : D.PosDef) (A : Matrix m ι ℝ) (x : ι → ℝ) :
    (D⁻¹ * (Aᵀ * A)) *ᵥ x = 0 ↔ A *ᵥ x = 0 := by
  have h0 : (D⁻¹ * (Aᵀ * A)) *ᵥ x = 0 ↔ (Aᵀ * A) *ᵥ x = 0 :=
    ⟨fun h ↦ by simpa [mulVec_mulVec, ← mul_assoc,
        mul_nonsing_inv D ((isUnit_iff_isUnit_det D).mp hD.isUnit)] using congr_arg (D *ᵥ ·) h,
      fun h ↦ by rw [← mulVec_mulVec, h, mulVec_zero]⟩
  refine h0.trans ⟨fun h1 ↦ ?_, fun hAx ↦ by rw [← mulVec_mulVec, hAx, mulVec_zero]⟩
  exact congr_arg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp (show
    ‖WithLp.toLp 2 (A *ᵥ x)‖ ^ 2 = 0 by
      rw [norm_toLp_sq, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h1,
        zero_dotProduct])))

private theorem norm_mulVec_sq_le_dInner_diagonal {m ι : Type*} [Fintype m] [Fintype ι]
    [DecidableEq ι] {d : ι → ℝ} (hd : ∀ i, 1 ≤ d i) {A : Matrix m ι ℝ} (hA : ‖A‖ ≤ 1)
    (v : ι → ℝ) : ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 ≤ dInner (diagonal d) v v := by
  have hv : ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ ‖WithLp.toLp 2 v‖ := by
    simpa using (A.l2_opNorm_mulVec (WithLp.toLp 2 v)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hA)
  calc ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 ≤ ‖WithLp.toLp 2 v‖ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hv
    _ = ∑ i, v i ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ i, d i * v i * v i := Finset.sum_le_sum fun i _ ↦ by nlinarith [hd i, sq_nonneg (v i)]
    _ = dInner (diagonal d) v v := (dInner_diagonal d v v).symm

private theorem diagonal_scaled_gram_and_refl {m ι : Type*} [Fintype m] [Fintype ι]
    [DecidableEq ι] {d : ι → ℝ} (hd : ∀ i, 1 ≤ d i) (A : Matrix m ι ℝ) : let D := diagonal d
    (‖A‖ ≤ 1 → spectrum ℝ (D⁻¹ * (Aᵀ * A)) ⊆ Set.Icc 0 1) ∧
      ∀ {ρ : ℝ}, 0 ≤ ρ → (D * ((2 : ℝ) • (1 + ρ • (D⁻¹ * (Aᵀ * A)))⁻¹ - 1)).IsSymm ∧
        (‖A‖ ≤ 1 → 0 < ρ →
          spectrum ℝ ((2 : ℝ) • (1 + ρ • (D⁻¹ * (Aᵀ * A)))⁻¹ - 1) ⊆
            Set.Icc ((1 - ρ) / (1 + ρ)) 1) := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  have hD_pd : (diagonal d).PosDef := posDef_diagonal_iff.mpr fun i ↦ lt_of_lt_of_le one_pos (hd i)
  have hDu := (isUnit_iff_isUnit_det _).mp hD_pd.isUnit
  have hAA : (Aᵀ * A).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A
  have hgram_sq : ∀ x : ι → ℝ, x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = ‖WithLp.toLp 2 (A *ᵥ x)‖ ^ 2 := fun x ↦ by
    rw [norm_toLp_sq, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
  let D := diagonal d; let E := D⁻¹ * (Aᵀ * A)
  refine ⟨fun hA μ hμ ↦ ?_, fun {ρ} hρ ↦ ?_⟩
  · rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hDeq : (Aᵀ * A) *ᵥ v = μ • (D *ᵥ v) := by
      simpa [E, mulVec_mulVec, ← mul_assoc, mul_nonsing_inv D hDu, one_mul, mulVec_smul] using
        congr_arg (D *ᵥ ·) (by simpa using hv.apply_eq_smul : E *ᵥ v = μ • v)
    have ha := dInner_self_pos hD_pd hv.2
    have hsq : μ * dInner D v v = ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 := by
      rw [← hgram_sq, hDeq, dotProduct_smul, smul_eq_mul, ← dInner_def]
    have hle := hsq ▸ norm_mulVec_sq_le_dInner_diagonal hd hA v
    exact ⟨by nlinarith [sq_nonneg ‖WithLp.toLp 2 (A *ᵥ v)‖], by nlinarith⟩
  · let M := 1 + ρ • E; let Q := D + ρ • (Aᵀ * A)
    have hQp := hD_pd.add_posSemidef (hAA.smul hρ)
    have hQu := (isUnit_iff_isUnit_det Q).mp hQp.isUnit
    have hDM : D * M = Q := by
      dsimp only [M, Q, E]; rw [mul_add, mul_one, mul_smul_comm, ← mul_assoc,
        mul_nonsing_inv D hDu, one_mul]
    have hMu : IsUnit M.det := isUnit_of_mul_isUnit_right <| by rw [← det_mul, hDM]; exact hQu
    have hDT : Dᵀ = D := diagonal_transpose d
    have hMi : M⁻¹ = Q⁻¹ * D := inv_eq_right_inv <| by
      rw [show M = D⁻¹ * Q by rw [← hDM, ← mul_assoc, nonsing_inv_mul D hDu, one_mul], ← mul_assoc,
        mul_assoc D⁻¹ Q Q⁻¹, mul_nonsing_inv Q hQu, mul_one, nonsing_inv_mul D hDu]
    have hDMi : (D * M⁻¹).IsSymm := by
      have hQT : Qᵀ = Q := hQp.isHermitian
      rw [hMi, ← mul_assoc, IsSymm, transpose_mul, transpose_mul, transpose_nonsing_inv, hQT, hDT,
        mul_assoc]
    refine ⟨by rw [mul_sub, mul_smul_comm, mul_one, IsSymm, transpose_sub, transpose_smul,
        hDMi.eq, hDT], fun hA hρp ξ hξ ↦ ?_⟩
    rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hξ
    obtain ⟨v, hv⟩ := hξ.exists_hasEigenvector
    have hMv : (2 : ℝ) • v = (ξ + 1) • (M *ᵥ v) := by
      have hv_eq : ((2 : ℝ) • M⁻¹ - 1) *ᵥ v = ξ • v := by
        rw [← toLin'_apply]; exact hv.apply_eq_smul
      rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_iff_eq_add,
        show ξ • v + v = (ξ + 1) • v by rw [add_smul, one_smul]] at hv_eq
      simpa [mulVec_smul, mulVec_mulVec, mul_nonsing_inv M hMu] using congr_arg (M *ᵥ ·) hv_eq
    have h2 : 2 * dInner D v v = (ξ + 1) * (dInner D v v + ρ * ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2) := by
      have hDMv : dInner D v (M *ᵥ v) = dInner D v v + ρ * ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 := by
        rw [dInner_def, mulVec_mulVec, hDM]; dsimp only [Q]
        simp [dInner_def, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, hgram_sq]
      simpa [dInner_smul_right, hDMv] using congr_arg (dInner D v) hMv
    have ha := dInner_self_pos hD_pd hv.2
    have hsnn : 0 ≤ ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 := sq_nonneg _
    have hsle := norm_mulVec_sq_le_dInner_diagonal hd hA v
    have hξ1 : 0 < ξ + 1 := by by_contra hle; nlinarith [mul_nonneg hρp.le hsnn]
    exact ⟨(div_le_iff₀ (by linarith)).mpr (by nlinarith [mul_le_mul_of_nonneg_left hsle hρp.le]),
      by nlinarith [mul_nonneg hρp.le hsnn]⟩

private theorem forward_refl_mulVec_eq_self_iff {m ι : Type*} [Fintype m] [Fintype ι]
    [DecidableEq ι] {D : Matrix ι ι ℝ} (hD : D.PosDef) (A : Matrix m ι ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (x : ι → ℝ) : ((2 : ℝ) • (1 + ρ • (D⁻¹ * (Aᵀ * A)))⁻¹ - 1) *ᵥ x = x ↔ A *ᵥ x = 0 := by
  let M : Matrix ι ι ℝ := 1 + ρ • (D⁻¹ * (Aᵀ * A))
  have hM_det := isUnit_one_add_smul_inv_mul_transpose_mul_self_det hD A hρ.le
  have h2 : ((2 : ℝ) • M⁻¹ - 1) *ᵥ x = x ↔ M⁻¹ *ᵥ x = x := by
    rw [sub_mulVec, smul_mulVec, one_mulVec]
    refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩ <;>
      have hi := congr_fun h i <;> simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢ <;>
      linarith
  have hM : M⁻¹ *ᵥ x = x ↔ M *ᵥ x = x :=
    ⟨fun h ↦ by simpa [mulVec_mulVec, mul_nonsing_inv M hM_det] using (congr_arg (M *ᵥ ·) h).symm,
      fun h ↦ by simpa [mulVec_mulVec, nonsing_inv_mul M hM_det] using
        (congr_arg (M⁻¹ *ᵥ ·) h).symm⟩
  rw [h2, hM]; change (1 + ρ • (D⁻¹ * (Aᵀ * A))) *ᵥ x = x ↔ A *ᵥ x = 0
  rw [add_mulVec, one_mulVec, smul_mulVec, add_eq_left, smul_eq_zero,
    inv_posDef_mul_gram_mulVec_eq_zero_iff hD A x]; simp [hρ.ne']

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]

/-- Symmetry of $D G_s$, spectral bounds on $D^{-1}A^\top A$ and $G_s$, and fixed points
$\mathrm{fix}(G_s) = \mathcal{N}(A)$. -/
theorem degreeMatrix_mul_scGradOp_isSymm {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K)
    (A : Matrix m ι ℝ) (γ : ℝ) : (degreeMatrix K * scGradOp K A γ).IsSymm := by
  rw [scGradOp_def, mul_sub, mul_one, mul_smul_comm, ← mul_assoc,
    mul_nonsing_inv _ (isUnit_degreeMatrix_det hK), one_mul]
  change (_ - _)ᵀ = _; rw [transpose_sub, degreeMatrix_def, diagonal_transpose, transpose_smul,
    transpose_mul, transpose_transpose]
theorem spectrum_inv_degreeMatrix_mul_transpose_mul_self_subset_Icc {K : Matrix ι ι ℝ}
    (hK : IsKernelMatrix K) {A : Matrix m ι ℝ} (hA : ‖A‖ ≤ 1) :
    spectrum ℝ ((degreeMatrix K)⁻¹ * (Aᵀ * A)) ⊆ Set.Icc 0 1 := by
  rw [degreeMatrix_def]; exact (diagonal_scaled_gram_and_refl (one_le_degreeVec hK) A).1 hA
theorem spectrum_scGradOp_subset_Ioc_norm {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K)
    {A : Matrix m ι ℝ} (hA : ‖A‖ ≤ 1) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    spectrum ℝ (scGradOp K A γ) ⊆ Set.Ioc (-1) 1 := by
  intro lam hlam; let E : Matrix ι ι ℝ := (degreeMatrix K)⁻¹ * (Aᵀ * A)
  have hmem : (1 - lam) / γ ∈ spectrum ℝ E := by
    rw [spectrum.mem_iff, scGradOp_def] at hlam; rw [spectrum.mem_iff]; intro hunit; apply hlam
    rw [show algebraMap ℝ (Matrix ι ι ℝ) lam - (1 - γ • E) = algebraMap ℝ (Matrix ι ι ℝ) (-γ) *
        (algebraMap ℝ (Matrix ι ι ℝ) ((1 - lam) / γ) - E) by
      simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_sub, smul_smul]
      rw [show (-γ) * ((1 - lam) / γ) = lam - 1 by field_simp [hγ.1.ne']; ring]
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring]
    exact ((isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hγ.1.ne')).map _).mul hunit
  obtain ⟨h0, h1⟩ := spectrum_inv_degreeMatrix_mul_transpose_mul_self_subset_Icc hK hA hmem
  have hnn := mul_nonneg hγ.1.le h0; rw [mul_div_cancel₀ _ hγ.1.ne'] at hnn
  have hle : 1 - lam ≤ γ := ((div_le_iff₀ hγ.1).mp h1).trans_eq (one_mul γ)
  exact ⟨by linarith [hγ.2], by linarith⟩
theorem scGradOp_mulVec_eq_self_iff {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K)
    (A : Matrix m ι ℝ) {γ : ℝ} (hγ : γ ≠ 0) (x : ι → ℝ) :
    scGradOp K A γ *ᵥ x = x ↔ A *ᵥ x = 0 := by
  rw [scGradOp_def, sub_mulVec, one_mulVec, smul_mulVec, sub_eq_self, smul_eq_zero,
    inv_posDef_mul_gram_mulVec_eq_zero_iff (degreeMatrix_posDef hK) A x]; simp [hγ]

/-- Symmetry, spectrum `[(1 - ρ)/(1 + ρ), 1]`, and fixed points of `scAdmmForwardRefl` and
`admmForwardRefl`. -/
theorem degreeMatrix_mul_scAdmmForwardRefl_isSymm {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K)
    (A : Matrix m ι ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (degreeMatrix K * scAdmmForwardRefl K A ρ).IsSymm := by
  rw [degreeMatrix_def, scAdmmForwardRefl_def, degreeMatrix_def]
  exact ((diagonal_scaled_gram_and_refl (one_le_degreeVec hK) A).2 hρ).1
theorem spectrum_scAdmmForwardRefl_subset_Icc_norm {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K)
    {A : Matrix m ι ℝ} (hA : ‖A‖ ≤ 1) {ρ : ℝ} (hρ : 0 < ρ) :
    spectrum ℝ (scAdmmForwardRefl K A ρ) ⊆ Set.Icc ((1 - ρ) / (1 + ρ)) 1 := by
  rw [scAdmmForwardRefl_def, degreeMatrix_def]
  exact ((diagonal_scaled_gram_and_refl (one_le_degreeVec hK) A).2 hρ.le).2 hA hρ
private theorem icc_div_subset_Ioc {ρ : ℝ} (hρ : 0 < ρ) :
    Set.Icc ((1 - ρ) / (1 + ρ)) 1 ⊆ Set.Ioc (-1) 1 := fun _ ⟨hlo, hhi⟩ ↦
  ⟨((lt_div_iff₀ (by linarith)).mpr (by linarith)).trans_le hlo, hhi⟩
theorem scAdmmForwardRefl_mulVec_eq_self_iff {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K)
    (A : Matrix m ι ℝ) {ρ : ℝ} (hρ : 0 < ρ) (x : ι → ℝ) :
    scAdmmForwardRefl K A ρ *ᵥ x = x ↔ A *ᵥ x = 0 := by
  rw [scAdmmForwardRefl_def]; exact forward_refl_mulVec_eq_self_iff (degreeMatrix_posDef hK) A hρ x
theorem admmForwardRefl_isSymm (A : Matrix m ι ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (admmForwardRefl A ρ).IsSymm := by
  simpa [diagonal_one, admmForwardRefl_def] using
    ((diagonal_scaled_gram_and_refl (d := fun _ : ι ↦ (1 : ℝ)) (fun _ ↦ le_rfl) A).2 hρ).1
theorem spectrum_admmForwardRefl_subset_Icc_norm {A : Matrix m ι ℝ} (hA : ‖A‖ ≤ 1) {ρ : ℝ}
    (hρ : 0 < ρ) : spectrum ℝ (admmForwardRefl A ρ) ⊆ Set.Icc ((1 - ρ) / (1 + ρ)) 1 := by
  simpa [diagonal_one, admmForwardRefl_def] using
    ((diagonal_scaled_gram_and_refl (d := fun _ : ι ↦ (1 : ℝ)) (fun _ ↦ le_rfl) A).2 hρ.le).2 hA hρ
theorem admmForwardRefl_mulVec_eq_self_iff (A : Matrix m ι ℝ) {ρ : ℝ} (hρ : 0 < ρ) (x : ι → ℝ) :
    admmForwardRefl A ρ *ᵥ x = x ↔ A *ᵥ x = 0 := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  simpa [admmForwardRefl_def] using forward_refl_mulVec_eq_self_iff PosDef.one A hρ x

end ForwardStepOperators

/-! ### 4. Contractivity and Linear Convergence of Sc-PnP-ISTA (`thm:pnpsistactr`) -/

section ScPnpIstaConvergence

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]

/-- Under `HasRNP`, $\|A\|_2 \le 1$, and $\gamma \in (0, 2)$, $\|P_s\|_D < 1$
(`thm:pnpsistactr`). -/
theorem dOpNorm_scPnpIstaOp_lt_one_of_hasRNP {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K)
    {A : Matrix m ι ℝ} (hA : ‖A‖ ≤ 1) (hRNP : HasRNP A (kernelDenoiser K)) {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) : dOpNorm (degreeMatrix K) (scPnpIstaOp K A γ) < 1 := by
  rw [scPnpIstaOp_def]; exact dOpNorm_mul_lt_one_of_disjoint_fixedPoints (degreeMatrix_posDef hK)
    (by rw [degreeMatrix_mul_kernelDenoiser hK]; exact hK.isSymm) (degreeMatrix_mul_scGradOp_isSymm
      hK A γ) ((spectrum_kernelDenoiser_subset_Icc hK).trans fun _ ⟨h0, h1⟩ ↦ ⟨by linarith, h1⟩)
    (spectrum_scGradOp_subset_Ioc_norm hK hA hγ)
    fun x hW hG ↦ hasRNP_iff.mp hRNP x ((scGradOp_mulVec_eq_self_iff hK A hγ.1.ne' x).mp hG) hW

/-- Combined contractivity $\|P_s\|_D < 1$, unique fixed point, and global linear convergence
statement for **Sc-PnP-ISTA**. -/
abbrev ScPnpIstaLinearly (K : Matrix ι ι ℝ) (A : Matrix m ι ℝ) (b : m → ℝ) (γ : ℝ)
    (x₀ : ι → ℝ) : Prop :=
  let it := scPnpIstaIter K A b γ x₀
  dOpNorm (degreeMatrix K) (scPnpIstaOp K A γ) < 1 ∧
    (∃! x_star : ι → ℝ, scPnpIstaStep K A b γ x_star = x_star) ∧
    (∀ x_star : ι → ℝ, scPnpIstaStep K A b γ x_star = x_star →
      Filter.Tendsto it Filter.atTop (nhds x_star)) ∧
    ConvergesLinearlyInNorm (dNorm (degreeMatrix K)) it ∧ ConvergesLinearly it

/-- Whenever $\|P_s\|_D < 1$, **Sc-PnP-ISTA** admits a unique fixed point $x_*$ and converges
linearly to $x_*$ from any $x_0$. -/
theorem scPnpIsta_linearConvergence_of_dOpNorm_lt_one {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K)
    (A : Matrix m ι ℝ) (b : m → ℝ) (γ : ℝ) (x₀ : ι → ℝ)
    (hP : dOpNorm (degreeMatrix K) (scPnpIstaOp K A γ) < 1) :
    (∃! x_star : ι → ℝ, scPnpIstaStep K A b γ x_star = x_star) ∧
      (∀ x_star : ι → ℝ, scPnpIstaStep K A b γ x_star = x_star →
        Filter.Tendsto (scPnpIstaIter K A b γ x₀) Filter.atTop (nhds x_star)) ∧
      ConvergesLinearlyInNorm (dNorm (degreeMatrix K)) (scPnpIstaIter K A b γ x₀) ∧
      ConvergesLinearly (scPnpIstaIter K A b γ x₀) := by
  have hD := degreeMatrix_posDef hK
  let q_s := γ • (kernelDenoiser K *ᵥ ((degreeMatrix K)⁻¹ *ᵥ (Aᵀ *ᵥ b)))
  have hstep : ∀ y, scPnpIstaStep K A b γ y = y ↔ scPnpIstaOp K A γ *ᵥ y + q_s = y :=
    fun y ↦ by rw [scPnpIstaStep_eq_affine]
  have hiter := scPnpIstaIter_succ_eq_affine K A b γ x₀
  exact ⟨by simpa [hstep] using existsUnique_fixedPoint_of_dOpNorm_lt_one hD q_s hP,
    fun x_star hx ↦ tendsto_affine_iter_of_dOpNorm_lt_one hD hiter ((hstep x_star).mp hx) hP,
    convergesLinearlyInNorm_of_dOpNorm_lt_one hD hiter hP,
    convergesLinearly_of_dOpNorm_lt_one hD hiter hP⟩

/-- **Theorem 3 (`thm:pnpsistactr`)**: **Sc-PnP-ISTA** contractivity $\|P_s\|_D < 1$ and linear
convergence under `HasRNP`, inpainting, deblurring (nonempty domain), and superresolution. -/
theorem scPnpIsta_linearConvergence_of_hasRNP {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K)
    {A : Matrix m ι ℝ} (hA : ‖A‖ ≤ 1) (hRNP : HasRNP A (kernelDenoiser K))
    (b : m → ℝ) (x₀ : ι → ℝ) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    ScPnpIstaLinearly K A b γ x₀ :=
  let hP := dOpNorm_scPnpIstaOp_lt_one_of_hasRNP hK hA hRNP hγ
  ⟨hP, scPnpIsta_linearConvergence_of_dOpNorm_lt_one hK A b γ x₀ hP⟩
theorem scPnpIsta_linearConvergence_of_inpainting {K A : Matrix ι ι ℝ} (hK : IsKernelMatrix K)
    (hA : IsInpaintingMatrix A) (b x₀ : ι → ℝ) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    ScPnpIstaLinearly K A b γ x₀ :=
  scPnpIsta_linearConvergence_of_hasRNP hK (norm_inpainting_le_one hA)
    (hasRNP_inpainting_of_isKernelMatrix hA hK) b x₀ hγ
theorem scPnpIsta_linearConvergence_of_blur [Nonempty ι] {K B : Matrix ι ι ℝ}
    (hK : IsKernelMatrix K) (hB : IsBlurMatrix B) (b x₀ : ι → ℝ) {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) : ScPnpIstaLinearly K B b γ x₀ :=
  scPnpIsta_linearConvergence_of_hasRNP hK (norm_blur_le_one hB)
    (hasRNP_blur_of_isKernelMatrix hB hK) b x₀ hγ
theorem scPnpIsta_linearConvergence_of_superresolution {K : Matrix ι ι ℝ} {A : Matrix m ι ℝ}
    (hK : IsKernelMatrix K) (hA : IsSuperresolutionMatrix A) (b : m → ℝ) (x₀ : ι → ℝ) {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) : ScPnpIstaLinearly K A b γ x₀ :=
  scPnpIsta_linearConvergence_of_hasRNP hK (norm_superresolution_le_one hA)
    (hasRNP_superresolution_of_isKernelMatrix hA hK) b x₀ hγ

end ScPnpIstaConvergence

/-! ### 5. Contractivity and Linear Convergence of ADMM & Singular Extension (`thm:pnpadmmctr`) -/

section AdmmContractionAndSingularExtension

/-- Averaged-operator contraction $\|\frac{1}{2}(I + F V)\| < 1$ when
$\sigma(F) \subseteq (-1, 1]$, $\sigma(V) \subseteq [-1, 1]$, and
$\mathrm{fix}(F) \cap \mathrm{fix}(V) = \{0\}$ (`rmk:invertibleW`). -/
theorem norm_half_id_add_comp_lt_one_of_disjoint_fixedPoints {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F V : E →L[ℝ] E} (hF : IsSelfAdjoint F)
    (hV : IsSelfAdjoint V) (hF_spec : spectrum ℝ F ⊆ Set.Ioc (-1) 1)
    (hV_spec : spectrum ℝ V ⊆ Set.Icc (-1) 1) (hfix : ∀ x : E, F x = x → V x = x → x = 0) :
    ‖(1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ E + F.comp V)‖ < 1 := by
  let R : E →L[ℝ] E := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ E + F.comp V)
  have hstrict : ∀ u : E, u ≠ 0 → ‖R u‖ < ‖u‖ := fun u hu ↦ by
    let y : E := F (V u)
    have hVu : ‖V u‖ ≤ ‖u‖ := norm_apply_le_of_spectrum_subset_Icc hV hV_spec u
    have hyV : ‖y‖ ≤ ‖V u‖ :=
      norm_apply_le_of_spectrum_subset_Icc hF (hF_spec.trans Set.Ioc_subset_Icc_self) (V u)
    have hRu_eq : ‖R u‖ = (1 / 2 : ℝ) * ‖u + y‖ := by
      change ‖(1 / 2 : ℝ) • (u + y)‖ = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine lt_of_le_of_ne (by rw [hRu_eq]; linarith [norm_add_le u y, hyV.trans hVu])
      fun heq ↦ hu ?_
    have hpar : ‖u + y‖ ^ 2 + ‖u - y‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
      have h1 := norm_add_sq_real u y; have h2 := norm_add_sq_real u (-y)
      rw [← sub_eq_add_neg, inner_neg_right, norm_neg] at h2; linarith
    have hsum : ‖u + y‖ = 2 * ‖u‖ := by linarith
    have hysq : ‖y‖ ^ 2 ≤ ‖u‖ ^ 2 := (sq_le_sq₀ (norm_nonneg y) (norm_nonneg u)).mpr (hyV.trans hVu)
    have hsub0 : ‖u - y‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖u - y‖, show ‖u + y‖ ^ 2 = 4 * ‖u‖ ^ 2 by rw [hsum]; ring]
    have huy : y = u := (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub0))).symm
    have hFV_eq : F (V u) = V u := (norm_apply_eq_iff_mem_fixedPoints hF hF_spec (V u)).mp
      (le_antisymm hyV (hVu.trans_eq (congr_arg norm huy.symm)))
    exact hfix u (hFV_eq.symm.trans huy ▸ huy) (hFV_eq.symm.trans huy)
  change ‖R‖ < 1; rcases subsingleton_or_nontrivial E with _ | _
  · rw [Subsingleton.elim R 0, norm_zero]; exact one_pos
  · obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) R.continuous.norm.continuousOn
    have hx₀_norm : ‖x₀‖ = 1 := by simpa using hx₀_mem
    refine lt_of_le_of_lt (R.opNorm_le_bound (norm_nonneg _) fun x ↦ ?_)
      (by simpa [hx₀_norm] using hstrict x₀ (by rintro rfl; simp at hx₀_norm))
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      exact ((inv_mul_le_iff₀ hx_pos).mp (by
        simpa [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm] using
          hx₀_max (by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
              inv_mul_cancel₀ hx_pos.ne'] : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1))).trans_eq
        (mul_comm _ _)

/-- Matrix-level $D$-norm contraction $\|\frac{1}{2}(I + F V)\|_D < 1$ (`rmk:invertibleW`). -/
theorem dOpNorm_half_one_add_mul_lt_one_of_disjoint_fixedPoints {ι : Type*} [Fintype ι]
    [DecidableEq ι] {D F V : Matrix ι ι ℝ} (hD : D.PosDef) (hDF : (D * F).IsSymm)
    (hDV : (D * V).IsSymm) (hF_spec : spectrum ℝ F ⊆ Set.Ioc (-1) 1)
    (hV_spec : spectrum ℝ V ⊆ Set.Icc (-1) 1)
    (hfix : ∀ x : ι → ℝ, F *ᵥ x = x → V *ᵥ x = x → x = 0) :
    dOpNorm D ((1 / 2 : ℝ) • (1 + F * V)) < 1 := by
  have _ : Fact D.PosDef := ⟨hD⟩
  rw [dOpNorm_eq_norm_toQuadraticCLM, toQuadraticCLM_smul, toQuadraticCLM_add, toQuadraticCLM_one,
    toQuadraticCLM_mul]
  refine norm_half_id_add_comp_lt_one_of_disjoint_fixedPoints
    ((isSelfAdjoint_toQuadraticCLM_iff D F).mpr hDF)
    ((isSelfAdjoint_toQuadraticCLM_iff D V).mpr hDV)
    (by rwa [spectrum_toQuadraticCLM]) (by rwa [spectrum_toQuadraticCLM]) fun x hFx hVx ↦ ?_
  ext i; simp [hfix x.ofQuadratic (by simpa [QuadraticSpace.ext_iff] using hFx)
    (by simpa [QuadraticSpace.ext_iff] using hVx)]

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]

/-- Triangle-inequality bounds $\|R_s\|_D \le \frac{1}{2}(1 + \|J_s\|_D)$ and
$\|R\|_2 \le \frac{1}{2}(1 + \|J\|_2)$ (`L578–580`, `L718`). -/
theorem dOpNorm_scPnpAdmmOp_le [Nonempty ι] {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K)
    (A : Matrix m ι ℝ) (ρ : ℝ) : dOpNorm (degreeMatrix K) (scPnpAdmmOp K A ρ) ≤
      (1 / 2 : ℝ) * (1 + dOpNorm (degreeMatrix K) (scAdmmCompOp K A ρ)) := by
  have hD := degreeMatrix_posDef hK
  rw [scPnpAdmmOp_def, dOpNorm_smul hD, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith [dOpNorm_id hD, dOpNorm_add_le hD 1 (scAdmmCompOp K A ρ)]
theorem norm_pnpAdmmOp_le [Nonempty ι] (W : Matrix ι ι ℝ) (A : Matrix m ι ℝ) (ρ : ℝ) :
    ‖pnpAdmmOp W A ρ‖ ≤ (1 / 2 : ℝ) * (1 + ‖admmCompOp W A ρ‖) := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  rw [← dOpNorm_one_matrix, ← dOpNorm_one_matrix, pnpAdmmOp_def, dOpNorm_smul PosDef.one,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith [dOpNorm_id (PosDef.one : (1 : Matrix ι ι ℝ).PosDef),
    dOpNorm_add_le PosDef.one 1 (admmCompOp W A ρ)]

/-- Contractivity $\|J_s\|_D < 1$ (invertible $W$, `thm:pnpadmmctr`) and general contractivity
$\|R_s\|_D < 1$ (any kernel denoiser, `rmk:invertibleW`) of **Sc-PnP-ADMM**. -/
theorem dOpNorm_scAdmmCompOp_lt_one_of_hasRNP {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K)
    (hdet : IsUnit (kernelDenoiser K).det) {A : Matrix m ι ℝ} (hA : ‖A‖ ≤ 1)
    (hRNP : HasRNP A (kernelDenoiser K)) {ρ : ℝ} (hρ : 0 < ρ) :
    dOpNorm (degreeMatrix K) (scAdmmCompOp K A ρ) < 1 := by
  have hD := degreeMatrix_posDef hK; have _ : Fact (degreeMatrix K).PosDef := ⟨hD⟩
  rw [scAdmmCompOp_def]; exact dOpNorm_mul_lt_one_of_disjoint_fixedPoints hD
    (degreeMatrix_mul_scAdmmForwardRefl_isSymm hK A hρ.le)
    ((isSelfAdjoint_toQuadraticCLM_iff _ _).mp (isSelfAdjoint_reflectionDenoiser_kernelDenoiser hK))
    ((spectrum_scAdmmForwardRefl_subset_Icc_norm hK hA hρ).trans (icc_div_subset_Ioc hρ))
    (spectrum_reflectionDenoiser_kernelDenoiser_subset_Ioc hK hdet)
    fun x hF hV ↦ hasRNP_iff.mp hRNP x ((scAdmmForwardRefl_mulVec_eq_self_iff hK A hρ x).mp hF)
      ((reflectionDenoiser_mulVec_eq_self_iff _ x).mp hV)
theorem dOpNorm_scPnpAdmmOp_lt_one_of_hasRNP {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K)
    {A : Matrix m ι ℝ} (hA : ‖A‖ ≤ 1) (hRNP : HasRNP A (kernelDenoiser K)) {ρ : ℝ} (hρ : 0 < ρ) :
    dOpNorm (degreeMatrix K) (scPnpAdmmOp K A ρ) < 1 := by
  have hD := degreeMatrix_posDef hK; have _ : Fact (degreeMatrix K).PosDef := ⟨hD⟩
  rw [scPnpAdmmOp_def, scAdmmCompOp_def]
  exact dOpNorm_half_one_add_mul_lt_one_of_disjoint_fixedPoints hD
    (degreeMatrix_mul_scAdmmForwardRefl_isSymm hK A hρ.le)
    ((isSelfAdjoint_toQuadraticCLM_iff _ _).mp (isSelfAdjoint_reflectionDenoiser_kernelDenoiser hK))
    ((spectrum_scAdmmForwardRefl_subset_Icc_norm hK hA hρ).trans (icc_div_subset_Ioc hρ))
    (spectrum_reflectionDenoiser_kernelDenoiser_subset_Icc hK)
    fun x hF hV ↦ hasRNP_iff.mp hRNP x ((scAdmmForwardRefl_mulVec_eq_self_iff hK A hρ x).mp hF)
      ((reflectionDenoiser_mulVec_eq_self_iff _ x).mp hV)

/-- Combined contractivity $\|R_s\|_D < 1$ (plus $\|J_s\|_D < 1$ when $\det W \ne 0$) and global
linear convergence conclusions for **Sc-PnP-ADMM**. -/
abbrev ScPnpAdmmLinearly (K : Matrix ι ι ℝ) (A : Matrix m ι ℝ) (b : m → ℝ) (ρ : ℝ)
    (x₀ y₀ z₀ : ι → ℝ) : Prop :=
  let seq := scPnpAdmmIter K A b ρ x₀ y₀ z₀
  (IsUnit (kernelDenoiser K).det → dOpNorm (degreeMatrix K) (scAdmmCompOp K A ρ) < 1) ∧
    dOpNorm (degreeMatrix K) (scPnpAdmmOp K A ρ) < 1 ∧
    (∃ u_star : ι → ℝ, Filter.Tendsto seq Filter.atTop (nhds (kernelDenoiser K *ᵥ u_star,
      kernelDenoiser K *ᵥ u_star, (1 - kernelDenoiser K) *ᵥ u_star))) ∧
    AdmmSeqLinearly (dNorm (degreeMatrix K)) seq

/-- **Theorem 4 (`thm:pnpadmmctr`) & singular denoiser extension (`rmk:invertibleW`)**:
$\|J_s\|_D < 1$ (when $\det W \neq 0$), unconditional $\|R_s\|_D < 1$, and global linear convergence
of **Sc-PnP-ADMM** under `HasRNP`, inpainting, deblurring (nonempty domain), and superresolution
($\rho > 0$). -/
theorem scPnpAdmm_linearConvergence_of_hasRNP {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K)
    {A : Matrix m ι ℝ} (hA : ‖A‖ ≤ 1) (hRNP : HasRNP A (kernelDenoiser K))
    (b : m → ℝ) (x₀ y₀ z₀ : ι → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ScPnpAdmmLinearly K A b ρ x₀ y₀ z₀ :=
  let hR := dOpNorm_scPnpAdmmOp_lt_one_of_hasRNP hK hA hRNP hρ
  let h := convergesLinearly_scPnpAdmmIter_of_dOpNorm_lt_one hK A b ρ x₀ y₀ z₀ hR
  ⟨fun hd ↦ dOpNorm_scAdmmCompOp_lt_one_of_hasRNP hK hd hA hRNP hρ, hR,
    ⟨h.1.choose, (h.2.1 h.1.choose h.1.choose_spec.1).2⟩, h.2.2⟩
theorem scPnpAdmm_linearConvergence_of_inpainting {K A : Matrix ι ι ℝ} (hK : IsKernelMatrix K)
    (hA : IsInpaintingMatrix A) (b x₀ y₀ z₀ : ι → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ScPnpAdmmLinearly K A b ρ x₀ y₀ z₀ :=
  scPnpAdmm_linearConvergence_of_hasRNP hK (norm_inpainting_le_one hA)
    (hasRNP_inpainting_of_isKernelMatrix hA hK) b x₀ y₀ z₀ hρ
theorem scPnpAdmm_linearConvergence_of_blur [Nonempty ι] {K B : Matrix ι ι ℝ}
    (hK : IsKernelMatrix K) (hB : IsBlurMatrix B) (b x₀ y₀ z₀ : ι → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ScPnpAdmmLinearly K B b ρ x₀ y₀ z₀ :=
  scPnpAdmm_linearConvergence_of_hasRNP hK (norm_blur_le_one hB)
    (hasRNP_blur_of_isKernelMatrix hB hK) b x₀ y₀ z₀ hρ
theorem scPnpAdmm_linearConvergence_of_superresolution {K : Matrix ι ι ℝ} {A : Matrix m ι ℝ}
    (hK : IsKernelMatrix K) (hA : IsSuperresolutionMatrix A) (b : m → ℝ) (x₀ y₀ z₀ : ι → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) : ScPnpAdmmLinearly K A b ρ x₀ y₀ z₀ :=
  scPnpAdmm_linearConvergence_of_hasRNP hK (norm_superresolution_le_one hA)
    (hasRNP_superresolution_of_isKernelMatrix hA hK) b x₀ y₀ z₀ hρ

/-- General contractivity $\|R\|_2 < 1$ and global linear convergence of unscaled **PnP-ADMM** for
any symmetric denoiser (singular or invertible) under $\|A\|_2 \le 1$, `HasRNP`, and $\rho > 0$. -/
theorem norm_pnpAdmmOp_lt_one_of_hasRNP {W : Matrix ι ι ℝ} (hW : IsSymmetricDenoiser W)
    {A : Matrix m ι ℝ} (hA : ‖A‖ ≤ 1) (hRNP : HasRNP A W) {ρ : ℝ} (hρ : 0 < ρ) :
    ‖pnpAdmmOp W A ρ‖ < 1 := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  have hV_symm : (reflectionDenoiser W).IsSymm := by
    rw [reflectionDenoiser_def]; change ((2 : ℝ) • W - 1)ᵀ = (2 : ℝ) • W - 1
    rw [transpose_sub, transpose_smul, hW.isSymm.eq, transpose_one]
  rw [← dOpNorm_one_matrix, pnpAdmmOp_def, admmCompOp_def]
  exact dOpNorm_half_one_add_mul_lt_one_of_disjoint_fixedPoints PosDef.one
    (by simpa using admmForwardRefl_isSymm A hρ.le) (by simpa using hV_symm)
    ((spectrum_admmForwardRefl_subset_Icc_norm hA hρ).trans (icc_div_subset_Ioc hρ))
    (spectrum_reflectionDenoiser_symmetricDenoiser_subset_Icc hW)
    fun x hF hV ↦ hasRNP_iff.mp hRNP x ((admmForwardRefl_mulVec_eq_self_iff A hρ x).mp hF)
      ((reflectionDenoiser_mulVec_eq_self_iff W x).mp hV)

/-- Combined contractivity $\|R\|_2 < 1$ and global linear convergence statement for unscaled
**PnP-ADMM**. -/
abbrev PnpAdmmLinearly (W : Matrix ι ι ℝ) (A : Matrix m ι ℝ) (b : m → ℝ) (ρ : ℝ)
    (x₀ y₀ z₀ : ι → ℝ) : Prop :=
  let seq := pnpAdmmIter W A b ρ x₀ y₀ z₀
  ‖pnpAdmmOp W A ρ‖ < 1 ∧
    (∃ u_star : ι → ℝ, Filter.Tendsto seq Filter.atTop
      (nhds (W *ᵥ u_star, W *ᵥ u_star, (1 - W) *ᵥ u_star))) ∧
    AdmmSeqLinearly (fun v ↦ ‖WithLp.toLp 2 v‖) seq

theorem pnpAdmm_linearConvergence_of_hasRNP {W : Matrix ι ι ℝ} (hW : IsSymmetricDenoiser W)
    {A : Matrix m ι ℝ} (hA : ‖A‖ ≤ 1) (hRNP : HasRNP A W)
    (b : m → ℝ) (x₀ y₀ z₀ : ι → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    PnpAdmmLinearly W A b ρ x₀ y₀ z₀ :=
  let hR := norm_pnpAdmmOp_lt_one_of_hasRNP hW hA hRNP hρ
  let hc := convergesLinearly_pnpAdmmIter_of_opNorm_lt_one W A b ρ x₀ y₀ z₀ hR
  ⟨hR, ⟨hc.1.choose, (hc.2.1 hc.1.choose hc.1.choose_spec.1).2⟩, hc.2.2⟩
theorem pnpAdmm_linearConvergence_of_inpainting {W A : Matrix ι ι ℝ} (hW : IsSymmetricDenoiser W)
    (hA : IsInpaintingMatrix A) (b x₀ y₀ z₀ : ι → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    PnpAdmmLinearly W A b ρ x₀ y₀ z₀ :=
  pnpAdmm_linearConvergence_of_hasRNP hW (norm_inpainting_le_one hA)
    (hasRNP_inpainting_of_isSymmetricDenoiser hA hW) b x₀ y₀ z₀ hρ
theorem pnpAdmm_linearConvergence_of_blur [Nonempty ι] {W B : Matrix ι ι ℝ}
    (hW : IsSymmetricDenoiser W) (hB : IsBlurMatrix B) (b x₀ y₀ z₀ : ι → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) : PnpAdmmLinearly W B b ρ x₀ y₀ z₀ :=
  pnpAdmm_linearConvergence_of_hasRNP hW (norm_blur_le_one hB)
    (hasRNP_blur_of_isSymmetricDenoiser hB hW) b x₀ y₀ z₀ hρ
theorem pnpAdmm_linearConvergence_of_superresolution {W : Matrix ι ι ℝ} {A : Matrix m ι ℝ}
    (hW : IsSymmetricDenoiser W) (hA : IsSuperresolutionMatrix A) (b : m → ℝ) (x₀ y₀ z₀ : ι → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) : PnpAdmmLinearly W A b ρ x₀ y₀ z₀ :=
  pnpAdmm_linearConvergence_of_hasRNP hW (norm_superresolution_le_one hA)
    (hasRNP_superresolution_of_isSymmetricDenoiser hA hW) b x₀ y₀ z₀ hρ

end AdmmContractionAndSingularExtension

/-! ### 6. Intended-Domain Joint Non-Vacuity Witness (`Thms. 3 & 4`, `rmk:invertibleW`) -/

section JointNonVacuity

/-- **Intended-domain joint non-vacuity witness** on `Fin 3` (`A_inp`, `B`, `Fin 2 → Fin 3`
`A_sr`): verifies `ScPnpIstaLinearly` and `ScPnpAdmmLinearly` for the invertible nonsymmetric
kernel matrix `exampleKernelMatrix`, `ScPnpAdmmLinearly` for a singular nonsymmetric kernel
matrix (`rmk:invertibleW`), and `PnpAdmmLinearly` for a symmetric denoiser. -/
theorem intendedDomain_linearConvergence_witness (b₃ x₀ y₀ z₀ : Fin 3 → ℝ) (b₂ : Fin 2 → ℝ) :
    let K_inv := exampleKernelMatrix
    let K_sing : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i = j then 1 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
        else 1 / 2
    let W_sym := uniformBlurMatrix (Fin 3)
    let A_inp : Matrix (Fin 3) (Fin 3) ℝ := diagonal fun i ↦ if i = 0 then 1 else 0
    let B : Matrix (Fin 3) (Fin 3) ℝ := uniformBlurMatrix (Fin 3)
    let S : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun r j ↦ if j = ⟨r.val, by omega⟩ then 1 else 0
    let A_sr : Matrix (Fin 2) (Fin 3) ℝ := S * B
    IsKernelMatrix K_inv ∧ IsUnit (kernelDenoiser K_inv).det ∧ ¬ (kernelDenoiser K_inv).IsSymm ∧
      IsKernelMatrix K_sing ∧ ¬ IsUnit (kernelDenoiser K_sing).det ∧
      ¬ (kernelDenoiser K_sing).IsSymm ∧ IsSymmetricDenoiser W_sym ∧
      ScPnpIstaLinearly K_inv A_inp b₃ 1 x₀ ∧ ScPnpIstaLinearly K_inv B b₃ 1 x₀ ∧
      ScPnpIstaLinearly K_inv A_sr b₂ 1 x₀ ∧
      ScPnpAdmmLinearly K_inv A_inp b₃ 1 x₀ y₀ z₀ ∧ ScPnpAdmmLinearly K_inv B b₃ 1 x₀ y₀ z₀ ∧
      ScPnpAdmmLinearly K_inv A_sr b₂ 1 x₀ y₀ z₀ ∧
      ScPnpAdmmLinearly K_sing A_inp b₃ 1 x₀ y₀ z₀ ∧ ScPnpAdmmLinearly K_sing B b₃ 1 x₀ y₀ z₀ ∧
      ScPnpAdmmLinearly K_sing A_sr b₂ 1 x₀ y₀ z₀ ∧
      PnpAdmmLinearly W_sym A_inp b₃ 1 x₀ y₀ z₀ ∧ PnpAdmmLinearly W_sym B b₃ 1 x₀ y₀ z₀ ∧
      PnpAdmmLinearly W_sym A_sr b₂ 1 x₀ y₀ z₀ := by
  let K_inv := exampleKernelMatrix
  let K_sing : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i = j then 1 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
      else 1 / 2
  let W_sym := uniformBlurMatrix (Fin 3)
  let A_inp : Matrix (Fin 3) (Fin 3) ℝ := diagonal fun i ↦ if i = 0 then 1 else 0
  let B : Matrix (Fin 3) (Fin 3) ℝ := uniformBlurMatrix (Fin 3)
  let S : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun r j ↦ if j = ⟨r.val, by omega⟩ then 1 else 0
  let A_sr : Matrix (Fin 2) (Fin 3) ℝ := S * B
  have hK_sing : IsKernelMatrix K_sing := by
    have hp : ∀ i j : Fin 3, 0 < K_sing i j := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> norm_num [K_sing]
    rw [isKernelMatrix_iff]
    refine ⟨posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩,
      ⟨fun i j ↦ (hp i j).le, fun i j ↦ ⟨@Quiver.Hom.toPath _ K_sing.toQuiver i j ⟨hp i j⟩,
        by simp [@Quiver.Path.length_toPath _ K_sing.toQuiver i j]⟩⟩,
      fun i ↦ by fin_cases i <;> simp [K_sing]⟩
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [K_sing]
    · have hq : star x ⬝ᵥ (K_sing *ᵥ x) = (1 / 2 : ℝ) * (x 0 + x 1) ^ 2 +
          (1 / 2 : ℝ) * (x 0 + x 1 + x 2) ^ 2 + (1 / 2 : ℝ) * x 2 ^ 2 := by
        simp only [dotProduct, mulVec, Fin.sum_univ_three, star_trivial, K_sing, of_apply]
        norm_num; ring
      rw [hq]; positivity
  have hsing_det : ¬ IsUnit (kernelDenoiser K_sing).det := fun hu ↦ by
    let v : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then -1 else 0
    have hk : kernelDenoiser K_sing *ᵥ v = 0 := by
      ext i
      simp only [kernelDenoiser_mulVec_apply hK_sing, Fin.sum_univ_three, Pi.zero_apply, v]
      fin_cases i <;> norm_num [K_sing]
    have hv0 : v = 0 := by
      simpa [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec] using
        congr_arg ((kernelDenoiser K_sing)⁻¹ *ᵥ ·) hk
    exact one_ne_zero (congr_fun hv0 0)
  have hsing_nsym : ¬ (kernelDenoiser K_sing).IsSymm := fun hs ↦ by
    have heq := congr_fun (congr_fun hs.eq 0) 2
    simp only [transpose_apply, kernelDenoiser_apply hK_sing, degreeVec_apply, Fin.sum_univ_three]
      at heq
    norm_num [K_sing] at heq
  have hW_sym : IsSymmetricDenoiser W_sym := by
    have hp : ∀ i j : Fin 3, 0 < W_sym i j := fun i j ↦ by norm_num [W_sym]
    have hB3 := isBlurMatrix_uniformBlurMatrix (Fin 3)
    have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
    have hW_psd : W_sym.PosSemidef := posSemidef_iff_dotProduct_mulVec.mpr
      ⟨uniformBlurMatrix_transpose (Fin 3), fun x ↦ by
        have hq : star x ⬝ᵥ (W_sym *ᵥ x) = (1 / 3 : ℝ) * (x 0 + x 1 + x 2) ^ 2 := by
          simp only [dotProduct, mulVec, Fin.sum_univ_three, star_trivial, W_sym,
            uniformBlurMatrix_apply, Fintype.card_fin]
          norm_num; ring
        rw [hq]; positivity⟩
    rw [isSymmetricDenoiser_iff]
    refine ⟨hW_psd, ⟨fun i j ↦ (hp i j).le, fun i j ↦
      ⟨@Quiver.Hom.toPath _ W_sym.toQuiver i j ⟨hp i j⟩,
        by simp [@Quiver.Path.length_toPath _ W_sym.toQuiver i j]⟩⟩, hB3.mulVec_one⟩
  have hA_inp : IsInpaintingMatrix A_inp := isInpaintingMatrix_iff.mpr
    ⟨⟨fun i ↦ if i = 0 then 1 else 0, rfl, fun i ↦ by fin_cases i <;> norm_num⟩,
      ⟨0, by simp [A_inp]⟩⟩
  have hB := isBlurMatrix_uniformBlurMatrix (Fin 3)
  have hS : IsSubsamplingMatrix S := isSubsamplingMatrix_iff.mpr
    ⟨inferInstance, ⟨⟨fun r ↦ ⟨r.val, by omega⟩, fun _ _ h ↦ by ext; exact Fin.mk.inj h⟩,
      fun _ _ ↦ rfl⟩⟩
  have hA_sr : IsSuperresolutionMatrix A_sr := isSuperresolutionMatrix_iff.mpr ⟨S, B, hS, hB, rfl⟩
  have hγ : (1 : ℝ) ∈ Set.Ioo (0 : ℝ) 2 := by norm_num
  exact ⟨exampleKernelMatrix_isKernelMatrix, isUnit_kernelDenoiser_exampleKernelMatrix_det,
    not_isSymm_kernelDenoiser_exampleKernelMatrix, hK_sing, hsing_det, hsing_nsym, hW_sym,
    scPnpIsta_linearConvergence_of_inpainting exampleKernelMatrix_isKernelMatrix hA_inp b₃ x₀ hγ,
    scPnpIsta_linearConvergence_of_blur exampleKernelMatrix_isKernelMatrix hB b₃ x₀ hγ,
    scPnpIsta_linearConvergence_of_superresolution exampleKernelMatrix_isKernelMatrix hA_sr b₂ x₀
      hγ,
    scPnpAdmm_linearConvergence_of_inpainting exampleKernelMatrix_isKernelMatrix hA_inp b₃ x₀ y₀ z₀
      one_pos,
    scPnpAdmm_linearConvergence_of_blur exampleKernelMatrix_isKernelMatrix hB b₃ x₀ y₀ z₀ one_pos,
    scPnpAdmm_linearConvergence_of_superresolution exampleKernelMatrix_isKernelMatrix hA_sr b₂ x₀ y₀
      z₀ one_pos,
    scPnpAdmm_linearConvergence_of_inpainting hK_sing hA_inp b₃ x₀ y₀ z₀ one_pos,
    scPnpAdmm_linearConvergence_of_blur hK_sing hB b₃ x₀ y₀ z₀ one_pos,
    scPnpAdmm_linearConvergence_of_superresolution hK_sing hA_sr b₂ x₀ y₀ z₀ one_pos,
    pnpAdmm_linearConvergence_of_inpainting hW_sym hA_inp b₃ x₀ y₀ z₀ one_pos,
    pnpAdmm_linearConvergence_of_blur hW_sym hB b₃ x₀ y₀ z₀ one_pos,
    pnpAdmm_linearConvergence_of_superresolution hW_sym hA_sr b₂ x₀ y₀ z₀ one_pos⟩

end JointNonVacuity

end Papers.arxiv_2505_15318
