module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diyou Liu, Mohammad Khosravi,
   "Probabilistic Formulations for System Identification of Linear Dynamics with Bilinear
   Observation Models", arXiv:2502.15667 (v1), https://arxiv.org/abs/2502.15667. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2502_15667.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# First-Order Maximum Likelihood Derivatives and Matrix Chain Rule (`arXiv:2502.15667v1`)

First-order matrix calculus for the marginal negative log-likelihood objective $J(\theta)$ in
Section 4.2 of Diyou Liu and Mohammad Khosravi, *"Probabilistic Formulations for System
Identification of Linear Dynamics with Bilinear Observation Models"* (`arXiv:2502.15667v1`), under
standard Lean axioms: vector/matrix Fréchet gradients (`vecGrad`, `matDeriv`), intermediate block
derivatives Eqs. (26)–(30) (`mlBlockCost`, `vecGrad_mlBlockCost_mux`, `matDeriv_mlBlockCost_Sx`,
`matDeriv_mlBlockCost_Xi`, `matDeriv_mlBlockCost_D`, `matDeriv_mlBlockCost_Sy`), trajectory
sensitivities Eqs. (31)–(35) (`powDerivMat`, `finStateMeanDerivA`, `stateCovBlockDerivA`),
parameter chain-rule derivatives Eqs. (36)–(44) (`mlCostRaw`, `differentiableAt_mlCost`,
`fderiv_mlCost_matA`–`fderiv_mlCost_symCovX0`), and the three Section 4.2 discrepancy witnesses on
`FeasibleParams (Fin 1) (Fin 1) (Fin 1)`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2502_15667
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Elementwise

/-! ### 1. Vector and Matrix Fréchet Gradients and Elementwise Calculus -/

section MatrixCalculus
/-- Coordinate gradient vector $\nabla_v g \in \mathbb{R}^\iota$ extracted from `fderiv ℝ g v`. -/
def vecGrad {ι : Type*} [DecidableEq ι] (g : (ι → ℝ) → ℝ) (v : ι → ℝ) : ι → ℝ :=
  fun i ↦ fderiv ℝ g v (Pi.single i 1)
/-- Entrywise matrix derivative $\partial g / \partial M \in \mathbb{R}^{\alpha \times \beta}$
extracted from `fderiv ℝ g M` along standard basis matrices `Matrix.single i j 1`. -/
def matDeriv {α β : Type*} [DecidableEq α] [DecidableEq β] (g : Matrix α β ℝ → ℝ)
    (M : Matrix α β ℝ) : Matrix α β ℝ := Matrix.of fun i j ↦ fderiv ℝ g M (Matrix.single i j 1)
@[simp, grind =] theorem vecGrad_apply {ι : Type*} [DecidableEq ι] (g : (ι → ℝ) → ℝ) (v : ι → ℝ)
    (i : ι) : vecGrad g v i = fderiv ℝ g v (Pi.single i 1) := rfl
@[simp, grind =] theorem matDeriv_apply {α β : Type*} [DecidableEq α] [DecidableEq β]
    (g : Matrix α β ℝ → ℝ) (M : Matrix α β ℝ) (i : α) (j : β) :
    matDeriv g M i j = fderiv ℝ g M (Matrix.single i j 1) := rfl
/-- Directional Fréchet derivative of $g : \mathbb{R}^\iota \to \mathbb{R}$ as a dot product. -/
theorem fderiv_eq_vecGrad_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℝ) → ℝ) (v dv : ι → ℝ) : fderiv ℝ g v dv = vecGrad g v ⬝ᵥ dv := by
  have hdv : dv = ∑ i : ι, dv i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hdv]
  rw [map_sum]; simp only [dotProduct, vecGrad_apply, map_smul, smul_eq_mul, mul_comm]
/-- Directional Fréchet derivative of $g : \mathbb{R}^{\alpha \times \beta} \to \mathbb{R}$ as
$\mathrm{tr}((\partial g / \partial M)^\top \mathrm{d}M)$. -/
theorem fderiv_eq_trace_matDeriv_transpose_mul {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (g : Matrix α β ℝ → ℝ) (M dM : Matrix α β ℝ) :
    fderiv ℝ g M dM = ((matDeriv g M)ᵀ * dM).trace := by
  have hs (i : α) (j : β) : Matrix.single i j (dM i j) = dM i j • Matrix.single i j (1 : ℝ) := by
    ext r c; simp [Matrix.single_apply]
  conv_lhs => rw [Matrix.matrix_eq_sum_single dM]
  simp_rw [hs, map_sum, map_smul, smul_eq_mul]; simp only [Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.transpose_apply, matDeriv_apply]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private lemma trace_transpose_mul_single {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (W : Matrix α β ℝ) (i : α) (j : β) :
    (Wᵀ * Matrix.single i j (1 : ℝ)).trace = W i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.single_apply]
  rw [Finset.sum_eq_single j] <;> [skip; (intro c _ hc; simp [hc.symm]); simp]
  rw [Finset.sum_eq_single i] <;> [simp; (intro r _ hr; simp [hr.symm]); simp]
private lemma dotProduct_mulVec_eq_trace {α β : Type*} [Fintype α] [Fintype β]
    (u : α → ℝ) (v : β → ℝ) (dM : Matrix α β ℝ) :
    u ⬝ᵥ (dM *ᵥ v) = ((Matrix.vecMulVec u v)ᵀ * dM).trace := by
  simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.vecMulVec_apply, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma dotProduct_triple_mulVec_eq_trace {α β γ δ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] (u : α → ℝ) (A : Matrix α β ℝ) (dM : Matrix β γ ℝ) (B : Matrix γ δ ℝ)
    (v : δ → ℝ) : u ⬝ᵥ ((A * dM * B) *ᵥ v) = ((Aᵀ * Matrix.vecMulVec u v * Bᵀ)ᵀ * dM).trace := by
  have hBv : B *ᵥ v = v ᵥ* Bᵀ := by rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, dotProduct_mulVec_eq_trace, ← Matrix.mul_vecMulVec, hBv,
    ← Matrix.vecMulVec_mul, ← Matrix.mul_assoc]
private lemma vecGrad_eq_of_fderiv {ι : Type*} [Fintype ι] [DecidableEq ι] {g : (ι → ℝ) → ℝ}
    {v w : ι → ℝ} (hL : ∀ dv, fderiv ℝ g v dv = w ⬝ᵥ dv) : vecGrad g v = w := by
  ext i; rw [vecGrad_apply, hL, dotProduct_single, mul_one]
private lemma matDeriv_eq_of_fderiv {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] {g : Matrix α β ℝ → ℝ} {M W : Matrix α β ℝ}
    (hL : ∀ dM, fderiv ℝ g M dM = (Wᵀ * dM).trace) : matDeriv g M = W := by
  ext i j; rw [matDeriv_apply, hL, trace_transpose_mul_single]
private def matPiLIE (α β : Type*) [Fintype α] [Fintype β] : Matrix α β ℝ ≃ₗᵢ[ℝ] (α → β → ℝ) :=
  { toFun := fun M i j ↦ M i j, invFun := Matrix.of, map_add' := fun _ _ ↦ rfl,
    map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    norm_map' := fun _ ↦ rfl }
private def detRowCMM (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ContinuousMultilinearMap ℝ (fun _ : ι ↦ ι → ℝ) ℝ :=
  { (Matrix.detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ).toMultilinearMap with
    cont := by change Continuous fun M : ι → ι → ℝ ↦ (Matrix.of M).det
               simp only [Matrix.det_apply, Matrix.of_apply]; fun_prop }
private lemma hasFDerivAt_det_elem {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    HasFDerivAt (Matrix.det : Matrix ι ι ℝ → ℝ)
      (((detRowCMM ι).linearDeriv (matPiLIE ι ι A)).comp (matPiLIE ι ι).toContinuousLinearMap) A :=
  ((detRowCMM ι).hasFDerivAt (matPiLIE ι ι A)).comp A (matPiLIE ι ι).hasFDerivAt
section NormedDomain
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma fderiv_id_eq (x dx : E) : fderiv ℝ (fun e : E ↦ e) x dx = dx := by
  simp [fderiv_fun_id]
private lemma differentiableAt_matrix {α β : Type*} [Finite α] [Finite β] {f : E → Matrix α β ℝ}
    {x : E} (hf : ∀ i j, DifferentiableAt ℝ (fun e ↦ f e i j) x) : DifferentiableAt ℝ f x := by
  cases nonempty_fintype α; cases nonempty_fintype β
  exact (matPiLIE α β).symm.differentiableAt.comp x
    (differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ hf i j)
private lemma differentiableAt_matEntry {α β : Type*} [Finite α] [Finite β] {f : E → Matrix α β ℝ}
    {x : E} (hf : DifferentiableAt ℝ f x) (i : α) (j : β) :
    DifferentiableAt ℝ (fun e ↦ f e i j) x := by
  cases nonempty_fintype α; cases nonempty_fintype β
  exact differentiableAt_pi.mp
    (differentiableAt_pi.mp ((matPiLIE α β).differentiableAt.comp x hf) i) j
private lemma fderiv_matEntry {α β : Type*} [Finite α] [Finite β] {f : E → Matrix α β ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (dx : E) (i : α) (j : β) :
    fderiv ℝ f x dx i j = fderiv ℝ (fun e ↦ f e i j) x dx := by
  cases nonempty_fintype α; cases nonempty_fintype β
  let proj : Matrix α β ℝ →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp
    ((ContinuousLinearMap.proj i).comp (matPiLIE α β).toContinuousLinearMap)
  exact (DFunLike.congr_fun (proj.hasFDerivAt.comp x hf.hasFDerivAt).fderiv dx).symm
private lemma fderiv_mat_const {α β : Type*} [Finite α] [Finite β] (c : Matrix α β ℝ) (x dx : E) :
    fderiv ℝ (fun _ : E ↦ c) x dx = 0 := by
  cases nonempty_fintype α; cases nonempty_fintype β
  exact DFunLike.congr_fun (fderiv_const_apply c) dx
private lemma fderiv_pi_const {β : Type*} [Finite β] (v : β → ℝ) (x dx : E) :
    fderiv ℝ (fun _ : E ↦ v) x dx = 0 := by
  cases nonempty_fintype β; exact DFunLike.congr_fun (fderiv_const_apply v) dx
private lemma fderiv_add_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F}
    {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (dx : E) :
    fderiv ℝ (fun e ↦ f e + g e) x dx = fderiv ℝ f x dx + fderiv ℝ g x dx :=
  DFunLike.congr_fun (fderiv_fun_add hf hg) dx
private lemma fderiv_sum_apply {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) {f : ι → E → F} {x : E} (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) (dx : E) :
    fderiv ℝ (fun e ↦ ∑ k ∈ s, f k e) x dx = ∑ k ∈ s, fderiv ℝ (f k) x dx := by
  simpa only [FunLike.coe_sum, Finset.sum_apply] using DFunLike.congr_fun (fderiv_fun_sum hf) dx
private lemma fderiv_matMul {α β γ : Type*} [Finite α] [Fintype β] [Finite γ]
    {f : E → Matrix α β ℝ} {g : E → Matrix β γ ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun e ↦ f e * g e) x ∧
      ∀ dx, fderiv ℝ (fun e ↦ f e * g e) x dx = fderiv ℝ f x dx * g x + f x * fderiv ℝ g x dx := by
  have hd : DifferentiableAt ℝ (fun e ↦ f e * g e) x := differentiableAt_matrix fun i k ↦ by
    simp only [Matrix.mul_apply]; exact DifferentiableAt.fun_sum fun j _ ↦
      (differentiableAt_matEntry hf i j).fun_mul (differentiableAt_matEntry hg j k)
  refine ⟨hd, fun dx ↦ ?_⟩; ext i k; refine (fderiv_matEntry hd dx i k).trans ?_
  simp only [Matrix.mul_apply, Matrix.add_apply]
  rw [fderiv_fun_sum fun j _ ↦
    (differentiableAt_matEntry hf i j).fun_mul (differentiableAt_matEntry hg j k)]
  simp only [FunLike.coe_sum, Finset.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fderiv_fun_mul (differentiableAt_matEntry hf i j) (differentiableAt_matEntry hg j k)]
  simp only [add_apply, smul_apply, smul_eq_mul,
    ← fderiv_matEntry hf dx i j, ← fderiv_matEntry hg dx j k]; ring
private lemma fderiv_transpose {α β : Type*} [Finite α] [Finite β] {f : E → Matrix α β ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) : DifferentiableAt ℝ (fun e ↦ (f e)ᵀ) x ∧
      ∀ dx, fderiv ℝ (fun e ↦ (f e)ᵀ) x dx = (fderiv ℝ f x dx)ᵀ :=
  ⟨differentiableAt_matrix fun j i ↦ differentiableAt_matEntry hf i j, fun dx ↦ by
    ext j i; exact (fderiv_matEntry (differentiableAt_matrix fun b a ↦
      differentiableAt_matEntry hf a b) dx j i).trans (fderiv_matEntry hf dx i j).symm⟩
private lemma fderiv_mulVec {α β : Type*} [Finite α] [Fintype β] {f : E → Matrix α β ℝ}
    {v : E → (β → ℝ)} {x : E} (hf : DifferentiableAt ℝ f x) (hv : DifferentiableAt ℝ v x) :
    DifferentiableAt ℝ (fun e ↦ f e *ᵥ v e) x ∧ ∀ dx,
      fderiv ℝ (fun e ↦ f e *ᵥ v e) x dx = fderiv ℝ f x dx *ᵥ v x + f x *ᵥ fderiv ℝ v x dx := by
  have hve (j : β) := differentiableAt_pi.mp hv j
  have hsum (k : α) := DifferentiableAt.fun_sum (u := Finset.univ) fun j _ ↦
    (differentiableAt_matEntry hf k j).fun_mul (hve j)
  refine ⟨differentiableAt_pi.mpr hsum, fun dx ↦ ?_⟩; ext i
  have hi : fderiv ℝ (fun e ↦ f e *ᵥ v e) x dx i =
      fderiv ℝ (fun e ↦ ∑ j : β, f e i j * v e j) x dx := by
    change fderiv ℝ (fun e k ↦ ∑ j : β, f e k j * v e j) x dx i = _; rw [fderiv_pi hsum]; rfl
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, hi]
  rw [fderiv_fun_sum fun j _ ↦ (differentiableAt_matEntry hf i j).fun_mul (hve j)]
  simp only [FunLike.coe_sum, Finset.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fderiv_fun_mul (differentiableAt_matEntry hf i j) (hve j)]
  have hvj : fderiv ℝ (fun e ↦ v e j) x dx = fderiv ℝ v x dx j := by rw [fderiv_pi hve]; rfl
  simp only [add_apply, smul_apply, smul_eq_mul, ← fderiv_matEntry hf dx i j, hvj]; ring
private lemma fderiv_dotProduct {α : Type*} [Fintype α] {u v : E → (α → ℝ)} {x : E}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    DifferentiableAt ℝ (fun e ↦ u e ⬝ᵥ v e) x ∧ ∀ dx,
      fderiv ℝ (fun e ↦ u e ⬝ᵥ v e) x dx = fderiv ℝ u x dx ⬝ᵥ v x + u x ⬝ᵥ fderiv ℝ v x dx := by
  have hue (i : α) := differentiableAt_pi.mp hu i; have hve (i : α) := differentiableAt_pi.mp hv i
  refine ⟨DifferentiableAt.fun_sum fun i _ ↦ (hue i).fun_mul (hve i), fun dx ↦ ?_⟩
  simp only [dotProduct]; rw [fderiv_fun_sum fun i _ ↦ (hue i).fun_mul (hve i)]
  simp only [FunLike.coe_sum, Finset.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [fderiv_fun_mul (hue i) (hve i)]
  have hui : fderiv ℝ (fun e ↦ u e i) x dx = fderiv ℝ u x dx i := by rw [fderiv_pi hue]; rfl
  have hvi : fderiv ℝ (fun e ↦ v e i) x dx = fderiv ℝ v x dx i := by rw [fderiv_pi hve]; rfl
  simp only [add_apply, smul_apply, smul_eq_mul, hui, hvi]; ring
private lemma fderiv_log_det_comp {ι : Type*} [Fintype ι] [DecidableEq ι] {f : E → Matrix ι ι ℝ}
    {x : E} (hf : DifferentiableAt ℝ f x) (hdet : (f x).det ≠ 0) :
    DifferentiableAt ℝ (fun e ↦ Real.log (f e).det) x ∧
      ∀ dx, fderiv ℝ (fun e ↦ Real.log (f e).det) x dx = ((f x)⁻¹ * fderiv ℝ f x dx).trace := by
  have hd_det : HasFDerivAt (fun e ↦ (f e).det)
      (((detRowCMM ι).linearDeriv (matPiLIE ι ι (f x))).comp
        ((matPiLIE ι ι).toContinuousLinearMap.comp (fderiv ℝ f x))) x :=
    (hasFDerivAt_det_elem (f x)).comp x hf.hasFDerivAt
  have hd_log := hd_det.log hdet; refine ⟨hd_log.differentiableAt, fun dx ↦ ?_⟩; rw [hd_log.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    ContinuousMultilinearMap.linearDeriv_apply]
  have htr : (∑ i : ι, (detRowCMM ι) (Function.update (matPiLIE ι ι (f x)) i
      ((matPiLIE ι ι).toContinuousLinearMap (fderiv ℝ f x dx) i))) =
      ((f x).adjugate * fderiv ℝ f x dx).trace := by
    rw [← Matrix.sum_det_updateRow_eq_trace_adjugate_mul]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have hadj := Matrix.adjugate_eq_det_smul_of_mul_eq_one
    (Matrix.mul_nonsing_inv (f x) (isUnit_iff_ne_zero.mpr hdet))
  rw [htr, hadj, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel_left₀ hdet]
end NormedDomain
private lemma fderiv_matEntry_id {α β : Type*} [Finite α] [Finite β]
    (M dM : Matrix α β ℝ) (r : α) (c : β) :
    fderiv ℝ (fun X : Matrix α β ℝ ↦ X r c) M dM = dM r c := by
  cases nonempty_fintype α; cases nonempty_fintype β
  exact (fderiv_matEntry (f := fun X : Matrix α β ℝ ↦ X) differentiableAt_fun_id dM r c).symm.trans
    (congrFun (congrFun (fderiv_id_eq M dM) r) c)
private lemma differentiable_adjugate_elem {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Differentiable ℝ (Matrix.adjugate : Matrix ι ι ℝ → Matrix ι ι ℝ) := fun A ↦
  differentiableAt_matrix fun i j ↦ by
    simp only [Matrix.adjugate_apply]
    refine (hasFDerivAt_det_elem _).differentiableAt.comp A (differentiableAt_matrix fun r c ↦ ?_)
    simp only [Matrix.updateRow_apply]
    split_ifs <;> [exact differentiableAt_const _;
      exact differentiableAt_matEntry differentiableAt_fun_id r c]
private lemma fderiv_inv_comp {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    [DecidableEq ι] {f : E → Matrix ι ι ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hdet : (f x).det ≠ 0) : DifferentiableAt ℝ (fun e ↦ (f e)⁻¹) x ∧
      ∀ dx, fderiv ℝ (fun e ↦ (f e)⁻¹) x dx = -((f x)⁻¹ * fderiv ℝ f x dx * (f x)⁻¹) := by
  have hinv_fn : (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ) = fun M ↦ (M.det)⁻¹ • M.adjugate := by
    ext M i j; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hg : DifferentiableAt ℝ (fun e ↦ (f e)⁻¹) x := by
    refine DifferentiableAt.comp x ?_ hf; rw [hinv_fn]
    exact ((hasFDerivAt_det_elem (f x)).differentiableAt.inv hdet).smul
      (differentiable_adjugate_elem (f x))
  refine ⟨hg, fun dx ↦ ?_⟩; obtain ⟨_, hprod_eq⟩ := fderiv_matMul hf hg
  have hopen : IsOpen {M : Matrix ι ι ℝ | M.det ≠ 0} := isOpen_ne.preimage
    (continuous_iff_continuousAt.mpr fun A ↦ (hasFDerivAt_det_elem A).continuousAt)
  have hev : (fun e ↦ f e * (f e)⁻¹) =ᶠ[𝓝 x] fun _ ↦ (1 : Matrix ι ι ℝ) := by
    filter_upwards [hf.continuousAt.eventually (hopen.mem_nhds hdet)] with e he
    exact Matrix.mul_nonsing_inv (f e) (isUnit_iff_ne_zero.mpr he)
  have h0 : fderiv ℝ f x dx * (f x)⁻¹ + f x * fderiv ℝ (fun e ↦ (f e)⁻¹) x dx = 0 := by
    rw [← hprod_eq dx, ((hasFDerivAt_const (𝕜 := ℝ) (1 : Matrix ι ι ℝ) x).congr_of_eventuallyEq
      hev).fderiv]; rfl
  rw [← Matrix.one_mul (fderiv ℝ (fun e ↦ (f e)⁻¹) x dx),
    ← Matrix.nonsing_inv_mul (f x) (isUnit_iff_ne_zero.mpr hdet), Matrix.mul_assoc,
    eq_neg_of_add_eq_zero_right h0, Matrix.mul_neg, Matrix.mul_assoc]
end MatrixCalculus
/-! ### 2. Intermediate Block Objective and Block Derivatives (Section 4.2, Eqs. 26–30) -/
section BlockDerivatives
section BlockDefs
variable {nx nu ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny] [DecidableEq ny]
  {nD : ℕ}
/-- Intermediate block maximum likelihood cost function on $(\mu_x, S_x, \Xi, \mathbf{D}, S_y)$. -/
def mlBlockCost (uVec : Fin nD × nu → ℝ) (yVec : Fin nD × ny → ℝ) (mux : Fin nD × nx → ℝ)
    (Sx : Matrix (Fin nD × nx) (Fin nD × nx) ℝ) (Xi : Matrix (Fin nD × ny) (Fin nD × nx) ℝ)
    (Dmat : Matrix (Fin nD × ny) (Fin nD × nu) ℝ) (Sy : Matrix (Fin nD × ny) (Fin nD × ny) ℝ) : ℝ :=
  Real.log (Xiᵀ * Sy⁻¹ * Xi + Sx⁻¹).det + Real.log Sx.det + Real.log Sy.det +
    (Dmat *ᵥ uVec - yVec + Xi *ᵥ mux) ⬝ᵥ
      ((Xi * Sx * Xiᵀ + Sy)⁻¹ *ᵥ (Dmat *ᵥ uVec - yVec + Xi *ᵥ mux))
/-- Exact factorization of `mlCost u y θ` through `mlBlockCost` on the stacked trajectory blocks. -/
theorem mlCost_eq_mlBlockCost (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ)
    (θ : ParamSpace nx nu ny) : mlCost u y θ = mlBlockCost (stackVec u) (stackVec y)
      (trajMeanX θ u) (trajCovX θ nD) (obsBlockDiag θ u) (feedthroughBlockDiag θ nD)
      (trajCovY θ nD) := by rw [mlCost_def, mlBlockCost, postPrecisionX_def, marginalCovY_def]
end BlockDefs
private lemma posDef_postPrecision_block {αx αy : Type*} [Fintype αx] [DecidableEq αx] [Fintype αy]
    [DecidableEq αy] {Sx : Matrix αx αx ℝ} {Sy : Matrix αy αy ℝ} (hSx : Sx.PosDef)
    (hSy : Sy.PosDef) (Xi : Matrix αy αx ℝ) : (Xiᵀ * Sy⁻¹ * Xi + Sx⁻¹).PosDef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.PosDef.posSemidef_add (hSy.inv.posSemidef.conjTranspose_mul_mul_same Xi) hSx.inv
private lemma posDef_marginalCov_block {αx αy : Type*} [Fintype αx] [Finite αy]
    {Sx : Matrix αx αx ℝ} {Sy : Matrix αy αy ℝ} (hSx : Sx.PosDef) (hSy : Sy.PosDef)
    (Xi : Matrix αy αx ℝ) : (Xi * Sx * Xiᵀ + Sy).PosDef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.PosDef.posSemidef_add (hSx.posSemidef.mul_mul_conjTranspose_same Xi) hSy
private lemma symm_of_posDef {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.PosDef) : Mᵀ = M := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM.1
private lemma nsmul_mat {α β : Type*} (n : ℕ) (M : Matrix α β ℝ) : n • M = (n : ℝ) • M :=
  (Nat.cast_smul_eq_nsmul ℝ n M).symm
private lemma zsmul_mat {α β : Type*} (n : ℤ) (M : Matrix α β ℝ) : n • M = (n : ℝ) • M :=
  (Int.cast_smul_eq_zsmul ℝ n M).symm
/-- Master joint Fréchet derivative of `mlBlockCost` along any smooth parameterization `e : E`. -/
private lemma fderiv_mlBlockCost_comp {E nx nu ny : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny] [DecidableEq ny] {nD : ℕ}
    (uVec : Fin nD × nu → ℝ) (yVec : Fin nD × ny → ℝ) {mux : E → (Fin nD × nx → ℝ)}
    {Sx : E → Matrix (Fin nD × nx) (Fin nD × nx) ℝ} {Xi : E → Matrix (Fin nD × ny) (Fin nD × nx) ℝ}
    {Dmat : E → Matrix (Fin nD × ny) (Fin nD × nu) ℝ}
    {Sy : E → Matrix (Fin nD × ny) (Fin nD × ny) ℝ} {x : E}
    (hmux : DifferentiableAt ℝ mux x) (hSx_d : DifferentiableAt ℝ Sx x)
    (hXi : DifferentiableAt ℝ Xi x) (hD : DifferentiableAt ℝ Dmat x)
    (hSy_d : DifferentiableAt ℝ Sy x) (hSx : (Sx x).PosDef) (hSy : (Sy x).PosDef) :
    let r := Dmat x *ᵥ uVec - yVec + Xi x *ᵥ mux x
    let F := Sy x + Xi x * Sx x * (Xi x)ᵀ; let P := (Xi x)ᵀ * (Sy x)⁻¹ * Xi x + (Sx x)⁻¹
    let gmux := 2 • (((Xi x)ᵀ * F⁻¹) *ᵥ (Dmat x *ᵥ uVec - yVec)) +
      2 • (((Xi x)ᵀ * F⁻¹ * Xi x) *ᵥ mux x)
    let GSx := -((Xi x)ᵀ * F⁻¹ * Matrix.vecMulVec r r * F⁻¹ * Xi x) -
      (Sx x)⁻¹ * ((Sx x)⁻¹ + (Xi x)ᵀ * (Sy x)⁻¹ * Xi x)⁻¹ * (Sx x)⁻¹ + (Sx x)⁻¹
    let GXi := -2 • (F⁻¹ * Matrix.vecMulVec r r * F⁻¹ * Xi x * Sx x) +
      2 • (F⁻¹ * Matrix.vecMulVec r (mux x)) + 2 • ((Sy x)⁻¹ * Xi x * P⁻¹)
    let GD := 2 • (F⁻¹ * Matrix.vecMulVec r uVec)
    let GSy := -(F⁻¹ * Matrix.vecMulVec r r * F⁻¹) -
      (Sy x)⁻¹ * Xi x * P⁻¹ * (Xi x)ᵀ * (Sy x)⁻¹ + (Sy x)⁻¹
    DifferentiableAt ℝ (fun e ↦ mlBlockCost uVec yVec (mux e) (Sx e) (Xi e) (Dmat e) (Sy e)) x ∧
      ∀ dx, fderiv ℝ (fun e ↦ mlBlockCost uVec yVec (mux e) (Sx e) (Xi e) (Dmat e) (Sy e)) x dx =
        gmux ⬝ᵥ fderiv ℝ mux x dx + (GSxᵀ * fderiv ℝ Sx x dx).trace +
          (GXiᵀ * fderiv ℝ Xi x dx).trace + (GDᵀ * fderiv ℝ Dmat x dx).trace +
          (GSyᵀ * fderiv ℝ Sy x dx).trace := by
  intro r F P gmux GSx GXi GD GSy
  have hP_pd : P.PosDef := posDef_postPrecision_block hSx hSy (Xi x)
  have hF0_pd : (Xi x * Sx x * (Xi x)ᵀ + Sy x).PosDef := posDef_marginalCov_block hSx hSy (Xi x)
  have hFeq : Xi x * Sx x * (Xi x)ᵀ + Sy x = F := add_comm _ _
  have hSxt := symm_of_posDef hSx; have hSxinvt := symm_of_posDef hSx.inv
  have hSyinvt := symm_of_posDef hSy.inv; have hPinvt := symm_of_posDef hP_pd.inv
  have hFinvt := symm_of_posDef (hFeq ▸ hF0_pd : F.PosDef).inv
  obtain ⟨dXt, eXt⟩ := fderiv_transpose hXi
  obtain ⟨dSyi, eSyi⟩ := fderiv_inv_comp hSy_d hSy.det_pos.ne'
  obtain ⟨dSxi, eSxi⟩ := fderiv_inv_comp hSx_d hSx.det_pos.ne'
  obtain ⟨dP1, eP1⟩ := fderiv_matMul dXt dSyi; obtain ⟨dP2, eP2⟩ := fderiv_matMul dP1 hXi
  obtain ⟨dlP, elP⟩ := fderiv_log_det_comp (dP2.fun_add dSxi) hP_pd.det_pos.ne'
  obtain ⟨dlSx, elSx⟩ := fderiv_log_det_comp hSx_d hSx.det_pos.ne'
  obtain ⟨dlSy, elSy⟩ := fderiv_log_det_comp hSy_d hSy.det_pos.ne'
  obtain ⟨dF1, eF1⟩ := fderiv_matMul hXi hSx_d; obtain ⟨dF2, eF2⟩ := fderiv_matMul dF1 dXt
  obtain ⟨dFi, eFi⟩ := fderiv_inv_comp (dF2.fun_add hSy_d) hF0_pd.det_pos.ne'
  obtain ⟨dDu, eDu⟩ := fderiv_mulVec hD (differentiableAt_const uVec)
  obtain ⟨dXm, eXm⟩ := fderiv_mulVec hXi hmux; have hr_d := (dDu.sub_const yVec).fun_add dXm
  obtain ⟨dFr, eFr⟩ := fderiv_mulVec dFi hr_d; obtain ⟨dq, eqq⟩ := fderiv_dotProduct hr_d dFr
  refine ⟨((dlP.fun_add dlSx).fun_add dlSy).fun_add dq, fun dx ↦ ?_⟩; unfold mlBlockCost
  rw [fderiv_fun_add ((dlP.fun_add dlSx).fun_add dlSy) dq, add_apply,
    fderiv_fun_add (dlP.fun_add dlSx) dlSy, add_apply, fderiv_fun_add dlP dlSx, add_apply,
    elP, elSx, elSy, eqq, eFr, eFi]
  have hP_val : fderiv ℝ (fun e ↦ (Xi e)ᵀ * (Sy e)⁻¹ * Xi e + (Sx e)⁻¹) x dx =
      ((fderiv ℝ Xi x dx)ᵀ * (Sy x)⁻¹ + (Xi x)ᵀ * -((Sy x)⁻¹ * fderiv ℝ Sy x dx * (Sy x)⁻¹)) *
        Xi x + (Xi x)ᵀ * (Sy x)⁻¹ * fderiv ℝ Xi x dx + -((Sx x)⁻¹ * fderiv ℝ Sx x dx * (Sx x)⁻¹) :=
    (fderiv_add_apply dP2 dSxi dx).trans (congrArg₂ (· + ·)
      ((eP2 dx).trans (by rw [eP1, eXt, eSyi])) (eSxi dx))
  have hF_val : fderiv ℝ (fun e ↦ Xi e * Sx e * (Xi e)ᵀ + Sy e) x dx =
      (fderiv ℝ Xi x dx * Sx x + Xi x * fderiv ℝ Sx x dx) * (Xi x)ᵀ +
        Xi x * Sx x * (fderiv ℝ Xi x dx)ᵀ + fderiv ℝ Sy x dx :=
    (fderiv_add_apply dF2 hSy_d dx).trans
      (congrArg₂ (· + ·) ((eF2 dx).trans (by rw [eF1, eXt])) rfl)
  have hr_val : fderiv ℝ (fun e ↦ Dmat e *ᵥ uVec - yVec + Xi e *ᵥ mux e) x dx =
      fderiv ℝ Dmat x dx *ᵥ uVec + (fderiv ℝ Xi x dx *ᵥ mux x + Xi x *ᵥ fderiv ℝ mux x dx) :=
    (fderiv_add_apply (dDu.sub_const yVec) dXm dx).trans
      (by rw [fderiv_sub_const, eDu, eXm, fderiv_pi_const]; simp)
  rw [hP_val, hF_val, hr_val]
  set dmu := fderiv ℝ mux x dx; set dSx := fderiv ℝ Sx x dx
  set dXi := fderiv ℝ Xi x dx; set dD := fderiv ℝ Dmat x dx; set dSy := fderiv ℝ Sy x dx
  have hr_fold : Dmat x *ᵥ uVec - yVec + Xi x *ᵥ mux x = r := rfl
  have hP_fold : (Xi x)ᵀ * (Sy x)⁻¹ * Xi x + (Sx x)⁻¹ = P := rfl
  rw [hr_fold, hP_fold, hFeq]
  have h_logP : (P⁻¹ * (((dXiᵀ * (Sy x)⁻¹ + (Xi x)ᵀ * -((Sy x)⁻¹ * dSy * (Sy x)⁻¹)) * Xi x +
        (Xi x)ᵀ * (Sy x)⁻¹ * dXi) + -((Sx x)⁻¹ * dSx * (Sx x)⁻¹))).trace =
      ((2 • ((Sy x)⁻¹ * Xi x * P⁻¹))ᵀ * dXi).trace + ((-((Sx x)⁻¹ * P⁻¹ * (Sx x)⁻¹))ᵀ * dSx).trace +
        ((-((Sy x)⁻¹ * Xi x * P⁻¹ * (Xi x)ᵀ * (Sy x)⁻¹))ᵀ * dSy).trace := by
    have ht2 : (P⁻¹ * ((Xi x)ᵀ * (Sy x)⁻¹ * dXi)).trace = (((Sy x)⁻¹ * Xi x * P⁻¹)ᵀ * dXi).trace :=
      by simp only [Matrix.transpose_mul, hSyinvt, hPinvt, Matrix.mul_assoc]
    have ht1 : (P⁻¹ * (dXiᵀ * (Sy x)⁻¹ * Xi x)).trace = (((Sy x)⁻¹ * Xi x * P⁻¹)ᵀ * dXi).trace := by
      conv_lhs => rw [← Matrix.trace_transpose]; simp only [Matrix.transpose_mul,
        Matrix.transpose_transpose, hSyinvt, hPinvt]
      rw [Matrix.trace_mul_comm _ P⁻¹, ← Matrix.mul_assoc ((Xi x)ᵀ), ht2]
    have htSy : (P⁻¹ * ((Xi x)ᵀ * ((Sy x)⁻¹ * dSy * (Sy x)⁻¹) * Xi x)).trace =
        (((Sy x)⁻¹ * Xi x * P⁻¹ * (Xi x)ᵀ * (Sy x)⁻¹)ᵀ * dSy).trace := by
      rw [show P⁻¹ * ((Xi x)ᵀ * ((Sy x)⁻¹ * dSy * (Sy x)⁻¹) * Xi x) =
        ((P⁻¹ * (Xi x)ᵀ * (Sy x)⁻¹) * dSy) * ((Sy x)⁻¹ * Xi x) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hSyinvt, hPinvt,
        Matrix.mul_assoc]
    have htSx : (P⁻¹ * ((Sx x)⁻¹ * dSx * (Sx x)⁻¹)).trace =
        (((Sx x)⁻¹ * P⁻¹ * (Sx x)⁻¹)ᵀ * dSx).trace := by
      rw [show P⁻¹ * ((Sx x)⁻¹ * dSx * (Sx x)⁻¹) = ((P⁻¹ * (Sx x)⁻¹) * dSx) * (Sx x)⁻¹ by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
      simp only [Matrix.transpose_mul, hSxinvt, hPinvt, Matrix.mul_assoc]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_add,
      Matrix.trace_neg, Matrix.transpose_neg, ht1, ht2, htSy, htSx, nsmul_mat,
      Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Nat.cast_ofNat]; ring
  have h_quad_r : (dD *ᵥ uVec + (dXi *ᵥ mux x + Xi x *ᵥ dmu)) ⬝ᵥ (F⁻¹ *ᵥ r) +
      r ⬝ᵥ (F⁻¹ *ᵥ (dD *ᵥ uVec + (dXi *ᵥ mux x + Xi x *ᵥ dmu))) =
      gmux ⬝ᵥ dmu + ((2 • (F⁻¹ * Matrix.vecMulVec r (mux x)))ᵀ * dXi).trace + (GDᵀ * dD).trace := by
    have hsym2 : r ⬝ᵥ (F⁻¹ *ᵥ (dD *ᵥ uVec + (dXi *ᵥ mux x + Xi x *ᵥ dmu))) =
        (F⁻¹ *ᵥ r) ⬝ᵥ (dD *ᵥ uVec + (dXi *ᵥ mux x + Xi x *ᵥ dmu)) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hFinvt]
    rw [dotProduct_comm _ (F⁻¹ *ᵥ r), hsym2]
    have hmu : (F⁻¹ *ᵥ r) ⬝ᵥ (Xi x *ᵥ dmu) = (((Xi x)ᵀ * F⁻¹) *ᵥ r) ⬝ᵥ dmu := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec,
        dotProduct_comm]
    have hg : gmux = (2 : ℝ) • (((Xi x)ᵀ * F⁻¹) *ᵥ r) := by
      ext k; simp only [gmux, r, Pi.add_apply, Pi.smul_apply, Matrix.mulVec_add,
        Matrix.mulVec_mulVec]; simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]; ring
    have hgmux : 2 * ((((Xi x)ᵀ * F⁻¹) *ᵥ r) ⬝ᵥ dmu) = gmux ⬝ᵥ dmu := by
      rw [hg, smul_dotProduct, smul_eq_mul]
    have hdXi : 2 * ((F⁻¹ *ᵥ r) ⬝ᵥ (dXi *ᵥ mux x)) =
        ((2 • (F⁻¹ * Matrix.vecMulVec r (mux x)))ᵀ * dXi).trace := by
      rw [dotProduct_mulVec_eq_trace, ← Matrix.mul_vecMulVec, nsmul_mat]
      simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Nat.cast_ofNat]
    have hdD : 2 * ((F⁻¹ *ᵥ r) ⬝ᵥ (dD *ᵥ uVec)) = (GDᵀ * dD).trace := by
      rw [dotProduct_mulVec_eq_trace, ← Matrix.mul_vecMulVec]
      simp only [GD, nsmul_mat, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul, Nat.cast_ofNat]
    simp only [dotProduct_add, hmu]; linarith [hgmux, hdXi, hdD]
  have h_quad_F : r ⬝ᵥ (-(F⁻¹ * (((dXi * Sx x + Xi x * dSx) * (Xi x)ᵀ +
        Xi x * Sx x * dXiᵀ) + dSy) * F⁻¹) *ᵥ r) =
      ((-((Xi x)ᵀ * F⁻¹ * Matrix.vecMulVec r r * F⁻¹ * Xi x))ᵀ * dSx).trace +
        ((-2 • (F⁻¹ * Matrix.vecMulVec r r * F⁻¹ * Xi x * Sx x))ᵀ * dXi).trace +
        ((-(F⁻¹ * Matrix.vecMulVec r r * F⁻¹))ᵀ * dSy).trace := by
    have hdSy_q : r ⬝ᵥ ((F⁻¹ * dSy * F⁻¹) *ᵥ r) =
        ((F⁻¹ * Matrix.vecMulVec r r * F⁻¹)ᵀ * dSy).trace := by
      rw [dotProduct_triple_mulVec_eq_trace, hFinvt]
    have hdSx_q : r ⬝ᵥ ((F⁻¹ * (Xi x * dSx * (Xi x)ᵀ) * F⁻¹) *ᵥ r) =
        (((Xi x)ᵀ * F⁻¹ * Matrix.vecMulVec r r * F⁻¹ * Xi x)ᵀ * dSx).trace := by
      rw [show F⁻¹ * (Xi x * dSx * (Xi x)ᵀ) * F⁻¹ = (F⁻¹ * Xi x) * dSx * ((Xi x)ᵀ * F⁻¹) by
        simp only [Matrix.mul_assoc], dotProduct_triple_mulVec_eq_trace]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hFinvt, Matrix.mul_assoc]
    have hdXi_1 : r ⬝ᵥ ((F⁻¹ * (dXi * Sx x * (Xi x)ᵀ) * F⁻¹) *ᵥ r) =
        ((F⁻¹ * Matrix.vecMulVec r r * F⁻¹ * Xi x * Sx x)ᵀ * dXi).trace := by
      rw [show F⁻¹ * (dXi * Sx x * (Xi x)ᵀ) * F⁻¹ = F⁻¹ * dXi * (Sx x * (Xi x)ᵀ * F⁻¹) by
        simp only [Matrix.mul_assoc], dotProduct_triple_mulVec_eq_trace]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hFinvt, hSxt, Matrix.mul_assoc]
    have hdXi_2 : r ⬝ᵥ ((F⁻¹ * (Xi x * Sx x * dXiᵀ) * F⁻¹) *ᵥ r) =
        ((F⁻¹ * Matrix.vecMulVec r r * F⁻¹ * Xi x * Sx x)ᵀ * dXi).trace := by
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]
      have htrp : (F⁻¹ * (Xi x * Sx x * dXiᵀ) * F⁻¹)ᵀ = F⁻¹ * (dXi * Sx x * (Xi x)ᵀ) * F⁻¹ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hFinvt, hSxt, Matrix.mul_assoc]
      rw [htrp, hdXi_1]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mulVec, Matrix.add_mulVec, dotProduct_neg,
      dotProduct_add, zsmul_mat, Matrix.transpose_neg, Matrix.transpose_smul, Matrix.neg_mul,
      Matrix.smul_mul, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul, Int.cast_neg,
      Int.cast_ofNat]; linarith [hdSy_q, hdSx_q, hdXi_1, hdXi_2]
  have hPq_eq : ((Sx x)⁻¹ + (Xi x)ᵀ * (Sy x)⁻¹ * Xi x) = P := add_comm _ _
  have hlogSx_tr : ((Sx x)⁻¹ * dSx).trace = (((Sx x)⁻¹)ᵀ * dSx).trace := by rw [hSxinvt]
  have hlogSy_tr : ((Sy x)⁻¹ * dSy).trace = (((Sy x)⁻¹)ᵀ * dSy).trace := by rw [hSyinvt]
  rw [dotProduct_add r, ← add_assoc ((dD *ᵥ uVec + (dXi *ᵥ mux x + Xi x *ᵥ dmu)) ⬝ᵥ (F⁻¹ *ᵥ r)),
    add_comm ((dD *ᵥ uVec + (dXi *ᵥ mux x + Xi x *ᵥ dmu)) ⬝ᵥ (F⁻¹ *ᵥ r)) _,
    add_assoc (r ⬝ᵥ _), h_logP, h_quad_r, h_quad_F, hlogSx_tr, hlogSy_tr]
  simp only [GSx, GXi, GSy, hPq_eq, sub_eq_add_neg, zsmul_mat, nsmul_mat, Matrix.transpose_add,
    Matrix.transpose_neg, Matrix.add_mul, Matrix.neg_mul, Matrix.trace_add, Matrix.trace_neg,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Int.cast_neg,
    Int.cast_ofNat, Nat.cast_ofNat]; ring
private lemma trace_mul_fderiv_id {α β : Type*} [Fintype α] [Fintype β]
    (W : Matrix β α ℝ) (M dM : Matrix α β ℝ) :
    (W * fderiv ℝ (fun X ↦ X) M dM).trace = (W * dM).trace :=
  congrArg (fun Z ↦ (W * Z).trace) (fderiv_id_eq M dM)
section BlockFormulas
variable {nx nu ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny] [DecidableEq ny]
  {nD : ℕ} (uVec : Fin nD × nu → ℝ) (yVec : Fin nD × ny → ℝ) (mux : Fin nD × nx → ℝ)
  (Sx : Matrix (Fin nD × nx) (Fin nD × nx) ℝ) (Xi : Matrix (Fin nD × ny) (Fin nD × nx) ℝ)
  (Dmat : Matrix (Fin nD × ny) (Fin nD × nu) ℝ) (Sy : Matrix (Fin nD × ny) (Fin nD × ny) ℝ)
/-- Gradient of `mlBlockCost` wrt $\mu^{(\mathbf{x})}$ (`\label{eq:derivative to mux}`). -/
theorem vecGrad_mlBlockCost_mux (hSx : Sx.PosDef) (hSy : Sy.PosDef) :
    DifferentiableAt ℝ (fun m ↦ mlBlockCost uVec yVec m Sx Xi Dmat Sy) mux ∧
      vecGrad (fun m ↦ mlBlockCost uVec yVec m Sx Xi Dmat Sy) mux =
        2 • ((Xiᵀ * (Sy + Xi * Sx * Xiᵀ)⁻¹) *ᵥ (Dmat *ᵥ uVec - yVec)) +
          2 • ((Xiᵀ * (Sy + Xi * Sx * Xiᵀ)⁻¹ * Xi) *ᵥ mux) := by
  obtain ⟨hd, heq⟩ := fderiv_mlBlockCost_comp uVec yVec differentiableAt_fun_id
    (differentiableAt_const Sx) (differentiableAt_const Xi) (differentiableAt_const Dmat)
    (differentiableAt_const Sy) hSx hSy
  exact ⟨hd, vecGrad_eq_of_fderiv fun dv ↦ by simpa using heq dv⟩
/-- Matrix derivative of `mlBlockCost` wrt $S^{(\mathbf{x})}$ (`\label{eq:derivative to Sx}`). -/
theorem matDeriv_mlBlockCost_Sx (hSx : Sx.PosDef) (hSy : Sy.PosDef) :
    let r := Dmat *ᵥ uVec - yVec + Xi *ᵥ mux
    DifferentiableAt ℝ (fun S ↦ mlBlockCost uVec yVec mux S Xi Dmat Sy) Sx ∧
      matDeriv (fun S ↦ mlBlockCost uVec yVec mux S Xi Dmat Sy) Sx =
        -(Xiᵀ * (Sy + Xi * Sx * Xiᵀ)⁻¹ * Matrix.vecMulVec r r * (Sy + Xi * Sx * Xiᵀ)⁻¹ * Xi) -
          Sx⁻¹ * (Sx⁻¹ + Xiᵀ * Sy⁻¹ * Xi)⁻¹ * Sx⁻¹ + Sx⁻¹ := by
  intro r; obtain ⟨hd, heq⟩ := fderiv_mlBlockCost_comp uVec yVec (differentiableAt_const mux)
    differentiableAt_fun_id (differentiableAt_const Xi) (differentiableAt_const Dmat)
    (differentiableAt_const Sy) hSx hSy
  refine ⟨hd, matDeriv_eq_of_fderiv fun dS ↦ (heq dS).trans ?_⟩
  simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, dotProduct_zero, Matrix.mul_zero,
    Matrix.trace_zero, zero_add, add_zero]; exact trace_mul_fderiv_id _ Sx dS
/-- Repaired matrix derivative of `mlBlockCost` wrt $\Xi$ (`\label{eq:derivative to Xi}`). -/
theorem matDeriv_mlBlockCost_Xi (hSx : Sx.PosDef) (hSy : Sy.PosDef) :
    let r := Dmat *ᵥ uVec - yVec + Xi *ᵥ mux
    DifferentiableAt ℝ (fun X ↦ mlBlockCost uVec yVec mux Sx X Dmat Sy) Xi ∧
      matDeriv (fun X ↦ mlBlockCost uVec yVec mux Sx X Dmat Sy) Xi =
        -2 • ((Sy + Xi * Sx * Xiᵀ)⁻¹ * Matrix.vecMulVec r r * (Sy + Xi * Sx * Xiᵀ)⁻¹ * Xi * Sx) +
          2 • ((Sy + Xi * Sx * Xiᵀ)⁻¹ * Matrix.vecMulVec r mux) +
          2 • (Sy⁻¹ * Xi * (Xiᵀ * Sy⁻¹ * Xi + Sx⁻¹)⁻¹) := by
  intro r; obtain ⟨hd, heq⟩ := fderiv_mlBlockCost_comp uVec yVec (differentiableAt_const mux)
    (differentiableAt_const Sx) differentiableAt_fun_id (differentiableAt_const Dmat)
    (differentiableAt_const Sy) hSx hSy
  refine ⟨hd, matDeriv_eq_of_fderiv fun dX ↦ (heq dX).trans ?_⟩
  simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, dotProduct_zero, Matrix.mul_zero,
    Matrix.trace_zero, zero_add, add_zero]; exact trace_mul_fderiv_id _ Xi dX
/-- Matrix derivative of `mlBlockCost` wrt $\mathbf{D}$ (`\label{eq:derivative to D}`). -/
theorem matDeriv_mlBlockCost_D [DecidableEq nu] (hSx : Sx.PosDef) (hSy : Sy.PosDef) :
    let r := Dmat *ᵥ uVec - yVec + Xi *ᵥ mux
    DifferentiableAt ℝ (fun D ↦ mlBlockCost uVec yVec mux Sx Xi D Sy) Dmat ∧
      matDeriv (fun D ↦ mlBlockCost uVec yVec mux Sx Xi D Sy) Dmat =
        2 • ((Sy + Xi * Sx * Xiᵀ)⁻¹ * Matrix.vecMulVec r uVec) ∧
      matDeriv (fun D ↦ mlBlockCost uVec yVec mux Sx Xi D Sy) Dmat =
        2 • ((Sy + Xi * Sx * Xiᵀ)⁻¹ * Dmat * Matrix.vecMulVec uVec uVec) -
          2 • ((Sy + Xi * Sx * Xiᵀ)⁻¹ * Matrix.vecMulVec (yVec + Xi *ᵥ mux) uVec) +
          4 • ((Sy + Xi * Sx * Xiᵀ)⁻¹ * Matrix.vecMulVec (Xi *ᵥ mux) uVec) := by
  intro r; obtain ⟨hd, heq⟩ := fderiv_mlBlockCost_comp uVec yVec (differentiableAt_const mux)
    (differentiableAt_const Sx) (differentiableAt_const Xi) differentiableAt_fun_id
    (differentiableAt_const Sy) hSx hSy
  have h1 : matDeriv (fun D ↦ mlBlockCost uVec yVec mux Sx Xi D Sy) Dmat =
      2 • ((Sy + Xi * Sx * Xiᵀ)⁻¹ * Matrix.vecMulVec r uVec) := by
    refine matDeriv_eq_of_fderiv fun dD ↦ (heq dD).trans ?_
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, dotProduct_zero, Matrix.mul_zero,
      Matrix.trace_zero, zero_add, add_zero]; exact trace_mul_fderiv_id _ Dmat dD
  refine ⟨hd, h1, h1.trans ?_⟩
  ext p q; simp only [r, nsmul_mat, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.mul_assoc, Matrix.mul_vecMulVec, Matrix.vecMulVec_apply, Matrix.mulVec_add,
    Matrix.mulVec_sub, Matrix.mulVec_mulVec, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
    Nat.cast_ofNat]; ring
/-- Matrix derivative of `mlBlockCost` wrt $S^{(\mathbf{y})}$ (`\label{eq:derivative to Sy}`). -/
theorem matDeriv_mlBlockCost_Sy (hSx : Sx.PosDef) (hSy : Sy.PosDef) :
    let r := Dmat *ᵥ uVec - yVec + Xi *ᵥ mux
    DifferentiableAt ℝ (fun S ↦ mlBlockCost uVec yVec mux Sx Xi Dmat S) Sy ∧
      matDeriv (fun S ↦ mlBlockCost uVec yVec mux Sx Xi Dmat S) Sy =
        -((Sy + Xi * Sx * Xiᵀ)⁻¹ * Matrix.vecMulVec r r * (Sy + Xi * Sx * Xiᵀ)⁻¹) -
          Sy⁻¹ * Xi * (Xiᵀ * Sy⁻¹ * Xi + Sx⁻¹)⁻¹ * Xiᵀ * Sy⁻¹ + Sy⁻¹ := by
  intro r; obtain ⟨hd, heq⟩ := fderiv_mlBlockCost_comp uVec yVec (differentiableAt_const mux)
    (differentiableAt_const Sx) (differentiableAt_const Xi) (differentiableAt_const Dmat)
    differentiableAt_fun_id hSx hSy
  refine ⟨hd, matDeriv_eq_of_fderiv fun dS ↦ (heq dS).trans ?_⟩
  simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, dotProduct_zero, Matrix.mul_zero,
    Matrix.trace_zero, zero_add]; exact trace_mul_fderiv_id _ Sy dS
end BlockFormulas
private lemma vecMulVec_zero_left {α β : Type*} (v : β → ℝ) :
    Matrix.vecMulVec (0 : α → ℝ) v = 0 := by ext; simp [Matrix.vecMulVec_apply]
private lemma ext_fin1_prod {M N : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ}
    (h : M (0, 0) (0, 0) = N (0, 0) (0, 0)) : M = N := by
  ext ⟨t, i⟩ ⟨s, j⟩; fin_cases t; fin_cases i; fin_cases s; fin_cases j; exact h
private lemma selfAdjoint_one_fin (n : ℕ) : IsSelfAdjoint (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [isSelfAdjoint_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_one]
private lemma smul_one_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix ι ι ℝ))⁻¹ = c⁻¹ • (1 : Matrix ι ι ℝ) :=
  Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul])
private lemma smul_one_add_one {ι : Type*} [DecidableEq ι] (c : ℝ) :
    c • (1 : Matrix ι ι ℝ) + 1 = (c + 1) • (1 : Matrix ι ι ℝ) := by rw [add_smul, one_smul]
private def fin1ParamWithSv (c : ℝ) : ParamSpace (Fin 1) (Fin 1) (Fin 1) :=
  ParamSpace.mk' 0 0 1 0 0 0 ⟨1, selfAdjoint_one_fin 1⟩ ⟨1, selfAdjoint_one_fin 1⟩
    ⟨c • 1, (IsSelfAdjoint.all c).smul (selfAdjoint_one_fin 1)⟩
private lemma fin1ParamWithSv_blocks {c : ℝ} (hc : 0 < c) (u : Fin 1 → Fin 1 → ℝ) :
    let θ := fin1ParamWithSv c
    θ ∈ FeasibleParams (Fin 1) (Fin 1) (Fin 1) ∧
      feedthroughBlockDiag θ 1 *ᵥ stackVec u - stackVec (0 : Fin 1 → Fin 1 → ℝ) +
        obsBlockDiag θ u *ᵥ trajMeanX θ u = 0 ∧
      trajCovX θ 1 = 1 ∧ obsBlockDiag θ u = 1 ∧ trajCovY θ 1 = c • 1 := by
  refine ⟨⟨by simpa [fin1ParamWithSv] using Matrix.PosDef.one,
    by simpa [fin1ParamWithSv] using Matrix.PosDef.one,
    by simpa [fin1ParamWithSv] using Matrix.PosDef.one.smul hc⟩, ?_, ?_, ?_, ?_⟩
  · ext ⟨t, i⟩; fin_cases t; fin_cases i
    simp [fin1ParamWithSv, trajMeanX_def, finStateMeanAt_def, feedthroughBlockDiag_def,
      ParamSpace.xiAt_def, obsMatrix_def]
  · exact ext_fin1_prod (by simp [fin1ParamWithSv, trajCovX_apply, stateCovBlock_def])
  · exact ext_fin1_prod (by
      simp [fin1ParamWithSv, obsBlockDiag_apply, ParamSpace.xiAt_def, obsMatrix_def])
  · exact ext_fin1_prod (by simp [fin1ParamWithSv, trajCovY_def])
/-- Discrepancy witness on `FeasibleParams (Fin 1) (Fin 1) (Fin 1)` (`nD = 1`) for the missing
inverse on `Sy` in `sec_04_ML.tex` (`\label{eq:derivative to Xi}`, line 580). -/
theorem mlBlockCost_deriv_Xi_paper_discrepancy :
    ∃ (θ : ParamSpace (Fin 1) (Fin 1) (Fin 1)) (u y : Fin 1 → Fin 1 → ℝ),
      θ ∈ FeasibleParams (Fin 1) (Fin 1) (Fin 1) ∧
      let uVec := stackVec u; let yVec := stackVec y; let mux := trajMeanX θ u
      let Sx := trajCovX θ 1; let Xi := obsBlockDiag θ u; let Dmat := feedthroughBlockDiag θ 1
      let Sy := trajCovY θ 1; let r := Dmat *ᵥ uVec - yVec + Xi *ᵥ mux
      matDeriv (fun X ↦ mlBlockCost uVec yVec mux Sx X Dmat Sy) Xi ≠
        -2 • ((Sy + Xi * Sx * Xiᵀ)⁻¹ * Matrix.vecMulVec r r * (Sy + Xi * Sx * Xiᵀ)⁻¹ * Xi * Sx) +
          2 • ((Sy + Xi * Sx * Xiᵀ)⁻¹ * Matrix.vecMulVec r mux) +
          2 • (Sy⁻¹ * Xi * (Xiᵀ * Sy * Xi + Sx⁻¹)⁻¹) := by
  obtain ⟨hθ, hr, hSx1, hXi1, hSy4⟩ := fin1ParamWithSv_blocks (by norm_num : (0 : ℝ) < 4) 0
  refine ⟨fin1ParamWithSv 4, 0, 0, hθ, ?_⟩; intro uVec yVec mux Sx Xi Dmat Sy r hEq
  rw [(matDeriv_mlBlockCost_Xi uVec yVec mux Sx Xi Dmat Sy
    (trajCovX_posDef hθ 1) (trajCovY_posDef hθ 1)).2] at hEq
  have hr0 : r = 0 := hr; change Dmat *ᵥ uVec - yVec + Xi *ᵥ mux = 0 at hr
  rw [hr, hr0, vecMulVec_zero_left, vecMulVec_zero_left, show Sx = 1 from hSx1,
    show Xi = 1 from hXi1, show Sy = (4 : ℝ) • 1 from hSy4] at hEq
  simp only [zsmul_mat, nsmul_mat] at hEq; have h00 := congrFun (congrFun hEq (0, 0)) (0, 0)
  simp [smul_one_inv (by norm_num : (4 : ℝ) ≠ 0), smul_one_add_one,
    smul_one_inv (by norm_num : (4⁻¹ + 1 : ℝ) ≠ 0),
    smul_one_inv (by norm_num : (4 + 1 : ℝ) ≠ 0)] at h00
  norm_num at h00
end BlockDerivatives
/-! ### 3. Trajectory Sensitivity Derivatives (Section 4.2, Eqs. 31–35) -/
section TrajectorySensitivities
section PowDeriv
variable {nx : Type*} [Fintype nx] [DecidableEq nx]
/-- Matrix power derivative $\tilde{f}_{i,j}^n(A) = \sum_{r=0}^{n-1} A^r E_{i,j} A^{n-1-r}$. -/
def powDerivMat (A : Matrix nx nx ℝ) (i j : nx) (n : ℕ) : Matrix nx nx ℝ :=
  ∑ r ∈ Finset.range n, (A ^ r) * Matrix.single i j 1 * (A ^ (n - 1 - r))
/-- Literal formula $f_{i,j}^n(A) = \sum_{r=0}^{n-1} A^r E_{i,j} A^{n-1}$ (`sec_04_ML.tex:640`). -/
def paperPowDerivMat (A : Matrix nx nx ℝ) (i j : nx) (n : ℕ) : Matrix nx nx ℝ :=
  ∑ r ∈ Finset.range n, (A ^ r) * Matrix.single i j 1 * (A ^ (n - 1))
@[simp, grind =] theorem powDerivMat_zero (A : Matrix nx nx ℝ) (i j : nx) :
    powDerivMat A i j 0 = 0 := by simp [powDerivMat]
@[simp, grind =] theorem powDerivMat_one (A : Matrix nx nx ℝ) (i j : nx) :
    powDerivMat A i j 1 = Matrix.single i j 1 := by simp [powDerivMat]
private lemma fderiv_matPow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Matrix nx nx ℝ} {x : E} (hf : DifferentiableAt ℝ f x) :
    ∀ n : ℕ, DifferentiableAt ℝ (fun e ↦ f e ^ n) x ∧ ∀ dx, fderiv ℝ (fun e ↦ f e ^ n) x dx =
      ∑ r ∈ Finset.range n, (f x ^ r) * fderiv ℝ f x dx * (f x ^ (n - 1 - r))
  | 0 => by simp
  | n + 1 => by
      obtain ⟨hdn, heqn⟩ := fderiv_matPow hf n; obtain ⟨hd1, heq1⟩ := fderiv_matMul hdn hf
      have hfn : (fun e ↦ f e ^ n * f e) = fun e ↦ f e ^ (n + 1) :=
        funext fun e ↦ (pow_succ (f e) n).symm
      rw [hfn] at hd1 heq1; refine ⟨hd1, fun dx ↦ ?_⟩
      rw [heq1 dx, heqn dx, Finset.sum_mul, Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.mul_one]
      refine congrArg (· + _) (Finset.sum_congr rfl fun r hr ↦ ?_)
      have hlt := Finset.mem_range.mp hr
      rw [Matrix.mul_assoc, ← pow_succ, show n - 1 - r + 1 = n - r by omega]
private lemma fderiv_matPow_id (A dA : Matrix nx nx ℝ) (n : ℕ) :
    DifferentiableAt ℝ (fun M : Matrix nx nx ℝ ↦ M ^ n) A ∧ fderiv ℝ (fun M ↦ M ^ n) A dA =
      ∑ r ∈ Finset.range n, (A ^ r) * dA * (A ^ (n - 1 - r)) := by
  obtain ⟨hd, heq⟩ := fderiv_matPow (f := fun M : Matrix nx nx ℝ ↦ M) differentiableAt_fun_id n
  exact ⟨hd, (heq dA).trans (Finset.sum_congr rfl fun r _ ↦
    congrArg (fun Z ↦ A ^ r * Z * A ^ (n - 1 - r)) (fderiv_id_eq A dA))⟩
/-- Directional derivative of $M \mapsto M^n$ along $E_{i,j}$ equals `powDerivMat A i j n`. -/
theorem fderiv_matrix_pow_single (A : Matrix nx nx ℝ) (i j : nx) (n : ℕ) :
    DifferentiableAt ℝ (fun M : Matrix nx nx ℝ ↦ M ^ n) A ∧
      fderiv ℝ (fun M : Matrix nx nx ℝ ↦ M ^ n) A (Matrix.single i j 1) = powDerivMat A i j n :=
  fderiv_matPow_id A (Matrix.single i j 1) n
end PowDeriv
section ParamUpdates
variable {nx nu ny : Type*} (θ : ParamSpace nx nu ny)
/-- Component update replacing `θ.matA` by `A`. -/
def ParamSpace.withMatA (A : Matrix nx nx ℝ) : ParamSpace nx nu ny :=
  ParamSpace.mk' A θ.matB θ.matC0 θ.matC θ.matD θ.meanX0 θ.symCovX0 θ.symCovW θ.symCovV
/-- Component update replacing `θ.matB` by `B`. -/
def ParamSpace.withMatB (B : Matrix nx nu ℝ) : ParamSpace nx nu ny :=
  ParamSpace.mk' θ.matA B θ.matC0 θ.matC θ.matD θ.meanX0 θ.symCovX0 θ.symCovW θ.symCovV
/-- Component update replacing `θ.matC0` by `C0`. -/
def ParamSpace.withMatC0 (C0 : Matrix ny nx ℝ) : ParamSpace nx nu ny :=
  ParamSpace.mk' θ.matA θ.matB C0 θ.matC θ.matD θ.meanX0 θ.symCovX0 θ.symCovW θ.symCovV
/-- Component update replacing `θ.matC` at input coordinate `k` by `Ck`. -/
def ParamSpace.withMatCAt [DecidableEq nu] (k : nu) (Ck : Matrix ny nx ℝ) : ParamSpace nx nu ny :=
  ParamSpace.mk' θ.matA θ.matB θ.matC0 (Function.update θ.matC k Ck) θ.matD θ.meanX0
    θ.symCovX0 θ.symCovW θ.symCovV
/-- Component update replacing `θ.matD` by `D`. -/
def ParamSpace.withMatD (D : Matrix ny nu ℝ) : ParamSpace nx nu ny :=
  ParamSpace.mk' θ.matA θ.matB θ.matC0 θ.matC D θ.meanX0 θ.symCovX0 θ.symCovW θ.symCovV
/-- Component update replacing `θ.meanX0` by `mux0`. -/
def ParamSpace.withMeanX0 (mux0 : nx → ℝ) : ParamSpace nx nu ny :=
  ParamSpace.mk' θ.matA θ.matB θ.matC0 θ.matC θ.matD mux0 θ.symCovX0 θ.symCovW θ.symCovV
/-- Component update replacing `θ.symCovX0` by `Sx0`. -/
def ParamSpace.withSymCovX0 (Sx0 : selfAdjoint (Matrix nx nx ℝ)) : ParamSpace nx nu ny :=
  ParamSpace.mk' θ.matA θ.matB θ.matC0 θ.matC θ.matD θ.meanX0 Sx0 θ.symCovW θ.symCovV
/-- Component update replacing `θ.symCovW` by `Sw`. -/
def ParamSpace.withSymCovW (Sw : selfAdjoint (Matrix nx nx ℝ)) : ParamSpace nx nu ny :=
  ParamSpace.mk' θ.matA θ.matB θ.matC0 θ.matC θ.matD θ.meanX0 θ.symCovX0 Sw θ.symCovV
/-- Component update replacing `θ.symCovV` by `Sv`. -/
def ParamSpace.withSymCovV (Sv : selfAdjoint (Matrix ny ny ℝ)) : ParamSpace nx nu ny :=
  ParamSpace.mk' θ.matA θ.matB θ.matC0 θ.matC θ.matD θ.meanX0 θ.symCovX0 θ.symCovW Sv
end ParamUpdates

section MeanSensitivities
variable {nx nu ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] {nD : ℕ}
/-- Three-branch sensitivity for $\partial \mu_t^{(\mathbf{x})}(\theta) / \partial A_{i,j}$
(`\label{eq:J derivative A2}`). -/
def finStateMeanDerivA (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) (i j : nx) (t : ℕ) :
    nx → ℝ := if t = 0 then 0 else if t = 1 then Matrix.single i j 1 *ᵥ θ.meanX0
  else powDerivMat θ.matA i j t *ᵥ θ.meanX0 +
    ∑ k ∈ Finset.univ.filter (fun k : Fin nD ↦ k.1 < t - 1),
      powDerivMat θ.matA i j (t - 1 - k.1) *ᵥ (θ.matB *ᵥ u k)
@[simp, grind =] theorem finStateMeanDerivA_zero (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (i j : nx) : finStateMeanDerivA θ u i j 0 = 0 := rfl
@[simp, grind =] theorem finStateMeanDerivA_one (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (i j : nx) : finStateMeanDerivA θ u i j 1 = Matrix.single i j 1 *ᵥ θ.meanX0 := rfl
theorem finStateMeanDerivA_of_two_le (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) (i j : nx)
    {t : ℕ} (ht : 2 ≤ t) : finStateMeanDerivA θ u i j t = powDerivMat θ.matA i j t *ᵥ θ.meanX0 +
      ∑ k ∈ Finset.univ.filter (fun k : Fin nD ↦ k.1 < t - 1),
        powDerivMat θ.matA i j (t - 1 - k.1) *ᵥ (θ.matB *ᵥ u k) := by
  unfold finStateMeanDerivA; split_ifs <;> first | rfl | omega
/-- Sensitivity of $\mu_t^{(\mathbf{x})}(\theta)$ wrt $A_{i,j}$ (`\label{eq:J derivative A2}`). -/
theorem fderiv_finStateMeanAt_matA (θ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ) (i j : nx)
    (t : ℕ) : DifferentiableAt ℝ (fun A ↦ finStateMeanAt (θ.withMatA A) u t) θ.matA ∧
      fderiv ℝ (fun A ↦ finStateMeanAt (θ.withMatA A) u t) θ.matA (Matrix.single i j 1) =
        powDerivMat θ.matA i j t *ᵥ θ.meanX0 +
          ∑ k ∈ Finset.univ.filter (fun k : Fin nD ↦ k.1 < t),
            powDerivMat θ.matA i j (t - 1 - k.1) *ᵥ (θ.matB *ᵥ u k) ∧
      fderiv ℝ (fun A ↦ finStateMeanAt (θ.withMatA A) u t) θ.matA (Matrix.single i j 1) =
        finStateMeanDerivA θ u i j t := by
  let s := Finset.univ.filter (fun k : Fin nD ↦ k.1 < t)
  have hfn : (fun A ↦ finStateMeanAt (θ.withMatA A) u t) = fun A : Matrix nx nx ℝ ↦
      (A ^ t) *ᵥ θ.meanX0 + ∑ k ∈ s, (A ^ (t - 1 - k.1)) *ᵥ (θ.matB *ᵥ u k) := rfl
  rw [hfn]
  have hterm (m : ℕ) (v : nx → ℝ) : DifferentiableAt ℝ (fun A : Matrix nx nx ℝ ↦ (A ^ m) *ᵥ v)
      θ.matA ∧ fderiv ℝ (fun A : Matrix nx nx ℝ ↦ (A ^ m) *ᵥ v) θ.matA (Matrix.single i j 1) =
        powDerivMat θ.matA i j m *ᵥ v := by
    obtain ⟨hpm, heqm⟩ := fderiv_matPow_id θ.matA (Matrix.single i j 1) m
    obtain ⟨hd, heq⟩ := fderiv_mulVec hpm (differentiableAt_const v)
    exact ⟨hd, (heq _).trans (by
      rw [fderiv_pi_const, Matrix.mulVec_zero, add_zero]; exact congrArg (· *ᵥ v) heqm)⟩
  have hd0 := hterm t θ.meanX0; have hdk (k : Fin nD) := hterm (t - 1 - k.1) (θ.matB *ᵥ u k)
  have hdsum := DifferentiableAt.fun_sum (u := s) fun k _ ↦ (hdk k).1
  have hunif : fderiv ℝ (fun A : Matrix nx nx ℝ ↦ (A ^ t) *ᵥ θ.meanX0 +
      ∑ k ∈ s, (A ^ (t - 1 - k.1)) *ᵥ (θ.matB *ᵥ u k)) θ.matA (Matrix.single i j 1) =
      powDerivMat θ.matA i j t *ᵥ θ.meanX0 +
        ∑ k ∈ s, powDerivMat θ.matA i j (t - 1 - k.1) *ᵥ (θ.matB *ᵥ u k) :=
    (fderiv_add_apply hd0.1 hdsum _).trans (congrArg₂ (· + ·) hd0.2
      ((fderiv_sum_apply s (fun k _ ↦ (hdk k).1) _).trans
        (Finset.sum_congr rfl fun k _ ↦ (hdk k).2)))
  refine ⟨hd0.1.fun_add hdsum, hunif, hunif.trans ?_⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [s]
  · rcases eq_or_ne t 1 with rfl | ht1
    · rw [Finset.sum_eq_zero fun k _ ↦ by simp, add_zero, powDerivMat_one, finStateMeanDerivA_one]
    · rw [finStateMeanDerivA_of_two_le θ u i j (by omega)]
      refine congrArg (_ + ·) (Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hnot ↦ ?_)).symm
      · simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; omega
      · simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hk hnot
        rw [show t - 1 - k.1 = 0 by omega]; simp
/-- Sensitivity of $\mu_t^{(\mathbf{x})}(\theta)$ wrt $B_{i,k}$ (`\label{eq:J derivative B}`). -/
theorem fderiv_finStateMeanAt_matB [DecidableEq nu] (θ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (i : nx) (k : nu) (t : ℕ) :
    DifferentiableAt ℝ (fun B ↦ finStateMeanAt (θ.withMatB B) u t) θ.matB ∧
      fderiv ℝ (fun B ↦ finStateMeanAt (θ.withMatB B) u t) θ.matB (Matrix.single i k 1) =
        ∑ τ ∈ Finset.univ.filter (fun τ : Fin nD ↦ τ.1 < t),
          u τ k • (θ.matA ^ (t - 1 - τ.1)).col i := by
  let s := Finset.univ.filter (fun τ : Fin nD ↦ τ.1 < t)
  have hfn : (fun B ↦ finStateMeanAt (θ.withMatB B) u t) = fun B : Matrix nx nu ℝ ↦
      (θ.matA ^ t) *ᵥ θ.meanX0 + ∑ τ ∈ s, (θ.matA ^ (t - 1 - τ.1)) *ᵥ (B *ᵥ u τ) := rfl
  rw [hfn]
  have hdτ (τ : Fin nD) : DifferentiableAt ℝ
      (fun B : Matrix nx nu ℝ ↦ (θ.matA ^ (t - 1 - τ.1)) *ᵥ (B *ᵥ u τ)) θ.matB ∧
      fderiv ℝ (fun B : Matrix nx nu ℝ ↦ (θ.matA ^ (t - 1 - τ.1)) *ᵥ (B *ᵥ u τ))
        θ.matB (Matrix.single i k 1) = u τ k • (θ.matA ^ (t - 1 - τ.1)).col i := by
    obtain ⟨hd1, heq1⟩ := fderiv_mulVec (f := fun B : Matrix nx nu ℝ ↦ B) (x := θ.matB)
      differentiableAt_fun_id (differentiableAt_const (u τ))
    obtain ⟨hd2, heq2⟩ := fderiv_mulVec (differentiableAt_const (θ.matA ^ (t - 1 - τ.1))) hd1
    have h1 : fderiv ℝ (fun B : Matrix nx nu ℝ ↦ B *ᵥ u τ) θ.matB (Matrix.single i k 1) =
        Matrix.single i k (1 : ℝ) *ᵥ u τ := (heq1 _).trans (by
      rw [fderiv_pi_const, Matrix.mulVec_zero, add_zero]
      exact congrArg (· *ᵥ u τ) (fderiv_id_eq θ.matB _))
    have hsingle : Matrix.single i k (1 : ℝ) *ᵥ u τ = u τ k • Pi.single i 1 := by
      ext m; simp only [Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.smul_apply,
        Pi.single_apply, smul_eq_mul]
      by_cases hm : m = i
      · subst hm; rw [Finset.sum_eq_single k] <;> [simp; (intro c _ hc; simp [hc.symm]); simp]
      · simp [hm, Ne.symm hm]
    refine ⟨hd2, (heq2 _).trans ?_⟩; rw [fderiv_mat_const, Matrix.zero_mulVec, zero_add]
    exact (congrArg ((θ.matA ^ (t - 1 - τ.1)) *ᵥ ·) (h1.trans hsingle)).trans
      (by rw [Matrix.mulVec_smul, Matrix.mulVec_single_one])
  have hdsum := DifferentiableAt.fun_sum (u := s) fun τ _ ↦ (hdτ τ).1
  refine ⟨(differentiableAt_const _).fun_add hdsum,
    (fderiv_add_apply (differentiableAt_const _) hdsum _).trans ?_⟩
  rw [fderiv_pi_const, zero_add, fderiv_sum_apply s (fun τ _ ↦ (hdτ τ).1)]
  exact Finset.sum_congr rfl fun τ _ ↦ (hdτ τ).2
end MeanSensitivities

section CovSensitivities
variable {nx nu ny : Type*} [Fintype nx] [DecidableEq nx]
/-- Seven-branch sensitivity for $\partial S_{t,s}^{(\mathbf{x})}(\theta) / \partial A_{i,j}$
(`\label{eq:J derivative A3}`). -/
def stateCovBlockDerivA (θ : ParamSpace nx nu ny) (i j : nx) (t s : ℕ) : Matrix nx nx ℝ :=
  let base := (θ.matA ^ t) * θ.covX0 * (powDerivMat θ.matA i j s)ᵀ +
    powDerivMat θ.matA i j t * θ.covX0 * (θ.matA ^ s)ᵀ
  if t = 0 ∧ s = 0 then 0
  else if t = 0 ∧ 1 ≤ s then θ.covX0 * (powDerivMat θ.matA i j s)ᵀ
  else if 1 ≤ t ∧ s = 0 then powDerivMat θ.matA i j t * θ.covX0
  else if t = 1 ∧ s = 1 then base
  else if t = 1 ∧ 2 ≤ s then base + θ.covW * (powDerivMat θ.matA i j (s - 1))ᵀ
  else if 2 ≤ t ∧ s = 1 then base + powDerivMat θ.matA i j (t - 1) * θ.covW
  else base + ∑ k ∈ Finset.range (min s t),
    ((θ.matA ^ (t - 1 - k)) * θ.covW * (powDerivMat θ.matA i j (s - 1 - k))ᵀ +
      powDerivMat θ.matA i j (t - 1 - k) * θ.covW * (θ.matA ^ (s - 1 - k))ᵀ)
@[simp, grind =] theorem stateCovBlockDerivA_zero_zero (θ : ParamSpace nx nu ny) (i j : nx) :
    stateCovBlockDerivA θ i j 0 0 = 0 := rfl
theorem stateCovBlockDerivA_zero_pos (θ : ParamSpace nx nu ny) (i j : nx) {s : ℕ} (hs : 1 ≤ s) :
    stateCovBlockDerivA θ i j 0 s = θ.covX0 * (powDerivMat θ.matA i j s)ᵀ := by
  unfold stateCovBlockDerivA; split_ifs <;> simp_all
theorem stateCovBlockDerivA_pos_zero (θ : ParamSpace nx nu ny) (i j : nx) {t : ℕ} (ht : 1 ≤ t) :
    stateCovBlockDerivA θ i j t 0 = powDerivMat θ.matA i j t * θ.covX0 := by
  unfold stateCovBlockDerivA; split_ifs <;> simp_all
theorem stateCovBlockDerivA_one_one (θ : ParamSpace nx nu ny) (i j : nx) :
    stateCovBlockDerivA θ i j 1 1 = (θ.matA ^ 1) * θ.covX0 * (powDerivMat θ.matA i j 1)ᵀ +
      powDerivMat θ.matA i j 1 * θ.covX0 * (θ.matA ^ 1)ᵀ := rfl
theorem stateCovBlockDerivA_one_of_two_le (θ : ParamSpace nx nu ny) (i j : nx) {s : ℕ}
    (hs : 2 ≤ s) : stateCovBlockDerivA θ i j 1 s =
      (θ.matA ^ 1) * θ.covX0 * (powDerivMat θ.matA i j s)ᵀ +
        powDerivMat θ.matA i j 1 * θ.covX0 * (θ.matA ^ s)ᵀ +
        θ.covW * (powDerivMat θ.matA i j (s - 1))ᵀ := by
  unfold stateCovBlockDerivA; split_ifs <;> simp_all
theorem stateCovBlockDerivA_of_two_le_one (θ : ParamSpace nx nu ny) (i j : nx) {t : ℕ}
    (ht : 2 ≤ t) : stateCovBlockDerivA θ i j t 1 =
      (θ.matA ^ t) * θ.covX0 * (powDerivMat θ.matA i j 1)ᵀ +
        powDerivMat θ.matA i j t * θ.covX0 * (θ.matA ^ 1)ᵀ +
        powDerivMat θ.matA i j (t - 1) * θ.covW := by
  unfold stateCovBlockDerivA; split_ifs <;> simp_all
theorem stateCovBlockDerivA_of_two_le (θ : ParamSpace nx nu ny) (i j : nx) {t s : ℕ} (ht : 2 ≤ t)
    (hs : 2 ≤ s) : stateCovBlockDerivA θ i j t s =
      (θ.matA ^ t) * θ.covX0 * (powDerivMat θ.matA i j s)ᵀ +
        powDerivMat θ.matA i j t * θ.covX0 * (θ.matA ^ s)ᵀ + ∑ k ∈ Finset.range (min s t),
          ((θ.matA ^ (t - 1 - k)) * θ.covW * (powDerivMat θ.matA i j (s - 1 - k))ᵀ +
            powDerivMat θ.matA i j (t - 1 - k) * θ.covW * (θ.matA ^ (s - 1 - k))ᵀ) := by
  unfold stateCovBlockDerivA; split_ifs <;> simp_all
private lemma fderiv_pow_mul_const_mul_pow_transpose (A M : Matrix nx nx ℝ) (i j : nx) (a b : ℕ) :
    DifferentiableAt ℝ (fun X : Matrix nx nx ℝ ↦ (X ^ a) * M * (X ^ b)ᵀ) A ∧
      fderiv ℝ (fun X : Matrix nx nx ℝ ↦ (X ^ a) * M * (X ^ b)ᵀ) A (Matrix.single i j 1) =
        (A ^ a) * M * (powDerivMat A i j b)ᵀ + powDerivMat A i j a * M * (A ^ b)ᵀ := by
  obtain ⟨hda, heqa⟩ := fderiv_matPow_id A (Matrix.single i j 1) a
  obtain ⟨hdb, heqb⟩ := fderiv_matPow_id A (Matrix.single i j 1) b
  obtain ⟨hdbt, heqbt⟩ := fderiv_transpose hdb
  obtain ⟨hd1, heq1⟩ := fderiv_matMul hda (differentiableAt_const M)
  obtain ⟨hd2, heq2⟩ := fderiv_matMul hd1 hdbt
  have h1 : fderiv ℝ (fun X ↦ (X ^ a) * M) A (Matrix.single i j 1) = powDerivMat A i j a * M :=
    (heq1 _).trans (by
      rw [fderiv_mat_const, Matrix.mul_zero, add_zero]; exact congrArg (· * M) heqa)
  have h2 : fderiv ℝ (fun X ↦ (X ^ b)ᵀ) A (Matrix.single i j 1) = (powDerivMat A i j b)ᵀ :=
    (heqbt _).trans (congrArg Matrix.transpose heqb)
  exact ⟨hd2, (heq2 _).trans ((congrArg₂ (· + ·)
    (congrArg (· * (A ^ b)ᵀ) h1) (congrArg (A ^ a * M * ·) h2)).trans (add_comm _ _))⟩
/-- Sensitivity of $S_{t,s}^{(\mathbf{x})}(\theta)$ wrt $A_{i,j}$ (`\label{eq:J derivative A3}`). -/
theorem fderiv_stateCovBlock_matA (θ : ParamSpace nx nu ny) (i j : nx) (t s : ℕ) :
    DifferentiableAt ℝ (fun A ↦ stateCovBlock (θ.withMatA A) t s) θ.matA ∧
      fderiv ℝ (fun A ↦ stateCovBlock (θ.withMatA A) t s) θ.matA (Matrix.single i j 1) =
        (θ.matA ^ t) * θ.covX0 * (powDerivMat θ.matA i j s)ᵀ +
          powDerivMat θ.matA i j t * θ.covX0 * (θ.matA ^ s)ᵀ + ∑ k ∈ Finset.range (min s t),
            ((θ.matA ^ (t - 1 - k)) * θ.covW * (powDerivMat θ.matA i j (s - 1 - k))ᵀ +
              powDerivMat θ.matA i j (t - 1 - k) * θ.covW * (θ.matA ^ (s - 1 - k))ᵀ) ∧
      fderiv ℝ (fun A ↦ stateCovBlock (θ.withMatA A) t s) θ.matA (Matrix.single i j 1) =
        stateCovBlockDerivA θ i j t s := by
  have hfn : (fun A ↦ stateCovBlock (θ.withMatA A) t s) = fun A : Matrix nx nx ℝ ↦
      (A ^ t) * θ.covX0 * (A ^ s)ᵀ +
        ∑ k ∈ Finset.range (min s t), (A ^ (t - 1 - k)) * θ.covW * (A ^ (s - 1 - k))ᵀ := rfl
  rw [hfn]; obtain ⟨hd0, heq0⟩ := fderiv_pow_mul_const_mul_pow_transpose θ.matA θ.covX0 i j t s
  have hdk (k : ℕ) := fderiv_pow_mul_const_mul_pow_transpose θ.matA θ.covW i j (t - 1 - k)
    (s - 1 - k)
  have hdsum := DifferentiableAt.fun_sum (u := Finset.range (min s t)) fun k _ ↦ (hdk k).1
  have hunif : fderiv ℝ (fun A : Matrix nx nx ℝ ↦ (A ^ t) * θ.covX0 * (A ^ s)ᵀ +
      ∑ k ∈ Finset.range (min s t), (A ^ (t - 1 - k)) * θ.covW * (A ^ (s - 1 - k))ᵀ) θ.matA
      (Matrix.single i j 1) = (θ.matA ^ t) * θ.covX0 * (powDerivMat θ.matA i j s)ᵀ +
        powDerivMat θ.matA i j t * θ.covX0 * (θ.matA ^ s)ᵀ + ∑ k ∈ Finset.range (min s t),
          ((θ.matA ^ (t - 1 - k)) * θ.covW * (powDerivMat θ.matA i j (s - 1 - k))ᵀ +
            powDerivMat θ.matA i j (t - 1 - k) * θ.covW * (θ.matA ^ (s - 1 - k))ᵀ) :=
    (fderiv_add_apply hd0 hdsum _).trans (congrArg₂ (· + ·) heq0
      ((fderiv_sum_apply (Finset.range (min s t)) (fun k _ ↦ (hdk k).1) _).trans
        (Finset.sum_congr rfl fun k _ ↦ (hdk k).2)))
  refine ⟨hd0.fun_add hdsum, hunif, hunif.trans ?_⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · rcases eq_or_ne s 0 with rfl | hs0 <;>
      [simp; (rw [stateCovBlockDerivA_zero_pos θ i j (by omega)]; simp)]
  · rcases eq_or_ne s 0 with rfl | hs0
    · rw [stateCovBlockDerivA_pos_zero θ i j (by omega)]; simp
    · rcases eq_or_ne t 1 with rfl | ht1
      · rcases eq_or_ne s 1 with rfl | hs1
        · rw [stateCovBlockDerivA_one_one]; simp
        · rw [stateCovBlockDerivA_one_of_two_le θ i j (by omega),
            Nat.min_eq_right (by omega : 1 ≤ s)]; simp
      · rcases eq_or_ne s 1 with rfl | hs1
        · rw [stateCovBlockDerivA_of_two_le_one θ i j (by omega),
            Nat.min_eq_left (by omega : 1 ≤ t)]; simp
        · rw [stateCovBlockDerivA_of_two_le θ i j (by omega) (by omega)]
/-- Unconstrained-covariance state trajectory block $S_{t,s}^{(\mathbf{x})}(A, S_{x_0}, S_w)$. -/
def stateCovBlockRaw (A Sx0 Sw : Matrix nx nx ℝ) (t s : ℕ) : Matrix nx nx ℝ :=
  (A ^ t) * Sx0 * (A ^ s)ᵀ +
    ∑ k ∈ Finset.range (min s t), (A ^ (t - 1 - k)) * Sw * (A ^ (s - 1 - k))ᵀ
@[grind =] theorem stateCovBlock_eq_raw (θ : ParamSpace nx nu ny) (t s : ℕ) :
    stateCovBlock θ t s = stateCovBlockRaw θ.matA θ.covX0 θ.covW t s := rfl
private lemma fderiv_const_mul_id_mul_transpose (L S₀ R : Matrix nx nx ℝ) (i j : nx) :
    DifferentiableAt ℝ (fun S : Matrix nx nx ℝ ↦ L * S * Rᵀ) S₀ ∧
      fderiv ℝ (fun S : Matrix nx nx ℝ ↦ L * S * Rᵀ) S₀ (Matrix.single i j 1) =
        Matrix.vecMulVec (L.col i) (R.col j) := by
  obtain ⟨hd1, heq1⟩ := fderiv_matMul (differentiableAt_const L) (differentiableAt_fun_id (x := S₀))
  obtain ⟨hd2, heq2⟩ := fderiv_matMul hd1 (differentiableAt_const Rᵀ)
  have h1 : fderiv ℝ (fun S ↦ L * S) S₀ (Matrix.single i j 1) = L * Matrix.single i j 1 :=
    (heq1 _).trans (by
      rw [fderiv_mat_const, Matrix.zero_mul, zero_add]; exact congrArg (L * ·) (fderiv_id_eq S₀ _))
  refine ⟨hd2, (heq2 _).trans ?_⟩
  rw [fderiv_mat_const, Matrix.mul_zero, add_zero]; refine (congrArg (· * Rᵀ) h1).trans ?_
  ext r c; simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.transpose_apply,
    Matrix.vecMulVec_apply, Matrix.col_apply]
  rw [Finset.sum_eq_single j] <;> [skip; (intro b _ hb; simp [hb.symm]); simp]
  rw [Finset.sum_eq_single i] <;> [simp; (intro a _ ha; simp [ha.symm]); simp]
/-- Sensitivity of $S_{t,s}^{(\mathbf{x})}$ wrt $(S_w)_{i,j}$ (`\label{eq:J derivative Sw}`). -/
theorem fderiv_stateCovBlockRaw_covW (θ : ParamSpace nx nu ny) (i j : nx) (t s : ℕ) :
    DifferentiableAt ℝ (fun Sw ↦ stateCovBlockRaw θ.matA θ.covX0 Sw t s) θ.covW ∧
      fderiv ℝ (fun Sw ↦ stateCovBlockRaw θ.matA θ.covX0 Sw t s) θ.covW (Matrix.single i j 1) =
        ∑ τ ∈ Finset.range (min s t),
          Matrix.vecMulVec ((θ.matA ^ (t - 1 - τ)).col i) ((θ.matA ^ (s - 1 - τ)).col j) := by
  have hdτ (τ : ℕ) := fderiv_const_mul_id_mul_transpose (θ.matA ^ (t - 1 - τ)) θ.covW
    (θ.matA ^ (s - 1 - τ)) i j
  have hdsum := DifferentiableAt.fun_sum (u := Finset.range (min s t)) fun τ _ ↦ (hdτ τ).1
  unfold stateCovBlockRaw; refine ⟨(differentiableAt_const _).fun_add hdsum,
    (fderiv_add_apply (differentiableAt_const _) hdsum _).trans ?_⟩
  exact (congrArg₂ (· + ·) (fderiv_mat_const _ _ _)
    ((fderiv_sum_apply (Finset.range (min s t)) (fun τ _ ↦ (hdτ τ).1) _).trans
      (Finset.sum_congr rfl fun τ _ ↦ (hdτ τ).2))).trans (zero_add _)
/-- Sensitivity of $S_{t,s}^{(\mathbf{x})}$ wrt $S_{x_0}$ (`\label{eq:J derivative Sx0}`). -/
theorem fderiv_stateCovBlockRaw_covX0 (θ : ParamSpace nx nu ny) (i j : nx) (t s : ℕ) :
    DifferentiableAt ℝ (fun Sx0 ↦ stateCovBlockRaw θ.matA Sx0 θ.covW t s) θ.covX0 ∧
      fderiv ℝ (fun Sx0 ↦ stateCovBlockRaw θ.matA Sx0 θ.covW t s) θ.covX0 (Matrix.single i j 1) =
        Matrix.vecMulVec ((θ.matA ^ t).col i) ((θ.matA ^ s).col j) := by
  obtain ⟨hd, heq⟩ := fderiv_const_mul_id_mul_transpose (θ.matA ^ t) θ.covX0 (θ.matA ^ s) i j
  unfold stateCovBlockRaw; exact ⟨hd.fun_add (differentiableAt_const _),
    (fderiv_add_apply hd (differentiableAt_const _) _).trans
      ((congrArg₂ (· + ·) heq (fderiv_mat_const _ _ _)).trans (add_zero _))⟩
end CovSensitivities
/-- Discrepancy witness on `FeasibleParams (Fin 1) (Fin 1) (Fin 1)` (`nD = 3`) showing that
`paperPowDerivMat` (`sec_04_ML.tex:640`) disagrees with $\partial(A^2)/\partial A_{0,0}$ and with
the true sensitivities in `\label{eq:J derivative A2}` and `\label{eq:J derivative A3}`. -/
theorem paperPowDerivMat_discrepancy :
    ∃ (θ : ParamSpace (Fin 1) (Fin 1) (Fin 1)) (u : Fin 3 → Fin 1 → ℝ),
      θ ∈ FeasibleParams (Fin 1) (Fin 1) (Fin 1) ∧
      paperPowDerivMat θ.matA 0 0 2 ≠
        fderiv ℝ (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M ^ 2) θ.matA (Matrix.single 0 0 1) ∧
      (paperPowDerivMat θ.matA 0 0 2 *ᵥ θ.meanX0 +
          ∑ k ∈ Finset.univ.filter (fun k : Fin 3 ↦ k.1 < 1),
            paperPowDerivMat θ.matA 0 0 (1 - k.1) *ᵥ (θ.matB *ᵥ u k)) ≠
        fderiv ℝ (fun A ↦ finStateMeanAt (θ.withMatA A) u 2) θ.matA (Matrix.single 0 0 1) ∧
      ((θ.matA ^ 2) * θ.covX0 * (paperPowDerivMat θ.matA 0 0 2)ᵀ +
          paperPowDerivMat θ.matA 0 0 2 * θ.covX0 * (θ.matA ^ 2)ᵀ + ∑ k ∈ Finset.range (min 2 2),
            ((θ.matA ^ (1 - k)) * θ.covW * (paperPowDerivMat θ.matA 0 0 (1 - k))ᵀ +
              paperPowDerivMat θ.matA 0 0 (1 - k) * θ.covW * (θ.matA ^ (1 - k))ᵀ)) ≠
        fderiv ℝ (fun A ↦ stateCovBlock (θ.withMatA A) 2 2) θ.matA (Matrix.single 0 0 1) := by
  let θ : ParamSpace (Fin 1) (Fin 1) (Fin 1) := ParamSpace.mk' ((3 : ℝ) • 1) 1 1 0 0 (fun _ ↦ 1)
    ⟨1, selfAdjoint_one_fin 1⟩ ⟨1, selfAdjoint_one_fin 1⟩ ⟨1, selfAdjoint_one_fin 1⟩
  let u : Fin 3 → Fin 1 → ℝ := fun _ _ ↦ 1
  have hθ : θ ∈ FeasibleParams (Fin 1) (Fin 1) (Fin 1) := ⟨by simpa [θ] using Matrix.PosDef.one,
    by simpa [θ] using Matrix.PosDef.one, by simpa [θ] using Matrix.PosDef.one⟩
  refine ⟨θ, u, hθ, ?_, ?_, ?_⟩
  · rw [(fderiv_matrix_pow_single θ.matA 0 0 2).2]; intro hEq
    have h00 := congrFun (congrFun hEq 0) 0
    simp [paperPowDerivMat, powDerivMat, Finset.sum_range_succ, θ] at h00
  · rw [(fderiv_finStateMeanAt_matA θ u 0 0 2).2.2,
      finStateMeanDerivA_of_two_le θ u 0 0 (by omega : 2 ≤ 2)]
    intro hEq; have h0 := congrFun hEq 0
    have hfilt : Finset.univ.filter (fun k : Fin 3 ↦ k.1 < 1) = {0} := by decide
    simp only [Nat.reduceSub, hfilt, Finset.sum_singleton] at h0
    simp [paperPowDerivMat, powDerivMat, Finset.sum_range_succ, Matrix.mulVec, dotProduct, θ, u]
      at h0
  · rw [(fderiv_stateCovBlock_matA θ 0 0 2 2).2.1]; intro hEq
    have h00 := congrFun (congrFun hEq 0) 0
    simp [paperPowDerivMat, powDerivMat, Finset.sum_range_succ, pow_two, θ] at h00; norm_num at h00
end TrajectorySensitivities
/-! ### 4. Parameter-Level Chain Rule Derivatives (Section 4.2, Eqs. 36–44) -/
section ParameterDerivatives
/-- Unconstrained stacked $n_D$-step state mean $\mu^{(\mathbf{x})}(A, B, \mu_{x_0})$. -/
def trajMeanXRaw {nx nu : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] {nD : ℕ}
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (mux0 : nx → ℝ) (u : Fin nD → nu → ℝ) :
    Fin nD × nx → ℝ := stackVec fun t ↦ (A ^ t.1) *ᵥ mux0 +
  ∑ k ∈ Finset.univ.filter (fun k : Fin nD ↦ k.1 < t.1), (A ^ (t.1 - 1 - k.1)) *ᵥ (B *ᵥ u k)
/-- Unconstrained stacked $n_D$-step state covariance $S^{(\mathbf{x})}(A, S_{x_0}, S_w)$. -/
def trajCovXRaw {nx : Type*} [Fintype nx] [DecidableEq nx] (A Sx0 Sw : Matrix nx nx ℝ) (nD : ℕ) :
    Matrix (Fin nD × nx) (Fin nD × nx) ℝ :=
  Matrix.of fun p q ↦ stateCovBlockRaw A Sx0 Sw p.1.1 q.1.1 p.2 q.2
/-- Unconstrained block-diagonal observation operator $\Xi(C_0, C)$. -/
def obsBlockDiagRaw {nx nu ny : Type*} [Fintype nu] {nD : ℕ} (C0 : Matrix ny nx ℝ)
    (C : nu → Matrix ny nx ℝ) (u : Fin nD → nu → ℝ) : Matrix (Fin nD × ny) (Fin nD × nx) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then obsMatrix C0 C (u p.1) p.2 q.2 else 0
section RawCostDefs
variable {nx nu ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny] [DecidableEq ny]
  {nD : ℕ}
/-- Maximum likelihood cost function $J$ parameterized over unconstrained covariance matrices. -/
def mlCostRaw (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) (A : Matrix nx nx ℝ)
    (B : Matrix nx nu ℝ) (C0 : Matrix ny nx ℝ) (C : nu → Matrix ny nx ℝ) (D : Matrix ny nu ℝ)
    (mux0 : nx → ℝ) (Sx0 Sw : Matrix nx nx ℝ) (Sv : Matrix ny ny ℝ) : ℝ :=
  mlBlockCost (stackVec u) (stackVec y) (trajMeanXRaw A B mux0 u) (trajCovXRaw A Sx0 Sw nD)
    (obsBlockDiagRaw C0 C u) ((1 : Matrix (Fin nD) (Fin nD) ℝ) ⊗ₖ D)
    ((1 : Matrix (Fin nD) (Fin nD) ℝ) ⊗ₖ Sv)
/-- Agreement between `mlCost u y θ` and `mlCostRaw` on the components of `θ`. -/
theorem mlCost_eq_mlCostRaw (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ)
    (θ : ParamSpace nx nu ny) : mlCost u y θ = mlCostRaw u y θ.matA θ.matB θ.matC0 θ.matC θ.matD
      θ.meanX0 θ.covX0 θ.covW θ.covV := by rw [mlCost_eq_mlBlockCost]; rfl
/-- Block gradient $\partial J / \partial \mu^{(\mathbf{x})}$ evaluated at `θ`. -/
def mlBlockGradMux (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) (θ : ParamSpace nx nu ny) :
    Fin nD × nx → ℝ := vecGrad (fun m ↦ mlBlockCost (stackVec u) (stackVec y) m (trajCovX θ nD)
  (obsBlockDiag θ u) (feedthroughBlockDiag θ nD) (trajCovY θ nD)) (trajMeanX θ u)
/-- Block matrix derivative $\partial J / \partial S^{(\mathbf{x})}$ evaluated at `θ`. -/
def mlBlockDerivSx (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) (θ : ParamSpace nx nu ny) :
    Matrix (Fin nD × nx) (Fin nD × nx) ℝ := matDeriv (fun S ↦ mlBlockCost (stackVec u) (stackVec y)
  (trajMeanX θ u) S (obsBlockDiag θ u) (feedthroughBlockDiag θ nD) (trajCovY θ nD)) (trajCovX θ nD)
/-- Block matrix derivative $\partial J / \partial \Xi$ evaluated at `θ`. -/
def mlBlockDerivXi (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) (θ : ParamSpace nx nu ny) :
    Matrix (Fin nD × ny) (Fin nD × nx) ℝ := matDeriv (fun X ↦ mlBlockCost (stackVec u) (stackVec y)
  (trajMeanX θ u) (trajCovX θ nD) X (feedthroughBlockDiag θ nD) (trajCovY θ nD)) (obsBlockDiag θ u)
/-- Block matrix derivative $\partial J / \partial \mathbf{D}$ evaluated at `θ`. -/
def mlBlockDerivD [DecidableEq nu] (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ)
    (θ : ParamSpace nx nu ny) : Matrix (Fin nD × ny) (Fin nD × nu) ℝ :=
  matDeriv (fun D ↦ mlBlockCost (stackVec u) (stackVec y) (trajMeanX θ u) (trajCovX θ nD)
    (obsBlockDiag θ u) D (trajCovY θ nD)) (feedthroughBlockDiag θ nD)
/-- Block matrix derivative $\partial J / \partial S^{(\mathbf{y})}$ evaluated at `θ`. -/
def mlBlockDerivSy (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) (θ : ParamSpace nx nu ny) :
    Matrix (Fin nD × ny) (Fin nD × ny) ℝ := matDeriv (fun S ↦ mlBlockCost (stackVec u) (stackVec y)
  (trajMeanX θ u) (trajCovX θ nD) (obsBlockDiag θ u) (feedthroughBlockDiag θ nD) S) (trajCovY θ nD)
end RawCostDefs
private lemma differentiableAt_trajMeanXRaw {E nx nu : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype nx] [DecidableEq nx] [Fintype nu] {nD : ℕ} {A : E → Matrix nx nx ℝ}
    {B : E → Matrix nx nu ℝ} {mux0 : E → (nx → ℝ)} {x : E} (hA : DifferentiableAt ℝ A x)
    (hB : DifferentiableAt ℝ B x) (hm : DifferentiableAt ℝ mux0 x) (u : Fin nD → nu → ℝ) :
    DifferentiableAt ℝ (fun e ↦ trajMeanXRaw (A e) (B e) (mux0 e) u) x :=
  differentiableAt_pi.mpr fun ⟨t, m⟩ ↦ differentiableAt_pi.mp
    ((fderiv_mulVec (fderiv_matPow hA t.1).1 hm).1.fun_add
      (DifferentiableAt.fun_sum (u := Finset.univ.filter (fun k : Fin nD ↦ k.1 < t.1)) fun k _ ↦
        (fderiv_mulVec (fderiv_matPow hA (t.1 - 1 - k.1)).1
          (fderiv_mulVec hB (differentiableAt_const (u k))).1).1)) m
private lemma differentiableAt_trajCovXRaw {E nx : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype nx] [DecidableEq nx] {A Sx0 Sw : E → Matrix nx nx ℝ} {x : E}
    (hA : DifferentiableAt ℝ A x) (hSx0 : DifferentiableAt ℝ Sx0 x) (hSw : DifferentiableAt ℝ Sw x)
    (nD : ℕ) : DifferentiableAt ℝ (fun e ↦ trajCovXRaw (A e) (Sx0 e) (Sw e) nD) x :=
  differentiableAt_matrix fun p q ↦ differentiableAt_matEntry
    ((fderiv_matMul (fderiv_matMul (fderiv_matPow hA p.1.1).1 hSx0).1
        (fderiv_transpose (fderiv_matPow hA q.1.1).1).1).1.fun_add
      (DifferentiableAt.fun_sum (u := Finset.range (min q.1.1 p.1.1)) fun k _ ↦
        (fderiv_matMul (fderiv_matMul (fderiv_matPow hA (p.1.1 - 1 - k)).1 hSw).1
          (fderiv_transpose (fderiv_matPow hA (q.1.1 - 1 - k)).1).1).1)) p.2 q.2
private lemma differentiableAt_obsBlockDiagRaw {E nx nu ny : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite nx] [Fintype nu] [Finite ny] {nD : ℕ} {C0 : E → Matrix ny nx ℝ}
    {C : E → nu → Matrix ny nx ℝ} {x : E} (hC0 : DifferentiableAt ℝ C0 x)
    (hC : DifferentiableAt ℝ C x) (u : Fin nD → nu → ℝ) :
    DifferentiableAt ℝ (fun e ↦ obsBlockDiagRaw (C0 e) (C e) u) x := by
  cases nonempty_fintype nx; cases nonempty_fintype ny; refine differentiableAt_matrix fun p q ↦ ?_
  simp only [obsBlockDiagRaw, Matrix.of_apply, obsMatrix_def]; split_ifs
  · simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact (differentiableAt_matEntry hC0 p.2 q.2).fun_add (DifferentiableAt.fun_sum fun i _ ↦
      (differentiableAt_const (u p.1 i)).fun_mul
        (differentiableAt_matEntry (differentiableAt_pi.mp hC i) p.2 q.2))
  · exact differentiableAt_const 0
private lemma fderiv_kronecker_const_left {E α β γ δ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite α] [Finite β] [Finite γ] [Finite δ] (M₀ : Matrix α β ℝ)
    {G : E → Matrix γ δ ℝ} {x : E} (hG : DifferentiableAt ℝ G x) :
    DifferentiableAt ℝ (fun e ↦ M₀ ⊗ₖ G e) x ∧
      ∀ dx, fderiv ℝ (fun e ↦ M₀ ⊗ₖ G e) x dx = M₀ ⊗ₖ fderiv ℝ G x dx := by
  have hd : DifferentiableAt ℝ (fun e ↦ M₀ ⊗ₖ G e) x := differentiableAt_matrix fun ⟨t, l⟩ ⟨s, m⟩ ↦
    by simp only [Matrix.kroneckerMap_apply]
       exact (differentiableAt_const (M₀ t s)).fun_mul (differentiableAt_matEntry hG l m)
  refine ⟨hd, fun dx ↦ ?_⟩; ext ⟨t, l⟩ ⟨s, m⟩
  refine (fderiv_matEntry hd dx (t, l) (s, m)).trans ?_; simp only [Matrix.kroneckerMap_apply]
  rw [fderiv_const_mul (differentiableAt_matEntry hG l m), smul_apply, smul_eq_mul,
    ← fderiv_matEntry hG dx l m]
private def selfAdjointValCLM (M : Type*) [SeminormedAddCommGroup M] [StarAddMonoid M]
    [NormedSpace ℝ M] [StarModule ℝ M] : selfAdjoint M →L[ℝ] M :=
  { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    cont := continuous_subtype_val }
private lemma fderiv_comp_selfAdjoint {M F : Type*} [NormedAddCommGroup M] [StarAddMonoid M]
    [NormedSpace ℝ M] [StarModule ℝ M] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : M → F}
    {S : selfAdjoint M} (hg : DifferentiableAt ℝ g S.1) (H : selfAdjoint M) :
    fderiv ℝ (fun e : selfAdjoint M ↦ g e.1) S H = fderiv ℝ g S.1 H.1 :=
  DFunLike.congr_fun (hg.hasFDerivAt.comp S (selfAdjointValCLM M).hasFDerivAt).fderiv H
private abbrev DiffAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) : Prop := DifferentiableAt ℝ f x
private lemma diffAt_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {c : F} {x : E} :
    DifferentiableAt ℝ (fun _ : E ↦ c) x := differentiableAt_const c
/-- Master chain-rule Fréchet derivative for `mlCostRaw` with default-constant parameters. -/
private lemma fderiv_mlCostRaw_comp {E nx nu ny : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny] [DecidableEq ny] {nD : ℕ}
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) (θ : ParamSpace nx nu ny)
    (hθ : θ ∈ FeasibleParams nx nu ny) (x : E)
    (A : E → Matrix nx nx ℝ := fun _ ↦ θ.matA) (B : E → Matrix nx nu ℝ := fun _ ↦ θ.matB)
    (C0 : E → Matrix ny nx ℝ := fun _ ↦ θ.matC0) (C : E → nu → Matrix ny nx ℝ := fun _ ↦ θ.matC)
    (D : E → Matrix ny nu ℝ := fun _ ↦ θ.matD) (mux0 : E → (nx → ℝ) := fun _ ↦ θ.meanX0)
    (Sx0 : E → Matrix nx nx ℝ := fun _ ↦ θ.covX0) (Sw : E → Matrix nx nx ℝ := fun _ ↦ θ.covW)
    (Sv : E → Matrix ny ny ℝ := fun _ ↦ θ.covV)
    (hA : DiffAt A x := by exact diffAt_const) (hB : DiffAt B x := by exact diffAt_const)
    (hC0 : DiffAt C0 x := by exact diffAt_const) (hC : DiffAt C x := by exact diffAt_const)
    (hD : DiffAt D x := by exact diffAt_const) (hm : DiffAt mux0 x := by exact diffAt_const)
    (hSx0 : DiffAt Sx0 x := by exact diffAt_const) (hSw : DiffAt Sw x := by exact diffAt_const)
    (hSv : DiffAt Sv x := by exact diffAt_const)
    (heqA : A x = θ.matA := by rfl) (heqB : B x = θ.matB := by rfl)
    (heqC0 : C0 x = θ.matC0 := by rfl) (heqC : C x = θ.matC := by rfl)
    (heqD : D x = θ.matD := by rfl) (heqm : mux0 x = θ.meanX0 := by rfl)
    (heqSx0 : Sx0 x = θ.covX0 := by rfl) (heqSw : Sw x = θ.covW := by rfl)
    (heqSv : Sv x = θ.covV := by rfl) :
    let r := feedthroughBlockDiag θ nD *ᵥ stackVec u - stackVec y +
      obsBlockDiag θ u *ᵥ trajMeanX θ u
    let GD := 2 • ((trajCovY θ nD + obsBlockDiag θ u * trajCovX θ nD * (obsBlockDiag θ u)ᵀ)⁻¹ *
      Matrix.vecMulVec r (stackVec u))
    DifferentiableAt ℝ (fun e ↦ mlCostRaw u y (A e) (B e) (C0 e) (C e) (D e) (mux0 e)
      (Sx0 e) (Sw e) (Sv e)) x ∧ ∀ dx, fderiv ℝ (fun e ↦ mlCostRaw u y (A e) (B e) (C0 e) (C e)
        (D e) (mux0 e) (Sx0 e) (Sw e) (Sv e)) x dx =
      mlBlockGradMux u y θ ⬝ᵥ fderiv ℝ (fun e ↦ trajMeanXRaw (A e) (B e) (mux0 e) u) x dx +
        ((mlBlockDerivSx u y θ)ᵀ *
          fderiv ℝ (fun e ↦ trajCovXRaw (A e) (Sx0 e) (Sw e) nD) x dx).trace +
        ((mlBlockDerivXi u y θ)ᵀ * fderiv ℝ (fun e ↦ obsBlockDiagRaw (C0 e) (C e) u) x dx).trace +
        (GDᵀ * ((1 : Matrix (Fin nD) (Fin nD) ℝ) ⊗ₖ fderiv ℝ D x dx)).trace +
        ((mlBlockDerivSy u y θ)ᵀ *
          ((1 : Matrix (Fin nD) (Fin nD) ℝ) ⊗ₖ fderiv ℝ Sv x dx)).trace := by
  intro r GD
  have hSx_eq : trajCovXRaw (A x) (Sx0 x) (Sw x) nD = trajCovX θ nD := by
    rw [heqA, heqSx0, heqSw]; rfl
  have hSy_eq : ((1 : Matrix (Fin nD) (Fin nD) ℝ) ⊗ₖ Sv x) = trajCovY θ nD := by rw [heqSv]; rfl
  have hmux_eq : trajMeanXRaw (A x) (B x) (mux0 x) u = trajMeanX θ u := by
    rw [heqA, heqB, heqm]; rfl
  have hXi_eq : obsBlockDiagRaw (C0 x) (C x) u = obsBlockDiag θ u := by rw [heqC0, heqC]; rfl
  have hD_eq : ((1 : Matrix (Fin nD) (Fin nD) ℝ) ⊗ₖ D x) = feedthroughBlockDiag θ nD := by
    rw [heqD]; rfl
  obtain ⟨hdD_k, heqD_k⟩ := fderiv_kronecker_const_left (1 : Matrix (Fin nD) (Fin nD) ℝ) hD
  obtain ⟨hdSv_k, heqSv_k⟩ := fderiv_kronecker_const_left (1 : Matrix (Fin nD) (Fin nD) ℝ) hSv
  obtain ⟨hd, heq⟩ := fderiv_mlBlockCost_comp (stackVec u) (stackVec y)
    (differentiableAt_trajMeanXRaw hA hB hm u) (differentiableAt_trajCovXRaw hA hSx0 hSw nD)
    (differentiableAt_obsBlockDiagRaw hC0 hC u) hdD_k hdSv_k
    (hSx_eq ▸ trajCovX_posDef hθ nD) (hSy_eq ▸ trajCovY_posDef hθ nD)
  refine ⟨hd, fun dx ↦ (heq dx).trans ?_⟩
  rw [heqD_k, heqSv_k, hmux_eq, hSx_eq, hXi_eq, hD_eq, hSy_eq]
  have hSx_pd := trajCovX_posDef hθ nD; have hSy_pd := trajCovY_posDef hθ nD
  rw [← (vecGrad_mlBlockCost_mux _ _ _ _ _ _ _ hSx_pd hSy_pd).2,
    ← (matDeriv_mlBlockCost_Sx _ _ _ _ _ _ _ hSx_pd hSy_pd).2,
    ← (matDeriv_mlBlockCost_Xi _ _ _ _ _ _ _ hSx_pd hSy_pd).2,
    ← (matDeriv_mlBlockCost_Sy _ _ _ _ _ _ _ hSx_pd hSy_pd).2]; rfl
/-- Differentiability of `mlCost u y` at every feasible parameter `θ ∈ FeasibleParams nx nu ny`. -/
theorem differentiableAt_mlCost {nx nu ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]
    [Fintype ny] [DecidableEq ny] {nD : ℕ} (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ)
    {θ : ParamSpace nx nu ny} (hθ : θ ∈ FeasibleParams nx nu ny) :
    DifferentiableAt ℝ (mlCost u y) θ := by
  refine (congrArg (fun f ↦ DifferentiableAt ℝ f θ) (funext (mlCost_eq_mlCostRaw u y))).mpr ?_
  have hd2 : DifferentiableAt ℝ Prod.snd θ := differentiableAt_snd
  have hd3 := differentiableAt_snd.comp θ hd2; have hd4 := differentiableAt_snd.comp θ hd3
  have hd5 := differentiableAt_snd.comp θ hd4; have hd6 := differentiableAt_snd.comp θ hd5
  have hd7 := differentiableAt_snd.comp θ hd6; have hd8 := differentiableAt_snd.comp θ hd7
  exact (fderiv_mlCostRaw_comp u y θ hθ θ ParamSpace.matA ParamSpace.matB ParamSpace.matC0
    ParamSpace.matC ParamSpace.matD ParamSpace.meanX0 ParamSpace.covX0 ParamSpace.covW
    ParamSpace.covV differentiableAt_fst (differentiableAt_fst.comp θ hd2)
    (differentiableAt_fst.comp θ hd3) (differentiableAt_fst.comp θ hd4)
    (differentiableAt_fst.comp θ hd5) (differentiableAt_fst.comp θ hd6)
    ((selfAdjointValCLM (Matrix nx nx ℝ)).differentiableAt.comp θ (differentiableAt_fst.comp θ hd7))
    ((selfAdjointValCLM (Matrix nx nx ℝ)).differentiableAt.comp θ (differentiableAt_fst.comp θ hd8))
    ((selfAdjointValCLM (Matrix ny ny ℝ)).differentiableAt.comp θ
      (differentiableAt_snd.comp θ hd8))).1
private lemma trace_transpose_mul_diag_kronecker_single {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {nD : ℕ} (W : Matrix (Fin nD × α) (Fin nD × β) ℝ) (d : Fin nD → ℝ)
    (l : α) (j : β) : (Wᵀ * (Matrix.diagonal d ⊗ₖ Matrix.single l j (1 : ℝ))).trace =
      ∑ t : Fin nD, d t * W (t, l) (t, j) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.single_apply]
  rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_eq_single j] <;> [skip; (intro c _ hc; simp [hc.symm]); simp]
  rw [Finset.sum_eq_single (t, l)]
  · simp [mul_comm]
  · rintro ⟨s, r⟩ _ hsr; by_cases hst : s = t
    · subst hst; have hrl : r ≠ l := fun h ↦ hsr (congrArg _ h); simp [hrl.symm]
    · simp [hst]
  · simp
private lemma trace_transpose_mul_one_kronecker_single {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {nD : ℕ} (W : Matrix (Fin nD × α) (Fin nD × β) ℝ) (l : α) (j : β) :
    (Wᵀ * ((1 : Matrix (Fin nD) (Fin nD) ℝ) ⊗ₖ Matrix.single l j (1 : ℝ))).trace =
      ∑ t : Fin nD, W (t, l) (t, j) := by
  rw [← Matrix.diagonal_one, trace_transpose_mul_diag_kronecker_single]; simp
private lemma trace_kronecker_fderiv_id {α β : Type*} [Fintype α] [Fintype β] {nD : ℕ}
    (W : Matrix (Fin nD × α) (Fin nD × β) ℝ) (M dM : Matrix α β ℝ) :
    (Wᵀ * ((1 : Matrix (Fin nD) (Fin nD) ℝ) ⊗ₖ fderiv ℝ (fun X ↦ X) M dM)).trace =
      (Wᵀ * ((1 : Matrix (Fin nD) (Fin nD) ℝ) ⊗ₖ dM)).trace :=
  congrArg (fun Z ↦ (Wᵀ * ((1 : Matrix (Fin nD) (Fin nD) ℝ) ⊗ₖ Z)).trace) (fderiv_id_eq M dM)
private lemma kronecker_zero_right {α β γ δ : Type*} (A : Matrix α β ℝ) :
    (A ⊗ₖ (0 : Matrix γ δ ℝ)) = 0 := Matrix.kroneckerMap_zero_right _ mul_zero A
section ChainRuleFormulas
variable {nx nu ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny] [DecidableEq ny]
  {nD : ℕ} (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) {θ : ParamSpace nx nu ny}
/-- Chain-rule derivative $\partial J / \partial A_{i,j}$ (`\label{eq:J derivative A1}`). -/
theorem fderiv_mlCost_matA (hθ : θ ∈ FeasibleParams nx nu ny) (i j : nx) :
    fderiv ℝ (fun A ↦ mlCost u y (θ.withMatA A)) θ.matA (Matrix.single i j 1) =
      mlBlockGradMux u y θ ⬝ᵥ
        fderiv ℝ (fun A ↦ trajMeanX (θ.withMatA A) u) θ.matA (Matrix.single i j 1) +
      ((mlBlockDerivSx u y θ)ᵀ *
        fderiv ℝ (fun A ↦ trajCovX (θ.withMatA A) nD) θ.matA (Matrix.single i j 1)).trace := by
  simp_rw [mlCost_eq_mlCostRaw]
  exact ((fderiv_mlCostRaw_comp u y θ hθ θ.matA (A := fun A ↦ A)
    (hA := differentiableAt_fun_id)).2 (Matrix.single i j 1)).trans
      (by simp [Matrix.kroneckerMap_zero_right]; rfl)
/-- Chain-rule derivative $\partial J / \partial B_{i,k}$ (`sec_04_ML.tex:789`). -/
theorem fderiv_mlCost_matB [DecidableEq nu] (hθ : θ ∈ FeasibleParams nx nu ny) (i : nx) (k : nu) :
    fderiv ℝ (fun B ↦ mlCost u y (θ.withMatB B)) θ.matB (Matrix.single i k 1) =
      mlBlockGradMux u y θ ⬝ᵥ
        fderiv ℝ (fun B ↦ trajMeanX (θ.withMatB B) u) θ.matB (Matrix.single i k 1) := by
  simp_rw [mlCost_eq_mlCostRaw]
  exact ((fderiv_mlCostRaw_comp u y θ hθ θ.matB (B := fun B ↦ B)
    (hB := differentiableAt_fun_id)).2 (Matrix.single i k 1)).trans
      (by simp [Matrix.kroneckerMap_zero_right]; rfl)
/-- Chain-rule derivative $\partial J / \partial (C_0)_{l,j}$ (`\label{eq:J derivative C0}`). -/
theorem fderiv_mlCost_matC0 (hθ : θ ∈ FeasibleParams nx nu ny) (l : ny) (j : nx) :
    fderiv ℝ (fun C0 ↦ mlCost u y (θ.withMatC0 C0)) θ.matC0 (Matrix.single l j 1) =
      ((mlBlockDerivXi u y θ)ᵀ * ((1 : Matrix (Fin nD) (Fin nD) ℝ) ⊗ₖ Matrix.single l j 1)).trace ∧
    fderiv ℝ (fun C0 ↦ mlCost u y (θ.withMatC0 C0)) θ.matC0 (Matrix.single l j 1) =
      ∑ t : Fin nD, mlBlockDerivXi u y θ (t, l) (t, j) := by
  have hXi_d : fderiv ℝ (fun C0 ↦ obsBlockDiagRaw C0 θ.matC u) θ.matC0 (Matrix.single l j 1) =
      (1 : Matrix (Fin nD) (Fin nD) ℝ) ⊗ₖ Matrix.single l j 1 := by
    have hd := differentiableAt_obsBlockDiagRaw (x := θ.matC0) differentiableAt_fun_id
      (differentiableAt_const θ.matC) u
    ext ⟨t, r⟩ ⟨s, c⟩; refine (fderiv_matEntry hd (Matrix.single l j 1) (t, r) (s, c)).trans ?_
    simp only [obsBlockDiagRaw, Matrix.of_apply, obsMatrix_def, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    split_ifs with hts
    · simp only [Matrix.add_apply, fderiv_add_const, one_mul]
      exact fderiv_matEntry_id θ.matC0 (Matrix.single l j 1) r c
    · simp
  have h1 : fderiv ℝ (fun C0 ↦ mlCost u y (θ.withMatC0 C0)) θ.matC0 (Matrix.single l j 1) =
      ((mlBlockDerivXi u y θ)ᵀ * ((1 : Matrix (Fin nD) (Fin nD) ℝ) ⊗ₖ Matrix.single l j 1)).trace :=
    by simp_rw [mlCost_eq_mlCostRaw]
       refine ((fderiv_mlCostRaw_comp u y θ hθ θ.matC0 (C0 := fun C0 ↦ C0)
         (hC0 := differentiableAt_fun_id)).2 (Matrix.single l j 1)).trans ?_
       simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, dotProduct_zero,
         kronecker_zero_right, Matrix.mul_zero, Matrix.trace_zero, zero_add, add_zero]
       exact congrArg (fun M ↦ ((mlBlockDerivXi u y θ)ᵀ * M).trace) hXi_d
  exact ⟨h1, h1.trans (trace_transpose_mul_one_kronecker_single _ l j)⟩
/-- Repaired derivative $\partial J / \partial (C_k)_{l,j}$ (`\label{eq:J derivative Ci}`). -/
theorem fderiv_mlCost_matC [DecidableEq nu] (hθ : θ ∈ FeasibleParams nx nu ny) (k : nu) (l : ny)
    (j : nx) : fderiv ℝ (fun Ck ↦ mlCost u y (θ.withMatCAt k Ck)) (θ.matC k) (Matrix.single l j 1) =
      ((mlBlockDerivXi u y θ)ᵀ *
        (Matrix.diagonal (fun t : Fin nD ↦ u t k) ⊗ₖ Matrix.single l j 1)).trace ∧
    fderiv ℝ (fun Ck ↦ mlCost u y (θ.withMatCAt k Ck)) (θ.matC k) (Matrix.single l j 1) =
      ∑ t : Fin nD, u t k * mlBlockDerivXi u y θ (t, l) (t, j) := by
  have hdCupd : DifferentiableAt ℝ (fun Ck ↦ Function.update θ.matC k Ck) (θ.matC k) :=
    differentiableAt_pi.mpr fun m ↦ by
      rcases eq_or_ne m k with rfl | hmk
      · simpa only [Function.update_self] using differentiableAt_fun_id
      · simp [Function.update_of_ne hmk]
  have hXi_d : fderiv ℝ (fun Ck ↦ obsBlockDiagRaw θ.matC0 (Function.update θ.matC k Ck) u)
      (θ.matC k) (Matrix.single l j 1) =
      Matrix.diagonal (fun t : Fin nD ↦ u t k) ⊗ₖ Matrix.single l j 1 := by
    have hd := differentiableAt_obsBlockDiagRaw (x := θ.matC k)
      (differentiableAt_const θ.matC0) hdCupd u
    ext ⟨t, r⟩ ⟨s, c⟩; refine (fderiv_matEntry hd (Matrix.single l j 1) (t, r) (s, c)).trans ?_
    simp only [obsBlockDiagRaw, Matrix.of_apply, obsMatrix_def, Matrix.kroneckerMap_apply,
      Matrix.diagonal_apply]
    split_ifs with hts
    · subst hts
      have hsplit (Ck : Matrix ny nx ℝ) :
          (θ.matC0 + ∑ i : nu, u t i • Function.update θ.matC k Ck i) r c =
          u t k * Ck r c + (θ.matC0 r c + ∑ i ∈ Finset.univ.erase k, u t i * θ.matC i r c) := by
        simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self,
          Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]]
        ring
      simp_rw [hsplit]; rw [fderiv_add_const,
        fderiv_const_mul (differentiableAt_matEntry differentiableAt_fun_id r c), smul_apply,
        smul_eq_mul]
      exact congrArg (u t k * ·) (fderiv_matEntry_id (θ.matC k) (Matrix.single l j 1) r c)
    · simp
  have h1 : fderiv ℝ (fun Ck ↦ mlCost u y (θ.withMatCAt k Ck)) (θ.matC k) (Matrix.single l j 1) =
      ((mlBlockDerivXi u y θ)ᵀ *
        (Matrix.diagonal (fun t : Fin nD ↦ u t k) ⊗ₖ Matrix.single l j 1)).trace := by
    simp_rw [mlCost_eq_mlCostRaw]
    refine ((fderiv_mlCostRaw_comp u y θ hθ (θ.matC k) (C := fun Ck ↦ Function.update θ.matC k Ck)
      (hC := hdCupd) (heqC := Function.update_eq_self k θ.matC)).2 (Matrix.single l j 1)).trans ?_
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, dotProduct_zero, kronecker_zero_right,
      Matrix.mul_zero, Matrix.trace_zero, zero_add, add_zero]
    exact congrArg (fun M ↦ ((mlBlockDerivXi u y θ)ᵀ * M).trace) hXi_d
  exact ⟨h1, h1.trans (trace_transpose_mul_diag_kronecker_single _ _ l j)⟩
/-- Chain-rule derivative $\partial J / \partial D_{l,k}$ (`\label{eq:J derivative D}`). -/
theorem fderiv_mlCost_matD [DecidableEq nu] (hθ : θ ∈ FeasibleParams nx nu ny) (l : ny) (k : nu) :
    fderiv ℝ (fun D ↦ mlCost u y (θ.withMatD D)) θ.matD (Matrix.single l k 1) =
      ((mlBlockDerivD u y θ)ᵀ * ((1 : Matrix (Fin nD) (Fin nD) ℝ) ⊗ₖ Matrix.single l k 1)).trace ∧
    fderiv ℝ (fun D ↦ mlCost u y (θ.withMatD D)) θ.matD (Matrix.single l k 1) =
      ∑ t : Fin nD, mlBlockDerivD u y θ (t, l) (t, k) := by
  have h1 : fderiv ℝ (fun D ↦ mlCost u y (θ.withMatD D)) θ.matD (Matrix.single l k 1) =
      ((mlBlockDerivD u y θ)ᵀ * ((1 : Matrix (Fin nD) (Fin nD) ℝ) ⊗ₖ Matrix.single l k 1)).trace :=
    by simp_rw [mlCost_eq_mlCostRaw]; have hGD : mlBlockDerivD u y θ = _ :=
         (matDeriv_mlBlockCost_D (stackVec u) (stackVec y) (trajMeanX θ u) (trajCovX θ nD)
           (obsBlockDiag θ u) (feedthroughBlockDiag θ nD) (trajCovY θ nD)
           (trajCovX_posDef hθ nD) (trajCovY_posDef hθ nD)).2.1
       refine ((fderiv_mlCostRaw_comp u y θ hθ θ.matD (D := fun D ↦ D)
         (hD := differentiableAt_fun_id)).2 (Matrix.single l k 1)).trans ?_; rw [← hGD]
       simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, dotProduct_zero,
         kronecker_zero_right, Matrix.mul_zero, Matrix.trace_zero, zero_add, add_zero]
       exact trace_kronecker_fderiv_id _ θ.matD (Matrix.single l k 1)
  exact ⟨h1, h1.trans (trace_transpose_mul_one_kronecker_single _ l k)⟩
/-- Chain-rule derivative $\partial J / \partial (S_w)_{i,j}$ (`sec_04_ML.tex:805`). -/
theorem fderiv_mlCostRaw_covW (hθ : θ ∈ FeasibleParams nx nu ny) (i j : nx) :
    fderiv ℝ (fun Sw ↦ mlCostRaw u y θ.matA θ.matB θ.matC0 θ.matC θ.matD θ.meanX0
      θ.covX0 Sw θ.covV) θ.covW (Matrix.single i j 1) =
      ((mlBlockDerivSx u y θ)ᵀ *
        fderiv ℝ (fun Sw ↦ trajCovXRaw θ.matA θ.covX0 Sw nD) θ.covW (Matrix.single i j 1)).trace :=
  ((fderiv_mlCostRaw_comp u y θ hθ θ.covW (Sw := fun Sw ↦ Sw) (hSw := differentiableAt_fun_id)).2
    (Matrix.single i j 1)).trans (by simp [Matrix.kroneckerMap_zero_right]; rfl)
/-- Symmetric directional derivative of `mlCost u y` wrt `symCovW`. -/
theorem fderiv_mlCost_symCovW (hθ : θ ∈ FeasibleParams nx nu ny)
    (H : selfAdjoint (Matrix nx nx ℝ)) : fderiv ℝ (fun Sw ↦ mlCost u y (θ.withSymCovW Sw))
      θ.symCovW H = ((mlBlockDerivSx u y θ)ᵀ *
        fderiv ℝ (fun Sw ↦ trajCovXRaw θ.matA θ.covX0 Sw nD) θ.covW H.1).trace := by
  simp_rw [mlCost_eq_mlCostRaw]; have hd := fderiv_mlCostRaw_comp u y θ hθ θ.covW
    (Sw := fun Sw ↦ Sw) (hSw := differentiableAt_fun_id)
  exact (fderiv_comp_selfAdjoint hd.1 H).trans
    ((hd.2 H.1).trans (by simp [Matrix.kroneckerMap_zero_right]; rfl))
/-- Chain-rule derivative $\partial J / \partial (S_v)_{l,m}$ (`\label{eq:J derivative Sv}`). -/
theorem fderiv_mlCostRaw_covV (hθ : θ ∈ FeasibleParams nx nu ny) (l m : ny) :
    fderiv ℝ (fun Sv ↦ mlCostRaw u y θ.matA θ.matB θ.matC0 θ.matC θ.matD θ.meanX0
      θ.covX0 θ.covW Sv) θ.covV (Matrix.single l m 1) =
      ((mlBlockDerivSy u y θ)ᵀ * ((1 : Matrix (Fin nD) (Fin nD) ℝ) ⊗ₖ Matrix.single l m 1)).trace ∧
    fderiv ℝ (fun Sv ↦ mlCostRaw u y θ.matA θ.matB θ.matC0 θ.matC θ.matD θ.meanX0
      θ.covX0 θ.covW Sv) θ.covV (Matrix.single l m 1) =
      ∑ t : Fin nD, mlBlockDerivSy u y θ (t, l) (t, m) := by
  have h1 : fderiv ℝ (fun Sv ↦ mlCostRaw u y θ.matA θ.matB θ.matC0 θ.matC θ.matD θ.meanX0
      θ.covX0 θ.covW Sv) θ.covV (Matrix.single l m 1) =
      ((mlBlockDerivSy u y θ)ᵀ * ((1 : Matrix (Fin nD) (Fin nD) ℝ) ⊗ₖ Matrix.single l m 1)).trace :=
    ((fderiv_mlCostRaw_comp u y θ hθ θ.covV (Sv := fun Sv ↦ Sv) (hSv := differentiableAt_fun_id)).2
      (Matrix.single l m 1)).trans (by
      simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, dotProduct_zero, kronecker_zero_right,
        Matrix.mul_zero, Matrix.trace_zero, zero_add]
      exact trace_kronecker_fderiv_id _ θ.covV (Matrix.single l m 1))
  exact ⟨h1, h1.trans (trace_transpose_mul_one_kronecker_single _ l m)⟩
/-- Symmetric directional derivative of `mlCost u y` wrt `symCovV`. -/
theorem fderiv_mlCost_symCovV (hθ : θ ∈ FeasibleParams nx nu ny)
    (H : selfAdjoint (Matrix ny ny ℝ)) :
    fderiv ℝ (fun Sv ↦ mlCost u y (θ.withSymCovV Sv)) θ.symCovV H =
      ((mlBlockDerivSy u y θ)ᵀ * ((1 : Matrix (Fin nD) (Fin nD) ℝ) ⊗ₖ H.1)).trace := by
  simp_rw [mlCost_eq_mlCostRaw]; have hd := fderiv_mlCostRaw_comp u y θ hθ θ.covV
    (Sv := fun Sv ↦ Sv) (hSv := differentiableAt_fun_id)
  exact (fderiv_comp_selfAdjoint hd.1 H).trans ((hd.2 H.1).trans (by
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, dotProduct_zero, kronecker_zero_right,
      Matrix.mul_zero, Matrix.trace_zero, zero_add]
    exact trace_kronecker_fderiv_id _ θ.covV H.1))
/-- Chain-rule gradient $\partial J / \partial \mu_{x_0}$ (`\label{eq:J derivative mux0}`). -/
theorem vecGrad_mlCost_meanX0 (hθ : θ ∈ FeasibleParams nx nu ny) :
    vecGrad (fun mux0 ↦ mlCost u y (θ.withMeanX0 mux0)) θ.meanX0 =
      ∑ t : Fin nD, (θ.matA ^ t.1)ᵀ *ᵥ fun i ↦ mlBlockGradMux u y θ (t, i) := by
  refine vecGrad_eq_of_fderiv fun dm ↦ ?_; simp_rw [mlCost_eq_mlCostRaw]
  have hm_d : fderiv ℝ (fun mux0 ↦ trajMeanXRaw θ.matA θ.matB mux0 u) θ.meanX0 dm =
      stackVec fun t ↦ (θ.matA ^ t.1) *ᵥ dm := by
    have hd (p : Fin nD × nx) : DifferentiableAt ℝ
        (fun mux0 : nx → ℝ ↦ trajMeanXRaw θ.matA θ.matB mux0 u p) θ.meanX0 :=
      differentiableAt_pi.mp (differentiableAt_trajMeanXRaw (x := θ.meanX0)
        (differentiableAt_const θ.matA) (differentiableAt_const θ.matB) differentiableAt_fun_id u) p
    ext ⟨t, i⟩; rw [fderiv_pi hd, ContinuousLinearMap.pi_apply]
    change fderiv ℝ (fun mux0 : nx → ℝ ↦ ((θ.matA ^ t.1) *ᵥ mux0) i +
      (∑ k ∈ Finset.univ.filter (fun k : Fin nD ↦ k.1 < t.1),
        (θ.matA ^ (t.1 - 1 - k.1)) *ᵥ (θ.matB *ᵥ u k)) i) θ.meanX0 dm = _
    rw [fderiv_add_const]; obtain ⟨hdv, heqv⟩ := fderiv_mulVec
      (differentiableAt_const (θ.matA ^ t.1)) (differentiableAt_fun_id (x := θ.meanX0))
    have hpi : fderiv ℝ (fun mux0 : nx → ℝ ↦ ((θ.matA ^ t.1) *ᵥ mux0) i) θ.meanX0 dm =
        fderiv ℝ (fun mux0 : nx → ℝ ↦ (θ.matA ^ t.1) *ᵥ mux0) θ.meanX0 dm i := by
      rw [fderiv_pi fun m ↦ differentiableAt_pi.mp hdv m]; rfl
    rw [hpi, heqv, fderiv_mat_const, Matrix.zero_mulVec, zero_add, stackVec_apply]
    exact congrFun (congrArg ((θ.matA ^ t.1) *ᵥ ·) (fderiv_id_eq θ.meanX0 dm)) i
  have hlead : fderiv ℝ (fun mux0 ↦ mlCostRaw u y θ.matA θ.matB θ.matC0 θ.matC θ.matD mux0
      θ.covX0 θ.covW θ.covV) θ.meanX0 dm =
      mlBlockGradMux u y θ ⬝ᵥ stackVec fun t ↦ (θ.matA ^ t.1) *ᵥ dm :=
    ((fderiv_mlCostRaw_comp u y θ hθ θ.meanX0 (mux0 := fun m ↦ m)
      (hm := differentiableAt_fun_id)).2 dm).trans (by
      simpa [Matrix.kroneckerMap_zero_right] using congrArg (mlBlockGradMux u y θ ⬝ᵥ ·) hm_d)
  refine hlead.trans ?_; simp only [dotProduct, Fintype.sum_prod_type, stackVec_apply,
    Finset.sum_apply, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun t _ ↦
    Finset.sum_congr rfl fun r _ ↦ by ring
/-- Chain-rule derivative wrt $(S_{x_0})_{i,j}$ (`\label{eq:J derivative muS0}`). -/
theorem fderiv_mlCostRaw_covX0 (hθ : θ ∈ FeasibleParams nx nu ny) (i j : nx) :
    fderiv ℝ (fun Sx0 ↦ mlCostRaw u y θ.matA θ.matB θ.matC0 θ.matC θ.matD θ.meanX0
      Sx0 θ.covW θ.covV) θ.covX0 (Matrix.single i j 1) =
      ((mlBlockDerivSx u y θ)ᵀ * fderiv ℝ (fun Sx0 ↦ trajCovXRaw θ.matA Sx0 θ.covW nD) θ.covX0
        (Matrix.single i j 1)).trace :=
  ((fderiv_mlCostRaw_comp u y θ hθ θ.covX0 (Sx0 := fun Sx0 ↦ Sx0)
    (hSx0 := differentiableAt_fun_id)).2 (Matrix.single i j 1)).trans
      (by simp [Matrix.kroneckerMap_zero_right]; rfl)
/-- Symmetric directional derivative of `mlCost u y` wrt `symCovX0`. -/
theorem fderiv_mlCost_symCovX0 (hθ : θ ∈ FeasibleParams nx nu ny)
    (H : selfAdjoint (Matrix nx nx ℝ)) : fderiv ℝ (fun Sx0 ↦ mlCost u y (θ.withSymCovX0 Sx0))
      θ.symCovX0 H = ((mlBlockDerivSx u y θ)ᵀ *
        fderiv ℝ (fun Sx0 ↦ trajCovXRaw θ.matA Sx0 θ.covW nD) θ.covX0 H.1).trace := by
  simp_rw [mlCost_eq_mlCostRaw]; have hd := fderiv_mlCostRaw_comp u y θ hθ θ.covX0
    (Sx0 := fun Sx0 ↦ Sx0) (hSx0 := differentiableAt_fun_id)
  exact (fderiv_comp_selfAdjoint hd.1 H).trans
    ((hd.2 H.1).trans (by simp [Matrix.kroneckerMap_zero_right]; rfl))
end ChainRuleFormulas
/-- Discrepancy witness on `FeasibleParams (Fin 1) (Fin 1) (Fin 1)` (`nD = 1`, `u 0 0 = 2`) for
the unweighted `1 ⊗ₖ E_{l,j}` middle trace in `sec_04_ML.tex` (`\label{eq:J derivative Ci}`). -/
theorem mlCost_deriv_Ci_middle_trace_discrepancy :
    ∃ (θ : ParamSpace (Fin 1) (Fin 1) (Fin 1)) (u y : Fin 1 → Fin 1 → ℝ),
      θ ∈ FeasibleParams (Fin 1) (Fin 1) (Fin 1) ∧
      ((mlBlockDerivXi u y θ)ᵀ *
        ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ Matrix.single 0 0 1)).trace ≠
      fderiv ℝ (fun Ck ↦ mlCost u y (θ.withMatCAt 0 Ck)) (θ.matC 0) (Matrix.single 0 0 1) := by
  let u : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 2
  obtain ⟨hθ, hr, hSx1, hXi1, hSy1⟩ := fin1ParamWithSv_blocks (by norm_num : (0 : ℝ) < 1) u
  refine ⟨fin1ParamWithSv 1, u, 0, hθ, ?_⟩
  rw [trace_transpose_mul_one_kronecker_single, (fderiv_mlCost_matC u 0 hθ 0 0 0).2,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.sum_singleton]
  have hXi_val : mlBlockDerivXi u 0 (fin1ParamWithSv 1) (0, 0) (0, 0) ≠ 0 := by
    have hXi_eq : mlBlockDerivXi u 0 (fin1ParamWithSv 1) = _ :=
      (matDeriv_mlBlockCost_Xi (stackVec u) (stackVec (0 : Fin 1 → Fin 1 → ℝ))
        (trajMeanX (fin1ParamWithSv 1) u) (trajCovX (fin1ParamWithSv 1) 1)
        (obsBlockDiag (fin1ParamWithSv 1) u) (feedthroughBlockDiag (fin1ParamWithSv 1) 1)
        (trajCovY (fin1ParamWithSv 1) 1) (trajCovX_posDef hθ 1) (trajCovY_posDef hθ 1)).2
    have h11 : (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) + 1 = (2 : ℝ) • 1 := by
      simpa [one_add_one_eq_two] using
        (add_smul (1 : ℝ) 1 (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ)).symm
    rw [one_smul] at hSy1
    rw [hr, vecMulVec_zero_left, vecMulVec_zero_left, hSx1, hXi1, hSy1] at hXi_eq
    simp only [zsmul_mat, nsmul_mat] at hXi_eq; rw [congrFun (congrFun hXi_eq (0, 0)) (0, 0)]
    simp [h11, smul_one_inv (by norm_num : (2 : ℝ) ≠ 0)]
  intro hEq; have hu2 : u 0 0 = 2 := rfl; rw [hu2] at hEq; exact hXi_val (by linarith)
end ParameterDerivatives
end Papers.arxiv_2502_15667
