module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Auroy, Pavlos Protopapas, "One-Shot
   Transfer Learning for Nonlinear PDEs with Perturbative PINNs", arXiv:2511.11137 (v1),
   https://arxiv.org/abs/2511.11137. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11137.OneShotTransfer

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Derivative-Trace Perturbative One-Shot Transfer

This module completes the multi-head and general spatio-temporal derivative-trace perturbative
one-shot transfer theory on top of `Papers.«arxiv-2511.11137».OneShotTransfer` under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2511.11137».printedMultiHeadAvg`,
  `Papers.«arxiv-2511.11137».erratum_printedMultiHeadAvg_const`, and
  `Papers.«arxiv-2511.11137».multiHeadDirichletLoss_eq_of_const_headLoss`: formal analysis of the
  off-by-one summation range $k = 0, \dots, K$ printed in the multi-head loss average versus the
  true $K$-head average over `Fin K`.
* `Papers.«arxiv-2511.11137».convexOn_quadraticResidual` and
  `Papers.«arxiv-2511.11137».convexOn_weighted_quadraticResidual`: individual-term global convexity
  of each squared linear residual $W \mapsto \|A W - y\|_2^2$ and its nonnegative scalar multiples.
* `Papers.«arxiv-2511.11137».generalTransferLoss_nonneg`,
  `Papers.«arxiv-2511.11137».fderiv_generalTransferLoss_apply`,
  `Papers.«arxiv-2511.11137».fderiv_generalTransferLoss_eq_zero_iff_normalEq`,
  `Papers.«arxiv-2511.11137».isUnit_det_generalTransferMatrix_of_posDef`,
  `Papers.«arxiv-2511.11137».generalTransferMatrix_mulVec_generalOneShotWeights`,
  `Papers.«arxiv-2511.11137».eq_generalOneShotWeights_iff_normalEq`,
  `Papers.«arxiv-2511.11137».fderiv_generalTransferLoss_eq_zero_iff_eq_generalOneShotWeights`, and
  `Papers.«arxiv-2511.11137».isMinOn_generalTransferLoss_iff_eq_generalOneShotWeights`: full
  Fréchet-derivative, normal-equation, and unique global minimizer API for general multi-trace
  one-shot transfer.
* `Papers.«arxiv-2511.11137».generalPerturbativeOneShotWeights`,
  `Papers.«arxiv-2511.11137».generalPerturbativeOneShotSol`,
  `Papers.«arxiv-2511.11137».generalTransferLoss_generalPerturbativeOneShotWeights_zero_lt`,
  `Papers.«arxiv-2511.11137».generalTransferLoss_generalPerturbativeOneShotWeights_lt_of_pos`,
  `Papers.«arxiv-2511.11137».truncExpansion_generalPerturbativeOneShotSol_eq_headOutput`, and
  `Papers.«arxiv-2511.11137».generalPerturbativeOneShotSol_eq_of_latent_hierarchy`: recursive
  perturbative one-shot solver reusing $M_{\mathrm{gen}}^{-1}$ across orders $0 \le j \le p$ for
  arbitrary spatio-temporal `DerivativeTraceCondition` families (covering Neumann boundary
  conditions and Cauchy initial-velocity traces), with stagewise strict optimality, latent-subspace
  closure, and exact hierarchy recovery.

## Source correspondence

* Subsection 2.2, Equation (10): `printedMultiHeadAvg`, `erratum_printedMultiHeadAvg_const`,
  `multiHeadDirichletLoss_eq_of_const_headLoss`.
* Subsection 2.2 (Neumann derivative-trace remark) and Appendix Subsection 6.5 (initial-velocity
  trace): `generalPerturbativeOneShotWeights`, `generalPerturbativeOneShotSol`, and exact recovery.
* Subsection 2.3, Equations (13)--(15): `convexOn_quadraticResidual`,
  `convexOn_weighted_quadraticResidual`, and the `GeneralTraceTransfer` normal-equation API.

## Formalization notes

* Subsection 2.2, Equation (10) (`arXiv:2511.11137v1`): the multi-head average is printed as
  $\frac{1}{K}\sum_{k=0}^{K}\mathcal{L}_k$, which sums $K + 1$ terms instead of $K$. For any
  $K \ge 1$ and constant head loss $c > 0$, this yields $\frac{K + 1}{K} c > c$
  (`erratum_printedMultiHeadAvg_const`), whereas averaging over $K$ heads (`Fin K`) gives $c$
  (`multiHeadDirichletLoss_eq_of_const_headLoss`).
-/

public section
noncomputable section
open scoped ContDiff Matrix

namespace Papers.arxiv_2511_11137

/-! ### 1. Multi-Head Loss Averaging and the Off-by-One Summation Erratum -/

/-- The printed multi-head average $\frac{1}{K}\sum_{k=0}^{K} L_k$, summing $K + 1$ indices
$k \in \{0, \dots, K\}$ while dividing by $K$. -/
def printedMultiHeadAvg (K : ℕ) (L : ℕ → ℝ) : ℝ :=
  (1 / (K : ℝ)) * ∑ k ∈ Finset.range (K + 1), L k

theorem printedMultiHeadAvg_def :
    printedMultiHeadAvg =
      fun (K : ℕ) (L : ℕ → ℝ) ↦ (1 / (K : ℝ)) * ∑ k ∈ Finset.range (K + 1), L k := by rfl

@[simp, grind =] theorem printedMultiHeadAvg_apply (K : ℕ) (L : ℕ → ℝ) :
    printedMultiHeadAvg K L = (1 / (K : ℝ)) * ∑ k ∈ Finset.range (K + 1), L k := by rfl

/-- Off-by-one discrepancy of the printed $k = 0 \dots K$ average: on any $K \ge 1$ and positive
constant head loss $c > 0$, `printedMultiHeadAvg K (fun _ ↦ c)` equals $\frac{K + 1}{K} c$,
strictly exceeding $c$. -/
theorem erratum_printedMultiHeadAvg_const {K : ℕ} (hK : 1 ≤ K) {c : ℝ} (hc : 0 < c) :
    printedMultiHeadAvg K (fun _ ↦ c) = ((K + 1 : ℝ) / K) * c ∧
      c < printedMultiHeadAvg K (fun _ ↦ c) ∧
      printedMultiHeadAvg K (fun _ ↦ c) ≠ c := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  have heq : printedMultiHeadAvg K (fun _ ↦ c) = ((K + 1 : ℝ) / K) * c := by
    rw [printedMultiHeadAvg_apply, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    ring
  have hratio : (1 : ℝ) < (K + 1 : ℝ) / (K : ℝ) := by
    rw [one_lt_div hKpos]; linarith
  have hlt : c < printedMultiHeadAvg K (fun _ ↦ c) := by
    rw [heq]; simpa only [one_mul] using mul_lt_mul_of_pos_right hratio hc
  exact ⟨heq, hlt, hlt.ne'⟩

/-- True $K$-head averaging property of `multiHeadDirichletLoss`: whenever $K \neq 0$ and every
head $k : \mathrm{Fin}\,K$ achieves the same single-head loss $c$, the multi-head average equals
$c$ exactly. -/
theorem multiHeadDirichletLoss_eq_of_const_headLoss
    {ι_pde ι_ic ι_bcL ι_bcR : Type*}
    [Fintype ι_pde] [Fintype ι_ic] [Fintype ι_bcL] [Fintype ι_bcR]
    {n r K : ℕ} [NeZero K] (w_pde w_ic w_bc : ℝ) (D : LinearPDEOp n) (xL xR : ℝ)
    (pts_pde : ι_pde → ℝ × ℝ) (pts_ic : ι_ic → ℝ) (pts_bcL : ι_bcL → ℝ) (pts_bcR : ι_bcR → ℝ)
    (f : Fin K → ℝ → ℝ → ℝ) (g bL bR : Fin K → ℝ → ℝ) (net : MultiHeadPINN r K) {c : ℝ}
    (hconst : ∀ k : Fin K, singleHeadDirichletLoss w_pde w_ic w_bc D xL xR
      pts_pde pts_ic pts_bcL pts_bcR (f k) (g k) (bL k) (bR k) (net.evalHead k) = c) :
    multiHeadDirichletLoss w_pde w_ic w_bc D xL xR
      pts_pde pts_ic pts_bcL pts_bcR f g bL bR net = c := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  rw [multiHeadDirichletLoss_def]
  simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-! ### 2. Individual-Term Convexity of Quadratic Residuals -/

/-- Global convexity of a weighted squared linear residual
$W \mapsto w \|A W - y\|_2^2$ on $\mathbb{R}^r$ for every nonnegative weight $w \ge 0$. -/
theorem convexOn_weighted_quadraticResidual {ι : Type*} [Fintype ι] {r : ℕ} {w : ℝ} (hw : 0 ≤ w)
    (A : Matrix ι (Fin r) ℝ) (y : ι → ℝ) :
    ConvexOn ℝ Set.univ (fun W : Fin r → ℝ ↦ w * dotProduct (A *ᵥ W - y) (A *ᵥ W - y)) := by
  have h := convexOn_generalTransferLoss (σ := Fin 0) (ι_tr := fun _ ↦ Fin 0) (w_tr := Fin.elim0)
    hw (fun s ↦ Fin.elim0 s) A (fun s ↦ Fin.elim0 s) y (fun s ↦ Fin.elim0 s)
  convert h using 1
  ext W
  rw [generalTransferLoss_apply]
  simp

/-- Global convexity of a single unweighted squared linear residual
$W \mapsto \|A W - y\|_2^2$ on $\mathbb{R}^r$. -/
theorem convexOn_quadraticResidual {ι : Type*} [Fintype ι] {r : ℕ}
    (A : Matrix ι (Fin r) ℝ) (y : ι → ℝ) :
    ConvexOn ℝ Set.univ (fun W : Fin r → ℝ ↦ dotProduct (A *ᵥ W - y) (A *ᵥ W - y)) := by
  simpa only [one_mul] using convexOn_weighted_quadraticResidual zero_le_one A y

/-! ### 3. Complete Normal-Equation and Uniqueness API for General Multi-Trace Transfer -/

section GeneralTraceTransfer

variable {ι_pde σ : Type*} {ι_tr : σ → Type*} [Fintype ι_pde] [Fintype σ] [∀ s, Fintype (ι_tr s)]

private lemma dotProduct_self_nonneg_real' {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    0 ≤ dotProduct v v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_self_eq_zero_iff_real' {ι : Type*} [Fintype ι] {v : ι → ℝ} :
    dotProduct v v = 0 ↔ v = 0 := by
  rw [dotProduct, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _]
  simp [funext_iff]

/-- Nonnegativity of `generalTransferLoss` for nonnegative PDE and trace weights. -/
theorem generalTransferLoss_nonneg {r : ℕ} {w_pde : ℝ} {w_tr : σ → ℝ} (hwp : 0 ≤ w_pde)
    (hwtr : ∀ s, 0 ≤ w_tr s) (D_H : Matrix ι_pde (Fin r) ℝ) (T_H : ∀ s, Matrix (ι_tr s) (Fin r) ℝ)
    (f_vec : ι_pde → ℝ) (y_tr : ∀ s, ι_tr s → ℝ) (W : Fin r → ℝ) :
    0 ≤ generalTransferLoss w_pde w_tr D_H T_H f_vec y_tr W :=
  add_nonneg (mul_nonneg hwp (dotProduct_self_nonneg_real' _))
    (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hwtr s) (dotProduct_self_nonneg_real' _))

/-- Pointwise evaluation formula for `fderiv ℝ (generalTransferLoss ...) W V`. -/
@[simp, grind =] theorem fderiv_generalTransferLoss_apply {r : ℕ} (w_pde : ℝ) (w_tr : σ → ℝ)
    (D_H : Matrix ι_pde (Fin r) ℝ) (T_H : ∀ s, Matrix (ι_tr s) (Fin r) ℝ)
    (f_vec : ι_pde → ℝ) (y_tr : ∀ s, ι_tr s → ℝ) (W V : Fin r → ℝ) :
    fderiv ℝ (generalTransferLoss w_pde w_tr D_H T_H f_vec y_tr) W V =
      2 * dotProduct (generalTransferMatrix w_pde w_tr D_H T_H *ᵥ W -
        generalTransferRHS w_pde w_tr D_H T_H f_vec y_tr) V := by
  rw [(hasFDerivAt_generalTransferLoss w_pde w_tr D_H T_H f_vec y_tr W).fderiv]
  simp

/-- Stationarity characterization: `fderiv ℝ (generalTransferLoss ...) W = 0` iff
$M_{\mathrm{gen}} W = b_{\mathrm{gen}}$. -/
theorem fderiv_generalTransferLoss_eq_zero_iff_normalEq {r : ℕ} (w_pde : ℝ) (w_tr : σ → ℝ)
    (D_H : Matrix ι_pde (Fin r) ℝ) (T_H : ∀ s, Matrix (ι_tr s) (Fin r) ℝ)
    (f_vec : ι_pde → ℝ) (y_tr : ∀ s, ι_tr s → ℝ) (W : Fin r → ℝ) :
    fderiv ℝ (generalTransferLoss w_pde w_tr D_H T_H f_vec y_tr) W = 0 ↔
      generalTransferMatrix w_pde w_tr D_H T_H *ᵥ W =
        generalTransferRHS w_pde w_tr D_H T_H f_vec y_tr := by
  rw [ContinuousLinearMap.ext_iff]
  simp only [fderiv_generalTransferLoss_apply, zero_apply, mul_eq_zero,
    OfNat.ofNat_ne_zero, false_or]
  exact ⟨fun hall ↦ sub_eq_zero.mp (dotProduct_self_eq_zero_iff_real'.mp (hall _)),
    fun heq V ↦ by rw [heq, sub_self, zero_dotProduct]⟩

/-- Every positive-definite `generalTransferMatrix` has invertible determinant
(`IsUnit M_{\mathrm{gen}}.det`). -/
theorem isUnit_det_generalTransferMatrix_of_posDef {r : ℕ} {w_pde : ℝ} {w_tr : σ → ℝ}
    {D_H : Matrix ι_pde (Fin r) ℝ} {T_H : ∀ s, Matrix (ι_tr s) (Fin r) ℝ}
    (hM : (generalTransferMatrix w_pde w_tr D_H T_H).PosDef) :
    IsUnit (generalTransferMatrix w_pde w_tr D_H T_H).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit

/-- Whenever `generalTransferMatrix` is nonsingular, `generalOneShotWeights` solves
$M_{\mathrm{gen}} W^* = b_{\mathrm{gen}}$. -/
theorem generalTransferMatrix_mulVec_generalOneShotWeights {r : ℕ} {w_pde : ℝ} {w_tr : σ → ℝ}
    {D_H : Matrix ι_pde (Fin r) ℝ} {T_H : ∀ s, Matrix (ι_tr s) (Fin r) ℝ}
    (hdet : IsUnit (generalTransferMatrix w_pde w_tr D_H T_H).det)
    (f_vec : ι_pde → ℝ) (y_tr : ∀ s, ι_tr s → ℝ) :
    generalTransferMatrix w_pde w_tr D_H T_H *ᵥ
        generalOneShotWeights w_pde w_tr D_H T_H f_vec y_tr =
      generalTransferRHS w_pde w_tr D_H T_H f_vec y_tr := by
  change generalTransferMatrix w_pde w_tr D_H T_H *ᵥ
    ((generalTransferMatrix w_pde w_tr D_H T_H)⁻¹ *ᵥ _) = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Whenever `generalTransferMatrix` is nonsingular, `generalOneShotWeights` uniquely solves
$M_{\mathrm{gen}} W = b_{\mathrm{gen}}$. -/
theorem eq_generalOneShotWeights_iff_normalEq {r : ℕ} {w_pde : ℝ} {w_tr : σ → ℝ}
    {D_H : Matrix ι_pde (Fin r) ℝ} {T_H : ∀ s, Matrix (ι_tr s) (Fin r) ℝ}
    (hdet : IsUnit (generalTransferMatrix w_pde w_tr D_H T_H).det)
    (f_vec : ι_pde → ℝ) (y_tr : ∀ s, ι_tr s → ℝ) (W : Fin r → ℝ) :
    generalTransferMatrix w_pde w_tr D_H T_H *ᵥ W =
        generalTransferRHS w_pde w_tr D_H T_H f_vec y_tr ↔
      W = generalOneShotWeights w_pde w_tr D_H T_H f_vec y_tr :=
  ⟨fun heq ↦ by
      change W = (generalTransferMatrix w_pde w_tr D_H T_H)⁻¹ *ᵥ _
      rw [← heq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec],
   fun h ↦ h ▸ generalTransferMatrix_mulVec_generalOneShotWeights hdet f_vec y_tr⟩

/-- Under `M_{\mathrm{gen}}.PosDef`, `generalOneShotWeights` is the unique stationary point of
`generalTransferLoss`. -/
theorem fderiv_generalTransferLoss_eq_zero_iff_eq_generalOneShotWeights {r : ℕ} {w_pde : ℝ}
    {w_tr : σ → ℝ} {D_H : Matrix ι_pde (Fin r) ℝ} {T_H : ∀ s, Matrix (ι_tr s) (Fin r) ℝ}
    (hM : (generalTransferMatrix w_pde w_tr D_H T_H).PosDef)
    (f_vec : ι_pde → ℝ) (y_tr : ∀ s, ι_tr s → ℝ) (W : Fin r → ℝ) :
    fderiv ℝ (generalTransferLoss w_pde w_tr D_H T_H f_vec y_tr) W = 0 ↔
      W = generalOneShotWeights w_pde w_tr D_H T_H f_vec y_tr :=
  (fderiv_generalTransferLoss_eq_zero_iff_normalEq w_pde w_tr D_H T_H f_vec y_tr W).trans
    (eq_generalOneShotWeights_iff_normalEq
      (isUnit_det_generalTransferMatrix_of_posDef hM) f_vec y_tr W)

/-- Under `M_{\mathrm{gen}}.PosDef`, $W$ globally minimizes `generalTransferLoss` iff
$W = \mathrm{generalOneShotWeights}$. -/
theorem isMinOn_generalTransferLoss_iff_eq_generalOneShotWeights {r : ℕ} {w_pde : ℝ}
    {w_tr : σ → ℝ} {D_H : Matrix ι_pde (Fin r) ℝ} {T_H : ∀ s, Matrix (ι_tr s) (Fin r) ℝ}
    (hM : (generalTransferMatrix w_pde w_tr D_H T_H).PosDef)
    (f_vec : ι_pde → ℝ) (y_tr : ∀ s, ι_tr s → ℝ) (W : Fin r → ℝ) :
    IsMinOn (generalTransferLoss w_pde w_tr D_H T_H f_vec y_tr) Set.univ W ↔
      W = generalOneShotWeights w_pde w_tr D_H T_H f_vec y_tr := by
  constructor
  · intro hmin
    by_contra hne
    have hlt := generalTransferLoss_generalOneShotWeights_lt hM f_vec y_tr hne
    have hle : generalTransferLoss w_pde w_tr D_H T_H f_vec y_tr W ≤
        generalTransferLoss w_pde w_tr D_H T_H f_vec y_tr
          (generalOneShotWeights w_pde w_tr D_H T_H f_vec y_tr) :=
      hmin (Set.mem_univ _)
    linarith
  · rintro rfl V _
    by_cases hV : V = generalOneShotWeights w_pde w_tr D_H T_H f_vec y_tr
    · rw [hV]; exact le_rfl
    · exact (generalTransferLoss_generalOneShotWeights_lt hM f_vec y_tr hV).le

end GeneralTraceTransfer

/-! ### 4. Recursive Perturbative One-Shot Transfer for General Derivative Traces -/

section GeneralPerturbativeTransfer

variable {ι_pde σ : Type*} {ι_tr : σ → Type*} [Fintype ι_pde] [Fintype σ] [∀ s, Fintype (ι_tr s)]

/-- Recursive sequence of perturbative one-shot weight vectors $W_j^* \in \mathbb{R}^r$ for an
arbitrary finite family `cond` of spatio-temporal `DerivativeTraceCondition`s (covering Dirichlet,
Neumann, and initial-velocity traces): order $0$ solves `(f, cond)` via $M_{\mathrm{gen}}^{-1}$,
and each order $j \ge 1$ solves the homogeneous zero-trace problem with polynomial forcing
$f_j(u_0^*, \dots, u_{j-1}^*)$ reusing the same task-invariant inverse $M_{\mathrm{gen}}^{-1}$. -/
def generalPerturbativeOneShotWeights {n r : ℕ} (w_pde : ℝ) (D : LinearPDEOp n)
    (m : ℕ) (P : ℕ → ℝ) (H : ℝ → ℝ → (Fin r → ℝ)) (pts_pde : ι_pde → ℝ × ℝ)
    (cond : ∀ s : σ, DerivativeTraceCondition (ι_tr s)) (f : ℝ → ℝ → ℝ) : ℕ → (Fin r → ℝ)
  | 0 => generalOneShotWeights w_pde (fun s ↦ (cond s).weight) (pdeDesignMatrix D H pts_pde)
      (fun s ↦ (cond s).designMatrix H) (fun i ↦ f (pts_pde i).1 (pts_pde i).2)
      (fun s ↦ (cond s).target)
  | k + 1 =>
      let prevSol : ℕ → ℝ → ℝ → ℝ := fun i x t ↦ if i < k + 1 then
        headOutput H (generalPerturbativeOneShotWeights w_pde D m P H pts_pde cond f i) x t
        else 0
      w_pde • ((generalTransferMatrix w_pde (fun s ↦ (cond s).weight)
          (pdeDesignMatrix D H pts_pde) (fun s ↦ (cond s).designMatrix H))⁻¹ *ᵥ
        ((pdeDesignMatrix D H pts_pde)ᵀ *ᵥ fun i ↦
          pertForcing m (k + 1) (k + 1) P prevSol (pts_pde i).1 (pts_pde i).2))
termination_by j => j

/-- Mode functions $u_j^*(x, t) = H(x, t) W_j^*$ generated by general derivative-trace
perturbative one-shot transfer. -/
def generalPerturbativeOneShotSol {n r : ℕ} (w_pde : ℝ) (D : LinearPDEOp n)
    (m : ℕ) (P : ℕ → ℝ) (H : ℝ → ℝ → (Fin r → ℝ)) (pts_pde : ι_pde → ℝ × ℝ)
    (cond : ∀ s : σ, DerivativeTraceCondition (ι_tr s)) (f : ℝ → ℝ → ℝ)
    (j : ℕ) (x t : ℝ) : ℝ :=
  headOutput H (generalPerturbativeOneShotWeights w_pde D m P H pts_pde cond f j) x t

theorem generalPerturbativeOneShotSol_def {n r : ℕ} (w_pde : ℝ) (D : LinearPDEOp n)
    (m : ℕ) (P : ℕ → ℝ) (H : ℝ → ℝ → (Fin r → ℝ)) (pts_pde : ι_pde → ℝ × ℝ)
    (cond : ∀ s : σ, DerivativeTraceCondition (ι_tr s)) (f : ℝ → ℝ → ℝ) (j : ℕ) :
    generalPerturbativeOneShotSol w_pde D m P H pts_pde cond f j =
      headOutput H (generalPerturbativeOneShotWeights w_pde D m P H pts_pde cond f j) := by rfl

@[simp, grind =] theorem generalPerturbativeOneShotSol_apply {n r : ℕ} (w_pde : ℝ)
    (D : LinearPDEOp n) (m : ℕ) (P : ℕ → ℝ) (H : ℝ → ℝ → (Fin r → ℝ))
    (pts_pde : ι_pde → ℝ × ℝ) (cond : ∀ s : σ, DerivativeTraceCondition (ι_tr s))
    (f : ℝ → ℝ → ℝ) (j : ℕ) (x t : ℝ) :
    generalPerturbativeOneShotSol w_pde D m P H pts_pde cond f j x t =
      headOutput H (generalPerturbativeOneShotWeights w_pde D m P H pts_pde cond f j) x t := by
  rfl

@[simp, grind =] theorem generalPerturbativeOneShotWeights_zero {n r : ℕ} (w_pde : ℝ)
    (D : LinearPDEOp n) (m : ℕ) (P : ℕ → ℝ) (H : ℝ → ℝ → (Fin r → ℝ))
    (pts_pde : ι_pde → ℝ × ℝ) (cond : ∀ s : σ, DerivativeTraceCondition (ι_tr s))
    (f : ℝ → ℝ → ℝ) :
    generalPerturbativeOneShotWeights w_pde D m P H pts_pde cond f 0 =
      generalOneShotWeights w_pde (fun s ↦ (cond s).weight) (pdeDesignMatrix D H pts_pde)
        (fun s ↦ (cond s).designMatrix H) (fun i ↦ f (pts_pde i).1 (pts_pde i).2)
        (fun s ↦ (cond s).target) := by
  rw [generalPerturbativeOneShotWeights]

/-- For $1 \le j \le p$, `generalPerturbativeOneShotWeights` at order $j$ coincides with
`generalOneShotWeights` for the homogeneous zero-trace problem with forcing `pertForcing m p j`. -/
theorem generalPerturbativeOneShotWeights_eq_generalOneShotWeights_of_pos {n r : ℕ}
    (w_pde : ℝ) (D : LinearPDEOp n) (m p : ℕ) (P : ℕ → ℝ) (H : ℝ → ℝ → (Fin r → ℝ))
    (pts_pde : ι_pde → ℝ × ℝ) (cond : ∀ s : σ, DerivativeTraceCondition (ι_tr s))
    (f : ℝ → ℝ → ℝ) {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p) :
    generalPerturbativeOneShotWeights w_pde D m P H pts_pde cond f j =
      generalOneShotWeights w_pde (fun s ↦ (cond s).weight) (pdeDesignMatrix D H pts_pde)
        (fun s ↦ (cond s).designMatrix H)
        (fun i ↦ pertForcing m p j P
          (generalPerturbativeOneShotSol w_pde D m P H pts_pde cond f)
          (pts_pde i).1 (pts_pde i).2)
        (fun _ _ ↦ 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [generalPerturbativeOneShotWeights]
  have hforce : (fun i ↦ pertForcing m (k + 1) (k + 1) P
      (fun r_idx x t ↦ if r_idx < k + 1 then
        headOutput H (generalPerturbativeOneShotWeights w_pde D m P H pts_pde cond f r_idx) x t
        else 0)
      (pts_pde i).1 (pts_pde i).2) =
      fun i ↦ pertForcing m p (k + 1) P
        (generalPerturbativeOneShotSol w_pde D m P H pts_pde cond f)
        (pts_pde i).1 (pts_pde i).2 := by
    ext i
    rw [pertForcing_congr_lt hj1 P
      (v := generalPerturbativeOneShotSol w_pde D m P H pts_pde cond f)
      (fun r_idx hr ↦ by rw [ite_eq_left_iff.mpr fun h ↦ (h hr).elim]; rfl),
      pertForcing_indep_of_truncOrder hj1 le_rfl hjp]
  rw [hforce]
  change w_pde • _ = (generalTransferMatrix w_pde (fun s ↦ (cond s).weight)
      (pdeDesignMatrix D H pts_pde) (fun s ↦ (cond s).designMatrix H))⁻¹ *ᵥ
    (w_pde • ((pdeDesignMatrix D H pts_pde)ᵀ *ᵥ _) +
      ∑ s : σ, (cond s).weight • (((cond s).designMatrix H)ᵀ *ᵥ (0 : ι_tr s → ℝ)))
  simp [Matrix.mulVec_zero, Matrix.mulVec_smul]

/-- Stagewise strict global optimality of `generalPerturbativeOneShotWeights` at order $0$ under
`(generalTransferMatrix ...).PosDef`. -/
theorem generalTransferLoss_generalPerturbativeOneShotWeights_zero_lt {n r : ℕ} {w_pde : ℝ}
    {D : LinearPDEOp n} (m : ℕ) (P : ℕ → ℝ) {H : ℝ → ℝ → (Fin r → ℝ)}
    {pts_pde : ι_pde → ℝ × ℝ} {cond : ∀ s : σ, DerivativeTraceCondition (ι_tr s)}
    (hM : (generalTransferMatrix w_pde (fun s ↦ (cond s).weight)
      (pdeDesignMatrix D H pts_pde) (fun s ↦ (cond s).designMatrix H)).PosDef)
    (f : ℝ → ℝ → ℝ) {W : Fin r → ℝ}
    (hne : W ≠ generalPerturbativeOneShotWeights w_pde D m P H pts_pde cond f 0) :
    generalTransferLoss w_pde (fun s ↦ (cond s).weight) (pdeDesignMatrix D H pts_pde)
        (fun s ↦ (cond s).designMatrix H) (fun i ↦ f (pts_pde i).1 (pts_pde i).2)
        (fun s ↦ (cond s).target)
        (generalPerturbativeOneShotWeights w_pde D m P H pts_pde cond f 0) <
      generalTransferLoss w_pde (fun s ↦ (cond s).weight) (pdeDesignMatrix D H pts_pde)
        (fun s ↦ (cond s).designMatrix H) (fun i ↦ f (pts_pde i).1 (pts_pde i).2)
        (fun s ↦ (cond s).target) W := by
  rw [generalPerturbativeOneShotWeights_zero] at hne ⊢
  exact generalTransferLoss_generalOneShotWeights_lt hM _ _ hne

/-- Stagewise strict global optimality of `generalPerturbativeOneShotWeights` at every order
$1 \le j \le p$ under `(generalTransferMatrix ...).PosDef`. -/
theorem generalTransferLoss_generalPerturbativeOneShotWeights_lt_of_pos {n r : ℕ} {w_pde : ℝ}
    {D : LinearPDEOp n} (m p : ℕ) (P : ℕ → ℝ) {H : ℝ → ℝ → (Fin r → ℝ)}
    {pts_pde : ι_pde → ℝ × ℝ} {cond : ∀ s : σ, DerivativeTraceCondition (ι_tr s)}
    (hM : (generalTransferMatrix w_pde (fun s ↦ (cond s).weight)
      (pdeDesignMatrix D H pts_pde) (fun s ↦ (cond s).designMatrix H)).PosDef)
    (f : ℝ → ℝ → ℝ) {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p) {W : Fin r → ℝ}
    (hne : W ≠ generalPerturbativeOneShotWeights w_pde D m P H pts_pde cond f j) :
    let f_j : ι_pde → ℝ := fun i ↦ pertForcing m p j P
      (generalPerturbativeOneShotSol w_pde D m P H pts_pde cond f) (pts_pde i).1 (pts_pde i).2
    generalTransferLoss w_pde (fun s ↦ (cond s).weight) (pdeDesignMatrix D H pts_pde)
        (fun s ↦ (cond s).designMatrix H) f_j (fun _ _ ↦ 0)
        (generalPerturbativeOneShotWeights w_pde D m P H pts_pde cond f j) <
      generalTransferLoss w_pde (fun s ↦ (cond s).weight) (pdeDesignMatrix D H pts_pde)
        (fun s ↦ (cond s).designMatrix H) f_j (fun _ _ ↦ 0) W := by
  intro f_j
  rw [generalPerturbativeOneShotWeights_eq_generalOneShotWeights_of_pos w_pde D m p P H
    pts_pde cond f hj1 hjp] at hne ⊢
  exact generalTransferLoss_generalOneShotWeights_lt hM f_j (fun _ _ ↦ 0) hne

/-- Latent-subspace closure: the order-$p$ truncated expansion of `generalPerturbativeOneShotSol`
collapses to a single linear readout
$H(x, t) \left(\sum_{j=0}^p \varepsilon^j W_j^*\right)$. -/
theorem truncExpansion_generalPerturbativeOneShotSol_eq_headOutput {n r : ℕ}
    (w_pde : ℝ) (D : LinearPDEOp n) (m p : ℕ) (P : ℕ → ℝ) (ε : ℝ)
    (H : ℝ → ℝ → (Fin r → ℝ)) (pts_pde : ι_pde → ℝ × ℝ)
    (cond : ∀ s : σ, DerivativeTraceCondition (ι_tr s)) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    truncExpansion p ε (generalPerturbativeOneShotSol w_pde D m P H pts_pde cond f) x t =
      headOutput H (∑ j ∈ Finset.range (p + 1), ε ^ j •
        generalPerturbativeOneShotWeights w_pde D m P H pts_pde cond f j) x t := by
  rw [truncExpansion_apply, headOutput_finset_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (headOutput_smul _ _ _ _ _).symm

/-- Exact latent-span recovery for general derivative-trace perturbative hierarchies: if an exact
$C^n$ perturbative hierarchy solution $(u_0, \dots, u_p)$ lies in the span of a $C^n$ latent map
$H$, satisfies all trace conditions `cond s` at order $0$ and homogeneous zero traces at orders
$1 \le j \le p$, and `generalTransferMatrix` is positive definite with nonnegative weights and
trace orders $\le n$, then `generalPerturbativeOneShotSol` recovers every mode $u_j$
($0 \le j \le p$) identically on $\mathbb{R}^2$. -/
theorem generalPerturbativeOneShotSol_eq_of_latent_hierarchy {n r : ℕ}
    {w_pde : ℝ} (hwp : 0 ≤ w_pde)
    {D : LinearPDEOp n} {m p : ℕ} {P : ℕ → ℝ} {H : ℝ → ℝ → (Fin r → ℝ)}
    (hH : ∀ q : Fin r, ContDiff ℝ n (Function.uncurry (fun x t ↦ H x t q)))
    {pts_pde : ι_pde → ℝ × ℝ} {cond : ∀ s : σ, DerivativeTraceCondition (ι_tr s)}
    (hwtr : ∀ s : σ, 0 ≤ (cond s).weight)
    (hord : ∀ s : σ, (cond s).order.1 + (cond s).order.2 ≤ n)
    (hM : (generalTransferMatrix w_pde (fun s ↦ (cond s).weight)
      (pdeDesignMatrix D H pts_pde) (fun s ↦ (cond s).designMatrix H)).PosDef)
    {f : ℝ → ℝ → ℝ} {u : ℕ → ℝ → ℝ → ℝ}
    (hsol : IsPerturbativeHierarchySol D m p P f u Set.univ)
    (htr0 : ∀ (s : σ) (i : ι_tr s),
      partialDeriv2D (cond s).order (u 0) ((cond s).pts i).1 ((cond s).pts i).2 =
        (cond s).target i)
    (htr_hi : ∀ j, 1 ≤ j → j ≤ p → ∀ (s : σ) (i : ι_tr s),
      partialDeriv2D (cond s).order (u j) ((cond s).pts i).1 ((cond s).pts i).2 = 0)
    (hspan : ∀ j ≤ p, ∃ W_j : Fin r → ℝ, u j = headOutput H W_j) :
    ∀ j ≤ p, generalPerturbativeOneShotSol w_pde D m P H pts_pde cond f j = u j := by
  rcases isPerturbativeHierarchySol_iff.mp hsol with ⟨_, hpde0, hpdej⟩
  let D_H := pdeDesignMatrix D H pts_pde
  let T_H : ∀ s : σ, Matrix (ι_tr s) (Fin r) ℝ := fun s ↦ (cond s).designMatrix H
  let w_tr : σ → ℝ := fun s ↦ (cond s).weight
  let u_os := generalPerturbativeOneShotSol w_pde D m P H pts_pde cond f
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hjp
    obtain ⟨W_j, hu_j⟩ := hspan j hjp
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · have hp0 : ∀ i : ι_pde, D.eval (u 0) (pts_pde i).1 (pts_pde i).2 =
          f (pts_pde i).1 (pts_pde i).2 := fun i ↦ hpde0 _ _ (Set.mem_univ _)
      have hloss0 : generalTransferLoss w_pde w_tr D_H T_H
          (fun i ↦ f (pts_pde i).1 (pts_pde i).2) (fun s ↦ (cond s).target) W_j = 0 := by
        rw [generalTransferLoss_eq_pde_add_trace_losses w_pde D hH pts_pde f cond hord W_j, ← hu_j]
        have htr_sum : ∑ s : σ, (cond s).loss (u 0) = 0 :=
          Finset.sum_eq_zero fun s _ ↦ by
            simp only [DerivativeTraceCondition.loss_apply, htr0, sub_self, ne_eq,
              OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero]
        simp only [hp0, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero, mul_zero, zero_add, htr_sum]
      have hmin : IsMinOn (generalTransferLoss w_pde w_tr D_H T_H
          (fun i ↦ f (pts_pde i).1 (pts_pde i).2) (fun s ↦ (cond s).target))
          Set.univ W_j := fun V _ ↦ by
        change generalTransferLoss _ _ _ _ _ _ W_j ≤ _
        rw [hloss0]
        exact generalTransferLoss_nonneg hwp hwtr D_H T_H _ _ V
      have hW_eq := (isMinOn_generalTransferLoss_iff_eq_generalOneShotWeights hM _ _ W_j).mp hmin
      ext x t
      rw [generalPerturbativeOneShotSol_apply, generalPerturbativeOneShotWeights_zero,
        ← hW_eq, hu_j]
    · have hforce_eq : ∀ x t : ℝ, pertForcing m p j P u_os x t = pertForcing m p j P u x t :=
        fun x t ↦ pertForcing_congr_lt hj1 P fun i hij ↦
          congrFun (congrFun (ih i hij (by omega)) x) t
      have hp_j : ∀ i : ι_pde, D.eval (u j) (pts_pde i).1 (pts_pde i).2 =
          pertForcing m p j P u_os (pts_pde i).1 (pts_pde i).2 :=
        fun i ↦ (hpdej j hj1 hjp _ _ (Set.mem_univ _)).trans (hforce_eq _ _).symm
      let condZero : ∀ s : σ, DerivativeTraceCondition (ι_tr s) :=
        fun s ↦ ⟨(cond s).order, (cond s).weight, (cond s).pts, fun _ ↦ 0⟩
      have hlossj : generalTransferLoss w_pde w_tr D_H T_H
          (fun i ↦ pertForcing m p j P u_os (pts_pde i).1 (pts_pde i).2)
          (fun _ _ ↦ 0) W_j = 0 := by
        have htr := generalTransferLoss_eq_pde_add_trace_losses w_pde D hH pts_pde
          (pertForcing m p j P u_os) condZero hord W_j
        change generalTransferLoss w_pde (fun s ↦ (condZero s).weight) D_H
          (fun s ↦ (condZero s).designMatrix H)
          (fun i ↦ pertForcing m p j P u_os (pts_pde i).1 (pts_pde i).2)
          (fun s ↦ (condZero s).target) W_j = 0
        rw [htr, ← hu_j]
        have htr_sum : ∑ s : σ, (condZero s).loss (u j) = 0 :=
          Finset.sum_eq_zero fun s _ ↦ by
            simp only [condZero, DerivativeTraceCondition.loss_apply, htr_hi j hj1 hjp, sub_self,
              ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
              mul_zero]
        simp only [hp_j, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero, mul_zero, zero_add, htr_sum]
      have hmin : IsMinOn (generalTransferLoss w_pde w_tr D_H T_H
          (fun i ↦ pertForcing m p j P u_os (pts_pde i).1 (pts_pde i).2) (fun _ _ ↦ 0))
          Set.univ W_j := fun V _ ↦ by
        change generalTransferLoss _ _ _ _ _ _ W_j ≤ _
        rw [hlossj]
        exact generalTransferLoss_nonneg hwp hwtr D_H T_H _ _ V
      have hW_eq := (isMinOn_generalTransferLoss_iff_eq_generalOneShotWeights hM _ _ W_j).mp hmin
      have hpert_eq := generalPerturbativeOneShotWeights_eq_generalOneShotWeights_of_pos
        w_pde D m p P H pts_pde cond f hj1 hjp
      ext x t
      rw [generalPerturbativeOneShotSol_apply, hpert_eq, ← hW_eq, hu_j]

end GeneralPerturbativeTransfer

end Papers.arxiv_2511_11137
