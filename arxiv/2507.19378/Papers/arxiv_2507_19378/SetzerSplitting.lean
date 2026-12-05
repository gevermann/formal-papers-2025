module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, "Plug and Play
   Splitting Techniques for Poisson Image Restoration", arXiv:2507.19378,
   https://arxiv.org/abs/2507.19378. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19378.AdmmSplitting
public import Papers.arxiv_2507_19378.KullbackLeiblerProx
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Three-Block Setzer Splitting and Deblurring Normal Matrix $H^\top H + 2 I$

This module formalizes the three-block variable-splitting reformulation and the closed-form
deblurring subproblem from Section 3 of Alessandro Benfenati, *Plug and
Play Splitting Techniques for Poisson Image Restoration* (`arXiv:2507.19378v2`):

- **Three-block Setzer splitting (`SplitBlockSpace`, `splitOp`, `splitShift`, `splitPhi`,
  `setzerPrimalObj`, `isSetzerPrimalMin_iff_isConstrainedSplitMin`)**:
  equivalence between the constrained Poisson restoration problem
  $\min_x \langle x, 0\rangle + \mathrm{KL}(Hx + b, g) + \beta R(x) + \iota_{\ge 0}(x)$ and
  three-block splitting $\min_{x,w} \varphi(w)$ subject to $(Hx, x, x) = (w_1 - b, w_2, w_3)$.
- **Normal matrix $H^\top H + 2 I$ and closed-form $x$-update (`deblurNormalMat`,
  `deblurNormalMat_isHermitian`, `deblurNormalMat_posDef`, `isUnit_deblurNormalMat`,
  `deblurStepX`, `isMin_xSubproblem_iff_eq_deblurStepX`, lines 264–271 & 303)**:
  proof that $H^\top H + 2 I$ is symmetric positive definite and invertible for every matrix
  $H \in \mathbb{R}^{m \times n}$, and that `deblurStepX` is the unique global minimizer of the
  quadratic $x$-subproblem.

- **Regularity & generalizations**: properness, epigraph convexity, and lower semicontinuity of
  `klPoissonEReal`, `charIndicator (nonnegOrthant n)`, and `splitPhi`; continuity of `deblurStepX`;
  and the linear-operator normal matrix $H^\top H + L^\top L + I$ (`deblurNormalMatWithOp`,
  line 263).

## Main declarations

- `SplitBlockSpace`, `mkSplitBlock`, `splitOp`, `splitShift`, `splitPhi`, `setzerPrimalObj`,
  `isSetzerPrimalMin_iff_isConstrainedSplitMin`.
- `deblurNormalMat`, `deblurNormalMat_isHermitian`, `deblurNormalMat_posDef`,
  `isUnit_deblurNormalMat`, `deblurStepX`, `continuous_deblurStepX`,
  `isMin_xSubproblem_iff_eq_deblurStepX`, `deblurNormalMatWithOp`,
  `deblurNormalMatWithOp_isHermitian`, `deblurNormalMatWithOp_posDef`,
  `isUnit_deblurNormalMatWithOp`, `deblurNormalMatWithOp_one`.
- `lowerSemicontinuous_charIndicator_nonnegOrthant`, `isProperPotential_klPoissonEReal`,
  `convex_epigraph_klPoissonEReal`, `lowerSemicontinuous_klPoissonEReal`,
  `isProperPotential_splitPhi`, `convex_epigraph_splitPhi`, `lowerSemicontinuous_splitPhi`.

## Source correspondence

- `\label{eq:VarProbSetzer}`, `\label{eq:augLagr}` (`PoissPnP.tex`, lines 246–263):
  `SplitBlockSpace`, `splitOp`, `splitShift`, `splitPhi`, `setzerPrimalObj`,
  `isSetzerPrimalMin_iff_isConstrainedSplitMin`, `deblurNormalMatWithOp`.
- Lines 264–271 & 303: `deblurNormalMat`, `deblurNormalMat_posDef`, `deblurStepX`,
  `continuous_deblurStepX`, `isMin_xSubproblem_iff_eq_deblurStepX`.
-/

public section

open Filter Set Real Matrix
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2507_19378

/-! ### Three-Block Splitting Space and Setzer Reformulation -/

section SetzerSplitting

/-- Three-block auxiliary Hilbert space $E_2 \times E_1 \times E_1$ equipped with the
$\ell^2$-product inner product (`PoissPnP.tex`, lines 250–258). -/
abbrev SplitBlockSpace (m n : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin m) ×
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))

/-- Construct a three-block vector `(w₁, w₂, w₃)` in `SplitBlockSpace m n`. -/
@[expose]
def mkSplitBlock {m n : ℕ} (w₁ : EuclideanSpace ℝ (Fin m))
    (w₂ w₃ : EuclideanSpace ℝ (Fin n)) : SplitBlockSpace m n :=
  WithLp.toLp 2 (w₁, WithLp.toLp 2 (w₂, w₃))

/-- First block `w₁ ∈ EuclideanSpace ℝ (Fin m)` (data-fidelity variable). -/
@[expose]
def splitBlock1 {m n : ℕ} (w : SplitBlockSpace m n) : EuclideanSpace ℝ (Fin m) :=
  w.ofLp.1

/-- Second block `w₂ ∈ EuclideanSpace ℝ (Fin n)` (regularization / denoiser variable). -/
@[expose]
def splitBlock2 {m n : ℕ} (w : SplitBlockSpace m n) : EuclideanSpace ℝ (Fin n) :=
  w.ofLp.2.ofLp.1

/-- Third block `w₃ ∈ EuclideanSpace ℝ (Fin n)` (nonnegative orthant variable). -/
@[expose]
def splitBlock3 {m n : ℕ} (w : SplitBlockSpace m n) : EuclideanSpace ℝ (Fin n) :=
  w.ofLp.2.ofLp.2

@[simp]
theorem splitBlock1_mkSplitBlock {m n : ℕ} (w₁ : EuclideanSpace ℝ (Fin m))
    (w₂ w₃ : EuclideanSpace ℝ (Fin n)) :
    splitBlock1 (mkSplitBlock w₁ w₂ w₃) = w₁ :=
  rfl

@[simp]
theorem splitBlock2_mkSplitBlock {m n : ℕ} (w₁ : EuclideanSpace ℝ (Fin m))
    (w₂ w₃ : EuclideanSpace ℝ (Fin n)) :
    splitBlock2 (mkSplitBlock w₁ w₂ w₃) = w₂ :=
  rfl

@[simp]
theorem splitBlock3_mkSplitBlock {m n : ℕ} (w₁ : EuclideanSpace ℝ (Fin m))
    (w₂ w₃ : EuclideanSpace ℝ (Fin n)) :
    splitBlock3 (mkSplitBlock w₁ w₂ w₃) = w₃ :=
  rfl

@[simp]
theorem mkSplitBlock_eta {m n : ℕ} (w : SplitBlockSpace m n) :
    mkSplitBlock (splitBlock1 w) (splitBlock2 w) (splitBlock3 w) = w :=
  rfl

theorem mkSplitBlock_add {m n : ℕ} (u₁ v₁ : EuclideanSpace ℝ (Fin m))
    (u₂ v₂ u₃ v₃ : EuclideanSpace ℝ (Fin n)) :
    mkSplitBlock u₁ u₂ u₃ + mkSplitBlock v₁ v₂ v₃ =
      mkSplitBlock (u₁ + v₁) (u₂ + v₂) (u₃ + v₃) :=
  rfl

theorem mkSplitBlock_sub {m n : ℕ} (u₁ v₁ : EuclideanSpace ℝ (Fin m))
    (u₂ v₂ u₃ v₃ : EuclideanSpace ℝ (Fin n)) :
    mkSplitBlock u₁ u₂ u₃ - mkSplitBlock v₁ v₂ v₃ =
      mkSplitBlock (u₁ - v₁) (u₂ - v₂) (u₃ - v₃) :=
  rfl

theorem mkSplitBlock_smul {m n : ℕ} (r : ℝ) (w₁ : EuclideanSpace ℝ (Fin m))
    (w₂ w₃ : EuclideanSpace ℝ (Fin n)) :
    r • mkSplitBlock w₁ w₂ w₃ = mkSplitBlock (r • w₁) (r • w₂) (r • w₃) :=
  rfl

theorem mkSplitBlock_zero (m n : ℕ) :
    mkSplitBlock (0 : EuclideanSpace ℝ (Fin m)) (0 : EuclideanSpace ℝ (Fin n)) 0 = 0 :=
  rfl

theorem mkSplitBlock_eq_zero_iff {m n : ℕ} (w₁ : EuclideanSpace ℝ (Fin m))
    (w₂ w₃ : EuclideanSpace ℝ (Fin n)) :
    mkSplitBlock w₁ w₂ w₃ = 0 ↔ w₁ = 0 ∧ w₂ = 0 ∧ w₃ = 0 := by
  simp [mkSplitBlock, Prod.mk_eq_zero]

/-- Squared Euclidean norm on `SplitBlockSpace m n` splits additively across the three blocks. -/
theorem norm_sq_mkSplitBlock {m n : ℕ} (w₁ : EuclideanSpace ℝ (Fin m))
    (w₂ w₃ : EuclideanSpace ℝ (Fin n)) :
    ‖mkSplitBlock w₁ w₂ w₃‖ ^ 2 = ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 + ‖w₃‖ ^ 2 := by
  simp [mkSplitBlock, WithLp.prod_norm_sq_eq_of_L2, add_assoc]

/-- Inner product on `SplitBlockSpace m n` splits additively across the three blocks. -/
theorem inner_mkSplitBlock {m n : ℕ} (u₁ v₁ : EuclideanSpace ℝ (Fin m))
    (u₂ v₂ u₃ v₃ : EuclideanSpace ℝ (Fin n)) :
    ⟪mkSplitBlock u₁ u₂ u₃, mkSplitBlock v₁ v₂ v₃⟫_ℝ =
      ⟪u₁, v₁⟫_ℝ + ⟪u₂, v₂⟫_ℝ + ⟪u₃, v₃⟫_ℝ := by
  rw [mkSplitBlock, mkSplitBlock, WithLp.prod_inner_apply, WithLp.prod_inner_apply, add_assoc]

/-- Stacked linear operator $M = (H^\top, I, I)^\top : \mathbb{R}^n \to \mathbb{R}^m \times
\mathbb{R}^n \times \mathbb{R}^n$ (`PoissPnP.tex`, line 250). -/
noncomputable def splitOp {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] SplitBlockSpace m n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ mkSplitBlock (Matrix.toEuclideanLin H x) x x
      map_add' := fun x y ↦ by simp [map_add, mkSplitBlock_add]
      map_smul' := fun r x ↦ by simp [map_smul, mkSplitBlock_smul] }

theorem splitOp_apply {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    splitOp H x = mkSplitBlock (Matrix.toEuclideanLin H x) x x := by
  rfl

/-- Affine shift $c = (b, 0, 0)$ encoding $H x = w_1 - b$, $x = w_2$, $x = w_3$
(`PoissPnP.tex`, lines 255–257). -/
@[expose]
def splitShift {m n : ℕ} (b : EuclideanSpace ℝ (Fin m)) : SplitBlockSpace m n :=
  mkSplitBlock b 0 0

theorem splitShift_def {m n : ℕ} (b : EuclideanSpace ℝ (Fin m)) :
    splitShift (n := n) b = mkSplitBlock b 0 0 :=
  rfl

/-- Separable three-block objective
$\varphi(w_1, w_2, w_3) = \mathrm{KL}(w_1, g) + \beta R(w_2) + \iota_{\ge 0}(w_3)$
(`PoissPnP.tex`, line 261). -/
noncomputable def splitPhi {m n : ℕ} (g : Fin m → ℝ) (β : ℝ)
    (R : EuclideanSpace ℝ (Fin n) → EReal) (w : SplitBlockSpace m n) : EReal :=
  klPoissonEReal g (splitBlock1 w).ofLp +
    (β : EReal) * R (splitBlock2 w) +
    VariationalAnalysis.charIndicator (nonnegOrthant n) (splitBlock3 w).ofLp

theorem splitPhi_def {m n : ℕ} (g : Fin m → ℝ) (β : ℝ)
    (R : EuclideanSpace ℝ (Fin n) → EReal) (w : SplitBlockSpace m n) :
    splitPhi g β R w =
      klPoissonEReal g (splitBlock1 w).ofLp +
        (β : EReal) * R (splitBlock2 w) +
        VariationalAnalysis.charIndicator (nonnegOrthant n) (splitBlock3 w).ofLp := by
  rfl

/-- Direct Setzer primal objective (`\label{eq:VarProbSetzer}`, line 248):
$\langle x, 0\rangle + \mathrm{KL}(Hx + b, g) + \beta R(x) + \iota_{\ge 0}(x)$. -/
noncomputable def setzerPrimalObj {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (g : Fin m → ℝ) (b : EuclideanSpace ℝ (Fin m)) (β : ℝ)
    (R : EuclideanSpace ℝ (Fin n) → EReal) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  (((⟪x, (0 : EuclideanSpace ℝ (Fin n))⟫_ℝ : ℝ)) : EReal) +
    klPoissonEReal g (Matrix.toEuclideanLin H x + b).ofLp +
    (β : EReal) * R x +
    VariationalAnalysis.charIndicator (nonnegOrthant n) x.ofLp

/-- Equivalence between global minimization of the direct Setzer objective
(`setzerPrimalObj`) and the three-block constrained splitting
formulation (`IsConstrainedSplitMin`). -/
theorem isSetzerPrimalMin_iff_isConstrainedSplitMin {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) ℝ) (g : Fin m → ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β : ℝ)
    (R : EuclideanSpace ℝ (Fin n) → EReal) (xStar : EuclideanSpace ℝ (Fin n)) :
    (∀ x : EuclideanSpace ℝ (Fin n),
      setzerPrimalObj H g b β R xStar ≤ setzerPrimalObj H g b β R x) ↔
      IsConstrainedSplitMin (fun _ ↦ (0 : EReal)) 1 (splitPhi g β R)
        (splitOp H) (splitShift b) xStar
        (mkSplitBlock (Matrix.toEuclideanLin H xStar + b) xStar xStar) := by
  have hfeas_star :
      splitOp H xStar - mkSplitBlock (Matrix.toEuclideanLin H xStar + b) xStar xStar +
        splitShift b = 0 := by
    rw [splitOp_apply, splitShift_def, mkSplitBlock_sub, mkSplitBlock_add,
      mkSplitBlock_eq_zero_iff]
    refine ⟨?_, ?_, ?_⟩ <;> abel
  have hobj_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      setzerPrimalObj H g b β R x =
        (0 : EReal) + (1 : EReal) *
          splitPhi g β R (mkSplitBlock (Matrix.toEuclideanLin H x + b) x x) := by
    intro x
    simp [setzerPrimalObj, splitPhi]
  constructor
  · intro hmin
    refine ⟨hfeas_star, fun u w hfeas ↦ ?_⟩
    rw [splitOp_apply, splitShift_def, ← mkSplitBlock_eta w, mkSplitBlock_sub,
      mkSplitBlock_add, mkSplitBlock_eq_zero_iff] at hfeas
    have hw1 : splitBlock1 w = Matrix.toEuclideanLin H u + b := by
      calc splitBlock1 w = splitBlock1 w + (Matrix.toEuclideanLin H u - splitBlock1 w + b) := by
            rw [hfeas.1, add_zero]
        _ = Matrix.toEuclideanLin H u + b := by abel
    have hw2 : splitBlock2 w = u := by
      calc splitBlock2 w = splitBlock2 w + (u - splitBlock2 w + 0) := by
            rw [hfeas.2.1, add_zero]
        _ = u := by abel
    have hw3 : splitBlock3 w = u := by
      calc splitBlock3 w = splitBlock3 w + (u - splitBlock3 w + 0) := by
            rw [hfeas.2.2, add_zero]
        _ = u := by abel
    have hw_eq : w = mkSplitBlock (Matrix.toEuclideanLin H u + b) u u := by
      rw [← mkSplitBlock_eta w, hw1, hw2, hw3]
    dsimp only
    rw [EReal.coe_one, ← hobj_eq xStar, hw_eq, ← hobj_eq u]
    exact hmin u
  · intro ⟨_, hopt⟩ u
    rw [hobj_eq xStar, hobj_eq u]
    refine hopt u (mkSplitBlock (Matrix.toEuclideanLin H u + b) u u) ?_
    rw [splitOp_apply, splitShift_def, mkSplitBlock_sub, mkSplitBlock_add,
      mkSplitBlock_eq_zero_iff]
    refine ⟨?_, ?_, ?_⟩ <;> abel

/-! ### Normal Matrix $H^\top H + 2 I$ and Closed-Form $x$-Update (`PoissPnP.tex`, lines 267–271) -/

/-- Normal system matrix $H^\top H + 2 I \in \mathbb{R}^{n \times n}$ governing the
deblurring subproblem (`PoissPnP.tex`, lines 269 & 303). -/
noncomputable def deblurNormalMat {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Hᵀ * H + (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- `deblurNormalMat H` is Hermitian (symmetric). -/
theorem deblurNormalMat_isHermitian {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) :
    (deblurNormalMat H).IsHermitian := by
  simp [Matrix.IsHermitian, deblurNormalMat]

/-- `deblurNormalMat H` is strictly positive definite for **every** matrix `H`, since
$v^\top (H^\top H + 2 I) v = \|H v\|_2^2 + 2 \|v\|_2^2 > 0$ for all $v \ne 0$. -/
theorem deblurNormalMat_posDef {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) :
    (deblurNormalMat H).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨deblurNormalMat_isHermitian H, fun v hv ↦ ?_⟩
  have hquad : star v ⬝ᵥ (deblurNormalMat H *ᵥ v) =
      (H *ᵥ v) ⬝ᵥ (H *ᵥ v) + 2 * (v ⬝ᵥ v) := by
    rw [deblurNormalMat, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_smul, star_trivial, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      smul_eq_mul]
  rw [hquad]
  have h1 : 0 ≤ (H *ᵥ v) ⬝ᵥ (H *ᵥ v) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((H *ᵥ v) i)
  have h2_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  have h2_ne : v ⬝ᵥ v ≠ 0 := by
    intro h0
    apply hv
    ext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (v j))).mp h0
      i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  have h2 : 0 < v ⬝ᵥ v := lt_of_le_of_ne h2_nn (Ne.symm h2_ne)
  linarith

/-- `deblurNormalMat H` is nonsingular (`IsUnit`) for every matrix `H`. -/
theorem isUnit_deblurNormalMat {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) :
    IsUnit (deblurNormalMat H) :=
  (deblurNormalMat_posDef H).isUnit

/-- Closed-form $x$-subproblem update (`PoissPnP.tex`, line 303 with exact shift `w₁ - lam₁ - b`):
$(H^\top H + 2 I)^{-1}(H^\top (w_1 - \lambda_1 - b) + (w_2 - \lambda_2) + (w_3 - \lambda_3))$. -/
noncomputable def deblurStepX {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (b w₁ lam₁ : EuclideanSpace ℝ (Fin m))
    (w₂ w₃ lam₂ lam₃ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 ((deblurNormalMat H)⁻¹ *ᵥ
    (Hᵀ *ᵥ (w₁.ofLp - lam₁.ofLp - b.ofLp) +
      (w₂.ofLp - lam₂.ofLp) + (w₃.ofLp - lam₃.ofLp)))

/-- Definitional unfolding of `deblurStepX`. -/
theorem deblurStepX_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (b w₁ lam₁ : EuclideanSpace ℝ (Fin m))
    (w₂ w₃ lam₂ lam₃ : EuclideanSpace ℝ (Fin n)) :
    deblurStepX H b w₁ lam₁ w₂ w₃ lam₂ lam₃ =
      WithLp.toLp 2 ((deblurNormalMat H)⁻¹ *ᵥ
        (Hᵀ *ᵥ (w₁.ofLp - lam₁.ofLp - b.ofLp) +
          (w₂.ofLp - lam₂.ofLp) + (w₃.ofLp - lam₃.ofLp))) := by
  rfl

/-- Shifting multipliers into `w - lam` leaves `deblurStepX` unchanged. -/
theorem deblurStepX_zero_lam {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (b w₁ lam₁ : EuclideanSpace ℝ (Fin m))
    (w₂ w₃ lam₂ lam₃ : EuclideanSpace ℝ (Fin n)) :
    deblurStepX H b (w₁ - lam₁) 0 (w₂ - lam₂) (w₃ - lam₃) 0 0 =
      deblurStepX H b w₁ lam₁ w₂ w₃ lam₂ lam₃ := by
  simp [deblurStepX_def]

/-- Characteristic normal equation satisfied by `deblurStepX`. -/
theorem deblurNormalMat_mulVec_deblurStepX {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (b w₁ lam₁ : EuclideanSpace ℝ (Fin m))
    (w₂ w₃ lam₂ lam₃ : EuclideanSpace ℝ (Fin n)) :
    deblurNormalMat H *ᵥ (deblurStepX H b w₁ lam₁ w₂ w₃ lam₂ lam₃).ofLp =
      Hᵀ *ᵥ (w₁.ofLp - lam₁.ofLp - b.ofLp) +
        (w₂.ofLp - lam₂.ofLp) + (w₃.ofLp - lam₃.ofLp) := by
  rw [deblurStepX, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv (deblurNormalMat H)
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_deblurNormalMat H)),
    one_mulVec]

/-- **Unique closed-form quadratic minimization (`PoissPnP.tex`, lines 264–271)**:
for `0 < γ`, `xNext` globally minimizes the `x`-subproblem of Algorithm 3 / Algorithm 4 if and
only if `xNext = deblurStepX H b w₁ lam₁ w₂ w₃ lam₂ lam₃`. -/
theorem isMin_xSubproblem_iff_eq_deblurStepX {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (b w₁ lam₁ : EuclideanSpace ℝ (Fin m))
    (w₂ w₃ lam₂ lam₃ : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ)
    (xNext : EuclideanSpace ℝ (Fin n)) :
    (∀ u : EuclideanSpace ℝ (Fin n),
      (1 / (2 * γ)) *
          ‖splitOp H xNext - mkSplitBlock w₁ w₂ w₃ +
            mkSplitBlock lam₁ lam₂ lam₃ + splitShift b‖ ^ 2 ≤
        (1 / (2 * γ)) *
          ‖splitOp H u - mkSplitBlock w₁ w₂ w₃ +
            mkSplitBlock lam₁ lam₂ lam₃ + splitShift b‖ ^ 2) ↔
      xNext = deblurStepX H b w₁ lam₁ w₂ w₃ lam₂ lam₃ := by
  have hcoef_pos : 0 < 1 / (2 * γ) := one_div_pos.mpr (by positivity)
  set xStar := deblurStepX H b w₁ lam₁ w₂ w₃ lam₂ lam₃
  set r₁ : EuclideanSpace ℝ (Fin m) := w₁ - lam₁ - b
  set r₂ : EuclideanSpace ℝ (Fin n) := w₂ - lam₂
  set r₃ : EuclideanSpace ℝ (Fin n) := w₃ - lam₃
  have hnorm_expand : ∀ u : EuclideanSpace ℝ (Fin n),
      ‖splitOp H u - mkSplitBlock w₁ w₂ w₃ +
          mkSplitBlock lam₁ lam₂ lam₃ + splitShift b‖ ^ 2 =
        ‖Matrix.toEuclideanLin H u - r₁‖ ^ 2 + ‖u - r₂‖ ^ 2 + ‖u - r₃‖ ^ 2 := by
    intro u
    rw [splitOp_apply, splitShift_def, mkSplitBlock_sub, mkSplitBlock_add, mkSplitBlock_add,
      norm_sq_mkSplitBlock]
    congr 1
    · congr 1
      · congr 1; dsimp only [r₁]; abel_nf
      · congr 1; dsimp only [r₂]; abel_nf
    · congr 1; dsimp only [r₃]; abel_nf
  have horth : ∀ d : EuclideanSpace ℝ (Fin n),
      ⟪Matrix.toEuclideanLin H xStar - r₁, Matrix.toEuclideanLin H d⟫_ℝ +
        ⟪xStar - r₂, d⟫_ℝ + ⟪xStar - r₃, d⟫_ℝ = 0 := by
    intro d
    have hdot :
        ⟪Matrix.toEuclideanLin H xStar - r₁, Matrix.toEuclideanLin H d⟫_ℝ +
          ⟪xStar - r₂, d⟫_ℝ + ⟪xStar - r₃, d⟫_ℝ =
        d.ofLp ⬝ᵥ (deblurNormalMat H *ᵥ xStar.ofLp -
          (Hᵀ *ᵥ r₁.ofLp + r₂.ofLp + r₃.ofLp)) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_sub]
      change (H *ᵥ d.ofLp) ⬝ᵥ (H *ᵥ xStar.ofLp - r₁.ofLp) +
          d.ofLp ⬝ᵥ (xStar.ofLp - r₂.ofLp) + d.ofLp ⬝ᵥ (xStar.ofLp - r₃.ofLp) =
        d.ofLp ⬝ᵥ (deblurNormalMat H *ᵥ xStar.ofLp - (Hᵀ *ᵥ r₁.ofLp + r₂.ofLp + r₃.ofLp))
      simp only [deblurNormalMat, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec,
        dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_mulVec,
        vecMul_transpose]
      rw [dotProduct_comm (H *ᵥ d.ofLp) r₁.ofLp,
        dotProduct_comm d.ofLp xStar.ofLp,
        dotProduct_comm d.ofLp r₂.ofLp,
        dotProduct_comm d.ofLp r₃.ofLp]
      ring
    rw [hdot, deblurNormalMat_mulVec_deblurStepX]
    dsimp only [r₁, r₂, r₃]
    simp only [WithLp.ofLp_sub]
    rw [sub_self, dotProduct_zero]
  have hquad_id : ∀ u : EuclideanSpace ℝ (Fin n),
      ‖splitOp H u - mkSplitBlock w₁ w₂ w₃ +
          mkSplitBlock lam₁ lam₂ lam₃ + splitShift b‖ ^ 2 =
        ‖splitOp H xStar - mkSplitBlock w₁ w₂ w₃ +
          mkSplitBlock lam₁ lam₂ lam₃ + splitShift b‖ ^ 2 +
        (‖Matrix.toEuclideanLin H (u - xStar)‖ ^ 2 + 2 * ‖u - xStar‖ ^ 2) := by
    intro u
    rw [hnorm_expand u, hnorm_expand xStar]
    set d : EuclideanSpace ℝ (Fin n) := u - xStar
    have hu1 : Matrix.toEuclideanLin H u - r₁ =
        (Matrix.toEuclideanLin H xStar - r₁) + Matrix.toEuclideanLin H d := by
      dsimp only [d]; rw [map_sub]; abel
    have hu2 : u - r₂ = (xStar - r₂) + d := by dsimp only [d]; abel
    have hu3 : u - r₃ = (xStar - r₃) + d := by dsimp only [d]; abel
    rw [hu1, hu2, hu3, norm_add_sq_real, norm_add_sq_real, norm_add_sq_real]
    have ho := horth d
    linarith
  constructor
  · intro hmin
    have hle := hmin xStar
    rw [mul_le_mul_iff_right₀ hcoef_pos, hquad_id xNext] at hle
    have h1 : 0 ≤ ‖Matrix.toEuclideanLin H (xNext - xStar)‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ‖xNext - xStar‖ ^ 2 := sq_nonneg _
    have hd0 : ‖xNext - xStar‖ ^ 2 = 0 := by linarith
    rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hd0
    exact hd0
  · rintro rfl u
    rw [mul_le_mul_iff_right₀ hcoef_pos, hquad_id u]
    have h1 : 0 ≤ ‖Matrix.toEuclideanLin H (u - xStar)‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ‖u - xStar‖ ^ 2 := sq_nonneg _
    linarith

private lemma continuous_splitBlock1 (m n : ℕ) : Continuous (splitBlock1 (m := m) (n := n)) :=
  WithLp.continuous_fst 2 _ _
private lemma continuous_splitBlock2 (m n : ℕ) : Continuous (splitBlock2 (m := m) (n := n)) :=
  (WithLp.continuous_fst 2 _ _).comp (WithLp.continuous_snd 2 _ _)
private lemma continuous_splitBlock3 (m n : ℕ) : Continuous (splitBlock3 (m := m) (n := n)) :=
  (WithLp.continuous_snd 2 _ _).comp (WithLp.continuous_snd 2 _ _)

/-- The closed-form `x`-subproblem update `deblurStepX H b` depends continuously on `(w, lam)`. -/
theorem continuous_deblurStepX {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    Continuous (fun p : SplitBlockSpace m n × SplitBlockSpace m n ↦
      deblurStepX H b (splitBlock1 p.1) (splitBlock1 p.2)
        (splitBlock2 p.1) (splitBlock3 p.1) (splitBlock2 p.2) (splitBlock3 p.2)) := by
  have h1 := (PiLp.continuous_ofLp 2 fun _ : Fin m ↦ ℝ).comp (continuous_splitBlock1 m n)
  have h2 := (PiLp.continuous_ofLp 2 fun _ : Fin n ↦ ℝ).comp (continuous_splitBlock2 m n)
  have h3 := (PiLp.continuous_ofLp 2 fun _ : Fin n ↦ ℝ).comp (continuous_splitBlock3 m n)
  refine (PiLp.continuous_toLp 2 fun _ : Fin n ↦ ℝ).comp
    ((Matrix.mulVecLin (deblurNormalMat H)⁻¹).continuous_of_finiteDimensional.comp ?_)
  exact ((((Matrix.mulVecLin Hᵀ).continuous_of_finiteDimensional.comp
    (((h1.comp continuous_fst).sub (h1.comp continuous_snd)).sub continuous_const)).add
    ((h2.comp continuous_fst).sub (h2.comp continuous_snd))).add
    ((h3.comp continuous_fst).sub (h3.comp continuous_snd)))

/-! ### Linear-Operator Regularization Generalization (`PoissPnP.tex`, line 263) -/

/-- Normal system matrix $H^\top H + L^\top L + I \in \mathbb{R}^{n \times n}$ when the
regularization encompasses a linear operator $L \in \mathbb{R}^{p \times n}$ (`PoissPnP.tex`,
line 263). -/
noncomputable def deblurNormalMatWithOp {m n p : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Hᵀ * H + Lᵀ * L + (1 : Matrix (Fin n) (Fin n) ℝ)

/-- `deblurNormalMatWithOp H L` is Hermitian (symmetric). -/
theorem deblurNormalMatWithOp_isHermitian {m n p : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) : (deblurNormalMatWithOp H L).IsHermitian := by
  simp [Matrix.IsHermitian, deblurNormalMatWithOp]

/-- `deblurNormalMatWithOp H L` is strictly positive definite for all matrices `H` and `L`. -/
theorem deblurNormalMatWithOp_posDef {m n p : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) : (deblurNormalMatWithOp H L).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨deblurNormalMatWithOp_isHermitian H L, fun v hv ↦ ?_⟩
  have hquad : star v ⬝ᵥ (deblurNormalMatWithOp H L *ᵥ v) =
      (H *ᵥ v) ⬝ᵥ (H *ᵥ v) + (L *ᵥ v) ⬝ᵥ (L *ᵥ v) + (v ⬝ᵥ v) := by
    simp only [deblurNormalMatWithOp, add_mulVec, one_mulVec, dotProduct_add,
      star_trivial, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [hquad]
  have h1 : 0 ≤ (H *ᵥ v) ⬝ᵥ (H *ᵥ v) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((H *ᵥ v) i)
  have h2 : 0 ≤ (L *ᵥ v) ⬝ᵥ (L *ᵥ v) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((L *ᵥ v) i)
  have h3_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  have h3_ne : v ⬝ᵥ v ≠ 0 := by
    intro h0
    apply hv
    ext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (v j))).mp h0
      i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  have h3 : 0 < v ⬝ᵥ v := lt_of_le_of_ne h3_nn (Ne.symm h3_ne)
  linarith

/-- `deblurNormalMatWithOp H L` is nonsingular (`IsUnit`) for all matrices `H` and `L`. -/
theorem isUnit_deblurNormalMatWithOp {m n p : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) : IsUnit (deblurNormalMatWithOp H L) :=
  (deblurNormalMatWithOp_posDef H L).isUnit

/-- When $L = I$, `deblurNormalMatWithOp H 1` reduces to `deblurNormalMat H` ($H^\top H + 2 I$). -/
theorem deblurNormalMatWithOp_one {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) :
    deblurNormalMatWithOp H (1 : Matrix (Fin n) (Fin n) ℝ) = deblurNormalMat H := by
  simp [deblurNormalMatWithOp, deblurNormalMat, two_smul, add_assoc]

/-! ### Regularity of `nonnegOrthant`, `klPoissonEReal`, and `splitPhi` -/

private lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma ereal_sum_ne_bot {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact EReal.add_ne_bot_iff.mpr ⟨hf a (Finset.mem_insert_self a s),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

private lemma lowerSemicontinuous_ereal_sum {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → EReal)
    (hf_bot : ∀ i ∈ s, ∀ x, f i x ≠ ⊥) (hf : ∀ i ∈ s, LowerSemicontinuous (f i)) :
    LowerSemicontinuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const (y := (0 : EReal))).lowerSemicontinuous
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      refine (hf a (Finset.mem_insert_self a s)).add'
        (ih (fun i hi ↦ hf_bot i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))) fun x ↦ EReal.continuousAt_add
          (.inr (ereal_sum_ne_bot s (fun i ↦ f i x)
            fun i hi ↦ hf_bot i (Finset.mem_insert_of_mem hi) x))
          (.inl (hf_bot a (Finset.mem_insert_self a s) x))

/-- The characteristic indicator $\iota_{\ge 0}$ of the nonnegative orthant is lower
semicontinuous. -/
theorem lowerSemicontinuous_charIndicator_nonnegOrthant (n : ℕ) :
    LowerSemicontinuous (VariationalAnalysis.charIndicator (nonnegOrthant n)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  induction y using EReal.rec with
  | bot =>
      convert isClosed_empty; ext v; simp [VariationalAnalysis.charIndicator_ne_bot]
  | coe r =>
      by_cases hr : 0 ≤ r
      · convert isClosed_nonnegOrthant n; ext v; by_cases hv : v ∈ nonnegOrthant n
        · simp [hv, hr]
        · simp [hv, not_le.mpr (EReal.coe_lt_top r)]
      · convert isClosed_empty; ext v; by_cases hv : v ∈ nonnegOrthant n
        · simp [VariationalAnalysis.charIndicator_of_mem hv, hr]
        · simp [VariationalAnalysis.charIndicator_of_notMem hv, not_le.mpr (EReal.coe_lt_top r)]
  | top =>
      convert isClosed_univ; ext v; simp

/-- The extended-real Poisson KL divergence `klPoissonEReal g` is a proper potential. -/
theorem isProperPotential_klPoissonEReal {m : ℕ} (g : Fin m → ℝ) :
    VariationalAnalysis.IsProperPotential (klPoissonEReal g) := by
  rw [VariationalAnalysis.isProperPotential_iff]
  refine ⟨fun u ↦ klPoissonEReal_ne_bot g u, fun _ ↦ 1, ?_⟩
  rw [klPoissonEReal_of_pos (fun _ ↦ zero_lt_one)]; exact EReal.coe_ne_top _

private lemma klPoissonEReal_toReal_sum_le {m : ℕ} {g u : Fin m → ℝ} {t : ℝ}
    (h : klPoissonEReal g u ≤ (t : EReal)) :
    (∀ i, klScalarEReal (g i) (u i) ≠ ⊤) ∧
      ∑ i : Fin m, (klScalarEReal (g i) (u i)).toReal ≤ t := by
  have hi : ∀ i : Fin m, klScalarEReal (g i) (u i) ≠ ⊤ := fun i htop ↦ absurd (by
    rwa [klPoissonEReal_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), htop,
      EReal.top_add_of_ne_bot (ereal_sum_ne_bot _ _ fun j _ ↦ klScalarEReal_ne_bot _ _)] at h)
    (not_le_of_gt (EReal.coe_lt_top _))
  refine ⟨hi, ?_⟩
  rw [klPoissonEReal_def] at h
  have hcoe : ∑ i : Fin m, klScalarEReal (g i) (u i) =
      ((∑ i : Fin m, (klScalarEReal (g i) (u i)).toReal : ℝ) : EReal) := by
    rw [ereal_coe_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (EReal.coe_toReal (hi i) (klScalarEReal_ne_bot _ _)).symm
  rwa [hcoe, EReal.coe_le_coe_iff] at h

/-- For `0 ≤ g`, the epigraph of `klPoissonEReal g` is convex. -/
theorem convex_epigraph_klPoissonEReal {m : ℕ} {g : Fin m → ℝ} (hg : ∀ i, 0 ≤ g i) :
    Convex ℝ {r : (Fin m → ℝ) × ℝ | klPoissonEReal g r.1 ≤ (r.2 : EReal)} := by
  intro p hp q hq a b_sc ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hp hq ⊢
  obtain ⟨hp_i, hp_sum⟩ := klPoissonEReal_toReal_sum_le hp
  obtain ⟨hq_i, hq_sum⟩ := klPoissonEReal_toReal_sum_le hq
  rw [klPoissonEReal_def]
  calc ∑ i : Fin m, klScalarEReal (g i) (a * p.1 i + b_sc * q.1 i)
      ≤ ∑ i : Fin m, ((a * (klScalarEReal (g i) (p.1 i)).toReal +
          b_sc * (klScalarEReal (g i) (q.1 i)).toReal : ℝ) : EReal) :=
        Finset.sum_le_sum fun i _ ↦ by
          simpa only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
            Prod.smul_snd, smul_eq_mul] using convex_epigraph_klScalarEReal (hg i)
            (x := (p.1 i, (klScalarEReal (g i) (p.1 i)).toReal))
            (y := (q.1 i, (klScalarEReal (g i) (q.1 i)).toReal))
            (EReal.coe_toReal (hp_i i) (klScalarEReal_ne_bot _ _)).ge
            (EReal.coe_toReal (hq_i i) (klScalarEReal_ne_bot _ _)).ge ha hb hab
    _ = ((a * ∑ i : Fin m, (klScalarEReal (g i) (p.1 i)).toReal +
          b_sc * ∑ i : Fin m, (klScalarEReal (g i) (q.1 i)).toReal : ℝ) : EReal) := by
        rw [← ereal_coe_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    _ ≤ ((a * p.2 + b_sc * q.2 : ℝ) : EReal) := by rw [EReal.coe_le_coe_iff]; nlinarith

/-- For `0 ≤ g`, `klPoissonEReal g` is lower semicontinuous. -/
theorem lowerSemicontinuous_klPoissonEReal {m : ℕ} {g : Fin m → ℝ} (hg : ∀ i, 0 ≤ g i) :
    LowerSemicontinuous (klPoissonEReal g) := by
  rw [show klPoissonEReal g = fun u ↦ ∑ i, klScalarEReal (g i) (u i) from
    funext (klPoissonEReal_def g)]
  refine lowerSemicontinuous_ereal_sum Finset.univ
    (fun i (u : Fin m → ℝ) ↦ klScalarEReal (g i) (u i))
    (fun i _ u ↦ klScalarEReal_ne_bot (g i) (u i)) fun i _ ↦
      LowerSemicontinuous.comp (f := klScalarEReal (g i)) ?_ (continuous_apply i)
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  induction y using EReal.rec with
  | bot =>
      convert isClosed_empty; ext w; simp [klScalarEReal_ne_bot]
  | coe r =>
      rcases eq_or_lt_of_le (hg i) with hgi0 | hgi_pos
      · convert isClosed_Icc (a := (0 : ℝ)) (b := r)
        ext w; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Icc, ← hgi0]
        by_cases hw0 : 0 ≤ w
        · rw [klScalarEReal_zero_of_nonneg hw0, EReal.coe_le_coe_iff]
          exact ⟨fun hwr ↦ ⟨hw0, hwr⟩, fun h ↦ h.2⟩
        · simp [klScalarEReal_def, hw0, not_le.mpr (EReal.coe_lt_top r)]
      · set c : ℝ := g i * Real.exp (-((|r| + g i + 1) / g i))
        have hc_pos : 0 < c := mul_pos hgi_pos (Real.exp_pos _)
        have heq : klScalarEReal (g i) ⁻¹' Set.Iic (r : EReal) =
            Set.Ici c ∩ {w : ℝ | Optimization.klDivergenceScalar (g i) w ≤ r} := by
          ext w; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq,
            Set.mem_inter_iff, Set.mem_Ici]
          refine ⟨fun hw ↦ ?_, fun ⟨hcw, hw⟩ ↦ by
            rwa [klScalarEReal_of_pos (lt_of_lt_of_le hc_pos hcw), EReal.coe_le_coe_iff]⟩
          have hw_pos : 0 < w := by
            by_contra hle; push Not at hle
            simp [klScalarEReal_def, hgi_pos.ne', not_lt.mpr hle,
              not_le.mpr (EReal.coe_lt_top r)] at hw
          rw [klScalarEReal_of_pos hw_pos, EReal.coe_le_coe_iff] at hw
          refine ⟨?_, hw⟩
          by_contra hlt; push Not at hlt
          have hlog := Real.log_lt_log (div_pos hgi_pos hc_pos)
            (div_lt_div_of_pos_left hgi_pos hw_pos hlt)
          have hgc : g i / c = Real.exp ((|r| + g i + 1) / g i) := by
            dsimp only [c]
            rw [div_mul_eq_div_div, div_self hgi_pos.ne', one_div, Real.exp_neg, inv_inv]
          rw [hgc, Real.log_exp] at hlog
          have hm := mul_lt_mul_of_pos_left hlog hgi_pos
          rw [mul_div_cancel₀ _ hgi_pos.ne'] at hm
          change g i * Real.log (g i / w) + w - g i ≤ r at hw
          linarith [le_abs_self r]
        rw [heq]
        exact isClosed_Ici.isClosed_le ((Optimization.continuousOn_klDivergenceScalar_right
          (hg i)).mono fun w (hw : c ≤ w) ↦ lt_of_lt_of_le hc_pos hw) continuousOn_const
  | top =>
      convert isClosed_univ; ext w; simp

/-- If `β R` is a proper potential, then `1 * splitPhi g β R` is a proper potential. -/
theorem isProperPotential_splitPhi {m n : ℕ} {g : Fin m → ℝ} {β : ℝ}
    {R : EuclideanSpace ℝ (Fin n) → EReal}
    (hR_prop : VariationalAnalysis.IsProperPotential (fun z ↦ (β : EReal) * R z)) :
    VariationalAnalysis.IsProperPotential
      (fun w : SplitBlockSpace m n ↦ (1 : EReal) * splitPhi g β R w) := by
  rw [VariationalAnalysis.isProperPotential_iff]
  refine ⟨fun w ↦ ?_, ?_⟩
  · rw [one_mul, splitPhi_def]
    exact EReal.add_ne_bot_iff.mpr ⟨EReal.add_ne_bot_iff.mpr
      ⟨klPoissonEReal_ne_bot g _, hR_prop.1 _⟩, VariationalAnalysis.charIndicator_ne_bot _ _⟩
  · obtain ⟨z₀, hz₀⟩ := hR_prop.2
    refine ⟨mkSplitBlock (WithLp.toLp 2 fun _ ↦ 1) z₀ 0, ?_⟩
    rw [one_mul, splitPhi_def, splitBlock1_mkSplitBlock, splitBlock2_mkSplitBlock,
      splitBlock3_mkSplitBlock, WithLp.ofLp_toLp, klPoissonEReal_of_pos (fun _ ↦ zero_lt_one),
      VariationalAnalysis.charIndicator_of_mem (show (0 : EuclideanSpace ℝ (Fin n)).ofLp ∈
        nonnegOrthant n from fun _ ↦ le_rfl)]
    exact EReal.add_ne_top (EReal.add_ne_top (EReal.coe_ne_top _) hz₀) (EReal.coe_ne_top _)

private lemma splitPhi_le_coe_parts {m n : ℕ} {g : Fin m → ℝ} {β : ℝ}
    {R : EuclideanSpace ℝ (Fin n) → EReal}
    (hR_prop : VariationalAnalysis.IsProperPotential (fun z ↦ (β : EReal) * R z))
    {w : SplitBlockSpace m n} {t : ℝ}
    (h : klPoissonEReal g (splitBlock1 w).ofLp + (β : EReal) * R (splitBlock2 w) +
      VariationalAnalysis.charIndicator (nonnegOrthant n) (splitBlock3 w).ofLp ≤ (t : EReal)) :
    klPoissonEReal g (splitBlock1 w).ofLp ≠ ⊤ ∧ (β : EReal) * R (splitBlock2 w) ≠ ⊤ ∧
      (splitBlock3 w).ofLp ∈ nonnegOrthant n ∧
      (klPoissonEReal g (splitBlock1 w).ofLp).toReal +
        ((β : EReal) * R (splitBlock2 w)).toReal ≤ t := by
  have h1 : klPoissonEReal g (splitBlock1 w).ofLp ≠ ⊤ := fun htop ↦ absurd (by
    rwa [htop, EReal.top_add_of_ne_bot (hR_prop.1 _),
      EReal.top_add_of_ne_bot (VariationalAnalysis.charIndicator_ne_bot _ _)] at h)
    (not_le_of_gt (EReal.coe_lt_top _))
  have h2 : (β : EReal) * R (splitBlock2 w) ≠ ⊤ := fun htop ↦ absurd (by
    rwa [htop, EReal.add_top_of_ne_bot (klPoissonEReal_ne_bot g _),
      EReal.top_add_of_ne_bot (VariationalAnalysis.charIndicator_ne_bot _ _)] at h)
    (not_le_of_gt (EReal.coe_lt_top _))
  have h3 : (splitBlock3 w).ofLp ∈ nonnegOrthant n := by
    by_contra hmem
    exact absurd (by rwa [VariationalAnalysis.charIndicator_of_notMem hmem,
      EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr
        ⟨klPoissonEReal_ne_bot g _, hR_prop.1 _⟩)] at h) (not_le_of_gt (EReal.coe_lt_top _))
  refine ⟨h1, h2, h3, ?_⟩
  rwa [VariationalAnalysis.charIndicator_of_mem h3, add_zero,
    ← EReal.coe_toReal h1 (klPoissonEReal_ne_bot g _),
    ← EReal.coe_toReal h2 (hR_prop.1 _), ← EReal.coe_add, EReal.coe_le_coe_iff] at h

/-- For `0 ≤ g` and proper convex `β R`, the epigraph of `1 * splitPhi g β R` is convex. -/
theorem convex_epigraph_splitPhi {m n : ℕ} {g : Fin m → ℝ} (hg : ∀ i, 0 ≤ g i) {β : ℝ}
    {R : EuclideanSpace ℝ (Fin n) → EReal}
    (hR_prop : VariationalAnalysis.IsProperPotential (fun z ↦ (β : EReal) * R z))
    (hR_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ |
      (β : EReal) * R q.1 ≤ (q.2 : EReal)}) :
    Convex ℝ {p : SplitBlockSpace m n × ℝ |
      (1 : EReal) * splitPhi g β R p.1 ≤ (p.2 : EReal)} := by
  intro p hp q hq a b_sc ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, one_mul, splitPhi_def] at hp hq ⊢
  obtain ⟨hp1, hp2, hp3, hsum_p⟩ := splitPhi_le_coe_parts hR_prop hp
  obtain ⟨hq1, hq2, hq3, hsum_q⟩ := splitPhi_le_coe_parts hR_prop hq
  have hconv1 := convex_epigraph_klPoissonEReal hg
    (x := ((splitBlock1 p.1).ofLp, (klPoissonEReal g (splitBlock1 p.1).ofLp).toReal))
    (y := ((splitBlock1 q.1).ofLp, (klPoissonEReal g (splitBlock1 q.1).ofLp).toReal))
    (EReal.coe_toReal hp1 (klPoissonEReal_ne_bot g _)).ge
    (EReal.coe_toReal hq1 (klPoissonEReal_ne_bot g _)).ge ha hb hab
  have hconv2 := hR_conv
    (x := (splitBlock2 p.1, ((β : EReal) * R (splitBlock2 p.1)).toReal))
    (y := (splitBlock2 q.1, ((β : EReal) * R (splitBlock2 q.1)).toReal))
    (EReal.coe_toReal hp2 (hR_prop.1 _)).ge
    (EReal.coe_toReal hq2 (hR_prop.1 _)).ge ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hconv1 hconv2
  have hmem3 : (splitBlock3 (a • p.1 + b_sc • q.1)).ofLp ∈ nonnegOrthant n :=
    convex_nonnegOrthant n hp3 hq3 ha hb hab
  rw [VariationalAnalysis.charIndicator_of_mem hmem3, add_zero]
  exact (add_le_add hconv1 hconv2).trans (by rw [← EReal.coe_add, EReal.coe_le_coe_iff]; nlinarith)

/-- For `0 ≤ g` and proper lsc `β R`, `1 * splitPhi g β R` is lower semicontinuous. -/
theorem lowerSemicontinuous_splitPhi {m n : ℕ} {g : Fin m → ℝ} (hg : ∀ i, 0 ≤ g i) {β : ℝ}
    {R : EuclideanSpace ℝ (Fin n) → EReal}
    (hR_prop : VariationalAnalysis.IsProperPotential (fun z ↦ (β : EReal) * R z))
    (hR_lsc : LowerSemicontinuous (fun z ↦ (β : EReal) * R z)) :
    LowerSemicontinuous (fun w : SplitBlockSpace m n ↦ (1 : EReal) * splitPhi g β R w) := by
  have h1 := (lowerSemicontinuous_klPoissonEReal hg).comp
    ((PiLp.continuous_ofLp 2 fun _ : Fin m ↦ ℝ).comp (continuous_splitBlock1 m n))
  have h2 := hR_lsc.comp (continuous_splitBlock2 m n)
  have h3 := (lowerSemicontinuous_charIndicator_nonnegOrthant n).comp
    ((PiLp.continuous_ofLp 2 fun _ : Fin n ↦ ℝ).comp (continuous_splitBlock3 m n))
  have h12 := h1.add' h2 fun _ ↦
    EReal.continuousAt_add (.inr (hR_prop.1 _)) (.inl (klPoissonEReal_ne_bot g _))
  convert h12.add' h3 fun _ ↦ EReal.continuousAt_add
    (.inr (VariationalAnalysis.charIndicator_ne_bot _ _))
    (.inl (EReal.add_ne_bot_iff.mpr ⟨klPoissonEReal_ne_bot g _, hR_prop.1 _⟩)) using 1
  ext w; simp [splitPhi_def]

end SetzerSplitting

end Papers.arxiv_2507_19378
