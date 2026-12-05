module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Di Hou, Tianyun Tang, Kim-Chuan Toh,
   "RiNNAL+: a Riemannian ALM Solver for SDP-RLT Relaxations of Mixed-Binary Quadratic
   Programs", arXiv:2507.13776 (v1), https://arxiv.org/abs/2507.13776. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.Conic.SymmFrobenius
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2507_13776.Relaxations

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# General SDP Formulation, Augmented Lagrangian Method, and Subproblem Equivalence

Formalizes Section 3 (`sec-alg`, Subsections `subsec-ALM` and `subsec-alg-equivalence`) and
Section 5 (`subsec-experiments`) KKT residual criteria of Di Hou, Tianyun Tang, and
Kim-Chuan Toh, "RiNNAL+: a Riemannian ALM Solver for SDP-RLT Relaxations of Mixed-Binary
Quadratic Programs" (`arXiv:2507.13776v1`, `main.tex`), under
standard Lean axioms.

## Main declarations

- **General SDP formulation & `(SDP-RLT)` specialization**: `GeneralSDP`, `generalEqF`,
  `generalEqE`, `generalIneqI`, `generalPrimalFeasible`, `generalOptVal`, `generalRealOptVal`,
  `IsKKTPoint`, `IsKKTPoint.isOptimal`, `mbqpEqEntry`, `mbqpEqRhsEntry`, `mbqpIneqEntry`,
  `mbqpToGeneralSDP`, `mem_mbqpToGeneralSDP_feasible_iff`, `generalOptVal_mbqpToGeneralSDP`,
  `generalRealOptVal_mbqpToGeneralSDP`, `sdpRltPsdSet`.
- **Augmented Lagrangian method**: `augLag`, `lamPlus`, `muPlus`, `augLag_eq_plus`,
  `hasGradientAt_augLag`, `hasFDerivAt_augLag`, `almDualUpdate`,
  `almDualUpdate_snd_mem_nonnegOrthant`.
- **ALM subproblem equivalence**: `nonnegMatCone`, `nonnegMatCone_proj_apply`, `dnnPsdSet`,
  `lemma_F1F2sub`, `dnnAlmSubObj`, `sdpRltAlmSubObj`, `dnnAlmSubOptVal`, `sdpRltAlmSubOptVal`,
  `image_dnnAlmSubObj_eq`, `dnnAlmSubOptVal_eq_sdpRltAlmSubOptVal`,
  `dnnAlmSubRealOptVal_eq_sdpRltAlmSubRealOptVal`.
- **Relative KKT residuals**: `relDualRes`, `relDualResLiteral`, `relCompRes`, `relPrimalRes`,
  `relMaxRes`, `relMaxRes_eq_zero_iff`, `relMaxRes_eq_zero_iff_of_mem_psdCone`,
  `relMaxRes_eq_zero_of_isKKTPoint`, `exists_relDualResLiteral_ne_zero_of_mem_psdCone`.

## Source correspondence

From `main.tex` (`arXiv:2507.13776v1`):
- `\eqref{prob-DNN-general}`, Table `tab-general`, `\eqref{KKT}`: `GeneralSDP`,
  `generalPrimalFeasible`, `IsKKTPoint`, `IsKKTPoint.isOptimal`, `mbqpToGeneralSDP`,
  `mem_mbqpToGeneralSDP_feasible_iff`, `generalOptVal_mbqpToGeneralSDP`,
  `generalRealOptVal_mbqpToGeneralSDP`.
- Subsection `subsec-ALM`: `augLag`, `lamPlus`, `muPlus`, `augLag_eq_plus`,
  `hasGradientAt_augLag`, `hasFDerivAt_augLag`, `almDualUpdate`,
  `almDualUpdate_snd_mem_nonnegOrthant`.
- Subsection `subsec-alg-equivalence`: `sdpRltPsdSet`, `nonnegMatCone`, `dnnPsdSet`,
  `lemma_F1F2sub`, `dnnAlmSubObj`, `sdpRltAlmSubObj`, `dnnAlmSubOptVal`, `sdpRltAlmSubOptVal`,
  `image_dnnAlmSubObj_eq`, `dnnAlmSubOptVal_eq_sdpRltAlmSubOptVal`,
  `dnnAlmSubRealOptVal_eq_sdpRltAlmSubRealOptVal`.
- Subsection `subsec-experiments`: `relPrimalRes`, `relDualRes`, `relDualResLiteral`,
  `relCompRes`, `relMaxRes`, `relMaxRes_eq_zero_iff`,
  `relMaxRes_eq_zero_iff_of_mem_psdCone`, `relMaxRes_eq_zero_of_isKKTPoint`,
  `exists_relDualResLiteral_ne_zero_of_mem_psdCone`.

## Formalization notes

- Section 5 (Stopping Conditions, `main.tex` line 1468, `arXiv:2507.13776v1`):
  the relative dual cone residual is printed as $\mathrm{R}_d := \|\Pi_{\mathbb{S}_+^{n+1}}(S)\|
  / (1 + \|S\|)$ (`relDualResLiteral`) instead of $\|\Pi_{\mathbb{S}_+^{n+1}}(-S)\| / (1 + \|S\|)$
  (`relDualRes`), as witnessed by `exists_relDualResLiteral_ne_zero_of_mem_psdCone` (and in
  `Papers.arxiv_2507_13776.Errata`).
-/

namespace Papers.arxiv_2507_13776

@[expose] public section

open Matrix

/-! ### General SDP formulation `(P)`, KKT conditions, and `(SDP-RLT)` specialization -/

section GeneralSDPFormulation

/-- General semidefinite program `(P)` over `Matrix.SymmFrobenius ι` with equality maps
`A` (`d₀`), `B` (`d₁`), and inequality map `C_ineq` (`d₂`). -/
@[ext]
structure GeneralSDP (ι : Type*) [Fintype ι] [DecidableEq ι] (d₀ d₁ d₂ : ℕ) where
  /-- Symmetric objective matrix $C \in \mathbb{S}^\iota$. -/
  C : Matrix.SymmFrobenius ι
  /-- First equality constraint linear operator $\mathcal{A}$. -/
  A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ (Fin d₀)
  /-- First equality right-hand side vector $d \in \mathbb{R}^{d_0}$. -/
  d : EuclideanSpace ℝ (Fin d₀)
  /-- Second equality constraint linear operator $\mathcal{B}$. -/
  B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ (Fin d₁)
  /-- Second equality right-hand side vector $g \in \mathbb{R}^{d_1}$. -/
  g : EuclideanSpace ℝ (Fin d₁)
  /-- Inequality constraint linear operator $\mathcal{C}$. -/
  C_ineq : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ (Fin d₂)
  /-- Inequality right-hand side vector $h \in \mathbb{R}^{d_2}$. -/
  h : EuclideanSpace ℝ (Fin d₂)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d₀ d₁ d₂ : ℕ} (P : GeneralSDP ι d₀ d₁ d₂)

/-- First affine equality constraint set $\mathcal{F} = \{Y : \mathcal{A}(Y) = d\}$. -/
def generalEqF : Set (Matrix.SymmFrobenius ι) := {Y | P.A Y = P.d}
lemma generalEqF_def : generalEqF P = {Y | P.A Y = P.d} := rfl
@[simp, grind =] lemma mem_generalEqF_iff (Y : Matrix.SymmFrobenius ι) :
    Y ∈ generalEqF P ↔ P.A Y = P.d := .rfl

/-- Second affine equality constraint set $\mathcal{E} = \{Y : \mathcal{B}(Y) = g\}$. -/
def generalEqE : Set (Matrix.SymmFrobenius ι) := {Y | P.B Y = P.g}
lemma generalEqE_def : generalEqE P = {Y | P.B Y = P.g} := rfl
@[simp, grind =] lemma mem_generalEqE_iff (Y : Matrix.SymmFrobenius ι) :
    Y ∈ generalEqE P ↔ P.B Y = P.g := .rfl

/-- Polyhedral inequality set $\mathcal{I} = \{Y : \mathcal{C}(Y) - h \in \mathbb{R}_+^{d_2}\}$.
-/
def generalIneqI : Set (Matrix.SymmFrobenius ι) :=
  {Y | P.C_ineq Y - P.h ∈ ProperCone.nonnegOrthant (Fin d₂)}
lemma generalIneqI_def :
    generalIneqI P = {Y | P.C_ineq Y - P.h ∈ ProperCone.nonnegOrthant (Fin d₂)} := rfl
@[simp, grind =] lemma mem_generalIneqI_iff (Y : Matrix.SymmFrobenius ι) :
    Y ∈ generalIneqI P ↔ P.C_ineq Y - P.h ∈ ProperCone.nonnegOrthant (Fin d₂) := .rfl

/-- Primal feasible set $\mathcal{F} \cap \mathcal{E} \cap \mathcal{I} \cap \mathbb{S}_+^\iota$. -/
def generalPrimalFeasible : Set (Matrix.SymmFrobenius ι) :=
  {Y | Y ∈ generalEqF P ∧ Y ∈ generalEqE P ∧ Y ∈ generalIneqI P ∧ Y ∈ ProperCone.psdCone ι}
lemma generalPrimalFeasible_def : generalPrimalFeasible P =
    {Y | Y ∈ generalEqF P ∧ Y ∈ generalEqE P ∧ Y ∈ generalIneqI P ∧
      Y ∈ ProperCone.psdCone ι} := rfl
@[simp, grind =] lemma mem_generalPrimalFeasible_iff (Y : Matrix.SymmFrobenius ι) :
    Y ∈ generalPrimalFeasible P ↔
      Y ∈ generalEqF P ∧ Y ∈ generalEqE P ∧ Y ∈ generalIneqI P ∧
        Y ∈ ProperCone.psdCone ι := .rfl

/-- Extended-real optimal value of `(P)`. -/
noncomputable def generalOptVal : EReal :=
  sInf ((fun Y ↦ (inner ℝ P.C Y : EReal)) '' generalPrimalFeasible P)
lemma generalOptVal_def :
    generalOptVal P = sInf ((fun Y ↦ (inner ℝ P.C Y : EReal)) '' generalPrimalFeasible P) := rfl

/-- Real-valued optimal value of `(P)`. -/
noncomputable def generalRealOptVal : ℝ :=
  sInf ((fun Y ↦ inner ℝ P.C Y) '' generalPrimalFeasible P)
lemma generalRealOptVal_def :
    generalRealOptVal P = sInf ((fun Y ↦ inner ℝ P.C Y) '' generalPrimalFeasible P) := rfl

/-- Karush–Kuhn–Tucker (KKT) optimality conditions for `(P)`. -/
def IsKKTPoint (Y : Matrix.SymmFrobenius ι)
    (y : EuclideanSpace ℝ (Fin d₀)) (lam : EuclideanSpace ℝ (Fin d₁))
    (mu : EuclideanSpace ℝ (Fin d₂)) (S : Matrix.SymmFrobenius ι) : Prop :=
  P.A Y = P.d ∧ P.B Y = P.g ∧ P.C_ineq Y - P.h ∈ ProperCone.nonnegOrthant (Fin d₂) ∧
  Y ∈ ProperCone.psdCone ι ∧ inner ℝ (P.C_ineq Y - P.h) mu = 0 ∧ inner ℝ Y S = 0 ∧
  P.C - P.A.adjoint y - P.B.adjoint lam - P.C_ineq.adjoint mu - S = 0 ∧
  S ∈ ProperCone.psdCone ι ∧ mu ∈ ProperCone.nonnegOrthant (Fin d₂)
lemma isKKTPoint_def (Y : Matrix.SymmFrobenius ι)
    (y : EuclideanSpace ℝ (Fin d₀)) (lam : EuclideanSpace ℝ (Fin d₁))
    (mu : EuclideanSpace ℝ (Fin d₂)) (S : Matrix.SymmFrobenius ι) :
    IsKKTPoint P Y y lam mu S =
      (P.A Y = P.d ∧ P.B Y = P.g ∧ P.C_ineq Y - P.h ∈ ProperCone.nonnegOrthant (Fin d₂) ∧
        Y ∈ ProperCone.psdCone ι ∧ inner ℝ (P.C_ineq Y - P.h) mu = 0 ∧ inner ℝ Y S = 0 ∧
        P.C - P.A.adjoint y - P.B.adjoint lam - P.C_ineq.adjoint mu - S = 0 ∧
        S ∈ ProperCone.psdCone ι ∧ mu ∈ ProperCone.nonnegOrthant (Fin d₂)) := rfl
@[grind =] lemma isKKTPoint_iff (Y : Matrix.SymmFrobenius ι)
    (y : EuclideanSpace ℝ (Fin d₀)) (lam : EuclideanSpace ℝ (Fin d₁))
    (mu : EuclideanSpace ℝ (Fin d₂)) (S : Matrix.SymmFrobenius ι) :
    IsKKTPoint P Y y lam mu S ↔
      P.A Y = P.d ∧ P.B Y = P.g ∧ P.C_ineq Y - P.h ∈ ProperCone.nonnegOrthant (Fin d₂) ∧
      Y ∈ ProperCone.psdCone ι ∧ inner ℝ (P.C_ineq Y - P.h) mu = 0 ∧ inner ℝ Y S = 0 ∧
      P.C - P.A.adjoint y - P.B.adjoint lam - P.C_ineq.adjoint mu - S = 0 ∧
      S ∈ ProperCone.psdCone ι ∧ mu ∈ ProperCone.nonnegOrthant (Fin d₂) := .rfl

end GeneralSDPFormulation

/-- Any KKT tuple `(Y, y, lam, mu, S)` yields a primal feasible and globally optimal solution `Y`
for `(P)`. -/
theorem IsKKTPoint.isOptimal {ι : Type*} [Fintype ι] [DecidableEq ι] {d₀ d₁ d₂ : ℕ}
    {P : GeneralSDP ι d₀ d₁ d₂} {Y : Matrix.SymmFrobenius ι}
    {y : EuclideanSpace ℝ (Fin d₀)} {lam : EuclideanSpace ℝ (Fin d₁)}
    {mu : EuclideanSpace ℝ (Fin d₂)} {S : Matrix.SymmFrobenius ι}
    (hKKT : IsKKTPoint P Y y lam mu S) :
    Y ∈ generalPrimalFeasible P ∧
      ∀ Y' ∈ generalPrimalFeasible P, inner ℝ P.C Y ≤ inner ℝ P.C Y' := by
  rcases hKKT with ⟨hAY, hBY, hCY, hYpsd, hcompC, hcompS, hdual, hSpsd, hmupos⟩
  refine ⟨⟨hAY, hBY, hCY, hYpsd⟩, fun Y' ⟨hAY', hBY', hCY', hY'psd⟩ ↦ ?_⟩
  have hAY'' : P.A Y' = P.d := hAY'
  have hBY'' : P.B Y' = P.g := hBY'
  have hCeq : P.C = P.A.adjoint y + P.B.adjoint lam + P.C_ineq.adjoint mu + S := by
    rw [← sub_eq_zero.mp hdual]; abel
  have hA0 : inner ℝ y (P.A (Y' - Y)) = 0 := by
    rw [map_sub, hAY'', hAY, sub_self, inner_zero_right]
  have hB0 : inner ℝ lam (P.B (Y' - Y)) = 0 := by
    rw [map_sub, hBY'', hBY, sub_self, inner_zero_right]
  have hcompC' : inner ℝ mu (P.C_ineq Y - P.h) = 0 := by rw [real_inner_comm]; exact hcompC
  have hcompS' : inner ℝ S Y = 0 := by rw [real_inner_comm]; exact hcompS
  have h1 : inner ℝ mu (P.C_ineq (Y' - Y)) = inner ℝ mu (P.C_ineq Y' - P.h) := by
    rw [map_sub, show P.C_ineq Y' - P.C_ineq Y = (P.C_ineq Y' - P.h) - (P.C_ineq Y - P.h) by abel,
      inner_sub_right, hcompC', sub_zero]
  have h2 : inner ℝ S (Y' - Y) = inner ℝ Y' S := by
    rw [inner_sub_right, real_inner_comm S Y', hcompS', sub_zero]
  have hdiff : inner ℝ P.C (Y' - Y) = inner ℝ mu (P.C_ineq Y' - P.h) + inner ℝ Y' S := by
    rw [hCeq]; simp only [inner_add_left, ContinuousLinearMap.adjoint_inner_left,
      hA0, hB0, h1, h2, zero_add]
  have hmu_nonneg : 0 ≤ inner ℝ mu (P.C_ineq Y' - P.h) := by
    rw [PiLp.inner_apply]
    exact Finset.sum_nonneg fun i _ ↦ by
      simp only [RCLike.inner_apply, RCLike.conj_to_real]; exact mul_nonneg (hCY' i) (hmupos i)
  have hS_nonneg : 0 ≤ inner ℝ Y' S := ProperCone.inner_nonneg_of_mem_psdCone hY'psd hSpsd
  rw [inner_sub_right] at hdiff; linarith

section MBQPSpecialization

private lemma blockZ_add {n : Type*} (Y₁ Y₂ : Matrix.SymmFrobenius (Unit ⊕ n)) :
    blockZ (Y₁ + Y₂) = blockZ Y₁ + blockZ Y₂ := rfl
private lemma blockZ_smul {n : Type*} (c : ℝ) (Y : Matrix.SymmFrobenius (Unit ⊕ n)) :
    blockZ (c • Y) = c * blockZ Y := rfl
private lemma blockVec_add {n : Type*} (Y₁ Y₂ : Matrix.SymmFrobenius (Unit ⊕ n)) :
    blockVec (Y₁ + Y₂) = blockVec Y₁ + blockVec Y₂ := rfl
private lemma blockVec_smul {n : Type*} (c : ℝ) (Y : Matrix.SymmFrobenius (Unit ⊕ n)) :
    blockVec (c • Y) = c • blockVec Y := rfl
private lemma toMatrix_blockMat_add {n : Type*} (Y₁ Y₂ : Matrix.SymmFrobenius (Unit ⊕ n)) :
    (blockMat (Y₁ + Y₂)).toMatrix = (blockMat Y₁).toMatrix + (blockMat Y₂).toMatrix := rfl
private lemma toMatrix_blockMat_smul {n : Type*} (c : ℝ) (Y : Matrix.SymmFrobenius (Unit ⊕ n)) :
    (blockMat (c • Y)).toMatrix = c • (blockMat Y).toMatrix := rfl

private lemma toMatrix_gQuadMap_add {l n : ℕ} (G : Matrix (Fin l) (Fin n) ℝ) (d : Fin l → ℝ)
    (Y₁ Y₂ : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    (gQuadMap G d (Y₁ + Y₂)).toMatrix =
      (gQuadMap G d Y₁).toMatrix + (gQuadMap G d Y₂).toMatrix := by
  ext i j; simp only [toMatrix_gQuadMap_apply, toMatrix_blockMat_add, blockVec_add, blockZ_add,
    Matrix.add_mul, Matrix.mul_add, Matrix.add_apply, Matrix.mulVec_add, Pi.add_apply]; ring

private lemma toMatrix_gQuadMap_smul {l n : ℕ} (G : Matrix (Fin l) (Fin n) ℝ) (d : Fin l → ℝ)
    (c : ℝ) (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    (gQuadMap G d (c • Y)).toMatrix = c • (gQuadMap G d Y).toMatrix := by
  ext i j
  simp only [toMatrix_gQuadMap_apply, toMatrix_blockMat_smul, blockVec_smul, blockZ_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec_smul,
    Pi.smul_apply]; ring

/-- Index equivalence for the equality constraints of `mbqpToGeneralSDP`. -/
noncomputable def mbqpEqEquiv (m n : ℕ) (B : Finset (Fin n)) :
    (Fin m ⊕ (Fin m × Fin n) ⊕ ↥B ⊕ Unit) ≃ Fin (m + m * n + B.card + 1) :=
  (Fintype.equivFin _).trans
    (finCongr (by simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe]; ring))

/-- Index equivalence for the inequality constraints of `mbqpToGeneralSDP`. -/
noncomputable def mbqpIneqEquiv (l n : ℕ) :
    ((Fin l × Fin l) ⊕ (Fin l × Fin n) ⊕ Fin l ⊕ ((Unit ⊕ Fin n) × (Unit ⊕ Fin n))) ≃
      Fin (l * l + l * n + l + (n + 1) * (n + 1)) :=
  (Fintype.equivFin _).trans
    (finCongr (by simp [Fintype.card_sum, Fintype.card_prod]; ring))

/-- Coordinate entry map for `mbqpGeneralEqMap`. -/
def mbqpEqEntry {m l n : ℕ} (prob : MBQPProblem m l n)
    (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    (Fin m ⊕ (Fin m × Fin n) ⊕ ↥prob.B ⊕ Unit) → ℝ
  | .inl i => (prob.A *ᵥ blockVec Y) i
  | .inr (.inl (i, j)) =>
      (prob.A * (blockMat Y).toMatrix - Matrix.vecMulVec prob.b (blockVec Y)) i j
  | .inr (.inr (.inl i)) => (blockMat Y).toMatrix i.1 i.1 - blockVec Y i.1
  | .inr (.inr (.inr ())) => blockZ Y

/-- Coordinate entry map for `mbqpGeneralEqRhs`. -/
def mbqpEqRhsEntry {m l n : ℕ} (prob : MBQPProblem m l n) :
    (Fin m ⊕ (Fin m × Fin n) ⊕ ↥prob.B ⊕ Unit) → ℝ
  | .inl i => prob.b i
  | .inr (.inl _) => 0
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr ())) => 1

/-- Coordinate entry map for `mbqpGeneralIneqMap`. -/
def mbqpIneqEntry {m l n : ℕ} (prob : MBQPProblem m l n)
    (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    ((Fin l × Fin l) ⊕ (Fin l × Fin n) ⊕ Fin l ⊕ ((Unit ⊕ Fin n) × (Unit ⊕ Fin n))) → ℝ
  | .inl (i, j) => (gQuadMap prob.G prob.d Y).toMatrix i j
  | .inr (.inl (i, j)) => prob.d i * blockVec Y j - (prob.G * (blockMat Y).toMatrix) i j
  | .inr (.inr (.inl i)) => blockZ Y * prob.d i - (prob.G *ᵥ blockVec Y) i
  | .inr (.inr (.inr (a, b))) => Y.toMatrix a b

private lemma mbqpEqEntry_add {m l n : ℕ} (prob : MBQPProblem m l n)
    (Y₁ Y₂ : Matrix.SymmFrobenius (Unit ⊕ Fin n)) (idx) :
    mbqpEqEntry prob (Y₁ + Y₂) idx = mbqpEqEntry prob Y₁ idx + mbqpEqEntry prob Y₂ idx := by
  rcases idx with i | ⟨i, j⟩ | i | ⟨⟨⟩⟩
  · dsimp only [mbqpEqEntry]; rw [blockVec_add, Matrix.mulVec_add, Pi.add_apply]
  · dsimp only [mbqpEqEntry]; rw [toMatrix_blockMat_add, blockVec_add, Matrix.mul_add,
      Matrix.vecMulVec_add]; simp only [Matrix.sub_apply, Matrix.add_apply]; ring
  · dsimp only [mbqpEqEntry]; rw [toMatrix_blockMat_add, blockVec_add, Matrix.add_apply,
      Pi.add_apply]; ring
  · exact blockZ_add Y₁ Y₂

private lemma mbqpEqEntry_smul {m l n : ℕ} (prob : MBQPProblem m l n) (c : ℝ)
    (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) (idx) :
    mbqpEqEntry prob (c • Y) idx = c * mbqpEqEntry prob Y idx := by
  rcases idx with i | ⟨i, j⟩ | i | ⟨⟨⟩⟩
  · dsimp only [mbqpEqEntry]; rw [blockVec_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  · dsimp only [mbqpEqEntry]; rw [toMatrix_blockMat_smul, blockVec_smul, Matrix.mul_smul,
      Matrix.vecMulVec_smul]; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  · dsimp only [mbqpEqEntry]; rw [toMatrix_blockMat_smul, blockVec_smul, Matrix.smul_apply,
      Pi.smul_apply, smul_eq_mul]; ring
  · exact blockZ_smul c Y

private lemma mbqpIneqEntry_add {m l n : ℕ} (prob : MBQPProblem m l n)
    (Y₁ Y₂ : Matrix.SymmFrobenius (Unit ⊕ Fin n)) (idx) :
    mbqpIneqEntry prob (Y₁ + Y₂) idx =
      mbqpIneqEntry prob Y₁ idx + mbqpIneqEntry prob Y₂ idx := by
  rcases idx with ⟨i, j⟩ | ⟨i, j⟩ | i | ⟨a, b⟩
  · dsimp only [mbqpIneqEntry]; rw [toMatrix_gQuadMap_add, Matrix.add_apply]
  · dsimp only [mbqpIneqEntry]; rw [blockVec_add, toMatrix_blockMat_add, Matrix.mul_add,
      Matrix.add_apply, Pi.add_apply]; ring
  · dsimp only [mbqpIneqEntry]
    rw [blockZ_add, blockVec_add, Matrix.mulVec_add, Pi.add_apply]; ring
  · simp [mbqpIneqEntry]

private lemma mbqpIneqEntry_smul {m l n : ℕ} (prob : MBQPProblem m l n) (c : ℝ)
    (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) (idx) :
    mbqpIneqEntry prob (c • Y) idx = c * mbqpIneqEntry prob Y idx := by
  rcases idx with ⟨i, j⟩ | ⟨i, j⟩ | i | ⟨a, b⟩
  · dsimp only [mbqpIneqEntry]; rw [toMatrix_gQuadMap_smul, Matrix.smul_apply, smul_eq_mul]
  · dsimp only [mbqpIneqEntry]; rw [blockVec_smul, toMatrix_blockMat_smul, Matrix.mul_smul,
      Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]; ring
  · dsimp only [mbqpIneqEntry]; rw [blockZ_smul, blockVec_smul, Matrix.mulVec_smul, Pi.smul_apply,
      smul_eq_mul]; ring
  · simp [mbqpIneqEntry]

/-- Equality constraint operator $\mathcal{A}$ for the `(SDP-RLT)` specialization of `(P)`. -/
noncomputable def mbqpGeneralEqMap {m l n : ℕ} (prob : MBQPProblem m l n) :
    Matrix.SymmFrobenius (Unit ⊕ Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + m * n + prob.B.card + 1)) :=
  let L : Matrix.SymmFrobenius (Unit ⊕ Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (m + m * n + prob.B.card + 1)) :=
    { toFun := fun Y ↦ WithLp.toLp 2 fun k ↦ mbqpEqEntry prob Y ((mbqpEqEquiv m n prob.B).symm k)
      map_add' := fun Y₁ Y₂ ↦ by ext k; exact mbqpEqEntry_add prob Y₁ Y₂ _
      map_smul' := fun c Y ↦ by ext k; exact mbqpEqEntry_smul prob c Y _ }
  ⟨L, LinearMap.continuous_of_finiteDimensional L⟩

/-- Equality right-hand side vector $d$ for the `(SDP-RLT)` specialization of `(P)`. -/
noncomputable def mbqpGeneralEqRhs {m l n : ℕ} (prob : MBQPProblem m l n) :
    EuclideanSpace ℝ (Fin (m + m * n + prob.B.card + 1)) :=
  WithLp.toLp 2 fun k ↦ mbqpEqRhsEntry prob ((mbqpEqEquiv m n prob.B).symm k)

/-- Inequality constraint operator $\mathcal{C}$ for the `(SDP-RLT)` specialization of `(P)`. -/
noncomputable def mbqpGeneralIneqMap {m l n : ℕ} (prob : MBQPProblem m l n) :
    Matrix.SymmFrobenius (Unit ⊕ Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin (l * l + l * n + l + (n + 1) * (n + 1))) :=
  let L : Matrix.SymmFrobenius (Unit ⊕ Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (l * l + l * n + l + (n + 1) * (n + 1))) :=
    { toFun := fun Y ↦ WithLp.toLp 2 fun k ↦ mbqpIneqEntry prob Y ((mbqpIneqEquiv l n).symm k)
      map_add' := fun Y₁ Y₂ ↦ by ext k; exact mbqpIneqEntry_add prob Y₁ Y₂ _
      map_smul' := fun c Y ↦ by ext k; exact mbqpIneqEntry_smul prob c Y _ }
  ⟨L, LinearMap.continuous_of_finiteDimensional L⟩

/-- Specializes `(P)` to the `(SDP-RLT)` relaxation of `prob : MBQPProblem m l n`. -/
noncomputable def mbqpToGeneralSDP {m l n : ℕ} (prob : MBQPProblem m l n) :
    GeneralSDP (Unit ⊕ Fin n) (m + m * n + prob.B.card + 1) 0
      (l * l + l * n + l + (n + 1) * (n + 1)) where
  C := mbqpCostMatrix prob
  A := mbqpGeneralEqMap prob
  d := mbqpGeneralEqRhs prob
  B := 0
  g := 0
  C_ineq := mbqpGeneralIneqMap prob
  h := 0
lemma mbqpToGeneralSDP_def {m l n : ℕ} (prob : MBQPProblem m l n) :
    mbqpToGeneralSDP prob =
      { C := mbqpCostMatrix prob, A := mbqpGeneralEqMap prob, d := mbqpGeneralEqRhs prob,
        B := 0, g := 0, C_ineq := mbqpGeneralIneqMap prob, h := 0 } := rfl
@[simp, grind =] lemma mbqpToGeneralSDP_C {m l n : ℕ} (prob : MBQPProblem m l n) :
    (mbqpToGeneralSDP prob).C = mbqpCostMatrix prob := rfl
@[simp, grind =] lemma mbqpToGeneralSDP_A {m l n : ℕ} (prob : MBQPProblem m l n) :
    (mbqpToGeneralSDP prob).A = mbqpGeneralEqMap prob := rfl
@[simp, grind =] lemma mbqpToGeneralSDP_d {m l n : ℕ} (prob : MBQPProblem m l n) :
    (mbqpToGeneralSDP prob).d = mbqpGeneralEqRhs prob := rfl
@[simp, grind =] lemma mbqpToGeneralSDP_B {m l n : ℕ} (prob : MBQPProblem m l n) :
    (mbqpToGeneralSDP prob).B = 0 := rfl
@[simp, grind =] lemma mbqpToGeneralSDP_g {m l n : ℕ} (prob : MBQPProblem m l n) :
    (mbqpToGeneralSDP prob).g = 0 := rfl
@[simp, grind =] lemma mbqpToGeneralSDP_C_ineq {m l n : ℕ} (prob : MBQPProblem m l n) :
    (mbqpToGeneralSDP prob).C_ineq = mbqpGeneralIneqMap prob := rfl
@[simp, grind =] lemma mbqpToGeneralSDP_h {m l n : ℕ} (prob : MBQPProblem m l n) :
    (mbqpToGeneralSDP prob).h = 0 := rfl

private lemma equiv_forall_iff {α β : Type*} (e : α ≃ β) (P : α → Prop) :
    (∀ b : β, P (e.symm b)) ↔ ∀ a : α, P a :=
  ⟨fun h a ↦ by simpa using h (e a), fun h b ↦ h (e.symm b)⟩

/-- Exact equivalence between `generalPrimalFeasible (mbqpToGeneralSDP prob)` and
`sdpRltFeasible prob`. -/
theorem mem_mbqpToGeneralSDP_feasible_iff {m l n : ℕ} (prob : MBQPProblem m l n)
    (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    Y ∈ generalPrimalFeasible (mbqpToGeneralSDP prob) ↔ Y ∈ sdpRltFeasible prob := by
  have heq : Y ∈ generalEqF (mbqpToGeneralSDP prob) ↔ Y ∈ sdpRltEqSet prob := by
    rw [mem_generalEqF_iff, mbqpToGeneralSDP_A, mbqpToGeneralSDP_d, mem_sdpRltEqSet_iff,
      mem_shorEqSet_iff, WithLp.ext_iff, funext_iff]
    simp only [mbqpGeneralEqMap, mbqpGeneralEqRhs, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [equiv_forall_iff (mbqpEqEquiv m n prob.B)
      (fun idx ↦ mbqpEqEntry prob Y idx = mbqpEqRhsEntry prob idx)]
    simp only [Sum.forall, Prod.forall, Subtype.forall, Unique.forall_iff, mbqpEqEntry,
      mbqpEqRhsEntry, Matrix.sub_apply, sub_eq_zero]
    rw [← Matrix.ext_iff]
    simp only [← funext_iff]
    tauto
  have hineq :
      Y ∈ generalIneqI (mbqpToGeneralSDP prob) ↔ Y ∈ sdpRltIneqSet prob ∧ IsNonnegMat Y := by
    rw [mem_generalIneqI_iff, mbqpToGeneralSDP_C_ineq, mbqpToGeneralSDP_h, sub_zero,
      ProperCone.mem_nonnegOrthant_iff]
    simp only [mbqpGeneralIneqMap, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    rw [equiv_forall_iff (mbqpIneqEquiv l n) (fun idx ↦ 0 ≤ mbqpIneqEntry prob Y idx),
      mem_sdpRltIneqSet_iff, isNonnegMat_iff, isNonnegMat_iff]
    simp only [Sum.forall, Prod.forall, mbqpIneqEntry, sub_nonneg]
    have hvec : (∀ i : Fin l, (prob.G *ᵥ blockVec Y) i ≤ blockZ Y * prob.d i) ↔
        prob.G *ᵥ blockVec Y ≤ blockZ Y • prob.d := by
      simp only [Pi.le_def, Pi.smul_apply, smul_eq_mul]
    rw [hvec]; tauto
  rw [mem_generalPrimalFeasible_iff, mem_sdpRltFeasible_iff, heq, hineq]
  have hE : Y ∈ generalEqE (mbqpToGeneralSDP prob) := by
    rw [mem_generalEqE_iff, mbqpToGeneralSDP_B, mbqpToGeneralSDP_g, zero_apply]
  tauto

/-- Extended-real optimal value of `mbqpToGeneralSDP prob` equals `sdpRltOptVal prob`. -/
theorem generalOptVal_mbqpToGeneralSDP {m l n : ℕ} (prob : MBQPProblem m l n) :
    generalOptVal (mbqpToGeneralSDP prob) = sdpRltOptVal prob := by
  rw [generalOptVal_def, sdpRltOptVal_def]; congr 1; ext z
  simp only [Set.mem_image, mbqpToGeneralSDP_C, mem_mbqpToGeneralSDP_feasible_iff]

/-- Real-valued optimal value of `mbqpToGeneralSDP prob` equals `sdpRltRealOptVal prob`. -/
theorem generalRealOptVal_mbqpToGeneralSDP {m l n : ℕ} (prob : MBQPProblem m l n) :
    generalRealOptVal (mbqpToGeneralSDP prob) = sdpRltRealOptVal prob := by
  rw [generalRealOptVal_def, sdpRltRealOptVal_def]; congr 1; ext r
  simp only [Set.mem_image, mbqpToGeneralSDP_C, mem_mbqpToGeneralSDP_feasible_iff]

end MBQPSpecialization

/-- Feasible region $\mathrm{F}'_R = \mathcal{F} \cap \mathbb{S}_+^{n+1}$ of the `(SDP-RLT)` ALM
subproblem. -/
def sdpRltPsdSet {m l n : ℕ} (prob : MBQPProblem m l n) :
    Set (Matrix.SymmFrobenius (Unit ⊕ Fin n)) :=
  {Y ∈ ProperCone.psdCone (Unit ⊕ Fin n) | Y ∈ sdpRltEqSet prob}
lemma sdpRltPsdSet_def {m l n : ℕ} (prob : MBQPProblem m l n) :
    sdpRltPsdSet prob = {Y ∈ ProperCone.psdCone (Unit ⊕ Fin n) | Y ∈ sdpRltEqSet prob} := rfl
@[simp, grind =] lemma mem_sdpRltPsdSet_iff {m l n : ℕ} (prob : MBQPProblem m l n)
    (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    Y ∈ sdpRltPsdSet prob ↔
      Y ∈ ProperCone.psdCone (Unit ⊕ Fin n) ∧ Y ∈ sdpRltEqSet prob := .rfl

/-! ### Augmented Lagrangian method (`subsec-ALM`) -/

section AugmentedLagrangian

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d₀ d₁ d₂ : ℕ} (P : GeneralSDP ι d₀ d₁ d₂)

/-- Augmented Lagrangian function $L_\sigma(Y; \lambda, \mu)$ for `(P)` at penalty `σ`. -/
noncomputable def augLag (σ : ℝ) (Y : Matrix.SymmFrobenius ι)
    (lam : EuclideanSpace ℝ (Fin d₁)) (mu : EuclideanSpace ℝ (Fin d₂)) : ℝ :=
  inner ℝ P.C Y + (σ / 2) * ‖σ⁻¹ • lam - (P.B Y - P.g)‖ ^ 2 +
    (σ / 2) * ‖(ProperCone.nonnegOrthant (Fin d₂)).proj (σ⁻¹ • mu - (P.C_ineq Y - P.h))‖ ^ 2
lemma augLag_def (σ : ℝ) (Y : Matrix.SymmFrobenius ι)
    (lam : EuclideanSpace ℝ (Fin d₁)) (mu : EuclideanSpace ℝ (Fin d₂)) :
    augLag P σ Y lam mu = inner ℝ P.C Y + (σ / 2) * ‖σ⁻¹ • lam - (P.B Y - P.g)‖ ^ 2 +
      (σ / 2) *
        ‖(ProperCone.nonnegOrthant (Fin d₂)).proj (σ⁻¹ • mu - (P.C_ineq Y - P.h))‖ ^ 2 := rfl
@[grind =] lemma augLag_apply (σ : ℝ) (Y : Matrix.SymmFrobenius ι)
    (lam : EuclideanSpace ℝ (Fin d₁)) (mu : EuclideanSpace ℝ (Fin d₂)) :
    augLag P σ Y lam mu = inner ℝ P.C Y + (σ / 2) * ‖σ⁻¹ • lam - (P.B Y - P.g)‖ ^ 2 +
      (σ / 2) *
        ‖(ProperCone.nonnegOrthant (Fin d₂)).proj (σ⁻¹ • mu - (P.C_ineq Y - P.h))‖ ^ 2 := rfl

/-- Updated equality multiplier $\lambda^+(Y) = \lambda - \sigma (\mathcal{B}(Y) - g)$. -/
def lamPlus (σ : ℝ) (Y : Matrix.SymmFrobenius ι)
    (lam : EuclideanSpace ℝ (Fin d₁)) : EuclideanSpace ℝ (Fin d₁) :=
  lam - σ • (P.B Y - P.g)
lemma lamPlus_def (σ : ℝ) (Y : Matrix.SymmFrobenius ι)
    (lam : EuclideanSpace ℝ (Fin d₁)) : lamPlus P σ Y lam = lam - σ • (P.B Y - P.g) := rfl
@[simp, grind =] lemma lamPlus_apply (σ : ℝ) (Y : Matrix.SymmFrobenius ι)
    (lam : EuclideanSpace ℝ (Fin d₁)) : lamPlus P σ Y lam = lam - σ • (P.B Y - P.g) := rfl

/-- Updated inequality multiplier $\mu^+(Y) = \Pi_+(\mu - \sigma (\mathcal{C}(Y) - h))$. -/
noncomputable def muPlus (σ : ℝ) (Y : Matrix.SymmFrobenius ι)
    (mu : EuclideanSpace ℝ (Fin d₂)) : EuclideanSpace ℝ (Fin d₂) :=
  (ProperCone.nonnegOrthant (Fin d₂)).proj (mu - σ • (P.C_ineq Y - P.h))
lemma muPlus_def (σ : ℝ) (Y : Matrix.SymmFrobenius ι)
    (mu : EuclideanSpace ℝ (Fin d₂)) :
    muPlus P σ Y mu =
      (ProperCone.nonnegOrthant (Fin d₂)).proj (mu - σ • (P.C_ineq Y - P.h)) := rfl
@[simp, grind =] lemma muPlus_apply (σ : ℝ) (Y : Matrix.SymmFrobenius ι)
    (mu : EuclideanSpace ℝ (Fin d₂)) :
    muPlus P σ Y mu =
      (ProperCone.nonnegOrthant (Fin d₂)).proj (mu - σ • (P.C_ineq Y - P.h)) := rfl

/-- Rewrites `augLag P σ Y lam mu` in terms of `lamPlus` and `muPlus` for `0 < σ`. -/
theorem augLag_eq_plus {σ : ℝ} (hσ : 0 < σ) (Y : Matrix.SymmFrobenius ι)
    (lam : EuclideanSpace ℝ (Fin d₁)) (mu : EuclideanSpace ℝ (Fin d₂)) :
    augLag P σ Y lam mu = inner ℝ P.C Y +
      (1 / (2 * σ)) * ‖lamPlus P σ Y lam‖ ^ 2 +
      (1 / (2 * σ)) * ‖muPlus P σ Y mu‖ ^ 2 := by
  have hσne : σ ≠ 0 := hσ.ne'
  have hlam : lamPlus P σ Y lam = σ • (σ⁻¹ • lam - (P.B Y - P.g)) := by
    symm; rw [lamPlus_apply, smul_sub, smul_smul, mul_inv_cancel₀ hσne, one_smul]
  have hmu : muPlus P σ Y mu =
      σ • (ProperCone.nonnegOrthant (Fin d₂)).proj (σ⁻¹ • mu - (P.C_ineq Y - P.h)) := by
    symm; rw [muPlus_apply, ← ProperCone.proj_smul_of_nonneg hσ.le, smul_sub, smul_smul,
      mul_inv_cancel₀ hσne, one_smul]
  rw [augLag_def, hlam, hmu, norm_smul, norm_smul, Real.norm_of_nonneg hσ.le, mul_pow, mul_pow]
  have hcoeff : ∀ t : ℝ, (σ / 2) * t = (1 / (2 * σ)) * (σ ^ 2 * t) := fun t ↦ by field_simp
  rw [hcoeff _, hcoeff _]

private lemma norm_sq_sub_norm_sub_proj_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (K : ProperCone ℝ E) (w : E) :
    ‖K.proj w‖ ^ 2 = ‖w‖ ^ 2 - ‖w - K.proj w‖ ^ 2 := by
  have hpol : K.polar.proj w = w - K.proj w := eq_sub_of_add_eq' (K.add_polar_proj_eq_self w)
  linarith [K.norm_sq_eq_norm_proj_sq_add_norm_polar_proj_sq w,
    show ‖K.polar.proj w‖ ^ 2 = ‖w - K.proj w‖ ^ 2 by rw [hpol]]

private lemma hasGradientAt_half_norm_sq_proj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (K : ProperCone ℝ E) (z : E) :
    HasGradientAt (fun w : E ↦ (1 / 2 : ℝ) * ‖K.proj w‖ ^ 2) (K.proj z) z := by
  open scoped Topology in
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  have hle : ∀ h : E, ‖(1 / 2 : ℝ) * ‖K.proj (z + h)‖ ^ 2 - (1 / 2 : ℝ) * ‖K.proj z‖ ^ 2 -
      (InnerProductSpace.toDual ℝ E (K.proj z)) h‖ ≤ ‖h‖ ^ 2 := by
    intro h; set p := K.proj z; set q := K.proj (z + h)
    have hdist_q : ‖(z + h) - q‖ ^ 2 ≤ ‖(z + h) - p‖ ^ 2 := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ?_
      rw [K.norm_sub_proj_eq_iInf (z + h)]
      exact ciInf_le (⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ :
        BddBelow (Set.range fun w : K ↦ ‖(z + h) - w.1‖)) ⟨p, K.proj_mem z⟩
    have hdist_p : ‖z - p‖ ^ 2 ≤ ‖z - q‖ ^ 2 := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ?_
      rw [K.norm_sub_proj_eq_iInf z]
      exact ciInf_le (⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ :
        BddBelow (Set.range fun w : K ↦ ‖z - w.1‖)) ⟨q, K.proj_mem (z + h)⟩
    have hlow : inner ℝ p h ≤ (1 / 2 : ℝ) * ‖q‖ ^ 2 - (1 / 2 : ℝ) * ‖p‖ ^ 2 := by
      rw [show (z + h) - p = (z - p) + h by abel, norm_add_sq_real] at hdist_q
      have h2 := norm_add_sq_real z h
      have h3 : inner ℝ z h - inner ℝ (z - p) h = inner ℝ p h := by
        rw [← inner_sub_left, sub_sub_cancel]
      rw [norm_sq_sub_norm_sub_proj_sq K (z + h), norm_sq_sub_norm_sub_proj_sq K z]; linarith
    have hhigh : (1 / 2 : ℝ) * ‖q‖ ^ 2 - (1 / 2 : ℝ) * ‖p‖ ^ 2 ≤ inner ℝ q h := by
      have h1 : ‖z - q‖ ^ 2 = ‖(z + h) - q‖ ^ 2 - 2 * inner ℝ ((z + h) - q) h + ‖h‖ ^ 2 := by
        rw [show z - q = ((z + h) - q) - h by abel, norm_sub_sq_real]
      have h2 := norm_add_sq_real z h
      have h3 : inner ℝ z h - inner ℝ ((z + h) - q) h = inner ℝ q h - ‖h‖ ^ 2 := by
        rw [← inner_sub_left, show z - ((z + h) - q) = q - h by abel, inner_sub_left,
          real_inner_self_eq_norm_sq]
      rw [norm_sq_sub_norm_sub_proj_sq K (z + h), norm_sq_sub_norm_sub_proj_sq K z]; linarith
    have hcs : inner ℝ q h - inner ℝ p h ≤ ‖h‖ ^ 2 := by
      rw [← inner_sub_left]
      have h2 : ‖q - p‖ ≤ ‖h‖ := by
        simpa [q, p, add_sub_cancel_left] using K.lipschitzWith_one_proj.norm_sub_le (z + h) z
      calc inner ℝ (q - p) h ≤ ‖q - p‖ * ‖h‖ := real_inner_le_norm (q - p) h
        _ ≤ ‖h‖ * ‖h‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg h)
        _ = ‖h‖ ^ 2 := (sq ‖h‖).symm
    rw [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hbigO : (fun h : E ↦ (1 / 2 : ℝ) * ‖K.proj (z + h)‖ ^ 2 - (1 / 2 : ℝ) * ‖K.proj z‖ ^ 2 -
      (InnerProductSpace.toDual ℝ E (K.proj z)) h) =O[𝓝 (0 : E)] (fun h : E ↦ ‖h‖ ^ 2) :=
    Asymptotics.isBigO_of_le (𝓝 (0 : E)) fun h ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg ‖h‖)]; exact hle h
  have hsqo : (fun h : E ↦ ‖h‖ ^ 2) =o[𝓝 (0 : E)] (id : E → E) := by
    rw [Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : E) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    rw [Real.norm_of_nonneg (sq_nonneg ‖h‖), id_eq, sq]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  exact hbigO.trans_isLittleO hsqo

private lemma hasFDerivAt_scaled_proj_norm_sq_affine {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (K : ProperCone ℝ F) (L : E →L[ℝ] F) (b : F) {σ : ℝ} (hσ : 0 < σ)
    (x : E) :
    HasFDerivAt (fun w : E ↦ (1 / (2 * σ)) * ‖K.proj (b - σ • L w)‖ ^ 2)
      (InnerProductSpace.toDual ℝ E (-L.adjoint (K.proj (b - σ • L x)))) x := by
  have haff : HasFDerivAt (fun w : E ↦ b - σ • L w) (-σ • L) x := by
    convert (L.hasFDerivAt.const_smul (-σ)).const_add b using 1; ext w; simp [sub_eq_add_neg]
  have houter : HasFDerivAt (fun z : F ↦ (1 / (2 * σ)) * ‖K.proj z‖ ^ 2)
      (σ⁻¹ • InnerProductSpace.toDual ℝ F (K.proj (b - σ • L x))) (b - σ • L x) := by
    convert (hasGradientAt_half_norm_sq_proj K (b - σ • L x)).hasFDerivAt.const_smul σ⁻¹ using 1
    ext z; simp [smul_eq_mul]; ring
  convert houter.comp x haff using 1
  · rfl
  · rw [ContinuousLinearMap.ext_iff]; intro v
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, smul_apply,
      InnerProductSpace.toDual_apply_apply, inner_neg_left,
      ContinuousLinearMap.adjoint_inner_left, inner_smul_right, smul_eq_mul]
    rw [neg_mul, mul_neg, ← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul]

/-- Exact gradient of the augmented Lagrangian `Y ↦ augLag P σ Y lam mu` for `0 < σ`. -/
theorem hasGradientAt_augLag {σ : ℝ} (hσ : 0 < σ) (Y : Matrix.SymmFrobenius ι)
    (lam : EuclideanSpace ℝ (Fin d₁)) (mu : EuclideanSpace ℝ (Fin d₂)) :
    HasGradientAt (fun Z ↦ augLag P σ Z lam mu)
      (P.C - P.B.adjoint (lamPlus P σ Y lam) - P.C_ineq.adjoint (muPlus P σ Y mu)) Y := by
  have htop : ∀ Z, (⊤ : ProperCone ℝ (EuclideanSpace ℝ (Fin d₁))).proj
      ((lam + σ • P.g) - σ • P.B Z) = lamPlus P σ Z lam := fun Z ↦ by
    rw [ProperCone.proj_of_mem trivial, lamPlus_apply]; module
  have horth : ∀ Z, (mu + σ • P.h) - σ • P.C_ineq Z = mu - σ • (P.C_ineq Z - P.h) :=
    fun _ ↦ by module
  have hfn : (fun Z ↦ augLag P σ Z lam mu) = fun Z ↦ inner ℝ P.C Z +
      (1 / (2 * σ)) * ‖(⊤ : ProperCone ℝ (EuclideanSpace ℝ (Fin d₁))).proj
        ((lam + σ • P.g) - σ • P.B Z)‖ ^ 2 +
      (1 / (2 * σ)) * ‖(ProperCone.nonnegOrthant (Fin d₂)).proj
        ((mu + σ • P.h) - σ • P.C_ineq Z)‖ ^ 2 := by
    ext Z; rw [augLag_eq_plus P hσ Z lam mu, htop Z, horth Z, muPlus_apply]
  rw [hfn, hasGradientAt_iff_hasFDerivAt]
  have hlin : HasFDerivAt (fun Z : Matrix.SymmFrobenius ι ↦ inner ℝ P.C Z)
      (InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius ι) P.C) Y :=
    (InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius ι) P.C).hasFDerivAt
  have h1 := hasFDerivAt_scaled_proj_norm_sq_affine
    (⊤ : ProperCone ℝ (EuclideanSpace ℝ (Fin d₁))) P.B (lam + σ • P.g) hσ Y
  have h2 := hasFDerivAt_scaled_proj_norm_sq_affine
    (ProperCone.nonnegOrthant (Fin d₂)) P.C_ineq (mu + σ • P.h) hσ Y
  convert (hlin.add h1).add h2 using 1
  ext V; simp only [add_apply, InnerProductSpace.toDual_apply_apply, htop Y, horth Y,
    ← muPlus_apply, inner_sub_left, inner_neg_left]; ring

/-- Exact Fréchet derivative of `Y ↦ augLag P σ Y lam mu` for `0 < σ`. -/
theorem hasFDerivAt_augLag {σ : ℝ} (hσ : 0 < σ) (Y : Matrix.SymmFrobenius ι)
    (lam : EuclideanSpace ℝ (Fin d₁)) (mu : EuclideanSpace ℝ (Fin d₂)) :
    HasFDerivAt (fun Z ↦ augLag P σ Z lam mu)
      (InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius ι)
        (P.C - P.B.adjoint (lamPlus P σ Y lam) - P.C_ineq.adjoint (muPlus P σ Y mu))) Y :=
  (hasGradientAt_augLag P hσ Y lam mu).hasFDerivAt

/-- Dual multiplier update `(lam, mu) ↦ (lamPlus P σ Y lam, muPlus P σ Y mu)` in ALM. -/
noncomputable def almDualUpdate (σ : ℝ) (Y : Matrix.SymmFrobenius ι)
    (lam : EuclideanSpace ℝ (Fin d₁)) (mu : EuclideanSpace ℝ (Fin d₂)) :
    EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) :=
  (lamPlus P σ Y lam, muPlus P σ Y mu)
lemma almDualUpdate_def (σ : ℝ) (Y : Matrix.SymmFrobenius ι)
    (lam : EuclideanSpace ℝ (Fin d₁)) (mu : EuclideanSpace ℝ (Fin d₂)) :
    almDualUpdate P σ Y lam mu = (lamPlus P σ Y lam, muPlus P σ Y mu) := rfl
@[simp, grind =] lemma almDualUpdate_apply (σ : ℝ) (Y : Matrix.SymmFrobenius ι)
    (lam : EuclideanSpace ℝ (Fin d₁)) (mu : EuclideanSpace ℝ (Fin d₂)) :
    almDualUpdate P σ Y lam mu = (lamPlus P σ Y lam, muPlus P σ Y mu) := rfl

/-- The updated inequality multiplier `(almDualUpdate P σ Y lam mu).2` lies in
`ProperCone.nonnegOrthant (Fin d₂)`. -/
theorem almDualUpdate_snd_mem_nonnegOrthant (σ : ℝ) (Y : Matrix.SymmFrobenius ι)
    (lam : EuclideanSpace ℝ (Fin d₁)) (mu : EuclideanSpace ℝ (Fin d₂)) :
    (almDualUpdate P σ Y lam mu).2 ∈ ProperCone.nonnegOrthant (Fin d₂) :=
  (ProperCone.nonnegOrthant (Fin d₂)).proj_mem _

end AugmentedLagrangian

/-! ### Equivalence between `(SDP-RLT)` and `(DNN)` ALM subproblems (`subsec-alg-equivalence`) -/

section ALMSubproblemEquivalence

/-- Proper cone $\mathbb{N}^k \cap \mathbb{S}^k$ of entrywise nonnegative symmetric matrices. -/
def nonnegMatCone (k : Type*) [Fintype k] : ProperCone ℝ (Matrix.SymmFrobenius k) where
  carrier := {Y | IsNonnegMat Y}
  add_mem' {A B} hA hB i j := add_nonneg (hA i j) (hB i j)
  zero_mem' _ _ := le_rfl
  smul_mem' c {A} hA i j := mul_nonneg c.2 (hA i j)
  isClosed' := by
    rw [show {Y : Matrix.SymmFrobenius k | IsNonnegMat Y} =
      ⋂ (i : k) (j : k), {Y : Matrix.SymmFrobenius k | 0 ≤ Y.toMatrix i j} by
        ext Y; simp [isNonnegMat_iff]]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_Ici.preimage (Matrix.SymmFrobenius.continuous_toMatrix_apply i j)
lemma nonnegMatCone_def (k : Type*) [Fintype k] :
    (nonnegMatCone k : Set (Matrix.SymmFrobenius k)) = {Y | IsNonnegMat Y} := rfl
@[simp, grind =] lemma mem_nonnegMatCone_iff {k : Type*} [Fintype k]
    (Y : Matrix.SymmFrobenius k) : Y ∈ nonnegMatCone k ↔ IsNonnegMat Y := .rfl

/-- Entrywise formula for metric projection onto `nonnegMatCone k`. -/
@[simp] theorem nonnegMatCone_proj_apply {k : Type*} [Fintype k]
    (Z : Matrix.SymmFrobenius k) (i j : k) :
    ((nonnegMatCone k).proj Z).toMatrix i j = max (Z.toMatrix i j) 0 := by
  let P : Matrix.SymmFrobenius k := Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of fun a b ↦ max (Z.toMatrix a b) 0)
    (by ext a b; simp [Z.toMatrix_apply_comm a b])
  suffices hP : P = (nonnegMatCone k).proj Z by rw [← hP]; rfl
  rw [ProperCone.eq_proj_iff]
  refine ⟨fun a b ↦ le_max_right _ _, ?_, ?_⟩
  · rw [Matrix.SymmFrobenius.inner_eq_sum]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    change (Z.toMatrix a b - max (Z.toMatrix a b) 0) * max (Z.toMatrix a b) 0 = 0
    rcases le_total (Z.toMatrix a b) 0 with hab | hab
    · rw [max_eq_right hab, mul_zero]
    · rw [max_eq_left hab, sub_self, zero_mul]
  · rw [ProperCone.mem_polar_iff]; intro Y hY; rw [Matrix.SymmFrobenius.inner_eq_sum]
    refine Finset.sum_nonpos fun a _ ↦ Finset.sum_nonpos fun b _ ↦ ?_
    change Y.toMatrix a b * (Z.toMatrix a b - max (Z.toMatrix a b) 0) ≤ 0
    exact mul_nonpos_of_nonneg_of_nonpos (hY a b)
      (sub_nonpos.mpr (le_max_left (Z.toMatrix a b) 0))

/-- Feasible region $\mathrm{F}'_D = \mathcal{F}_D \cap \mathbb{S}_+^{n+l+1}$ of the `(DNN)` ALM
subproblem. -/
def dnnPsdSet {m l n : ℕ} (prob : MBQPProblem m l n) :
    Set (Matrix.SymmFrobenius (Unit ⊕ (Fin n ⊕ Fin l))) :=
  {Y' ∈ ProperCone.psdCone (Unit ⊕ (Fin n ⊕ Fin l)) | Y' ∈ dnnEqSet prob}
lemma dnnPsdSet_def {m l n : ℕ} (prob : MBQPProblem m l n) :
    dnnPsdSet prob =
      {Y' ∈ ProperCone.psdCone (Unit ⊕ (Fin n ⊕ Fin l)) | Y' ∈ dnnEqSet prob} := rfl
@[simp, grind =] lemma mem_dnnPsdSet_iff {m l n : ℕ} (prob : MBQPProblem m l n)
    (Y' : Matrix.SymmFrobenius (Unit ⊕ (Fin n ⊕ Fin l))) :
    Y' ∈ dnnPsdSet prob ↔
      Y' ∈ ProperCone.psdCone (Unit ⊕ (Fin n ⊕ Fin l)) ∧ Y' ∈ dnnEqSet prob := .rfl

private lemma sum_mul_const_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ)
    (c : ℝ) (i : Fin m) :
    (∑ p : Fin n, A i p * (c * x p)) = (A *ᵥ x) i * c := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

private lemma sum_mul_symm_eq {m l n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin l) (Fin n) ℝ) (X : Matrix.SymmFrobenius (Fin n)) (i : Fin m) (r : Fin l) :
    (∑ p : Fin n, A i p * ∑ q : Fin n, G r q * X.toMatrix q p) =
      ∑ q : Fin n, (A * X.toMatrix) i q * G r q := by
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  rw [X.toMatrix_apply_comm q p]; ring

private lemma mul_blockMat_phiLinearMap_inr {k l n : ℕ} (M : Matrix (Fin k) (Fin n) ℝ)
    (G : Matrix (Fin l) (Fin n) ℝ) (d : Fin l → ℝ)
    (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) (i : Fin k) (r : Fin l) :
    (∑ p : Fin n, M i p * (blockMat (phiLinearMap G d Y)).toMatrix (.inl p) (.inr r)) =
      (M *ᵥ blockVec Y) i * d r - ((M * (blockMat Y).toMatrix) * Gᵀ) i r := by
  have h23 : ∀ p : Fin n, (blockMat (phiLinearMap G d Y)).toMatrix (.inl p) (.inr r) =
      d r * blockVec Y p - (G * (blockMat Y).toMatrix) r p := fun p ↦ by
    have hphi := congrFun (congrFun (toMatrix_phiLinearMap G d Y) (.inr (.inl p))) (.inr (.inr r))
    simpa only [toMatrix_blockMat_apply, toMatrix_blockSymm_inr_inr,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.fromBlocks_apply₁₂, Matrix.transpose_apply,
      Matrix.sub_apply, Matrix.vecMulVec_apply] using hphi
  simp only [h23, mul_sub, Finset.sum_sub_distrib, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct]
  congr 1
  · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ ↦ by ring
  · simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    rw [(blockMat Y).toMatrix_apply_comm q p]; ring

private lemma phiLinearMap_mapsTo_dnnPsdSet {m l n : ℕ} (prob : MBQPProblem m l n) :
    Set.MapsTo (phiLinearMap prob.G prob.d) (sdpRltPsdSet prob) (dnnPsdSet prob) := by
  rintro Y ⟨hPsd, ⟨⟨hAx, hB, hz⟩, hAX⟩⟩
  refine ⟨phiLinearMap_mem_psdCone prob.G prob.d hPsd, ?_⟩
  rw [mem_dnnEqSet_iff]
  have hphi := toMatrix_phiLinearMap prob.G prob.d Y
  have h22 : ∀ i j, (phiLinearMap prob.G prob.d Y).toMatrix (.inr (.inl i)) (.inr (.inl j)) =
      (blockMat Y).toMatrix i j := fun i j ↦ by
    simpa only [toMatrix_blockSymm_inr_inr, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
      Matrix.fromBlocks_apply₁₁] using congrFun (congrFun hphi (.inr (.inl i))) (.inr (.inl j))
  have h32 : ∀ k j, (phiLinearMap prob.G prob.d Y).toMatrix (.inr (.inr k)) (.inr (.inl j)) =
      prob.d k * blockVec Y j - (prob.G * (blockMat Y).toMatrix) k j := fun k j ↦ by
    simpa only [toMatrix_blockSymm_inr_inr, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
      Matrix.fromBlocks_apply₂₁, Matrix.sub_apply, Matrix.vecMulVec_apply] using
      congrFun (congrFun hphi (.inr (.inr k))) (.inr (.inl j))
  have h33 : ∀ k r, (phiLinearMap prob.G prob.d Y).toMatrix (.inr (.inr k)) (.inr (.inr r)) =
      (gQuadMap prob.G prob.d Y).toMatrix k r := fun k r ↦ by
    simpa only [toMatrix_blockSymm_inr_inr, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
      Matrix.fromBlocks_apply₂₂] using congrFun (congrFun hphi (.inr (.inr k))) (.inr (.inr r))
  refine ⟨?_, ?_, fun i hi ↦ ?_, ?_⟩
  · ext (i | k)
    · simp only [dnnEqMatrix_def, blockVec_phiLinearMap, Matrix.fromBlocks_mulVec,
        Matrix.zero_mulVec, add_zero, Sum.elim_inl, dnnRhsVec_inl]
      exact congrFun hAx i
    · simp only [dnnEqMatrix_def, blockVec_phiLinearMap, Matrix.fromBlocks_mulVec,
        Matrix.one_mulVec, Sum.elim_inr, dnnRhsVec_inr, hz, one_smul]; simp
  · ext (i | k) (j | r)
    · simpa [dnnEqMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type, h22,
        Matrix.vecMulVec_apply, blockVec_phiLinearMap] using congrFun (congrFun hAX i) j
    · simp only [dnnEqMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero]
      rw [mul_blockMat_phiLinearMap_inr prob.A prob.G prob.d Y i r, hAx, hAX]
      simp only [Matrix.vecMulVec_apply, blockVec_phiLinearMap, dnnRhsVec_inl, Sum.elim_inr,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hz, one_mul, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.mulVec, dotProduct, mul_sub]
      rw [Finset.mul_sum]
      refine congrArg (prob.b i * prob.d r - ·) (Finset.sum_congr rfl fun q _ ↦ by ring)
    · simp only [dnnEqMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, toMatrix_blockMat_apply, h22,
        h32, Matrix.vecMulVec_apply, dnnRhsVec_inr, blockVec_phiLinearMap, Sum.elim_inl]; ring
    · simp only [dnnEqMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [mul_blockMat_phiLinearMap_inr prob.G prob.G prob.d Y k r]
      simp [toMatrix_blockMat_apply, h33, toMatrix_gQuadMap_apply, Matrix.vecMulVec_apply,
        blockVec_phiLinearMap, dnnRhsVec_inr, hz]; ring
  · simpa [h22, blockVec_phiLinearMap] using hB i hi
  · rw [blockZ_phiLinearMap, hz]

private lemma phiInvProj_mapsTo_and_rightInv_dnnPsdSet {m l n : ℕ} (prob : MBQPProblem m l n)
    {Y' : Matrix.SymmFrobenius (Unit ⊕ (Fin n ⊕ Fin l))} (hY' : Y' ∈ dnnPsdSet prob) :
    phiInvProj Y' ∈ sdpRltPsdSet prob ∧
      phiLinearMap prob.G prob.d (phiInvProj Y') = Y' := by
  rcases hY' with ⟨hPsd', hAx', hAX', hB', hz'⟩
  set x : Fin n → ℝ := fun i ↦ blockVec Y' (.inl i)
  set s : Fin l → ℝ := fun k ↦ blockVec Y' (.inr k)
  have hx' : blockVec Y' = Sum.elim x s := by ext (i | k) <;> rfl
  have hAx : prob.A *ᵥ x = prob.b := by
    ext i; simpa [dnnEqMatrix_def, hx', Matrix.fromBlocks_mulVec, dnnRhsVec_inl] using
      congrFun hAx' (.inl i)
  have hs : s = prob.d - prob.G *ᵥ x := by
    ext k; have hk' : (prob.G *ᵥ x) k + s k = prob.d k := by
      simpa [dnnEqMatrix_def, hx', Matrix.fromBlocks_mulVec, dnnRhsVec_inr] using
        congrFun hAx' (.inr k)
    rw [Pi.sub_apply]; linarith
  have hAX : prob.A * (blockMat (phiInvProj Y')).toMatrix = Matrix.vecMulVec prob.b x := by
    ext i j
    simpa [dnnEqMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.vecMulVec_apply,
      hx'] using congrFun (congrFun hAX' (.inl i)) (.inl j)
  have hZ : ∀ k j, (blockMat Y').toMatrix (.inr k) (.inl j) =
      prob.d k * x j - (prob.G * (blockMat (phiInvProj Y')).toMatrix) k j := fun k j ↦ by
    have hkj' : (prob.G * (blockMat (phiInvProj Y')).toMatrix) k j +
        (blockMat Y').toMatrix (.inr k) (.inl j) = prob.d k * x j := by
      simpa [dnnEqMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.vecMulVec_apply,
        hx', Matrix.one_apply] using congrFun (congrFun hAX' (.inr k)) (.inl j)
    linarith
  have hW : ∀ k r, (blockMat Y').toMatrix (.inr k) (.inr r) =
      (gQuadMap prob.G prob.d (phiInvProj Y')).toMatrix k r := fun k r ↦ by
    have hkr' : (∑ p : Fin n, prob.G k p * (blockMat Y').toMatrix (.inl p) (.inr r)) +
        (blockMat Y').toMatrix (.inr k) (.inr r) = prob.d k * s r := by
      simpa [dnnEqMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.vecMulVec_apply,
        hx', Matrix.one_apply] using congrFun (congrFun hAX' (.inr k)) (.inr r)
    rw [Finset.sum_congr rfl fun p _ ↦
        show prob.G k p * (blockMat Y').toMatrix (.inl p) (.inr r) =
          prob.G k p * (prob.d r * x p) -
            prob.G k p *
              ∑ q : Fin n, prob.G r q * (blockMat (phiInvProj Y')).toMatrix q p from by
          rw [(blockMat Y').toMatrix_apply_comm (.inl p) (.inr r), hZ r p, Matrix.mul_apply]
          ring,
      Finset.sum_sub_distrib, sum_mul_const_eq prob.G x,
      sum_mul_symm_eq prob.G prob.G (blockMat (phiInvProj Y')),
      show (∑ q : Fin n, (prob.G * (blockMat (phiInvProj Y')).toMatrix) k q * prob.G r q) =
        (prob.G * (blockMat (phiInvProj Y')).toMatrix * prob.Gᵀ) k r from rfl,
      congrFun hs r, Pi.sub_apply] at hkr'
    rw [toMatrix_gQuadMap_apply, blockZ_phiInvProj, hz', blockVec_phiInvProj]; linarith
  refine ⟨⟨phiInvProj_mem_psdCone hPsd', ⟨⟨hAx, fun i hi ↦ hB' i hi, hz'⟩, hAX⟩⟩, ?_⟩
  apply Matrix.SymmFrobenius.toMatrix_injective
  rw [toMatrix_phiLinearMap prob.G prob.d (phiInvProj Y')]
  ext a b; rcases a with ⟨⟨⟩⟩ | (i | k) <;> rcases b with ⟨⟨⟩⟩ | (j | r)
  · rfl
  · rw [toMatrix_blockSymm_inl_inr, Sum.elim_inl, blockVec_phiInvProj]
    exact Y'.toMatrix_apply_comm (.inr (.inl j)) (.inl ())
  · have hk := congrFun hs r; rw [Pi.sub_apply] at hk
    rw [toMatrix_blockSymm_inl_inr, Sum.elim_inr, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      blockZ_phiInvProj, hz', one_mul, blockVec_phiInvProj, ← hk]
    exact Y'.toMatrix_apply_comm (.inr (.inr r)) (.inl ())
  · rfl
  · rfl
  · rw [toMatrix_blockSymm_inr_inr, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
      Matrix.fromBlocks_apply₁₂, Matrix.transpose_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
      blockVec_phiInvProj, ← hZ r i]
    exact (blockMat Y').toMatrix_apply_comm (.inr r) (.inl i)
  · have hk := congrFun hs k; rw [Pi.sub_apply] at hk
    rw [toMatrix_blockSymm_inr_inl, Sum.elim_inr, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      blockZ_phiInvProj, hz', one_mul, blockVec_phiInvProj, ← hk]; rfl
  · simpa [toMatrix_blockSymm_inr_inr, Matrix.fromBlocks_apply₂₁, Matrix.sub_apply,
      Matrix.vecMulVec_apply, toMatrix_blockMat_apply] using (hZ k j).symm
  · simpa [toMatrix_blockSymm_inr_inr, Matrix.fromBlocks_apply₂₂,
      toMatrix_blockMat_apply] using (hW k r).symm

/-- Bijection between `sdpRltPsdSet prob` and `dnnPsdSet prob` induced by `phiLinearMap`. -/
theorem lemma_F1F2sub {m l n : ℕ} (prob : MBQPProblem m l n) :
    Set.BijOn (phiLinearMap prob.G prob.d) (sdpRltPsdSet prob) (dnnPsdSet prob) :=
  ⟨phiLinearMap_mapsTo_dnnPsdSet prob,
   fun Y₁ _ Y₂ _ h ↦ by
     rw [← phiInvProj_phiLinearMap prob.G prob.d Y₁, h, phiInvProj_phiLinearMap],
   fun Y' hY' ↦ ⟨phiInvProj Y', (phiInvProj_mapsTo_and_rightInv_dnnPsdSet prob hY').1,
     (phiInvProj_mapsTo_and_rightInv_dnnPsdSet prob hY').2⟩⟩

section SubproblemEquivVals

variable {m l n : ℕ} (prob : MBQPProblem m l n) (σ : ℝ)
  (mu' : Matrix.SymmFrobenius (Unit ⊕ (Fin n ⊕ Fin l)))

/-- Objective of the `(DNN)` ALM subproblem for dual variable `mu'`. -/
noncomputable def dnnAlmSubObj (Y' : Matrix.SymmFrobenius (Unit ⊕ (Fin n ⊕ Fin l))) : ℝ :=
  inner ℝ (dnnCostMatrix prob) Y' +
    (1 / (2 * σ)) * ‖(nonnegMatCone (Unit ⊕ (Fin n ⊕ Fin l))).proj (mu' - σ • Y')‖ ^ 2
lemma dnnAlmSubObj_def (Y' : Matrix.SymmFrobenius (Unit ⊕ (Fin n ⊕ Fin l))) :
    dnnAlmSubObj prob σ mu' Y' = inner ℝ (dnnCostMatrix prob) Y' +
      (1 / (2 * σ)) * ‖(nonnegMatCone (Unit ⊕ (Fin n ⊕ Fin l))).proj (mu' - σ • Y')‖ ^ 2 := rfl
@[grind =] lemma dnnAlmSubObj_apply (Y' : Matrix.SymmFrobenius (Unit ⊕ (Fin n ⊕ Fin l))) :
    dnnAlmSubObj prob σ mu' Y' = inner ℝ (dnnCostMatrix prob) Y' +
      (1 / (2 * σ)) * ‖(nonnegMatCone (Unit ⊕ (Fin n ⊕ Fin l))).proj (mu' - σ • Y')‖ ^ 2 := rfl

/-- Equivalent `(SDP-RLT)` ALM subproblem objective obtained via `phiLinearMap prob.G prob.d`. -/
noncomputable def sdpRltAlmSubObj (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) : ℝ :=
  inner ℝ (mbqpCostMatrix prob) Y +
    (1 / (2 * σ)) * ‖(nonnegMatCone (Unit ⊕ (Fin n ⊕ Fin l))).proj
      (mu' - σ • phiLinearMap prob.G prob.d Y)‖ ^ 2
lemma sdpRltAlmSubObj_def (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    sdpRltAlmSubObj prob σ mu' Y = inner ℝ (mbqpCostMatrix prob) Y +
      (1 / (2 * σ)) * ‖(nonnegMatCone (Unit ⊕ (Fin n ⊕ Fin l))).proj
        (mu' - σ • phiLinearMap prob.G prob.d Y)‖ ^ 2 := rfl
@[grind =] lemma sdpRltAlmSubObj_apply (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    sdpRltAlmSubObj prob σ mu' Y = inner ℝ (mbqpCostMatrix prob) Y +
      (1 / (2 * σ)) * ‖(nonnegMatCone (Unit ⊕ (Fin n ⊕ Fin l))).proj
        (mu' - σ • phiLinearMap prob.G prob.d Y)‖ ^ 2 := rfl

/-- Evaluating `dnnAlmSubObj` along `phiLinearMap prob.G prob.d` recovers `sdpRltAlmSubObj`. -/
@[simp] theorem dnnAlmSubObj_phiLinearMap (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    dnnAlmSubObj prob σ mu' (phiLinearMap prob.G prob.d Y) = sdpRltAlmSubObj prob σ mu' Y := by
  rw [dnnAlmSubObj_apply, sdpRltAlmSubObj_apply, inner_dnnCostMatrix_phiLinearMap]

/-- Extended-real optimal value of the `(DNN)` ALM subproblem. -/
noncomputable def dnnAlmSubOptVal : EReal :=
  sInf ((fun Y' ↦ (dnnAlmSubObj prob σ mu' Y' : EReal)) '' dnnPsdSet prob)
lemma dnnAlmSubOptVal_def : dnnAlmSubOptVal prob σ mu' =
    sInf ((fun Y' ↦ (dnnAlmSubObj prob σ mu' Y' : EReal)) '' dnnPsdSet prob) := rfl

/-- Real-valued optimal value of the `(DNN)` ALM subproblem. -/
noncomputable def dnnAlmSubRealOptVal : ℝ :=
  sInf ((fun Y' ↦ dnnAlmSubObj prob σ mu' Y') '' dnnPsdSet prob)
lemma dnnAlmSubRealOptVal_def : dnnAlmSubRealOptVal prob σ mu' =
    sInf ((fun Y' ↦ dnnAlmSubObj prob σ mu' Y') '' dnnPsdSet prob) := rfl

/-- Extended-real optimal value of the equivalent `(SDP-RLT)` ALM subproblem. -/
noncomputable def sdpRltAlmSubOptVal : EReal :=
  sInf ((fun Y ↦ (sdpRltAlmSubObj prob σ mu' Y : EReal)) '' sdpRltPsdSet prob)
lemma sdpRltAlmSubOptVal_def : sdpRltAlmSubOptVal prob σ mu' =
    sInf ((fun Y ↦ (sdpRltAlmSubObj prob σ mu' Y : EReal)) '' sdpRltPsdSet prob) := rfl

/-- Real-valued optimal value of the equivalent `(SDP-RLT)` ALM subproblem. -/
noncomputable def sdpRltAlmSubRealOptVal : ℝ :=
  sInf ((fun Y ↦ sdpRltAlmSubObj prob σ mu' Y) '' sdpRltPsdSet prob)
lemma sdpRltAlmSubRealOptVal_def : sdpRltAlmSubRealOptVal prob σ mu' =
    sInf ((fun Y ↦ sdpRltAlmSubObj prob σ mu' Y) '' sdpRltPsdSet prob) := rfl

/-- Exact equality of the `(DNN)` and `(SDP-RLT)` ALM subproblem objective images. -/
theorem image_dnnAlmSubObj_eq :
    (fun Y' ↦ dnnAlmSubObj prob σ mu' Y') '' dnnPsdSet prob =
      (fun Y ↦ sdpRltAlmSubObj prob σ mu' Y) '' sdpRltPsdSet prob := by
  rw [← (lemma_F1F2sub prob).image_eq, Set.image_image]
  exact Set.image_congr fun Y _ ↦ dnnAlmSubObj_phiLinearMap prob σ mu' Y

/-- Exact equivalence of the extended-real `(DNN)` and `(SDP-RLT)` ALM subproblem optimal values.
-/
theorem dnnAlmSubOptVal_eq_sdpRltAlmSubOptVal :
    dnnAlmSubOptVal prob σ mu' = sdpRltAlmSubOptVal prob σ mu' := by
  rw [dnnAlmSubOptVal_def, sdpRltAlmSubOptVal_def,
    show ((fun Y' ↦ (dnnAlmSubObj prob σ mu' Y' : EReal)) '' dnnPsdSet prob) =
      ((fun t : ℝ ↦ (t : EReal)) '' ((fun Y' ↦ dnnAlmSubObj prob σ mu' Y') '' dnnPsdSet prob))
      by ext z; simp [Set.mem_image],
    show ((fun Y ↦ (sdpRltAlmSubObj prob σ mu' Y : EReal)) '' sdpRltPsdSet prob) =
      ((fun t : ℝ ↦ (t : EReal)) '' ((fun Y ↦ sdpRltAlmSubObj prob σ mu' Y) '' sdpRltPsdSet prob))
      by ext z; simp [Set.mem_image],
    image_dnnAlmSubObj_eq]

/-- Exact equivalence of the real-valued `(DNN)` and `(SDP-RLT)` ALM subproblem optimal values. -/
theorem dnnAlmSubRealOptVal_eq_sdpRltAlmSubRealOptVal :
    dnnAlmSubRealOptVal prob σ mu' = sdpRltAlmSubRealOptVal prob σ mu' := by
  rw [dnnAlmSubRealOptVal_def, sdpRltAlmSubRealOptVal_def, image_dnnAlmSubObj_eq]

end SubproblemEquivVals

end ALMSubproblemEquivalence

/-! ### Relative KKT residuals (`subsec-experiments`) -/

section KKTResiduals

section DualCompResiduals

variable {ι : Type*} [Fintype ι]

/-- Relative dual cone residual $\mathrm{R}_d := \frac{\|\Pi_{\mathbb{S}_+}(-S)\|}{1 + \|S\|}$,
vanishing iff `S ∈ ProperCone.psdCone ι`. -/
noncomputable def relDualRes (S : Matrix.SymmFrobenius ι) : ℝ :=
  ‖(ProperCone.psdCone ι).proj (-S)‖ / (1 + ‖S‖)
lemma relDualRes_def (S : Matrix.SymmFrobenius ι) :
    relDualRes S = ‖(ProperCone.psdCone ι).proj (-S)‖ / (1 + ‖S‖) := rfl
@[grind =] lemma relDualRes_apply (S : Matrix.SymmFrobenius ι) :
    relDualRes S = ‖(ProperCone.psdCone ι).proj (-S)‖ / (1 + ‖S‖) := rfl

/-- Literal sign-inverted dual cone residual $\frac{\|\Pi_{\mathbb{S}_+}(S)\|}{1 + \|S\|}$,
vanishing iff `-S ∈ ProperCone.psdCone ι`. -/
noncomputable def relDualResLiteral (S : Matrix.SymmFrobenius ι) : ℝ :=
  ‖(ProperCone.psdCone ι).proj S‖ / (1 + ‖S‖)
lemma relDualResLiteral_def (S : Matrix.SymmFrobenius ι) :
    relDualResLiteral S = ‖(ProperCone.psdCone ι).proj S‖ / (1 + ‖S‖) := rfl
@[grind =] lemma relDualResLiteral_apply (S : Matrix.SymmFrobenius ι) :
    relDualResLiteral S = ‖(ProperCone.psdCone ι).proj S‖ / (1 + ‖S‖) := rfl

/-- Relative complementarity residual
$\mathrm{R}_c := \frac{|\langle Y, S \rangle|}{1 + \|Y\| + \|S\|}$. -/
noncomputable def relCompRes (Y S : Matrix.SymmFrobenius ι) : ℝ :=
  |inner ℝ Y S| / (1 + ‖Y‖ + ‖S‖)
lemma relCompRes_def (Y S : Matrix.SymmFrobenius ι) :
    relCompRes Y S = |inner ℝ Y S| / (1 + ‖Y‖ + ‖S‖) := rfl
@[grind =] lemma relCompRes_apply (Y S : Matrix.SymmFrobenius ι) :
    relCompRes Y S = |inner ℝ Y S| / (1 + ‖Y‖ + ‖S‖) := rfl

/-- Nonnegativity of the relative dual cone residual `relDualRes S`. -/
theorem relDualRes_nonneg (S : Matrix.SymmFrobenius ι) : 0 ≤ relDualRes S :=
  div_nonneg (norm_nonneg _) (by positivity)

/-- Nonnegativity of the relative complementarity residual `relCompRes Y S`. -/
theorem relCompRes_nonneg (Y S : Matrix.SymmFrobenius ι) : 0 ≤ relCompRes Y S :=
  div_nonneg (abs_nonneg _) (by positivity)

/-- Vanishing characterization of `relDualRes S`. -/
@[simp] theorem relDualRes_eq_zero_iff (S : Matrix.SymmFrobenius ι) :
    relDualRes S = 0 ↔ S ∈ ProperCone.psdCone ι := by
  have hden : 1 + ‖S‖ ≠ 0 := by positivity
  rw [relDualRes_apply, div_eq_zero_iff, or_iff_left hden, norm_eq_zero,
    ProperCone.proj_eq_zero_iff, ProperCone.mem_polar_psdCone_iff, neg_neg]

/-- Vanishing characterization of `relDualResLiteral S`. -/
@[simp] theorem relDualResLiteral_eq_zero_iff (S : Matrix.SymmFrobenius ι) :
    relDualResLiteral S = 0 ↔ -S ∈ ProperCone.psdCone ι := by
  have hden : 1 + ‖S‖ ≠ 0 := by positivity
  rw [relDualResLiteral_apply, div_eq_zero_iff, or_iff_left hden, norm_eq_zero,
    ProperCone.proj_eq_zero_iff, ProperCone.mem_polar_psdCone_iff]

/-- Vanishing characterization of `relCompRes Y S`. -/
@[simp] theorem relCompRes_eq_zero_iff (Y S : Matrix.SymmFrobenius ι) :
    relCompRes Y S = 0 ↔ inner ℝ Y S = 0 := by
  have hden : 1 + ‖Y‖ + ‖S‖ ≠ 0 := by positivity
  rw [relCompRes_apply, div_eq_zero_iff, or_iff_left hden, abs_eq_zero]

end DualCompResiduals

section PrimalMaxResiduals

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d₀ d₁ d₂ : ℕ} (P : GeneralSDP ι d₀ d₁ d₂)

/-- Relative primal KKT residual $\mathrm{R}_p$. -/
noncomputable def relPrimalRes (Y : Matrix.SymmFrobenius ι) : ℝ :=
  √(‖P.A Y - P.d‖ ^ 2 + ‖P.B Y - P.g‖ ^ 2 +
      ‖(ProperCone.nonnegOrthant (Fin d₂)).proj (P.h - P.C_ineq Y)‖ ^ 2) /
    (1 + √(‖P.d‖ ^ 2 + ‖P.g‖ ^ 2 + ‖P.h‖ ^ 2))
lemma relPrimalRes_def (Y : Matrix.SymmFrobenius ι) :
    relPrimalRes P Y =
      √(‖P.A Y - P.d‖ ^ 2 + ‖P.B Y - P.g‖ ^ 2 +
          ‖(ProperCone.nonnegOrthant (Fin d₂)).proj (P.h - P.C_ineq Y)‖ ^ 2) /
        (1 + √(‖P.d‖ ^ 2 + ‖P.g‖ ^ 2 + ‖P.h‖ ^ 2)) := rfl
@[grind =] lemma relPrimalRes_apply (Y : Matrix.SymmFrobenius ι) :
    relPrimalRes P Y =
      √(‖P.A Y - P.d‖ ^ 2 + ‖P.B Y - P.g‖ ^ 2 +
          ‖(ProperCone.nonnegOrthant (Fin d₂)).proj (P.h - P.C_ineq Y)‖ ^ 2) /
        (1 + √(‖P.d‖ ^ 2 + ‖P.g‖ ^ 2 + ‖P.h‖ ^ 2)) := rfl

/-- Maximum relative KKT residual
$\mathrm{R}_{\max} := \max\{\mathrm{R}_p, \mathrm{R}_d, \mathrm{R}_c\}$. -/
noncomputable def relMaxRes (Y S : Matrix.SymmFrobenius ι) : ℝ :=
  max (relPrimalRes P Y) (max (relDualRes S) (relCompRes Y S))
lemma relMaxRes_def (Y S : Matrix.SymmFrobenius ι) :
    relMaxRes P Y S = max (relPrimalRes P Y) (max (relDualRes S) (relCompRes Y S)) := rfl
@[grind =] lemma relMaxRes_apply (Y S : Matrix.SymmFrobenius ι) :
    relMaxRes P Y S = max (relPrimalRes P Y) (max (relDualRes S) (relCompRes Y S)) := rfl

/-- Nonnegativity of the relative primal KKT residual `relPrimalRes P Y`. -/
theorem relPrimalRes_nonneg (Y : Matrix.SymmFrobenius ι) :
    0 ≤ relPrimalRes P Y := div_nonneg (Real.sqrt_nonneg _) (by positivity)

private lemma sq_sum3_eq_zero_iff (a b c : ℝ) :
    a ^ 2 + b ^ 2 + c ^ 2 = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 :=
  ⟨fun h ↦
    ⟨sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg b, sq_nonneg c]) (sq_nonneg a)),
     sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg a, sq_nonneg c]) (sq_nonneg b)),
     sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg a, sq_nonneg b]) (sq_nonneg c))⟩,
   fun ⟨h1, h2, h3⟩ ↦ by simp [h1, h2, h3]⟩

/-- Vanishing characterization of `relPrimalRes P Y`. -/
@[simp] theorem relPrimalRes_eq_zero_iff (Y : Matrix.SymmFrobenius ι) :
    relPrimalRes P Y = 0 ↔ Y ∈ generalEqF P ∧ Y ∈ generalEqE P ∧ Y ∈ generalIneqI P := by
  have hden : 1 + √(‖P.d‖ ^ 2 + ‖P.g‖ ^ 2 + ‖P.h‖ ^ 2) ≠ 0 := by positivity
  rw [relPrimalRes_apply, div_eq_zero_iff, or_iff_left hden, Real.sqrt_eq_zero (by positivity),
    sq_sum3_eq_zero_iff, norm_eq_zero, norm_eq_zero, norm_eq_zero, sub_eq_zero, sub_eq_zero,
    ProperCone.proj_eq_zero_iff, ProperCone.mem_polar_iff_neg_mem_innerDual,
    (ProperCone.isSelfDual_nonnegOrthant (Fin d₂)).innerDual_eq, neg_sub]
  rfl

/-- Vanishing characterization of `relMaxRes P Y S`. -/
theorem relMaxRes_eq_zero_iff (Y S : Matrix.SymmFrobenius ι) :
    relMaxRes P Y S = 0 ↔
      Y ∈ generalEqF P ∧ Y ∈ generalEqE P ∧ Y ∈ generalIneqI P ∧
        S ∈ ProperCone.psdCone ι ∧ inner ℝ Y S = 0 := by
  have hmax : max (relPrimalRes P Y) (max (relDualRes S) (relCompRes Y S)) = 0 ↔
      relPrimalRes P Y = 0 ∧ relDualRes S = 0 ∧ relCompRes Y S = 0 :=
    ⟨fun h ↦ ⟨le_antisymm (h ▸ le_max_left _ _) (relPrimalRes_nonneg P Y),
      le_antisymm ((le_max_left _ _).trans (h ▸ le_max_right _ _)) (relDualRes_nonneg S),
      le_antisymm ((le_max_right _ _).trans (h ▸ le_max_right _ _)) (relCompRes_nonneg Y S)⟩,
      fun ⟨h1, h2, h3⟩ ↦ by simp [h1, h2, h3]⟩
  rw [relMaxRes_apply, hmax, relPrimalRes_eq_zero_iff, relDualRes_eq_zero_iff,
    relCompRes_eq_zero_iff, and_assoc, and_assoc]

/-- Vanishing characterization of `relMaxRes P Y S` when `Y ∈ ProperCone.psdCone ι`. -/
theorem relMaxRes_eq_zero_iff_of_mem_psdCone {Y : Matrix.SymmFrobenius ι}
    (hY : Y ∈ ProperCone.psdCone ι) (S : Matrix.SymmFrobenius ι) :
    relMaxRes P Y S = 0 ↔
      Y ∈ generalPrimalFeasible P ∧ S ∈ ProperCone.psdCone ι ∧ inner ℝ Y S = 0 := by
  rw [relMaxRes_eq_zero_iff, mem_generalPrimalFeasible_iff]; tauto

end PrimalMaxResiduals

/-- Every KKT tuple `(Y, y, lam, mu, S)` has zero maximum relative KKT residual. -/
theorem relMaxRes_eq_zero_of_isKKTPoint {ι : Type*} [Fintype ι] [DecidableEq ι] {d₀ d₁ d₂ : ℕ}
    {P : GeneralSDP ι d₀ d₁ d₂} {Y : Matrix.SymmFrobenius ι}
    {y : EuclideanSpace ℝ (Fin d₀)} {lam : EuclideanSpace ℝ (Fin d₁)}
    {mu : EuclideanSpace ℝ (Fin d₂)} {S : Matrix.SymmFrobenius ι}
    (hKKT : IsKKTPoint P Y y lam mu S) :
    relMaxRes P Y S = 0 :=
  (relMaxRes_eq_zero_iff P Y S).mpr
    ⟨hKKT.1, hKKT.2.1, hKKT.2.2.1, hKKT.2.2.2.2.2.2.2.1, hKKT.2.2.2.2.2.1⟩

/-- Witness showing `relDualResLiteral` is positive on `S = 1` whereas `relDualRes S = 0`. -/
theorem exists_relDualResLiteral_ne_zero_of_mem_psdCone :
    ∃ S : Matrix.SymmFrobenius Unit,
      S ∈ ProperCone.psdCone Unit ∧ relDualRes S = 0 ∧ relDualResLiteral S ≠ 0 := by
  let S : Matrix.SymmFrobenius Unit := Matrix.SymmFrobenius.symmSingle () ()
  have hS : S ∈ ProperCone.psdCone Unit := ProperCone.symmSingle_self_mem_psdCone ()
  refine ⟨S, hS, (relDualRes_eq_zero_iff S).mpr hS, ?_⟩
  rw [relDualResLiteral_apply, ProperCone.proj_of_mem hS]
  have hnorm : ‖S‖ ≠ 0 := norm_ne_zero_iff.mpr (Matrix.SymmFrobenius.symmSingle_ne_zero () ())
  positivity

end KKTResiduals

end

end Papers.arxiv_2507_13776
