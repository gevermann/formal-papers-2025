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

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Papers.arxiv_2507_13776.ALMFramework
public import Papers.arxiv_2507_13776.LowRankPhase
public import Papers.arxiv_2507_13776.Preprocessing

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Analysis.Calculus.Sard.OutermostStratum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Random Perturbation Technique and Generic Smoothness of the Low-Rank Variety

This module formalizes Subsection 4.2 (`subsec-perturnation`, including the lemma citing Tang
and Toh, Theorem 4) and the oblique-manifold remark for binary integer quadratic (BIQ) problems
(`subsec-pp`), plus a warm-start augmented Lagrangian specialization (`subsec-recover-dual`),
from Di Hou, Tianyun Tang, and Kim-Chuan Toh, "RiNNAL+: a Riemannian ALM Solver for SDP-RLT
Relaxations of Mixed-Binary Quadratic Programs" (`arXiv:2507.13776v1`,
`main.tex`), under standard Lean axioms:

1. **Shifted factor, perturbed variety $\mathcal{M}_{r,v}$, and BIQ oblique manifold**: `e1Vec`,
   `shiftedFactor`, `unshiftedFactor`, `shiftedFactor_mul_transpose_diag`, `varietyMPerturbed`,
   `mem_varietyMPerturbed_zero_iff`, `obliqueManifold`, and `bijOn_shiftedFactor_biq`.
2. **Canonical nonlinear program and LICQ**: `matEquiv`, `perturbedVarietyNLP`,
   `mem_perturbedVarietyNLP_feasibleSet_iff`, `feasibleSet_perturbedVarietyNLP_eq`,
   `HasVarietyLICQ`, `hasVarietyLICQ_iff_range_eq_top`, `hasVarietyLICQ_iff_gradient`, and
   `hasVarietyLICQ_iff_matrix_mul_eq_zero`.
3. **Generic LICQ via Morse–Sard**: `addHaar_critical_values_varietyMPerturbed_eq_zero`,
   `ae_forall_hasLICQ_varietyMPerturbed_of_isAddHaarMeasure`,
   `ae_forall_hasLICQ_varietyMPerturbed`, `interior_nonLICQ_values_varietyMPerturbed_eq_empty`,
   `dense_forall_hasLICQ_varietyMPerturbed`, `exists_norm_lt_forall_hasLICQ_varietyMPerturbed`, and
   `exists_ne_zero_norm_lt_forall_hasLICQ_varietyMPerturbed`.
4. **BIQ smoothness and non-vacuity / non-smoothness witnesses**:
   `hasVarietyLICQ_biq_of_ne_neg_one`, `hasVarietyLICQ_biq_unperturbed`,
   `exists_nondegenerate_perturbed_variety_licq_witness`,
   `exists_unperturbed_variety_not_hasLICQ_witness`, and
   `exists_perturbed_variety_not_hasLICQ_at_neg_one`.
5. **Warm-start augmented Lagrangian specialization**:
   `warmStart_augLag_kkt_and_dual_stationarity`.

## Source correspondence

From `main.tex` (`arXiv:2507.13776v1`):
- Subsection `subsec-perturnation`: `shiftedFactor`, `varietyMPerturbed`,
  `mem_varietyMPerturbed_zero_iff`, `perturbedVarietyNLP`, `HasVarietyLICQ`,
  `ae_forall_hasLICQ_varietyMPerturbed`, `dense_forall_hasLICQ_varietyMPerturbed`,
  `exists_ne_zero_norm_lt_forall_hasLICQ_varietyMPerturbed`.
- Subsection `subsec-pp`: `obliqueManifold`, `bijOn_shiftedFactor_biq`,
  `hasVarietyLICQ_biq_unperturbed`.
- Subsections `subsec-ALM` and `subsec-recover-dual`:
  `warmStart_augLag_kkt_and_dual_stationarity`.

-/

@[expose] public section

namespace Papers.arxiv_2507_13776

open Matrix MeasureTheory
open scoped Gradient ContDiff

/-! ### Shifted factor, perturbed variety $\mathcal{M}_{r,v}$, and BIQ oblique manifold -/

section PerturbedVariety

/-- First standard basis vector $e_1 = (1, 0, \dots, 0)^\top \in \mathbb{R}^r$ for `r ≠ 0`. -/
def e1Vec (r : ℕ) [NeZero r] : Fin r → ℝ := Pi.single 0 1

/-- Definitional formula for `e1Vec`. -/
lemma e1Vec_def (r : ℕ) [NeZero r] : e1Vec r = Pi.single 0 1 := rfl

@[simp, grind =] lemma e1Vec_zero (r : ℕ) [NeZero r] : e1Vec r 0 = 1 := by simp [e1Vec_def]

@[simp, grind =] lemma e1Vec_of_ne_zero {r : ℕ} [NeZero r] {j : Fin r} (hj : j ≠ 0) :
    e1Vec r j = 0 := by simp [e1Vec_def, hj]

@[simp] lemma e1Vec_dotProduct_self (r : ℕ) [NeZero r] : e1Vec r ⬝ᵥ e1Vec r = 1 := by
  simp [e1Vec_def, dotProduct, Pi.single_apply]

/-- Shifted low-rank factor $2R - e e_1^\top \in \mathbb{R}^{n \times r}$. -/
def shiftedFactor {n r : ℕ} [NeZero r] (R : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin n) (Fin r) ℝ :=
  (2 : ℝ) • R - Matrix.vecMulVec (fun _ ↦ 1) (e1Vec r)

/-- Definitional formula for `shiftedFactor`. -/
lemma shiftedFactor_def {n r : ℕ} [NeZero r] (R : Matrix (Fin n) (Fin r) ℝ) :
    shiftedFactor R = (2 : ℝ) • R - Matrix.vecMulVec (fun _ ↦ 1) (e1Vec r) := rfl

@[simp, grind =] lemma shiftedFactor_apply {n r : ℕ} [NeZero r]
    (R : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) (j : Fin r) :
    shiftedFactor R i j = 2 * R i j - e1Vec r j := by
  simp [shiftedFactor_def, Matrix.vecMulVec_apply]

/-- Inverse affine shift $\widetilde{R} \mapsto \frac{1}{2}(\widetilde{R} + e e_1^\top)$
recovering `R` from `shiftedFactor R`. -/
noncomputable def unshiftedFactor {n r : ℕ} [NeZero r] (Rtilde : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin n) (Fin r) ℝ :=
  (1 / 2 : ℝ) • (Rtilde + Matrix.vecMulVec (fun _ ↦ 1) (e1Vec r))

/-- Definitional formula for `unshiftedFactor`. -/
lemma unshiftedFactor_def {n r : ℕ} [NeZero r] (Rtilde : Matrix (Fin n) (Fin r) ℝ) :
    unshiftedFactor Rtilde = (1 / 2 : ℝ) • (Rtilde + Matrix.vecMulVec (fun _ ↦ 1) (e1Vec r)) :=
  rfl

@[simp, grind =] lemma unshiftedFactor_apply {n r : ℕ} [NeZero r]
    (Rtilde : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) (j : Fin r) :
    unshiftedFactor Rtilde i j = (1 / 2 : ℝ) * (Rtilde i j + e1Vec r j) := by
  simp [unshiftedFactor_def, Matrix.vecMulVec_apply]

/-- `unshiftedFactor` is a left inverse to `shiftedFactor`. -/
@[simp] theorem unshiftedFactor_shiftedFactor {n r : ℕ} [NeZero r]
    (R : Matrix (Fin n) (Fin r) ℝ) : unshiftedFactor (shiftedFactor R) = R := by
  ext i j; simp only [unshiftedFactor_apply, shiftedFactor_apply]; ring

/-- `unshiftedFactor` is a right inverse to `shiftedFactor`. -/
@[simp] theorem shiftedFactor_unshiftedFactor {n r : ℕ} [NeZero r]
    (Rtilde : Matrix (Fin n) (Fin r) ℝ) : shiftedFactor (unshiftedFactor Rtilde) = Rtilde := by
  ext i j; simp only [shiftedFactor_apply, unshiftedFactor_apply]; ring

/-- Injectivity of `shiftedFactor`. -/
theorem shiftedFactor_injective (n r : ℕ) [NeZero r] :
    Function.Injective (shiftedFactor (n := n) (r := r)) :=
  Function.LeftInverse.injective (unshiftedFactor_shiftedFactor (n := n) (r := r))

/-- Exact diagonal identity for the Gram matrix of `shiftedFactor R`:
`((shiftedFactor R) * (shiftedFactor R)ᵀ) i i = 4 * ((R * Rᵀ) i i - R i 0) + 1`. -/
theorem shiftedFactor_mul_transpose_diag {n r : ℕ} [NeZero r]
    (R : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) :
    ((shiftedFactor R) * (shiftedFactor R)ᵀ) i i = 4 * ((R * Rᵀ) i i - R i 0) + 1 := by
  have he1 : (∑ j : Fin r, R i j * e1Vec r j) = R i 0 := by simp [e1Vec_def, Pi.single_apply]
  have he2 : (∑ j : Fin r, e1Vec r j * e1Vec r j) = 1 := by simp [e1Vec_def, Pi.single_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, shiftedFactor_apply]
  have hexp : (∑ j : Fin r, (2 * R i j - e1Vec r j) * (2 * R i j - e1Vec r j)) =
      4 * (∑ j : Fin r, R i j * R i j) - 4 * (∑ j : Fin r, R i j * e1Vec r j) +
        ∑ j : Fin r, e1Vec r j * e1Vec r j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, he1, he2]; ring

/-- Perturbed algebraic variety
$\mathcal{M}_{r,v} := \{R \in \mathbb{R}^{n \times r} : A R = b e_1^\top,\
\mathrm{diag}_B((2R - e e_1^\top)(2R - e e_1^\top)^\top) = e + v\}$. -/
def varietyMPerturbed {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) (r : ℕ) [NeZero r] (v : ↥B → ℝ) : Set (Matrix (Fin n) (Fin r) ℝ) :=
  {R | A * R = Matrix.vecMulVec b (e1Vec r) ∧
    ∀ i : ↥B, ((shiftedFactor R) * (shiftedFactor R)ᵀ) i.1 i.1 = 1 + v i}

/-- Definitional set formula for `varietyMPerturbed`. -/
lemma varietyMPerturbed_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) (r : ℕ) [NeZero r] (v : ↥B → ℝ) :
    varietyMPerturbed A b B r v =
      {R | A * R = Matrix.vecMulVec b (e1Vec r) ∧
        ∀ i : ↥B, ((shiftedFactor R) * (shiftedFactor R)ᵀ) i.1 i.1 = 1 + v i} := rfl

@[simp, grind =] lemma mem_varietyMPerturbed_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (B : Finset (Fin n)) (r : ℕ) [NeZero r] (v : ↥B → ℝ)
    (R : Matrix (Fin n) (Fin r) ℝ) :
    R ∈ varietyMPerturbed A b B r v ↔
      A * R = Matrix.vecMulVec b (e1Vec r) ∧
      ∀ i : ↥B, ((shiftedFactor R) * (shiftedFactor R)ᵀ) i.1 i.1 = 1 + v i := .rfl

/-- Exact recovery of the unperturbed algebraic variety $\mathcal{M}_r$ at $v = 0$:
`R ∈ varietyMPerturbed A b B r 0` iff `A * R = b e₁ᵀ` and `∀ i ∈ B, (R * Rᵀ) i i = R i 0`. -/
theorem mem_varietyMPerturbed_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (B : Finset (Fin n)) (r : ℕ) [NeZero r]
    (R : Matrix (Fin n) (Fin r) ℝ) :
    R ∈ varietyMPerturbed A b B r 0 ↔
      A * R = Matrix.vecMulVec b (Pi.single 0 1) ∧ ∀ i ∈ B, (R * Rᵀ) i i = R i 0 := by
  rw [mem_varietyMPerturbed_iff, e1Vec_def]
  simp only [Pi.zero_apply, add_zero, shiftedFactor_mul_transpose_diag, Subtype.forall]
  exact and_congr Iff.rfl (forall₂_congr fun _ _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)

/-- Exact set equality `varietyMPerturbed A b B r 0 = varietyM A b B r`. -/
theorem varietyMPerturbed_zero_eq_varietyM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (B : Finset (Fin n)) (r : ℕ) [NeZero r] :
    varietyMPerturbed A b B r 0 = varietyM A b B r := by
  ext R
  rw [mem_varietyMPerturbed_zero_iff, mem_varietyM_iff]

/-- Oblique manifold $\mathcal{OB}(n, r) := \{R \in \mathbb{R}^{n \times r} :
\mathrm{diag}(R R^\top) = e\}$. -/
def obliqueManifold (n r : ℕ) : Set (Matrix (Fin n) (Fin r) ℝ) :=
  {R | ∀ i : Fin n, (R * Rᵀ) i i = 1}

/-- Definitional set formula for `obliqueManifold`. -/
lemma obliqueManifold_def (n r : ℕ) :
    obliqueManifold n r = {R | ∀ i : Fin n, (R * Rᵀ) i i = 1} := rfl

@[simp, grind =] lemma mem_obliqueManifold_iff (n r : ℕ) (R : Matrix (Fin n) (Fin r) ℝ) :
    R ∈ obliqueManifold n r ↔ ∀ i : Fin n, (R * Rᵀ) i i = 1 := .rfl

/-- For BIQ problems (`m = 0`, `B = Finset.univ`), `shiftedFactor` restricts to a bijection
from the unperturbed variety `varietyMPerturbed 0 b Finset.univ r 0` onto `obliqueManifold n r`. -/
theorem bijOn_shiftedFactor_biq {n r : ℕ} [NeZero r] (b : Fin 0 → ℝ) :
    Set.BijOn (shiftedFactor (n := n) (r := r))
      (varietyMPerturbed (0 : Matrix (Fin 0) (Fin n) ℝ) b Finset.univ r 0)
      (obliqueManifold n r) := by
  refine ⟨fun R hR i ↦ by simpa using hR.2 ⟨i, Finset.mem_univ i⟩,
    (shiftedFactor_injective n r).injOn, fun Rtilde hRtilde ↦
      ⟨unshiftedFactor Rtilde, ⟨by ext i; exact Fin.elim0 i, fun i ↦ by
        simpa [shiftedFactor_unshiftedFactor] using hRtilde i.1⟩,
        shiftedFactor_unshiftedFactor Rtilde⟩⟩

end PerturbedVariety

/-! ### Canonical `Optimization.NonlinearProgram` formulation and LICQ -/

section NonlinearProgramFormulation

/-- Canonical linear equivalence `EuclideanSpace ℝ (Fin n × Fin r) ≃ₗ[ℝ] Matrix (Fin n) (Fin r) ℝ`
identifying Hilbert–Frobenius Euclidean vectors with real `n × r` matrices. -/
def matEquiv (n r : ℕ) : EuclideanSpace ℝ (Fin n × Fin r) ≃ₗ[ℝ] Matrix (Fin n) (Fin r) ℝ where
  toFun X := Matrix.of fun i j ↦ X (i, j)
  invFun R := WithLp.toLp 2 fun p : Fin n × Fin r ↦ R p.1 p.2
  left_inv X := by ext ⟨i, j⟩; rfl
  right_inv R := by ext i j; rfl
  map_add' _ _ := by ext i j; rfl
  map_smul' _ _ := by ext i j; rfl

@[simp, grind =] lemma matEquiv_apply {n r : ℕ} (X : EuclideanSpace ℝ (Fin n × Fin r))
    (i : Fin n) (j : Fin r) : matEquiv n r X i j = X (i, j) := rfl

@[simp, grind =] lemma matEquiv_symm_apply {n r : ℕ} (R : Matrix (Fin n) (Fin r) ℝ)
    (p : Fin n × Fin r) : (matEquiv n r).symm R p = R p.1 p.2 := rfl

/-- Canonical `Optimization.NonlinearProgram` encoding the equality constraints of
`varietyMPerturbed A b B r v` over `EuclideanSpace ℝ (Fin n × Fin r)`. -/
noncomputable def perturbedVarietyNLP {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (B : Finset (Fin n)) (r : ℕ) [NeZero r] (v : ↥B → ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n × Fin r))
      ((Fin m × Fin r) ⊕ ↥B) Empty where
  obj _ := 0
  eqCon idx X := match idx with
    | .inl (i, j) => (A * matEquiv n r X - Matrix.vecMulVec b (e1Vec r)) i j
    | .inr i =>
        ((shiftedFactor (matEquiv n r X)) * (shiftedFactor (matEquiv n r X))ᵀ) i.1 i.1 -
          (1 + v i)
  ineqCon j _ := j.elim

@[simp, grind =] lemma perturbedVarietyNLP_eqCon_inl {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (B : Finset (Fin n)) (r : ℕ) [NeZero r] (v : ↥B → ℝ)
    (p : Fin m × Fin r) (X : EuclideanSpace ℝ (Fin n × Fin r)) :
    (perturbedVarietyNLP A b B r v).eqCon (.inl p) X =
      (A * matEquiv n r X - Matrix.vecMulVec b (e1Vec r)) p.1 p.2 := rfl

@[simp, grind =] lemma perturbedVarietyNLP_eqCon_inr {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (B : Finset (Fin n)) (r : ℕ) [NeZero r] (v : ↥B → ℝ)
    (i : ↥B) (X : EuclideanSpace ℝ (Fin n × Fin r)) :
    (perturbedVarietyNLP A b B r v).eqCon (.inr i) X =
      ((shiftedFactor (matEquiv n r X)) * (shiftedFactor (matEquiv n r X))ᵀ) i.1 i.1 -
        (1 + v i) := rfl

@[simp, grind =] lemma perturbedVarietyNLP_ineqCon {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (B : Finset (Fin n)) (r : ℕ) [NeZero r] (v : ↥B → ℝ) (j : Empty) :
    (perturbedVarietyNLP A b B r v).ineqCon j = fun _ ↦ j.elim := funext fun _ ↦ j.elim

/-- Exact correspondence between `(perturbedVarietyNLP A b B r v).feasibleSet` and
`varietyMPerturbed A b B r v`. -/
theorem mem_perturbedVarietyNLP_feasibleSet_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (B : Finset (Fin n)) (r : ℕ) [NeZero r] (v : ↥B → ℝ)
    (X : EuclideanSpace ℝ (Fin n × Fin r)) :
    X ∈ (perturbedVarietyNLP A b B r v).feasibleSet ↔
      matEquiv n r X ∈ varietyMPerturbed A b B r v := by
  rw [Optimization.NonlinearProgram.mem_feasibleSet_iff,
    Optimization.NonlinearProgram.isFeasible_iff, mem_varietyMPerturbed_iff]
  refine ⟨fun ⟨h1, _⟩ ↦ ⟨Matrix.ext fun i j ↦ sub_eq_zero.mp (by simpa using h1 (.inl (i, j))),
    fun i ↦ sub_eq_zero.mp (by simpa using h1 (.inr i))⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, fun j ↦ j.elim⟩⟩
  rintro (⟨i, j⟩ | i) <;> simp [h1, h2]

/-- Inverse membership characterization of `varietyMPerturbed A b B r v` via
`(perturbedVarietyNLP A b B r v).feasibleSet`. -/
theorem mem_varietyMPerturbed_iff_symm_mem_feasibleSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (B : Finset (Fin n)) (r : ℕ) [NeZero r] (v : ↥B → ℝ)
    (R : Matrix (Fin n) (Fin r) ℝ) :
    R ∈ varietyMPerturbed A b B r v ↔
      (matEquiv n r).symm R ∈ (perturbedVarietyNLP A b B r v).feasibleSet := by
  rw [mem_perturbedVarietyNLP_feasibleSet_iff, LinearEquiv.apply_symm_apply]

/-- Set equality identifying `(perturbedVarietyNLP A b B r v).feasibleSet` with the image of
`varietyMPerturbed A b B r v` under `(matEquiv n r).symm`. -/
theorem feasibleSet_perturbedVarietyNLP_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (B : Finset (Fin n)) (r : ℕ) [NeZero r] (v : ↥B → ℝ) :
    (perturbedVarietyNLP A b B r v).feasibleSet =
      (matEquiv n r).symm '' varietyMPerturbed A b B r v := by
  ext X
  refine ⟨fun hX ↦ ⟨matEquiv n r X, (mem_perturbedVarietyNLP_feasibleSet_iff A b B r v X).1 hX,
    (matEquiv n r).symm_apply_apply X⟩, ?_⟩
  rintro ⟨R, hR, rfl⟩; exact (mem_varietyMPerturbed_iff_symm_mem_feasibleSet A b B r v R).1 hR

/-- Linear independence constraint qualification (LICQ) of `varietyMPerturbed A b B r v` at
`R : Matrix (Fin n) (Fin r) ℝ`, defined via `(perturbedVarietyNLP A b B r v).HasLICQ`. -/
def HasVarietyLICQ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) (r : ℕ) [NeZero r] (v : ↥B → ℝ)
    (R : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  (perturbedVarietyNLP A b B r v).HasLICQ ((matEquiv n r).symm R)

@[simp, grind =] lemma hasVarietyLICQ_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (B : Finset (Fin n)) (r : ℕ) [NeZero r] (v : ↥B → ℝ)
    (R : Matrix (Fin n) (Fin r) ℝ) :
    HasVarietyLICQ A b B r v R ↔
      (perturbedVarietyNLP A b B r v).HasLICQ ((matEquiv n r).symm R) := .rfl

/-- Surjective-range characterization of `HasVarietyLICQ`. -/
theorem hasVarietyLICQ_iff_range_eq_top {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (B : Finset (Fin n)) (r : ℕ) [NeZero r] (v : ↥B → ℝ)
    (R : Matrix (Fin n) (Fin r) ℝ) :
    HasVarietyLICQ A b B r v R ↔
      (ContinuousLinearMap.pi (Sum.elim
        (fun i : (Fin m × Fin r) ⊕ ↥B ↦
          fderiv ℝ ((perturbedVarietyNLP A b B r v).eqCon i) ((matEquiv n r).symm R))
        (fun j : {j : Empty //
            (perturbedVarietyNLP A b B r v).ineqCon j ((matEquiv n r).symm R) = 0} ↦
          j.1.elim))).range = ⊤ := by
  rw [hasVarietyLICQ_iff, Optimization.NonlinearProgram.hasLICQ_iff_range_eq_top,
    show (fun j : {j : Empty //
      (perturbedVarietyNLP A b B r v).ineqCon j ((matEquiv n r).symm R) = 0} ↦
      fderiv ℝ ((perturbedVarietyNLP A b B r v).ineqCon j.1) ((matEquiv n r).symm R)) =
      fun j ↦ j.1.elim from funext fun j ↦ j.1.elim]

/-- Gradient characterization of `HasVarietyLICQ` on `EuclideanSpace ℝ (Fin n × Fin r)`. -/
theorem hasVarietyLICQ_iff_gradient {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (B : Finset (Fin n)) (r : ℕ) [NeZero r] (v : ↥B → ℝ)
    (R : Matrix (Fin n) (Fin r) ℝ) :
    HasVarietyLICQ A b B r v R ↔
      LinearIndependent ℝ (Sum.elim
        (fun i : (Fin m × Fin r) ⊕ ↥B ↦
          ∇ ((perturbedVarietyNLP A b B r v).eqCon i) ((matEquiv n r).symm R))
        (fun j : {j : Empty //
            (perturbedVarietyNLP A b B r v).ineqCon j ((matEquiv n r).symm R) = 0} ↦
          j.1.elim)) := by
  rw [hasVarietyLICQ_iff, Optimization.NonlinearProgram.hasLICQ_iff_gradient,
    show (fun j : {j : Empty //
      (perturbedVarietyNLP A b B r v).ineqCon j ((matEquiv n r).symm R) = 0} ↦
      ∇ ((perturbedVarietyNLP A b B r v).ineqCon j.1) ((matEquiv n r).symm R)) =
      fun j ↦ j.1.elim from funext fun j ↦ j.1.elim]

private noncomputable def eqLinMap {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) :
    EuclideanSpace ℝ (Fin n × Fin r) →L[ℝ] ((Fin m × Fin r) → ℝ) :=
  let L : EuclideanSpace ℝ (Fin n × Fin r) →ₗ[ℝ] ((Fin m × Fin r) → ℝ) :=
    { toFun := fun X p ↦ (A * matEquiv n r X) p.1 p.2
      map_add' := fun X Y ↦ by ext ⟨i, j⟩; simp [map_add, Matrix.mul_add]
      map_smul' := fun c X ↦ by ext ⟨i, j⟩; simp [map_smul, Matrix.mul_smul] }
  ⟨L, LinearMap.continuous_of_finiteDimensional L⟩

private lemma eqLinMap_apply {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (X : EuclideanSpace ℝ (Fin n × Fin r)) (p : Fin m × Fin r) :
    eqLinMap A r X p = (A * matEquiv n r X) p.1 p.2 := rfl

private lemma eqLinMap_surjective_of_rank_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (r : ℕ) (hA : A.rank = m) : Function.Surjective (eqLinMap A r) := by
  have hrange : LinearMap.range A.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [← Matrix.rank, hA, Module.finrank_fin_fun])
  intro Y
  have hcol : ∀ j : Fin r, ∃ c : Fin n → ℝ, A *ᵥ c = fun i ↦ Y (i, j) := fun j ↦ by
    change (fun i ↦ Y (i, j)) ∈ LinearMap.range A.mulVecLin; rw [hrange]; trivial
  choose col hcol using hcol
  refine ⟨(matEquiv n r).symm (Matrix.of fun k j ↦ col j k), funext fun ⟨i, j⟩ ↦ ?_⟩
  rw [eqLinMap_apply]
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (hcol j) i

private noncomputable def shiftedSqMap (n : ℕ) (B : Finset (Fin n)) (r : ℕ) [NeZero r]
    (X : EuclideanSpace ℝ (Fin n × Fin r)) : ↥B → ℝ :=
  fun i ↦ ((shiftedFactor (matEquiv n r X)) * (shiftedFactor (matEquiv n r X))ᵀ) i.1 i.1 - 1

private noncomputable def shiftedSqDeriv {n r : ℕ} [NeZero r] (B : Finset (Fin n))
    (X : EuclideanSpace ℝ (Fin n × Fin r)) :
    EuclideanSpace ℝ (Fin n × Fin r) →L[ℝ] (↥B → ℝ) :=
  let L : EuclideanSpace ℝ (Fin n × Fin r) →ₗ[ℝ] (↥B → ℝ) :=
    { toFun := fun V i ↦ 4 * ∑ j : Fin r, (shiftedFactor (matEquiv n r X)) i.1 j * V (i.1, j)
      map_add' := fun V₁ V₂ ↦ by
        ext i; simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib, Pi.add_apply]
      map_smul' := fun c V ↦ by
        ext i; simp only [PiLp.smul_apply, smul_eq_mul, Pi.smul_apply, RingHom.id_apply]
        rw [Finset.sum_congr rfl fun j _ ↦ show
          shiftedFactor (matEquiv n r X) i.1 j * (c * V (i.1, j)) =
            c * (shiftedFactor (matEquiv n r X) i.1 j * V (i.1, j)) from by ring,
          ← Finset.mul_sum]; ring }
  ⟨L, LinearMap.continuous_of_finiteDimensional L⟩

private lemma shiftedSqDeriv_apply {n r : ℕ} [NeZero r] (B : Finset (Fin n))
    (X V : EuclideanSpace ℝ (Fin n × Fin r)) (i : ↥B) :
    shiftedSqDeriv B X V i =
      4 * ∑ j : Fin r, (shiftedFactor (matEquiv n r X)) i.1 j * V (i.1, j) := rfl

private lemma hasFDerivAt_shiftedSqMap {n r : ℕ} [NeZero r] (B : Finset (Fin n))
    (X : EuclideanSpace ℝ (Fin n × Fin r)) :
    HasFDerivAt (shiftedSqMap n B r) (shiftedSqDeriv B X) X := by
  refine hasFDerivAt_pi'.2 fun i ↦ ?_
  have hterm : ∀ j : Fin r, HasFDerivAt
      (fun Y : EuclideanSpace ℝ (Fin n × Fin r) ↦ (2 * Y (i.1, j) - e1Vec r j) ^ 2)
      ((4 * shiftedFactor (matEquiv n r X) i.1 j) •
        (EuclideanSpace.proj (𝕜 := ℝ) (i.1, j) :
          EuclideanSpace ℝ (Fin n × Fin r) →L[ℝ] ℝ)) X := fun j ↦ by
    have haff : HasFDerivAt
        (fun Y : EuclideanSpace ℝ (Fin n × Fin r) ↦ 2 * Y (i.1, j) - e1Vec r j)
        ((2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (i.1, j) :
          EuclideanSpace ℝ (Fin n × Fin r) →L[ℝ] ℝ)) X :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (i.1, j)).hasFDerivAt).const_mul (2 : ℝ)).sub_const _
    convert haff.pow 2 using 1
    ext V; simp [shiftedFactor_apply, smul_eq_mul]; ring
  convert (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j).sub_const (1 : ℝ) using 1
  · ext Y; simp [shiftedSqMap, Matrix.mul_apply, sq]
  · ext V; simp [shiftedSqDeriv_apply, Finset.mul_sum, mul_assoc]

private lemma contDiff_shiftedSqMap {n r : ℕ} [NeZero r] (B : Finset (Fin n)) :
    ContDiff ℝ (⊤ : ℕ∞ω) (shiftedSqMap n B r) := by
  refine contDiff_pi.2 fun i ↦ ?_
  rw [show (fun X : EuclideanSpace ℝ (Fin n × Fin r) ↦ shiftedSqMap n B r X i) =
      fun X ↦ (∑ j : Fin r,
        (2 * (EuclideanSpace.proj (𝕜 := ℝ) (i.1, j) X) - e1Vec r j) ^ 2) - 1 from
      funext fun X ↦ by simp [shiftedSqMap, Matrix.mul_apply, sq]]
  exact (ContDiff.sum fun j _ ↦ ((contDiff_const.mul
    (EuclideanSpace.proj (𝕜 := ℝ) (i.1, j)).contDiff).sub contDiff_const).pow 2).sub contDiff_const

private lemma fderiv_perturbedVarietyNLP_eqCon_inl {m n r : ℕ} [NeZero r]
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (B : Finset (Fin n)) (v : ↥B → ℝ)
    (p : Fin m × Fin r) (X : EuclideanSpace ℝ (Fin n × Fin r)) :
    fderiv ℝ ((perturbedVarietyNLP A b B r v).eqCon (.inl p)) X =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) p).comp (eqLinMap A r) :=
  (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) p).comp
    (eqLinMap A r)).hasFDerivAt.sub_const (Matrix.vecMulVec b (e1Vec r) p.1 p.2)).fderiv

private lemma fderiv_perturbedVarietyNLP_eqCon_inr {m n r : ℕ} [NeZero r]
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (B : Finset (Fin n)) (v : ↥B → ℝ)
    (i : ↥B) (X : EuclideanSpace ℝ (Fin n × Fin r)) :
    fderiv ℝ ((perturbedVarietyNLP A b B r v).eqCon (.inr i)) X =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).comp (shiftedSqDeriv B X) := by
  rw [show (perturbedVarietyNLP A b B r v).eqCon (.inr i) = fun Y ↦ shiftedSqMap n B r Y i - v i
    from funext fun Y ↦ by simp [shiftedSqMap]; ring]
  exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).hasFDerivAt.comp X
    (hasFDerivAt_shiftedSqMap B X)).sub_const _).fderiv

private lemma hasGradientAt_perturbedVarietyNLP_eqCon_inl {m n r : ℕ} [NeZero r]
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (B : Finset (Fin n)) (v : ↥B → ℝ)
    (p : Fin m × Fin r) (X : EuclideanSpace ℝ (Fin n × Fin r)) :
    HasGradientAt ((perturbedVarietyNLP A b B r v).eqCon (.inl p))
      ((matEquiv n r).symm (Matrix.of fun k j' ↦ if j' = p.2 then A p.1 k else 0)) X := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let L : EuclideanSpace ℝ (Fin n × Fin r) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) p).comp (eqLinMap A r)
  have hder : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n × Fin r))
      ((matEquiv n r).symm (Matrix.of fun k j' ↦ if j' = p.2 then A p.1 k else 0)) = L := by
    ext V
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, RCLike.conj_to_real, Fintype.sum_prod_type, matEquiv_symm_apply,
      Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      L, ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
      eqLinMap_apply, Matrix.mul_apply, matEquiv_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hder]
  exact L.hasFDerivAt.sub_const (Matrix.vecMulVec b (e1Vec r) p.1 p.2)

private lemma hasGradientAt_perturbedVarietyNLP_eqCon_inr {m n r : ℕ} [NeZero r]
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (B : Finset (Fin n)) (v : ↥B → ℝ)
    (i : ↥B) (R : Matrix (Fin n) (Fin r) ℝ) :
    HasGradientAt ((perturbedVarietyNLP A b B r v).eqCon (.inr i))
      ((matEquiv n r).symm (Matrix.of fun k j ↦ if k = i.1 then 4 * shiftedFactor R i.1 j else 0))
      ((matEquiv n r).symm R) := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfn : (perturbedVarietyNLP A b B r v).eqCon (.inr i) =
      fun Y ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i ∘ shiftedSqMap n B r) Y -
        v i := by
    ext Y; simp [shiftedSqMap]; ring
  have hder : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n × Fin r))
      ((matEquiv n r).symm
        (Matrix.of fun k j ↦ if k = i.1 then 4 * shiftedFactor R i.1 j else 0)) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).comp
        (shiftedSqDeriv B ((matEquiv n r).symm R)) := by
    ext V
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, RCLike.conj_to_real, Fintype.sum_prod_type, matEquiv_symm_apply,
      Matrix.of_apply, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.proj_apply, shiftedSqDeriv_apply, Finset.mul_sum,
      LinearEquiv.apply_symm_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfn, hder]
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).hasFDerivAt.comp
    ((matEquiv n r).symm R) (hasFDerivAt_shiftedSqMap B ((matEquiv n r).symm R))).sub_const (v i)

/-- Explicit matrix characterization of `HasVarietyLICQ A b B r v R`: no nontrivial pair
`(Λ, μ)` satisfies `Aᵀ * Λ + diag_B(μ) * (2R - e e_1ᵀ) = 0`. -/
theorem hasVarietyLICQ_iff_matrix_mul_eq_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (B : Finset (Fin n)) (r : ℕ) [NeZero r] (v : ↥B → ℝ)
    (R : Matrix (Fin n) (Fin r) ℝ) :
    HasVarietyLICQ A b B r v R ↔
      ∀ (Λ : Matrix (Fin m) (Fin r) ℝ) (μ : ↥B → ℝ),
        (∀ (k : Fin n) (j : Fin r), (Aᵀ * Λ) k j +
          (if hk : k ∈ B then μ ⟨k, hk⟩ * shiftedFactor R k j else 0) = 0) →
        Λ = 0 ∧ μ = 0 := by
  classical
  rw [hasVarietyLICQ_iff, Optimization.NonlinearProgram.hasLICQ_iff_forall_sum_eq_zero]
  let toDual := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n × Fin r))
  have hgrad1 : ∀ p, fderiv ℝ ((perturbedVarietyNLP A b B r v).eqCon (.inl p))
      ((matEquiv n r).symm R) =
      toDual ((matEquiv n r).symm (Matrix.of fun k j' ↦ if j' = p.2 then A p.1 k else 0)) :=
    fun p ↦ (hasGradientAt_perturbedVarietyNLP_eqCon_inl A b B v p _).hasFDerivAt.fderiv
  have hgrad2 : ∀ i, fderiv ℝ ((perturbedVarietyNLP A b B r v).eqCon (.inr i))
      ((matEquiv n r).symm R) = toDual ((matEquiv n r).symm
        (Matrix.of fun k j ↦ if k = i.1 then 4 * shiftedFactor R i.1 j else 0)) :=
    fun i ↦ (hasGradientAt_perturbedVarietyNLP_eqCon_inr A b B v i R).hasFDerivAt.fderiv
  have hdual_zero : ∀ g, toDual g = 0 ↔ g = 0 := fun g ↦ map_eq_zero_iff _ toDual.injective
  have hsum_eq : ∀ (Λ : Matrix (Fin m) (Fin r) ℝ) (μ : ↥B → ℝ),
      (∑ idx : (Fin m × Fin r) ⊕ ↥B,
        (Sum.elim (fun p : Fin m × Fin r ↦ Λ p.1 p.2) μ idx) •
          fderiv ℝ ((perturbedVarietyNLP A b B r v).eqCon idx) ((matEquiv n r).symm R)) =
      toDual ((matEquiv n r).symm (Matrix.of fun k j ↦
        (Aᵀ * Λ) k j + if hk : k ∈ B then (4 * μ ⟨k, hk⟩) * shiftedFactor R k j else 0)) := by
    intro Λ μ
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp_rw [Sum.elim_inl, Sum.elim_inr, hgrad1, hgrad2, ← map_smul, ← map_sum, ← map_add]
    congr 1; ext ⟨k, j⟩
    simp only [matEquiv_symm_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    have h1 : (∑ i : Fin m, ∑ j' : Fin r, Λ i j' * if j = j' then A i k else 0) =
        ∑ i : Fin m, A i k * Λ i j := Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [hj'.symm]) (by simp)]; simp [mul_comm]
    have h2 : (∑ i : ↥B, μ i * if k = i.1 then 4 * shiftedFactor R i.1 j else 0) =
        if hk : k ∈ B then 4 * μ ⟨k, hk⟩ * shiftedFactor R k j else 0 := by
      by_cases hk : k ∈ B
      · simp only [hk, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨k, hk⟩
          (fun b _ hb ↦ by have hne : k ≠ b.1 := fun h ↦ hb (Subtype.ext h.symm); simp [hne])
          (by simp)]
        simp; ring
      · simp only [hk, ↓reduceDIte]
        exact Finset.sum_eq_zero fun b _ ↦ by
          have hne : k ≠ b.1 := fun h ↦ hk (h ▸ b.2); simp [hne]
    rw [h1, h2]
  constructor
  · intro hlicq Λ μ hrel
    have hspec := hlicq (Sum.elim (fun p : Fin m × Fin r ↦ Λ p.1 p.2) (fun i ↦ (1 / 4 : ℝ) * μ i))
      Empty.elim (fun j ↦ j.elim) (by
        rw [Fintype.sum_empty (ι := Empty), add_zero, hsum_eq, hdual_zero]
        ext ⟨k, j⟩
        simp only [matEquiv_symm_apply, Matrix.of_apply, PiLp.zero_apply]
        have hrel' := hrel k j
        by_cases hk : k ∈ B
        · simp only [hk, ↓reduceDIte] at hrel' ⊢
          rw [show 4 * ((1 / 4 : ℝ) * μ ⟨k, hk⟩) = μ ⟨k, hk⟩ by ring]; exact hrel'
        · simp only [hk, ↓reduceDIte] at hrel' ⊢; exact hrel')
    refine ⟨Matrix.ext fun i j ↦ congrFun hspec.1 (.inl (i, j)), funext fun i ↦ ?_⟩
    have hi : (1 / 4 : ℝ) * μ i = 0 := by
      simpa only [Sum.elim_inr, Pi.zero_apply] using congrFun hspec.1 (.inr i)
    rw [Pi.zero_apply]; linarith
  · intro hmat c lam _ hsum
    rw [Fintype.sum_empty (ι := Empty), add_zero] at hsum
    let Λ : Matrix (Fin m) (Fin r) ℝ := Matrix.of fun i j ↦ c (.inl (i, j))
    let μ : ↥B → ℝ := fun i ↦ 4 * c (.inr i)
    have hceq : c = Sum.elim (fun p : Fin m × Fin r ↦ Λ p.1 p.2) (fun i ↦ (1 / 4 : ℝ) * μ i) := by
      ext (⟨i, j⟩ | i) <;> simp [Λ, μ]
    rw [hceq, hsum_eq, hdual_zero] at hsum
    have hmat' := hmat Λ μ fun k j ↦ by
      have hk := congrFun (congrArg WithLp.ofLp hsum) (k, j)
      simpa only [matEquiv_symm_apply, Matrix.of_apply, PiLp.zero_apply,
        show ∀ x : ℝ, 4 * ((1 / 4 : ℝ) * x) = x from fun x ↦ by ring] using hk
    refine ⟨funext fun idx ↦ ?_, funext fun j ↦ j.elim⟩
    rcases idx with ⟨i, j⟩ | i
    · exact congrArg (fun M : Matrix (Fin m) (Fin r) ℝ ↦ M i j) hmat'.1
    · have hμ : 4 * c (.inr i) = 0 := congrFun hmat'.2 i
      rw [Pi.zero_apply]; linarith

end NonlinearProgramFormulation

/-! ### Generic LICQ via Morse–Sard (`subsec-perturnation`) -/

section GenericLICQ

private lemma hasVarietyLICQ_iff_surjective_fderiv_restrict {m n r : ℕ} [NeZero r]
    {A : Matrix (Fin m) (Fin n) ℝ} (b : Fin m → ℝ) (B : Finset (Fin n)) (v : ↥B → ℝ)
    (hA : A.rank = m) (R₀ : EuclideanSpace ℝ (Fin n × Fin r))
    (H : ↥(LinearMap.ker (eqLinMap A r :
      EuclideanSpace ℝ (Fin n × Fin r) →ₗ[ℝ] (Fin m × Fin r → ℝ)))) :
    HasVarietyLICQ A b B r v (matEquiv n r (R₀ + H.1)) ↔
      Function.Surjective (fderiv ℝ (fun h :
        ↥(LinearMap.ker (eqLinMap A r :
          EuclideanSpace ℝ (Fin n × Fin r) →ₗ[ℝ] (Fin m × Fin r → ℝ))) ↦
        shiftedSqMap n B r (R₀ + h.1)) H) := by
  let K := LinearMap.ker (eqLinMap A r :
    EuclideanSpace ℝ (Fin n × Fin r) →ₗ[ℝ] (Fin m × Fin r → ℝ))
  let inc : ↥K →L[ℝ] EuclideanSpace ℝ (Fin n × Fin r) := ⟨K.subtype, continuous_subtype_val⟩
  let X := R₀ + H.1
  have hX : (matEquiv n r).symm (matEquiv n r X) = X := (matEquiv n r).symm_apply_apply X
  have hψ_deriv : fderiv ℝ (fun h : ↥K ↦ shiftedSqMap n B r (R₀ + h.1)) H =
      (shiftedSqDeriv B X).comp inc := by
    have hadd : HasFDerivAt (fun h : ↥K ↦ R₀ + h.1) inc H := inc.hasFDerivAt.const_add R₀
    exact ((hasFDerivAt_shiftedSqMap B X).comp H hadd).fderiv
  let DF := ContinuousLinearMap.pi (Sum.elim
    (fun i ↦ fderiv ℝ ((perturbedVarietyNLP A b B r v).eqCon i) X)
    (fun j : {j : Empty // (perturbedVarietyNLP A b B r v).ineqCon j X = 0} ↦ j.1.elim))
  have hDF_inl : ∀ V p, DF V (.inl (.inl p)) = eqLinMap A r V p := fun V p ↦ by
    simp [DF, fderiv_perturbedVarietyNLP_eqCon_inl]
  have hDF_inr : ∀ V i, DF V (.inl (.inr i)) = shiftedSqDeriv B X V i := fun V i ↦ by
    simp [DF, fderiv_perturbedVarietyNLP_eqCon_inr]
  rw [hasVarietyLICQ_iff_range_eq_top, hX, hψ_deriv, Submodule.eq_top_iff']
  constructor
  · intro htop w₂
    let y : ((Fin m × Fin r) ⊕ ↥B) ⊕
        {j : Empty // (perturbedVarietyNLP A b B r v).ineqCon j X = 0} → ℝ :=
      Sum.elim (Sum.elim 0 w₂) (fun j ↦ j.1.elim)
    obtain ⟨V, hV⟩ := htop y
    have hVK : V ∈ K := by
      rw [LinearMap.mem_ker]; ext p
      exact (hDF_inl V p).symm.trans (congrFun hV (.inl (.inl p)))
    exact ⟨⟨V, hVK⟩, funext fun i ↦ (hDF_inr V i).symm.trans (congrFun hV (.inl (.inr i)))⟩
  · intro hsurj y
    obtain ⟨V₁, hV₁⟩ := eqLinMap_surjective_of_rank_eq r hA (fun p ↦ y (.inl (.inl p)))
    obtain ⟨V_K, hVK⟩ := hsurj (fun i ↦ y (.inl (.inr i)) - shiftedSqDeriv B X V₁ i)
    refine ⟨V₁ + V_K.1, funext fun idx ↦ ?_⟩
    rcases idx with (p | i) | j
    · change DF (V₁ + V_K.1) (.inl (.inl p)) = _
      have hker : eqLinMap A r V_K.1 = 0 := LinearMap.mem_ker.mp V_K.2
      rw [hDF_inl, map_add, Pi.add_apply, hV₁, hker, Pi.zero_apply, add_zero]
    · change DF (V₁ + V_K.1) (.inl (.inr i)) = _
      rw [hDF_inr, map_add, Pi.add_apply,
        show shiftedSqDeriv B X V_K.1 i = ((shiftedSqDeriv B X).comp inc) V_K i from rfl,
        congrFun hVK i, add_sub_cancel]
    · exact j.1.elim

private lemma exists_base_point_of_rank_eq {m n : ℕ} (r : ℕ) [NeZero r]
    {A : Matrix (Fin m) (Fin n) ℝ} (b : Fin m → ℝ) (hA : A.rank = m) :
    ∃ R₀ : EuclideanSpace ℝ (Fin n × Fin r),
      eqLinMap A r R₀ = fun p ↦ Matrix.vecMulVec b (e1Vec r) p.1 p.2 :=
  eqLinMap_surjective_of_rank_eq r hA _

private lemma critical_values_subset_varietyMPerturbed {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (b : Fin m → ℝ) (B : Finset (Fin n)) (r : ℕ) [NeZero r] (hA : A.rank = m) :
    ∃ R₀ : EuclideanSpace ℝ (Fin n × Fin r),
      let K := LinearMap.ker (eqLinMap A r :
        EuclideanSpace ℝ (Fin n × Fin r) →ₗ[ℝ] (Fin m × Fin r → ℝ))
      let ψ : ↥K → (↥B → ℝ) := fun H ↦ shiftedSqMap n B r (R₀ + H.1)
      ContDiff ℝ (⊤ : ℕ∞ω) ψ ∧
        {v : ↥B → ℝ | ∃ R ∈ varietyMPerturbed A b B r v, ¬ HasVarietyLICQ A b B r v R} ⊆
          ψ '' {H : ↥K | ¬ Function.Surjective (fderiv ℝ ψ H)} := by
  obtain ⟨R₀, hR₀⟩ := exists_base_point_of_rank_eq r b hA
  refine ⟨R₀, ?_⟩
  intro K ψ
  let inc : ↥K →L[ℝ] EuclideanSpace ℝ (Fin n × Fin r) := ⟨K.subtype, continuous_subtype_val⟩
  refine ⟨(contDiff_shiftedSqMap B).comp (contDiff_const.add inc.contDiff),
    fun v ⟨R, hR, hnot⟩ ↦ ?_⟩
  rw [mem_varietyMPerturbed_iff] at hR
  have hHK : (matEquiv n r).symm R - R₀ ∈ K := by
    rw [LinearMap.mem_ker]
    change eqLinMap A r ((matEquiv n r).symm R - R₀) = 0
    rw [map_sub, hR₀, sub_eq_zero]
    ext ⟨i, j⟩; rw [eqLinMap_apply, LinearEquiv.apply_symm_apply, hR.1]
  let H : ↥K := ⟨(matEquiv n r).symm R - R₀, hHK⟩
  have hReq : matEquiv n r (R₀ + H.1) = R := by
    rw [show R₀ + H.1 = (matEquiv n r).symm R by simp [H], LinearEquiv.apply_symm_apply]
  refine ⟨H, fun hsurj ↦ hnot (hReq ▸
      (hasVarietyLICQ_iff_surjective_fderiv_restrict b B v hA R₀ H).2 hsurj), funext fun i ↦ ?_⟩
  simp only [ψ, shiftedSqMap, hReq]; rw [hR.2 i]; ring

/-- The set of perturbation vectors `v : ↥B → ℝ` admitting a non-LICQ point on
`varietyMPerturbed A b B r v` has `ν`-measure zero for every additive Haar measure `ν`, provided
`A` has full row rank `m` and `r ≠ 0`. -/
theorem addHaar_critical_values_varietyMPerturbed_eq_zero {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (b : Fin m → ℝ) (B : Finset (Fin n)) (r : ℕ) [NeZero r]
    (hA : A.rank = m) (ν : Measure (↥B → ℝ)) [ν.IsAddHaarMeasure] :
    ν {v : ↥B → ℝ | ∃ R ∈ varietyMPerturbed A b B r v, ¬ HasVarietyLICQ A b B r v R} = 0 := by
  obtain ⟨R₀, hsmooth, hsub⟩ := critical_values_subset_varietyMPerturbed b B r hA
  exact measure_mono_null hsub (hsmooth.addHaar_image_criticalPoints_eq_zero ν le_top)

/-- **Lemma 4 (`\cite[Theorem 4]{tang2023feasible}`), Haar measure form**: if `A` has full row rank
`m` and `r ≠ 0`, then for `ν`-almost every perturbation `v : ↥B → ℝ` (with respect to any additive
Haar measure `ν`), every point `R ∈ varietyMPerturbed A b B r v` satisfies LICQ. -/
theorem ae_forall_hasLICQ_varietyMPerturbed_of_isAddHaarMeasure {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (b : Fin m → ℝ) (B : Finset (Fin n)) (r : ℕ) [NeZero r]
    (hA : A.rank = m) (ν : Measure (↥B → ℝ)) [ν.IsAddHaarMeasure] :
    ∀ᵐ v ∂ν, ∀ R ∈ varietyMPerturbed A b B r v, HasVarietyLICQ A b B r v R := by
  rw [ae_iff, ← addHaar_critical_values_varietyMPerturbed_eq_zero b B r hA ν]
  congr 1; ext v; simp only [Set.mem_ofPred_eq, not_forall, exists_prop]

/-- **Lemma 4 (`\cite[Theorem 4]{tang2023feasible}`), Lebesgue measure form**: if `A` has full row
rank `m` and `r ≠ 0`, then for Lebesgue-almost every perturbation `v : ↥B → ℝ`, every point
`R ∈ varietyMPerturbed A b B r v` satisfies LICQ. -/
theorem ae_forall_hasLICQ_varietyMPerturbed {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (b : Fin m → ℝ) (B : Finset (Fin n)) (r : ℕ) [NeZero r]
    (hA : A.rank = m) :
    ∀ᵐ v ∂volume, ∀ R ∈ varietyMPerturbed A b B r v, HasVarietyLICQ A b B r v R :=
  ae_forall_hasLICQ_varietyMPerturbed_of_isAddHaarMeasure b B r hA volume

/-- The set of perturbation vectors `v : ↥B → ℝ` admitting a non-LICQ point on
`varietyMPerturbed A b B r v` has empty interior when `A` has full row rank `m` and `r ≠ 0`. -/
theorem interior_nonLICQ_values_varietyMPerturbed_eq_empty {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (b : Fin m → ℝ) (B : Finset (Fin n)) (r : ℕ) [NeZero r]
    (hA : A.rank = m) :
    interior {v : ↥B → ℝ | ∃ R ∈ varietyMPerturbed A b B r v, ¬ HasVarietyLICQ A b B r v R} =
      ∅ := by
  obtain ⟨R₀, hsmooth, hsub⟩ := critical_values_subset_varietyMPerturbed b B r hA
  have hdense := hsmooth.dense_compl_image_criticalPoints le_top
  rw [← interior_eq_empty_iff_dense_compl] at hdense
  exact Set.eq_empty_of_subset_empty ((interior_mono hsub).trans hdense.le)

/-- **Lemma 4 (`\cite[Theorem 4]{tang2023feasible}`), topological genericity form**: if `A` has full
row rank `m` and `r ≠ 0`, then the set of perturbation vectors `v : ↥B → ℝ` for which every point
of `varietyMPerturbed A b B r v` satisfies LICQ is dense in `↥B → ℝ`. -/
theorem dense_forall_hasLICQ_varietyMPerturbed {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (b : Fin m → ℝ) (B : Finset (Fin n)) (r : ℕ) [NeZero r]
    (hA : A.rank = m) :
    Dense {v : ↥B → ℝ | ∀ R ∈ varietyMPerturbed A b B r v, HasVarietyLICQ A b B r v R} := by
  have h := interior_nonLICQ_values_varietyMPerturbed_eq_empty b B r hA
  rw [interior_eq_empty_iff_dense_compl] at h
  have heq : {v : ↥B → ℝ | ∀ R ∈ varietyMPerturbed A b B r v, HasVarietyLICQ A b B r v R} =
      {v : ↥B → ℝ | ∃ R ∈ varietyMPerturbed A b B r v, ¬ HasVarietyLICQ A b B r v R}ᶜ := by
    ext v; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, not_not]
  rwa [heq]

/-- For every `ε > 0`, when `A.rank = m` and `r ≠ 0`, there exists a perturbation `v` with
`‖v‖ < ε` such that every point of `varietyMPerturbed A b B r v` satisfies LICQ. -/
theorem exists_norm_lt_forall_hasLICQ_varietyMPerturbed {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (b : Fin m → ℝ) (B : Finset (Fin n)) (r : ℕ) [NeZero r]
    (hA : A.rank = m) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ↥B → ℝ, ‖v‖ < ε ∧ ∀ R ∈ varietyMPerturbed A b B r v, HasVarietyLICQ A b B r v R := by
  obtain ⟨v, hv_ball, hv_licq⟩ :=
    (dense_forall_hasLICQ_varietyMPerturbed b B r hA).inter_open_nonempty
      (Metric.ball (0 : ↥B → ℝ) ε) Metric.isOpen_ball ⟨0, Metric.mem_ball_self hε⟩
  exact ⟨v, by simpa [Metric.mem_ball, dist_zero_right] using hv_ball, hv_licq⟩

/-- When `A.rank = m`, `r ≠ 0`, and `B` is nonempty, for every `ε > 0` there exists a nonzero
small perturbation `v ≠ 0` with `‖v‖ < ε` such that every point of `varietyMPerturbed A b B r v`
satisfies LICQ. -/
theorem exists_ne_zero_norm_lt_forall_hasLICQ_varietyMPerturbed {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (b : Fin m → ℝ) {B : Finset (Fin n)} (hB : B.Nonempty)
    (r : ℕ) [NeZero r] (hA : A.rank = m) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ↥B → ℝ, v ≠ 0 ∧ ‖v‖ < ε ∧
      ∀ R ∈ varietyMPerturbed A b B r v, HasVarietyLICQ A b B r v R := by
  have hne : (Metric.ball (0 : ↥B → ℝ) ε \ {(0 : ↥B → ℝ)}).Nonempty := by
    refine ⟨fun _ ↦ ε / 2, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
      intro _; simpa [Real.norm_of_nonneg (half_pos hε).le] using half_lt_self hε
    · intro h0; obtain ⟨i₀, hi₀⟩ := hB
      have := congrFun h0 ⟨i₀, hi₀⟩; dsimp only [Pi.zero_apply] at this; linarith
  obtain ⟨v, hv_set, hv_licq⟩ :=
    (dense_forall_hasLICQ_varietyMPerturbed b B r hA).inter_open_nonempty
      (Metric.ball (0 : ↥B → ℝ) ε \ {(0 : ↥B → ℝ)})
      (Metric.isOpen_ball.sdiff isClosed_singleton) hne
  exact ⟨v, hv_set.2, by simpa [Metric.mem_ball, dist_zero_right] using hv_set.1, hv_licq⟩

end GenericLICQ

/-! ### BIQ smoothness and non-vacuity / non-smoothness witnesses -/

section WitnessesAndBIQ

/-- Without linear equality constraints (`m = 0`), LICQ holds at every point of
`varietyMPerturbed A b B r v` provided `v i ≠ -1` for all `i : ↥B`. -/
theorem hasVarietyLICQ_biq_of_ne_neg_one {n r : ℕ} [NeZero r]
    (A : Matrix (Fin 0) (Fin n) ℝ) (b : Fin 0 → ℝ) (B : Finset (Fin n)) (v : ↥B → ℝ)
    (hv : ∀ i : ↥B, v i ≠ -1) {R : Matrix (Fin n) (Fin r) ℝ}
    (hR : R ∈ varietyMPerturbed A b B r v) : HasVarietyLICQ A b B r v R := by
  rw [hasVarietyLICQ_iff_matrix_mul_eq_zero]
  intro Λ μ hrel
  refine ⟨Matrix.ext fun i ↦ Fin.elim0 i, funext fun i ↦ ?_⟩
  have hnorm : ((shiftedFactor R) * (shiftedFactor R)ᵀ) i.1 i.1 ≠ 0 := by
    rw [((mem_varietyMPerturbed_iff A b B r v R).mp hR).2 i]
    intro h0; exact hv i (by linarith)
  have hex : ∃ j : Fin r, shiftedFactor R i.1 j ≠ 0 := by
    by_contra! h0
    apply hnorm; rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [h0 j, zero_mul]
  obtain ⟨j, hj⟩ := hex
  have hrel_ij := hrel i.1 j
  have hA0 : (Aᵀ * Λ) i.1 j = 0 := by simp [Matrix.mul_apply]
  simp only [hA0, zero_add, i.2, ↓reduceDIte] at hrel_ij
  rw [Pi.zero_apply]
  exact (mul_eq_zero.mp hrel_ij).resolve_right hj

/-- In unperturbed BIQ (`m = 0`, `B = Finset.univ`, `v = 0`), whose shifted image is
`obliqueManifold n r`, every point satisfies LICQ automatically without perturbation. -/
theorem hasVarietyLICQ_biq_unperturbed {n r : ℕ} [NeZero r]
    (A : Matrix (Fin 0) (Fin n) ℝ) (b : Fin 0 → ℝ) {R : Matrix (Fin n) (Fin r) ℝ}
    (hR : R ∈ varietyMPerturbed A b Finset.univ r 0) :
    HasVarietyLICQ A b Finset.univ r 0 R :=
  hasVarietyLICQ_biq_of_ne_neg_one A b Finset.univ 0 (fun _ h ↦ by norm_num at h) hR

private def sampleRowA : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ ![1, 1] j
private def sampleRhsB : Fin 1 → ℝ := ![1]

private lemma rank_sampleRowA : sampleRowA.rank = 1 := by
  have hcard := Matrix.rank_eq_card_iff_vecMul_injective sampleRowA
  rw [Fintype.card_fin, ← Matrix.coe_vecMulLinear, injective_iff_map_eq_zero] at hcard
  rw [hcard]; intro u hu; ext i; fin_cases i
  simpa [sampleRowA, Matrix.vecMul, dotProduct] using congrFun hu 0

private lemma sampleRhsB_ne_zero : sampleRhsB ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
private lemma sampleRhsB_nonneg : ∀ i, 0 ≤ sampleRhsB i := fun i ↦ by
  fin_cases i; norm_num [sampleRhsB]

/-- Positive non-degenerate witness on `m = 1, n = 2, B = {0}, r = 2` with full row rank
`A.rank = 1`, `b ≠ 0`, `0 ≤ b`, and a small nonzero perturbation `v ≠ 0` (`‖v‖ < 1`), exhibiting a
rank-2 factor `R ∈ varietyMPerturbed A b B 2 v` where `HasVarietyLICQ` holds. -/
theorem exists_nondegenerate_perturbed_variety_licq_witness :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ) (B : Finset (Fin 2))
      (v : ↥B → ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ),
      A.rank = 1 ∧ b ≠ 0 ∧ (∀ i, 0 ≤ b i) ∧ v ≠ 0 ∧ ‖v‖ < 1 ∧
        R ∈ varietyMPerturbed A b B 2 v ∧ HasVarietyLICQ A b B 2 v R := by
  let B : Finset (Fin 2) := {0}
  let v : ↥B → ℝ := fun _ ↦ (9 / 16 : ℝ)
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => (3 / 8 : ℝ)
    | 1, 0 => 0 | 1, 1 => -(3 / 8 : ℝ)
  have hvne : v ≠ 0 := fun h ↦ by
    have h0 := congrFun h ⟨0, Finset.mem_singleton_self 0⟩; norm_num [v] at h0
  have hvnorm : ‖v‖ < 1 := by
    rw [pi_norm_lt_iff zero_lt_one]; intro i; norm_num [v]
  have hmem : R ∈ varietyMPerturbed sampleRowA sampleRhsB B 2 v := by
    rw [mem_varietyMPerturbed_iff]
    refine ⟨?_, fun i ↦ ?_⟩
    · ext i j; fin_cases i; fin_cases j <;>
        simp [sampleRowA, sampleRhsB, R, Matrix.mul_apply, Matrix.vecMulVec_apply,
          Fin.sum_univ_two, e1Vec_def]
    · rw [Finset.mem_singleton.mp i.2, shiftedFactor_mul_transpose_diag]
      simp [R, v, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]; norm_num
  have hlicq : HasVarietyLICQ sampleRowA sampleRhsB B 2 v R := by
    rw [hasVarietyLICQ_iff_matrix_mul_eq_zero]
    intro Λ μ hrel
    have h10 := hrel 1 0; have h11 := hrel 1 1; have h00 := hrel 0 0
    have h1n : (1 : Fin 2) ∉ B := by decide
    have h0in : (0 : Fin 2) ∈ B := Finset.mem_singleton_self 0
    simp only [h1n, ↓reduceDIte, add_zero] at h10 h11
    simp only [h0in, ↓reduceDIte] at h00
    have hΛ0 : Λ 0 0 = 0 := by simpa [sampleRowA, Matrix.mul_apply, Function.swap] using h10
    have hΛ1 : Λ 0 1 = 0 := by simpa [sampleRowA, Matrix.mul_apply, Function.swap] using h11
    have hμ0 : μ ⟨0, h0in⟩ = 0 := by
      have hs0 : shiftedFactor R 0 0 = 1 := by simp [R, shiftedFactor_apply]; norm_num
      have hA0 : (sampleRowAᵀ * Λ) 0 0 = 0 := by simp [sampleRowA, hΛ0, Matrix.mul_apply]
      rw [hA0, zero_add, hs0, mul_one] at h00; exact h00
    refine ⟨Matrix.ext fun i j ↦ ?_, funext fun i ↦ ?_⟩
    · fin_cases i; fin_cases j <;> assumption
    · rw [show i = ⟨0, h0in⟩ from Subtype.ext (Finset.mem_singleton.mp i.2)]; exact hμ0
  exact ⟨sampleRowA, sampleRhsB, B, v, R, rank_sampleRowA, sampleRhsB_ne_zero, sampleRhsB_nonneg,
    hvne, hvnorm, hmem, hlicq⟩

/-- Negative witness on the unperturbed variety (`v = 0`): for `m = 1, n = 2, B = {0, 1}, r = 2`
with `A = [1, 1]`, `b = [1]`, `A.rank = 1`, and `0 ≤ b`, the feasible point `R = [1, 0; 0, 0]` in
`varietyMPerturbed A b B 2 0` fails LICQ, demonstrating why perturbation is needed. -/
theorem exists_unperturbed_variety_not_hasLICQ_witness :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ) (B : Finset (Fin 2))
      (R : Matrix (Fin 2) (Fin 2) ℝ),
      A.rank = 1 ∧ b ≠ 0 ∧ (∀ i, 0 ≤ b i) ∧
        R ∈ varietyMPerturbed A b B 2 0 ∧ ¬ HasVarietyLICQ A b B 2 0 R := by
  let B : Finset (Fin 2) := {0, 1}
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0
    | 1, 0 => 0 | 1, 1 => 0
  have hmem : R ∈ varietyMPerturbed sampleRowA sampleRhsB B 2 0 := by
    rw [mem_varietyMPerturbed_zero_iff]
    refine ⟨?_, fun i _ ↦ ?_⟩
    · ext i j; fin_cases i; fin_cases j <;>
        simp [sampleRowA, sampleRhsB, R, Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two]
    · fin_cases i <;> simp [R, Matrix.mul_apply, Fin.sum_univ_two]
  have hnot : ¬ HasVarietyLICQ sampleRowA sampleRhsB B 2 0 R := by
    rw [hasVarietyLICQ_iff_matrix_mul_eq_zero]; push Not
    let Λ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ ![1, 0] j
    let μ : ↥B → ℝ := fun i ↦ if i.1 = 0 then -1 else 1
    refine ⟨Λ, μ, fun k j ↦ ?_, fun hΛ _ ↦ by
      have h0 := congrArg (fun M : Matrix (Fin 1) (Fin 2) ℝ ↦ M 0 0) hΛ; simp [Λ] at h0⟩
    fin_cases k <;> fin_cases j <;>
      simp [B, sampleRowA, Λ, μ, R, shiftedFactor_apply, Matrix.mul_apply]
    norm_num
  exact ⟨sampleRowA, sampleRhsB, B, R, rank_sampleRowA, sampleRhsB_ne_zero, sampleRhsB_nonneg,
    hmem, hnot⟩

/-- Negative witness at a critical perturbation `v = -1`: when a row `i ∈ B` of `shiftedFactor R`
vanishes, `R ∈ varietyMPerturbed A b B 2 (fun _ ↦ -1)` and `HasVarietyLICQ` fails. -/
theorem exists_perturbed_variety_not_hasLICQ_at_neg_one :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ) (B : Finset (Fin 2))
      (v : ↥B → ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ),
      A.rank = 1 ∧ b ≠ 0 ∧ (∀ i, 0 ≤ b i) ∧
        R ∈ varietyMPerturbed A b B 2 v ∧ ¬ HasVarietyLICQ A b B 2 v R := by
  let B : Finset (Fin 2) := {0}
  let v : ↥B → ℝ := fun _ ↦ -1
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (1 / 2 : ℝ) | 0, 1 => 0
    | 1, 0 => (1 / 2 : ℝ) | 1, 1 => 0
  have hmem : R ∈ varietyMPerturbed sampleRowA sampleRhsB B 2 v := by
    rw [mem_varietyMPerturbed_iff]
    refine ⟨?_, fun i ↦ ?_⟩
    · ext i j; fin_cases i; fin_cases j <;>
        simp [sampleRowA, sampleRhsB, R, Matrix.mul_apply, Matrix.vecMulVec_apply,
          Fin.sum_univ_two, e1Vec_def]
      norm_num
    · rw [Finset.mem_singleton.mp i.2, shiftedFactor_mul_transpose_diag]
      simp [R, v, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]; norm_num
  have hnot : ¬ HasVarietyLICQ sampleRowA sampleRhsB B 2 v R := by
    rw [hasVarietyLICQ_iff_matrix_mul_eq_zero]; push Not
    refine ⟨0, fun _ ↦ 1, fun k j ↦ ?_, fun _ hμ ↦ by
      have h0 := congrFun hμ ⟨0, Finset.mem_singleton_self 0⟩; norm_num at h0⟩
    by_cases hk : k ∈ B
    · obtain rfl : k = 0 := Finset.mem_singleton.mp hk
      fin_cases j <;> simp [R, shiftedFactor_apply]
    · simp [hk]
  exact ⟨sampleRowA, sampleRhsB, B, v, R, rank_sampleRowA, sampleRhsB_ne_zero, sampleRhsB_nonneg,
    hmem, hnot⟩

end WitnessesAndBIQ

/-! ### Warm-start augmented Lagrangian specialization (`subsec-ALM`, `subsec-recover-dual`) -/

section WarmStartSpecialization

/-- Specializes `Preprocessing.isPreprocProjKKT_warmStart_iff` and
`Preprocessing.hasGradientAt_zero_preprocProjDualObj_of_warmStart` directly to the gradient
`gradL := ∇ (fun Z ↦ augLag P σ Z lam mu) Y` computed by `ALMFramework.hasGradientAt_augLag`. -/
theorem warmStart_augLag_kkt_and_dual_stationarity {m n d₀ d₁ d₂ : ℕ}
    (P : GeneralSDP (Unit ⊕ Fin n) d₀ d₁ d₂) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (B : Finset (Fin n)) (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    (lam : EuclideanSpace ℝ (Fin d₁)) (mu : EuclideanSpace ℝ (Fin d₂))
    (α : ℝ) (μ : ↥B → ℝ) (β : ℝ) (S₁ : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    let gradL := ∇ (fun Z ↦ augLag P σ Z lam mu) Y
    let Yhat := conjSymm (preprocKInv n)ᵀ Y
    let Ghat := Yhat - t • conjSymm (preprocK n) gradL
    gradL = P.C - P.B.adjoint (lamPlus P σ Y lam) - P.C_ineq.adjoint (muPlus P σ Y mu) ∧
      (IsPreprocProjKKT A b B Ghat Yhat (warmStartY t α μ) (warmStartY0 t β) (warmStartS2 t S₁) ↔
        IsAlmSubKKT A b B gradL Y α μ β S₁) ∧
      (A.rank = m →
        Y ∈ rltEqualitiesSet A b B ∩
          (ProperCone.psdCone (Unit ⊕ Fin n) : Set (Matrix.SymmFrobenius (Unit ⊕ Fin n))) →
        IsAlmSubKKT A b B gradL Y α μ β S₁ →
        HasGradientAt (preprocProjDualObj A b B Ghat) 0 (warmStartY t α μ) ∧
          IsMinOn (fun Z ↦ ‖Z - Ghat‖ ^ 2 / 2) (preprocProjFeasible A b B) Yhat) := by
  intro gradL Yhat Ghat
  have hgrad : gradL =
      P.C - P.B.adjoint (lamPlus P σ Y lam) - P.C_ineq.adjoint (muPlus P σ Y mu) :=
    (hasGradientAt_augLag P hσ Y lam mu).gradient
  exact ⟨hgrad, isPreprocProjKKT_warmStart_iff A b B gradL Y α μ β S₁ ht,
    fun hA hY hKKT ↦ hasGradientAt_zero_preprocProjDualObj_of_warmStart b B gradL Y α μ β S₁
      hA ht hY hKKT⟩

end WarmStartSpecialization

end Papers.arxiv_2507_13776
