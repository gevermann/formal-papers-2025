module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selin Aslan, Tristan van Leeuwen, Allard
   Mosk, Palina Salanevich, "PtyGenography: using generative models for regularization of the
   phase retrieval problem", arXiv:2502.01338 (v1), https://arxiv.org/abs/2502.01338v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Spark
public import Papers.arxiv_2502_01338.UnifiedApproach

/-!
# Phase Retrieval Operators, Intended-Domain Non-Vacuity, and Lemma 3 Proof-Step Counterexample

This module formalizes the concrete measurement and generative models from Section I, Section II
Remark 1, and Section III.A of `arXiv:2502.01338v1`, together with full joint intended-domain
non-vacuity witnesses for all standing and theorem hypotheses and a public counterexample to the
unspecialized intermediate inequality in the proof of Lemma 3 (`SampTA_PtyGenography.tex:246`).

1. **Concrete phase retrieval and affine PCA operators**:
   - Generalized phase retrieval measurement map $\mathcal{A}({\bf f}) = |A{\bf f}|^2$ on
     `EuclideanSpace ℂ κ → EuclideanSpace ℂ ι`, global phase invariance, and failure of literal
     injectivity on $\mathbb{C}^n$ ($n \ge 1$).
   - Masked Fourier transform blocks $F\,\mathrm{diag}({\bf a}_j)$ and stacked $\ell$-probe matrix
     $A \in \mathbb{C}^{(\ell \times n) \times n}$ using the canonical unitary DFT matrix
     `Matrix.dftMatrix` from `PaperLib.LinearAlgebra.Matrix.Spark`, composed directly with
     `phaseRetrievalMap`.
   - Affine PCA generative model $\mathcal{G}({\bf z}) = G{\bf z} + {\bf b}$ and scaled coordinate
     models on $\mathbb{C}^k \to \mathbb{C}^{k + d}$.
2. **Joint intended-domain non-vacuity**:
   - Concrete systems on $\mathbb{C}^k, \mathbb{C}^{k + d}$ ($k, d \ge 1$) jointly satisfying
     every standing assumption of Section II ($1 < \beta$, $1 < \gamma < \alpha$,
     $\beta\gamma < \alpha$, injectivity and bi-Lipschitz bounds for $\mathcal{A}$, $\mathcal{G}$,
     and $\mathcal{A} \circ \mathcal{G}$) and every local hypothesis of Lemmas 1–3 and Section II.B
     (nonzero noise, strictly positive generative bias, and explicit global minimizers for
     Equations (1)–(3) and the bias problem).
3. **Lemma 3 proof-step counterexample (`SampTA_PtyGenography.tex:246`)**:
   - `exists_counterexample_unified_residual_sqrt_step` constructs an explicit system satisfying
     all standing assumptions of Section II and global optimality in Equation (3) for which the
     general-$({\bf f}, {\bf z})$ displayed inequality on line 246 fails strictly, certifying why
     the sharp repair `unified_residual_le_sqrt_general` (specialized at ${\bf f} = {\bf f}_0$ in
     `unified_residual_le_sqrt`) is needed in the proof of Lemma 3.

## Main declarations

- `Papers.arxiv_2502_01338.phaseRetrievalMap`,
  `Papers.arxiv_2502_01338.phaseRetrievalMap_smul_of_norm_eq_one`,
  `Papers.arxiv_2502_01338.not_injective_phaseRetrievalMap`: phase retrieval operator
  $|A{\bf f}|^2$ and global phase ambiguity.
- `Papers.arxiv_2502_01338.maskedFourierBlock`,
  `Papers.arxiv_2502_01338.maskedFourierMatrix`,
  `Papers.arxiv_2502_01338.maskedFourierPhaseRetrievalMap`,
  `Papers.arxiv_2502_01338.maskedFourierPhaseRetrievalMap_ofLp_apply`: masked Fourier transform
  measurement operator built from canonical `Matrix.dftMatrix`.
- `Papers.arxiv_2502_01338.affineGenerativeModel`,
  `Papers.arxiv_2502_01338.coordAffineGenerativeModel`,
  `Papers.arxiv_2502_01338.scaledCoordGenerativeModel`,
  `Papers.arxiv_2502_01338.splitScaleMeasurementMap`: affine PCA and concrete bi-Lipschitz
  models.
- `Papers.arxiv_2502_01338.exists_intended_domain_regularized_system`,
  `Papers.arxiv_2502_01338.exists_intended_domain_full_system`: joint intended-domain
  non-vacuity witnesses for all standing and theorem hypotheses.
- `Papers.arxiv_2502_01338.exists_counterexample_unified_residual_sqrt_step`: standard Lean
  axioms counterexample to the general-${\bf f}$ intermediate inequality in the proof of Lemma 3
  (`SampTA_PtyGenography.tex:246`).

## Source correspondence

- `SampTA_PtyGenography.tex` (`arXiv:2502.01338v1`):
  - Section I & Section II Remark 1 (lines 98, 132–134): `phaseRetrievalMap`,
    `phaseRetrievalMap_smul_of_norm_eq_one`, `not_injective_phaseRetrievalMap`.
  - Section III.A (lines 282–299): `maskedFourierBlock`, `maskedFourierMatrix`,
    `maskedFourierPhaseRetrievalMap`, `affineGenerativeModel`.
  - Section II standing assumptions & Lemmas 1–3 joint non-vacuity (lines 126–249):
    `exists_intended_domain_regularized_system`, `exists_intended_domain_full_system`.
  - Section II.C Lemma 3 proof step (line 246): `exists_counterexample_unified_residual_sqrt_step`.

## Formalization Notes

Documents and certifies the minor proof-step note in `README.md#formalization-notes` for
`SampTA_PtyGenography.tex:246`.
-/

public section

namespace Papers.arxiv_2502_01338

open Function Set
open scoped NNReal BigOperators

/-! ### Phase Retrieval and Masked Fourier Measurement Operators -/

section ConcreteModels

/-- Phase retrieval measurement operator $\mathcal{A}({\bf f}) = |A{\bf f}|^2$ mapping
${\bf f} \in \mathbb{C}^\kappa$ to the vector of entrywise squared magnitudes of $A{\bf f}$ in
$\mathbb{C}^\iota$. -/
noncomputable def phaseRetrievalMap {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℂ)
    (f : EuclideanSpace ℂ κ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun i ↦ ((‖A.mulVec f.ofLp i‖ ^ 2 : ℝ) : ℂ))

/-- Definitional unfolding of `phaseRetrievalMap`. -/
theorem phaseRetrievalMap_def {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℂ)
    (f : EuclideanSpace ℂ κ) :
    phaseRetrievalMap A f = WithLp.toLp 2 (fun i ↦ ((‖A.mulVec f.ofLp i‖ ^ 2 : ℝ) : ℂ)) :=
  by rfl

/-- Componentwise evaluation of `phaseRetrievalMap`. -/
@[simp, grind =]
theorem phaseRetrievalMap_ofLp_apply {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℂ)
    (f : EuclideanSpace ℂ κ) (i : ι) :
    (phaseRetrievalMap A f).ofLp i = ((‖A.mulVec f.ofLp i‖ ^ 2 : ℝ) : ℂ) :=
  by rfl

/-- The phase retrieval measurement map sends the zero signal to zero. -/
@[simp, grind =]
theorem phaseRetrievalMap_zero {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℂ) :
    phaseRetrievalMap A 0 = 0 := by
  ext i
  simp [phaseRetrievalMap]

/-- Global phase invariance of `phaseRetrievalMap`: multiplying a signal `f` by any unimodular
complex scalar `c` (`‖c‖ = 1`) leaves $\mathcal{A}(c \cdot {\bf f}) = |A(c \cdot {\bf f})|^2$
unchanged. -/
theorem phaseRetrievalMap_smul_of_norm_eq_one {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℂ)
    (f : EuclideanSpace ℂ κ) {c : ℂ} (hc : ‖c‖ = 1) :
    phaseRetrievalMap A (c • f) = phaseRetrievalMap A f := by
  ext i
  have hmul : A.mulVec (c • f.ofLp) i = c * A.mulVec f.ofLp i := by
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  simp [phaseRetrievalMap, hmul, hc]

/-- Because of global phase ambiguity ($\mathcal{A}(-{\bf f}) = \mathcal{A}({\bf f})$), the
unquotiented phase retrieval map on $\mathbb{C}^\kappa$ is never injective when `κ` is nonempty. -/
theorem not_injective_phaseRetrievalMap {ι κ : Type*} [Fintype κ] [Nonempty κ]
    (A : Matrix ι κ ℂ) : ¬ Injective (phaseRetrievalMap A) := by
  intro hinj
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  let f : EuclideanSpace ℂ κ := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
  have heq : phaseRetrievalMap A ((-1 : ℂ) • f) = phaseRetrievalMap A f :=
    phaseRetrievalMap_smul_of_norm_eq_one A f (by simp)
  have h1 : ((-1 : ℂ) • f).ofLp k₀ = f.ofLp k₀ := by
    simpa using congrArg (fun v : EuclideanSpace ℂ κ ↦ v.ofLp k₀) (hinj heq)
  simp [f] at h1
  norm_num at h1

/-- Single-probe masked Fourier measurement block $F\,\mathrm{diag}({\bf a}) \in
\mathbb{C}^{n \times n}$ for a transform matrix $F \in \mathbb{C}^{n \times n}$ and a real probe
mask ${\bf a} \in \mathbb{R}^n$. -/
def maskedFourierBlock {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  F * Matrix.diagonal (fun j ↦ (a j : ℂ))

/-- Definitional unfolding of `maskedFourierBlock`. -/
theorem maskedFourierBlock_def {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → ℝ) :
    maskedFourierBlock F a = F * Matrix.diagonal (fun j ↦ (a j : ℂ)) :=
  by rfl

/-- Entrywise formula for `maskedFourierBlock`:
$(F\,\mathrm{diag}({\bf a}))_{p, q} = F_{p, q} a_q$. -/
@[simp, grind =]
theorem maskedFourierBlock_apply {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → ℝ)
    (p q : Fin n) :
    maskedFourierBlock F a p q = F p q * (a q : ℂ) := by
  simp [maskedFourierBlock, Matrix.mul_diagonal]

/-- Stacked $\ell$-probe masked Fourier measurement matrix
$A \in \mathbb{C}^{(\ell \times n) \times n}$ assembled from $\ell$ probe masks
${\bf a}_1, \dots, {\bf a}_\ell \in \mathbb{R}^n$. -/
def maskedFourierMatrix {l n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ)
    (a : Fin l → Fin n → ℝ) : Matrix (Fin l × Fin n) (Fin n) ℂ :=
  Matrix.of fun r q ↦ maskedFourierBlock F (a r.1) r.2 q

/-- Entrywise evaluation of `maskedFourierMatrix`. -/
@[simp, grind =]
theorem maskedFourierMatrix_apply {l n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ)
    (a : Fin l → Fin n → ℝ) (r : Fin l × Fin n) (q : Fin n) :
    maskedFourierMatrix F a r q = F r.2 q * (a r.1 q : ℂ) := by
  simp [maskedFourierMatrix]

/-- Masked Fourier phase retrieval measurement operator $\mathcal{A}({\bf f}) = |A{\bf f}|^2$
built from the canonical unitary DFT matrix `Matrix.dftMatrix n` and $\ell$ real probes
${\bf a}_1, \dots, {\bf a}_\ell \in \mathbb{R}^n$ ($m = \ell \cdot n$ measurements). -/
noncomputable def maskedFourierPhaseRetrievalMap {l n : ℕ} (a : Fin l → Fin n → ℝ)
    (f : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin l × Fin n) :=
  phaseRetrievalMap (maskedFourierMatrix (Matrix.dftMatrix n) a) f

/-- Definitional unfolding of `maskedFourierPhaseRetrievalMap`. -/
theorem maskedFourierPhaseRetrievalMap_def {l n : ℕ} (a : Fin l → Fin n → ℝ)
    (f : EuclideanSpace ℂ (Fin n)) :
    maskedFourierPhaseRetrievalMap a f =
      phaseRetrievalMap (maskedFourierMatrix (Matrix.dftMatrix n) a) f :=
  by rfl

/-- Componentwise evaluation of `maskedFourierPhaseRetrievalMap`: at probe `j` and frequency `p`,
it outputs $|(F\,\mathrm{diag}({\bf a}_j){\bf f})_p|^2$. -/
@[simp, grind =]
theorem maskedFourierPhaseRetrievalMap_ofLp_apply {l n : ℕ} (a : Fin l → Fin n → ℝ)
    (f : EuclideanSpace ℂ (Fin n)) (j : Fin l) (p : Fin n) :
    (maskedFourierPhaseRetrievalMap a f).ofLp (j, p) =
      ((‖(maskedFourierBlock (Matrix.dftMatrix n) (a j)).mulVec f.ofLp p‖ ^ 2 : ℝ) : ℂ) := by
  simp only [maskedFourierPhaseRetrievalMap, phaseRetrievalMap_ofLp_apply, Matrix.mulVec,
    dotProduct, maskedFourierMatrix_apply, maskedFourierBlock_apply]

/-- Affine PCA generative model $\mathcal{G}({\bf z}) = G{\bf z} + {\bf b}$ mapping latent vectors
${\bf z} \in \mathbb{C}^k$ to signals in $\mathbb{C}^n$ via a real matrix
$G \in \mathbb{R}^{n \times k}$ and complex mean vector ${\bf b} \in \mathbb{C}^n$. -/
def affineGenerativeModel {n k : ℕ} (G : Matrix (Fin n) (Fin k) ℝ)
    (b : EuclideanSpace ℂ (Fin n)) (z : EuclideanSpace ℂ (Fin k)) :
    EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 ((G.map Complex.ofReal).mulVec z.ofLp) + b

/-- Definitional unfolding of `affineGenerativeModel`. -/
theorem affineGenerativeModel_def {n k : ℕ} (G : Matrix (Fin n) (Fin k) ℝ)
    (b : EuclideanSpace ℂ (Fin n)) (z : EuclideanSpace ℂ (Fin k)) :
    affineGenerativeModel G b z =
      WithLp.toLp 2 ((G.map Complex.ofReal).mulVec z.ofLp) + b :=
  by rfl

/-- At the zero latent vector ${\bf z} = 0$, the affine generative model evaluates to the offset
vector ${\bf b}$. -/
@[simp, grind =]
theorem affineGenerativeModel_zero {n k : ℕ} (G : Matrix (Fin n) (Fin k) ℝ)
    (b : EuclideanSpace ℂ (Fin n)) :
    affineGenerativeModel G b 0 = b := by
  ext i
  simp [affineGenerativeModel]

/-- Scaled coordinate affine generative model
$\mathcal{G}({\bf z}) = (\beta {\bf z}, 0) + {\bf b}$ embedding $\mathbb{C}^k$ into the first $k$
coordinates of $\mathbb{C}^{k + d}$ with scale factor $\beta \in \mathbb{R}_{\ge 0}$ and offset
${\bf b} \in \mathbb{C}^{k + d}$. -/
def scaledCoordGenerativeModel {k d : ℕ} (β : ℝ≥0) (b : EuclideanSpace ℂ (Fin (k + d)))
    (z : EuclideanSpace ℂ (Fin k)) : EuclideanSpace ℂ (Fin (k + d)) :=
  pairBlock ((β : ℂ) • z) 0 + b

/-- Definitional unfolding of `scaledCoordGenerativeModel`. -/
theorem scaledCoordGenerativeModel_def {k d : ℕ} (β : ℝ≥0) (b : EuclideanSpace ℂ (Fin (k + d)))
    (z : EuclideanSpace ℂ (Fin k)) :
    scaledCoordGenerativeModel β b z = pairBlock ((β : ℂ) • z) 0 + b :=
  by rfl

/-- Canonical orthonormal-column affine PCA generative model
$\mathcal{G}({\bf z}) = ({\bf z}, 0) + {\bf b}$ embedding $\mathbb{C}^k$ into the first $k$
coordinates of $\mathbb{C}^{k + d}$ and translating by ${\bf b} \in \mathbb{C}^{k + d}$. -/
def coordAffineGenerativeModel {k d : ℕ} (b : EuclideanSpace ℂ (Fin (k + d)))
    (z : EuclideanSpace ℂ (Fin k)) : EuclideanSpace ℂ (Fin (k + d)) :=
  pairBlock z 0 + b

/-- For any $\beta \in \mathbb{R}_{\ge 0}$, the scaled coordinate affine generative model
$\mathcal{G}({\bf z}) = (\beta {\bf z}, 0) + {\bf b}$ satisfies
$\|\mathcal{G}({\bf z}_1) - \mathcal{G}({\bf z}_2)\|_2 = \beta \|{\bf z}_1 - {\bf z}_2\|_2$. -/
theorem norm_sub_scaledCoordGenerativeModel {k d : ℕ} (β : ℝ≥0)
    (b : EuclideanSpace ℂ (Fin (k + d))) (z₁ z₂ : EuclideanSpace ℂ (Fin k)) :
    ‖scaledCoordGenerativeModel β b z₁ - scaledCoordGenerativeModel β b z₂‖ =
      (β : ℝ) * ‖z₁ - z₂‖ := by
  have hsub : scaledCoordGenerativeModel β b z₁ - scaledCoordGenerativeModel β b z₂ =
      pairBlock ((β : ℂ) • (z₁ - z₂)) 0 := by
    ext t
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) t <;>
      simp [scaledCoordGenerativeModel, mul_sub]
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), hsub, norm_sq_pairBlock, norm_zero,
    zero_pow two_ne_zero, add_zero, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (NNReal.coe_nonneg β), mul_pow]

/-- When $1 \le \beta$, `scaledCoordGenerativeModel β b` is $(\beta, \beta)$-bi-Lipschitz
(`BiLipschitzWith β β`). -/
theorem biLipschitzWith_scaledCoordGenerativeModel {k d : ℕ} {β : ℝ≥0} (hβ : 1 ≤ β)
    (b : EuclideanSpace ℂ (Fin (k + d))) :
    BiLipschitzWith β β (scaledCoordGenerativeModel (k := k) (d := d) β b) := by
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  have hβ_real : (1 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hβ
  have hβ_inv : (β : ℝ)⁻¹ ≤ (β : ℝ) :=
    (inv_le_one_of_one_le₀ hβ_real).trans hβ_real
  rw [biLipschitzWith_self_iff_norm_sub hβ_pos]
  intro z₁ z₂
  rw [norm_sub_scaledCoordGenerativeModel]
  exact ⟨mul_le_mul_of_nonneg_right hβ_inv (norm_nonneg _), le_rfl⟩

/-- The canonical coordinate affine PCA generative model preserves Euclidean distances
(`Isometry`). -/
theorem isometry_coordAffineGenerativeModel {k d : ℕ}
    (b : EuclideanSpace ℂ (Fin (k + d))) :
    Isometry (coordAffineGenerativeModel b) := by
  rw [isometry_iff_dist_eq]
  intro z₁ z₂
  have heq : coordAffineGenerativeModel b = scaledCoordGenerativeModel 1 b := by
    funext z
    simp [coordAffineGenerativeModel, scaledCoordGenerativeModel]
  rw [heq, dist_eq_norm, dist_eq_norm, norm_sub_scaledCoordGenerativeModel]
  simp

/-- The canonical coordinate affine PCA generative model is $(1, 1)$-bi-Lipschitz
(`BiLipschitzWith 1 1`). -/
theorem biLipschitzWith_coordAffineGenerativeModel {k d : ℕ}
    (b : EuclideanSpace ℂ (Fin (k + d))) :
    BiLipschitzWith 1 1 (coordAffineGenerativeModel b) :=
  (isometry_coordAffineGenerativeModel b).biLipschitzWith

/-- Concrete diagonal measurement map on $\mathbb{C}^{k + d}$ that acts isometrically on the first
$k$ coordinates (the generative subspace) and scales the remaining $d$ coordinates by
$\alpha \in \mathbb{R}_{\ge 0}$. -/
def splitScaleMeasurementMap {k d : ℕ} (α : ℝ≥0)
    (f : EuclideanSpace ℂ (Fin (k + d))) : EuclideanSpace ℂ (Fin (k + d)) :=
  pairBlock (fstBlock f) ((α : ℂ) • sndBlock f)

/-- Definitional unfolding of `splitScaleMeasurementMap`. -/
theorem splitScaleMeasurementMap_def {k d : ℕ} (α : ℝ≥0)
    (f : EuclideanSpace ℂ (Fin (k + d))) :
    splitScaleMeasurementMap α f = pairBlock (fstBlock f) ((α : ℂ) • sndBlock f) :=
  by rfl

/-- Evaluating `splitScaleMeasurementMap α` on `scaledCoordGenerativeModel β 0` leaves
`scaledCoordGenerativeModel β 0` invariant. -/
@[simp, grind =]
theorem splitScaleMeasurementMap_comp_scaledCoordGenerativeModel {k d : ℕ} (α β : ℝ≥0) :
    splitScaleMeasurementMap α ∘
        scaledCoordGenerativeModel β (0 : EuclideanSpace ℂ (Fin (k + d))) =
      scaledCoordGenerativeModel β 0 := by
  funext z
  simp [splitScaleMeasurementMap, scaledCoordGenerativeModel]

/-- Evaluating `splitScaleMeasurementMap α` on `coordAffineGenerativeModel 0 z` reduces to the
isometric inclusion `pairBlock z 0`. -/
@[simp, grind =]
theorem splitScaleMeasurementMap_comp_coordAffineGenerativeModel {k d : ℕ} (α : ℝ≥0) :
    splitScaleMeasurementMap α ∘ coordAffineGenerativeModel (0 : EuclideanSpace ℂ (Fin (k + d))) =
      coordAffineGenerativeModel 0 := by
  funext z
  simp [splitScaleMeasurementMap, coordAffineGenerativeModel]

/-- The composite operator `splitScaleMeasurementMap α ∘ coordAffineGenerativeModel 0` has
bi-Lipschitz constant $\gamma = 1$ (`BiLipschitzWith 1 1`). -/
theorem biLipschitzWith_splitScale_comp_coordAffine {k d : ℕ} (α : ℝ≥0) :
    BiLipschitzWith 1 1
      (splitScaleMeasurementMap α ∘
        coordAffineGenerativeModel (0 : EuclideanSpace ℂ (Fin (k + d)))) := by
  rw [splitScaleMeasurementMap_comp_coordAffineGenerativeModel]
  exact biLipschitzWith_coordAffineGenerativeModel 0

/-- When $1 \le \alpha$, the measurement operator `splitScaleMeasurementMap α` on
$\mathbb{C}^{k + d}$ is $(\alpha, \alpha)$-bi-Lipschitz (`BiLipschitzWith α α`). -/
theorem biLipschitzWith_splitScaleMeasurementMap {k d : ℕ} {α : ℝ≥0} (hα : 1 ≤ α) :
    BiLipschitzWith α α (splitScaleMeasurementMap (k := k) (d := d) α) := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have hα_real : (1 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
  have hα_inv : (α : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα_real
  rw [biLipschitzWith_self_iff_norm_sub hα_pos]
  intro f₁ f₂
  have hsub : splitScaleMeasurementMap α f₁ - splitScaleMeasurementMap α f₂ =
      pairBlock (fstBlock (f₁ - f₂)) ((α : ℂ) • sndBlock (f₁ - f₂)) := by
    ext t
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) t <;>
      simp [splitScaleMeasurementMap, mul_sub]
  have hnorm_f : ‖f₁ - f₂‖ ^ 2 = ‖fstBlock (f₁ - f₂)‖ ^ 2 + ‖sndBlock (f₁ - f₂)‖ ^ 2 :=
    norm_sq_eq_fstBlock_add_sndBlock (f₁ - f₂)
  have hnorm_Af : ‖splitScaleMeasurementMap α f₁ - splitScaleMeasurementMap α f₂‖ ^ 2 =
      ‖fstBlock (f₁ - f₂)‖ ^ 2 + (α : ℝ) ^ 2 * ‖sndBlock (f₁ - f₂)‖ ^ 2 := by
    rw [hsub, norm_sq_pairBlock, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (NNReal.coe_nonneg α), mul_pow]
  constructor
  · rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow, hnorm_f, hnorm_Af]
    have h1 : ((α : ℝ)⁻¹) ^ 2 ≤ 1 := by nlinarith [inv_nonneg.mpr (NNReal.coe_nonneg α)]
    have h2 : ((α : ℝ)⁻¹) ^ 2 * (α : ℝ) ^ 2 = 1 := by
      have hne : (α : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hα_pos).ne'
      field_simp
    have h3 : ((α : ℝ)⁻¹) ^ 2 ≤ (α : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg ‖fstBlock (f₁ - f₂)‖, sq_nonneg ‖sndBlock (f₁ - f₂)‖]
  · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, hnorm_f, hnorm_Af]
    have h1 : (1 : ℝ) ≤ (α : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg ‖fstBlock (f₁ - f₂)‖, sq_nonneg ‖sndBlock (f₁ - f₂)‖]

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

/-- Joint intended-domain non-vacuity theorem for the standing bi-Lipschitz operator assumptions:
for any dimensions $k, d \in \mathbb{N}$ and any distortion constant $\alpha > 1$, there exist
concrete injective operators $\mathcal{A} : \mathbb{C}^{k + d} \to \mathbb{C}^{k + d}$ and
$\mathcal{G} : \mathbb{C}^k \to \mathbb{C}^{k + d}$ and constants $\beta, \gamma > 1$ satisfying
$1 < \beta$, $1 < \gamma < \alpha$, $\beta\gamma < \alpha$, `Injective A`, `Injective G`,
`BiLipschitzWith α α A`, `BiLipschitzWith β β G`, and `BiLipschitzWith γ γ (A ∘ G)`. -/
theorem exists_intended_domain_regularized_system (k d : ℕ) {α : ℝ≥0} (hα : 1 < α) :
    ∃ (A : EuclideanSpace ℂ (Fin (k + d)) → EuclideanSpace ℂ (Fin (k + d)))
      (G : EuclideanSpace ℂ (Fin k) → EuclideanSpace ℂ (Fin (k + d)))
      (β γ : ℝ≥0),
      1 < β ∧ 1 < γ ∧ γ < α ∧ (β : ℝ) * (γ : ℝ) < (α : ℝ) ∧
      Injective A ∧ Injective G ∧
      BiLipschitzWith α α A ∧ BiLipschitzWith β β G ∧ BiLipschitzWith γ γ (A ∘ G) := by
  have hα_real : (1 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have hsqrt_gt : 1 < Real.sqrt (α : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hα_real
  have hsqrt_lt : Real.sqrt (α : ℝ) < (α : ℝ) := by
    have hpos : 0 < Real.sqrt (α : ℝ) := by positivity
    nlinarith [Real.sq_sqrt (NNReal.coe_nonneg α)]
  have hβ_gt_real : 1 < Real.sqrt (Real.sqrt (α : ℝ)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hsqrt_gt
  let β : ℝ≥0 := ⟨Real.sqrt (Real.sqrt (α : ℝ)), Real.sqrt_nonneg _⟩
  have hβ_gt : 1 < β := by exact_mod_cast hβ_gt_real
  have hβ_sq : (β : ℝ) * (β : ℝ) = Real.sqrt (α : ℝ) := by
    change Real.sqrt (Real.sqrt (α : ℝ)) * Real.sqrt (Real.sqrt (α : ℝ)) = Real.sqrt (α : ℝ)
    exact Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have hβ_mul_lt : (β : ℝ) * (β : ℝ) < (α : ℝ) := hβ_sq.trans_lt hsqrt_lt
  have hβ_lt : β < α := by
    have hβ_real_lt : (β : ℝ) < (α : ℝ) := by nlinarith
    exact_mod_cast hβ_real_lt
  have hA : BiLipschitzWith α α (splitScaleMeasurementMap (k := k) (d := d) α) :=
    biLipschitzWith_splitScaleMeasurementMap hα.le
  have hG : BiLipschitzWith β β (scaledCoordGenerativeModel (k := k) (d := d) β 0) :=
    biLipschitzWith_scaledCoordGenerativeModel hβ_gt.le 0
  have hAG : BiLipschitzWith β β
      (splitScaleMeasurementMap α ∘ scaledCoordGenerativeModel (k := k) (d := d) β 0) := by
    rw [splitScaleMeasurementMap_comp_scaledCoordGenerativeModel]
    exact hG
  exact ⟨splitScaleMeasurementMap α, scaledCoordGenerativeModel β 0, β, β,
    hβ_gt, hβ_gt, hβ_lt, hβ_mul_lt, hA.injective, hG.injective, hA, hG, hAG⟩

/-- Full joint intended-domain non-vacuity theorem: for any $k \in \mathbb{N}$, any $d \ge 1$,
any $\alpha > 1$, and any regularization parameter $\lambda > 0$, there exist concrete operators
$\mathcal{A}, \mathcal{G}$, constants $\beta, \gamma > 1$, ground truth ${\bf f}_0$, nonzero
noise $\boldsymbol{\varepsilon} \ne 0$, measurement
${\bf y} = \mathcal{A}({\bf f}_0) + \boldsymbol{\varepsilon}$, and explicit global minimizers for
`conventionalObjective`, `generativeObjective`, `combinedObjective`, and the approximation bias
problem, with strictly positive generative bias. -/
theorem exists_intended_domain_full_system {k d : ℕ} (hd : 1 ≤ d) {α : ℝ≥0} (hα : 1 < α)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ (A : EuclideanSpace ℂ (Fin (k + d)) → EuclideanSpace ℂ (Fin (k + d)))
      (G : EuclideanSpace ℂ (Fin k) → EuclideanSpace ℂ (Fin (k + d)))
      (β γ : ℝ≥0) (f₀ : EuclideanSpace ℂ (Fin (k + d)))
      (ε y : EuclideanSpace ℂ (Fin (k + d)))
      (z₀ zHat_gen zHat_unif : EuclideanSpace ℂ (Fin k))
      (fHat_conv fHat_unif : EuclideanSpace ℂ (Fin (k + d))),
      1 < β ∧ 1 < γ ∧ γ < α ∧ (β : ℝ) * (γ : ℝ) < (α : ℝ) ∧
      Injective A ∧ Injective G ∧
      BiLipschitzWith α α A ∧ BiLipschitzWith β β G ∧ BiLipschitzWith γ γ (A ∘ G) ∧
      y = A f₀ + ε ∧ ε ≠ 0 ∧ 0 < generativeBias G f₀ ∧
      IsMinOn (conventionalObjective A y) univ fHat_conv ∧
      IsMinOn (generativeObjective A G y) univ zHat_gen ∧
      IsMinOn (fun z ↦ ‖G z - f₀‖) univ z₀ ∧
      IsMinOn (combinedObjective A G y lam) univ (zHat_unif, fHat_unif) := by
  have hα_real : (1 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have hα_pos : (0 : ℝ) < (α : ℝ) := by linarith
  have hα_ne_real : (α : ℝ) ≠ 0 := hα_pos.ne'
  have hα_ne_C : (α : ℂ) ≠ 0 := by exact_mod_cast hα_ne_real
  have hsqrt_gt : 1 < Real.sqrt (α : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hα_real
  have hsqrt_lt : Real.sqrt (α : ℝ) < (α : ℝ) := by
    have hpos : 0 < Real.sqrt (α : ℝ) := by positivity
    nlinarith [Real.sq_sqrt (NNReal.coe_nonneg α)]
  have hβ_gt_real : 1 < Real.sqrt (Real.sqrt (α : ℝ)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hsqrt_gt
  let β : ℝ≥0 := ⟨Real.sqrt (Real.sqrt (α : ℝ)), Real.sqrt_nonneg _⟩
  have hβ_gt : 1 < β := by exact_mod_cast hβ_gt_real
  have hβ_sq : (β : ℝ) * (β : ℝ) = Real.sqrt (α : ℝ) := by
    change Real.sqrt (Real.sqrt (α : ℝ)) * Real.sqrt (Real.sqrt (α : ℝ)) = Real.sqrt (α : ℝ)
    exact Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have hβ_mul_lt : (β : ℝ) * (β : ℝ) < (α : ℝ) := hβ_sq.trans_lt hsqrt_lt
  have hβ_lt : β < α := by
    have hβ_real_lt : (β : ℝ) < (α : ℝ) := by nlinarith
    exact_mod_cast hβ_real_lt
  let A := splitScaleMeasurementMap (k := k) (d := d) α
  let G := scaledCoordGenerativeModel (k := k) (d := d) β 0
  have hA : BiLipschitzWith α α A := biLipschitzWith_splitScaleMeasurementMap hα.le
  have hG : BiLipschitzWith β β G := biLipschitzWith_scaledCoordGenerativeModel hβ_gt.le 0
  have hAG : BiLipschitzWith β β (A ∘ G) := by
    rw [show A ∘ G = G from splitScaleMeasurementMap_comp_scaledCoordGenerativeModel α β]
    exact hG
  let e₀ : EuclideanSpace ℂ (Fin d) :=
    WithLp.toLp 2 (fun j : Fin d ↦ if j = ⟨0, hd⟩ then (1 : ℂ) else 0)
  have he₀_norm_sq : ‖e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum :
        (∑ j : Fin d, ‖e₀.ofLp j‖ ^ 2) =
          ∑ j : Fin d, if j = ⟨0, hd⟩ then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j = ⟨0, hd⟩ <;> simp [e₀, hj]
    simp [hsum]
  have he₀_norm : ‖e₀‖ = 1 := by nlinarith [norm_nonneg e₀]
  let f₀ : EuclideanSpace ℂ (Fin (k + d)) := pairBlock 0 e₀
  let ε : EuclideanSpace ℂ (Fin (k + d)) := pairBlock 0 e₀
  let y : EuclideanSpace ℂ (Fin (k + d)) := A f₀ + ε
  have hy_eq : y = pairBlock 0 (((α : ℂ) + 1) • e₀) := by
    ext t
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) t
    · simp [y, A, f₀, ε, splitScaleMeasurementMap]
    · simp [y, A, f₀, ε, splitScaleMeasurementMap, add_mul]
  have hε_ne : ε ≠ 0 := by
    intro h0
    have h1 : ‖ε‖ ^ 2 = 1 := by simp [ε, he₀_norm_sq]
    rw [h0, norm_zero, sq, zero_mul] at h1
    norm_num at h1
  have hz₀_min : IsMinOn (fun z ↦ ‖G z - f₀‖) univ (0 : EuclideanSpace ℂ (Fin k)) := by
    rw [isMinOn_univ_iff]
    intro z
    have hG0 : G 0 - f₀ = pairBlock 0 (-e₀) := by
      ext t
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) t <;>
        simp [G, f₀, scaledCoordGenerativeModel]
    have hGz : G z - f₀ = pairBlock ((β : ℂ) • z) (-e₀) := by
      ext t
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) t <;>
        simp [G, f₀, scaledCoordGenerativeModel]
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hG0, hGz, norm_sq_pairBlock,
      norm_sq_pairBlock]
    simp
  have hbias_pos : 0 < generativeBias G f₀ := by
    rw [generativeBias_eq_of_isMinOn hz₀_min]
    have hG0 : G 0 - f₀ = pairBlock 0 (-e₀) := by
      ext t
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) t <;>
        simp [G, f₀, scaledCoordGenerativeModel]
    have hsq : ‖G 0 - f₀‖ ^ 2 = 1 := by
      rw [hG0, norm_sq_pairBlock, norm_zero, norm_neg, he₀_norm_sq]
      norm_num
    nlinarith [norm_nonneg (G 0 - f₀)]
  let fHat_conv : EuclideanSpace ℂ (Fin (k + d)) :=
    pairBlock 0 ((((α : ℂ) + 1) / (α : ℂ)) • e₀)
  have hfHat_conv_min : IsMinOn (conventionalObjective A y) univ fHat_conv := by
    rw [isMinOn_univ_iff]
    intro f
    have hzero : A fHat_conv = y := by
      rw [hy_eq]
      ext t
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) t
      · simp [A, fHat_conv, splitScaleMeasurementMap]
      · simp only [A, fHat_conv, splitScaleMeasurementMap, fstBlock_pairBlock, sndBlock_pairBlock,
          pairBlock_ofLp_natAdd, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        field_simp [hα_ne_C]
    simp only [conventionalObjective_apply, hzero, sub_self, norm_zero, zero_pow two_ne_zero]
    positivity
  have hzHat_gen_min : IsMinOn (generativeObjective A G y) univ (0 : EuclideanSpace ℂ (Fin k)) := by
    rw [isMinOn_univ_iff]
    intro z
    have hAGz : ∀ w : EuclideanSpace ℂ (Fin k),
        A (G w) - y = pairBlock ((β : ℂ) • w) (-(((α : ℂ) + 1) • e₀)) := by
      intro w
      rw [hy_eq]
      ext t
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) t <;>
        simp [A, G, splitScaleMeasurementMap, scaledCoordGenerativeModel]
    have hAG0 : A (G 0) - y = pairBlock 0 (-(((α : ℂ) + 1) • e₀)) := by
      simpa using hAGz 0
    simp only [generativeObjective_apply, hAGz z, hAG0, norm_sq_pairBlock, norm_zero,
      zero_pow two_ne_zero, zero_add]
    exact le_add_of_nonneg_left (sq_nonneg _)
  set r : ℝ := (α : ℝ) * ((α : ℝ) + 1) / ((α : ℝ) ^ 2 + lam ^ 2)
  let fHat_unif : EuclideanSpace ℂ (Fin (k + d)) := pairBlock 0 ((r : ℂ) • e₀)
  have hden_pos : 0 < (α : ℝ) ^ 2 + lam ^ 2 := by positivity
  have hden_ne : (α : ℝ) ^ 2 + lam ^ 2 ≠ 0 := hden_pos.ne'
  have hfHat_unif_min :
      IsMinOn (combinedObjective A G y lam) univ ((0 : EuclideanSpace ℂ (Fin k)), fHat_unif) := by
    rw [isMinOn_univ_iff]
    rintro ⟨z, f⟩
    simp only [combinedObjective_apply]
    have hval_hat :
        ‖A fHat_unif - y‖ ^ 2 + lam ^ 2 * ‖G 0 - fHat_unif‖ ^ 2 =
          ((α : ℝ) * r - ((α : ℝ) + 1)) ^ 2 + lam ^ 2 * r ^ 2 := by
      have h1 : A fHat_unif - y = pairBlock 0 ((((α : ℝ) * r - ((α : ℝ) + 1) : ℝ) : ℂ) • e₀) := by
        rw [hy_eq]
        ext t
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) t
        · simp [A, fHat_unif, splitScaleMeasurementMap]
        · simp [A, fHat_unif, splitScaleMeasurementMap]
          ring
      have h2 : G 0 - fHat_unif = pairBlock 0 (-(r : ℂ) • e₀) := by
        ext t
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) t <;>
          simp [G, fHat_unif, scaledCoordGenerativeModel]
      rw [h1, h2, norm_sq_pairBlock, norm_sq_pairBlock, norm_zero, zero_pow two_ne_zero, zero_add,
        zero_add, norm_smul, norm_smul, norm_neg, Complex.norm_real, Complex.norm_real,
        he₀_norm, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    rw [hval_hat]
    have hAf_sub : A f - y =
        pairBlock (fstBlock f) ((α : ℂ) • sndBlock f - ((α : ℂ) + 1) • e₀) := by
      rw [hy_eq]
      ext t
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) t <;>
        simp [A, splitScaleMeasurementMap]
    have hGf_sub : G z - f =
        pairBlock ((β : ℂ) • z - fstBlock f) (-sndBlock f) := by
      ext t
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) t <;>
        simp [G, scaledCoordGenerativeModel]
    rw [hAf_sub, hGf_sub, norm_sq_pairBlock, norm_sq_pairBlock, norm_neg]
    have hfst_nonneg : 0 ≤ ‖fstBlock f‖ ^ 2 + lam ^ 2 * ‖(β : ℂ) • z - fstBlock f‖ ^ 2 := by
      positivity
    have hsnd_ge :
        ((α : ℝ) * r - ((α : ℝ) + 1)) ^ 2 + lam ^ 2 * r ^ 2 ≤
          ‖(α : ℂ) • sndBlock f - ((α : ℂ) + 1) • e₀‖ ^ 2 + lam ^ 2 * ‖sndBlock f‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      have h0_mem : (⟨0, hd⟩ : Fin d) ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
      have hterm0 :
          ((α : ℝ) * r - ((α : ℝ) + 1)) ^ 2 + lam ^ 2 * r ^ 2 ≤
            ‖((α : ℂ) • sndBlock f - ((α : ℂ) + 1) • e₀).ofLp ⟨0, hd⟩‖ ^ 2 +
              lam ^ 2 * ‖(sndBlock f).ofLp ⟨0, hd⟩‖ ^ 2 := by
        set w : ℂ := (sndBlock f).ofLp ⟨0, hd⟩
        have hcoord : ((α : ℂ) • sndBlock f - ((α : ℂ) + 1) • e₀).ofLp ⟨0, hd⟩ =
            (α : ℂ) * w - ((α : ℂ) + 1) := by
          simp [e₀, w]
        rw [hcoord, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.add_re, Complex.one_re, Complex.sub_im, Complex.mul_im, Complex.add_im,
          Complex.one_im, zero_mul, sub_zero, add_zero]
        have hquad :
            ((α : ℝ) * w.re - ((α : ℝ) + 1)) ^ 2 + lam ^ 2 * w.re ^ 2 -
              (((α : ℝ) * r - ((α : ℝ) + 1)) ^ 2 + lam ^ 2 * r ^ 2) =
            ((α : ℝ) ^ 2 + lam ^ 2) * (w.re - r) ^ 2 := by
          simp only [r]
          field_simp [hden_ne]
          ring
        have hre_nonneg : 0 ≤ ((α : ℝ) ^ 2 + lam ^ 2) * (w.re - r) ^ 2 := by positivity
        have him_nonneg : 0 ≤ ((α : ℝ) * w.im) ^ 2 + lam ^ 2 * (w.im * w.im) := by
          nlinarith [sq_nonneg ((α : ℝ) * w.im), sq_nonneg (lam * w.im)]
        nlinarith
      have hsum_ge := Finset.single_le_sum (f := fun j : Fin d ↦
          ‖((α : ℂ) • sndBlock f - ((α : ℂ) + 1) • e₀).ofLp j‖ ^ 2 +
            lam ^ 2 * ‖(sndBlock f).ofLp j‖ ^ 2)
        (fun j _ ↦ by positivity) h0_mem
      exact hterm0.trans hsum_ge
    linarith
  exact ⟨A, G, β, β, f₀, ε, y, 0, 0, 0, fHat_conv, fHat_unif,
    hβ_gt, hβ_gt, hβ_lt, hβ_mul_lt, hA.injective, hG.injective, hA, hG, hAG,
    rfl, hε_ne, hbias_pos, hfHat_conv_min, hzHat_gen_min, hz₀_min, hfHat_unif_min⟩

/-! ### Section II.C Lemma 3 Proof-Step Counterexample (`SampTA_PtyGenography.tex:246`) -/

/-- Counterexample to the unspecialized square-root residual bound: there exists a concrete system
on $\mathbb{C}^1, \mathbb{C}^2$ satisfying the standing bi-Lipschitz assumptions ($1 < \beta$,
$1 < \gamma < \alpha$, $\beta\gamma < \alpha$, injectivity and bi-Lipschitz bounds for
$\mathcal{A}$, $\mathcal{G}$, and $\mathcal{A} \circ \mathcal{G}$), additive noise
${\bf y} = \mathcal{A}({\bf f}_0) + \boldsymbol{\varepsilon}$, $\lambda > 0$, and global
optimality of $(\tilde{\bf z}, \tilde{\bf f})$ for `combinedObjective A G y lam`, together with
${\bf f} \in \mathbb{C}^2$ and ${\bf z} \in \mathbb{C}^1$ such that
$$\sqrt{\|\mathcal{A}({\bf f}) - \mathcal{A}({\bf f}_0)\|_2^2 +
  \lambda^2 \|\mathcal{G}({\bf z}) - {\bf f}\|_2^2 + \|\boldsymbol{\varepsilon}\|_2^2} <
  \|\mathcal{A}(\tilde{\bf f}) - {\bf y}\|_2.$$ -/
theorem exists_counterexample_unified_residual_sqrt_step :
    ∃ (A : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2))
      (G : EuclideanSpace ℂ (Fin 1) → EuclideanSpace ℂ (Fin 2))
      (α β γ : ℝ≥0)
      (f₀ fHat f : EuclideanSpace ℂ (Fin 2))
      (zHat z : EuclideanSpace ℂ (Fin 1))
      (y ε : EuclideanSpace ℂ (Fin 2)) (lam : ℝ),
      1 < α ∧ 1 < β ∧ 1 < γ ∧ γ < α ∧ (β : ℝ) * (γ : ℝ) < (α : ℝ) ∧
      Injective A ∧ Injective G ∧
      BiLipschitzWith α α A ∧ BiLipschitzWith β β G ∧ BiLipschitzWith γ γ (A ∘ G) ∧
      0 < lam ∧ y = A f₀ + ε ∧
      IsMinOn (combinedObjective A G y lam) univ (zHat, fHat) ∧
      Real.sqrt (‖A f - A f₀‖ ^ 2 + lam ^ 2 * ‖G z - f‖ ^ 2 + ‖ε‖ ^ 2) <
        ‖A fHat - y‖ := by
  let A : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
    splitScaleMeasurementMap (k := 1) (d := 1) 10
  let G : EuclideanSpace ℂ (Fin 1) → EuclideanSpace ℂ (Fin 2) :=
    scaledCoordGenerativeModel (k := 1) (d := 1) 2 0
  have hA : BiLipschitzWith 10 10 A :=
    biLipschitzWith_splitScaleMeasurementMap (k := 1) (d := 1) (by norm_num)
  have hG : BiLipschitzWith 2 2 G :=
    biLipschitzWith_scaledCoordGenerativeModel (k := 1) (d := 1) (by norm_num) 0
  have hAG : BiLipschitzWith 2 2 (A ∘ G) := by
    rw [show A ∘ G = G from
      splitScaleMeasurementMap_comp_scaledCoordGenerativeModel (k := 1) (d := 1) 10 2]
    exact hG
  let e1 : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℂ))
  have he1_sq : ‖e1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [e1]
  have he1_norm : ‖e1‖ = 1 := by nlinarith [norm_nonneg e1]
  let f₀ : EuclideanSpace ℂ (Fin 2) := pairBlock (k := 1) (n := 1) 0 e1
  let ε : EuclideanSpace ℂ (Fin 2) := pairBlock (k := 1) (n := 1) 0 ((10 : ℂ) • e1)
  let y : EuclideanSpace ℂ (Fin 2) := A f₀ + ε
  have hy_eq : y = pairBlock (k := 1) (n := 1) 0 ((20 : ℂ) • e1) := by
    ext t
    refine Fin.addCases (m := 1) (n := 1) (fun i ↦ ?_) (fun j ↦ ?_) t
    · simp [y, A, f₀, ε, splitScaleMeasurementMap]
    · simp only [y, A, f₀, ε, splitScaleMeasurementMap, fstBlock_pairBlock, sndBlock_pairBlock,
        WithLp.ofLp_add, Pi.add_apply, pairBlock_ofLp_natAdd, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul]
      push_cast
      ring
  let fHat : EuclideanSpace ℂ (Fin 2) := pairBlock (k := 1) (n := 1) 0 (((2 / 5 : ℝ) : ℂ) • e1)
  let zHat : EuclideanSpace ℂ (Fin 1) := 0
  let f : EuclideanSpace ℂ (Fin 2) := 0
  let z : EuclideanSpace ℂ (Fin 1) := 0
  let lam : ℝ := 20
  have hAfHat_sub : A fHat - y = pairBlock (k := 1) (n := 1) 0 ((-16 : ℂ) • e1) := by
    rw [hy_eq]
    ext t
    refine Fin.addCases (m := 1) (n := 1) (fun i ↦ ?_) (fun j ↦ ?_) t
    · simp [A, fHat, splitScaleMeasurementMap]
    · simp only [A, fHat, splitScaleMeasurementMap, fstBlock_pairBlock, sndBlock_pairBlock,
        WithLp.ofLp_sub, Pi.sub_apply, pairBlock_ofLp_natAdd, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul]
      norm_num
  have hGfHat_sub : G zHat - fHat = pairBlock (k := 1) (n := 1) 0 ((-(2 / 5 : ℝ) : ℂ) • e1) := by
    ext t
    refine Fin.addCases (m := 1) (n := 1) (fun i ↦ ?_) (fun j ↦ ?_) t
    · simp [G, zHat, fHat, scaledCoordGenerativeModel]
    · simp only [G, zHat, fHat, scaledCoordGenerativeModel, WithLp.ofLp_sub, Pi.sub_apply,
        WithLp.ofLp_add, Pi.add_apply, pairBlock_ofLp_natAdd, WithLp.ofLp_zero, Pi.zero_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
  have hmin : IsMinOn (combinedObjective A G y lam) univ (zHat, fHat) := by
    rw [isMinOn_univ_iff]
    rintro ⟨z', f'⟩
    simp only [combinedObjective_apply]
    have hval_hat : ‖A fHat - y‖ ^ 2 + lam ^ 2 * ‖G zHat - fHat‖ ^ 2 = 320 := by
      rw [hAfHat_sub, hGfHat_sub, norm_sq_pairBlock, norm_sq_pairBlock, norm_zero,
        zero_pow two_ne_zero, zero_add, zero_add, norm_smul, norm_smul, he1_norm, mul_one, mul_one]
      have h16 : ‖(-16 : ℂ)‖ = 16 := by
        rw [norm_neg]
        norm_num
      have h25 : ‖((-(2 / 5 : ℝ) : ℂ))‖ = 2 / 5 := by
        rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
        norm_num
      rw [h16, h25]
      norm_num [lam]
    rw [hval_hat]
    have hAf'_sub : A f' - y =
        pairBlock (k := 1) (n := 1) (fstBlock (k := 1) (n := 1) f')
          ((10 : ℂ) • sndBlock (k := 1) (n := 1) f' - (20 : ℂ) • e1) := by
      rw [hy_eq]
      ext t
      refine Fin.addCases (m := 1) (n := 1) (fun i ↦ ?_) (fun j ↦ ?_) t
      · simp [A, splitScaleMeasurementMap]
      · simp only [A, splitScaleMeasurementMap, WithLp.ofLp_sub, Pi.sub_apply,
          pairBlock_ofLp_natAdd, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        push_cast
        rfl
    have hGf'_sub : G z' - f' =
        pairBlock (k := 1) (n := 1) ((2 : ℂ) • z' - fstBlock (k := 1) (n := 1) f')
          (-sndBlock (k := 1) (n := 1) f') := by
      ext t
      refine Fin.addCases (m := 1) (n := 1) (fun i ↦ ?_) (fun j ↦ ?_) t
      · simp [G, scaledCoordGenerativeModel]
      · simp only [G, scaledCoordGenerativeModel, WithLp.ofLp_sub, Pi.sub_apply,
          pairBlock_ofLp_natAdd, WithLp.ofLp_zero, Pi.zero_apply, add_zero, WithLp.ofLp_neg,
          Pi.neg_apply, sndBlock_ofLp_apply, zero_sub]
    rw [hAf'_sub, hGf'_sub, norm_sq_pairBlock, norm_sq_pairBlock, norm_neg]
    have hfst : 0 ≤ ‖fstBlock (k := 1) (n := 1) f'‖ ^ 2 +
        lam ^ 2 * ‖(2 : ℂ) • z' - fstBlock (k := 1) (n := 1) f'‖ ^ 2 := by positivity
    have hsnd :
        320 ≤ ‖(10 : ℂ) • sndBlock (k := 1) (n := 1) f' - (20 : ℂ) • e1‖ ^ 2 +
          lam ^ 2 * ‖sndBlock (k := 1) (n := 1) f'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_one]
      set w : ℂ := (sndBlock (k := 1) (n := 1) f').ofLp 0
      have hw : ((10 : ℂ) • sndBlock (k := 1) (n := 1) f' - (20 : ℂ) • e1).ofLp 0 =
          10 * w - 20 := by
        simp [e1, w]
      rw [hw, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.sub_im, Complex.mul_im, zero_mul, sub_zero, add_zero]
      nlinarith [sq_nonneg (5 * w.re - 2), sq_nonneg w.im]
    linarith
  have hstrict : Real.sqrt (‖A f - A f₀‖ ^ 2 + lam ^ 2 * ‖G z - f‖ ^ 2 + ‖ε‖ ^ 2) <
      ‖A fHat - y‖ := by
    have hAf_sub : A f - A f₀ = pairBlock (k := 1) (n := 1) 0 ((-10 : ℂ) • e1) := by
      ext t
      refine Fin.addCases (m := 1) (n := 1) (fun i ↦ ?_) (fun j ↦ ?_) t
      · simp [A, f, f₀, splitScaleMeasurementMap]
      · simp only [A, f, f₀, splitScaleMeasurementMap, WithLp.ofLp_sub, Pi.sub_apply,
          pairBlock_ofLp_natAdd, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          sndBlock_ofLp_apply, WithLp.ofLp_zero, Pi.zero_apply, fstBlock_pairBlock,
          sndBlock_pairBlock]
        norm_num
    have hGz_sub : G z - f = 0 := by
      ext t
      refine Fin.addCases (m := 1) (n := 1) (fun i ↦ ?_) (fun j ↦ ?_) t
      · simp [G, z, f, scaledCoordGenerativeModel]
      · simp only [G, z, f, scaledCoordGenerativeModel, pairBlock_ofLp_natAdd, WithLp.ofLp_zero,
          Pi.zero_apply, add_zero, sub_zero]
    have h10 : ‖(10 : ℂ)‖ = 10 := by norm_num
    have hneg10 : ‖(-10 : ℂ)‖ = 10 := by rw [norm_neg]; norm_num
    have hneg16 : ‖(-16 : ℂ)‖ = 16 := by rw [norm_neg]; norm_num
    have hlhs : ‖A f - A f₀‖ ^ 2 + lam ^ 2 * ‖G z - f‖ ^ 2 + ‖ε‖ ^ 2 = 200 := by
      rw [hAf_sub, hGz_sub, norm_sq_pairBlock, norm_sq_pairBlock, norm_zero, norm_zero,
        zero_pow two_ne_zero, zero_add, zero_add, mul_zero, add_zero, norm_smul, norm_smul,
        he1_norm, mul_one, mul_one, hneg10, h10]
      norm_num
    have hrhs_sq : ‖A fHat - y‖ ^ 2 = 256 := by
      rw [hAfHat_sub, norm_sq_pairBlock, norm_zero, zero_pow two_ne_zero, zero_add, norm_smul,
        he1_norm, mul_one, hneg16]
      norm_num
    have hrhs : ‖A fHat - y‖ = 16 := by
      nlinarith [norm_nonneg (A fHat - y)]
    rw [hlhs, hrhs, Real.sqrt_lt' (by norm_num)]
    norm_num
  exact ⟨A, G, 10, 2, 2, f₀, fHat, f, zHat, z, y, ε, lam,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hA.injective, hG.injective, hA, hG, hAG, by norm_num, rfl, hmin, hstrict⟩

end ConcreteModels

end Papers.arxiv_2502_01338
