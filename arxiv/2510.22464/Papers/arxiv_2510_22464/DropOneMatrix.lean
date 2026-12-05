module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anik Burman, Elizabeth L. Ogburn, Abhirup
   Datta, "Robust Spatial Confounding Adjustment via Basis Voting", arXiv:2510.22464 (v2),
   https://arxiv.org/abs/2510.22464. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.EmpiricalDensityBernstein
public import PaperLib.Probability.Independence.IIDSample
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2510_22464.CandidateDefs

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Drop-One Projection Algebra and Sample Matrix Inverse Tightness

Orthogonal column-projection identities, leave-one-out projected outcome decompositions, reduced
`d × d` drop-one weight matrix reductions, and spectral-norm tightness of sample-mean matrices and
their inverses.

## Main declarations

* `Papers.arxiv_2510_22464.colProjMatrix_transpose`,
  `Papers.arxiv_2510_22464.colProjMatrix_mul_self`,
  `Papers.arxiv_2510_22464.colProjMatrix_mul_eq_self`: symmetry, idempotence, and column-space
  reproduction for `colProjMatrix`.
* `Papers.arxiv_2510_22464.projOutcomeVec_eq_leaveOneOut`: leave-one-out projected outcome
  decomposition into exposure, drop-one confounder basis, `j`-th confounder direction, tail
  residual, and noise terms.
* `Papers.arxiv_2510_22464.inv_nat_smul_basisProj_sub_dropOneProj`,
  `Papers.arxiv_2510_22464.inv_nat_mul_dotProduct_basisProj_sub_dropOneProj`,
  `Papers.arxiv_2510_22464.one_sub_dropOneProj_mul_basisProj_confounderVec`: Frisch-Waugh-Lovell
  reduction to the `d × d` matrix `dropOneWeightMatrix` and confounder projection orthogonality on
  unconfounded directions.
* `Papers.arxiv_2510_22464.isBigOInProbability_one_of_eventually`,
  `Papers.arxiv_2510_22464.isBigOInProbability_one_of_ae_tendsto`,
  `Papers.arxiv_2510_22464.isBigOInProbability_one_of_le`,
  `Papers.arxiv_2510_22464.measurable_l2_opNorm_comp`,
  `Papers.arxiv_2510_22464.measurable_det_comp`,
  `Papers.arxiv_2510_22464.measurable_nonsing_inv_comp`: `O_P(1)` and matrix measurability
  helpers under spectral norm.
* `Papers.arxiv_2510_22464.isBigOInProbability_sqrt_mul_rect_matrix_sub`,
  `Papers.arxiv_2510_22464.isBigOInProbability_sqrt_mul_matrix_sub`,
  `Papers.arxiv_2510_22464.isBigOInProbability_sqrt_mul_matrix_inv_sub`: `O_P(1)` spectral-norm
  tightness of `√n`-scaled sample-mean matrices and their nonsingular inverses.

## Source correspondence

From `arxiv.tex` (`arXiv:2510.22464v2`):
* `\label{eq:leave-one-dgp}`: `basisProjMatrix_mul_dropOneBasisMatrix`,
  `basisProjMatrix_mulVec_basisEvalVec`, `projOutcomeVec_eq_leaveOneOut`.
* `\label{eq:proj-simplify}`, `\label{eq:projn-orth}`:
  `inv_nat_smul_basisProj_sub_dropOneProj`,
  `inv_nat_mul_dotProduct_basisProj_sub_dropOneProj`,
  `one_sub_dropOneProj_mul_basisProj_confounderVec`.
* `\label{prop:tight-matrix-inv}` (Lemma 3, Section S3; cited as Proposition 3 at
  `arxiv.tex:1320`): `isBigOInProbability_sqrt_mul_rect_matrix_sub`,
  `isBigOInProbability_sqrt_mul_matrix_sub`, `isBigOInProbability_sqrt_mul_matrix_inv_sub`.

## Formalization notes

See `Papers/arxiv_2510_22464/README.md` (`## Formalization Notes`) regarding the finite
second-moment and invertibility hypotheses in Lemma 3.
-/

public section

namespace Papers.arxiv_2510_22464

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.L2Operator Ring

/-! ### 1. Orthogonal Projection Identities, Leave-One-Out DGP, and FWL Reduction -/

section ProjectionAlgebra

/-- Any column-space projection matrix `colProjMatrix M = M (Mᵀ M)⁻¹ Mᵀ` is symmetric. -/
theorem colProjMatrix_transpose {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) : (colProjMatrix M)ᵀ = colProjMatrix M := by
  rw [colProjMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]

/-- Idempotence `colProjMatrix M * colProjMatrix M = colProjMatrix M` when `Mᵀ * M` is a unit. -/
theorem colProjMatrix_mul_self {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix ι κ ℝ} (hM : IsUnit (Mᵀ * M)) :
    colProjMatrix M * colProjMatrix M = colProjMatrix M := by
  have hdet : IsUnit (Mᵀ * M).det := (Mᵀ * M).isUnit_iff_isUnit_det.mp hM
  calc
    colProjMatrix M * colProjMatrix M
      = M * (Mᵀ * M)⁻¹ * ((Mᵀ * M) * (Mᵀ * M)⁻¹) * Mᵀ := by
        simp only [colProjMatrix_def, Matrix.mul_assoc]
    _ = colProjMatrix M := by
        rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one, ← colProjMatrix_def]

/-- Column-space reproduction `colProjMatrix M * M = M` when `Mᵀ * M` is a unit. -/
theorem colProjMatrix_mul_eq_self {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix ι κ ℝ} (hM : IsUnit (Mᵀ * M)) :
    colProjMatrix M * M = M := by
  have hdet : IsUnit (Mᵀ * M).det := (Mᵀ * M).isUnit_iff_isUnit_det.mp hM
  calc
    colProjMatrix M * M = M * ((Mᵀ * M)⁻¹ * (Mᵀ * M)) := by
      simp only [colProjMatrix_def, Matrix.mul_assoc]
    _ = M := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- Column-space vector reproduction `(colProjMatrix M).mulVec (M.mulVec c) = M.mulVec c` when
`Mᵀ * M` is a unit. -/
theorem colProjMatrix_mulVec_mulVec_eq_self {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix ι κ ℝ} (hM : IsUnit (Mᵀ * M)) (c : κ → ℝ) :
    (colProjMatrix M).mulVec (M.mulVec c) = M.mulVec c := by
  rw [Matrix.mulVec_mulVec, colProjMatrix_mul_eq_self hM]

private lemma dropOneBasisMatrix_eq_mul_inclusion {α Ω : Type*}
    (h : ℕ → α → ℝ) (S : ℕ → Ω → α) (n d : ℕ) (j : Fin d) (ω : Ω) :
    dropOneBasisMatrix h S n d j ω =
      basisEvalMatrix h S n d ω *
        Matrix.of (fun (v : Fin d) (u : {u : Fin d // u ≠ j}) ↦
          if v = u.1 then (1 : ℝ) else 0) := by
  ext i u
  simp [Matrix.mul_apply]

private lemma basisEvalVec_eq_basisEvalMatrix_mulVec_single {α Ω : Type*}
    (h : ℕ → α → ℝ) (S : ℕ → Ω → α) (n d : ℕ) (j : Fin d) (ω : Ω) :
    basisEvalVec h S n j ω = (basisEvalMatrix h S n d ω).mulVec (Pi.single j 1) := by
  ext i
  rw [Matrix.mulVec_single_one]
  simp

/-- `basisProjMatrix` fixes `dropOneBasisMatrix` by left multiplication whenever `H_dᵀ * H_d` is
invertible. -/
theorem basisProjMatrix_mul_dropOneBasisMatrix {α Ω : Type*}
    {h : ℕ → α → ℝ} {S : ℕ → Ω → α} {n d : ℕ} (j : Fin d) {ω : Ω}
    (hHd : IsUnit ((basisEvalMatrix h S n d ω)ᵀ * basisEvalMatrix h S n d ω)) :
    basisProjMatrix h S n d ω * dropOneBasisMatrix h S n d j ω =
      dropOneBasisMatrix h S n d j ω := by
  rw [basisProjMatrix_def, dropOneBasisMatrix_eq_mul_inclusion, ← Matrix.mul_assoc,
    colProjMatrix_mul_eq_self hHd]

/-- `basisProjMatrix` fixes any retained basis vector `basisEvalVec h S n j ω` (`j : Fin d`)
whenever `H_dᵀ * H_d` is invertible. -/
theorem basisProjMatrix_mulVec_basisEvalVec {α Ω : Type*}
    {h : ℕ → α → ℝ} {S : ℕ → Ω → α} {n d : ℕ} (j : Fin d) {ω : Ω}
    (hHd : IsUnit ((basisEvalMatrix h S n d ω)ᵀ * basisEvalMatrix h S n d ω)) :
    (basisProjMatrix h S n d ω).mulVec (basisEvalVec h S n j ω) = basisEvalVec h S n j ω := by
  rw [basisProjMatrix_def, basisEvalVec_eq_basisEvalMatrix_mulVec_single,
    colProjMatrix_mulVec_mulVec_eq_self hHd]

private lemma confounderVec_eq_dropOne_add_tail {α Ω : Type*} [MeasurableSpace α]
    {μ : Measure α} {h : ℕ → α → ℝ} {U : α → ℝ} {S : ℕ → Ω → α} {n d : ℕ} (j : Fin d) {ω : Ω}
    (htail : ∀ i : Fin n,
      (1 - finiteSupportIndicator μ h U d) * basisTail μ h U d (S i ω) =
        basisTail μ h U d (S i ω)) :
    confounderVec U S n ω =
      (dropOneBasisMatrix h S n d j ω).mulVec (fun u ↦ basisCoeff μ h U u.1) +
        basisCoeff μ h U j • basisEvalVec h S n j ω +
        (1 - finiteSupportIndicator μ h U d) • fun (i : Fin n) ↦ basisTail μ h U d (S i ω) := by
  ext i
  simp only [confounderVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisEvalVec_apply,
    htail i]
  have hsplit : basisTrunc μ h U d (S i ω) =
      ((dropOneBasisMatrix h S n d j ω).mulVec (fun u ↦ basisCoeff μ h U u.1)) i +
        basisCoeff μ h U j * h j (S i ω) := by
    rw [basisTrunc_apply, ← Fin.sum_univ_eq_sum_range]
    have hexcl : ((dropOneBasisMatrix h S n d j ω).mulVec (fun u ↦ basisCoeff μ h U u.1)) i =
        ∑ u ∈ Finset.univ.erase j, basisCoeff μ h U u * h u (S i ω) := by
      simp only [Matrix.mulVec, dotProduct, dropOneBasisMatrix_apply]
      let e : {u : Fin d // u ≠ j} ≃ {u : Fin d // u ∈ Finset.univ.erase j} :=
        { toFun := fun u ↦ ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩⟩
          invFun := fun u ↦ ⟨u.1, (Finset.mem_erase.mp u.2).1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Finset.sum_coe_sort (Finset.univ.erase j)]
      exact Fintype.sum_equiv e _ _ fun u ↦ mul_comm _ _
    rw [hexcl, Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  linarith [basisTrunc_add_basisTail μ h U d (S i ω), hsplit]

/-- Leave-one-out projected outcome decomposition onto the first `d` basis functions:
`Y_{n,d} = β • X_{n,d} + H_{-j|1:d} α_{-j,U} + α_U^(j) • h_{n,j} + (1 - λ_d) • P_d U_{n,>d}
+ P_d ε_n`. -/
theorem projOutcomeVec_eq_leaveOneOut {α Ω : Type*} [MeasurableSpace α]
    {μ : Measure α} {β : ℝ} {X U : α → ℝ} {h : ℕ → α → ℝ} {S : ℕ → Ω → α} {ε : ℕ → Ω → ℝ}
    {n d : ℕ} (j : Fin d) {ω : Ω}
    (hHd : IsUnit ((basisEvalMatrix h S n d ω)ᵀ * basisEvalMatrix h S n d ω))
    (htail : ∀ i : Fin n,
      (1 - finiteSupportIndicator μ h U d) * basisTail μ h U d (S i ω) =
        basisTail μ h U d (S i ω)) :
    projOutcomeVec β X U h S ε n d ω =
      β • projExposureVec X h S n d ω +
        (dropOneBasisMatrix h S n d j ω).mulVec (fun u ↦ basisCoeff μ h U u.1) +
        basisCoeff μ h U j • basisEvalVec h S n j ω +
        (1 - finiteSupportIndicator μ h U d) •
          (basisProjMatrix h S n d ω).mulVec (fun i ↦ basisTail μ h U d (S i ω)) +
        (basisProjMatrix h S n d ω).mulVec (noiseVec ε n ω) := by
  have hout : outcomeVec β X U S ε n ω =
      β • exposureVec X S n ω + confounderVec U S n ω + noiseVec ε n ω := by
    ext i; simp [outcomeVec_apply]
  have hdrop : (basisProjMatrix h S n d ω).mulVec
      ((dropOneBasisMatrix h S n d j ω).mulVec (fun u ↦ basisCoeff μ h U u.1)) =
      (dropOneBasisMatrix h S n d j ω).mulVec (fun u ↦ basisCoeff μ h U u.1) := by
    rw [Matrix.mulVec_mulVec, basisProjMatrix_mul_dropOneBasisMatrix j hHd]
  rw [projOutcomeVec_def, hout, confounderVec_eq_dropOne_add_tail j htail]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hdrop,
    basisProjMatrix_mulVec_basisEvalVec j hHd, projExposureVec_def]
  abel

private lemma nonsing_inv_smul_real {κ : Type*} [Fintype κ] [DecidableEq κ]
    {c : ℝ} (hc : c ≠ 0) (B : Matrix κ κ ℝ) : (c • B)⁻¹ = c⁻¹ • B⁻¹ := by
  by_cases hdet : IsUnit B.det
  · let u : ℝˣ := Units.mk0 c hc
    have hu := Matrix.inv_smul' B u hdet
    simpa [u, Units.smul_def] using hu
  · have hcdet : ¬ IsUnit (c • B).det := by
      rw [Matrix.det_smul]
      intro h
      exact hdet (isUnit_of_mul_isUnit_right h)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet,
      Matrix.nonsing_inv_apply_not_isUnit _ hcdet, smul_zero]

/-- Frisch-Waugh-Lovell reduction of `n⁻¹ • (P_d (I_n - P_{-j,d}) P_d)` to the `d × d` drop-one
weight matrix `((n⁻¹ • H_d) * A_{j,d} * (n⁻¹ • H_dᵀ))` for `1 ≤ n`. -/
theorem inv_nat_smul_basisProj_sub_dropOneProj {α Ω : Type*}
    (h : ℕ → α → ℝ) (S : ℕ → Ω → α) {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (j : Fin d) (ω : Ω) :
    (n : ℝ)⁻¹ • (basisProjMatrix h S n d ω *
      ((1 : Matrix (Fin n) (Fin n) ℝ) - dropOneProjMatrix h S n d j ω) *
      basisProjMatrix h S n d ω) =
      ((n : ℝ)⁻¹ • basisEvalMatrix h S n d ω) * dropOneWeightMatrix h S n d j ω *
        ((n : ℝ)⁻¹ • (basisEvalMatrix h S n d ω)ᵀ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinv_ne : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero hn0
  set Hd := basisEvalMatrix h S n d ω
  set Hmj := dropOneBasisMatrix h S n d j ω
  set G := Hdᵀ * Hd
  set D := Hmjᵀ * Hmj
  have hG : ((n : ℝ)⁻¹ • G)⁻¹ = (n : ℝ) • G⁻¹ := by
    rw [nonsing_inv_smul_real hinv_ne G, inv_inv]
  have hD : ((n : ℝ)⁻¹ • D)⁻¹ = (n : ℝ) • D⁻¹ := by
    rw [nonsing_inv_smul_real hinv_ne D, inv_inv]
  have hCnT : ((n : ℝ)⁻¹ • (Hmjᵀ * Hd))ᵀ = (n : ℝ)⁻¹ • (Hdᵀ * Hmj) := by
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [basisProjMatrix_def, colProjMatrix_def, dropOneProjMatrix_def, colProjMatrix_def,
    dropOneWeightMatrix_def]
  dsimp only
  change (n : ℝ)⁻¹ • (Hd * G⁻¹ * Hdᵀ * (1 - Hmj * D⁻¹ * Hmjᵀ) * (Hd * G⁻¹ * Hdᵀ)) =
    ((n : ℝ)⁻¹ • Hd) *
      (((n : ℝ)⁻¹ • G)⁻¹ *
        ((n : ℝ)⁻¹ • G - ((n : ℝ)⁻¹ • (Hmjᵀ * Hd))ᵀ * ((n : ℝ)⁻¹ • D)⁻¹ *
          ((n : ℝ)⁻¹ • (Hmjᵀ * Hd))) *
        ((n : ℝ)⁻¹ • G)⁻¹) *
      ((n : ℝ)⁻¹ • Hdᵀ)
  rw [hG, hD, hCnT]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, smul_sub, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  have hGG : Hdᵀ * (Hd * (G⁻¹ * Hdᵀ)) = G * (G⁻¹ * Hdᵀ) := by
    simp only [G, Matrix.mul_assoc]
  have hc1 : (n : ℝ)⁻¹ * ((n : ℝ) * ((n : ℝ)⁻¹ * (n : ℝ)) * (n : ℝ)⁻¹) = (n : ℝ)⁻¹ := by
    field_simp [hn0]
  have hc2 : (n : ℝ)⁻¹ * ((n : ℝ) * ((n : ℝ)⁻¹ * ((n : ℝ) * (n : ℝ)⁻¹) * (n : ℝ)) * (n : ℝ)⁻¹) =
      (n : ℝ)⁻¹ := by
    field_simp [hn0]
  rw [hGG, hc1, hc2]

/-- Bilinear dot-product reduction of `n⁻¹ * ((P_d v) ⬝ᵥ ((I_n - P_{-j,d}) (P_d w)))` to the
reduced `d × d` quadratic form `(n⁻¹ • H_dᵀ v) ⬝ᵥ (A_{j,d} (n⁻¹ • H_dᵀ w))` for `1 ≤ n`. -/
theorem inv_nat_mul_dotProduct_basisProj_sub_dropOneProj {α Ω : Type*}
    (h : ℕ → α → ℝ) (S : ℕ → Ω → α) {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (j : Fin d) (ω : Ω)
    (v w : Fin n → ℝ) :
    (n : ℝ)⁻¹ * dotProduct ((basisProjMatrix h S n d ω).mulVec v)
        (((1 - dropOneProjMatrix h S n d j ω).mulVec ((basisProjMatrix h S n d ω).mulVec w))) =
      dotProduct ((n : ℝ)⁻¹ • ((basisEvalMatrix h S n d ω)ᵀ.mulVec v))
        ((dropOneWeightMatrix h S n d j ω).mulVec
          ((n : ℝ)⁻¹ • ((basisEvalMatrix h S n d ω)ᵀ.mulVec w))) := by
  have hsymm : (basisProjMatrix h S n d ω)ᵀ = basisProjMatrix h S n d ω := by
    rw [basisProjMatrix_def, colProjMatrix_transpose]
  calc
    (n : ℝ)⁻¹ * dotProduct ((basisProjMatrix h S n d ω).mulVec v)
        (((1 - dropOneProjMatrix h S n d j ω).mulVec ((basisProjMatrix h S n d ω).mulVec w)))
      = (n : ℝ)⁻¹ * dotProduct v
          ((basisProjMatrix h S n d ω * (1 - dropOneProjMatrix h S n d j ω) *
            basisProjMatrix h S n d ω).mulVec w) := by
        congr 1
        rw [dotProduct_comm, ← hsymm, Matrix.dotProduct_transpose_mulVec, hsymm,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, dotProduct_comm]
    _ = dotProduct v (((n : ℝ)⁻¹ • (basisProjMatrix h S n d ω *
          (1 - dropOneProjMatrix h S n d j ω) * basisProjMatrix h S n d ω)).mulVec w) := by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    _ = dotProduct v ((((n : ℝ)⁻¹ • basisEvalMatrix h S n d ω) *
          dropOneWeightMatrix h S n d j ω *
          ((n : ℝ)⁻¹ • (basisEvalMatrix h S n d ω)ᵀ)).mulVec w) := by
        rw [inv_nat_smul_basisProj_sub_dropOneProj h S hn d j ω]
    _ = dotProduct ((n : ℝ)⁻¹ • ((basisEvalMatrix h S n d ω)ᵀ.mulVec v))
          ((dropOneWeightMatrix h S n d j ω).mulVec
            ((n : ℝ)⁻¹ • ((basisEvalMatrix h S n d ω)ᵀ.mulVec w))) := by
        have hT : ((n : ℝ)⁻¹ • (basisEvalMatrix h S n d ω)ᵀ) *ᵥ w =
            (n : ℝ)⁻¹ • ((basisEvalMatrix h S n d ω)ᵀ *ᵥ w) := Matrix.smul_mulVec _ _ _
        have hL : (((n : ℝ)⁻¹ • basisEvalMatrix h S n d ω)ᵀ).mulVec v =
            (n : ℝ)⁻¹ • ((basisEvalMatrix h S n d ω)ᵀ.mulVec v) := by
          rw [Matrix.transpose_smul, Matrix.smul_mulVec]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hT, ← hL,
          ← Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

/-- Confounder projection orthogonality: on an unconfounded index
`j ∈ unconfoundedIndices μ h X U d` (`α_U^(j) = 0`),
`(I_n - P_{-j,d}) P_d U_n = (1 - λ_d) • (I_n - P_{-j,d}) P_d U_{n,>d}`. -/
theorem one_sub_dropOneProj_mul_basisProj_confounderVec {α Ω : Type*} [MeasurableSpace α]
    {μ : Measure α} {h : ℕ → α → ℝ} {X U : α → ℝ} {S : ℕ → Ω → α} {n d : ℕ} {j : Fin d}
    (hj : j ∈ unconfoundedIndices μ h X U d) {ω : Ω}
    (hHd : IsUnit ((basisEvalMatrix h S n d ω)ᵀ * basisEvalMatrix h S n d ω))
    (hHmj : IsUnit ((dropOneBasisMatrix h S n d j ω)ᵀ * dropOneBasisMatrix h S n d j ω))
    (htail : ∀ i : Fin n,
      (1 - finiteSupportIndicator μ h U d) * basisTail μ h U d (S i ω) =
        basisTail μ h U d (S i ω)) :
    (((1 : Matrix (Fin n) (Fin n) ℝ) - dropOneProjMatrix h S n d j ω) *
        basisProjMatrix h S n d ω).mulVec (confounderVec U S n ω) =
      (1 - finiteSupportIndicator μ h U d) •
        (((1 : Matrix (Fin n) (Fin n) ℝ) - dropOneProjMatrix h S n d j ω) *
          basisProjMatrix h S n d ω).mulVec (fun i ↦ basisTail μ h U d (S i ω)) := by
  have hjU : basisCoeff μ h U j = 0 := (mem_unconfoundedIndices_iff.mp hj).2
  have hkill : (((1 : Matrix (Fin n) (Fin n) ℝ) - dropOneProjMatrix h S n d j ω) *
      basisProjMatrix h S n d ω).mulVec
        ((dropOneBasisMatrix h S n d j ω).mulVec (fun u ↦ basisCoeff μ h U u.1)) = 0 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, basisProjMatrix_mul_dropOneBasisMatrix j hHd,
      Matrix.sub_mul, Matrix.one_mul, dropOneProjMatrix_def, colProjMatrix_mul_eq_self hHmj,
      sub_self, Matrix.zero_mulVec]
  rw [confounderVec_eq_dropOne_add_tail j htail, hjU, zero_smul, add_zero, Matrix.mulVec_add,
    Matrix.mulVec_smul, hkill, zero_add]

end ProjectionAlgebra

/-! ### 2. Spectral-Norm Tightness of Sample Matrix Inverses -/

section SampleMatrixInverseTightness

private lemma integrable_finset_sum_real {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' has ih =>
    have h1 := hf a (Finset.mem_insert_self a s')
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : Integrable (f a + fun ω ↦ ∑ i ∈ s', f i ω) P := h1.add h2
    have heq : (f a + fun ω ↦ ∑ i ∈ s', f i ω) = fun ω ↦ ∑ i ∈ insert a s', f i ω := by
      ext ω; simp [Finset.sum_insert has]
    rwa [heq] at hsum

private lemma integral_finset_sum_real {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' has ih =>
    have h1 := hf a (Finset.mem_insert_self a s')
    have h2 : Integrable (fun ω ↦ ∑ i ∈ s', f i ω) P :=
      integrable_finset_sum_real s' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert has]
    rw [integral_add h1 h2, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Any measurable sequence of real random variables that is eventually tight in probability is
`O_P(1)`. -/
theorem isBigOInProbability_one_of_eventually {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ}
    (hf_meas : ∀ n, Measurable (f n))
    (hev : ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, 0 < M₀ ∧ ∃ N : ℕ,
      ∀ n, N ≤ n → P.real {ω | M₀ < |f n ω|} ≤ ε) :
    ProbabilityTheory.IsBigOInProbability (fun _ : ℕ ↦ P) f (fun _ ↦ 1) := by
  intro ε hε
  obtain ⟨M₀, hM₀, N, hN⟩ := hev ε hε
  have hpoint : ∀ n : ℕ, ∃ Mn : ℝ, 0 < Mn ∧ P.real {ω | Mn < |f n ω|} ≤ ε := fun n ↦ by
    let s : ℕ → Set Ω := fun K ↦ {ω | (K : ℝ) < |f n ω|}
    have hs_meas : ∀ K, NullMeasurableSet (s K) P := fun K ↦
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hf_meas n)))
        |>.nullMeasurableSet
    have hs_anti : Antitone s := fun K₁ K₂ hK ω hω ↦
      lt_of_le_of_lt (Nat.cast_le.mpr hK) (show (K₂ : ℝ) < |f n ω| from hω)
    have hs_inter : (⋂ K : ℕ, s K) = ∅ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, s,
        Set.mem_ofPred_eq, not_lt]
      obtain ⟨K, hK⟩ := exists_nat_gt |f n ω|
      exact ⟨K, hK.le⟩
    have htend_meas : Tendsto (fun K : ℕ ↦ P (s K)) atTop (𝓝 0) := by
      have h1 := tendsto_measure_iInter_atTop hs_meas hs_anti ⟨0, measure_ne_top P _⟩
      rwa [hs_inter, measure_empty] at h1
    have htend : Tendsto (fun K : ℕ ↦ P.real (s K)) atTop (𝓝 0) := by
      simpa [Measure.real, Function.comp_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_meas
    obtain ⟨K, hK⟩ := (htend.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop 1) |>.exists
    exact ⟨K, Nat.cast_pos.mpr (by omega), hK.1.le⟩
  choose M_fin hM_fin_pos hM_fin_le using hpoint
  let M : ℝ := M₀ + ∑ m ∈ Finset.range N, M_fin m
  have hsum_nonneg : 0 ≤ ∑ m ∈ Finset.range N, M_fin m :=
    Finset.sum_nonneg fun m _ ↦ (hM_fin_pos m).le
  have hM₀_le : M₀ ≤ M := le_add_of_nonneg_right hsum_nonneg
  refine ⟨M, lt_of_lt_of_le hM₀ hM₀_le, fun n ↦ ?_⟩
  simp only [abs_one, mul_one]
  by_cases hn : N ≤ n
  · refine (measureReal_mono fun ω hω ↦ ?_).trans (hN n hn)
    exact lt_of_le_of_lt hM₀_le hω
  · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_not_ge hn)
    have hMn_le : M_fin n ≤ M := by
      have hsingle := Finset.single_le_sum (fun m _ ↦ (hM_fin_pos m).le) hmem
      exact hsingle.trans (le_add_of_nonneg_left hM₀.le)
    refine (measureReal_mono fun ω hω ↦ ?_).trans (hM_fin_le n)
    exact lt_of_le_of_lt hMn_le hω

/-- Any measurable sequence of real random variables converging almost surely to a finite limit
`c` is `O_P(1)`. -/
theorem isBigOInProbability_one_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} {c : ℝ}
    (hf_meas : ∀ n, Measurable (f n))
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 c)) :
    ProbabilityTheory.IsBigOInProbability (fun _ : ℕ ↦ P) f (fun _ ↦ 1) := by
  refine isBigOInProbability_one_of_eventually hf_meas fun ε hε ↦ ?_
  have hinm : TendstoInMeasure P f atTop (fun _ ↦ c) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hf_meas n).aestronglyMeasurable) hae
  have hnorm := (tendstoInMeasure_iff_measureReal_norm.mp hinm) 1 zero_lt_one
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hnorm.eventually (gt_mem_nhds hε))
  refine ⟨|c| + 1, by positivity, N, fun n hn ↦ ?_⟩
  refine (measureReal_mono fun ω hω ↦ ?_).trans (hN n hn).le
  change 1 ≤ ‖f n ω - c‖
  rw [Real.norm_eq_abs]
  have habs : |f n ω| ≤ |f n ω - c| + |c| := by
    have := abs_add_le (f n ω - c) c
    simpa using this
  have hgt : |c| + 1 < |f n ω| := hω
  linarith

/-- Comparison principle for `O_P(1)`: if `0 ≤ X n ω ≤ Y n ω` pointwise and `Y = O_P(1)`, then
`X = O_P(1)`. -/
theorem isBigOInProbability_one_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : ℕ → Ω → ℝ}
    (hX_nonneg : ∀ n ω, 0 ≤ X n ω) (hle : ∀ n ω, X n ω ≤ Y n ω)
    (hY : ProbabilityTheory.IsBigOInProbability (fun _ : ℕ ↦ P) Y (fun _ ↦ 1)) :
    ProbabilityTheory.IsBigOInProbability (fun _ : ℕ ↦ P) X (fun _ ↦ 1) := fun ε hε ↦ by
  obtain ⟨M₀, hM₀, htail⟩ := hY ε hε
  refine ⟨M₀, hM₀, fun n ↦ (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans (htail n)⟩
  simp only [Set.mem_ofPred_eq, abs_one, mul_one] at hω ⊢
  rw [abs_of_nonneg (hX_nonneg n ω)] at hω
  exact lt_of_lt_of_le hω ((hle n ω).trans (le_abs_self _))

private lemma frobenius_norm_sq_eq_sum_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) :
    (@Norm.norm (Matrix ι κ ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm M) ^ 2 =
      ∑ u : ι, ∑ v : κ, (M u v) ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  change ‖M‖ ^ 2 = ∑ u : ι, ∑ v : κ, (M u v) ^ 2
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  exact Finset.sum_comm

private lemma l2_opNorm_sq_le_sum_sq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) : ‖M‖ ^ 2 ≤ ∑ u : ι, ∑ v : κ, (M u v) ^ 2 := by
  have hnn : 0 ≤ ‖M‖ := norm_nonneg M
  have hle : ‖M‖ ≤ @Norm.norm (Matrix ι κ ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm M := by
    open scoped Matrix.Norms.Frobenius in
    exact Matrix.l2_opNorm_le_frobeniusNorm M
  exact (pow_le_pow_left₀ hnn hle 2).trans_eq (frobenius_norm_sq_eq_sum_sq M)

private lemma continuous_l2_opNorm_on_pi {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] :
    Continuous (fun f : ι → κ → ℝ ↦ ‖Matrix.of f‖) := by
  classical
  have hsum : ∀ f : ι → κ → ℝ, Matrix.of f =
      ∑ u : ι, ∑ v : κ, f u v • Matrix.single u v (1 : ℝ) := fun f ↦ by
    ext a b
    rw [Matrix.of_apply, Matrix.sum_apply, Finset.sum_eq_single a]
    · rw [Matrix.sum_apply, Finset.sum_eq_single b]
      · simp
      · intro c _ hcb
        simp [hcb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro c _ hca
      rw [Matrix.sum_apply]
      exact Finset.sum_eq_zero fun d _ ↦ by simp [hca]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hlin : Continuous (fun f : ι → κ → ℝ ↦ Matrix.of f) := by
    simp_rw [hsum]
    refine continuous_finsetSum _ fun u _ ↦ continuous_finsetSum _ fun v _ ↦ ?_
    exact (continuous_apply_apply u v).smul continuous_const
  exact continuous_norm.comp hlin

/-- Borel measurability of the spectral norm `‖M ω‖` for an entrywise-measurable matrix-valued
function `M : Ω → Matrix ι κ ℝ`. -/
theorem measurable_l2_opNorm_comp {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] [DecidableEq κ] {M : Ω → Matrix ι κ ℝ}
    (hM : ∀ u v, Measurable fun ω ↦ M ω u v) :
    Measurable fun ω ↦ ‖M ω‖ := by
  have hpi : Measurable (fun ω ↦ fun u v ↦ M ω u v) :=
    Measurable.of_eval fun u ↦ Measurable.of_eval fun v ↦ hM u v
  exact continuous_l2_opNorm_on_pi.measurable.comp hpi

/-- Spectral-norm tightness `‖√n • (Ā_n - A)‖ = O_P(1)` for any i.i.d. rectangular matrix sequence
with finite entrywise second moments. -/
theorem isBigOInProbability_sqrt_mul_rect_matrix_sub {ι κ Ω : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (A_seq : ℕ → Ω → Matrix ι κ ℝ) (A : Matrix ι κ ℝ)
    (hindep : iIndepFun A_seq P)
    (hident : ∀ l, IdentDistrib (A_seq l) (A_seq 0) P P)
    (hmeas : ∀ l u v, Measurable fun ω ↦ A_seq l ω u v)
    (hL2 : ∀ u v, MemLp (fun ω ↦ A_seq 0 ω u v) 2 P)
    (hmean : ∀ u v, ∫ ω, A_seq 0 ω u v ∂P = A u v) :
    ProbabilityTheory.IsBigOInProbability (fun _ : ℕ ↦ P)
      (fun (n : ℕ) ω ↦ ‖√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ l ∈ Finset.range n, A_seq l ω - A)‖)
      (fun _ ↦ 1) := by
  let A_bar : ℕ → Ω → Matrix ι κ ℝ := fun n ω ↦ (n : ℝ)⁻¹ • ∑ l ∈ Finset.range n, A_seq l ω
  have hcoord_indep : ∀ u v, Pairwise fun l₁ l₂ ↦
      (fun ω ↦ A_seq l₁ ω u v) ⟂ᵢ[P] (fun ω ↦ A_seq l₂ ω u v) := fun u v l₁ l₂ hne ↦ by
    have hev : Measurable fun M : Matrix ι κ ℝ ↦ M u v := Matrix.measurable_apply
    exact (hindep.indepFun hne).comp hev hev
  have hcoord_ident : ∀ l u v,
      IdentDistrib (fun ω ↦ A_seq l ω u v) (fun ω ↦ A_seq 0 ω u v) P P := fun l u v ↦
    (hident l).comp Matrix.measurable_apply
  have hcoord_L2 : ∀ l u v, MemLp (fun ω ↦ A_seq l ω u v) 2 P := fun l u v ↦
    (hcoord_ident l u v).symm.memLp_snd (hL2 u v)
  have hcoord_mean : ∀ l u v, ∫ ω, A_seq l ω u v ∂P = A u v := fun l u v ↦ by
    rw [(hcoord_ident l u v).integral_eq, hmean u v]
  have hcoord_var : ∀ l u v,
      Var[fun ω ↦ A_seq l ω u v; P] = Var[fun ω ↦ A_seq 0 ω u v; P] := fun l u v ↦
    (hcoord_ident l u v).variance_eq
  let Z : ℕ → ι → κ → Ω → ℝ := fun n u v ω ↦ √(n : ℝ) * (A_bar n ω u v - A u v)
  have hZ_L2 : ∀ n u v, MemLp (Z n u v) 2 P := fun n u v ↦ by
    have hsum : MemLp (fun ω ↦ ∑ l ∈ Finset.range n, A_seq l ω u v) 2 P := by
      simpa using memLp_finsetSum (Finset.range n) fun l _ ↦ hcoord_L2 l u v
    have hbar : MemLp (fun ω ↦ A_bar n ω u v) 2 P := by
      have h1 : MemLp (fun ω ↦ (n : ℝ)⁻¹ * ∑ l ∈ Finset.range n, A_seq l ω u v) 2 P :=
        hsum.const_mul (n : ℝ)⁻¹
      have heq : (fun ω ↦ (n : ℝ)⁻¹ * ∑ l ∈ Finset.range n, A_seq l ω u v) =
          fun ω ↦ A_bar n ω u v := by
        ext ω; simp [A_bar, Matrix.sum_apply]
      rwa [heq] at h1
    exact (hbar.sub (memLp_const (A u v))).const_mul √(n : ℝ)
  have hZ_int_sq : ∀ n u v, Integrable (fun ω ↦ (Z n u v ω) ^ 2) P := fun n u v ↦
    (hZ_L2 n u v).integrable_sq
  have hZ_sq_le : ∀ n u v,
      ∫ ω, (Z n u v ω) ^ 2 ∂P ≤ Var[fun ω ↦ A_seq 0 ω u v; P] := fun n u v ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Z]
    · have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
      let Y : ℕ → Ω → ℝ := fun l ω ↦ A_seq l ω u v - A u v
      have hY_L2 : ∀ l, MemLp (Y l) 2 P := fun l ↦
        (hcoord_L2 l u v).sub (memLp_const (A u v))
      have hY_indep : Set.Pairwise ↑(Finset.range n) fun l₁ l₂ ↦ Y l₁ ⟂ᵢ[P] Y l₂ :=
        fun l₁ _ l₂ _ hne ↦
          (hcoord_indep u v hne).comp (measurable_id.sub_const _) (measurable_id.sub_const _)
      have hY_mean0 : ∀ l, ∫ ω, Y l ω ∂P = 0 := fun l ↦ by
        rw [integral_sub ((hcoord_L2 l u v).integrable one_le_two) (integrable_const _),
          hcoord_mean l u v, integral_const, probReal_univ, one_smul, sub_self]
      have hsum_mean0 : ∫ ω, (∑ l ∈ Finset.range n, Y l ω) ∂P = 0 := by
        rw [integral_finset_sum_real _ _ fun l _ ↦ (hY_L2 l).integrable one_le_two]
        exact Finset.sum_eq_zero fun l _ ↦ hY_mean0 l
      have hZ_eq : ∀ ω, Z n u v ω = (√(n : ℝ))⁻¹ * ∑ l ∈ Finset.range n, Y l ω := fun ω ↦ by
        have hsub : A_bar n ω u v - A u v = (n : ℝ)⁻¹ * ∑ l ∈ Finset.range n, Y l ω := by
          simp only [A_bar, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Y,
            Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hn0]
        dsimp only [Z]
        rw [hsub, ← mul_assoc]
        congr 1
        have hsqn : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hnpos.le
        have hsq_ne : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hnpos
        field_simp [hn0, hsq_ne]
        linarith
      have hvar_sum : Var[∑ l ∈ Finset.range n, Y l; P] =
          (n : ℝ) * Var[fun ω ↦ A_seq 0 ω u v; P] := by
        rw [IndepFun.variance_sum (fun l _ ↦ hY_L2 l) hY_indep]
        have hterm : ∀ l, Var[Y l; P] = Var[fun ω ↦ A_seq 0 ω u v; P] := fun l ↦ by
          rw [variance_sub_const (hcoord_L2 l u v).aestronglyMeasurable, hcoord_var l u v]
        simp [hterm]
      have hsum_aem : AEMeasurable (fun ω ↦ ∑ l ∈ Finset.range n, Y l ω) P :=
        Finset.aemeasurable_fun_sum _ fun l _ ↦ (hY_L2 l).aemeasurable
      have hvar_eq_int : Var[∑ l ∈ Finset.range n, Y l; P] =
          ∫ ω, (∑ l ∈ Finset.range n, Y l ω) ^ 2 ∂P := by
        have hv := variance_of_integral_eq_zero hsum_aem hsum_mean0
        convert hv using 1
        exact variance_congr (ae_of_all _ fun ω ↦ by simp)
      calc
        ∫ ω, (Z n u v ω) ^ 2 ∂P
          = ((√(n : ℝ))⁻¹) ^ 2 * ∫ ω, (∑ l ∈ Finset.range n, Y l ω) ^ 2 ∂P := by
            simp_rw [hZ_eq, mul_pow]
            exact integral_const_mul _ _
        _ = (n : ℝ)⁻¹ * ((n : ℝ) * Var[fun ω ↦ A_seq 0 ω u v; P]) := by
            rw [inv_pow, Real.sq_sqrt hnpos.le, ← hvar_eq_int, hvar_sum]
        _ ≤ Var[fun ω ↦ A_seq 0 ω u v; P] := by
            rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
  let X_norm : ℕ → Ω → ℝ := fun n ω ↦ ‖√(n : ℝ) • (A_bar n ω - A)‖
  let F_sum : ℕ → Ω → ℝ := fun n ω ↦ ∑ u : ι, ∑ v : κ, (Z n u v ω) ^ 2
  have hX_meas : ∀ n, Measurable (X_norm n) := fun n ↦
    measurable_l2_opNorm_comp fun u v ↦ by
      simp only [A_bar, Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply, smul_eq_mul]
      exact measurable_const.mul
        ((measurable_const.mul (Finset.measurable_sum _ fun l _ ↦ hmeas l u v)).sub
          measurable_const)
  have hF_int : ∀ n, Integrable (F_sum n) P := fun n ↦
    integrable_finset_sum_real _ fun u _ ↦
      integrable_finset_sum_real _ fun v _ ↦ hZ_int_sq n u v
  have hX_le_F : ∀ n ω, (X_norm n ω) ^ 2 ≤ F_sum n ω := fun n ω ↦
    l2_opNorm_sq_le_sum_sq (√(n : ℝ) • (A_bar n ω - A))
  have hX_int : ∀ n, Integrable (fun ω ↦ (X_norm n ω) ^ 2) P := fun n ↦
    (hF_int n).mono' ((hX_meas n).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hX_le_F n ω)
  let C_var : ℝ := ∑ u : ι, ∑ v : κ, Var[fun ω ↦ A_seq 0 ω u v; P]
  have hX_bound : ∀ n, ∫ ω, (X_norm n ω) ^ 2 ∂P ≤ C_var * (1 : ℝ) ^ 2 := fun n ↦ by
    calc
      ∫ ω, (X_norm n ω) ^ 2 ∂P
        ≤ ∫ ω, F_sum n ω ∂P :=
          integral_mono (hX_int n) (hF_int n) (hX_le_F n)
      _ = ∑ u : ι, ∑ v : κ, ∫ ω, (Z n u v ω) ^ 2 ∂P := by
          simp only [F_sum]
          rw [integral_finset_sum_real _ _ fun u _ ↦
            integrable_finset_sum_real _ fun v _ ↦ hZ_int_sq n u v]
          exact Finset.sum_congr rfl fun u _ ↦
            integral_finset_sum_real _ _ fun v _ ↦ hZ_int_sq n u v
      _ ≤ C_var * (1 : ℝ) ^ 2 := by
          rw [one_pow, mul_one]
          exact Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hZ_sq_le n u v
  exact ProbabilityTheory.isBigOInProbability_of_second_moment_le hX_int hX_bound

/-- Spectral-norm tightness `‖√n • (Ā_n - A)‖ = O_P(1)` for an i.i.d. square matrix sequence with
finite entrywise second moments. -/
theorem isBigOInProbability_sqrt_mul_matrix_sub {κ Ω : Type*}
    [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (A_seq : ℕ → Ω → Matrix κ κ ℝ) (A : Matrix κ κ ℝ)
    (hindep : iIndepFun A_seq P)
    (hident : ∀ l, IdentDistrib (A_seq l) (A_seq 0) P P)
    (hmeas : ∀ l u v, Measurable fun ω ↦ A_seq l ω u v)
    (hL2 : ∀ u v, MemLp (fun ω ↦ A_seq 0 ω u v) 2 P)
    (hmean : ∀ u v, ∫ ω, A_seq 0 ω u v ∂P = A u v) :
    ProbabilityTheory.IsBigOInProbability (fun _ : ℕ ↦ P)
      (fun (n : ℕ) ω ↦ ‖√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ l ∈ Finset.range n, A_seq l ω - A)‖)
      (fun _ ↦ 1) :=
  isBigOInProbability_sqrt_mul_rect_matrix_sub P A_seq A hindep hident hmeas hL2 hmean

private lemma hasSummableGeomSeries_matrix_l2 {κ : Type*} [Fintype κ] [DecidableEq κ] :
    HasSummableGeomSeries (Matrix κ κ ℝ) := by
  have _ : CompleteSpace (Matrix κ κ ℝ) := FiniteDimensional.completeSpace ℝ (Matrix κ κ ℝ)
  infer_instance

/-- Borel measurability of the determinant `ω ↦ (M ω).det` for an entrywise-measurable square
matrix-valued function `M : Ω → Matrix κ κ ℝ`. -/
theorem measurable_det_comp {Ω κ : Type*} [MeasurableSpace Ω]
    [Fintype κ] [DecidableEq κ] {M : Ω → Matrix κ κ ℝ}
    (hM : ∀ a b, Measurable fun ω ↦ M ω a b) :
    Measurable fun ω ↦ (M ω).det := by
  have hformula : ∀ ω, (M ω).det =
      ∑ σ : Equiv.Perm κ, (Equiv.Perm.sign σ : ℝ) * ∏ i : κ, M ω (σ i) i := fun ω ↦ by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  simp_rw [hformula]
  refine Finset.measurable_sum _ fun σ _ ↦ measurable_const.mul ?_
  exact Finset.measurable_prod _ fun i _ ↦ hM (σ i) i

/-- Borel measurability of every entry `(M ω)⁻¹ u v` of the nonsingular inverse for an
entrywise-measurable square matrix-valued function `M : Ω → Matrix κ κ ℝ`. -/
theorem measurable_nonsing_inv_comp {Ω κ : Type*} [MeasurableSpace Ω]
    [Fintype κ] [DecidableEq κ] {M : Ω → Matrix κ κ ℝ}
    (hM : ∀ u v, Measurable fun ω ↦ M ω u v) (u v : κ) :
    Measurable fun ω ↦ (M ω)⁻¹ u v := by
  have hdet_meas : Measurable fun ω ↦ (M ω).det := measurable_det_comp hM
  have hadj_meas : Measurable fun ω ↦ (M ω).adjugate u v := by
    have hadj : ∀ ω, (M ω).adjugate u v = ((M ω).updateRow v (Pi.single u 1)).det :=
      fun ω ↦ Matrix.adjugate_apply (M ω) u v
    simp_rw [hadj]
    refine measurable_det_comp fun a b ↦ ?_
    by_cases hav : a = v
    · subst hav
      simp only [Matrix.updateRow_self]
      exact measurable_const
    · simpa only [Matrix.updateRow_ne hav] using hM a b
  have hinv_meas : Measurable (Ring.inverse : ℝ → ℝ) := by
    have heq : (Ring.inverse : ℝ → ℝ) = Inv.inv := by
      ext x; exact Ring.inverse_eq_inv x
    rw [heq]
    exact measurable_inv
  have hformula : ∀ ω, (M ω)⁻¹ u v = (M ω).det⁻¹ʳ * (M ω).adjugate u v := fun ω ↦ by
    simp [Matrix.inv_def]
  simp_rw [hformula]
  exact (hinv_meas.comp hdet_meas).mul hadj_meas

/-- Spectral-norm tightness `‖√n • (Ā_n⁻¹ - A⁻¹)‖ = O_P(1)` of the nonsingular sample-mean matrix
inverse around an invertible expectation matrix `A`. -/
theorem isBigOInProbability_sqrt_mul_matrix_inv_sub {κ Ω : Type*}
    [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (A_seq : ℕ → Ω → Matrix κ κ ℝ) (A : Matrix κ κ ℝ)
    (hindep : iIndepFun A_seq P)
    (hident : ∀ l, IdentDistrib (A_seq l) (A_seq 0) P P)
    (hmeas : ∀ l u v, Measurable fun ω ↦ A_seq l ω u v)
    (hL2 : ∀ u v, MemLp (fun ω ↦ A_seq 0 ω u v) 2 P)
    (hmean : ∀ u v, ∫ ω, A_seq 0 ω u v ∂P = A u v)
    (hA : IsUnit A) :
    ProbabilityTheory.IsBigOInProbability (fun _ : ℕ ↦ P)
      (fun (n : ℕ) ω ↦ ‖√(n : ℝ) • (((n : ℝ)⁻¹ • ∑ l ∈ Finset.range n, A_seq l ω)⁻¹ - A⁻¹)‖)
      (fun _ ↦ 1) := by
  have _ : HasSummableGeomSeries (Matrix κ κ ℝ) := hasSummableGeomSeries_matrix_l2
  let A_bar : ℕ → Ω → Matrix κ κ ℝ := fun n ω ↦ (n : ℝ)⁻¹ • ∑ l ∈ Finset.range n, A_seq l ω
  have hsub_bigO : ProbabilityTheory.IsBigOInProbability (fun _ : ℕ ↦ P)
      (fun (n : ℕ) ω ↦ ‖√(n : ℝ) • (A_bar n ω - A)‖) (fun _ ↦ 1) :=
    isBigOInProbability_sqrt_mul_matrix_sub P A_seq A hindep hident hmeas hL2 hmean
  have hbigO_inv := NormedRing.inverse_add_norm_diff_first_order hA.unit
  rw [Asymptotics.isBigO_iff] at hbigO_inv
  obtain ⟨C₀, hbigO_ev⟩ := hbigO_inv
  rw [Metric.eventually_nhds_iff] at hbigO_ev
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := hbigO_ev
  let C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  have hlip : ∀ Δ : Matrix κ κ ℝ, ‖Δ‖ < δ → ‖(A + Δ)⁻¹ - A⁻¹‖ ≤ C * ‖Δ‖ := fun Δ hΔ ↦ by
    have hdist : dist Δ 0 < δ := by simpa [dist_zero_right] using hΔ
    have hraw := hδ_bound hdist
    have h1 : (hA.unit : Matrix κ κ ℝ) + Δ = A + Δ := by simp [IsUnit.unit_spec]
    have h2 : (↑hA.unit⁻¹ : Matrix κ κ ℝ) = A⁻¹ := by
      rw [Matrix.nonsing_inv_eq_ringInverse, ← Ring.inverse_unit hA.unit, IsUnit.unit_spec]
    rw [h1, h2, ← Matrix.nonsing_inv_eq_ringInverse, norm_norm] at hraw
    exact hraw.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (norm_nonneg Δ))
  have hf_meas : ∀ n : ℕ, Measurable fun ω ↦ ‖√(n : ℝ) • ((A_bar n ω)⁻¹ - A⁻¹)‖ := fun n ↦ by
    refine measurable_l2_opNorm_comp fun u v ↦ ?_
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have hAbar_meas : ∀ a b, Measurable fun ω ↦ A_bar n ω a b := fun a b ↦ by
      simp only [A_bar, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      exact measurable_const.mul (Finset.measurable_sum _ fun l _ ↦ hmeas l a b)
    exact measurable_const.mul
      ((measurable_nonsing_inv_comp hAbar_meas u v).sub measurable_const)
  refine isBigOInProbability_one_of_eventually hf_meas fun ε hε ↦ ?_
  obtain ⟨M₁, hM₁_pos, hM₁_tail⟩ := hsub_bigO ε hε
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((M₁ / δ) ^ 2 + 1)
  refine ⟨C * M₁, mul_pos hC_pos hM₁_pos, N, fun n hn ↦ ?_⟩
  have hN_pos : (0 : ℝ) < n := by
    have h1 : (0 : ℝ) < (M₁ / δ) ^ 2 + 1 := by positivity
    exact h1.trans (hN_gt.trans_le (Nat.cast_le.mpr hn))
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hM₁_div_lt : M₁ / √(n : ℝ) < δ := by
    rw [div_lt_iff₀ hsqrt_pos]
    have hsq_lt : (M₁ / δ) ^ 2 < (n : ℝ) := by
      have : (M₁ / δ) ^ 2 + 1 < (n : ℝ) := hN_gt.trans_le (Nat.cast_le.mpr hn)
      linarith
    have hlt_sqrt : M₁ / δ < √(n : ℝ) := by
      rw [← Real.sqrt_sq (div_pos hM₁_pos hδ_pos).le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    have hmul := (div_lt_iff₀ hδ_pos).mp hlt_sqrt
    linarith
  refine (measureReal_mono fun ω hω ↦ ?_).trans (hM₁_tail n)
  simp only [Set.mem_ofPred_eq, abs_one, mul_one, abs_norm] at hω ⊢
  by_contra hle
  push Not at hle
  let Δ : Matrix κ κ ℝ := A_bar n ω - A
  have hΔ_norm : ‖Δ‖ ≤ M₁ / √(n : ℝ) := by
    rw [le_div_iff₀ hsqrt_pos, mul_comm]
    have hsmul : ‖√(n : ℝ) • Δ‖ = √(n : ℝ) * ‖Δ‖ := by
      rw [norm_smul, Real.norm_of_nonneg hsqrt_pos.le]
    rwa [← hsmul]
  have hΔ_lt : ‖Δ‖ < δ := hΔ_norm.trans_lt hM₁_div_lt
  have hAbar_eq : A_bar n ω = A + Δ := by simp [Δ]
  have hbound : ‖√(n : ℝ) • ((A_bar n ω)⁻¹ - A⁻¹)‖ ≤ C * M₁ := by
    rw [norm_smul, Real.norm_of_nonneg hsqrt_pos.le, hAbar_eq]
    calc
      √(n : ℝ) * ‖(A + Δ)⁻¹ - A⁻¹‖
        ≤ √(n : ℝ) * (C * ‖Δ‖) :=
          mul_le_mul_of_nonneg_left (hlip Δ hΔ_lt) hsqrt_pos.le
      _ = C * (√(n : ℝ) * ‖Δ‖) := by ring
      _ ≤ C * M₁ := by
          refine mul_le_mul_of_nonneg_left ?_ hC_pos.le
          have hsmul : √(n : ℝ) * ‖Δ‖ = ‖√(n : ℝ) • Δ‖ := by
            rw [norm_smul, Real.norm_of_nonneg hsqrt_pos.le]
          rw [hsmul]
          exact hle
  linarith

end SampleMatrixInverseTightness

end Papers.arxiv_2510_22464
