module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Ehrhardt, Michael Günther, Daniel
   Ševčovič, "Structure-Preserving Coupling and Decoupling of Port-Hamiltonian Systems",
   arXiv:2511.20150v1, https://arxiv.org/abs/2511.20150. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20150.Coupling

/-!
# Structure-Preserving Decoupling of Port-Hamiltonian ODE Systems (Section 4)

Formalizes Section 4 (`\label{section-decoupling1}`) of Ehrhardt, Günther, and Ševčovič,
"Structure-Preserving Coupling and Decoupling of Port-Hamiltonian Systems" (`arXiv:2511.20150v1`),
under standard Lean axioms.

## Main declarations

- **Coordinate transformation (`\eqref{ode.trafo}`)**: `Papers.«arxiv-2511.20150».trafoE`,
  `Papers.«arxiv-2511.20150».trafoJ`, `Papers.«arxiv-2511.20150».trafoR`,
  `Papers.«arxiv-2511.20150».trafoB`, `Papers.«arxiv-2511.20150».trafoZ`,
  `Papers.«arxiv-2511.20150».trafo_grad_chain_rule`,
  `Papers.«arxiv-2511.20150».trafoSystem_isSpecialPHSystem`,
  `Papers.«arxiv-2511.20150».trafoTrajectory_iff`,
  `Papers.«arxiv-2511.20150».trafoTrajectory_iff_comp`.
- **Block splitting (`diagBlocks`, `offDiagBlocks`)**: `Papers.«arxiv-2511.20150».diagBlocks`,
  `Papers.«arxiv-2511.20150».offDiagBlocks`,
  `Papers.«arxiv-2511.20150».diagBlocks_add_offDiagBlocks`,
  `Papers.«arxiv-2511.20150».diagBlocks_transpose_eq_neg`,
  `Papers.«arxiv-2511.20150».diagBlocks_posSemidef`,
  `Papers.«arxiv-2511.20150».submatrix_diag_transpose_eq_neg`,
  `Papers.«arxiv-2511.20150».submatrix_diag_posSemidef`.
- **Decoupled subsystem trajectories (`\eqref{decoupled}`, `\eqref{decoupled.case3}`)**:
  `Papers.«arxiv-2511.20150».IsDecoupledTrajectoryOn`,
  `Papers.«arxiv-2511.20150».isDecoupledTrajectoryOn_iff_coupled`,
  `Papers.«arxiv-2511.20150».decoupled_subsystem_isSpecialPHSystem`,
  `Papers.«arxiv-2511.20150».decouple_case1_coupling_skewSymm`,
  `Papers.«arxiv-2511.20150».decouple_case1_trajectory_iff`,
  `Papers.«arxiv-2511.20150».decouple_case1_coupled_isSpecialPHSystem`,
  `Papers.«arxiv-2511.20150».decouple_case2_trajectory_iff`,
  `Papers.«arxiv-2511.20150».decouple_case2_not_skewSymm`,
  `Papers.«arxiv-2511.20150».decouple_case2_equivDae`,
  `Papers.«arxiv-2511.20150».decouple_case3_trajectory_iff`,
  `Papers.«arxiv-2511.20150».decouple_case3_implication_repaired`,
  `Papers.«arxiv-2511.20150».decouple_case3_canonical_choice`,
  `Papers.«arxiv-2511.20150».decouple_case3_skewSymm_remark`.
- **Case 3 literal statement counterexamples (`arXiv_preprint.tex:431-445`)**:
  `Papers.«arxiv-2511.20150».decouple_case3_literal_symmC_erratum`,
  `Papers.«arxiv-2511.20150».decouple_case3_literal_swapped_erratum`.

## Source correspondence

From `arXiv_preprint.tex` (Section `\label{section-decoupling1}`):
- `\eqref{ode.trafo}` (lines 316–336): `trafoE`, `trafoJ`, `trafoR`, `trafoB`, `trafoZ`,
  `trafo_grad_chain_rule`, `trafoSystem_isSpecialPHSystem`, `trafoTrajectory_iff`,
  `trafoTrajectory_iff_comp`.
- Block decomposition (lines 338–358): `diagBlocks`, `offDiagBlocks`,
  `diagBlocks_add_offDiagBlocks`, `submatrix_diag_transpose_eq_neg`, `submatrix_diag_posSemidef`.
- Case 1 (`\eqref{decoupled}`, lines 361–393): `decouple_case1_coupling_skewSymm`,
  `decouple_case1_trajectory_iff`, `decouple_case1_coupled_isSpecialPHSystem`.
- Case 2 (lines 396–399): `decouple_case2_trajectory_iff`, `decouple_case2_not_skewSymm`,
  `decouple_case2_equivDae`.
- Case 3 (`\eqref{decoupled.case3}`, lines 401–452): `decouple_case3_trajectory_iff`,
  `decouple_case3_implication_repaired`, `decouple_case3_canonical_choice`,
  `decouple_case3_literal_symmC_erratum`, `decouple_case3_literal_swapped_erratum`.
- Two Remarks (lines 453–470): `decouple_case3_skewSymm_remark`,
  `decoupled_subsystem_isSpecialPHSystem`.

## Formalization notes

- At `arXiv_preprint.tex:431-436`, the lower-triangular blocks of `\hat{C}` are written with `+`
  (`\hat{C}_{ij}^\top`), forcing `\hat{C}` symmetric and failing when `J_{ij} ≠ 0`
  (`decouple_case3_literal_symmC_erratum`); the general lower block is `\hat{C}_{ji}` (and
  `-\hat{C}_{ij}^\top` when `\tilde{R}_{ij} = 0`, matching lines 454–462).
- At `arXiv_preprint.tex:442-444`, the Case 3 implication swaps `\hat{C}^{\rm symm}` and
  `\hat{C}^{\rm skew-symm}` (`decouple_case3_literal_swapped_erratum`); the repaired identities are
  `\tilde{J}_{ij} = -\hat{B}_i (\skewPart \hat{C})_{ij} \hat{B}_j^\top` and
  `\tilde{R}_{ij} = \hat{B}_i (\symPart \hat{C})_{ij} \hat{B}_j^\top`
  (`decouple_case3_implication_repaired`).
- Minor notation normalizations at lines 341 (`\tilde{R}^{\rm diag}`), 349 (`;=` and `J,R` without
  tildes), 357 (`w_i` in `\tilde{E}_{11}(w_i)`), 385/389 (`k` for `s`), 392 (`\tilde{H}_{w_i}`),
  and 451 (`R_{ij}` for `\tilde{R}_{ij}`). See `Papers/arxiv-2511.20150/README.md`.
-/

public section

namespace Papers.arxiv_2511_20150

open Matrix
open scoped Matrix

/-! ### 1. Diffeomorphic coordinate transformation (`\eqref{ode.trafo}`) -/

section CoordinateTransform

variable {n m mBar : Type*} [Fintype n]

/-- Transformed flow matrix `E_tilde(w) = (DFInv w)ᵀ * E(Finv w) * (DFInv w)`. -/
def trafoE (Finv : (m → ℝ) → (n → ℝ)) (DFInv : (m → ℝ) → Matrix n m ℝ)
    (E : (n → ℝ) → Matrix n n ℝ) (w : m → ℝ) : Matrix m m ℝ :=
  (DFInv w)ᵀ * E (Finv w) * DFInv w

/-- Definitional expansion of `trafoE`. -/
theorem trafoE_def (Finv : (m → ℝ) → (n → ℝ)) (DFInv : (m → ℝ) → Matrix n m ℝ)
    (E : (n → ℝ) → Matrix n n ℝ) (w : m → ℝ) :
    trafoE Finv DFInv E w = (DFInv w)ᵀ * E (Finv w) * DFInv w := by rfl

/-- Transformed structure matrix `J_tilde(w) = (DFInv w)ᵀ * J(Finv w) * (DFInv w)`. -/
def trafoJ (Finv : (m → ℝ) → (n → ℝ)) (DFInv : (m → ℝ) → Matrix n m ℝ)
    (J : (n → ℝ) → Matrix n n ℝ) (w : m → ℝ) : Matrix m m ℝ :=
  (DFInv w)ᵀ * J (Finv w) * DFInv w

/-- Definitional expansion of `trafoJ`. -/
theorem trafoJ_def (Finv : (m → ℝ) → (n → ℝ)) (DFInv : (m → ℝ) → Matrix n m ℝ)
    (J : (n → ℝ) → Matrix n n ℝ) (w : m → ℝ) :
    trafoJ Finv DFInv J w = (DFInv w)ᵀ * J (Finv w) * DFInv w := by rfl

/-- Transformed dissipation matrix `R_tilde(w) = (DFInv w)ᵀ * R(Finv w) * (DFInv w)`. -/
def trafoR (Finv : (m → ℝ) → (n → ℝ)) (DFInv : (m → ℝ) → Matrix n m ℝ)
    (R : (n → ℝ) → Matrix n n ℝ) (w : m → ℝ) : Matrix m m ℝ :=
  (DFInv w)ᵀ * R (Finv w) * DFInv w

/-- Definitional expansion of `trafoR`. -/
theorem trafoR_def (Finv : (m → ℝ) → (n → ℝ)) (DFInv : (m → ℝ) → Matrix n m ℝ)
    (R : (n → ℝ) → Matrix n n ℝ) (w : m → ℝ) :
    trafoR Finv DFInv R w = (DFInv w)ᵀ * R (Finv w) * DFInv w := by rfl

/-- Transformed port matrix `B_tilde(w) = (DFInv w)ᵀ * B(Finv w)`. -/
def trafoB (Finv : (m → ℝ) → (n → ℝ)) (DFInv : (m → ℝ) → Matrix n m ℝ)
    (B : (n → ℝ) → Matrix n mBar ℝ) (w : m → ℝ) : Matrix m mBar ℝ :=
  (DFInv w)ᵀ * B (Finv w)

/-- Definitional expansion of `trafoB`. -/
theorem trafoB_def (Finv : (m → ℝ) → (n → ℝ)) (DFInv : (m → ℝ) → Matrix n m ℝ)
    (B : (n → ℝ) → Matrix n mBar ℝ) (w : m → ℝ) :
    trafoB Finv DFInv B w = (DFInv w)ᵀ * B (Finv w) := by rfl

/-- Transformed effort vector `z_tilde(w) = DF(Finv w) *ᵥ z(Finv w)`. -/
def trafoZ (Finv : (m → ℝ) → (n → ℝ)) (DF : (n → ℝ) → Matrix m n ℝ)
    (z : (n → ℝ) → (n → ℝ)) (w : m → ℝ) : m → ℝ :=
  DF (Finv w) *ᵥ z (Finv w)

/-- Definitional expansion of `trafoZ`. -/
theorem trafoZ_def (Finv : (m → ℝ) → (n → ℝ)) (DF : (n → ℝ) → Matrix m n ℝ)
    (z : (n → ℝ) → (n → ℝ)) (w : m → ℝ) :
    trafoZ Finv DF z w = DF (Finv w) *ᵥ z (Finv w) := by rfl

/-- Chain rule for the Hamiltonian gradient under `w = F(x)`: if `HasFDerivAt F (mulVecCLM DFx) x`
and `HasFDerivAt HTilde (dotProductCLM (gradHTilde (F x))) (F x)`, then `HTilde ∘ F` has Fréchet
derivative `dotProductCLM (DFxᵀ *ᵥ gradHTilde (F x))` at `x`. -/
theorem trafo_grad_chain_rule [Fintype m]
    {F : (n → ℝ) → (m → ℝ)} {DFx : Matrix m n ℝ}
    {HTilde : (m → ℝ) → ℝ} {gradHTilde : (m → ℝ) → (m → ℝ)} {x : n → ℝ}
    (hF : HasFDerivAt F (Dynamics.mulVecCLM DFx) x)
    (hHT : HasFDerivAt HTilde (Dynamics.dotProductCLM (gradHTilde (F x))) (F x)) :
    HasFDerivAt (fun y ↦ HTilde (F y))
      (Dynamics.dotProductCLM (DFxᵀ *ᵥ gradHTilde (F x))) x := by
  refine (hHT.comp x hF).congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.comp_apply, Dynamics.dotProductCLM_apply,
    Dynamics.mulVecCLM_apply, dotProduct_mulVec, mulVec_transpose]

/-- Structure preservation under differentiable state transformation `\eqref{ode.trafo}`:
if `(X, E, J, R, H, z, gradH)` is a special pHODE system and `Finv : W → X` has Jacobian `DFInv`
inverting `DF (Finv w)`, then `(W, trafoE, trafoJ, trafoR, HTilde, trafoZ, gradHTilde)` is a
special pHODE system on `W`. -/
theorem trafoSystem_isSpecialPHSystem [Fintype m] [DecidableEq n] [DecidableEq m]
    {X : Set (n → ℝ)} {W : Set (m → ℝ)}
    {E J R : (n → ℝ) → Matrix n n ℝ}
    {H : (n → ℝ) → ℝ} {z gradH : (n → ℝ) → (n → ℝ)}
    {Finv : (m → ℝ) → (n → ℝ)}
    {DF : (n → ℝ) → Matrix m n ℝ} {DFInv : (m → ℝ) → Matrix n m ℝ}
    {HTilde : (m → ℝ) → ℝ} {gradHTilde : (m → ℝ) → (m → ℝ)}
    (hSys : IsSpecialPHSystem X E J R H z gradH)
    (hMap : ∀ w ∈ W, Finv w ∈ X)
    (hJacL : ∀ w ∈ W, DF (Finv w) * DFInv w = 1)
    (hJacR : ∀ w ∈ W, DFInv w * DF (Finv w) = 1)
    (hGradLink : ∀ w ∈ W, gradH (Finv w) = (DF (Finv w))ᵀ *ᵥ gradHTilde w)
    (hHTilde : ∀ w ∈ W, HasFDerivAt HTilde (Dynamics.dotProductCLM (gradHTilde w)) w) :
    IsSpecialPHSystem W
      (trafoE Finv DFInv E) (trafoJ Finv DFInv J) (trafoR Finv DFInv R)
      HTilde (trafoZ Finv DF z) gradHTilde := by
  have hSys' := isSpecialPHSystem_iff.mp hSys
  refine isSpecialPHSystem_iff.mpr ⟨fun w hw ↦ ?_, fun w hw ↦ ?_, hHTilde, fun w hw ↦ ?_⟩
  · rw [trafoJ_def]
    exact Dynamics.congruence_skewSymm (hSys'.1 _ (hMap w hw)) (DFInv w)
  · rw [trafoR_def]
    exact Dynamics.congruence_posSemidef (hSys'.2.1 _ (hMap w hw)) (DFInv w)
  · rw [trafoE_def, trafoZ_def, transpose_mul, transpose_mul, transpose_transpose]
    have h1 : DFInv w *ᵥ (DF (Finv w) *ᵥ z (Finv w)) = z (Finv w) := by
      rw [mulVec_mulVec, hJacR w hw, one_mulVec]
    have h2 : (DFInv w)ᵀ *ᵥ ((DF (Finv w))ᵀ *ᵥ gradHTilde w) = gradHTilde w := by
      rw [mulVec_mulVec, ← transpose_mul, hJacL w hw, transpose_one, one_mulVec]
    rw [← mulVec_mulVec, ← mulVec_mulVec, h1, hSys'.2.2.2 _ (hMap w hw), hGradLink w hw, h2]

/-- Trajectory equivalence under coordinate transformation `\eqref{ode.trafo}` on an open time
interval `I`: `x` solves the original special pHODE iff `w` solves the transformed special pHODE.
-/
theorem trafoTrajectory_iff [Fintype m] [Fintype mBar] [DecidableEq n]
    {I : Set ℝ} (hI : IsOpen I)
    {X : Set (n → ℝ)} {W : Set (m → ℝ)}
    {E J R : (n → ℝ) → Matrix n n ℝ}
    {B : (n → ℝ) → Matrix n mBar ℝ}
    {z : (n → ℝ) → (n → ℝ)}
    {F : (n → ℝ) → (m → ℝ)} {Finv : (m → ℝ) → (n → ℝ)}
    {DF : (n → ℝ) → Matrix m n ℝ} {DFInv : (m → ℝ) → Matrix n m ℝ}
    (hF_map : ∀ x ∈ X, F x ∈ W ∧ Finv (F x) = x)
    (hFinv_map : ∀ w ∈ W, Finv w ∈ X ∧ F (Finv w) = w)
    (hF_deriv : ∀ x ∈ X, HasFDerivAt F (Dynamics.mulVecCLM (DF x)) x)
    (hFinv_deriv : ∀ w ∈ W, HasFDerivAt Finv (Dynamics.mulVecCLM (DFInv w)) w)
    (hJacR : ∀ w ∈ W, DFInv w * DF (Finv w) = 1)
    {x : ℝ → n → ℝ} {w : ℝ → m → ℝ} {u y : ℝ → mBar → ℝ}
    (hRel : ∀ t ∈ I, (x t ∈ X ∨ w t ∈ W) → w t = F (x t) ∧ x t = Finv (w t)) :
    IsSpecialPHTrajectoryOn I X E J R B z x u y ↔
      IsSpecialPHTrajectoryOn I W
        (trafoE Finv DFInv E) (trafoJ Finv DFInv J) (trafoR Finv DFInv R)
        (trafoB Finv DFInv B) (trafoZ Finv DF z) w u y := by
  constructor
  · intro hTraj
    obtain ⟨hxX, hxDiff, hxOde, hxOut⟩ := isSpecialPHTrajectoryOn_iff.mp hTraj
    have hwW : ∀ t ∈ I, w t ∈ W := fun t ht ↦ by
      rw [(hRel t ht (Or.inl (hxX t ht))).1]
      exact (hF_map _ (hxX t ht)).1
    have hDerivW : ∀ t ∈ I, HasDerivAt w (DF (x t) *ᵥ deriv x t) t := fun t ht ↦ by
      have hdF : HasDerivAt (fun τ ↦ F (x τ)) (DF (x t) *ᵥ deriv x t) t := by
        simpa only [Function.comp_def, Dynamics.mulVecCLM_apply] using
          (hF_deriv (x t) (hxX t ht)).comp_hasDerivAt t (hxDiff t ht).hasDerivAt
      have hev : (fun τ ↦ F (x τ)) =ᶠ[nhds t] w := by
        filter_upwards [hI.mem_nhds ht] with τ hτ
        exact (hRel τ hτ (Or.inl (hxX τ hτ))).1.symm
      exact hdF.congr_of_eventuallyEq hev.symm
    refine isSpecialPHTrajectoryOn_iff.mpr ⟨hwW, fun t ht ↦ (hDerivW t ht).differentiableAt,
      fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hFinv_eq : Finv (w t) = x t := (hRel t ht (Or.inl (hxX t ht))).2.symm
      have hJacR' : DFInv (w t) * DF (x t) = 1 := hFinv_eq ▸ hJacR (w t) (hwW t ht)
      rw [trafoE_def, trafoJ_def, trafoR_def, trafoB_def, trafoZ_def, hFinv_eq]
      rw [(hDerivW t ht).deriv]
      have hdx : DFInv (w t) *ᵥ (DF (x t) *ᵥ deriv x t) = deriv x t := by
        rw [mulVec_mulVec, hJacR', one_mulVec]
      have hzx : DFInv (w t) *ᵥ (DF (x t) *ᵥ z (x t)) = z (x t) := by
        rw [mulVec_mulVec, hJacR', one_mulVec]
      have hL : ((DFInv (w t))ᵀ * E (x t) * DFInv (w t)) *ᵥ (DF (x t) *ᵥ deriv x t) =
          (DFInv (w t))ᵀ *ᵥ (E (x t) *ᵥ deriv x t) := by
        rw [Matrix.mul_assoc ((DFInv (w t))ᵀ), ← mulVec_mulVec, ← mulVec_mulVec, hdx]
      have hR : (((DFInv (w t))ᵀ * J (x t) * DFInv (w t)) -
            ((DFInv (w t))ᵀ * R (x t) * DFInv (w t))) *ᵥ (DF (x t) *ᵥ z (x t)) +
            ((DFInv (w t))ᵀ * B (x t)) *ᵥ u t =
          (DFInv (w t))ᵀ *ᵥ ((J (x t) - R (x t)) *ᵥ z (x t) + B (x t) *ᵥ u t) := by
        have hsub : (DFInv (w t))ᵀ * J (x t) * DFInv (w t) -
            (DFInv (w t))ᵀ * R (x t) * DFInv (w t) =
            (DFInv (w t))ᵀ * (J (x t) - R (x t)) * DFInv (w t) := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
        rw [hsub, Matrix.mul_assoc ((DFInv (w t))ᵀ), ← mulVec_mulVec, ← mulVec_mulVec, hzx,
          ← mulVec_mulVec, ← mulVec_add]
      rw [hL, hR, hxOde t ht]
    · have hFinv_eq : Finv (w t) = x t := (hRel t ht (Or.inl (hxX t ht))).2.symm
      have hJacR' : DFInv (w t) * DF (x t) = 1 := hFinv_eq ▸ hJacR (w t) (hwW t ht)
      have hzx : DFInv (w t) *ᵥ (DF (x t) *ᵥ z (x t)) = z (x t) := by
        rw [mulVec_mulVec, hJacR', one_mulVec]
      rw [trafoB_def, trafoZ_def, hFinv_eq, transpose_mul, transpose_transpose, ← mulVec_mulVec,
        hzx]
      exact hxOut t ht
  · intro hTraj
    obtain ⟨hwW, hwDiff, hwOde, hwOut⟩ := isSpecialPHTrajectoryOn_iff.mp hTraj
    have hxX : ∀ t ∈ I, x t ∈ X := fun t ht ↦ by
      rw [(hRel t ht (Or.inr (hwW t ht))).2]
      exact (hFinv_map _ (hwW t ht)).1
    have hDerivX : ∀ t ∈ I, HasDerivAt x (DFInv (w t) *ᵥ deriv w t) t := fun t ht ↦ by
      have hdFinv : HasDerivAt (fun τ ↦ Finv (w τ)) (DFInv (w t) *ᵥ deriv w t) t := by
        simpa only [Function.comp_def, Dynamics.mulVecCLM_apply] using
          (hFinv_deriv (w t) (hwW t ht)).comp_hasDerivAt t (hwDiff t ht).hasDerivAt
      have hev : (fun τ ↦ Finv (w τ)) =ᶠ[nhds t] x := by
        filter_upwards [hI.mem_nhds ht] with τ hτ
        exact (hRel τ hτ (Or.inr (hwW τ hτ))).2.symm
      exact hdFinv.congr_of_eventuallyEq hev.symm
    refine isSpecialPHTrajectoryOn_iff.mpr ⟨hxX, fun t ht ↦ (hDerivX t ht).differentiableAt,
      fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hFinv_eq : Finv (w t) = x t := (hRel t ht (Or.inr (hwW t ht))).2.symm
      have hJacR' : DFInv (w t) * DF (x t) = 1 := hFinv_eq ▸ hJacR (w t) (hwW t ht)
      have hDF_T : (DF (x t))ᵀ * (DFInv (w t))ᵀ = 1 := by
        rw [← transpose_mul, hJacR', transpose_one]
      have hOde_t := hwOde t ht
      rw [trafoE_def, trafoJ_def, trafoR_def, trafoB_def, trafoZ_def, hFinv_eq] at hOde_t
      have hcongr := congrArg (fun v ↦ (DF (x t))ᵀ *ᵥ v) hOde_t
      have hzx : DFInv (w t) *ᵥ (DF (x t) *ᵥ z (x t)) = z (x t) := by
        rw [mulVec_mulVec, hJacR', one_mulVec]
      have hL : (DF (x t))ᵀ *ᵥ (((DFInv (w t))ᵀ * E (x t) * DFInv (w t)) *ᵥ deriv w t) =
          E (x t) *ᵥ deriv x t := by
        rw [(hDerivX t ht).deriv, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          hDF_T, Matrix.one_mul, ← mulVec_mulVec]
      have hR : (DF (x t))ᵀ *ᵥ
            ((((DFInv (w t))ᵀ * J (x t) * DFInv (w t)) -
                ((DFInv (w t))ᵀ * R (x t) * DFInv (w t))) *ᵥ (DF (x t) *ᵥ z (x t)) +
              ((DFInv (w t))ᵀ * B (x t)) *ᵥ u t) =
          (J (x t) - R (x t)) *ᵥ z (x t) + B (x t) *ᵥ u t := by
        have hsub : (DFInv (w t))ᵀ * J (x t) * DFInv (w t) -
            (DFInv (w t))ᵀ * R (x t) * DFInv (w t) =
            (DFInv (w t))ᵀ * (J (x t) - R (x t)) * DFInv (w t) := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
        rw [hsub, mulVec_add, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          hDF_T, Matrix.one_mul, ← mulVec_mulVec, hzx,
          mulVec_mulVec, ← Matrix.mul_assoc, hDF_T, Matrix.one_mul]
      rw [hL, hR] at hcongr
      exact hcongr
    · have hFinv_eq : Finv (w t) = x t := (hRel t ht (Or.inr (hwW t ht))).2.symm
      have hJacR' : DFInv (w t) * DF (x t) = 1 := hFinv_eq ▸ hJacR (w t) (hwW t ht)
      have hzx : DFInv (w t) *ᵥ (DF (x t) *ᵥ z (x t)) = z (x t) := by
        rw [mulVec_mulVec, hJacR', one_mulVec]
      have hOut_t := hwOut t ht
      rw [trafoB_def, trafoZ_def, hFinv_eq, transpose_mul, transpose_transpose, ← mulVec_mulVec,
        hzx] at hOut_t
      exact hOut_t

/-- Direct coordinate-map corollary of `trafoTrajectory_iff` (`\eqref{ode.trafo}`): when
`x(t) ∈ X` on `I`, `x` solves the original special pHODE iff `w(t) = F(x(t))` solves the
transformed special pHODE. -/
theorem trafoTrajectory_iff_comp [Fintype m] [Fintype mBar] [DecidableEq n]
    {I : Set ℝ} (hI : IsOpen I)
    {X : Set (n → ℝ)} {W : Set (m → ℝ)}
    {E J R : (n → ℝ) → Matrix n n ℝ}
    {B : (n → ℝ) → Matrix n mBar ℝ}
    {z : (n → ℝ) → (n → ℝ)}
    {F : (n → ℝ) → (m → ℝ)} {Finv : (m → ℝ) → (n → ℝ)}
    {DF : (n → ℝ) → Matrix m n ℝ} {DFInv : (m → ℝ) → Matrix n m ℝ}
    (hF_map : ∀ x ∈ X, F x ∈ W ∧ Finv (F x) = x)
    (hFinv_map : ∀ w ∈ W, Finv w ∈ X ∧ F (Finv w) = w)
    (hF_deriv : ∀ x ∈ X, HasFDerivAt F (Dynamics.mulVecCLM (DF x)) x)
    (hFinv_deriv : ∀ w ∈ W, HasFDerivAt Finv (Dynamics.mulVecCLM (DFInv w)) w)
    (hJacR : ∀ w ∈ W, DFInv w * DF (Finv w) = 1)
    {x : ℝ → n → ℝ} (hxX : ∀ t ∈ I, x t ∈ X) {u y : ℝ → mBar → ℝ} :
    IsSpecialPHTrajectoryOn I X E J R B z x u y ↔
      IsSpecialPHTrajectoryOn I W
        (trafoE Finv DFInv E) (trafoJ Finv DFInv J) (trafoR Finv DFInv R)
        (trafoB Finv DFInv B) (trafoZ Finv DF z) (fun t ↦ F (x t)) u y :=
  trafoTrajectory_iff hI hF_map hFinv_map hF_deriv hFinv_deriv hJacR
    fun t ht _ ↦ ⟨rfl, (hF_map (x t) (hxX t ht)).2.symm⟩

end CoordinateTransform

/-! ### 2. Diagonal and off-diagonal block decomposition -/

section BlockSplitting

variable {ι : Type*} {n : ι → Type*}

/-- Block-diagonal part `diag(M₁₁, ..., M_ss)` of a matrix on `Σ i, n i`. -/
def diagBlocks [DecidableEq ι] (M : Matrix (Σ i, n i) (Σ i, n i) ℝ) :
    Matrix (Σ i, n i) (Σ i, n i) ℝ :=
  Matrix.blockDiagonal' (fun i ↦ M.submatrix (Sigma.mk i) (Sigma.mk i))

/-- Definitional expansion of `diagBlocks`. -/
theorem diagBlocks_def [DecidableEq ι] (M : Matrix (Σ i, n i) (Σ i, n i) ℝ) :
    diagBlocks M = Matrix.blockDiagonal' (fun i ↦ M.submatrix (Sigma.mk i) (Sigma.mk i)) := by rfl

/-- Off-diagonal block part `M - diagBlocks M` of a matrix on `Σ i, n i`. -/
def offDiagBlocks [DecidableEq ι] (M : Matrix (Σ i, n i) (Σ i, n i) ℝ) :
    Matrix (Σ i, n i) (Σ i, n i) ℝ :=
  M - diagBlocks M

/-- Definitional expansion of `offDiagBlocks`. -/
theorem offDiagBlocks_def [DecidableEq ι] (M : Matrix (Σ i, n i) (Σ i, n i) ℝ) :
    offDiagBlocks M = M - diagBlocks M := by rfl

@[simp]
theorem diagBlocks_add_offDiagBlocks [DecidableEq ι]
    (M : Matrix (Σ i, n i) (Σ i, n i) ℝ) :
    diagBlocks M + offDiagBlocks M = M := by
  rw [offDiagBlocks_def, add_sub_cancel]

@[simp]
theorem diagBlocks_submatrix_self [DecidableEq ι]
    (M : Matrix (Σ i, n i) (Σ i, n i) ℝ) (i : ι) :
    (diagBlocks M).submatrix (Sigma.mk i) (Sigma.mk i) =
      M.submatrix (Sigma.mk i) (Sigma.mk i) := by
  ext a b
  simp [diagBlocks_def, Matrix.blockDiagonal'_apply]

@[simp]
theorem diagBlocks_submatrix_ne [DecidableEq ι]
    (M : Matrix (Σ i, n i) (Σ i, n i) ℝ) {i j : ι} (hij : i ≠ j) :
    (diagBlocks M).submatrix (Sigma.mk i) (Sigma.mk j) = 0 := by
  ext a b
  simp [diagBlocks_def, Matrix.blockDiagonal'_apply, hij]

@[simp]
theorem offDiagBlocks_submatrix_self [DecidableEq ι]
    (M : Matrix (Σ i, n i) (Σ i, n i) ℝ) (i : ι) :
    (offDiagBlocks M).submatrix (Sigma.mk i) (Sigma.mk i) = 0 := by
  ext a b
  simp [offDiagBlocks_def, diagBlocks_def, Matrix.blockDiagonal'_apply]

theorem offDiagBlocks_submatrix_ne [DecidableEq ι]
    (M : Matrix (Σ i, n i) (Σ i, n i) ℝ) {i j : ι} (hij : i ≠ j) :
    (offDiagBlocks M).submatrix (Sigma.mk i) (Sigma.mk j) =
      M.submatrix (Sigma.mk i) (Sigma.mk j) := by
  ext a b
  simp [offDiagBlocks_def, diagBlocks_def, Matrix.blockDiagonal'_apply, hij]

/-- Every diagonal subblock `M_ii` of a skew-symmetric matrix `M` is skew-symmetric. -/
theorem submatrix_diag_transpose_eq_neg {M : Matrix (Σ i, n i) (Σ i, n i) ℝ}
    (hM : Mᵀ = -M) (i : ι) :
    (M.submatrix (Sigma.mk i) (Sigma.mk i))ᵀ = -(M.submatrix (Sigma.mk i) (Sigma.mk i)) := by
  ext a b
  simpa [Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.neg_apply] using
    congrArg (fun A : Matrix (Σ k, n k) (Σ k, n k) ℝ ↦ A ⟨i, a⟩ ⟨i, b⟩) hM

/-- Every diagonal subblock `M_ii` of a positive semidefinite matrix `M` is positive
semidefinite. -/
theorem submatrix_diag_posSemidef
    {M : Matrix (Σ i, n i) (Σ i, n i) ℝ} (hM : M.PosSemidef) (i : ι) :
    (M.submatrix (Sigma.mk i) (Sigma.mk i)).PosSemidef :=
  hM.submatrix (Sigma.mk i)

/-- If `M` is skew-symmetric, then `diagBlocks M` is skew-symmetric. -/
theorem diagBlocks_transpose_eq_neg [DecidableEq ι]
    {M : Matrix (Σ i, n i) (Σ i, n i) ℝ} (hM : Mᵀ = -M) :
    (diagBlocks M)ᵀ = -diagBlocks M := by
  rw [diagBlocks_def, blockDiagonal'_transpose_eq_neg_iff]
  exact fun i ↦ submatrix_diag_transpose_eq_neg hM i

/-- If `M` is skew-symmetric, then `offDiagBlocks M` is skew-symmetric. -/
theorem offDiagBlocks_transpose_eq_neg [DecidableEq ι]
    {M : Matrix (Σ i, n i) (Σ i, n i) ℝ} (hM : Mᵀ = -M) :
    (offDiagBlocks M)ᵀ = -offDiagBlocks M := by
  rw [offDiagBlocks_def, transpose_sub, hM, diagBlocks_transpose_eq_neg hM]
  abel

/-- If `M` is symmetric, then `offDiagBlocks M` is symmetric. -/
theorem offDiagBlocks_isSymm [DecidableEq ι]
    {M : Matrix (Σ i, n i) (Σ i, n i) ℝ} (hM : Mᵀ = M) :
    (offDiagBlocks M)ᵀ = offDiagBlocks M := by
  rw [offDiagBlocks_def, transpose_sub, hM]
  have hdiag : (diagBlocks M)ᵀ = diagBlocks M := by
    rw [diagBlocks_def, Matrix.blockDiagonal'_transpose]
    congr 1
    ext i a b
    simpa [Matrix.submatrix_apply, Matrix.transpose_apply] using
      congrArg (fun A : Matrix (Σ k, n k) (Σ k, n k) ℝ ↦ A ⟨i, a⟩ ⟨i, b⟩) hM
  rw [hdiag]

/-- If `M` is positive semidefinite, then `diagBlocks M` is positive semidefinite. -/
theorem diagBlocks_posSemidef [Finite ι] [DecidableEq ι] [∀ i, Finite (n i)]
    {M : Matrix (Σ i, n i) (Σ i, n i) ℝ} (hM : M.PosSemidef) :
    (diagBlocks M).PosSemidef := by
  rw [diagBlocks_def, posSemidef_blockDiagonal'_iff]
  exact fun i ↦ submatrix_diag_posSemidef hM i

end BlockSplitting

/-! ### 3. Decoupling Cases 1–3, remarks, and Case 3 errata -/

section DecoupledCases

variable {ι : Type*} {n mHat : ι → Type*} {mBar : Type*}

/-- Trajectory predicate for `s` decoupled pHODE subsystems (`\eqref{decoupled}`,
`\eqref{decoupled.case3}`) sharing external input `u` and summing external outputs
`y = ∑ i, yBar_i`, coupled via internal ports `uHat + CHat *ᵥ yHat = 0`. -/
def IsDecoupledTrajectoryOn [Fintype ι]
    [∀ i, Fintype (n i)] [∀ i, Fintype (mHat i)] [Fintype mBar]
    (I : Set ℝ) (W : ∀ i, Set (n i → ℝ))
    (E J R : ∀ i, (n i → ℝ) → Matrix (n i) (n i) ℝ)
    (BHat : ∀ i, (n i → ℝ) → Matrix (n i) (mHat i) ℝ)
    (BBar : ∀ i, (n i → ℝ) → Matrix (n i) mBar ℝ)
    (CHat : Matrix (Σ i, mHat i) (Σ i, mHat i) ℝ)
    (z : ∀ i, (n i → ℝ) → (n i → ℝ))
    (wSub : ∀ i, ℝ → n i → ℝ)
    (uHat yHat : ℝ → (Σ i, mHat i) → ℝ)
    (u : ℝ → mBar → ℝ)
    (yBar : ℝ → ι → mBar → ℝ)
    (y : ℝ → mBar → ℝ) : Prop :=
  (∀ i, ∀ t ∈ I, wSub i t ∈ W i) ∧
  (∀ i, ∀ t ∈ I, DifferentiableAt ℝ (wSub i) t) ∧
  (∀ i, ∀ t ∈ I,
    E i (wSub i t) *ᵥ deriv (wSub i) t =
      (J i (wSub i t) - R i (wSub i t)) *ᵥ z i (wSub i t) +
      BHat i (wSub i t) *ᵥ sigmaSlice (uHat t) i +
      BBar i (wSub i t) *ᵥ u t) ∧
  (∀ i, ∀ t ∈ I, sigmaSlice (yHat t) i = (BHat i (wSub i t))ᵀ *ᵥ z i (wSub i t)) ∧
  (∀ i, ∀ t ∈ I, yBar t i = (BBar i (wSub i t))ᵀ *ᵥ z i (wSub i t)) ∧
  (∀ t ∈ I, uHat t + CHat *ᵥ yHat t = 0) ∧
  (∀ t ∈ I, y t = ∑ i : ι, yBar t i)

@[simp, grind =]
theorem isDecoupledTrajectoryOn_iff [Fintype ι]
    [∀ i, Fintype (n i)] [∀ i, Fintype (mHat i)] [Fintype mBar]
    {I : Set ℝ} {W : ∀ i, Set (n i → ℝ)}
    {E J R : ∀ i, (n i → ℝ) → Matrix (n i) (n i) ℝ}
    {BHat : ∀ i, (n i → ℝ) → Matrix (n i) (mHat i) ℝ}
    {BBar : ∀ i, (n i → ℝ) → Matrix (n i) mBar ℝ}
    {CHat : Matrix (Σ i, mHat i) (Σ i, mHat i) ℝ}
    {z : ∀ i, (n i → ℝ) → (n i → ℝ)}
    {wSub : ∀ i, ℝ → n i → ℝ}
    {uHat yHat : ℝ → (Σ i, mHat i) → ℝ}
    {u : ℝ → mBar → ℝ}
    {yBar : ℝ → ι → mBar → ℝ}
    {y : ℝ → mBar → ℝ} :
    IsDecoupledTrajectoryOn I W E J R BHat BBar CHat z wSub uHat yHat u yBar y ↔
      (∀ i, ∀ t ∈ I, wSub i t ∈ W i) ∧
      (∀ i, ∀ t ∈ I, DifferentiableAt ℝ (wSub i) t) ∧
      (∀ i, ∀ t ∈ I,
        E i (wSub i t) *ᵥ deriv (wSub i) t =
          (J i (wSub i t) - R i (wSub i t)) *ᵥ z i (wSub i t) +
          BHat i (wSub i t) *ᵥ sigmaSlice (uHat t) i +
          BBar i (wSub i t) *ᵥ u t) ∧
      (∀ i, ∀ t ∈ I, sigmaSlice (yHat t) i = (BHat i (wSub i t))ᵀ *ᵥ z i (wSub i t)) ∧
      (∀ i, ∀ t ∈ I, yBar t i = (BBar i (wSub i t))ᵀ *ᵥ z i (wSub i t)) ∧
      (∀ t ∈ I, uHat t + CHat *ᵥ yHat t = 0) ∧
      (∀ t ∈ I, y t = ∑ i : ι, yBar t i) := Iff.rfl

/-- Bridge connecting `IsDecoupledTrajectoryOn` (Section 4) with `IsCoupledSubsystemTrajectoryOn`
(Section 3) via broadcast external input `fun t ⟨_, k⟩ ↦ u t k` and summed outputs. -/
theorem isDecoupledTrajectoryOn_iff_coupled [Fintype ι]
    [∀ i, Fintype (n i)] [∀ i, Fintype (mHat i)] [Fintype mBar]
    {I : Set ℝ} {W : ∀ i, Set (n i → ℝ)}
    {E J R : ∀ i, (n i → ℝ) → Matrix (n i) (n i) ℝ}
    {BHat : ∀ i, (n i → ℝ) → Matrix (n i) (mHat i) ℝ}
    {BBar : ∀ i, (n i → ℝ) → Matrix (n i) mBar ℝ}
    {CHat : Matrix (Σ i, mHat i) (Σ i, mHat i) ℝ}
    {z : ∀ i, (n i → ℝ) → (n i → ℝ)}
    {wSub : ∀ i, ℝ → n i → ℝ}
    {uHat yHat : ℝ → (Σ i, mHat i) → ℝ}
    {u : ℝ → mBar → ℝ}
    {yBar : ℝ → ι → mBar → ℝ}
    {y : ℝ → mBar → ℝ} :
    IsDecoupledTrajectoryOn I W E J R BHat BBar CHat z wSub uHat yHat u yBar y ↔
      IsCoupledSubsystemTrajectoryOn I W E J R BHat (fun i w ↦ BBar i w) CHat z wSub uHat yHat
        (fun t ⟨_, k⟩ ↦ u t k) (fun t p ↦ yBar t p.1 p.2) ∧
        (∀ t ∈ I, y t = ∑ i : ι, yBar t i) := by
  simp only [isDecoupledTrajectoryOn_iff, isCoupledSubsystemTrajectoryOn_iff,
    sigmaSlice_def, and_assoc]

private noncomputable def insertSliceCLM [DecidableEq ι] [∀ j, Fintype (n j)]
    (i : ι) : (n i → ℝ) →L[ℝ] ((Σ j, n j) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ⟨j, b⟩ ↦ if h : i = j then v (h ▸ b) else 0
      map_add' := fun u v ↦ by
        ext ⟨j, b⟩
        by_cases h : i = j <;> simp [h]
      map_smul' := fun c v ↦ by
        ext ⟨j, b⟩
        by_cases h : i = j <;> simp [h] }

private lemma insertSliceCLM_apply [DecidableEq ι] [∀ j, Fintype (n j)]
    (i : ι) (v : n i → ℝ) (j : ι) (b : n j) :
    insertSliceCLM i v ⟨j, b⟩ = if h : i = j then v (h ▸ b) else 0 := rfl

private lemma hasFDerivAt_slice_at_point [DecidableEq ι] [Fintype ι] [∀ j, Fintype (n j)]
    {H : ∀ j, (n j → ℝ) → ℝ} {gradH : ∀ j, (n j → ℝ) → (n j → ℝ)}
    {w₀ : (Σ j, n j) → ℝ} {i : ι} {v : n i → ℝ}
    (hGrad : HasFDerivAt (fun y ↦ ∑ j : ι, H j (sigmaSlice y j))
      (Dynamics.dotProductCLM (sigmaConcat (fun j ↦
        gradH j (sigmaSlice (fun ⟨k, b⟩ ↦ if h : i = k then v (h ▸ b) else w₀ ⟨k, b⟩) j))))
      (fun ⟨k, b⟩ ↦ if h : i = k then v (h ▸ b) else w₀ ⟨k, b⟩)) :
    HasFDerivAt (H i) (Dynamics.dotProductCLM (gradH i v)) v := by
  let x : (Σ j, n j) → ℝ := fun ⟨j, b⟩ ↦ if h : i = j then v (h ▸ b) else w₀ ⟨j, b⟩
  have hGrad' : HasFDerivAt (fun y ↦ ∑ j : ι, H j (sigmaSlice y j))
      (Dynamics.dotProductCLM (sigmaConcat (fun j ↦ gradH j (sigmaSlice x j)))) x := hGrad
  have hxs : sigmaSlice x i = v := by
    ext a
    simp [x, sigmaSlice_apply]
  let emb : (n i → ℝ) → (Σ j, n j) → ℝ := fun u ↦
    (fun ⟨j, b⟩ ↦ if h : i = j then 0 else w₀ ⟨j, b⟩) + insertSliceCLM i u
  have hemb_x : emb v = x := by
    ext ⟨j, b⟩
    by_cases h : i = j
    · subst h; simp [emb, x, insertSliceCLM_apply]
    · simp [emb, x, insertSliceCLM_apply, h]
  have hemb_deriv : HasFDerivAt emb (insertSliceCLM i) v := by
    simpa only [emb] using (insertSliceCLM i).hasFDerivAt.const_add _
  rw [← hemb_x] at hGrad'
  have hcomp := hGrad'.comp v hemb_deriv
  have hsum_eq : (fun u ↦ ∑ j : ι, H j (sigmaSlice (emb u) j)) =
      fun u ↦ H i u + ∑ j ∈ Finset.univ.erase i, H j (sigmaSlice w₀ j) := by
    ext u
    have hslice_i : sigmaSlice (emb u) i = u := by
      ext a; simp [emb, sigmaSlice_apply, insertSliceCLM_apply]
    have hslice_ne : ∀ j, j ≠ i → sigmaSlice (emb u) j = sigmaSlice w₀ j := fun j hji ↦ by
      ext b
      have hij : ¬ i = j := hji.symm
      simp [emb, sigmaSlice_apply, insertSliceCLM_apply, hij]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hslice_i]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hslice_ne j (Finset.mem_erase.mp hj).1]
  have hderiv_const : HasFDerivAt (fun u ↦ H i u + ∑ j ∈ Finset.univ.erase i, H j (sigmaSlice w₀ j))
      ((Dynamics.dotProductCLM (sigmaConcat (fun j ↦ gradH j (sigmaSlice x j)))).comp
        (insertSliceCLM i)) v := by
    simpa only [Function.comp_def, hemb_x, hsum_eq] using hcomp
  have hsub :=
    hderiv_const.sub (hasFDerivAt_const (∑ j ∈ Finset.univ.erase i, H j (sigmaSlice w₀ j)) v)
  have hfun : (fun u ↦ H i u + ∑ j ∈ Finset.univ.erase i, H j (sigmaSlice w₀ j)) -
      (fun _ ↦ ∑ j ∈ Finset.univ.erase i, H j (sigmaSlice w₀ j)) = H i := by
    ext u
    simp only [Pi.sub_apply, add_sub_cancel_right]
  rw [hfun] at hsub
  refine hsub.congr_fderiv ?_
  ext h
  simp only [sub_zero, ContinuousLinearMap.comp_apply, Dynamics.dotProductCLM_apply,
    dotProduct, Fintype.sum_sigma, sigmaConcat_apply]
  rw [Finset.sum_eq_single i]
  · simp [insertSliceCLM_apply, hxs]
  · intro j _ hji
    have hij : ¬ i = j := hji.symm
    simp [insertSliceCLM_apply, hij]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Remark (`arXiv_preprint.tex:466-470`): when the transformed system on `coupledDomain W` is a
special pHODE with separable Hamiltonian `∑ i, H_i(w_i)` and diagonal flow/structure/dissipation
blocks `E_i, J_i, R_i` depending only on `w_i`, every subsystem `(W_i, E_i, J_i, R_i, H_i, z_i,
gradH_i)` is itself a special pHODE system. -/
theorem decoupled_subsystem_isSpecialPHSystem [Fintype ι] [DecidableEq ι] [∀ i, Fintype (n i)]
    {W : ∀ i, Set (n i → ℝ)}
    {ETilde JTilde RTilde : ((Σ i, n i) → ℝ) → Matrix (Σ i, n i) (Σ i, n i) ℝ}
    {ESub JSub RSub : ∀ i, (n i → ℝ) → Matrix (n i) (n i) ℝ}
    {H : ∀ i, (n i → ℝ) → ℝ}
    {zTilde : ((Σ i, n i) → ℝ) → ((Σ i, n i) → ℝ)}
    {zSub gradH : ∀ i, (n i → ℝ) → (n i → ℝ)}
    (hSys : IsSpecialPHSystem (coupledDomain W) ETilde JTilde RTilde
      (coupledH H) zTilde (coupledGradH gradH))
    (hNonempty : ∀ i, (W i).Nonempty)
    (hE : ∀ w ∈ coupledDomain W, ETilde w = Matrix.blockDiagonal' (fun i ↦ ESub i (sigmaSlice w i)))
    (hJ : ∀ i, ∀ w ∈ coupledDomain W,
      JSub i (sigmaSlice w i) = (JTilde w).submatrix (Sigma.mk i) (Sigma.mk i))
    (hR : ∀ i, ∀ w ∈ coupledDomain W,
      RSub i (sigmaSlice w i) = (RTilde w).submatrix (Sigma.mk i) (Sigma.mk i))
    (hZ : ∀ j, ∀ w ∈ coupledDomain W, zSub j (sigmaSlice w j) = sigmaSlice (zTilde w) j) :
    ∀ i, IsSpecialPHSystem (W i) (ESub i) (JSub i) (RSub i) (H i) (zSub i) (gradH i) := by
  intro i
  have hSys' := isSpecialPHSystem_iff.mp hSys
  let wBase : (Σ j, n j) → ℝ := sigmaConcat (fun j ↦ (hNonempty j).some)
  let mkPoint : (n i → ℝ) → (Σ j, n j) → ℝ :=
    fun v ⟨j, b⟩ ↦ if h : i = j then v (h ▸ b) else wBase ⟨j, b⟩
  have hmk_mem : ∀ v ∈ W i, mkPoint v ∈ coupledDomain W := fun v hv ↦
    mem_coupledDomain_iff.mpr fun j ↦ by
      by_cases h : i = j
      · subst h
        have hs : sigmaSlice (mkPoint v) i = v := by ext a; simp [mkPoint, sigmaSlice_apply]
        rwa [hs]
      · have hs : sigmaSlice (mkPoint v) j = (hNonempty j).some := by
          ext a; simp [mkPoint, wBase, sigmaSlice_apply, h]
        rw [hs]
        exact (hNonempty j).some_mem
  have hmk_slice : ∀ v, sigmaSlice (mkPoint v) i = v := fun v ↦ by
    ext a; simp [mkPoint, sigmaSlice_apply]
  refine isSpecialPHSystem_iff.mpr ⟨fun v hv ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · rw [← hmk_slice v, hJ i _ (hmk_mem v hv)]
    exact submatrix_diag_transpose_eq_neg (hSys'.1 _ (hmk_mem v hv)) i
  · rw [← hmk_slice v, hR i _ (hmk_mem v hv)]
    exact submatrix_diag_posSemidef (hSys'.2.1 _ (hmk_mem v hv)) i
  · have hH : coupledH H = fun y ↦ ∑ j : ι, H j (sigmaSlice y j) := funext (coupledH_def H)
    have hGrad := hSys'.2.2.1 (mkPoint v) (hmk_mem v hv)
    rw [hH, coupledGradH_def] at hGrad
    exact hasFDerivAt_slice_at_point hGrad
  · have hcompat := hSys'.2.2.2 (mkPoint v) (hmk_mem v hv)
    have hz_eq : zTilde (mkPoint v) =
        sigmaConcat (fun j ↦ zSub j (sigmaSlice (mkPoint v) j)) := by
      ext ⟨j, b⟩
      exact (congrFun (hZ j (mkPoint v) (hmk_mem v hv)) b).symm
    rw [hE _ (hmk_mem v hv), hz_eq, coupledGradH_def, Matrix.blockDiagonal'_transpose,
      blockDiagonal'_mulVec_sigmaConcat] at hcompat
    have hslice := congrArg (fun u ↦ sigmaSlice u i) hcompat
    simpa only [sigmaSlice_sigmaConcat, hmk_slice v] using hslice

private lemma coupledBHat_mul_CHat_mul_transpose_submatrix [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (mHat i)]
    (BHat : ∀ i, (n i → ℝ) → Matrix (n i) (mHat i) ℝ)
    (CHat : Matrix (Σ i, mHat i) (Σ i, mHat i) ℝ)
    (w : (Σ i, n i) → ℝ) (i j : ι) :
    (coupledBHat BHat w * CHat * (coupledBHat BHat w)ᵀ).submatrix (Sigma.mk i) (Sigma.mk j) =
      BHat i (sigmaSlice w i) * CHat.submatrix (Sigma.mk i) (Sigma.mk j) *
        (BHat j (sigmaSlice w j))ᵀ := by
  rw [coupledBHat_def]
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.blockDiagonal'_transpose]
  conv_lhs => rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [Matrix.blockDiagonal'_apply, ↓reduceDIte, cast_eq]
    congr 1
    rw [Fintype.sum_sigma, Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp
    · intro k _ hki
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hne : i ≠ k := hki.symm
      simp [hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro l _ hlj
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    simp [Matrix.blockDiagonal'_apply, hlj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma matrix_sub_eq_coupled_of_offDiag [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (mHat i)]
    {JTilde RTilde : Matrix (Σ i, n i) (Σ i, n i) ℝ}
    {JSub RSub : ∀ i, (n i → ℝ) → Matrix (n i) (n i) ℝ}
    {BHat : ∀ i, (n i → ℝ) → Matrix (n i) (mHat i) ℝ}
    {CHat : Matrix (Σ i, mHat i) (Σ i, mHat i) ℝ}
    {w : (Σ i, n i) → ℝ}
    (hJDiag : ∀ i, JSub i (sigmaSlice w i) = JTilde.submatrix (Sigma.mk i) (Sigma.mk i))
    (hRDiag : ∀ i, RSub i (sigmaSlice w i) = RTilde.submatrix (Sigma.mk i) (Sigma.mk i))
    (hC_diag : ∀ i, CHat.submatrix (Sigma.mk i) (Sigma.mk i) = 0)
    (hOff : ∀ i j, i ≠ j →
      (JTilde - RTilde).submatrix (Sigma.mk i) (Sigma.mk j) =
        -(BHat i (sigmaSlice w i) * CHat.submatrix (Sigma.mk i) (Sigma.mk j) *
          (BHat j (sigmaSlice w j))ᵀ)) :
    coupledJ JSub BHat CHat w - coupledR RSub w = JTilde - RTilde := by
  rw [coupledJ_def, coupledR_def]
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst hij
    have hmul : (coupledBHat BHat w * CHat * (coupledBHat BHat w)ᵀ) ⟨i, a⟩ ⟨i, b⟩ = 0 := by
      have hsub := congrArg (fun A : Matrix (n i) (n i) ℝ ↦ A a b)
        (coupledBHat_mul_CHat_mul_transpose_submatrix BHat CHat w i i)
      rw [hC_diag i, Matrix.mul_zero, Matrix.zero_mul] at hsub
      simpa only [Matrix.submatrix_apply, Matrix.zero_apply] using hsub
    simp only [Matrix.sub_apply, Matrix.blockDiagonal'_apply, ↓reduceDIte, cast_eq, hmul,
      sub_zero]
    rw [hJDiag i, hRDiag i]
    rfl
  · have hmul : -(coupledBHat BHat w * CHat * (coupledBHat BHat w)ᵀ) ⟨i, a⟩ ⟨j, b⟩ =
        (JTilde - RTilde) ⟨i, a⟩ ⟨j, b⟩ := by
      have hsub := congrArg (fun A : Matrix (n i) (n j) ℝ ↦ A a b)
        (coupledBHat_mul_CHat_mul_transpose_submatrix BHat CHat w i j)
      have hoff := congrArg (fun A : Matrix (n i) (n j) ℝ ↦ A a b) (hOff i j hij)
      simp only [Matrix.submatrix_apply, Matrix.neg_apply] at hoff hsub
      rw [← hsub] at hoff
      simpa only [Matrix.neg_apply] using hoff.symm
    simp only [Matrix.sub_apply, Matrix.blockDiagonal'_apply, hij, ↓reduceDIte, zero_sub]
    simpa only [Matrix.neg_apply, Matrix.sub_apply, sub_zero] using hmul

private lemma decouple_general_trajectory_iff [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (n i)] [∀ i, Fintype (mHat i)] [Fintype mBar]
    {I : Set ℝ} {W : ∀ i, Set (n i → ℝ)}
    {ETilde JTilde RTilde : ((Σ i, n i) → ℝ) → Matrix (Σ i, n i) (Σ i, n i) ℝ}
    {BTilde : ((Σ i, n i) → ℝ) → Matrix (Σ i, n i) mBar ℝ}
    {zTilde : ((Σ i, n i) → ℝ) → ((Σ i, n i) → ℝ)}
    {ESub JSub RSub : ∀ i, (n i → ℝ) → Matrix (n i) (n i) ℝ}
    (BHat : ∀ i, (n i → ℝ) → Matrix (n i) (mHat i) ℝ)
    {BSub : ∀ i, (n i → ℝ) → Matrix (n i) mBar ℝ}
    {CHat : Matrix (Σ i, mHat i) (Σ i, mHat i) ℝ}
    {zSub : ∀ i, (n i → ℝ) → (n i → ℝ)}
    (hE : ∀ w ∈ coupledDomain W,
      ETilde w = Matrix.blockDiagonal' (fun i ↦ ESub i (sigmaSlice w i)))
    (hJDiag : ∀ i, ∀ w ∈ coupledDomain W,
      JSub i (sigmaSlice w i) = (JTilde w).submatrix (Sigma.mk i) (Sigma.mk i))
    (hRDiag : ∀ i, ∀ w ∈ coupledDomain W,
      RSub i (sigmaSlice w i) = (RTilde w).submatrix (Sigma.mk i) (Sigma.mk i))
    (hB : ∀ i, ∀ w ∈ coupledDomain W,
      BSub i (sigmaSlice w i) = (BTilde w).submatrix (Sigma.mk i) id)
    (hZ : ∀ i, ∀ w ∈ coupledDomain W, zSub i (sigmaSlice w i) = sigmaSlice (zTilde w) i)
    (hC_diag : ∀ i, CHat.submatrix (Sigma.mk i) (Sigma.mk i) = 0)
    (hOff : ∀ w ∈ coupledDomain W, ∀ i j, i ≠ j →
      (JTilde w - RTilde w).submatrix (Sigma.mk i) (Sigma.mk j) =
        -(BHat i (sigmaSlice w i) * CHat.submatrix (Sigma.mk i) (Sigma.mk j) *
          (BHat j (sigmaSlice w j))ᵀ))
    {w : ℝ → (Σ i, n i) → ℝ} {u y : ℝ → mBar → ℝ} :
    IsSpecialPHTrajectoryOn I (coupledDomain W) ETilde JTilde RTilde BTilde zTilde w u y ↔
      ∃ (uHat yHat : ℝ → (Σ i, mHat i) → ℝ) (yBar : ℝ → ι → mBar → ℝ),
        IsDecoupledTrajectoryOn I W ESub JSub RSub BHat BSub CHat zSub
          (fun i t ↦ sigmaSlice (w t) i) uHat yHat u yBar y := by
  have hE_eq : ∀ v ∈ coupledDomain W, coupledE ESub v = ETilde v := fun v hv ↦ by
    rw [coupledE_def, hE v hv]
  have hJR_eq : ∀ v ∈ coupledDomain W,
      coupledJ JSub BHat CHat v - coupledR RSub v = JTilde v - RTilde v := fun v hv ↦
    matrix_sub_eq_coupled_of_offDiag
      (fun i ↦ hJDiag i v hv) (fun i ↦ hRDiag i v hv) hC_diag (hOff v hv)
  have hZ_eq : ∀ v ∈ coupledDomain W, coupledZ zSub v = zTilde v := fun v hv ↦ by
    rw [coupledZ_def]
    ext ⟨i, a⟩
    exact congrFun (hZ i v hv) a
  have hB_eq : ∀ v ∈ coupledDomain W, ∀ u₀ : mBar → ℝ,
      coupledBBar BSub v *ᵥ (fun ⟨_, k⟩ ↦ u₀ k) = BTilde v *ᵥ u₀ := fun v hv u₀ ↦ by
    rw [coupledBBar_def]
    ext ⟨i, a⟩
    have hmul := congrFun (blockDiagonal'_mulVec (fun j ↦ BSub j (sigmaSlice v j))
      (fun ⟨_, k⟩ ↦ u₀ k)) ⟨i, a⟩
    rw [hmul, sigmaConcat_apply]
    change (BSub i (sigmaSlice v i) *ᵥ u₀) a = (BTilde v *ᵥ u₀) ⟨i, a⟩
    rw [hB i v hv]
    rfl
  have hOut_sum : ∀ v ∈ coupledDomain W,
      ∑ i : ι, (BSub i (sigmaSlice v i))ᵀ *ᵥ zSub i (sigmaSlice v i) =
        (BTilde v)ᵀ *ᵥ zTilde v := fun v hv ↦ by
    ext k
    simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [← hZ_eq v hv, coupledZ_def, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    have hb := congrArg (fun A : Matrix (n i) mBar ℝ ↦ A a k) (hB i v hv)
    simpa only [Matrix.submatrix_apply, id_eq, sigmaConcat_apply] using
      congrArg (· * zSub i (sigmaSlice v i) a) hb
  let uBar_c : ℝ → (Σ _ : ι, mBar) → ℝ := fun t ⟨_, k⟩ ↦ u t k
  constructor
  · intro hTraj
    obtain ⟨hwW, hwDiff, hwOde, hwOut⟩ := isSpecialPHTrajectoryOn_iff.mp hTraj
    let yBar_fn : ℝ → ι → mBar → ℝ :=
      fun t i ↦ (BSub i (sigmaSlice (w t) i))ᵀ *ᵥ zSub i (sigmaSlice (w t) i)
    let yBar_c : ℝ → (Σ _ : ι, mBar) → ℝ := fun t p ↦ yBar_fn t p.1 p.2
    have hCoupTraj :
        IsSpecialPHTrajectoryOn I (coupledDomain W)
          (coupledE ESub) (coupledJ JSub BHat CHat) (coupledR RSub) (coupledBBar BSub)
          (coupledZ zSub) w uBar_c yBar_c := by
      refine isSpecialPHTrajectoryOn_iff.mpr ⟨hwW, hwDiff, fun t ht ↦ ?_, fun t _ ↦ ?_⟩
      · have hmem := hwW t ht
        rw [hE_eq _ hmem, hJR_eq _ hmem, hZ_eq _ hmem, hB_eq _ hmem (u t)]
        exact hwOde t ht
      · rw [coupledBBar_def, coupledZ_def, Matrix.blockDiagonal'_transpose,
          blockDiagonal'_mulVec_sigmaConcat]
        rfl
    obtain ⟨uHat, yHat, hSubTraj⟩ := coupled_trajectory_iff.mp hCoupTraj
    refine ⟨uHat, yHat, yBar_fn, isDecoupledTrajectoryOn_iff_coupled.mpr ⟨hSubTraj, fun t ht ↦ ?_⟩⟩
    exact (hwOut t ht).trans (hOut_sum (w t) (hwW t ht)).symm
  · rintro ⟨uHat, yHat, yBar, hDec⟩
    obtain ⟨hSubTraj, hySum⟩ := isDecoupledTrajectoryOn_iff_coupled.mp hDec
    have hyBar_i : ∀ i, ∀ t ∈ I,
        yBar t i = (BSub i (sigmaSlice (w t) i))ᵀ *ᵥ zSub i (sigmaSlice (w t) i) :=
      (isDecoupledTrajectoryOn_iff.mp hDec).2.2.2.2.1
    obtain ⟨hwW, hwDiff, hwOde, _⟩ :=
      isSpecialPHTrajectoryOn_iff.mp (coupled_trajectory_iff.mpr ⟨uHat, yHat, hSubTraj⟩)
    refine isSpecialPHTrajectoryOn_iff.mpr ⟨hwW, hwDiff, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hmem := hwW t ht
      have hode := hwOde t ht
      rwa [hE_eq _ hmem, hJR_eq _ hmem, hZ_eq _ hmem, hB_eq _ hmem (u t)] at hode
    · rw [hySum t ht]
      calc (∑ i : ι, yBar t i)
          = ∑ i : ι, (BSub i (sigmaSlice (w t) i))ᵀ *ᵥ zSub i (sigmaSlice (w t) i) :=
            Finset.sum_congr rfl fun i _ ↦ hyBar_i i t ht
        _ = (BTilde (w t))ᵀ *ᵥ zTilde (w t) := hOut_sum (w t) (hwW t ht)

/-- Case 1 (`arXiv_preprint.tex:361-393`): when `J₀` is skew-symmetric, the Case 1 coupling
matrix `CHat = -offDiagBlocks J₀` is skew-symmetric (`CHatᵀ = -CHat`). -/
theorem decouple_case1_coupling_skewSymm [DecidableEq ι]
    {J₀ : Matrix (Σ i, n i) (Σ i, n i) ℝ} (hJ₀ : J₀ᵀ = -J₀) :
    (-offDiagBlocks J₀)ᵀ = -(-offDiagBlocks J₀) := by
  rw [transpose_neg, offDiagBlocks_transpose_eq_neg hJ₀]

/-- Case 1 trajectory equivalence (`\eqref{decoupled}`, `arXiv_preprint.tex:361-393`): when
`offDiagBlocks (RTilde w) = 0` and `offDiagBlocks (JTilde w) = offDiagBlocks J₀`, choosing
`BHat_i = 1` and `CHat = -offDiagBlocks J₀` yields an equivalent decoupled system. -/
theorem decouple_case1_trajectory_iff [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [Fintype mBar]
    {I : Set ℝ} {W : ∀ i, Set (n i → ℝ)}
    {ETilde JTilde RTilde : ((Σ i, n i) → ℝ) → Matrix (Σ i, n i) (Σ i, n i) ℝ}
    {BTilde : ((Σ i, n i) → ℝ) → Matrix (Σ i, n i) mBar ℝ}
    {zTilde : ((Σ i, n i) → ℝ) → ((Σ i, n i) → ℝ)}
    {ESub JSub RSub : ∀ i, (n i → ℝ) → Matrix (n i) (n i) ℝ}
    {BSub : ∀ i, (n i → ℝ) → Matrix (n i) mBar ℝ}
    {zSub : ∀ i, (n i → ℝ) → (n i → ℝ)}
    (J₀ : Matrix (Σ i, n i) (Σ i, n i) ℝ)
    (hE : ∀ w ∈ coupledDomain W,
      ETilde w = Matrix.blockDiagonal' (fun i ↦ ESub i (sigmaSlice w i)))
    (hJDiag : ∀ i, ∀ w ∈ coupledDomain W,
      JSub i (sigmaSlice w i) = (JTilde w).submatrix (Sigma.mk i) (Sigma.mk i))
    (hRDiag : ∀ i, ∀ w ∈ coupledDomain W,
      RSub i (sigmaSlice w i) = (RTilde w).submatrix (Sigma.mk i) (Sigma.mk i))
    (hB : ∀ i, ∀ w ∈ coupledDomain W,
      BSub i (sigmaSlice w i) = (BTilde w).submatrix (Sigma.mk i) id)
    (hZ : ∀ i, ∀ w ∈ coupledDomain W, zSub i (sigmaSlice w i) = sigmaSlice (zTilde w) i)
    (hJOff : ∀ w ∈ coupledDomain W, offDiagBlocks (JTilde w) = offDiagBlocks J₀)
    (hROff : ∀ w ∈ coupledDomain W, offDiagBlocks (RTilde w) = 0)
    {w : ℝ → (Σ i, n i) → ℝ} {u y : ℝ → mBar → ℝ} :
    IsSpecialPHTrajectoryOn I (coupledDomain W) ETilde JTilde RTilde BTilde zTilde w u y ↔
      ∃ (uHat yHat : ℝ → (Σ i, n i) → ℝ) (yBar : ℝ → ι → mBar → ℝ),
        IsDecoupledTrajectoryOn I W ESub JSub RSub
          (fun i _ ↦ (1 : Matrix (n i) (n i) ℝ)) BSub (-offDiagBlocks J₀) zSub
          (fun i t ↦ sigmaSlice (w t) i) uHat yHat u yBar y := by
  refine decouple_general_trajectory_iff (fun i _ ↦ (1 : Matrix (n i) (n i) ℝ))
    hE hJDiag hRDiag hB hZ (fun i ↦ ?_) (fun v hv i j hij ↦ ?_)
  · ext a b
    have hs := congrArg (fun A : Matrix (n i) (n i) ℝ ↦ A a b) (offDiagBlocks_submatrix_self J₀ i)
    simpa only [Matrix.submatrix_apply, Matrix.neg_apply, Matrix.zero_apply, neg_eq_zero] using hs
  · rw [Matrix.one_mul, transpose_one, Matrix.mul_one]
    have h1 := congrArg (fun M : Matrix (Σ k, n k) (Σ k, n k) ℝ ↦
      M.submatrix (Sigma.mk i) (Sigma.mk j)) (hJOff v hv)
    have h2 := congrArg (fun M : Matrix (Σ k, n k) (Σ k, n k) ℝ ↦
      M.submatrix (Sigma.mk i) (Sigma.mk j)) (hROff v hv)
    rw [offDiagBlocks_submatrix_ne _ hij] at h1 h2
    ext a b
    have h1ab := congrArg (fun A : Matrix (n i) (n j) ℝ ↦ A a b) h1
    have h2ab := congrArg (fun A : Matrix (n i) (n j) ℝ ↦ A a b) h2
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.zero_apply] at h1ab h2ab ⊢
    rw [h1ab, h2ab, sub_zero, neg_neg]

/-- Case 1 structure preservation (`arXiv_preprint.tex:361-393`): when the transformed system
on `coupledDomain W` is a special pHODE with separable Hamiltonian `coupledH H` and `J₀ᵀ = -J₀`,
re-coupling the Case 1 decoupled subsystems with `BHat_i = 1` and `CHat = -offDiagBlocks J₀`
yields a special pHODE system on `coupledDomain W`. -/
theorem decouple_case1_coupled_isSpecialPHSystem [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    {W : ∀ i, Set (n i → ℝ)}
    {ETilde JTilde RTilde : ((Σ i, n i) → ℝ) → Matrix (Σ i, n i) (Σ i, n i) ℝ}
    {ESub JSub RSub : ∀ i, (n i → ℝ) → Matrix (n i) (n i) ℝ}
    {H : ∀ i, (n i → ℝ) → ℝ}
    {zTilde : ((Σ i, n i) → ℝ) → ((Σ i, n i) → ℝ)}
    {zSub gradH : ∀ i, (n i → ℝ) → (n i → ℝ)}
    {J₀ : Matrix (Σ i, n i) (Σ i, n i) ℝ}
    (hSys : IsSpecialPHSystem (coupledDomain W) ETilde JTilde RTilde
      (coupledH H) zTilde (coupledGradH gradH))
    (hNonempty : ∀ i, (W i).Nonempty)
    (hE : ∀ w ∈ coupledDomain W,
      ETilde w = Matrix.blockDiagonal' (fun i ↦ ESub i (sigmaSlice w i)))
    (hJ : ∀ i, ∀ w ∈ coupledDomain W,
      JSub i (sigmaSlice w i) = (JTilde w).submatrix (Sigma.mk i) (Sigma.mk i))
    (hR : ∀ i, ∀ w ∈ coupledDomain W,
      RSub i (sigmaSlice w i) = (RTilde w).submatrix (Sigma.mk i) (Sigma.mk i))
    (hZ : ∀ j, ∀ w ∈ coupledDomain W, zSub j (sigmaSlice w j) = sigmaSlice (zTilde w) j)
    (hJ₀ : J₀ᵀ = -J₀) :
    IsSpecialPHSystem (coupledDomain W)
      (coupledE ESub)
      (coupledJ JSub (fun i _ ↦ (1 : Matrix (n i) (n i) ℝ)) (-offDiagBlocks J₀))
      (coupledR RSub) (coupledH H) (coupledZ zSub) (coupledGradH gradH) :=
  coupled_isSpecialPHSystem _
    (decoupled_subsystem_isSpecialPHSystem hSys hNonempty hE hJ hR hZ)
    (decouple_case1_coupling_skewSymm hJ₀)

/-- Case 2 trajectory equivalence (`arXiv_preprint.tex:396-399`): when `offDiagBlocks (JTilde w) =
offDiagBlocks J₀` and `offDiagBlocks (RTilde w) = offDiagBlocks R₀` (possibly nonzero), setting
`BHat_i = 1` and `CHat = -offDiagBlocks J₀ + offDiagBlocks R₀` yields an equivalent decoupled
system with general linear coupling. -/
theorem decouple_case2_trajectory_iff [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [Fintype mBar]
    {I : Set ℝ} {W : ∀ i, Set (n i → ℝ)}
    {ETilde JTilde RTilde : ((Σ i, n i) → ℝ) → Matrix (Σ i, n i) (Σ i, n i) ℝ}
    {BTilde : ((Σ i, n i) → ℝ) → Matrix (Σ i, n i) mBar ℝ}
    {zTilde : ((Σ i, n i) → ℝ) → ((Σ i, n i) → ℝ)}
    {ESub JSub RSub : ∀ i, (n i → ℝ) → Matrix (n i) (n i) ℝ}
    {BSub : ∀ i, (n i → ℝ) → Matrix (n i) mBar ℝ}
    {zSub : ∀ i, (n i → ℝ) → (n i → ℝ)}
    (J₀ R₀ : Matrix (Σ i, n i) (Σ i, n i) ℝ)
    (hE : ∀ w ∈ coupledDomain W,
      ETilde w = Matrix.blockDiagonal' (fun i ↦ ESub i (sigmaSlice w i)))
    (hJDiag : ∀ i, ∀ w ∈ coupledDomain W,
      JSub i (sigmaSlice w i) = (JTilde w).submatrix (Sigma.mk i) (Sigma.mk i))
    (hRDiag : ∀ i, ∀ w ∈ coupledDomain W,
      RSub i (sigmaSlice w i) = (RTilde w).submatrix (Sigma.mk i) (Sigma.mk i))
    (hB : ∀ i, ∀ w ∈ coupledDomain W,
      BSub i (sigmaSlice w i) = (BTilde w).submatrix (Sigma.mk i) id)
    (hZ : ∀ i, ∀ w ∈ coupledDomain W, zSub i (sigmaSlice w i) = sigmaSlice (zTilde w) i)
    (hJOff : ∀ w ∈ coupledDomain W, offDiagBlocks (JTilde w) = offDiagBlocks J₀)
    (hROff : ∀ w ∈ coupledDomain W, offDiagBlocks (RTilde w) = offDiagBlocks R₀)
    {w : ℝ → (Σ i, n i) → ℝ} {u y : ℝ → mBar → ℝ} :
    IsSpecialPHTrajectoryOn I (coupledDomain W) ETilde JTilde RTilde BTilde zTilde w u y ↔
      ∃ (uHat yHat : ℝ → (Σ i, n i) → ℝ) (yBar : ℝ → ι → mBar → ℝ),
        IsDecoupledTrajectoryOn I W ESub JSub RSub
          (fun i _ ↦ (1 : Matrix (n i) (n i) ℝ)) BSub
          (-offDiagBlocks J₀ + offDiagBlocks R₀) zSub
          (fun i t ↦ sigmaSlice (w t) i) uHat yHat u yBar y := by
  refine decouple_general_trajectory_iff (fun i _ ↦ (1 : Matrix (n i) (n i) ℝ))
    hE hJDiag hRDiag hB hZ (fun i ↦ ?_) (fun v hv i j hij ↦ ?_)
  · ext a b
    have h1 := congrArg (fun A : Matrix (n i) (n i) ℝ ↦ A a b) (offDiagBlocks_submatrix_self J₀ i)
    have h2 := congrArg (fun A : Matrix (n i) (n i) ℝ ↦ A a b) (offDiagBlocks_submatrix_self R₀ i)
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.neg_apply,
      Matrix.zero_apply] at h1 h2 ⊢
    rw [h1, h2]
    ring
  · rw [Matrix.one_mul, transpose_one, Matrix.mul_one]
    have h1 := congrArg (fun M : Matrix (Σ k, n k) (Σ k, n k) ℝ ↦
      M.submatrix (Sigma.mk i) (Sigma.mk j)) (hJOff v hv)
    have h2 := congrArg (fun M : Matrix (Σ k, n k) (Σ k, n k) ℝ ↦
      M.submatrix (Sigma.mk i) (Sigma.mk j)) (hROff v hv)
    rw [offDiagBlocks_submatrix_ne _ hij] at h1 h2
    ext a b
    have h1ab := congrArg (fun A : Matrix (n i) (n j) ℝ ↦ A a b) h1
    have h2ab := congrArg (fun A : Matrix (n i) (n j) ℝ ↦ A a b) h2
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.add_apply] at h1ab h2ab ⊢
    rw [h1ab, h2ab]
    ring

/-- Case 2 non-skew-symmetry (`arXiv_preprint.tex:397-399`): for `J₀ᵀ = -J₀` and `R₀ᵀ = R₀`,
the Case 2 coupling matrix `CHat = -offDiagBlocks J₀ + offDiagBlocks R₀` has `symPart CHat =
offDiagBlocks R₀` and `skewPart CHat = -offDiagBlocks J₀`; thus `CHat` is skew-symmetric iff
`offDiagBlocks R₀ = 0`, and `symPart CHat` is positive semidefinite iff `offDiagBlocks R₀ = 0`. -/
theorem decouple_case2_not_skewSymm [Finite ι] [DecidableEq ι] [∀ i, Finite (n i)]
    {J₀ R₀ : Matrix (Σ i, n i) (Σ i, n i) ℝ} (hJ₀ : J₀ᵀ = -J₀) (hR₀ : R₀ᵀ = R₀) :
    let CHat : Matrix (Σ i, n i) (Σ i, n i) ℝ := -offDiagBlocks J₀ + offDiagBlocks R₀
    symPart CHat = offDiagBlocks R₀ ∧
      skewPart CHat = -offDiagBlocks J₀ ∧
      (CHatᵀ = -CHat ↔ offDiagBlocks R₀ = 0) ∧
      ((symPart CHat).PosSemidef ↔ offDiagBlocks R₀ = 0) := by
  dsimp only
  let CHat : Matrix (Σ i, n i) (Σ i, n i) ℝ := -offDiagBlocks J₀ + offDiagBlocks R₀
  have hJT : (offDiagBlocks J₀)ᵀ = -offDiagBlocks J₀ := offDiagBlocks_transpose_eq_neg hJ₀
  have hRT : (offDiagBlocks R₀)ᵀ = offDiagBlocks R₀ := offDiagBlocks_isSymm hR₀
  have hsym : symPart CHat = offDiagBlocks R₀ := by
    ext p q
    simp only [CHat, symPart_apply, Matrix.add_apply, Matrix.neg_apply]
    have hJpq := congrArg (fun A : Matrix (Σ k, n k) (Σ k, n k) ℝ ↦ A q p) hJT
    have hRpq := congrArg (fun A : Matrix (Σ k, n k) (Σ k, n k) ℝ ↦ A q p) hRT
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hJpq hRpq
    rw [hJpq, hRpq]
    ring
  have hskew : skewPart CHat = -offDiagBlocks J₀ := by
    ext p q
    simp only [CHat, skewPart_apply, Matrix.add_apply, Matrix.neg_apply]
    have hJpq := congrArg (fun A : Matrix (Σ k, n k) (Σ k, n k) ℝ ↦ A q p) hJT
    have hRpq := congrArg (fun A : Matrix (Σ k, n k) (Σ k, n k) ℝ ↦ A q p) hRT
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hJpq hRpq
    rw [hJpq, hRpq]
    ring
  have hskew_iff : CHatᵀ = -CHat ↔ offDiagBlocks R₀ = 0 := by
    rw [← symPart_eq_zero_iff, hsym]
  have hpsd_iff : (symPart CHat).PosSemidef ↔ offDiagBlocks R₀ = 0 := by
    rw [hsym]
    constructor
    · intro hpsd
      classical
      let := Fintype.ofFinite (Σ i, n i)
      ext p q
      by_contra hpq
      change offDiagBlocks R₀ p q ≠ 0 at hpq
      have hdiag : ∀ r : Σ i, n i, offDiagBlocks R₀ r r = 0 := fun r ↦ by
        have hs := congrArg (fun A : Matrix (n r.1) (n r.1) ℝ ↦ A r.2 r.2)
          (offDiagBlocks_submatrix_self R₀ r.1)
        simpa only [Matrix.submatrix_apply, Matrix.zero_apply] using hs
      have hqp : offDiagBlocks R₀ q p = offDiagBlocks R₀ p q := by
        have h := congrArg (fun A : Matrix (Σ k, n k) (Σ k, n k) ℝ ↦ A q p) hRT
        simpa only [Matrix.transpose_apply] using h.symm
      let t : ℝ := -1 / (2 * offDiagBlocks R₀ p q)
      let v : (Σ i, n i) → ℝ := Pi.single p 1 + Pi.single q t
      have hv : 0 ≤ v ⬝ᵥ offDiagBlocks R₀ *ᵥ v := by
        simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg v
      have hquad : v ⬝ᵥ offDiagBlocks R₀ *ᵥ v = 2 * t * offDiagBlocks R₀ p q := by
        dsimp only [v]
        simp only [dotProduct, mulVec, Pi.add_apply, Pi.single_apply, ite_mul, zero_mul,
          one_mul, mul_ite, mul_zero, add_mul, mul_add, Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hdiag, hqp]
        ring
      have hneg : 2 * t * offDiagBlocks R₀ p q = -1 := by
        dsimp only [t]; field_simp [hpq]
      linarith
    · intro h0
      rw [h0]
      exact Matrix.PosSemidef.zero
  exact ⟨hsym, hskew, hskew_iff, hpsd_iff⟩

/-- Case 2 pHDAE lift (`arXiv_preprint.tex:397-399`, Remark `\label{remark2}`): the Case 2
decoupled subsystems with `BHat_i = 1` and linear coupling `uHat + (-offDiagBlocks J₀ +
offDiagBlocks R₀) yHat = 0` lift via `M = 1, N = CHat` to a skew-symmetric, positive
semidefinite pHDAE on `((Σ i, n i) ⊕ (Σ i, n i)) ⊕ ((Σ i, n i) ⊕ (Σ i, n i))`. -/
theorem decouple_case2_equivDae [Finite ι] [DecidableEq ι]
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    {W : ∀ i, Set (n i → ℝ)}
    {ESub JSub RSub : ∀ i, (n i → ℝ) → Matrix (n i) (n i) ℝ}
    {H : ∀ i, (n i → ℝ) → ℝ}
    {zSub gradH : ∀ i, (n i → ℝ) → (n i → ℝ)}
    (J₀ R₀ : Matrix (Σ i, n i) (Σ i, n i) ℝ)
    (hSub : ∀ i, IsSpecialPHSystem (W i) (ESub i) (JSub i) (RSub i) (H i) (zSub i) (gradH i))
    {w : (Σ i, n i) → ℝ} (hw : w ∈ coupledDomain W) :
    let BHat : ∀ i, (n i → ℝ) → Matrix (n i) (n i) ℝ := fun _ _ ↦ 1
    let CHat : Matrix (Σ i, n i) (Σ i, n i) ℝ := -offDiagBlocks J₀ + offDiagBlocks R₀
    (equivDaeJ (Matrix.blockDiagonal' (fun i ↦ JSub i (sigmaSlice w i)))
      (coupledBHat BHat w) (1 : Matrix (Σ i, n i) (Σ i, n i) ℝ) CHat)ᵀ =
      -equivDaeJ (Matrix.blockDiagonal' (fun i ↦ JSub i (sigmaSlice w i)))
        (coupledBHat BHat w) 1 CHat ∧
    (equivDaeR (m := Σ i, n i) (q := Σ i, n i) (coupledR RSub w)).PosSemidef := by
  let := Fintype.ofFinite ι
  exact equivDae_of_remark1 (-offDiagBlocks J₀ + offDiagBlocks R₀) hSub hw

/-- Case 3 trajectory equivalence (`\eqref{decoupled.case3}`, `arXiv_preprint.tex:401-448`):
for general port matrices `BHat_i(w_i)` and coupling matrix `CHat` with zero diagonal blocks
`CHat_{ii} = 0` satisfying `(JTilde - RTilde)_{ij} = -BHat_i(w_i) CHat_{ij} BHat_j(w_j)ᵀ` for
all `i ≠ j`, the transformed monolithic pHODE is trajectory-equivalent to the `s` decoupled
pHODE subsystems coupled by `uHat + CHat *ᵥ yHat = 0`. -/
theorem decouple_case3_trajectory_iff [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (n i)] [∀ i, Fintype (mHat i)] [Fintype mBar]
    {I : Set ℝ} {W : ∀ i, Set (n i → ℝ)}
    {ETilde JTilde RTilde : ((Σ i, n i) → ℝ) → Matrix (Σ i, n i) (Σ i, n i) ℝ}
    {BTilde : ((Σ i, n i) → ℝ) → Matrix (Σ i, n i) mBar ℝ}
    {zTilde : ((Σ i, n i) → ℝ) → ((Σ i, n i) → ℝ)}
    {ESub JSub RSub : ∀ i, (n i → ℝ) → Matrix (n i) (n i) ℝ}
    (BHat : ∀ i, (n i → ℝ) → Matrix (n i) (mHat i) ℝ)
    {BSub : ∀ i, (n i → ℝ) → Matrix (n i) mBar ℝ}
    {CHat : Matrix (Σ i, mHat i) (Σ i, mHat i) ℝ}
    {zSub : ∀ i, (n i → ℝ) → (n i → ℝ)}
    (hE : ∀ w ∈ coupledDomain W,
      ETilde w = Matrix.blockDiagonal' (fun i ↦ ESub i (sigmaSlice w i)))
    (hJDiag : ∀ i, ∀ w ∈ coupledDomain W,
      JSub i (sigmaSlice w i) = (JTilde w).submatrix (Sigma.mk i) (Sigma.mk i))
    (hRDiag : ∀ i, ∀ w ∈ coupledDomain W,
      RSub i (sigmaSlice w i) = (RTilde w).submatrix (Sigma.mk i) (Sigma.mk i))
    (hB : ∀ i, ∀ w ∈ coupledDomain W,
      BSub i (sigmaSlice w i) = (BTilde w).submatrix (Sigma.mk i) id)
    (hZ : ∀ i, ∀ w ∈ coupledDomain W, zSub i (sigmaSlice w i) = sigmaSlice (zTilde w) i)
    (hC_diag : ∀ i, CHat.submatrix (Sigma.mk i) (Sigma.mk i) = 0)
    (hOff : ∀ w ∈ coupledDomain W, ∀ i j, i ≠ j →
      (JTilde w - RTilde w).submatrix (Sigma.mk i) (Sigma.mk j) =
        -(BHat i (sigmaSlice w i) * CHat.submatrix (Sigma.mk i) (Sigma.mk j) *
          (BHat j (sigmaSlice w j))ᵀ))
    {w : ℝ → (Σ i, n i) → ℝ} {u y : ℝ → mBar → ℝ} :
    IsSpecialPHTrajectoryOn I (coupledDomain W) ETilde JTilde RTilde BTilde zTilde w u y ↔
      ∃ (uHat yHat : ℝ → (Σ i, mHat i) → ℝ) (yBar : ℝ → ι → mBar → ℝ),
        IsDecoupledTrajectoryOn I W ESub JSub RSub BHat BSub CHat zSub
          (fun i t ↦ sigmaSlice (w t) i) uHat yHat u yBar y :=
  decouple_general_trajectory_iff BHat hE hJDiag hRDiag hB hZ hC_diag hOff

/-- Repaired Case 3 implication (`arXiv_preprint.tex:439-445`): when `JTildeᵀ = -JTilde`,
`RTildeᵀ = RTilde`, and `(JTilde - RTilde)_{ij} = -BHat_i CHat_{ij} BHat_jᵀ` holds for all
`i ≠ j`, the off-diagonal blocks decompose as `JTilde_{ij} = -BHat_i (skewPart CHat)_{ij}
BHat_jᵀ` and `RTilde_{ij} = BHat_i (symPart CHat)_{ij} BHat_jᵀ` (fixing the `symm`/`skew-symm`
swap in the paper). -/
theorem decouple_case3_implication_repaired [∀ i, Fintype (mHat i)]
    {JTilde RTilde : Matrix (Σ i, n i) (Σ i, n i) ℝ}
    {BHat : ∀ i, Matrix (n i) (mHat i) ℝ}
    {CHat : Matrix (Σ i, mHat i) (Σ i, mHat i) ℝ}
    (hJ : JTildeᵀ = -JTilde) (hR : RTildeᵀ = RTilde)
    (hOff : ∀ i j, i ≠ j →
      (JTilde - RTilde).submatrix (Sigma.mk i) (Sigma.mk j) =
        -(BHat i * CHat.submatrix (Sigma.mk i) (Sigma.mk j) * (BHat j)ᵀ))
    {i j : ι} (hij : i ≠ j) :
    JTilde.submatrix (Sigma.mk i) (Sigma.mk j) =
        -(BHat i * (skewPart CHat).submatrix (Sigma.mk i) (Sigma.mk j) * (BHat j)ᵀ) ∧
      RTilde.submatrix (Sigma.mk i) (Sigma.mk j) =
        BHat i * (symPart CHat).submatrix (Sigma.mk i) (Sigma.mk j) * (BHat j)ᵀ := by
  have h1 := hOff i j hij
  have h2 := congrArg Matrix.transpose (hOff j i hij.symm)
  have h1ab : ∀ a b,
      JTilde ⟨i, a⟩ ⟨j, b⟩ - RTilde ⟨i, a⟩ ⟨j, b⟩ =
        -(BHat i * CHat.submatrix (Sigma.mk i) (Sigma.mk j) * (BHat j)ᵀ) a b := fun a b ↦ by
    simpa only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.neg_apply] using
      congrArg (fun A : Matrix (n i) (n j) ℝ ↦ A a b) h1
  have h2ab : ∀ a b,
      JTilde ⟨i, a⟩ ⟨j, b⟩ + RTilde ⟨i, a⟩ ⟨j, b⟩ =
        (BHat i * (CHat.submatrix (Sigma.mk j) (Sigma.mk i))ᵀ * (BHat j)ᵀ) a b := fun a b ↦ by
    have h2' := congrArg (fun A : Matrix (n i) (n j) ℝ ↦ A a b) h2
    have hJij : JTilde ⟨j, b⟩ ⟨i, a⟩ = -JTilde ⟨i, a⟩ ⟨j, b⟩ := by
      simpa only [Matrix.transpose_apply, Matrix.neg_apply] using
        congrArg (fun A : Matrix (Σ k, n k) (Σ k, n k) ℝ ↦ A ⟨i, a⟩ ⟨j, b⟩) hJ
    have hRij : RTilde ⟨j, b⟩ ⟨i, a⟩ = RTilde ⟨i, a⟩ ⟨j, b⟩ := by
      simpa only [Matrix.transpose_apply] using
        congrArg (fun A : Matrix (Σ k, n k) (Σ k, n k) ℝ ↦ A ⟨i, a⟩ ⟨j, b⟩) hR
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.sub_apply, hJij, hRij,
      Matrix.neg_apply, Matrix.mul_apply, Finset.sum_mul] at h2' ⊢
    rw [Finset.sum_comm] at h2'
    have hsum : ∑ x : mHat j, ∑ x_1 : mHat i,
          BHat i a x_1 * CHat ⟨j, x⟩ ⟨i, x_1⟩ * BHat j b x =
        ∑ x : mHat j, ∑ x_1 : mHat i,
          BHat j b x * CHat ⟨j, x⟩ ⟨i, x_1⟩ * BHat i a x_1 := by
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      ring
    linarith
  have hexp : ∀ M : Matrix (Σ k, mHat k) (Σ k, mHat k) ℝ, ∀ a b,
      (BHat i * M.submatrix (Sigma.mk i) (Sigma.mk j) * (BHat j)ᵀ) a b =
        ∑ q : mHat j, ∑ p : mHat i, BHat i a p * M ⟨i, p⟩ ⟨j, q⟩ * BHat j b q :=
    fun M a b ↦ by
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply, Finset.sum_mul]
  constructor
  · ext a b
    simp only [Matrix.submatrix_apply, Matrix.neg_apply, hexp]
    have hCsum : ∑ q : mHat j, ∑ p : mHat i,
          BHat i a p * skewPart CHat ⟨i, p⟩ ⟨j, q⟩ * BHat j b q =
        (1 / 2 : ℝ) *
          ((BHat i * CHat.submatrix (Sigma.mk i) (Sigma.mk j) * (BHat j)ᵀ) a b -
            (BHat i * (CHat.submatrix (Sigma.mk j) (Sigma.mk i))ᵀ * (BHat j)ᵀ) a b) := by
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
        skewPart_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    rw [hCsum]
    have ha := h1ab a b
    have hb := h2ab a b
    linarith
  · ext a b
    simp only [Matrix.submatrix_apply, hexp]
    have hCsum : ∑ q : mHat j, ∑ p : mHat i,
          BHat i a p * symPart CHat ⟨i, p⟩ ⟨j, q⟩ * BHat j b q =
        (1 / 2 : ℝ) *
          ((BHat i * CHat.submatrix (Sigma.mk i) (Sigma.mk j) * (BHat j)ᵀ) a b +
            (BHat i * (CHat.submatrix (Sigma.mk j) (Sigma.mk i))ᵀ * (BHat j)ᵀ) a b) := by
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
        symPart_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    rw [hCsum]
    have ha := h1ab a b
    have hb := h2ab a b
    linarith

/-- Canonical Case 3 choice (`arXiv_preprint.tex:449-452`): taking `BHat_i = 1` and
`CHat = -offDiagBlocks (JTilde - RTilde)` satisfies `CHat_{ii} = 0` and
`(JTilde - RTilde)_{ij} = -BHat_i CHat_{ij} BHat_jᵀ` for all `i ≠ j`. -/
theorem decouple_case3_canonical_choice [DecidableEq ι]
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (JTilde RTilde : Matrix (Σ i, n i) (Σ i, n i) ℝ) :
    let CHat : Matrix (Σ i, n i) (Σ i, n i) ℝ := -offDiagBlocks (JTilde - RTilde)
    (∀ i, CHat.submatrix (Sigma.mk i) (Sigma.mk i) = 0) ∧
      (∀ i j, i ≠ j →
        (JTilde - RTilde).submatrix (Sigma.mk i) (Sigma.mk j) =
          -((1 : Matrix (n i) (n i) ℝ) *
            CHat.submatrix (Sigma.mk i) (Sigma.mk j) *
            (1 : Matrix (n j) (n j) ℝ)ᵀ)) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · ext a b
    have hs := congrArg (fun A : Matrix (n i) (n i) ℝ ↦ A a b)
      (offDiagBlocks_submatrix_self (JTilde - RTilde) i)
    simpa only [Matrix.submatrix_apply, Matrix.neg_apply, Matrix.zero_apply, neg_eq_zero] using hs
  · rw [Matrix.one_mul, transpose_one, Matrix.mul_one]
    ext a b
    have hs := congrArg (fun A : Matrix (n i) (n j) ℝ ↦ A a b)
      (offDiagBlocks_submatrix_ne (JTilde - RTilde) hij)
    simpa only [Matrix.submatrix_apply, Matrix.neg_apply, neg_neg] using hs.symm

/-- Remark (`arXiv_preprint.tex:453-465`): any `CHat` with `CHat_{ii} = 0` and
`CHat_{ji} = -CHat_{ij}ᵀ` for `i ≠ j` is skew-symmetric (`CHatᵀ = -CHat`) and satisfies
`symPart CHat = 0`. -/
theorem decouple_case3_skewSymm_remark
    (CHat : Matrix (Σ i, mHat i) (Σ i, mHat i) ℝ)
    (hDiag : ∀ i, CHat.submatrix (Sigma.mk i) (Sigma.mk i) = 0)
    (hAnti : ∀ i j, i ≠ j →
      CHat.submatrix (Sigma.mk j) (Sigma.mk i) = -(CHat.submatrix (Sigma.mk i) (Sigma.mk j))ᵀ) :
    CHatᵀ = -CHat ∧ symPart CHat = 0 := by
  have hSkew : CHatᵀ = -CHat := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hij : i = j
    · subst hij
      have h1 := congrArg (fun A : Matrix (mHat i) (mHat i) ℝ ↦ A b a) (hDiag i)
      have h2 := congrArg (fun A : Matrix (mHat i) (mHat i) ℝ ↦ A a b) (hDiag i)
      simp only [Matrix.submatrix_apply, Matrix.zero_apply] at h1 h2
      simp only [Matrix.transpose_apply, Matrix.neg_apply, h1, h2, neg_zero]
    · have h := congrArg (fun A : Matrix (mHat j) (mHat i) ℝ ↦ A b a) (hAnti i j hij)
      simpa only [Matrix.submatrix_apply, Matrix.neg_apply, Matrix.transpose_apply] using h
  exact ⟨hSkew, (symPart_eq_zero_iff CHat).mpr hSkew⟩

/-- Literal Case 3 lower-triangular erratum (`arXiv_preprint.tex:431-436`): writing `CHat_{ji} =
+CHat_{ij}ᵀ` forces `skewPart CHat = 0`. Thus for `JTilde = [[0, -1], [1, 0]]`, `RTilde = 0` on
`Fin 2 × Fin 1`, no `BHat, CHat` satisfying `CHat_{ji} = +CHat_{ij}ᵀ` can satisfy the Case 3
off-diagonal condition. -/
theorem decouple_case3_literal_symmC_erratum :
    let JTilde : Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ :=
      Matrix.of fun p q ↦ if p.1 = 0 ∧ q.1 = 1 then -1 else if p.1 = 1 ∧ q.1 = 0 then 1 else 0
    let RTilde : Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ := 0
    JTildeᵀ = -JTilde ∧ RTilde.PosSemidef ∧
      ∀ {mHat : Fin 2 → Type*} [∀ i, Fintype (mHat i)]
        (BHat : ∀ i, Matrix (Fin 1) (mHat i) ℝ)
        (CHat : Matrix (Σ i, mHat i) (Σ i, mHat i) ℝ),
        (∀ i j, i ≠ j →
          CHat.submatrix (Sigma.mk j) (Sigma.mk i) =
            (CHat.submatrix (Sigma.mk i) (Sigma.mk j))ᵀ) →
        ¬ (∀ i j, i ≠ j →
          (JTilde - RTilde).submatrix (Sigma.mk i) (Sigma.mk j) =
            -(BHat i * CHat.submatrix (Sigma.mk i) (Sigma.mk j) * (BHat j)ᵀ)) := by
  dsimp only
  let JTilde : Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ :=
    Matrix.of fun p q ↦ if p.1 = 0 ∧ q.1 = 1 then -1 else if p.1 = 1 ∧ q.1 = 0 then 1 else 0
  let RTilde : Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ := 0
  have hJT : JTildeᵀ = -JTilde := by
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [JTilde]
  refine ⟨hJT, Matrix.PosSemidef.zero, fun {mHat} _ BHat CHat hSymC hOff ↦ ?_⟩
  have hrep := decouple_case3_implication_repaired hJT (transpose_zero) hOff
    (show (0 : Fin 2) ≠ 1 by decide)
  have hskew0 : (skewPart CHat).submatrix (Sigma.mk (0 : Fin 2)) (Sigma.mk (1 : Fin 2)) = 0 := by
    ext p q
    have hq := congrArg (fun A : Matrix (mHat 1) (mHat 0) ℝ ↦ A q p)
      (hSymC 0 1 (by decide))
    simp only [Matrix.submatrix_apply, Matrix.transpose_apply] at hq
    simp only [Matrix.submatrix_apply, skewPart_apply, Matrix.zero_apply, hq, sub_self, mul_zero]
  have hJ01 := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℝ ↦ A 0 0) hrep.1
  simp only [hskew0, Matrix.mul_zero, Matrix.zero_mul, neg_zero, Matrix.submatrix_apply,
    Matrix.zero_apply, JTilde, Matrix.of_apply, and_self, ↓reduceIte] at hJ01
  norm_num at hJ01

/-- Literal Case 3 swapped `symm`/`skew-symm` erratum (`arXiv_preprint.tex:442-444`):
the paper writes `JTilde_{ij} = -BHat_i CHat^{symm}_{ij} BHat_jᵀ` and
`RTilde_{ij} = BHat_i CHat^{skew-symm}_{ij} BHat_jᵀ`. On `Fin 2 × Fin 1` with skew-symmetric
`JTilde = [[0, 1], [-1, 0]]`, positive semidefinite `RTilde = [[1, 1], [1, 1]]`, `BHat_i = 1`, and
`CHat = [[0, 0], [2, 0]]`, `(JTilde - RTilde)_{ij} = -BHat_i CHat_{ij} BHat_jᵀ` holds for all
`i ≠ j`, yet both literal swapped identities fail. -/
theorem decouple_case3_literal_swapped_erratum :
    let JTilde : Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ :=
      Matrix.of fun p q ↦ if p.1 = 0 ∧ q.1 = 1 then 1 else if p.1 = 1 ∧ q.1 = 0 then -1 else 0
    let RTilde : Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let BHat : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let CHat : Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ :=
      Matrix.of fun p q ↦ if p.1 = 1 ∧ q.1 = 0 then 2 else 0
    JTildeᵀ = -JTilde ∧ RTilde.PosSemidef ∧
      (∀ i j, i ≠ j →
        (JTilde - RTilde).submatrix (Sigma.mk i) (Sigma.mk j) =
          -(BHat i * CHat.submatrix (Sigma.mk i) (Sigma.mk j) * (BHat j)ᵀ)) ∧
      JTilde.submatrix (Sigma.mk 0) (Sigma.mk 1) ≠
        -(BHat 0 * (symPart CHat).submatrix (Sigma.mk 0) (Sigma.mk 1) * (BHat 1)ᵀ) ∧
      RTilde.submatrix (Sigma.mk 0) (Sigma.mk 1) ≠
        BHat 0 * (skewPart CHat).submatrix (Sigma.mk 0) (Sigma.mk 1) * (BHat 1)ᵀ := by
  dsimp only
  let JTilde : Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ :=
    Matrix.of fun p q ↦ if p.1 = 0 ∧ q.1 = 1 then 1 else if p.1 = 1 ∧ q.1 = 0 then -1 else 0
  let RTilde : Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let BHat : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let CHat : Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ :=
    Matrix.of fun p q ↦ if p.1 = 1 ∧ q.1 = 0 then 2 else 0
  have hJT : JTildeᵀ = -JTilde := by
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [JTilde]
  have hRPsd : RTilde.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext p q; simp [RTilde]
    · simp only [star_trivial, dotProduct, mulVec, RTilde, Matrix.of_apply, one_mul]
      have hs : (∑ x : Σ _ : Fin 2, Fin 1, v x * ∑ x_1 : Σ _ : Fin 2, Fin 1, v x_1) =
          (∑ x : Σ _ : Fin 2, Fin 1, v x) ^ 2 := by
        rw [sq, Finset.sum_mul]
      rw [hs]
      exact sq_nonneg _
  have hOff : ∀ i j : Fin 2, i ≠ j →
      (JTilde - RTilde).submatrix (Sigma.mk i) (Sigma.mk j) =
        -(BHat i * CHat.submatrix (Sigma.mk i) (Sigma.mk j) * (BHat j)ᵀ) := by
    intro i j hij
    ext a b
    fin_cases a; fin_cases b
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [JTilde, RTilde, BHat, CHat]
    · simp [JTilde, RTilde, BHat, CHat]; norm_num
    · exact absurd rfl hij
  have hFailJ : JTilde.submatrix (Sigma.mk 0) (Sigma.mk 1) ≠
      -(BHat 0 * (symPart CHat).submatrix (Sigma.mk 0) (Sigma.mk 1) * (BHat 1)ᵀ) := by
    intro h
    have h00 := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℝ ↦ A 0 0) h
    simp only [BHat, Matrix.one_mul, transpose_one, Matrix.mul_one, Matrix.submatrix_apply,
      Matrix.neg_apply, symPart_apply, JTilde, CHat, Matrix.of_apply] at h00
    norm_num at h00
  have hFailR : RTilde.submatrix (Sigma.mk 0) (Sigma.mk 1) ≠
      BHat 0 * (skewPart CHat).submatrix (Sigma.mk 0) (Sigma.mk 1) * (BHat 1)ᵀ := by
    intro h
    have h00 := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℝ ↦ A 0 0) h
    simp only [BHat, Matrix.one_mul, transpose_one, Matrix.mul_one, Matrix.submatrix_apply,
      skewPart_apply, RTilde, CHat, Matrix.of_apply] at h00
    norm_num at h00
  exact ⟨hJT, hRPsd, hOff, hFailJ, hFailR⟩

end DecoupledCases

end Papers.arxiv_2511_20150
