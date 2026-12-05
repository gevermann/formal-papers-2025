module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Eilyan Bitar,
   "Distributionally Robust Regret Optimal Control Under Moment-Based Ambiguity Sets",
   arXiv:2512.10906, https://arxiv.org/abs/2512.10906. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10906.Dynamics
public import PaperLib.Analysis.Matrix.SchattenDuality
public import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Semidefinite Programming Reformulation via Schur Complements

This module formalizes Appendix B (`Appendix.tex`,
lines 139–167) of Feras Al Taha and Eilyan Bitar, *Distributionally Robust Regret Optimal Control
Under Moment-Based Ambiguity Sets* (`arXiv:2512.10906`):

1. **Schur complement linear matrix inequality (LMI) equivalence**:
   for $D \succ 0$, $Z - M D M^\top \succeq 0$ holds if and only if the $2 \times 2$ block matrix
   $\begin{bmatrix} Z & M \\ M^\top & D^{-1} \end{bmatrix}$ is positive semidefinite.
2. **Nominal expected regret epigraph and LMI (`\eqref{eq:expr1}`, `\eqref{eq:SDP1}`)**:
   for $\widehat{\Sigma} \succeq 0$ and $D \succ 0$, $\mathrm{tr}(\widehat{\Sigma} C(K))$
   equals the minimum of $\mathrm{tr}(X)$ over symmetric $X$ satisfying the LMI
   $\begin{bmatrix} X & \widehat{\Sigma}^{1/2}(K - K^o)^\top \\ (K - K^o)\widehat{\Sigma}^{1/2} &
   D^{-1} \end{bmatrix} \succeq 0$, attained at
   $X = \widehat{\Sigma}^{1/2} C(K) \widehat{\Sigma}^{1/2}$.
3. **Schatten and spectral norm epigraphs and LMIs (`\eqref{eq:expr2}`, `\eqref{eq:SDP2}`)**:
   for $D \succ 0$ and $q \in [1, \infty]$, $\|C(K)\|_q$ equals the minimum of $\gamma$ over
   $(\gamma, Y)$ with symmetric $Y$, $\|Y\|_q \le \gamma$, and
   $\begin{bmatrix} Y & (K - K^o)^\top \\ K - K^o & D^{-1} \end{bmatrix} \succeq 0$; for
   $q = \infty$, this specializes to minimizing $\gamma$ subject to
   $\begin{bmatrix} \gamma I & (K - K^o)^\top \\ K - K^o & D^{-1} \end{bmatrix} \succeq 0$.
4. **Combined SDP reformulation of `\eqref{eq:K_star}`**:
   bundling the epigraph variables $(X, \gamma_1, \gamma_2, Y)$ into `SdpFeasibleTuple` and proving
   exact equivalence between the epigraph SDP objective
   $\mathrm{tr}(X) + r_1 \gamma_1 + r_2 \gamma_2$ and the distributionally robust regret
   objective $\mathrm{tr}(\widehat{\Sigma} C(K)) + r_1 \|C(K)\|_\infty + r_2 \|C(K)\|_q$
   for every gain $K$ and over any gain subspace $\mathcal{L}$, together with a concrete `Fin 2`
   non-vacuity verification.

## Main declarations

- **Schur complement LMI**: `posSemidef_sub_mul_mul_transpose_iff_fromBlocks`,
  `posSemidef_sub_transpose_mul_mul_iff_fromBlocks`.
- **Nominal term LMI**: `nominalLmi`, `nominalLmi_def`, `nominalLmi_posSemidef_iff`,
  `trace_cov_mul_regretMatrix_eq_trace_sqrt`, `isLeast_sdp_nominalTerm`.
- **Schatten and spectral regularizer LMIs**: `regretLmi`, `regretLmi_def`,
  `regretLmi_posSemidef_iff`, `isLeast_sdp_schattenRegTerm`, `isLeast_sdp_spectralRegTerm`.
- **Combined SDP reformulation**: `SdpFeasibleTuple`, `sdpObjective`, `sdpObjective_def`,
  `sdpObjective_apply`, `canonicalSdpFeasibleTuple`, `canonicalSdpFeasibleTuple_objective`,
  `isLeast_sdpObjective_for_gain`, `sdp_reformulation_iff_primal`,
  `finTwo_sdpReformulation_nonvacuity`.

## Source correspondence

- `Appendix.tex` (`\label{sec:sdp}`, lines 139–167):
  - Nominal term epigraph (`\eqref{eq:expr1}`, lines 141–145):
    `trace_cov_mul_regretMatrix_eq_trace_sqrt`, `isLeast_sdp_nominalTerm`.
  - Nominal term Schur-complement LMI (`\eqref{eq:SDP1}`, lines 146–152):
    `posSemidef_sub_mul_mul_transpose_iff_fromBlocks`, `nominalLmi`, `nominalLmi_posSemidef_iff`.
  - Schatten-$q$ and spectral regularizer epigraphs (`\eqref{eq:expr2}`, lines 153–157):
    `isLeast_sdp_schattenRegTerm`, `isLeast_sdp_spectralRegTerm`.
  - Regret matrix Schur-complement LMI (`\eqref{eq:SDP2}`, lines 157–163):
    `regretLmi`, `regretLmi_posSemidef_iff`.
  - Equivalent SDP reformulation of `\eqref{eq:K_star}` (lines 164–167):
    `SdpFeasibleTuple`, `sdpObjective`, `isLeast_sdpObjective_for_gain`,
    `sdp_reformulation_iff_primal`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2512_10906

/-! ### Part 1: Schur Complement LMI Equivalence -/

section SchurComplementLmi

private lemma isSymm_iff_isHermitian_real {ι : Type*} (A : Matrix ι ι ℝ) :
    A.IsSymm ↔ A.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; rfl

private lemma isSymm_inv_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℝ} (hD : D.IsSymm) : D⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hD.eq]

private lemma isSymm_fromBlocks_real {n m : Type*}
    {Z : Matrix n n ℝ} {M : Matrix n m ℝ} {Dinv : Matrix m m ℝ}
    (hZ : Z.IsSymm) (hDinv : Dinv.IsSymm) :
    (Matrix.fromBlocks Z M Mᵀ Dinv).IsSymm := by
  rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_transpose, hZ.eq, hDinv.eq]

private lemma mulVec_dotProduct_transpose {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (x : β → ℝ) (y : α → ℝ) : (M *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Mᵀ *ᵥ y) := by
  rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec]

private lemma fromBlocks_mulVec_sum_elim {n m : Type*} [Fintype n] [Fintype m]
    (Z : Matrix n n ℝ) (M : Matrix n m ℝ) (Dinv : Matrix m m ℝ) (x : n → ℝ) (y : m → ℝ) :
    Matrix.fromBlocks Z M Mᵀ Dinv *ᵥ Sum.elim x y =
      Sum.elim (Z *ᵥ x + M *ᵥ y) (Mᵀ *ᵥ x + Dinv *ᵥ y) := by
  ext (i | j) <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]

private lemma sum_elim_dotProduct_sum_elim {n m : Type*} [Fintype n] [Fintype m]
    (u₁ u₂ : n → ℝ) (v₁ v₂ : m → ℝ) :
    Sum.elim u₁ v₁ ⬝ᵥ Sum.elim u₂ v₂ = u₁ ⬝ᵥ u₂ + v₁ ⬝ᵥ v₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma schur_quadratic_decomp {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {D : Matrix m m ℝ} (hD : D.PosDef) (Z : Matrix n n ℝ) (M : Matrix n m ℝ)
    (x : n → ℝ) (y : m → ℝ) :
    Sum.elim x y ⬝ᵥ (Matrix.fromBlocks Z M Mᵀ D⁻¹ *ᵥ Sum.elim x y) =
      x ⬝ᵥ ((Z - M * D * Mᵀ) *ᵥ x) +
        (D *ᵥ (Mᵀ *ᵥ x) + y) ⬝ᵥ (D⁻¹ *ᵥ (D *ᵥ (Mᵀ *ᵥ x) + y)) := by
  have hdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD.isUnit
  have hDsymm : Dᵀ = D := ((isSymm_iff_isHermitian_real D).mpr hD.isHermitian).eq
  let u : m → ℝ := Mᵀ *ᵥ x
  let w : m → ℝ := D *ᵥ u + y
  have hDinv_w : D⁻¹ *ᵥ w = u + D⁻¹ *ᵥ y := by
    dsimp [w]
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul D hdet, Matrix.one_mulVec]
  have hLHS :
      Sum.elim x y ⬝ᵥ (Matrix.fromBlocks Z M Mᵀ D⁻¹ *ᵥ Sum.elim x y) =
        x ⬝ᵥ (Z *ᵥ x) + y ⬝ᵥ u + y ⬝ᵥ u + y ⬝ᵥ (D⁻¹ *ᵥ y) := by
    rw [fromBlocks_mulVec_sum_elim, sum_elim_dotProduct_sum_elim, dotProduct_add, dotProduct_add]
    have h1 : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ u := by
      rw [dotProduct_comm, mulVec_dotProduct_transpose]
    dsimp [u]
    linarith
  have hSub :
      x ⬝ᵥ ((Z - M * D * Mᵀ) *ᵥ x) = x ⬝ᵥ (Z *ᵥ x) - u ⬝ᵥ (D *ᵥ u) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.mul_assoc M D Mᵀ,
      ← Matrix.mulVec_mulVec x M (D * Mᵀ), ← Matrix.mulVec_mulVec x D Mᵀ,
      dotProduct_comm x (M *ᵥ (D *ᵥ u)), mulVec_dotProduct_transpose]
    change x ⬝ᵥ (Z *ᵥ x) - (D *ᵥ u) ⬝ᵥ u = x ⬝ᵥ (Z *ᵥ x) - u ⬝ᵥ (D *ᵥ u)
    rw [dotProduct_comm (D *ᵥ u) u]
  have hQuad :
      w ⬝ᵥ (D⁻¹ *ᵥ w) = u ⬝ᵥ (D *ᵥ u) + y ⬝ᵥ u + y ⬝ᵥ u + y ⬝ᵥ (D⁻¹ *ᵥ y) := by
    rw [hDinv_w]
    dsimp [w]
    rw [add_dotProduct, dotProduct_add, dotProduct_add]
    have hcross : (D *ᵥ u) ⬝ᵥ (D⁻¹ *ᵥ y) = y ⬝ᵥ u := by
      rw [mulVec_dotProduct_transpose, hDsymm, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv D hdet, Matrix.one_mulVec, dotProduct_comm]
    have hdiag : (D *ᵥ u) ⬝ᵥ u = u ⬝ᵥ (D *ᵥ u) := dotProduct_comm _ _
    linarith
  linarith

/-- Schur complement positive-semidefiniteness equivalence: for `D.PosDef`,
`(Z - M * D * Mᵀ).PosSemidef` holds if and only if the `2 × 2` block matrix
`Matrix.fromBlocks Z M Mᵀ D⁻¹` is positive semidefinite. -/
theorem posSemidef_sub_mul_mul_transpose_iff_fromBlocks
    {n m : Type*} [Finite n] [Fintype m] [DecidableEq m]
    {D : Matrix m m ℝ} (hD : D.PosDef) (M : Matrix n m ℝ) (Z : Matrix n n ℝ) :
    (Z - M * D * Mᵀ).PosSemidef ↔ (Matrix.fromBlocks Z M Mᵀ D⁻¹).PosSemidef := by
  have := Fintype.ofFinite n
  have hDsymm : D.IsSymm := (isSymm_iff_isHermitian_real D).mpr hD.isHermitian
  constructor
  · intro hS
    have hSsymm : (Z - M * D * Mᵀ).IsSymm :=
      (isSymm_iff_isHermitian_real _).mpr hS.isHermitian
    have hMDMsymm : (M * D * Mᵀ).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hDsymm.eq, Matrix.mul_assoc]
    have hZsymm : Z.IsSymm := by
      have hadd := hSsymm.add hMDMsymm
      simpa only [sub_add_cancel] using hadd
    have hBsymm : (Matrix.fromBlocks Z M Mᵀ D⁻¹).IsHermitian :=
      (isSymm_iff_isHermitian_real _).mp (isSymm_fromBlocks_real hZsymm (isSymm_inv_real hDsymm))
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hBsymm, fun z ↦ ?_⟩
    have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by
      ext (i | j) <;> rfl
    rw [hz, star_trivial, schur_quadratic_decomp hD]
    have h1 : 0 ≤ (z ∘ Sum.inl) ⬝ᵥ ((Z - M * D * Mᵀ) *ᵥ (z ∘ Sum.inl)) := by
      simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg (z ∘ Sum.inl)
    have h2 : 0 ≤ (D *ᵥ (Mᵀ *ᵥ (z ∘ Sum.inl)) + z ∘ Sum.inr) ⬝ᵥ
        (D⁻¹ *ᵥ (D *ᵥ (Mᵀ *ᵥ (z ∘ Sum.inl)) + z ∘ Sum.inr)) := by
      simpa only [star_trivial] using
        hD.inv.posSemidef.dotProduct_mulVec_nonneg (D *ᵥ (Mᵀ *ᵥ (z ∘ Sum.inl)) + z ∘ Sum.inr)
    exact add_nonneg h1 h2
  · intro hB
    have hdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD.isUnit
    have hB' : (Matrix.fromBlocks Z M Mᴴ D⁻¹).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hB
    have hPDP : D * D⁻¹ * D = D := by
      rw [Matrix.mul_nonsing_inv D hdet, Matrix.one_mul]
    have hsc := hB'.schur_complement₂₂ hD.isHermitian hPDP
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hsc

/-- Transposed Schur complement positive-semidefiniteness equivalence: for `D.PosDef`,
`(Z - Kᵀ * D * K).PosSemidef ↔ (Matrix.fromBlocks Z Kᵀ K D⁻¹).PosSemidef`. -/
theorem posSemidef_sub_transpose_mul_mul_iff_fromBlocks
    {n m : Type*} [Finite n] [Fintype m] [DecidableEq m]
    {D : Matrix m m ℝ} (hD : D.PosDef) (K : Matrix m n ℝ) (Z : Matrix n n ℝ) :
    (Z - Kᵀ * D * K).PosSemidef ↔ (Matrix.fromBlocks Z Kᵀ K D⁻¹).PosSemidef := by
  simpa only [Matrix.transpose_transpose] using
    posSemidef_sub_mul_mul_transpose_iff_fromBlocks hD Kᵀ Z

end SchurComplementLmi

/-! ### Part 2: Epigraph and LMI Reformulation of the Nominal Term -/

section NominalTermLmi

/-- Block matrix defining the linear matrix inequality for the nominal expected regret term
`trace (SigmaHat * regretMatrix D Ko K)`. -/
@[expose] noncomputable def nominalLmi {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (SigmaHat : Matrix n n ℝ) (D : Matrix m m ℝ) (Ko K : Matrix m n ℝ) (X : Matrix n n ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks X (CFC.sqrt SigmaHat * (K - Ko)ᵀ) ((K - Ko) * CFC.sqrt SigmaHat) D⁻¹

theorem nominalLmi_def {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (SigmaHat : Matrix n n ℝ) (D : Matrix m m ℝ) (Ko K : Matrix m n ℝ) (X : Matrix n n ℝ) :
    nominalLmi SigmaHat D Ko K X =
      Matrix.fromBlocks X (CFC.sqrt SigmaHat * (K - Ko)ᵀ) ((K - Ko) * CFC.sqrt SigmaHat) D⁻¹ := rfl

private lemma transpose_cfc_sqrt_real {n : Type*} [Fintype n] (SigmaHat : Matrix n n ℝ) :
    let _ := Classical.decEq n
    (CFC.sqrt SigmaHat)ᵀ = CFC.sqrt SigmaHat := by
  intro _
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg SigmaHat)).isHermitian.eq

/-- Schur complement LMI characterization for `nominalLmi`: when `D.PosDef`,
`(nominalLmi SigmaHat D Ko K X).PosSemidef` holds if and only if
`(X - CFC.sqrt SigmaHat * regretMatrix D Ko K * CFC.sqrt SigmaHat).PosSemidef`. -/
theorem nominalLmi_posSemidef_iff {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (SigmaHat : Matrix n n ℝ) {D : Matrix m m ℝ} (hD : D.PosDef)
    (Ko K : Matrix m n ℝ) (X : Matrix n n ℝ) :
    (nominalLmi SigmaHat D Ko K X).PosSemidef ↔
      (X - CFC.sqrt SigmaHat * regretMatrix D Ko K * CFC.sqrt SigmaHat).PosSemidef := by
  let M : Matrix n m ℝ := CFC.sqrt SigmaHat * (K - Ko)ᵀ
  have hMT : Mᵀ = (K - Ko) * CFC.sqrt SigmaHat := by
    dsimp [M]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, transpose_cfc_sqrt_real]
  have hprod : M * D * Mᵀ = CFC.sqrt SigmaHat * regretMatrix D Ko K * CFC.sqrt SigmaHat := by
    dsimp [M]
    rw [hMT, regretMatrix_def]
    simp only [Matrix.mul_assoc]
  rw [nominalLmi_def, ← hMT, ← hprod]
  exact (posSemidef_sub_mul_mul_transpose_iff_fromBlocks hD M X).symm

/-- Cyclic square-root trace identity
`(SigmaHat * regretMatrix D Ko K).trace =`
`(CFC.sqrt SigmaHat * regretMatrix D Ko K * CFC.sqrt SigmaHat).trace`
for positive semidefinite `SigmaHat`. -/
theorem trace_cov_mul_regretMatrix_eq_trace_sqrt {n m : Type*} [Fintype n] [Fintype m]
    {SigmaHat : Matrix n n ℝ} (hSigma : SigmaHat.PosSemidef) (D : Matrix m m ℝ)
    (Ko K : Matrix m n ℝ) :
    let _ := Classical.decEq n
    (SigmaHat * regretMatrix D Ko K).trace =
      (CFC.sqrt SigmaHat * regretMatrix D Ko K * CFC.sqrt SigmaHat).trace := by
  intro _
  rw [hSigma.trace_sqrt_mul_mul_sqrt (regretMatrix D Ko K), Matrix.trace_mul_comm]

private lemma trace_nonneg_of_posSemidef {n : Type*} [Fintype n]
    {P : Matrix n n ℝ} (hP : P.PosSemidef) : 0 ≤ P.trace := by
  classical
  rw [Matrix.trace]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hquad := hP.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))
  simpa [dotProduct, Matrix.mulVec, star_trivial, Pi.single_apply] using hquad

/-- Semidefinite epigraph representation of the nominal expected regret term:
when `SigmaHat.PosSemidef` and `D.PosDef`, `(SigmaHat * regretMatrix D Ko K).trace` is the least
trace among symmetric matrices `X` satisfying `(nominalLmi SigmaHat D Ko K X).PosSemidef`. -/
theorem isLeast_sdp_nominalTerm {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {SigmaHat : Matrix n n ℝ} {D : Matrix m m ℝ} (hSigma : SigmaHat.PosSemidef) (hD : D.PosDef)
    (Ko K : Matrix m n ℝ) :
    IsLeast {t : ℝ | ∃ X : Matrix n n ℝ,
      X.IsSymm ∧ (nominalLmi SigmaHat D Ko K X).PosSemidef ∧ X.trace = t}
      ((SigmaHat * regretMatrix D Ko K).trace) := by
  have hDsymm : D.IsSymm := (isSymm_iff_isHermitian_real D).mpr hD.isHermitian
  let X₀ : Matrix n n ℝ := CFC.sqrt SigmaHat * regretMatrix D Ko K * CFC.sqrt SigmaHat
  refine ⟨⟨X₀, ?_, ?_, (trace_cov_mul_regretMatrix_eq_trace_sqrt hSigma D Ko K).symm⟩, ?_⟩
  · have hC : (regretMatrix D Ko K).IsHermitian :=
      (isSymm_iff_isHermitian_real _).mp (isSymm_regretMatrix hDsymm Ko K)
    exact (isSymm_iff_isHermitian_real X₀).mpr (Matrix.isHermitian_sqrt_mul_mul_sqrt SigmaHat hC)
  · rw [nominalLmi_posSemidef_iff SigmaHat hD Ko K X₀, sub_self]
    exact Matrix.PosSemidef.zero
  · rintro _ ⟨X, -, hXlmi, rfl⟩
    have hdiff : (X - X₀).PosSemidef :=
      (nominalLmi_posSemidef_iff SigmaHat hD Ko K X).mp hXlmi
    have htr : 0 ≤ (X - X₀).trace := trace_nonneg_of_posSemidef hdiff
    rw [Matrix.trace_sub, sub_nonneg] at htr
    rw [trace_cov_mul_regretMatrix_eq_trace_sqrt hSigma D Ko K]
    exact htr

end NominalTermLmi

/-! ### Part 3: Epigraph and LMI Reformulation of the Schatten Regularizer -/

section SchattenRegularizerLmi

/-- Block matrix defining the linear matrix inequality `Y ⪰ regretMatrix D Ko K`. -/
@[expose] noncomputable def regretLmi {n m : Type*} [Fintype m] [DecidableEq m]
    (D : Matrix m m ℝ) (Ko K : Matrix m n ℝ) (Y : Matrix n n ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks Y (K - Ko)ᵀ (K - Ko) D⁻¹

theorem regretLmi_def {n m : Type*} [Fintype m] [DecidableEq m]
    (D : Matrix m m ℝ) (Ko K : Matrix m n ℝ) (Y : Matrix n n ℝ) :
    regretLmi D Ko K Y = Matrix.fromBlocks Y (K - Ko)ᵀ (K - Ko) D⁻¹ := rfl

/-- Schur complement LMI characterization for `regretLmi`: when `D.PosDef`,
`(regretLmi D Ko K Y).PosSemidef ↔ (Y - regretMatrix D Ko K).PosSemidef`. -/
theorem regretLmi_posSemidef_iff {n m : Type*} [Finite n] [Fintype m] [DecidableEq m]
    {D : Matrix m m ℝ} (hD : D.PosDef) (Ko K : Matrix m n ℝ) (Y : Matrix n n ℝ) :
    (regretLmi D Ko K Y).PosSemidef ↔ (Y - regretMatrix D Ko K).PosSemidef := by
  have := Fintype.ofFinite n
  rw [regretLmi_def, regretMatrix_def]
  exact (posSemidef_sub_transpose_mul_mul_iff_fromBlocks hD (K - Ko) Y).symm

/-- Epigraph and LMI characterization of the Schatten `q`-norm regularizer:
for `D.PosDef` and `1 ≤ q`, `Matrix.schattenLPNorm q (regretMatrix D Ko K)` is the least `γ`
admitting a symmetric `Y` with `(regretLmi D Ko K Y).PosSemidef` and
`Matrix.schattenLPNorm q Y ≤ γ`. -/
theorem isLeast_sdp_schattenRegTerm {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {D : Matrix m m ℝ} (hD : D.PosDef) (Ko K : Matrix m n ℝ) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    IsLeast {γ : ℝ | ∃ Y : Matrix n n ℝ,
      Y.IsSymm ∧ (regretLmi D Ko K Y).PosSemidef ∧ Matrix.schattenLPNorm q Y ≤ γ}
      (Matrix.schattenLPNorm q (regretMatrix D Ko K)) := by
  have hset :
      {γ : ℝ | ∃ Y : Matrix n n ℝ,
        Y.IsSymm ∧ (regretLmi D Ko K Y).PosSemidef ∧ Matrix.schattenLPNorm q Y ≤ γ} =
      (fun p : ℝ × Matrix n n ℝ ↦ p.1) ''
        {p : ℝ × Matrix n n ℝ |
          p.2.IsSymm ∧ (p.2 - regretMatrix D Ko K).PosSemidef ∧
            Matrix.schattenLPNorm q p.2 ≤ p.1} := by
    ext γ
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, exists_and_right, exists_eq_right,
      regretLmi_posSemidef_iff hD Ko K]
  rw [hset]
  exact (posSemidef_regretMatrix_of_posDef hD Ko K).isLeast_schattenLPNorm_epigraph hq

/-- Spectral-norm (`q = ⊤`) simplification of the regularizer LMI: when `[Nonempty n]` and
`D.PosDef`, `Matrix.schattenLPNorm ⊤ (regretMatrix D Ko K)` is the least `γ` satisfying
`(regretLmi D Ko K (γ • 1)).PosSemidef`. -/
theorem isLeast_sdp_spectralRegTerm {n m : Type*}
    [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m] [DecidableEq m]
    {D : Matrix m m ℝ} (hD : D.PosDef) (Ko K : Matrix m n ℝ) :
    IsLeast {γ : ℝ | (regretLmi D Ko K (γ • 1)).PosSemidef}
      (Matrix.schattenLPNorm ⊤ (regretMatrix D Ko K)) := by
  have hset :
      {γ : ℝ | (regretLmi D Ko K (γ • 1)).PosSemidef} =
      {γ : ℝ | (γ • (1 : Matrix n n ℝ) - regretMatrix D Ko K).PosSemidef} := by
    ext γ
    exact regretLmi_posSemidef_iff hD Ko K (γ • 1)
  rw [hset]
  exact (posSemidef_regretMatrix_of_posDef hD Ko K).isLeast_posSemidef_smul_one_sub

end SchattenRegularizerLmi

/-! ### Part 4: Combined SDP Reformulation -/

section CombinedSdpReformulation

/-- Feasible epigraph variables `(X, γ₁, γ₂, Y)` for the semidefinite programming reformulation
of the distributionally robust regret objective at feedback gain `K`. -/
structure SdpFeasibleTuple {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (SigmaHat : Matrix n n ℝ) (D : Matrix m m ℝ) (Ko K : Matrix m n ℝ) (q : ℝ≥0∞) where
  /-- Symmetric matrix variable upper-bounding
  `CFC.sqrt SigmaHat * regretMatrix D Ko K * CFC.sqrt SigmaHat`. -/
  X : Matrix n n ℝ
  /-- Scalar epigraph variable upper-bounding `Matrix.schattenLPNorm ⊤ (regretMatrix D Ko K)`. -/
  γ₁ : ℝ
  /-- Scalar epigraph variable upper-bounding `Matrix.schattenLPNorm q Y`. -/
  γ₂ : ℝ
  /-- Symmetric matrix variable upper-bounding `regretMatrix D Ko K`. -/
  Y : Matrix n n ℝ
  hX_symm : X.IsSymm
  hX_lmi : (nominalLmi SigmaHat D Ko K X).PosSemidef
  hY₁_lmi : (regretLmi D Ko K (γ₁ • 1)).PosSemidef
  hY₂_symm : Y.IsSymm
  hY₂_lmi : (regretLmi D Ko K Y).PosSemidef
  hY₂_norm : Matrix.schattenLPNorm q Y ≤ γ₂

/-- Linear SDP objective `X.trace + r₁ * γ₁ + r₂ * γ₂` evaluated on an `SdpFeasibleTuple`. -/
@[expose] def sdpObjective {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {SigmaHat : Matrix n n ℝ} {D : Matrix m m ℝ} {Ko K : Matrix m n ℝ} {q : ℝ≥0∞}
    (r₁ r₂ : ℝ) (t : SdpFeasibleTuple SigmaHat D Ko K q) : ℝ :=
  t.X.trace + r₁ * t.γ₁ + r₂ * t.γ₂

theorem sdpObjective_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {SigmaHat : Matrix n n ℝ} {D : Matrix m m ℝ} {Ko K : Matrix m n ℝ} {q : ℝ≥0∞}
    (r₁ r₂ : ℝ) (t : SdpFeasibleTuple SigmaHat D Ko K q) :
    sdpObjective r₁ r₂ t = t.X.trace + r₁ * t.γ₁ + r₂ * t.γ₂ := rfl

@[simp, grind =]
theorem sdpObjective_apply {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {SigmaHat : Matrix n n ℝ} {D : Matrix m m ℝ} {Ko K : Matrix m n ℝ} {q : ℝ≥0∞}
    (r₁ r₂ : ℝ) (t : SdpFeasibleTuple SigmaHat D Ko K q) :
    sdpObjective r₁ r₂ t = t.X.trace + r₁ * t.γ₁ + r₂ * t.γ₂ := rfl

/-- Canonical attaining tuple `(X₀, γ₁₀, γ₂₀, Y₀)` with
`X₀ = CFC.sqrt SigmaHat * regretMatrix D Ko K * CFC.sqrt SigmaHat`,
`γ₁₀ = Matrix.schattenLPNorm ⊤ (regretMatrix D Ko K)`,
`γ₂₀ = Matrix.schattenLPNorm q (regretMatrix D Ko K)`, and `Y₀ = regretMatrix D Ko K`. -/
noncomputable def canonicalSdpFeasibleTuple {n m : Type*}
    [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m] [DecidableEq m]
    (SigmaHat : Matrix n n ℝ) {D : Matrix m m ℝ} (hD : D.PosDef)
    (Ko K : Matrix m n ℝ) (q : ℝ≥0∞) : SdpFeasibleTuple SigmaHat D Ko K q where
  X := CFC.sqrt SigmaHat * regretMatrix D Ko K * CFC.sqrt SigmaHat
  γ₁ := Matrix.schattenLPNorm ⊤ (regretMatrix D Ko K)
  γ₂ := Matrix.schattenLPNorm q (regretMatrix D Ko K)
  Y := regretMatrix D Ko K
  hX_symm := by
    have hDsymm : D.IsSymm := (isSymm_iff_isHermitian_real D).mpr hD.isHermitian
    have hC : (regretMatrix D Ko K).IsHermitian :=
      (isSymm_iff_isHermitian_real _).mp (isSymm_regretMatrix hDsymm Ko K)
    exact (isSymm_iff_isHermitian_real _).mpr (Matrix.isHermitian_sqrt_mul_mul_sqrt SigmaHat hC)
  hX_lmi := by
    rw [nominalLmi_posSemidef_iff SigmaHat hD, sub_self]
    exact Matrix.PosSemidef.zero
  hY₁_lmi := (isLeast_sdp_spectralRegTerm hD Ko K).1
  hY₂_symm := isSymm_regretMatrix ((isSymm_iff_isHermitian_real D).mpr hD.isHermitian) Ko K
  hY₂_lmi := by
    rw [regretLmi_posSemidef_iff hD, sub_self]
    exact Matrix.PosSemidef.zero
  hY₂_norm := le_rfl

/-- Exact objective value of `canonicalSdpFeasibleTuple`. -/
theorem canonicalSdpFeasibleTuple_objective {n m : Type*}
    [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m] [DecidableEq m]
    {SigmaHat : Matrix n n ℝ} {D : Matrix m m ℝ} (hSigma : SigmaHat.PosSemidef) (hD : D.PosDef)
    (Ko K : Matrix m n ℝ) (q : ℝ≥0∞) (r₁ r₂ : ℝ) :
    sdpObjective r₁ r₂ (canonicalSdpFeasibleTuple SigmaHat hD Ko K q) =
      (SigmaHat * regretMatrix D Ko K).trace +
        r₁ * Matrix.schattenLPNorm ⊤ (regretMatrix D Ko K) +
        r₂ * Matrix.schattenLPNorm q (regretMatrix D Ko K) := by
  simp only [sdpObjective_apply, canonicalSdpFeasibleTuple,
    trace_cov_mul_regretMatrix_eq_trace_sqrt hSigma D Ko K]

/-- Pointwise equivalence for any fixed gain `K`: the minimum of `sdpObjective r₁ r₂` over all
feasible SDP tuples `t : SdpFeasibleTuple SigmaHat D Ko K q` equals the distributionally robust
regret objective `(SigmaHat * C(K)).trace + r₁ * ‖C(K)‖_⊤ + r₂ * ‖C(K)‖_q`. -/
theorem isLeast_sdpObjective_for_gain {n m : Type*}
    [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m] [DecidableEq m]
    {SigmaHat : Matrix n n ℝ} {D : Matrix m m ℝ} (hSigma : SigmaHat.PosSemidef) (hD : D.PosDef)
    (Ko K : Matrix m n ℝ) {q : ℝ≥0∞} (hq : 1 ≤ q) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    IsLeast (Set.range (sdpObjective r₁ r₂ : SdpFeasibleTuple SigmaHat D Ko K q → ℝ))
      ((SigmaHat * regretMatrix D Ko K).trace +
        r₁ * Matrix.schattenLPNorm ⊤ (regretMatrix D Ko K) +
        r₂ * Matrix.schattenLPNorm q (regretMatrix D Ko K)) := by
  refine ⟨⟨canonicalSdpFeasibleTuple SigmaHat hD Ko K q,
    canonicalSdpFeasibleTuple_objective hSigma hD Ko K q r₁ r₂⟩, ?_⟩
  rintro _ ⟨t, rfl⟩
  have h1 : (SigmaHat * regretMatrix D Ko K).trace ≤ t.X.trace :=
    (isLeast_sdp_nominalTerm hSigma hD Ko K).2 ⟨t.X, t.hX_symm, t.hX_lmi, rfl⟩
  have h2 : Matrix.schattenLPNorm ⊤ (regretMatrix D Ko K) ≤ t.γ₁ :=
    (isLeast_sdp_spectralRegTerm hD Ko K).2 t.hY₁_lmi
  have h3 : Matrix.schattenLPNorm q (regretMatrix D Ko K) ≤ t.γ₂ :=
    (isLeast_sdp_schattenRegTerm hD Ko K hq).2 ⟨t.Y, t.hY₂_symm, t.hY₂_lmi, t.hY₂_norm⟩
  have h2' := mul_le_mul_of_nonneg_left h2 hr₁
  have h3' := mul_le_mul_of_nonneg_left h3 hr₂
  simp only [sdpObjective_apply]
  linarith

/-- Global sublevel equivalence over any gain subspace `L`: the combined SDP admits a feasible
tuple `(K, X, γ₁, γ₂, Y)` with `K ∈ L` and objective `≤ c` if and only if there exists `K ∈ L`
with distributionally robust regret objective `≤ c`. -/
theorem sdp_reformulation_iff_primal {n m : Type*}
    [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m] [DecidableEq m]
    {SigmaHat : Matrix n n ℝ} {D : Matrix m m ℝ} (hSigma : SigmaHat.PosSemidef) (hD : D.PosDef)
    (Ko : Matrix m n ℝ) (L : Submodule ℝ (Matrix m n ℝ))
    {q : ℝ≥0∞} (hq : 1 ≤ q) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (c : ℝ) :
    (∃ K ∈ L, ∃ t : SdpFeasibleTuple SigmaHat D Ko K q, sdpObjective r₁ r₂ t ≤ c) ↔
      (∃ K ∈ L,
        (SigmaHat * regretMatrix D Ko K).trace +
          r₁ * Matrix.schattenLPNorm ⊤ (regretMatrix D Ko K) +
          r₂ * Matrix.schattenLPNorm q (regretMatrix D Ko K) ≤ c) := by
  constructor
  · rintro ⟨K, hK, t, ht⟩
    have hle := (isLeast_sdpObjective_for_gain hSigma hD Ko K hq hr₁ hr₂).2 ⟨t, rfl⟩
    exact ⟨K, hK, hle.trans ht⟩
  · rintro ⟨K, hK, hc⟩
    refine ⟨K, hK, canonicalSdpFeasibleTuple SigmaHat hD Ko K q, ?_⟩
    rw [canonicalSdpFeasibleTuple_objective hSigma]
    exact hc

end CombinedSdpReformulation

/-! ### Part 5: Concrete `Fin 2` Non-Vacuity Verification -/

section NonVacuity

private lemma finTwo_cov_posSemidef : (!![(2 : ℝ), 1; 1, 2]).PosSemidef := by
  have hsymm : (!![(2 : ℝ), 1; 1, 2]).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun x ↦ ?_⟩
  simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.mulVec, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]

private lemma finTwo_weight_posDef : (!![(2 : ℝ), 0; 0, 4]).PosDef := by
  have hsymm : (!![(2 : ℝ), 0; 0, 4]).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
  simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.mulVec, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
  · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1]

/-- Concrete `Fin 2` non-vacuity witness jointly verifying positive semidefiniteness of the
nominal LMI and both regularizer LMIs together with exact SDP objective equality. -/
theorem finTwo_sdpReformulation_nonvacuity :
    ∃ (SigmaHat D Ko K : Matrix (Fin 2) (Fin 2) ℝ)
      (t : SdpFeasibleTuple SigmaHat D Ko K 2),
      SigmaHat.PosSemidef ∧ D.PosDef ∧ K ≠ Ko ∧
      (nominalLmi SigmaHat D Ko K t.X).PosSemidef ∧
      (regretLmi D Ko K (t.γ₁ • 1)).PosSemidef ∧
      (regretLmi D Ko K t.Y).PosSemidef ∧
      sdpObjective 1 2 t =
        (SigmaHat * regretMatrix D Ko K).trace +
          1 * Matrix.schattenLPNorm ⊤ (regretMatrix D Ko K) +
          2 * Matrix.schattenLPNorm 2 (regretMatrix D Ko K) := by
  let SigmaHat : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
  let D : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 4]
  let Ko : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
  let K : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 0, 1]
  have hSigma : SigmaHat.PosSemidef := finTwo_cov_posSemidef
  have hD : D.PosDef := finTwo_weight_posDef
  have hKne : K ≠ Ko := fun h ↦ by
    have h00 : K 0 0 = Ko 0 0 := congr_fun (congr_fun h 0) 0
    norm_num [K, Ko] at h00
  let t : SdpFeasibleTuple SigmaHat D Ko K 2 := canonicalSdpFeasibleTuple SigmaHat hD Ko K 2
  exact ⟨SigmaHat, D, Ko, K, t, hSigma, hD, hKne, t.hX_lmi, t.hY₁_lmi, t.hY₂_lmi,
    canonicalSdpFeasibleTuple_objective hSigma hD Ko K 2 1 2⟩

end NonVacuity

end Papers.arxiv_2512_10906
